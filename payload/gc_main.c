/* SPDX-License-Identifier: GPL-3.0-or-later
 * Ghost-Control v5: Multi-controller support
 * USB HID controllers → virtual DualSense devices on PS5
 *
 * Supports up to MAX_SLOTS (4) simultaneous controllers:
 *   - 8BitDo / Nintendo Switch Pro  (VID=057E PID=2009)
 *   - Xbox One S                    (VID=045E PID=02EA)
 *
 * Each detected controller gets its own VDA device + force_bind
 * assignment dialog + VDI injection thread.
 * Hotplug: plug in any time, disconnect any time.
 */

#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <pthread.h>
#include <dirent.h>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <netinet/in.h>
#include <arpa/inet.h>

#include <dev/usb/usb.h>
#include <dev/usb/usb_ioctl.h>
#include <dev/usb/usb_endian.h>

#ifdef __PROSPERO__
#include <ps5/kernel.h>
#include <ps5/klog.h>
#include <ps5/mdbg.h>
#endif

#include "shellui_pad.h"
#include "gc_types.h"
#include "usb_helpers.h"
#include "controller_nintendo.h"
#include "controller_xbox.h"
#include "controller_xbox360.h"

/* ── Logging ──────────────────────────────────────────────────────────── */
#define LOG_DIR  "/data/ghostpad"
#define LOG_PATH "/data/ghostpad/gc_status.log"
#define PID_PATH "/data/ghostpad/gc_main.pid"
#define LOG_MAX  480

static pthread_mutex_t g_log_lock = PTHREAD_MUTEX_INITIALIZER;
static int g_log_fd = -1;
static int g_log_udp = -1;   /* hang-safe mirror: every line also goes to UDP 3233 */

void ghostpad_status_log_reset(void) {
    pthread_mutex_lock(&g_log_lock);
    if (g_log_fd >= 0) { close(g_log_fd); g_log_fd = -1; }
    if (g_log_udp >= 0) { close(g_log_udp); g_log_udp = -1; }
    mkdir(LOG_DIR, 0755);
    g_log_fd = open(LOG_PATH, O_WRONLY|O_CREAT|O_TRUNC, 0600);
    g_log_udp = socket(AF_INET, SOCK_DGRAM, 0);
    if (g_log_udp >= 0) {
        int on = 1;
        setsockopt(g_log_udp, SOL_SOCKET, SO_BROADCAST, &on, sizeof(on));
        struct sockaddr_in dst;
        memset(&dst, 0, sizeof(dst));
        dst.sin_family = AF_INET;
        dst.sin_port = htons(3233);
        dst.sin_addr.s_addr = inet_addr("255.255.255.255");
    }
    pthread_mutex_unlock(&g_log_lock);
}

void ghostpad_status_log(const char *fmt, ...) {
    char buf[LOG_MAX]; va_list ap;
    va_start(ap, fmt); vsnprintf(buf, sizeof(buf)-1, fmt, ap); va_end(ap);
    buf[LOG_MAX-1] = '\0';
    klog_printf("%s", buf);
    pthread_mutex_lock(&g_log_lock);
    if (g_log_fd >= 0) {
        size_t n = strnlen(buf, sizeof(buf));
        write(g_log_fd, buf, n);
        if (n && buf[n-1] != '\n') write(g_log_fd, "\n", 1);
    }
    if (g_log_udp >= 0) {
        struct sockaddr_in dst;
        memset(&dst, 0, sizeof(dst));
        dst.sin_family = AF_INET;
        dst.sin_port = htons(3233);
        dst.sin_addr.s_addr = inet_addr("255.255.255.255");
        sendto(g_log_udp, buf, strnlen(buf, sizeof(buf)), 0,
               (struct sockaddr*)&dst, sizeof(dst));
    }
    pthread_mutex_unlock(&g_log_lock);
}
#define gp_log(...) ghostpad_status_log("[GC] " __VA_ARGS__)

/* ── SCE stubs ────────────────────────────────────────────────────────── */
extern int32_t sceUserServiceInitialize(void *params);
extern int32_t sceUserServiceGetInitialUser(int32_t *outUserId);
extern int32_t sceUserServiceGetForegroundUser(int32_t *outUserId);
extern int32_t scePadInit(void);
extern int32_t scePadSetProcessPrivilege(int32_t privilege);
extern int32_t scePadGetHandle(int32_t userId, int32_t type, int32_t index);
extern int32_t scePadVirtualDeviceAddDevice(void *param, int32_t deviceType);
extern int32_t scePadVirtualDeviceDeleteDevice(int32_t handle);
extern int32_t scePadVirtualDeviceInsertData(int32_t handle, const void *padData);
extern int32_t sceKernelSendNotificationRequest(int unk0, void *req, size_t size, int unk1);

#define VIRTUAL_DEVICE_TYPE_DUALSENSE 3

/* ── Multi-controller slots ───────────────────────────────────────────── */
#define MAX_SLOTS 4

typedef struct {
    volatile int32_t handle;        /* VDA handle, -1 = slot free */
    volatile int     vdi_ready;
    volatile int     usb_active;    /* USB reader thread is running */
    volatile int     confirmed;     /* user pressed a button — assignment done */
    char             dev_path[32];  /* ugen path claimed by this slot */
    uint16_t         vid, pid;
    volatile uint32_t inject_count;
    volatile int     has_data;
    ScePadData       last_pad;
    pthread_mutex_t  pad_lock;
} ctrl_slot_t;

static ctrl_slot_t     g_slots[MAX_SLOTS];
static pthread_mutex_t g_slot_lock = PTHREAD_MUTEX_INITIALIZER;
static int32_t         g_inject_uid = 0x10000000;

/* Assignment serialization: only ONE controller may show its assignment
 * dialog at a time. g_assign_slot = slot awaiting user confirmation, or -1.
 * Without this, multiple dialogs stack and all bind to the same user. */
static volatile int    g_assign_slot = -1;

/* ── klog device-ID queue ─────────────────────────────────────────────── */
#define KLOG_QSIZE 16
static uint64_t        g_klog_q[KLOG_QSIZE];
static int             g_klog_qw = 0, g_klog_qr = 0;
static pthread_mutex_t g_klog_lock = PTHREAD_MUTEX_INITIALIZER;

static void klog_enqueue(uint64_t id) {
    pthread_mutex_lock(&g_klog_lock);
    int next = (g_klog_qw + 1) % KLOG_QSIZE;
    if (next != g_klog_qr) { g_klog_q[g_klog_qw] = id; g_klog_qw = next; }
    pthread_mutex_unlock(&g_klog_lock);
}

static uint64_t klog_dequeue_ms(int ms) {
    for (int t = 0; t < ms; t += 100) {
        pthread_mutex_lock(&g_klog_lock);
        if (g_klog_qw != g_klog_qr) {
            uint64_t id = g_klog_q[g_klog_qr];
            g_klog_qr = (g_klog_qr + 1) % KLOG_QSIZE;
            pthread_mutex_unlock(&g_klog_lock);
            return id;
        }
        pthread_mutex_unlock(&g_klog_lock);
        usleep(100000);
    }
    return 0;
}

/* ── Notification ─────────────────────────────────────────────────────── */
typedef struct { char _unk[45]; char message[3075]; } NotifyRequest;
void notify(const char *fmt, ...) {
    NotifyRequest req; va_list ap;
    memset(&req, 0, sizeof(req));
    va_start(ap, fmt); vsnprintf(req.message, sizeof(req.message), fmt, ap); va_end(ap);
    sceKernelSendNotificationRequest(0, &req, sizeof(req), 0);
}

/* ── klog capture thread ──────────────────────────────────────────────── */
static uint64_t parse_hex_str(const char *s) {
    uint64_t v = 0;
    while (*s) {
        char c = *s++;
        if      (c >= '0' && c <= '9') v = (v<<4)|(c-'0');
        else if (c >= 'a' && c <= 'f') v = (v<<4)|(c-'a'+10);
        else if (c >= 'A' && c <= 'F') v = (v<<4)|(c-'A'+10);
        else break;
    }
    return v;
}

static void parse_klog_line(const char *line) {
    if (!strstr(line, "DEVICE_ADDED"))        return;
    if (!strstr(line, "subType:22"))          return;
    if (!strstr(line, "capabilityBattery:0")) return;
    const char *p = strstr(line, "DeviceId:0x");
    if (!p) p = strstr(line, "deviceId=0x");
    if (!p) return;
    p += 11;
    uint64_t id = parse_hex_str(p);
    if (!id) return;
    gp_log("klog: VDA device 0x%llx\n", (unsigned long long)id);
    klog_enqueue(id);
}

static void *klog_capture_thread(void *arg) {
    (void)arg;
    char buf[512], line[1024]; size_t line_len = 0;
    int fd = open("/dev/klog", O_RDONLY);
    if (fd < 0) {
        gp_log("klog: /dev/klog errno=%d, trying TCP 127.0.0.1:3232\n", errno);
        struct sockaddr_in sin; int sock = socket(AF_INET, SOCK_STREAM, 0);
        if (sock < 0) return NULL;
        memset(&sin,0,sizeof(sin)); sin.sin_family=AF_INET;
        sin.sin_addr.s_addr=inet_addr("127.0.0.1"); sin.sin_port=htons(3232);
        for (int r=0; r<10; r++) {
            if (connect(sock,(struct sockaddr*)&sin,sizeof(sin))==0){fd=sock;gp_log("klog: connected\n");break;}
            usleep(500000);
        }
        if (fd<0){close(sock);return NULL;}
    }
    while (1) {
        ssize_t len = read(fd, buf, sizeof(buf));
        if (len < 0) { if (errno==EINTR) continue; break; }
        if (len == 0) { usleep(10000); continue; }
        for (ssize_t i=0; i<len; i++) {
            char c = buf[i];
            if (c=='\n'||line_len>=sizeof(line)-1){line[line_len]='\0';parse_klog_line(line);line_len=0;}
            else if (c!='\r') line[line_len++]=c;
        }
    }
    close(fd); return NULL;
}

/* ── VDI continuous injection thread ──────────────────────────────────── */
/* Runs at 125Hz (every 8ms) — matches Xbox 360 native report rate and PS5
 * virtual device frame pacing. Keeps scePadVirtualDeviceInsertData continuously
 * fed so games and ShellCore hold-repeat work smoothly without buffer congestion. */
static void *vdi_inject_thread(void *arg) {
    (void)arg;
    gp_log("VDI continuous injector thread started (125Hz)\n");

    while (1) {
        for (int s = 0; s < MAX_SLOTS; s++) {
            if (!g_slots[s].vdi_ready || g_slots[s].handle < 0 || !g_slots[s].has_data)
                continue;

            pthread_mutex_lock(&g_slots[s].pad_lock);
            if (!g_slots[s].vdi_ready || g_slots[s].handle < 0 || !g_slots[s].has_data) {
                pthread_mutex_unlock(&g_slots[s].pad_lock);
                continue;
            }
            int32_t h = g_slots[s].handle;
            ScePadData pad = g_slots[s].last_pad;
            pthread_mutex_unlock(&g_slots[s].pad_lock);

            pad.connected = 1;
            pad.quat.w    = 1.0f;
            pad.timestamp = 0;
            pad.count     = 0;

            int vr = scePadVirtualDeviceInsertData(h, &pad);
            uint32_t n = ++g_slots[s].inject_count;
            if ((n % 1250) == 0) {
                gp_log("slot[%d] VDI #%u ret=0x%08x btn=0x%08x lx=%u ly=%u\n",
                       s, n, (uint32_t)vr, pad.buttons, pad.leftStick.x, pad.leftStick.y);
            }
            static int vdi_err_logged[MAX_SLOTS] = {0};
            if (vr != 0 && !vdi_err_logged[s]) {
                gp_log("slot[%d] VDI error 0x%08x\n", s, (uint32_t)vr);
                vdi_err_logged[s] = 1;
            }
        }
        usleep(8000); /* 125 Hz (every 8ms) */
    }
    return NULL;
}

/* ── ugen detection ───────────────────────────────────────────────────── */
#define VID_NATIVE  0x2dc8u
#define PID_NATIVE  0x310bu
#define VID_SWITCH  0x057eu
#define PID_SWITCH  0x2009u
#define VID_XBOX    0x045eu
#define PID_XBOX    0x02eau
#define PID_XBOX_SERIES 0x0b12u
#define VID_GAMESIR 0x146b
#define PID_GAMESIR 0x0609
#define VID_NACON_PS4 0x146bu
#define PID_NACON_PS4 0x0609u


#define MAX_UGEN_PATHS 32
static char g_ugen_paths[MAX_UGEN_PATHS][32];
static int  g_n_ugen_paths = 0;

/* Enumerate the real /dev/ugen* nodes. Bus/index assignment varies with
 * firmware and port, so a fixed "external bus" list can miss devices. */
static void enumerate_ugen_paths(void) {
    g_n_ugen_paths = 0;
    DIR *d = opendir("/dev");
    if (d) {
        struct dirent *de;
        while ((de = readdir(d)) != NULL && g_n_ugen_paths < MAX_UGEN_PATHS) {
            unsigned bus, address;
            char suffix;
            if (sscanf(de->d_name, "ugen%u.%u%c", &bus, &address, &suffix) != 2 ||
                address < 2 || address > 127) continue;
            snprintf(g_ugen_paths[g_n_ugen_paths], sizeof(g_ugen_paths[0]),
                     "/dev/ugen%u.%u", bus, address);
            g_n_ugen_paths++;
        }
        closedir(d);
    }
}

static const char *controller_name(uint16_t vid, uint16_t pid) {
    if (vid == VID_GAMESIR && pid == PID_GAMESIR) return "GameSir Cyclone 2";
    if (vid == VID_NACON_PS4 && pid == PID_NACON_PS4) return "Nacon Asymmetric PS4";
    if (vid == VID_SWITCH && pid == PID_SWITCH) return "Nintendo Switch Pro / 8BitDo";
    if (vid == VID_NATIVE && pid == PID_NATIVE) return "8BitDo Native";
    if (vid == VID_XBOX && pid == PID_XBOX) return "Xbox One S";
    if (vid == VID_XBOX && pid == PID_XBOX_SERIES) return "Xbox Series";
    return NULL;
}

/* An endpoint layout is not enough to identify a protocol. Read cached
 * descriptors before opening endpoints or detaching any driver. */
static int read_usb_identity(int fd, uint16_t *vid, uint16_t *pid) {
    struct usb_device_descriptor desc = {0};
    if (ioctl(fd, USB_GET_DEVICE_DESC, &desc) == 0 && UGETW(desc.idVendor) != 0) {
        *vid = UGETW(desc.idVendor);
        *pid = UGETW(desc.idProduct);
        return 1;
    }

    struct usb_device_info info = {0};
    if ((ioctl(fd, USB_DEVICEINFO, &info) == 0 && info.udi_vendorNo != 0) ||
        (ioctl(fd, USB_GET_DEVICEINFO, &info) == 0 && info.udi_vendorNo != 0)) {
        *vid = info.udi_vendorNo;
        *pid = info.udi_productNo;
        return 1;
    }
    return 0;
}

static int probe_one_path(const char *path, uint16_t *vid, uint16_t *pid) {
    int fd = open(path, O_RDONLY | O_NONBLOCK);
    if (fd < 0) return 0;
    int found = read_usb_identity(fd, vid, pid);
    close(fd);
    return found;
}

/* Revalidate on the reader's fd because a hot-plug or mode change can
 * reuse the device path after the manager's probe. */
static int open_controller(const char *path, uint16_t vid, uint16_t pid) {
    int fd = open(path, O_RDWR);
    if (fd < 0) {
        gp_log("USB open %s failed: errno=%d\n", path, errno);
        return -1;
    }

    uint16_t current_vid = 0, current_pid = 0;
    if (!read_usb_identity(fd, &current_vid, &current_pid) ||
        current_vid != vid || current_pid != pid) {
        gp_log("USB identity changed at %s: expected %04x:%04x, got %04x:%04x\n",
               path, vid, pid, current_vid, current_pid);
        close(fd);
        return -1;
    }
    return fd;
}

/* ── Create VDA and force_bind for a slot ─────────────────────────────── */
static int32_t create_vda_for_slot(int slot) {
    struct { int32_t size; int32_t userId; int32_t pad[6]; } vdp;
    const int32_t SEN = (int32_t)0xDEADBEEFu;
    memset(&vdp,0,sizeof(vdp)); vdp.size=sizeof(vdp); vdp.userId=1;
    for(int k=0;k<6;k++) vdp.pad[k]=SEN;

    int ret = scePadVirtualDeviceAddDevice(&vdp, VIRTUAL_DEVICE_TYPE_DUALSENSE);
    gp_log("slot[%d] VDA ret=0x%08x\n", slot, (uint32_t)ret);

    int32_t handle = (ret > 0) ? ret : -1;
    for(int k=0;k<6;k++){
        if(vdp.pad[k]!=SEN && vdp.pad[k]>0){if(handle<0)handle=vdp.pad[k];break;}
    }

    uint64_t dev_id = klog_dequeue_ms(10000);
    if (dev_id) {
        handle = (int32_t)(dev_id & 0xffffffffu);
        int br = shellui_pad_force_bind(dev_id, g_inject_uid);
        gp_log("slot[%d] force_bind(0x%llx, 0x%08x) ret=%d\n",
               slot, (unsigned long long)dev_id, (uint32_t)g_inject_uid, br);
    } else if (handle >= 0) {
        gp_log("slot[%d] klog timeout — using direct handle %d\n", slot, handle);
    } else {
        gp_log("slot[%d] GetHandle scan...\n", slot);
        static const int32_t uids[]={1,0x10000000,(int32_t)0xffffffff};
        for(int ui=0;ui<3&&handle<0;ui++)
            for(int idx=0;idx<8&&handle<0;idx++){
                handle=scePadGetHandle(uids[ui],3,idx);
                if(handle>=0) gp_log("slot[%d] GetHandle uid=0x%08x idx=%d h=%d\n",
                                     slot,(uint32_t)uids[ui],idx,handle);
            }
    }
    if (handle>=0)
        gp_log("slot[%d] VDI handle=0x%x ready\n", slot, (uint32_t)handle);
    else
        gp_log("slot[%d] ERROR: no VDA handle\n", slot);
    return handle;
}

/* ── USB HID thread ───────────────────────────────────────────────────── */
/* Single-session: receives slot+path+vid+pid, runs until disconnect, then exits.
 * Manager thread handles re-detection after exit. */

typedef struct {
    int      slot;
    char     dev_path[32];
    uint16_t vid, pid;
} usb_thread_arg_t;

static void parse_ps4(const uint8_t *b, ScePadData *o) {
    /* Standard PS4 USB HID report (Report ID 0x01) */
    uint8_t b5 = b[5], b6 = b[6], b7 = b[7];
    uint32_t btn = 0;

    /* D-pad hat switch (low nibble of byte 5: 0=N, 1=NE, 2=E, 3=SE, 4=S, 5=SW, 6=W, 7=NW) */
    uint8_t hat = b5 & 0x0F;
    if (hat == 0 || hat == 1 || hat == 7) btn |= SCE_PAD_BUTTON_UP;
    if (hat == 1 || hat == 2 || hat == 3) btn |= SCE_PAD_BUTTON_RIGHT;
    if (hat == 3 || hat == 4 || hat == 5) btn |= SCE_PAD_BUTTON_DOWN;
    if (hat == 5 || hat == 6 || hat == 7) btn |= SCE_PAD_BUTTON_LEFT;

    /* Face buttons (high nibble of byte 5) */
    if (b5 & 0x10) btn |= SCE_PAD_BUTTON_SQUARE;
    if (b5 & 0x20) btn |= SCE_PAD_BUTTON_CROSS;
    if (b5 & 0x40) btn |= SCE_PAD_BUTTON_CIRCLE;
    if (b5 & 0x80) btn |= SCE_PAD_BUTTON_TRIANGLE;

    /* Shoulders, triggers, Share/Options, L3/R3 (byte 6) */
    if (b6 & 0x01) btn |= SCE_PAD_BUTTON_L1;
    if (b6 & 0x02) btn |= SCE_PAD_BUTTON_R1;
    if (b6 & 0x04) btn |= SCE_PAD_BUTTON_L2;
    if (b6 & 0x08) btn |= SCE_PAD_BUTTON_R2;
    if (b6 & 0x10) btn |= SCE_PAD_BUTTON_CREATE;
    if (b6 & 0x20) btn |= SCE_PAD_BUTTON_OPTIONS;
    if (b6 & 0x40) btn |= SCE_PAD_BUTTON_L3;
    if (b6 & 0x80) btn |= SCE_PAD_BUTTON_R3;

    /* PS button & Touchpad click (byte 7) */
    if (b7 & 0x01) btn |= SCE_PAD_BUTTON_PS;
    if (b7 & 0x02) btn |= SCE_PAD_BUTTON_TOUCH_PAD;

    o->buttons = btn;
    o->leftStick.x  = b[1];
    o->leftStick.y  = b[2];
    o->rightStick.x = b[3];
    o->rightStick.y = b[4];
    o->analogButtons.l2 = b[8];
    o->analogButtons.r2 = b[9];
    o->connected = 1;
    o->quat.w = 1.0f;
}


static void *usb_hid_thread(void *arg) {
    usb_thread_arg_t *targ = (usb_thread_arg_t *)arg;
    int slot = targ->slot;
    char dev_path[32]; memcpy(dev_path, targ->dev_path, sizeof(dev_path));
    uint16_t vid = targ->vid, pid = targ->pid;
    free(targ);
    const int is_xbox = vid == VID_XBOX;
    const int is_nacon = (vid == VID_NACON_PS4 && pid == PID_NACON_PS4);
    const int is_gamesir = (vid == VID_GAMESIR && pid == PID_GAMESIR && !is_nacon);


    struct usb_fs_endpoint eps[2];
    struct usb_fs_init     init;
    struct usb_fs_open     fs_open;
    struct usb_fs_start    start;
    struct usb_fs_complete complete;
    struct usb_fs_stop     stop;
    struct usb_fs_close    fs_close;
    struct usb_fs_uninit   uninit;
    uint8_t  buf[64];
    void    *buffers[1]; uint32_t lengths[1];
    int fd = -1, out_opened = 0;
    int usb_ready_notified = 0;

    gp_log("slot[%d] USB thread: %s VID=0x%04x PID=0x%04x\n",
           slot, dev_path, vid, pid);

    /* ── Xbox One: single-pass ─────────────────────────────────────────── */
    if (is_xbox) {
        fd = open_controller(dev_path, vid, pid);
        if (fd < 0) goto exit_slot;

        { int ii; for(ii=0;ii<4;ii++){int i2=ii; ioctl(fd,USB_IFACE_DRIVER_DETACH,&i2);} }
        usleep(120000); /* hub settle: give USB hub time to propagate detach */
        memset(eps,0,sizeof(eps)); memset(&init,0,sizeof(init));
        init.pEndpoints=eps; init.ep_index_max=sizeof(eps)/sizeof(eps[0]);
        if (ioctl(fd,USB_FS_INIT,&init)!=0){
            gp_log("slot[%d] Xbox FS_INIT fail errno=%d\n",slot,errno);
            close(fd); goto exit_slot;
        }

        memset(&fs_open,0,sizeof(fs_open));
        fs_open.ep_index=0; fs_open.ep_no=XBOX_EP_IN;
        fs_open.max_bufsize=64; fs_open.max_frames=1;
        if (ioctl(fd,USB_FS_OPEN,&fs_open)!=0){
            gp_log("slot[%d] Xbox IN fail errno=%d\n",slot,errno);
            goto uninit_exit;
        }
        gp_log("slot[%d] Xbox IN ep=0x%02x ok maxpkt=%u\n",
               slot, XBOX_EP_IN, (unsigned)fs_open.max_packet_length);

        buffers[0]=buf; lengths[0]=64;
        eps[0].ppBuffer=buffers; eps[0].pLength=lengths; eps[0].nFrames=1;
        eps[0].timeout=50; eps[0].flags=USB_FS_FLAG_SINGLE_SHORT_OK|USB_FS_FLAG_MULTI_SHORT_OK;

        memset(&fs_open,0,sizeof(fs_open));
        fs_open.ep_index=1; fs_open.ep_no=XBOX_EP_OUT;
        fs_open.max_bufsize=64; fs_open.max_frames=1;
        out_opened = (ioctl(fd,USB_FS_OPEN,&fs_open)==0) ? 1 : 0;
        gp_log("slot[%d] Xbox OUT ep=0x%02x opened=%d\n", slot, XBOX_EP_OUT, out_opened);

        xbox_gip_handshake(fd, eps);
        goto main_loop;
    }

        if (is_nacon) {
        fd = open_controller(dev_path, vid, pid);
        if (fd < 0) goto exit_slot;

        int iface = 0;
        if (ioctl(fd, USB_IFACE_DRIVER_DETACH, &iface) != 0)
            gp_log("slot[%d] Nacon interface 0 detach errno=%d\n", slot, errno);

        memset(eps, 0, sizeof(eps));
        memset(&init, 0, sizeof(init));
        init.pEndpoints = eps;
        init.ep_index_max = 1;
        if (ioctl(fd, USB_FS_INIT, &init) != 0) {
            gp_log("slot[%d] Nacon FS_INIT fail errno=%d\n", slot, errno);
            close(fd);
            fd = -1;
            goto exit_slot;
        }

        memset(&fs_open, 0, sizeof(fs_open));
        fs_open.ep_index = 0;
        fs_open.ep_no = 0x81;
        fs_open.max_bufsize = 64;
        fs_open.max_frames = 1;
        if (ioctl(fd, USB_FS_OPEN, &fs_open) != 0) {
            gp_log("slot[%d] Nacon IN ep=0x81 fail errno=%d\n", slot, errno);
            goto uninit_exit;
        }
        gp_log("slot[%d] Nacon IN ep=0x81 ok maxpkt=%u\n", slot, (unsigned)fs_open.max_packet_length);

        buffers[0] = buf;
        lengths[0] = 64;
        eps[0].ppBuffer = buffers;
        eps[0].pLength = lengths;
        eps[0].nFrames = 1;
        eps[0].timeout = 50;
        eps[0].flags = USB_FS_FLAG_SINGLE_SHORT_OK | USB_FS_FLAG_MULTI_SHORT_OK;
        goto main_loop;
    }


    /* ── GameSir Cyclone 2 (XInput): Xbox One-style init ──────────────── */
    /* The GameSir in XInput mode uses a vendor-specific interface (not HID).
     * Must DETACH before FS_INIT — same pattern as Xbox One. */
    if (is_gamesir) {
        fd = open_controller(dev_path, vid, pid);
        if (fd < 0) goto exit_slot;

        /* Detach ALL interfaces first (vendor-specific + HID) */
        { int ii; for(ii=0;ii<4;ii++){int i2=ii; ioctl(fd,USB_IFACE_DRIVER_DETACH,&i2);} }
        usleep(120000); /* hub settle — critical for PS5 USB stack */

        memset(eps,0,sizeof(eps)); memset(&init,0,sizeof(init));
        init.pEndpoints=eps; init.ep_index_max=sizeof(eps)/sizeof(eps[0]);
        if (ioctl(fd,USB_FS_INIT,&init)!=0){
            gp_log("slot[%d] GameSir FS_INIT fail errno=%d\n",slot,errno);
            close(fd); goto exit_slot;
        }

        /* Try IN endpoints: 0x81 first, then 0x82, 0x83 */
        int in_ep = 0;
        int ep_candidates[] = {0x81, 0x82, 0x83};
        for (int e = 0; e < 3; e++) {
            memset(&fs_open,0,sizeof(fs_open));
            fs_open.ep_index=0; fs_open.ep_no=ep_candidates[e];
            fs_open.max_bufsize=64; fs_open.max_frames=1;
            if (ioctl(fd,USB_FS_OPEN,&fs_open)==0) {
                in_ep = ep_candidates[e];
                gp_log("slot[%d] GameSir IN ep=0x%02x ok maxpkt=%u\n",
                       slot, in_ep, (unsigned)fs_open.max_packet_length);
                break;
            }
            gp_log("slot[%d] GameSir IN ep=0x%02x fail errno=%d\n",slot,ep_candidates[e],errno);
        }
        if (in_ep == 0) {
            notify("Ghostcontrol: GameSir IN endpoint open failed");
            goto uninit_exit;
        }

        buffers[0]=buf; lengths[0]=64;
        eps[0].ppBuffer=buffers; eps[0].pLength=lengths; eps[0].nFrames=1;
        eps[0].timeout=0; /* Infinite timeout: wait for incoming packet without aborting endpoint */
        eps[0].flags=USB_FS_FLAG_SINGLE_SHORT_OK|USB_FS_FLAG_MULTI_SHORT_OK;

        /* Try OUT endpoints: 0x01, 0x02 */
        memset(&fs_open,0,sizeof(fs_open));
        fs_open.ep_index=1; fs_open.ep_no=0x02; fs_open.max_bufsize=64; fs_open.max_frames=1;
        out_opened = (ioctl(fd,USB_FS_OPEN,&fs_open)==0) ? 1 : 0;
        if (!out_opened) {
            memset(&fs_open,0,sizeof(fs_open));
            fs_open.ep_index=1; fs_open.ep_no=0x01; fs_open.max_bufsize=64; fs_open.max_frames=1;
            out_opened = (ioctl(fd,USB_FS_OPEN,&fs_open)==0) ? 1 : 0;
        }
        gp_log("slot[%d] GameSir OUT opened=%d\n", slot, out_opened);

        goto main_loop;
    }

    /* ── Nintendo: two-pass ────────────────────────────────────────────── */
    fd = open_controller(dev_path, vid, pid);
    if (fd < 0) goto exit_slot;

    memset(eps,0,sizeof(eps)); memset(&init,0,sizeof(init));
    init.pEndpoints=eps; init.ep_index_max=1;
    if (ioctl(fd,USB_FS_INIT,&init)!=0){
        gp_log("slot[%d] Nintendo FS_INIT p1 fail\n",slot); close(fd); goto exit_slot;
    }
    { int i0=0,i1=1; ioctl(fd,USB_IFACE_DRIVER_DETACH,&i0); ioctl(fd,USB_IFACE_DRIVER_DETACH,&i1); }
    memset(&fs_open,0,sizeof(fs_open));
    fs_open.ep_index=0; fs_open.ep_no=0x81; fs_open.max_bufsize=64; fs_open.max_frames=1;
    if (ioctl(fd,USB_FS_OPEN,&fs_open)!=0){
        gp_log("slot[%d] Nintendo IN p1 fail errno=%d\n",slot,errno); goto uninit_exit;
    }
    gp_log("slot[%d] Nintendo p1 IN ok maxpkt=%u\n",slot,(unsigned)fs_open.max_packet_length);
    memset(&uninit,0,sizeof(uninit)); ioctl(fd,USB_FS_UNINIT,&uninit);
    close(fd); fd=-1;

    /* Pass 2: retry DETACH+OPEN up to 5 times to beat usb_hid0 re-attach
     * (real Switch Pro is claimed by PS5 native HID driver after probe releases it) */
    { int detach_try;
      for (detach_try = 0; detach_try < 5; detach_try++) {
        fd = open_controller(dev_path, vid, pid);
        if (fd < 0) goto exit_slot;
        { int i0=0,i1=1,i2=2;
          ioctl(fd,USB_IFACE_DRIVER_DETACH,&i0);
          ioctl(fd,USB_IFACE_DRIVER_DETACH,&i1);
          ioctl(fd,USB_IFACE_DRIVER_DETACH,&i2); }
        memset(eps,0,sizeof(eps)); memset(&init,0,sizeof(init));
        init.pEndpoints=eps; init.ep_index_max=2;
        if (ioctl(fd,USB_FS_INIT,&init)!=0){
            close(fd); fd=-1; usleep(50000); continue;
        }
        memset(&fs_open,0,sizeof(fs_open));
        fs_open.ep_index=0; fs_open.ep_no=0x81; fs_open.max_bufsize=64; fs_open.max_frames=1;
        if (ioctl(fd,USB_FS_OPEN,&fs_open)==0) break; /* claimed it */
        memset(&uninit,0,sizeof(uninit)); ioctl(fd,USB_FS_UNINIT,&uninit);
        close(fd); fd=-1;
        gp_log("slot[%d] Nintendo p2 OPEN retry %d errno=%d\n",slot,detach_try,errno);
        usleep(50000);
      }
      if (fd < 0) { gp_log("slot[%d] Nintendo p2 give up\n",slot); goto exit_slot; }
    }
    gp_log("slot[%d] Nintendo p2 IN ok maxpkt=%u\n",slot,(unsigned)fs_open.max_packet_length);
    if (fs_open.max_packet_length != 64){ gp_log("slot[%d] wrong maxpkt, reinit\n",slot); goto reinit; }

    buffers[0]=buf; lengths[0]=64;
    eps[0].ppBuffer=buffers; eps[0].pLength=lengths; eps[0].nFrames=1;
    eps[0].timeout=200; eps[0].flags=USB_FS_FLAG_SINGLE_SHORT_OK|USB_FS_FLAG_MULTI_SHORT_OK;

    /* 8BitDo uses ep=0x02; real Nintendo Switch Pro Controller uses ep=0x01 */
    memset(&fs_open,0,sizeof(fs_open));
    fs_open.ep_index=1; fs_open.ep_no=0x02; fs_open.max_bufsize=64; fs_open.max_frames=1;
    out_opened = (ioctl(fd,USB_FS_OPEN,&fs_open)==0) ? 1 : 0;
    if (!out_opened) {
        memset(&fs_open,0,sizeof(fs_open));
        fs_open.ep_index=1; fs_open.ep_no=0x01; fs_open.max_bufsize=64; fs_open.max_frames=1;
        out_opened = (ioctl(fd,USB_FS_OPEN,&fs_open)==0) ? 1 : 0;
        if (out_opened) gp_log("slot[%d] Nintendo OUT ep=0x01 (real Switch Pro)\n", slot);
    }
    gp_log("slot[%d] Nintendo OUT opened=%d\n", slot, out_opened);
    if (out_opened) {
        usb_send_cmd(fd,&eps[1],0x80,0x02); usleep(30000);
        usb_send_cmd(fd,&eps[1],0x80,0x04); usleep(50000);
        gp_log("slot[%d] Nintendo [80 02]+[80 04] sent\n", slot);
    }

main_loop: ;
    int hs_state = HS_WAIT_81_01;
    uint8_t nintendo_seq = 1;

    while (1) {
        memset(buf,0,64);
        buffers[0]=buf; lengths[0]=64;
        eps[0].ppBuffer=buffers; eps[0].pLength=lengths;
        eps[0].aFrames=0; eps[0].status=0;

        memset(&start,0,sizeof(start)); start.ep_index=0;
        if (ioctl(fd, USB_FS_START, &start) != 0) {
            int start_errno = errno;
            if (start_errno == EBUSY) {
                memset(&stop, 0, sizeof(stop)); stop.ep_index = 0; ioctl(fd, USB_FS_STOP, &stop);
                usleep(5000);
            } else if (start_errno == ENXIO || start_errno == ENOTTY) {
                gp_log("slot[%d] START errno=%d — device gone\n", slot, start_errno);
                goto reinit;
            } else if (is_nacon) {
                gp_log("slot[%d] Nacon START retry errno=%d\n", slot, start_errno);
                usleep(5000);
            } else {
                gp_log("slot[%d] START fatal errno=%d\n", slot, start_errno);
                goto reinit;
            }
            continue;
        }

        int ok = 0, cerr = 0, complete_status = 0;
        while (1) {
            memset(&complete, 0, sizeof(complete)); complete.ep_index = 0;
            if (ioctl(fd, USB_FS_COMPLETE, &complete) == 0) {
                ok = 1;
                complete_status = eps[0].status;
                break;
            }
            cerr = errno;
            if (cerr == ENXIO || cerr == ENOTTY || cerr == EBADF) {
                gp_log("slot[%d] COMPLETE errno=%d — gone\n", slot, cerr);
                goto reinit;
            }
            if (cerr != EBUSY) {
                if (!is_nacon) gp_log("slot[%d] COMPLETE errno=%d\n", slot, cerr);
                break;
            }
            usleep(1000);
        }
        if (!ok) {
            memset(&stop, 0, sizeof(stop)); stop.ep_index = 0; ioctl(fd, USB_FS_STOP, &stop);
            if (is_nacon) usleep(5000);
            continue;
        }
        if (is_nacon && complete_status != 0) {
            memset(&stop, 0, sizeof(stop)); stop.ep_index = 0; ioctl(fd, USB_FS_STOP, &stop);
            usleep(5000);
            continue;
        }
        if (lengths[0] < 1) continue;


        uint32_t len = lengths[0];

        ScePadData pad; memset(&pad,0,sizeof(pad)); pad.quat.w=1.0f;
        int injected = 0;

        if (is_xbox) {
            injected = xbox_handle_packet(fd, eps, buf, len, &pad);
        } else if (is_nacon) {
            if (buf[0] == 0x01 && len >= 10) { parse_ps4(buf, &pad); injected = 1; }
        } else if (is_gamesir) {
            injected = xbox360_handle_packet(fd, eps, buf, len, &pad);
        } else {
            injected = nintendo_handle_packet(fd, eps, buf, len, &hs_state, &nintendo_seq, &pad);
        }


        if (injected > 0) {
            usb_ready_notified = 1;
            /* First real button press confirms the assignment — release the gate
             * so the manager can start the next controller's dialog. */
            if (!g_slots[slot].confirmed && pad.buttons != 0) {
                g_slots[slot].confirmed = 1;
                if (g_assign_slot == slot) g_assign_slot = -1;
                gp_log("slot[%d] assignment confirmed (button press)\n", slot);
            }
            pthread_mutex_lock(&g_slots[slot].pad_lock);
            g_slots[slot].last_pad = pad;
            g_slots[slot].has_data = 1;
            pthread_mutex_unlock(&g_slots[slot].pad_lock);
        }
    }

reinit:
    if (usb_ready_notified) { notify("Ghostcontrol: slot[%d] controller disconnected", slot); usb_ready_notified=0; }
    memset(&stop,0,sizeof(stop)); stop.ep_index=0; ioctl(fd,USB_FS_STOP,&stop);
    if (out_opened) {
        memset(&fs_close,0,sizeof(fs_close)); fs_close.ep_index=1; ioctl(fd,USB_FS_CLOSE,&fs_close);
        out_opened=0;
    }
    memset(&fs_close,0,sizeof(fs_close)); fs_close.ep_index=0; ioctl(fd,USB_FS_CLOSE,&fs_close);
uninit_exit:
    memset(&uninit,0,sizeof(uninit)); ioctl(fd,USB_FS_UNINIT,&uninit);
    close(fd); fd=-1;

exit_slot:
    gp_log("slot[%d] USB thread exiting — freeing slot\n", slot);
    pthread_mutex_lock(&g_slots[slot].pad_lock);
    int32_t old_h = g_slots[slot].handle;
    g_slots[slot].handle    = -1;
    g_slots[slot].vdi_ready = 0;
    g_slots[slot].has_data  = 0;
    pthread_mutex_unlock(&g_slots[slot].pad_lock);

    if (old_h >= 0) {
        scePadVirtualDeviceDeleteDevice(old_h);
    }

    pthread_mutex_lock(&g_slot_lock);
    g_slots[slot].usb_active= 0;
    g_slots[slot].dev_path[0] = '\0';
    pthread_mutex_unlock(&g_slot_lock);
    return NULL;
}

/* ── Controller manager thread ────────────────────────────────────────── */
static void *controller_manager_thread(void *arg) {
    (void)arg;
    int scan = 0;
    gp_log("Manager thread started (MAX_SLOTS=%d)\n", MAX_SLOTS);

    while (1) {
        enumerate_ugen_paths();
        for (int i = 0; i < g_n_ugen_paths; i++) {
            const char *path = g_ugen_paths[i];

            /* Serialize assignment: if a controller is still awaiting the user's
             * button press to confirm its dialog, do not start another one. */
            if (g_assign_slot >= 0) break;

            /* Skip if already claimed by an active slot */
            int busy = 0;
            pthread_mutex_lock(&g_slot_lock);
            for (int s = 0; s < MAX_SLOTS; s++) {
                if (g_slots[s].usb_active && strcmp(g_slots[s].dev_path, path) == 0) {
                    busy = 1; break;
                }
            }
            pthread_mutex_unlock(&g_slot_lock);
            if (busy) continue;

            /* Try to identify controller */
            uint16_t vid=0, pid=0;
            if (!probe_one_path(path, &vid, &pid)) continue;

            const char *name = controller_name(vid, pid);
            if (!name) continue;

            /* Find free slot */
            int slot = -1;
            pthread_mutex_lock(&g_slot_lock);
            for (int s = 0; s < MAX_SLOTS; s++) {
                if (g_slots[s].handle < 0 && !g_slots[s].usb_active) { slot=s; break; }
            }
            pthread_mutex_unlock(&g_slot_lock);

            if (slot < 0) {
                if ((scan % 5) == 0) gp_log("manager: all %d slots full\n", MAX_SLOTS);
                continue;
            }

            gp_log("manager: %s (%04x:%04x) at %s → slot[%d]\n",
                   name, vid, pid, path, slot);
            notify("Ghostcontrol: %s detected — assign user on screen", name);

            /* Claim the slot path before VDA so manager skips it if we retry.
             * Set the assignment gate — released when user confirms (button press). */
            pthread_mutex_lock(&g_slot_lock);
            strncpy(g_slots[slot].dev_path, path, sizeof(g_slots[slot].dev_path)-1);
            g_slots[slot].usb_active = 1; /* tentatively claimed */
            g_slots[slot].confirmed  = 0;
            g_slots[slot].vid = vid;
            g_slots[slot].pid = pid;
            pthread_mutex_unlock(&g_slot_lock);
            g_assign_slot = slot;

            /* Create VDA and force_bind (shows PS5 assignment dialog) */
            int32_t handle = create_vda_for_slot(slot);
            if (handle < 0) {
                gp_log("manager: slot[%d] VDA failed — releasing\n", slot);
                pthread_mutex_lock(&g_slot_lock);
                g_slots[slot].usb_active = 0;
                g_slots[slot].dev_path[0] = '\0';
                g_slots[slot].handle = -1;
                pthread_mutex_unlock(&g_slot_lock);
                g_assign_slot = -1;
                continue;
            }

            pthread_mutex_lock(&g_slots[slot].pad_lock);
            pthread_mutex_lock(&g_slot_lock);
            g_slots[slot].handle       = handle;
            g_slots[slot].vdi_ready    = 1;
            g_slots[slot].inject_count = 0;
            g_slots[slot].has_data     = 0;
            pthread_mutex_unlock(&g_slot_lock);
            pthread_mutex_unlock(&g_slots[slot].pad_lock);

            /* Launch USB reader thread */
            usb_thread_arg_t *targ = malloc(sizeof(*targ));
            if (!targ) {
                gp_log("manager: malloc fail for slot[%d]\n", slot);
                scePadVirtualDeviceDeleteDevice(handle);
                pthread_mutex_lock(&g_slot_lock);
                g_slots[slot].handle=-1; g_slots[slot].vdi_ready=0;
                g_slots[slot].usb_active=0; g_slots[slot].dev_path[0]='\0';
                pthread_mutex_unlock(&g_slot_lock);
                g_assign_slot = -1;
                continue;
            }
            targ->slot = slot;
            strncpy(targ->dev_path, path, sizeof(targ->dev_path)-1);
            targ->vid=vid; targ->pid=pid;

            pthread_t tid;
            if (pthread_create(&tid, NULL, usb_hid_thread, targ) != 0) {
                gp_log("manager: pthread_create fail slot[%d]\n", slot);
                free(targ);
                scePadVirtualDeviceDeleteDevice(handle);
                pthread_mutex_lock(&g_slot_lock);
                g_slots[slot].handle=-1; g_slots[slot].vdi_ready=0;
                g_slots[slot].usb_active=0; g_slots[slot].dev_path[0]='\0';
                pthread_mutex_unlock(&g_slot_lock);
                g_assign_slot = -1;
            } else {
                pthread_detach(tid);
                gp_log("manager: slot[%d] USB thread started handle=0x%x\n",
                       slot, (uint32_t)handle);
                notify("Ghostcontrol: slot[%d] ready — press a button to assign", slot);
            }
            /* One controller per scan pass — assignment gate blocks the rest
             * until the user confirms this one with a button press. */
            break;
        }

        /* Assignment timeout: if the user never presses a button, release the
         * gate after ~30s so the queue does not stall forever. */
        static int assign_wait = 0;
        if (g_assign_slot >= 0) {
            if (++assign_wait > 15) {  /* 15 * 2s = 30s */
                gp_log("manager: assignment timeout slot[%d] — releasing gate\n", g_assign_slot);
                g_assign_slot = -1;
                assign_wait = 0;
            }
        } else {
            assign_wait = 0;
        }

        scan++;
        if ((scan % 5) == 0) {
            /* Log active slots every 10s */
            int active = 0;
            for (int s = 0; s < MAX_SLOTS; s++)
                if (g_slots[s].usb_active) active++;
            if (active == 0 && (scan % 10) == 0)
                gp_log("manager: scan #%d — no controllers\n", scan);
        }
        usleep(2000000);
    }
    return NULL;
}

/* ── Credential elevation ─────────────────────────────────────────────── */
static void elevate_credentials(void) {
    pid_t p = getpid();
    uint8_t caps[16]; memset(caps,0xff,sizeof(caps));
    kernel_set_ucred_authid(p, 0x3800000000010003l);
    kernel_set_ucred_caps(p, caps);
}

/* ── main ─────────────────────────────────────────────────────────────── */
int main(void) {
    int32_t userId=-1, fgUser=-1; int ret;

    /* Hold the lock for the lifetime of the process. A saved PID from an
     * earlier boot may now belong to an unrelated process. */
    mkdir(LOG_DIR, 0755);
    int pid_fd = open(PID_PATH, O_WRONLY | O_CREAT | O_CLOEXEC, 0600);
    if (pid_fd < 0 || flock(pid_fd, LOCK_EX | LOCK_NB) < 0) {
        fprintf(stderr, "Ghostcontrol: cannot lock %s: %s\n", PID_PATH, strerror(errno));
        if (pid_fd >= 0) close(pid_fd);
        return 1;
    }

    ghostpad_status_log_reset();
    gp_log("Ghost-Control v5 starting — %d slots\n", MAX_SLOTS);
    notify("Ghostcontrol by StonedModder — plug in controllers now");

    char pid_text[16];
    int pid_len = snprintf(pid_text, sizeof(pid_text), "%d", getpid());
    if (ftruncate(pid_fd, 0) < 0 || write(pid_fd, pid_text, pid_len) != pid_len)
        gp_log("could not write PID file\n");

    /* Init slots */
    for (int s = 0; s < MAX_SLOTS; s++) {
        g_slots[s].handle     = -1;
        g_slots[s].vdi_ready  = 0;
        g_slots[s].usb_active = 0;
        g_slots[s].confirmed  = 0;
        g_slots[s].has_data   = 0;
        g_slots[s].dev_path[0]= '\0';
        pthread_mutex_init(&g_slots[s].pad_lock, NULL);
    }
    g_assign_slot = -1;

    sceUserServiceInitialize(NULL);
    sceUserServiceGetInitialUser(&userId);
    sceUserServiceGetForegroundUser(&fgUser);
    gp_log("userId=0x%08x fgUser=0x%08x\n", (uint32_t)userId, (uint32_t)fgUser);
    g_inject_uid = (fgUser > 0) ? fgUser : userId;
    if ((uint32_t)userId<0x10000000u||(uint32_t)userId>0x1000000Fu) userId=0x10000000;
    gp_log("inject_uid=0x%08x\n", (uint32_t)g_inject_uid);

    elevate_credentials();

    ret=scePadInit(); gp_log("scePadInit: 0x%08x\n", ret);
    ret=scePadSetProcessPrivilege(1); gp_log("scePadSetProcessPrivilege: 0x%08x\n", ret);

    /* Start klog capture thread first — must be running before any VDA call */
    pthread_t klog_tid;
    if (pthread_create(&klog_tid, NULL, klog_capture_thread, NULL)==0) {
        pthread_detach(klog_tid);
        gp_log("klog thread started\n");
    }
    usleep(300000); /* let klog thread connect before first VDA */

    /* Start controller manager — handles all detection, VDA creation, USB threads */
    pthread_t mgr_tid;
    if (pthread_create(&mgr_tid, NULL, controller_manager_thread, NULL)==0) {
        pthread_detach(mgr_tid);
        gp_log("Manager thread started\n");
    }

    /* Start continuous VDI injection thread (250Hz) */
    pthread_t inj_tid;
    if (pthread_create(&inj_tid, NULL, vdi_inject_thread, NULL)==0) {
        pthread_detach(inj_tid);
        gp_log("VDI inject thread started\n");
    }

    /* Keep-alive */
    uint32_t tick = 0;
    while (1) {
        usleep(1000000);
        tick++;
        if (tick % 10 == 0) {
            int active = 0;
            for (int s = 0; s < MAX_SLOTS; s++) if (g_slots[s].usb_active) active++;
            gp_log("alive tick=%u active_slots=%d\n", tick, active);
        }
    }
    return 0;
}
