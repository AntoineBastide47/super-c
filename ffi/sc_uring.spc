// Direct Linux `io_uring` kernel ABI substrate: zero external libraries, calling `io_uring_setup`,
// `io_uring_enter`, and `io_uring_register` through libc `syscall` and `mmap`. Import with
// `@platform(linux) import sc_uring;`.
//
// Everything here matches `include/uapi/linux/io_uring.h` (little-endian x86_64 and aarch64). Ring
// ownership is single-thread per `Uring` handle (matching `IORING_SETUP_SINGLE_ISSUER` and
// `IORING_SETUP_DEFER_TASKRUN`); cross-thread wakes go through the ring's `eventfd`.

@platform(linux)
import atomic;
@platform(linux)
import errno;
@platform(linux)
import stdlib;
@platform(linux)
import unistd;

// ---- Linux syscalls and mmap -----------------------------------------------------------------------------

@platform(linux)
extern "C" {
    fn syscall(number: stdlib::c_long, ...) stdlib::c_long;
}

@platform(linux)
extern "C" "sys/mman.h" {
    fn mmap(addr: *mut void, len: usize, prot: i32, flags: i32, fd: i32, off: i64) *mut void;
    fn munmap(addr: *mut void, len: usize) i32;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_SHARED: i32 = 1;
    const MAP_PRIVATE: i32 = 2;
    @import("MAP_ANONYMOUS")
    const MAP_ANON: i32 = 0x20;
}

@platform(linux)
const MAP_POPULATE: i32 = 0x8000;

@platform(linux)
extern "C" "sys/eventfd.h" {
    fn eventfd(initval: u32, flags: i32) i32;
    const EFD_NONBLOCK: i32 = 0x800;
    const EFD_CLOEXEC: i32 = 0x80000;
}

@platform(linux)
extern "C" "errno.h" {
    const EINTR: i32 = 4;
    const EAGAIN: i32 = 11;
    const EINVAL: i32 = 22;
    const ENOSYS: i32 = 38;
    const EPERM: i32 = 1;
    const ETIME: i32 = 62;
    const ECANCELED: i32 = 125;
}

// Unified Linux syscall numbers (asm-generic, identical on x86_64 and aarch64 since Linux 5.1).
@platform(linux)
const SYS_IO_URING_SETUP: stdlib::c_long = 425;
@platform(linux)
const SYS_IO_URING_ENTER: stdlib::c_long = 426;
@platform(linux)
const SYS_IO_URING_REGISTER: stdlib::c_long = 427;

// ---- io_uring UAPI constants -----------------------------------------------------------------------------

@platform(linux)
pub const IORING_OFF_SQ_RING: i64 = 0;
@platform(linux)
pub const IORING_OFF_CQ_RING: i64 = 0x8000000;
@platform(linux)
pub const IORING_OFF_SQES: i64 = 0x10000000;

// Setup flags.
@platform(linux)
pub const IORING_SETUP_CQSIZE: u32 = 1u32 << 3;
@platform(linux)
pub const IORING_SETUP_CLAMP: u32 = 1u32 << 4;
@platform(linux)
pub const IORING_SETUP_SUBMIT_ALL: u32 = 1u32 << 7;
@platform(linux)
pub const IORING_SETUP_COOP_TASKRUN: u32 = 1u32 << 8;
@platform(linux)
pub const IORING_SETUP_TASKRUN_FLAG: u32 = 1u32 << 9;
@platform(linux)
pub const IORING_SETUP_SINGLE_ISSUER: u32 = 1u32 << 12;
@platform(linux)
pub const IORING_SETUP_DEFER_TASKRUN: u32 = 1u32 << 13;

// Feature flags reported by the kernel in `IoUringParams.features`.
@platform(linux)
pub const IORING_FEAT_SINGLE_MMAP: u32 = 1u32 << 0;
@platform(linux)
pub const IORING_FEAT_NODROP: u32 = 1u32 << 1;
@platform(linux)
pub const IORING_FEAT_SUBMIT_STABLE: u32 = 1u32 << 2;
@platform(linux)
pub const IORING_FEAT_FAST_POLL: u32 = 1u32 << 5;
@platform(linux)
pub const IORING_FEAT_EXT_ARG: u32 = 1u32 << 8;

// `io_uring_enter` flags.
@platform(linux)
pub const IORING_ENTER_GETEVENTS: u32 = 1u32 << 0;
@platform(linux)
pub const IORING_ENTER_SQ_WAKEUP: u32 = 1u32 << 1;
@platform(linux)
pub const IORING_ENTER_EXT_ARG: u32 = 1u32 << 3;

// SQ ring flags.
@platform(linux)
pub const IORING_SQ_NEED_WAKEUP: u32 = 1u32 << 0;
@platform(linux)
pub const IORING_SQ_CQ_OVERFLOW: u32 = 1u32 << 1;
@platform(linux)
pub const IORING_SQ_TASKRUN: u32 = 1u32 << 2;

// SQE flags.
@platform(linux)
pub const IOSQE_FIXED_FILE: u8 = 1u8 << 0;
@platform(linux)
pub const IOSQE_IO_DRAIN: u8 = 1u8 << 1;
@platform(linux)
pub const IOSQE_IO_LINK: u8 = 1u8 << 2;
@platform(linux)
pub const IOSQE_ASYNC: u8 = 1u8 << 4;
@platform(linux)
pub const IOSQE_BUFFER_SELECT: u8 = 1u8 << 5;

// CQE flags.
@platform(linux)
pub const IORING_CQE_F_BUFFER: u32 = 1u32 << 0;
@platform(linux)
pub const IORING_CQE_F_MORE: u32 = 1u32 << 1;
@platform(linux)
pub const IORING_CQE_F_SOCK_NONEMPTY: u32 = 1u32 << 2;
@platform(linux)
pub const IORING_CQE_F_NOTIF: u32 = 1u32 << 3;
@platform(linux)
pub const IORING_CQE_BUFFER_SHIFT: u32 = 16;

// Opcodes (`enum io_uring_op`).
@platform(linux)
pub const IORING_OP_NOP: u8 = 0;
@platform(linux)
pub const IORING_OP_READV: u8 = 1;
@platform(linux)
pub const IORING_OP_WRITEV: u8 = 2;
@platform(linux)
pub const IORING_OP_FSYNC: u8 = 3;
@platform(linux)
pub const IORING_OP_READ_FIXED: u8 = 4;
@platform(linux)
pub const IORING_OP_WRITE_FIXED: u8 = 5;
@platform(linux)
pub const IORING_OP_POLL_ADD: u8 = 6;
@platform(linux)
pub const IORING_OP_POLL_REMOVE: u8 = 7;
@platform(linux)
pub const IORING_OP_TIMEOUT: u8 = 11;
@platform(linux)
pub const IORING_OP_TIMEOUT_REMOVE: u8 = 12;
@platform(linux)
pub const IORING_OP_ACCEPT: u8 = 13;
@platform(linux)
pub const IORING_OP_ASYNC_CANCEL: u8 = 14;
@platform(linux)
pub const IORING_OP_CONNECT: u8 = 16;
@platform(linux)
pub const IORING_OP_OPENAT: u8 = 18;
@platform(linux)
pub const IORING_OP_CLOSE: u8 = 19;
@platform(linux)
pub const IORING_OP_STATX: u8 = 21;
@platform(linux)
pub const IORING_OP_READ: u8 = 22;
@platform(linux)
pub const IORING_OP_WRITE: u8 = 23;
@platform(linux)
pub const IORING_OP_SEND: u8 = 26;
@platform(linux)
pub const IORING_OP_RECV: u8 = 27;
@platform(linux)
pub const IORING_OP_SPLICE: u8 = 30;
@platform(linux)
pub const IORING_OP_SEND_ZC: u8 = 47;

// Operation-specific flags.
@platform(linux)
pub const IORING_FSYNC_DATASYNC: u32 = 1u32 << 0;
@platform(linux)
pub const IORING_POLL_ADD_MULTI: u32 = 1u32 << 0;
@platform(linux)
pub const IORING_ACCEPT_MULTISHOT: u16 = 1u16 << 0;
@platform(linux)
pub const IORING_RECVSEND_POLL_FIRST: u16 = 1u16 << 0;
@platform(linux)
pub const IORING_RECV_MULTISHOT: u16 = 1u16 << 1;
@platform(linux)
pub const IORING_ASYNC_CANCEL_ALL: u32 = 1u32 << 0;
@platform(linux)
pub const IORING_ASYNC_CANCEL_FD: u32 = 1u32 << 1;
@platform(linux)
pub const IORING_ASYNC_CANCEL_ANY: u32 = 1u32 << 2;
@platform(linux)
pub const IORING_ASYNC_CANCEL_FD_FIXED: u32 = 1u32 << 3;
@platform(linux)
pub const IO_URING_OP_SUPPORTED: u16 = 1u16 << 0;

// `io_uring_register` opcodes.
@platform(linux)
pub const IORING_REGISTER_BUFFERS: u32 = 0;
@platform(linux)
pub const IORING_UNREGISTER_BUFFERS: u32 = 1;
@platform(linux)
pub const IORING_REGISTER_FILES: u32 = 2;
@platform(linux)
pub const IORING_UNREGISTER_FILES: u32 = 3;
@platform(linux)
pub const IORING_REGISTER_FILES_UPDATE: u32 = 6;
@platform(linux)
pub const IORING_REGISTER_PROBE: u32 = 8;
@platform(linux)
pub const IORING_REGISTER_PBUF_RING: u32 = 22;
@platform(linux)
pub const IORING_UNREGISTER_PBUF_RING: u32 = 23;

// Poll event masks (Linux `POLLIN` / `POLLOUT` / `POLLERR` / `POLLHUP`).
@platform(linux)
pub const POLLIN_MASK: u32 = 0x0001;
@platform(linux)
pub const POLLOUT_MASK: u32 = 0x0004;
@platform(linux)
pub const POLLERR_MASK: u32 = 0x0008;
@platform(linux)
pub const POLLHUP_MASK: u32 = 0x0010;

// Socket flags for `IORING_OP_ACCEPT` / `IORING_OP_SEND` / `IORING_OP_RECV`.
@platform(linux)
pub const SOCK_NONBLOCK: u32 = 0x800;
@platform(linux)
pub const SOCK_CLOEXEC: u32 = 0x80000;
@platform(linux)
pub const MSG_NOSIGNAL: u32 = 0x4000;
@platform(linux)
pub const AT_FDCWD: i32 = -100;
@platform(linux)
pub const AT_EMPTY_PATH: u32 = 0x1000;
@platform(linux)
pub const STATX_BASIC_STATS: u32 = 0x000007ff;

// ---- Kernel UAPI structs ---------------------------------------------------------------------------------

@platform(linux)
@no_const
@ordered
pub struct IoSqringOffsets {
    pub head: u32,
    pub tail: u32,
    pub ring_mask: u32,
    pub ring_entries: u32,
    pub flags: u32,
    pub dropped: u32,
    pub array: u32,
    pub resv1: u32,
    pub user_addr: u64,
}

@platform(linux)
@no_const
@ordered
pub struct IoCqringOffsets {
    pub head: u32,
    pub tail: u32,
    pub ring_mask: u32,
    pub ring_entries: u32,
    pub overflow: u32,
    pub cqes: u32,
    pub flags: u32,
    pub resv1: u32,
    pub user_addr: u64,
}

@platform(linux)
@no_const
@ordered
pub struct IoUringParams {
    pub sq_entries: u32,
    pub cq_entries: u32,
    pub flags: u32,
    pub sq_thread_cpu: u32,
    pub sq_thread_idle: u32,
    pub features: u32,
    pub wq_fd: u32,
    pub resv: [u32; 3],
    pub sq_off: IoSqringOffsets,
    pub cq_off: IoCqringOffsets,
}

@platform(linux)
@no_const
@ordered
pub struct IoUringSqe {
    pub opcode: u8,
    pub flags: u8,
    pub ioprio: u16,
    pub fd: i32,
    pub off: u64,
    pub addr: u64,
    pub len: u32,
    pub op_flags: u32,
    pub user_data: u64,
    pub buf_index: u16,
    pub personality: u16,
    pub splice_fd_in: i32,
    pub addr3: u64,
    pub pad2: u64,
}

@platform(linux)
@no_const
@ordered
pub struct IoUringCqe {
    pub user_data: u64,
    pub res: i32,
    pub flags: u32,
}

@platform(linux)
@no_const
@ordered
pub struct KernelTimespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

@platform(linux)
@no_const
@ordered
pub struct IoUringGeteventsArg {
    pub sigmask: u64,
    pub sigmask_sz: u32,
    pub pad: u32,
    pub ts: u64,
}

@platform(linux)
@no_const
@ordered
pub struct Iovec {
    pub iov_base: *mut void,
    pub iov_len: usize,
}

@platform(linux)
@no_const
@ordered
pub struct IoUringBufReg {
    pub ring_addr: u64,
    pub ring_entries: u32,
    pub bgid: u16,
    pub flags: u16,
    pub resv: [u64; 3],
}

@platform(linux)
@no_const
@ordered
pub struct IoUringBuf {
    pub addr: u64,
    pub len: u32,
    pub bid: u16,
    pub resv: u16,
}

// Header overlay at entry 0 of a provided buffer ring (`struct io_uring_buf_ring` union header):
// `tail` sits at byte offset 14 (matching `resv` of entry 0).
@platform(linux)
@no_const
@ordered
pub struct IoUringBufRingHeader {
    pub resv1: u64,
    pub resv2: u32,
    pub resv3: u16,
    pub tail: u16,
}

@platform(linux)
@no_const
@ordered
pub struct IoUringProbeOp {
    pub op: u8,
    pub resv: u8,
    pub flags: u16,
    pub resv2: u32,
}

@platform(linux)
@no_const
@ordered
pub struct IoUringProbe {
    pub last_op: u8,
    pub ops_len: u8,
    pub resv: u16,
    pub resv2: [u32; 3],
    pub ops: [IoUringProbeOp; 64],
}

@platform(linux)
@no_const
@ordered
pub struct IoUringFilesUpdate {
    pub offset: u32,
    pub resv: u32,
    pub fds: u64,
}

// Linux `struct statx` (256 bytes); `stx_size` is at byte offset 40.
@platform(linux)
@no_const
@ordered
pub struct StatxBuf {
    pub stx_mask: u32,
    pub stx_blksize: u32,
    pub stx_attributes: u64,
    pub stx_nlink: u32,
    pub stx_uid: u32,
    pub stx_gid: u32,
    pub stx_mode: u16,
    pub spare0: u16,
    pub stx_ino: u64,
    pub stx_size: u64,
    pub stx_blocks: u64,
    pub stx_attributes_mask: u64,
    pub rest: [u64; 24],
}

@platform(linux)
static_assert(sizeof(IoSqringOffsets) == 40, "IoSqringOffsets ABI mismatch");
@platform(linux)
static_assert(sizeof(IoCqringOffsets) == 40, "IoCqringOffsets ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringParams) == 120, "IoUringParams ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringSqe) == 64, "IoUringSqe ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringCqe) == 16, "IoUringCqe ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringGeteventsArg) == 24, "IoUringGeteventsArg ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringBufReg) == 40, "IoUringBufReg ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringBuf) == 16, "IoUringBuf ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringBufRingHeader) == 16, "IoUringBufRingHeader ABI mismatch");
@platform(linux)
static_assert(sizeof(IoUringProbeOp) == 8, "IoUringProbeOp ABI mismatch");
@platform(linux)
static_assert(sizeof(StatxBuf) == 256, "StatxBuf ABI mismatch");

// ---- Raw syscall wrappers --------------------------------------------------------------------------------

@platform(linux)
pub unsafe fn sys_setup(entries: u32, p: *mut IoUringParams) i32 {
    return (unsafe syscall(SYS_IO_URING_SETUP, entries as stdlib::c_long, p)) as i32;
}

@platform(linux)
pub unsafe fn sys_enter(fd: i32, to_submit: u32, min_complete: u32, flags: u32, arg: *const void, argsz: usize) i32 {
    return (unsafe syscall(
        SYS_IO_URING_ENTER,
        fd as stdlib::c_long,
        to_submit as stdlib::c_long,
        min_complete as stdlib::c_long,
        flags as stdlib::c_long,
        arg,
        argsz as stdlib::c_long,
    )) as i32;
}

@platform(linux)
pub unsafe fn sys_register(fd: i32, opcode: u32, arg: *const void, nr_args: u32) i32 {
    return (unsafe syscall(
        SYS_IO_URING_REGISTER,
        fd as stdlib::c_long,
        opcode as stdlib::c_long,
        arg,
        nr_args as stdlib::c_long,
    )) as i32;
}

// ---- Mapped ring handle ----------------------------------------------------------------------------------

/// Kernel capability bitmask discovered once at probe time.
@platform(linux)
pub const CAP_AVAILABLE: u32 = 1u32 << 0;
@platform(linux)
pub const CAP_SINGLE_ISSUER: u32 = 1u32 << 1;
@platform(linux)
pub const CAP_DEFER_TASKRUN: u32 = 1u32 << 2;
@platform(linux)
pub const CAP_COOP_TASKRUN: u32 = 1u32 << 3;
@platform(linux)
pub const CAP_EXT_ARG: u32 = 1u32 << 4;
@platform(linux)
pub const CAP_NODROP: u32 = 1u32 << 5;
@platform(linux)
pub const CAP_FAST_POLL: u32 = 1u32 << 6;
@platform(linux)
pub const CAP_PBUF_RING: u32 = 1u32 << 7;
@platform(linux)
pub const CAP_SEND_ZC: u32 = 1u32 << 8;
@platform(linux)
pub const CAP_SPLICE: u32 = 1u32 << 9;
@platform(linux)
pub const CAP_OPENAT: u32 = 1u32 << 10;
@platform(linux)
pub const CAP_STATX: u32 = 1u32 << 11;
@platform(linux)
pub const CAP_MULTISHOT: u32 = 1u32 << 12;

/// One mapped `io_uring` instance with its own `eventfd` for cross-thread wakeups.
@platform(linux)
@no_const
pub struct Uring {
    pub ring_fd: i32,
    pub wake_efd: i32,
    pub features: u32,
    pub setup_flags: u32,
    pub caps: u32,
    pub single_mmap: u8,
    pub wake_armed: u8,
    pub pad0: u16,
    pub wake_pending: i32, // atomic: coalesces cross-thread eventfd writes
    pub sq_ring_ptr: *mut u8,
    pub sq_ring_sz: usize,
    pub cq_ring_ptr: *mut u8,
    pub cq_ring_sz: usize,
    pub sqes: *mut IoUringSqe,
    pub sqes_sz: usize,
    pub sq_head: *mut u32,
    pub sq_tail: *mut u32,
    pub sq_mask: u32,
    pub sq_entries: u32,
    pub sq_flags: *mut u32,
    pub sq_array: *mut u32,
    pub cq_head: *mut u32,
    pub cq_tail: *mut u32,
    pub cq_mask: u32,
    pub cq_entries: u32,
    pub cqes: *mut IoUringCqe,
    pub sq_local_tail: u32,
    pub pending_sqes: u32,
    pub wake_buf: u64, // target for reading wake_efd counter
}

@platform(linux)
fn map_failed(p: *mut void) bool {
    return p as usize == (-1isize) as usize;
}

/// Probe the running Linux kernel for `io_uring` support and opcode/feature capabilities. Returns 0 if
/// `io_uring` is unavailable (`ENOSYS`, `EPERM`, or setup failure).
@platform(linux)
pub unsafe fn sc_uring_probe_caps() u32 {
    let mut caps: u32 = 0;
    let mut p = unsafe Reflect::zeroed::<IoUringParams>();
    let mut fd: i32 = -1;
    // Try newest optimal single-issuer + deferred taskrun flags first (Linux 6.0+).
    p.flags = IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_COOP_TASKRUN;
    fd = unsafe sys_setup(8, &mut p);
    if fd >= 0 {
        caps = caps | CAP_SINGLE_ISSUER | CAP_DEFER_TASKRUN | CAP_COOP_TASKRUN;
    } else {
        let e = errno::errno();
        if e == ENOSYS || e == EPERM {
            return 0;
        }
        p = unsafe Reflect::zeroed::<IoUringParams>();
        p.flags = IORING_SETUP_COOP_TASKRUN;
        fd = unsafe sys_setup(8, &mut p);
        if fd >= 0 {
            caps = caps | CAP_COOP_TASKRUN;
        } else {
            p = unsafe Reflect::zeroed::<IoUringParams>();
            fd = unsafe sys_setup(8, &mut p);
            if fd < 0 {
                return 0;
            }
        }
    }
    caps = caps | CAP_AVAILABLE;
    if (p.features & IORING_FEAT_EXT_ARG) != 0 {
        caps = caps | CAP_EXT_ARG;
    }
    if (p.features & IORING_FEAT_NODROP) != 0 {
        caps = caps | CAP_NODROP;
    }
    if (p.features & IORING_FEAT_FAST_POLL) != 0 {
        caps = caps | CAP_FAST_POLL;
    }
    // Query supported opcodes via IORING_REGISTER_PROBE.
    let pr = unsafe Reflect::zeroed::<IoUringProbe>();
    if unsafe sys_register(fd, IORING_REGISTER_PROBE, (&pr) as *const IoUringProbe, 64) == 0 {
        let lim = pr.last_op as usize + 1;
        let n = if lim < 64 {
            lim
        } else {
            64
        };
        if IORING_OP_OPENAT as usize < n && (pr.ops[IORING_OP_OPENAT as usize].flags & IO_URING_OP_SUPPORTED) != 0 {
            caps = caps | CAP_OPENAT;
        }
        if IORING_OP_STATX as usize < n && (pr.ops[IORING_OP_STATX as usize].flags & IO_URING_OP_SUPPORTED) != 0 {
            caps = caps | CAP_STATX;
        }
        if IORING_OP_SPLICE as usize < n && (pr.ops[IORING_OP_SPLICE as usize].flags & IO_URING_OP_SUPPORTED) != 0 {
            caps = caps | CAP_SPLICE;
        }
        if IORING_OP_SEND_ZC as usize < n && (pr.ops[IORING_OP_SEND_ZC as usize].flags & IO_URING_OP_SUPPORTED) != 0 {
            caps = caps | CAP_SEND_ZC;
        }
        // Multishot accept/recv and provided buffer rings shipped in Linux 5.19+, alongside COOP_TASKRUN.
        if (caps & CAP_COOP_TASKRUN) != 0 {
            caps = caps | CAP_PBUF_RING | CAP_MULTISHOT;
        }
    }
    let _ = unsafe unistd::close(fd);
    return caps;
}

/// Create and mmap a new `Uring` with `sq_entries` SQ slots (power of two) and `cq_entries` CQ slots.
/// Must be called on the thread that will own and issue to the ring when `CAP_SINGLE_ISSUER` is active.
@platform(linux)
pub unsafe fn sc_uring_init(r: *mut Uring, sq_entries: u32, cq_entries: u32, caps: u32) i32 {
    unsafe {
        *r = Reflect::zeroed::<Uring>();
        (*r).ring_fd = -1;
        (*r).wake_efd = -1;
    }
    let mut p = unsafe Reflect::zeroed::<IoUringParams>();
    let mut flags: u32 = IORING_SETUP_CLAMP;
    if cq_entries > sq_entries {
        flags = flags | IORING_SETUP_CQSIZE;
        p.cq_entries = cq_entries;
    }
    if (caps & CAP_SINGLE_ISSUER) != 0 && (caps & CAP_DEFER_TASKRUN) != 0 {
        flags = flags | IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_COOP_TASKRUN;
    } else if (caps & CAP_COOP_TASKRUN) != 0 {
        flags = flags | IORING_SETUP_COOP_TASKRUN;
    }
    p.flags = flags;
    let mut fd = unsafe sys_setup(sq_entries, &mut p);
    if fd < 0 {
        // Fallback without optional flags if a sandbox or older kernel rejects one.
        p = unsafe Reflect::zeroed::<IoUringParams>();
        if cq_entries > sq_entries {
            p.flags = IORING_SETUP_CQSIZE;
            p.cq_entries = cq_entries;
        }
        fd = unsafe sys_setup(sq_entries, &mut p);
        if fd < 0 {
            p = unsafe Reflect::zeroed::<IoUringParams>();
            fd = unsafe sys_setup(sq_entries, &mut p);
            if fd < 0 {
                return -1;
            }
        }
    }
    let efd = unsafe eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    if efd < 0 {
        let _ = unsafe unistd::close(fd);
        return -1;
    }
    let sq_ring_sz = p.sq_off.array as usize + p.sq_entries as usize * sizeof(u32);
    let cq_ring_sz = p.cq_off.cqes as usize + p.cq_entries as usize * sizeof(IoUringCqe);
    let single = (p.features & IORING_FEAT_SINGLE_MMAP) != 0;
    let map_sq_sz = if single && cq_ring_sz > sq_ring_sz {
        cq_ring_sz
    } else {
        sq_ring_sz
    };
    let sq_ptr = unsafe mmap(null, map_sq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQ_RING);
    if map_failed(sq_ptr) {
        let _ = unsafe unistd::close(efd);
        let _ = unsafe unistd::close(fd);
        return -1;
    }
    let cq_ptr = if single {
        sq_ptr
    } else {
        let cp = unsafe mmap(
            null,
            cq_ring_sz,
            PROT_READ | PROT_WRITE,
            MAP_SHARED | MAP_POPULATE,
            fd,
            IORING_OFF_CQ_RING,
        );
        if map_failed(cp) {
            let _ = unsafe munmap(sq_ptr, map_sq_sz);
            let _ = unsafe unistd::close(efd);
            let _ = unsafe unistd::close(fd);
            return -1;
        }
        cp
    };
    let sqes_sz = p.sq_entries as usize * sizeof(IoUringSqe);
    let sqes_ptr = unsafe mmap(null, sqes_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQES);
    if map_failed(sqes_ptr) {
        if !single {
            let _ = unsafe munmap(cq_ptr, cq_ring_sz);
        }
        let _ = unsafe munmap(sq_ptr, map_sq_sz);
        let _ = unsafe unistd::close(efd);
        let _ = unsafe unistd::close(fd);
        return -1;
    }
    let sq_base = sq_ptr as *mut u8;
    let cq_base = cq_ptr as *mut u8;
    unsafe {
        (*r).ring_fd = fd;
        (*r).wake_efd = efd;
        (*r).features = p.features;
        (*r).setup_flags = p.flags;
        (*r).caps = caps;
        (*r).single_mmap = if single {
            1
        } else {
            0
        };
        (*r).sq_ring_ptr = sq_base;
        (*r).sq_ring_sz = map_sq_sz;
        (*r).cq_ring_ptr = cq_base;
        (*r).cq_ring_sz = cq_ring_sz;
        (*r).sqes = sqes_ptr as *mut IoUringSqe;
        (*r).sqes_sz = sqes_sz;
        (*r).sq_head = (sq_base + p.sq_off.head as usize) as *mut u32;
        (*r).sq_tail = (sq_base + p.sq_off.tail as usize) as *mut u32;
        (*r).sq_mask = *((sq_base + p.sq_off.ring_mask as usize) as *const u32);
        (*r).sq_entries = *((sq_base + p.sq_off.ring_entries as usize) as *const u32);
        (*r).sq_flags = (sq_base + p.sq_off.flags as usize) as *mut u32;
        (*r).sq_array = (sq_base + p.sq_off.array as usize) as *mut u32;
        (*r).cq_head = (cq_base + p.cq_off.head as usize) as *mut u32;
        (*r).cq_tail = (cq_base + p.cq_off.tail as usize) as *mut u32;
        (*r).cq_mask = *((cq_base + p.cq_off.ring_mask as usize) as *const u32);
        (*r).cq_entries = *((cq_base + p.cq_off.ring_entries as usize) as *const u32);
        (*r).cqes = (cq_base + p.cq_off.cqes as usize) as *mut IoUringCqe;
        (*r).sq_local_tail = *(*r).sq_tail;
        (*r).pending_sqes = 0;
        // Initialize identity SQ index array: slot i always points to SQE i.
        for i in 0u32..(*r).sq_entries {
            (*r).sq_array[i as usize] = i;
        }
    }
    return 0;
}

/// Unmap and close a `Uring`. Safe on zeroed or partially initialized rings.
@platform(linux)
pub unsafe fn sc_uring_destroy(r: *mut Uring) {
    if r == null {
        return;
    }
    unsafe {
        if (*r).sqes != null {
            let _ = munmap((*r).sqes, (*r).sqes_sz);
            (*r).sqes = null;
        }
        if (*r).single_mmap == 0 && (*r).cq_ring_ptr != null {
            let _ = munmap((*r).cq_ring_ptr, (*r).cq_ring_sz);
            (*r).cq_ring_ptr = null;
        }
        if (*r).sq_ring_ptr != null {
            let _ = munmap((*r).sq_ring_ptr, (*r).sq_ring_sz);
            (*r).sq_ring_ptr = null;
        }
        if (*r).wake_efd >= 0 {
            let _ = unistd::close((*r).wake_efd);
            (*r).wake_efd = -1;
        }
        if (*r).ring_fd >= 0 {
            let _ = unistd::close((*r).ring_fd);
            (*r).ring_fd = -1;
        }
    }
}

/// Acquire the next free SQE slot, zero-initialized, or null if the SQ is full.
@platform(linux)
pub unsafe fn sc_uring_get_sqe(r: *mut Uring) *mut IoUringSqe {
    unsafe {
        let head = atomic::load_u32((*r).sq_head, 1); // Acquire
        let tail = (*r).sq_local_tail;
        if tail.wrapping_sub(head) >= (*r).sq_entries {
            return null;
        }
        let idx = tail & (*r).sq_mask;
        (*r).sq_local_tail = tail.wrapping_add(1);
        (*r).pending_sqes = (*r).pending_sqes + 1;
        let sqe = (*r).sqes + idx as usize;
        *sqe = Reflect::zeroed::<IoUringSqe>();
        return sqe;
    }
}

/// Flush pending SQEs into the kernel's visible SQ tail and enter the ring.
/// `min_complete == 0` submits without blocking; `min_complete > 0` waits for completions (up to
/// `timeout_ns`, 0 = wait indefinitely when `has_timeout` is false).
@platform(linux)
pub unsafe fn sc_uring_submit_and_wait(r: *mut Uring, min_complete: u32, has_timeout: bool, timeout_ns: u64) i32 {
    let to_submit = unsafe (*r).pending_sqes;
    if to_submit > 0 {
        unsafe atomic::store_u32((*r).sq_tail, (*r).sq_local_tail, 2); // Release
        unsafe (*r).pending_sqes = 0;
    }
    let mut flags: u32 = 0;
    if min_complete > 0 {
        flags = flags | IORING_ENTER_GETEVENTS;
    } else if (unsafe atomic::load_u32((*r).sq_flags, 1) & (IORING_SQ_CQ_OVERFLOW | IORING_SQ_TASKRUN)) != 0 {
        // Reap deferred taskrun / overflow completions even on a non-blocking poll.
        flags = flags | IORING_ENTER_GETEVENTS;
    }
    if to_submit == 0 && flags == 0 {
        return 0;
    }
    if has_timeout && min_complete > 0 && (unsafe (*r).features & IORING_FEAT_EXT_ARG) != 0 {
        let ts = KernelTimespec {
            tv_sec: (timeout_ns / 1000000000u64) as i64,
            tv_nsec: (timeout_ns % 1000000000u64) as i64,
        };
        let arg = IoUringGeteventsArg {
            sigmask: 0,
            sigmask_sz: 0,
            pad: 0,
            ts: (((&ts) as *const KernelTimespec) as usize) as u64,
        };
        loop {
            let rc = unsafe sys_enter(
                (*r).ring_fd,
                to_submit,
                min_complete,
                flags | IORING_ENTER_EXT_ARG,
                (&arg) as *const IoUringGeteventsArg,
                sizeof(IoUringGeteventsArg),
            );
            if rc >= 0 {
                return rc;
            }
            let e = errno::errno();
            if e == EINTR {
                // Retry wait without resubmitting already-consumed SQEs.
                return unsafe sc_uring_wait_only(r, min_complete, has_timeout, timeout_ns);
            }
            if e == ETIME || e == EAGAIN {
                return 0;
            }
            return -e;
        }
    }
    loop {
        let rc = unsafe sys_enter((*r).ring_fd, to_submit, min_complete, flags, null, 0);
        if rc >= 0 {
            return rc;
        }
        let e = errno::errno();
        if e == EINTR {
            return unsafe sc_uring_wait_only(r, min_complete, false, 0);
        }
        if e == EAGAIN || e == ETIME {
            return 0;
        }
        return -e;
    }
}

@platform(linux)
unsafe fn sc_uring_wait_only(r: *mut Uring, min_complete: u32, has_timeout: bool, timeout_ns: u64) i32 {
    if min_complete == 0 {
        return 0;
    }
    if has_timeout && (unsafe (*r).features & IORING_FEAT_EXT_ARG) != 0 {
        let ts = KernelTimespec {
            tv_sec: (timeout_ns / 1000000000u64) as i64,
            tv_nsec: (timeout_ns % 1000000000u64) as i64,
        };
        let arg = IoUringGeteventsArg {
            sigmask: 0,
            sigmask_sz: 0,
            pad: 0,
            ts: (((&ts) as *const KernelTimespec) as usize) as u64,
        };
        loop {
            let rc = unsafe sys_enter(
                (*r).ring_fd,
                0,
                min_complete,
                IORING_ENTER_GETEVENTS | IORING_ENTER_EXT_ARG,
                (&arg) as *const IoUringGeteventsArg,
                sizeof(IoUringGeteventsArg),
            );
            if rc >= 0 {
                return rc;
            }
            let e = errno::errno();
            if e == EINTR {
                continue;
            }
            if e == ETIME || e == EAGAIN {
                return 0;
            }
            return -e;
        }
    }
    loop {
        let rc = unsafe sys_enter((*r).ring_fd, 0, min_complete, IORING_ENTER_GETEVENTS, null, 0);
        if rc >= 0 {
            return rc;
        }
        let e = errno::errno();
        if e == EINTR {
            continue;
        }
        if e == EAGAIN || e == ETIME {
            return 0;
        }
        return -e;
    }
}

/// Number of completed CQEs currently ready in the CQ ring without entering the kernel.
@platform(linux)
pub unsafe fn sc_uring_cq_ready(r: *mut Uring) u32 {
    unsafe {
        let head = *(*r).cq_head;
        let tail = atomic::load_u32((*r).cq_tail, 1); // Acquire
        return tail.wrapping_sub(head);
    }
}

/// Pop one CQE from the CQ ring into `out`. Returns true if a CQE was popped.
@platform(linux)
pub unsafe fn sc_uring_peek_cqe(r: *mut Uring, out: *mut IoUringCqe) bool {
    unsafe {
        let head = *(*r).cq_head;
        let tail = atomic::load_u32((*r).cq_tail, 1); // Acquire
        if head == tail {
            return false;
        }
        let cqe = (*r).cqes + (head & (*r).cq_mask) as usize;
        *out = *cqe;
        atomic::store_u32((*r).cq_head, head.wrapping_add(1), 2); // Release
        return true;
    }
}

/// Wake a ring blocked in `io_uring_enter` from any thread via its `eventfd` (coalesced).
@platform(linux)
pub unsafe fn sc_uring_wake(r: *mut Uring) {
    if r == null {
        return;
    }
    if unsafe atomic::swap_i32(&mut (*r).wake_pending, 1, 4) == 0 {
        let v: u64 = 1;
        let _ = unsafe unistd::write((*r).wake_efd, (&v) as *const u64, sizeof(u64));
    }
}

/// Drain the `eventfd` counter after a wake CQE completes and clear the coalescing flag.
/// Order matters: drain `eventfd` BEFORE clearing `wake_pending` (SeqCst), and callers re-check
/// their queues before re-sleeping so no wake written concurrently can be lost.
@platform(linux)
pub unsafe fn sc_uring_drain_wake(r: *mut Uring) {
    let mut v: u64 = 0;
    let _ = unsafe unistd::read((*r).wake_efd, (&mut v) as *mut u64, sizeof(u64));
    unsafe atomic::store_i32(&mut (*r).wake_pending, 0, 4);
}

// ---- Registration helpers --------------------------------------------------------------------------------

@platform(linux)
pub unsafe fn sc_uring_register_buffers(r: *mut Uring, iovs: *const Iovec, count: u32) i32 {
    return unsafe sys_register((*r).ring_fd, IORING_REGISTER_BUFFERS, iovs, count);
}

@platform(linux)
pub unsafe fn sc_uring_unregister_buffers(r: *mut Uring) i32 {
    return unsafe sys_register((*r).ring_fd, IORING_UNREGISTER_BUFFERS, null, 0);
}

@platform(linux)
pub unsafe fn sc_uring_register_files(r: *mut Uring, fds: *const i32, count: u32) i32 {
    return unsafe sys_register((*r).ring_fd, IORING_REGISTER_FILES, fds, count);
}

@platform(linux)
pub unsafe fn sc_uring_unregister_files(r: *mut Uring) i32 {
    return unsafe sys_register((*r).ring_fd, IORING_UNREGISTER_FILES, null, 0);
}

@platform(linux)
pub unsafe fn sc_uring_register_files_update(r: *mut Uring, offset: u32, fds: *const i32, count: u32) i32 {
    let upd = IoUringFilesUpdate { offset: offset, resv: 0, fds: (fds as usize) as u64 };
    return unsafe sys_register((*r).ring_fd, IORING_REGISTER_FILES_UPDATE, (&upd) as *const IoUringFilesUpdate, count);
}

/// Allocate page-aligned memory for a provided buffer ring (`ring_entries` must be a power of two) and
/// register it with `bgid`. Returns the mapped ring pointer, or null on failure.
@platform(linux)
pub unsafe fn sc_uring_setup_pbuf_ring(r: *mut Uring, ring_entries: u32, bgid: u16) *mut IoUringBuf {
    let bytes = ring_entries as usize * sizeof(IoUringBuf);
    let page = 4096usize;
    let map_sz = (bytes + page - 1) / page * page;
    let mem = unsafe mmap(null, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if map_failed(mem) {
        return null;
    }
    let reg = IoUringBufReg {
        ring_addr: (mem as usize) as u64,
        ring_entries: ring_entries,
        bgid: bgid,
        flags: 0,
        resv: [0u64; 3],
    };
    if unsafe sys_register((*r).ring_fd, IORING_REGISTER_PBUF_RING, (&reg) as *const IoUringBufReg, 1) != 0 {
        let _ = unsafe munmap(mem, map_sz);
        return null;
    }
    return mem as *mut IoUringBuf;
}

@platform(linux)
pub unsafe fn sc_uring_free_pbuf_ring(r: *mut Uring, ring: *mut IoUringBuf, ring_entries: u32, bgid: u16) {
    if ring == null {
        return;
    }
    let reg = IoUringBufReg { ring_addr: 0, ring_entries: 0, bgid: bgid, flags: 0, resv: [0u64; 3] };
    let _ = unsafe sys_register((*r).ring_fd, IORING_UNREGISTER_PBUF_RING, (&reg) as *const IoUringBufReg, 1);
    let bytes = ring_entries as usize * sizeof(IoUringBuf);
    let page = 4096usize;
    let map_sz = (bytes + page - 1) / page * page;
    let _ = unsafe munmap(ring, map_sz);
}

/// Add one buffer `(addr, len, bid)` to a provided buffer ring at `tail_val` (before advancing tail).
@platform(linux)
pub unsafe fn sc_uring_pbuf_ring_add(ring: *mut IoUringBuf, mask: u16, tail_val: u16, addr: *mut u8, len: u32, bid: u16) {
    let slot = unsafe (ring + (tail_val & mask) as usize);
    unsafe {
        (*slot).addr = (addr as usize) as u64;
        (*slot).len = len;
        (*slot).bid = bid;
    }
}

/// Publish the new tail of a provided buffer ring with Release ordering so the kernel sees all added buffers.
@platform(linux)
pub unsafe fn sc_uring_pbuf_ring_advance(ring: *mut IoUringBuf, new_tail: u16) {
    let hdr = ring as *mut IoUringBufRingHeader;
    unsafe atomic::store_u16(&mut (*hdr).tail, new_tail, 2); // Release
}
