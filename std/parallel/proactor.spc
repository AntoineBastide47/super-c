// Completion-based I/O proactor: per-worker `io_uring` rings on Linux (with automatic fallback to
// `epoll`) and native IOCP overlapped completion on Windows. Consumed by `std::parallel::io` and
// `std::net`; lives inside `std::parallel` so `loader::runtime_path` omits preemption ticks and
// mid-cleanup cancellation edges across ring operations and park hand-offs.

import atomic;
import sc_io;
import sc_runtime;
import stdlib;
import std::mem::ptr;
import std::parallel::runtime as runtime;

@platform(linux)
import errno;
@platform(linux)
import fcntl;
@platform(linux)
import sc_uring;
@platform(linux)
import unistd;

@platform(windows)
import sc_iocp;
@platform(windows)
import std::platform::path as ppath;

/// Active I/O backend capabilities discovered at runtime.
@derive(Copy, Eq)
pub struct IoCaps {
    pub per_worker_rings: bool,
    pub async_files: bool,
    pub multishot: bool,
    pub buf_ring: bool,
    pub fixed_buffers: bool,
    pub fixed_files: bool,
    pub send_zc: bool,
    pub splice: bool,
    pub single_issuer: bool,
    pub defer_taskrun: bool,
}

// ==========================================================================================================
// Linux: per-worker `io_uring` completion rings integrated with the M:N scheduler
// ==========================================================================================================

@platform(linux)
extern "C" "sys/socket.h" {
    fn setsockopt(fd: i32, level: i32, name: i32, val: *const void, len: u32) i32;
    const IPPROTO_TCP_SOL: i32 = 6;
    const TCP_NODELAY_OPT: i32 = 1;
}

@platform(linux)
const MAX_WRINGS: usize = 256;
@platform(linux)
const RING_SQ_ENTRIES: u32 = 256;
@platform(linux)
const RING_CQ_ENTRIES: u32 = 1024;
@platform(linux)
const RING_BATCH_FLUSH: u32 = 8;

// Reserved `user_data` encodings (aligned pointers have low 2 bits == 0).
@platform(linux)
const UD_WAKE: u64 = 1;
@platform(linux)
const UD_CANCEL: u64 = 2;
@platform(linux)
const UD_BATCH_TAG: u64 = 3;
@platform(linux)
const UD_TAG_MASK: u64 = 3;

// `UringOp.state` values (written exclusively by the owning worker thread).
@platform(linux)
const OP_NEW: i32 = 0;
@platform(linux)
const OP_INFLIGHT: i32 = 1;
@platform(linux)
const OP_DONE: i32 = 2;
@platform(linux)
const OP_CANCELLED: i32 = 3;

// Probe cache: 0 = unprobed, 1 = unavailable / forced epoll, 2 = io_uring active.
@platform(linux)
static mut G_URING_PROBE_STATE: i32 = 0;
@platform(linux)
static mut G_URING_CAPS: u32 = 0;
@platform(linux)
static mut G_HOOKS_INSTALLED: i32 = 0;
@platform(linux)
static mut G_PROACTOR_STOPPING: i32 = 0;
@platform(linux)
static mut G_ACTIVE_RINGS: i32 = 0;

// Per-worker ring pointers indexed by worker index (`sc_rt_widx_get()`).
@platform(linux)
static mut G_WRINGS: [*mut WorkerRing; MAX_WRINGS] = [[0] = null as *mut WorkerRing];

/// Stack-pinned single-shot `io_uring` operation record. Lives in the waiting coroutine's frame;
/// the coroutine never returns from its wait until the kernel has posted its CQE and the owning
/// worker has unlinked it.
@platform(linux)
@no_const
struct UringOp {
    pub co: *mut runtime::Coroutine,
    pub token: u32,
    pub ack: u32,
    pub owner: i32,
    pub state: i32,
    pub result: i32,
    pub cqe_flags: u32,
    pub need_notif: u8,
    pub got_data: u8,
    pub got_notif: u8,
    pub pad0: u8,
    pub sqe: sc_uring::IoUringSqe,
    pub cnext: usize, // lock-free MPSC cancel/disarm stack link
    pub anext: *mut UringOp,
    pub aprev: *mut UringOp,
}

/// One slot in a multi-op `IoBatch` submission.
@platform(linux)
@no_const
struct BatchSlot {
    pub parent: *mut BatchWait,
    pub index: usize,
}

/// Stack-pinned batch wait record: submits `total` SQEs in one worker commit and wakes once when
/// all `total` CQEs arrive.
@platform(linux)
@no_const
struct BatchWait {
    pub co: *mut runtime::Coroutine,
    pub token: u32,
    pub ack: u32,
    pub owner: i32,
    pub cancelled: i32,
    pub total: usize,
    pub done: usize,
    pub sqes: *const sc_uring::IoUringSqe,
    pub results: *mut i32,
    pub slots: *mut BatchSlot,
    pub cnext: usize,
}

@platform(linux)
const CLOSE_FD_CAP: usize = 64;

@platform(linux)
@no_const
struct WorkerRing {
    pub ring: sc_uring::Uring,
    pub idx: usize,
    pub inflight: usize,
    pub active_head: *mut UringOp,
    pub cancel_head: usize, // atomic lock-free MPSC stack of `*mut UringOp`
    pub bcancel_head: usize, // atomic lock-free MPSC stack of `*mut BatchWait`
    pub close_spin: i32,
    pub close_overflow: i32,
    pub close_n: usize,
    pub close_fds: [i32; CLOSE_FD_CAP],
    pub close_req_gen: u64,
    pub close_done_gen: u64,
}

@platform(linux)
fn env_forces_epoll() bool {
    if stdlib::getenv("SC_IO_NO_URING") != null {
        return true;
    }
    let e = stdlib::get_env("SC_IO_BACKEND");
    if e.is_none() {
        return false;
    }
    let v = e.unwrap();
    let s = v.as_str();
    return s == "epoll" || s == "reactor";
}

@platform(linux)
fn probe_uring_once() u32 {
    let sp = &mut unsafe G_URING_PROBE_STATE;
    let st = unsafe atomic::load_i32(sp, 1);
    if st == 2 {
        return unsafe G_URING_CAPS;
    }
    if st == 1 {
        return 0;
    }
    if env_forces_epoll() {
        unsafe atomic::store_i32(sp, 1, 2);
        return 0;
    }
    let caps = unsafe sc_uring::sc_uring_probe_caps();
    unsafe G_URING_CAPS = caps;
    if (caps & sc_uring::CAP_AVAILABLE) != 0 {
        unsafe atomic::store_i32(sp, 2, 2);
        return caps;
    }
    unsafe atomic::store_i32(sp, 1, 2);
    return 0;
}

@platform(linux)
pub fn uring_active() bool {
    return probe_uring_once() != 0;
}

@platform(linux)
pub fn uring_caps() u32 {
    return probe_uring_once();
}

@platform(linux)
pub fn iocp_active() bool {
    return false;
}

@platform(linux)
pub fn backend_name() str<'static> {
    if uring_active() {
        return "io_uring";
    }
    return "epoll";
}

@platform(linux)
pub fn capabilities() IoCaps {
    let c = probe_uring_once();
    let on = (c & sc_uring::CAP_AVAILABLE) != 0;
    return IoCaps {
        per_worker_rings: on,
        async_files: on,
        multishot: on && (c & sc_uring::CAP_MULTISHOT) != 0,
        buf_ring: on && (c & sc_uring::CAP_PBUF_RING) != 0,
        fixed_buffers: on,
        fixed_files: on,
        send_zc: on && (c & sc_uring::CAP_SEND_ZC) != 0,
        splice: on && (c & sc_uring::CAP_SPLICE) != 0,
        single_issuer: on && (c & sc_uring::CAP_SINGLE_ISSUER) != 0,
        defer_taskrun: on && (c & sc_uring::CAP_DEFER_TASKRUN) != 0,
    };
}

// Acquire an SQE on `wr.ring`, flushing pending SQEs (and reaping CQEs on overflow) if full.
@platform(linux)
unsafe fn wr_get_sqe(wr: *mut WorkerRing) *mut sc_uring::IoUringSqe {
    let sqe = unsafe sc_uring::sc_uring_get_sqe(&mut (*wr).ring);
    if sqe != null {
        return sqe;
    }
    let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    let sqe2 = unsafe sc_uring::sc_uring_get_sqe(&mut (*wr).ring);
    if sqe2 != null {
        return sqe2;
    }
    let _ = unsafe wr_reap_cqes(wr);
    let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    return unsafe sc_uring::sc_uring_get_sqe(&mut (*wr).ring);
}

// Arm the `eventfd` poll SQE on `wr` so cross-thread wakes interrupt `io_uring_enter`.
@platform(linux)
unsafe fn wr_arm_wake(wr: *mut WorkerRing) {
    if unsafe (*wr).ring.wake_armed != 0 {
        return;
    }
    let sqe = unsafe wr_get_sqe(wr);
    if sqe == null {
        return;
    }
    unsafe {
        (*sqe).opcode = sc_uring::IORING_OP_POLL_ADD;
        (*sqe).fd = (*wr).ring.wake_efd;
        (*sqe).op_flags = sc_uring::POLLIN_MASK;
        if ((*wr).ring.caps & sc_uring::CAP_MULTISHOT) != 0 {
            (*sqe).len = sc_uring::IORING_POLL_ADD_MULTI;
        }
        (*sqe).user_data = UD_WAKE;
        (*wr).ring.wake_armed = 1;
    }
}

@platform(linux)
unsafe fn wr_unlink_op(wr: *mut WorkerRing, op: *mut UringOp) {
    unsafe {
        let prev = (*op).aprev;
        let next = (*op).anext;
        if prev != null {
            (*prev).anext = next;
        } else if (*wr).active_head == op {
            (*wr).active_head = next;
        }
        if next != null {
            (*next).aprev = prev;
        }
        (*op).aprev = null;
        (*op).anext = null;
    }
}

@platform(linux)
unsafe fn wr_link_op(wr: *mut WorkerRing, op: *mut UringOp) {
    unsafe {
        let head = (*wr).active_head;
        (*op).aprev = null;
        (*op).anext = head;
        if head != null {
            (*head).aprev = op;
        }
        (*wr).active_head = op;
    }
}

@platform(linux)
unsafe fn wr_submit_cancel_ud(wr: *mut WorkerRing, ud: u64) {
    let sqe = unsafe wr_get_sqe(wr);
    if sqe == null {
        return;
    }
    unsafe {
        (*sqe).opcode = sc_uring::IORING_OP_ASYNC_CANCEL;
        (*sqe).addr = ud;
        (*sqe).user_data = UD_CANCEL;
    }
}

@platform(linux)
unsafe fn wr_submit_cancel_fd(wr: *mut WorkerRing, fd: i32) {
    let sqe = unsafe wr_get_sqe(wr);
    if sqe == null {
        return;
    }
    unsafe {
        (*sqe).opcode = sc_uring::IORING_OP_ASYNC_CANCEL;
        (*sqe).fd = fd;
        (*sqe).op_flags = sc_uring::IORING_ASYNC_CANCEL_FD | sc_uring::IORING_ASYNC_CANCEL_ALL;
        (*sqe).user_data = UD_CANCEL;
    }
}

@platform(linux)
unsafe fn wr_submit_cancel_all(wr: *mut WorkerRing) {
    // Cancel all in-flight ops (including batches) on kernels supporting ANY (5.19+), plus
    // explicitly cancel each tracked single-shot op for Linux 5.5-5.18 compatibility.
    if (unsafe (*wr).ring.caps & sc_uring::CAP_COOP_TASKRUN) != 0 {
        let sqe = unsafe wr_get_sqe(wr);
        if sqe != null {
            unsafe {
                (*sqe).opcode = sc_uring::IORING_OP_ASYNC_CANCEL;
                (*sqe).op_flags = sc_uring::IORING_ASYNC_CANCEL_ANY | sc_uring::IORING_ASYNC_CANCEL_ALL;
                (*sqe).user_data = UD_CANCEL;
            }
            return;
        }
    }
    let mut cur = unsafe (*wr).active_head;
    while cur != null {
        let nxt = unsafe (*cur).anext;
        unsafe wr_submit_cancel_ud(wr, (cur as usize) as u64);
        cur = nxt;
    }
}

@platform(linux)
unsafe fn wr_drain_cancels(wr: *mut WorkerRing) bool {
    let mut woke = false;
    // Drain single-shot op disarms.
    let raw = unsafe atomic::swap_usize(&mut (*wr).cancel_head, 0, 4);
    let mut cur = ptr::from_addr_mut::<UringOp>(raw);
    let mut need_flush = false;
    while cur != null {
        let nxt = ptr::from_addr_mut::<UringOp>(unsafe (*cur).cnext);
        unsafe (*cur).cnext = 0;
        let st = unsafe (*cur).state;
        if st == OP_DONE {
            let _ = unsafe runtime::wake_as((*cur).co, (*cur).ack, runtime::WR_IO);
            woke = true;
        } else if st == OP_INFLIGHT {
            unsafe (*cur).state = OP_CANCELLED;
            unsafe wr_submit_cancel_ud(wr, (cur as usize) as u64);
            need_flush = true;
        }
        cur = nxt;
    }
    // Drain batch disarms.
    let braw = unsafe atomic::swap_usize(&mut (*wr).bcancel_head, 0, 4);
    let mut bcur = ptr::from_addr_mut::<BatchWait>(braw);
    while bcur != null {
        let nxt = ptr::from_addr_mut::<BatchWait>(unsafe (*bcur).cnext);
        unsafe (*bcur).cnext = 0;
        if unsafe (*bcur).done >= (*bcur).total {
            let _ = unsafe runtime::wake_as((*bcur).co, (*bcur).ack, runtime::WR_IO);
            woke = true;
        } else {
            unsafe (*bcur).cancelled = 1;
            let total = unsafe (*bcur).total;
            for i in 0..total {
                let slot = unsafe ((*bcur).slots + i);
                unsafe wr_submit_cancel_ud(wr, (slot as usize) as u64 | UD_BATCH_TAG);
            }
            need_flush = true;
        }
        bcur = nxt;
    }
    // Drain fd-close cancel requests; flush cancel SQEs to the kernel BEFORE advancing
    // `close_done_gen` so `close(fd)` never races ahead of `IORING_OP_ASYNC_CANCEL`.
    let mut close_target: u64 = 0;
    let mut have_close = false;
    if unsafe atomic::load_u64(&mut (*wr).close_req_gen, 1) != unsafe (*wr).close_done_gen {
        let mut fds: [i32; CLOSE_FD_CAP] = [0; CLOSE_FD_CAP];
        let mut nclose: usize = 0;
        let mut overflow = false;
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*wr).close_spin);
        close_target = unsafe (*wr).close_req_gen;
        nclose = unsafe (*wr).close_n;
        overflow = unsafe (*wr).close_overflow != 0;
        for i in 0..nclose {
            fds[i] = unsafe (*wr).close_fds[i];
        }
        unsafe {
            (*wr).close_n = 0;
            (*wr).close_overflow = 0;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*wr).close_spin);
        have_close = true;
        if unsafe (*wr).inflight > 0 {
            if overflow {
                unsafe wr_submit_cancel_all(wr);
                need_flush = true;
            } else {
                for i in 0..nclose {
                    unsafe wr_submit_cancel_fd(wr, fds[i]);
                    need_flush = true;
                }
            }
        }
    }
    if need_flush {
        let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    }
    if have_close {
        unsafe atomic::store_u64(&mut (*wr).close_done_gen, close_target, 2);
    }
    return woke;
}

@platform(linux)
unsafe fn wr_reap_cqes(wr: *mut WorkerRing) bool {
    let mut woke = false;
    let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
    while unsafe sc_uring::sc_uring_peek_cqe(&mut (*wr).ring, &mut cqe) {
        let ud = cqe.user_data;
        if ud == UD_WAKE {
            unsafe sc_uring::sc_uring_drain_wake(&mut (*wr).ring);
            if (cqe.flags & sc_uring::IORING_CQE_F_MORE) == 0 {
                unsafe (*wr).ring.wake_armed = 0;
            }
            continue;
        }
        if ud == UD_CANCEL || ud == 0 {
            continue;
        }
        if (ud & UD_TAG_MASK) == UD_BATCH_TAG {
            let slot = ptr::from_addr_mut::<BatchSlot>((ud & ~UD_TAG_MASK) as usize);
            let bw = unsafe (*slot).parent;
            let idx = unsafe (*slot).index;
            unsafe (*bw).results[idx] = cqe.res;
            unsafe (*bw).done = (*bw).done + 1;
            if unsafe (*wr).inflight > 0 {
                unsafe (*wr).inflight = (*wr).inflight - 1;
            }
            if unsafe (*bw).done == (*bw).total {
                if unsafe (*bw).cancelled != 0 {
                    let _ = unsafe runtime::wake_as((*bw).co, (*bw).ack, runtime::WR_IO);
                } else {
                    let _ = unsafe runtime::wake_as((*bw).co, (*bw).token, runtime::WR_IO);
                }
                woke = true;
            }
            continue;
        }
        let op = ptr::from_addr_mut::<UringOp>(ud as usize);
        if unsafe (*op).need_notif != 0 {
            if (cqe.flags & sc_uring::IORING_CQE_F_NOTIF) != 0 {
                unsafe (*op).got_notif = 1;
            } else {
                unsafe (*op).result = cqe.res;
                unsafe (*op).cqe_flags = cqe.flags;
                unsafe (*op).got_data = 1;
                if (cqe.flags & sc_uring::IORING_CQE_F_MORE) == 0 {
                    unsafe (*op).got_notif = 1;
                }
            }
            if unsafe (*op).got_data == 0 || (*op).got_notif == 0 {
                continue;
            }
        } else {
            unsafe (*op).result = cqe.res;
            unsafe (*op).cqe_flags = cqe.flags;
        }
        unsafe wr_unlink_op(wr, op);
        if unsafe (*wr).inflight > 0 {
            unsafe (*wr).inflight = (*wr).inflight - 1;
        }
        if unsafe (*op).state == OP_CANCELLED {
            let _ = unsafe runtime::wake_as((*op).co, (*op).ack, runtime::WR_IO);
            woke = true;
        } else {
            unsafe (*op).state = OP_DONE;
            if unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO) {
                woke = true;
            }
        }
    }
    return woke;
}

@platform(linux)
fn uring_load_wr(me: usize) *mut WorkerRing {
    if me >= MAX_WRINGS {
        return null;
    }
    let p = unsafe atomic::load_usize(((&mut unsafe G_WRINGS[me]) as *mut *mut WorkerRing) as *mut usize, 1);
    return ptr::from_addr_mut::<WorkerRing>(p);
}

@platform(linux)
fn uring_poll_worker(me: usize) bool {
    let wr = uring_load_wr(me);
    if wr == null {
        return false;
    }
    let mut woke = unsafe wr_drain_cancels(wr);
    if unsafe atomic::load_i32(&mut unsafe G_PROACTOR_STOPPING, 1) != 0 && unsafe (*wr).inflight > 0 {
        unsafe wr_submit_cancel_all(wr);
        let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    } else if unsafe (*wr).ring.pending_sqes > 0 {
        let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    } else if unsafe sc_uring::sc_uring_cq_ready(&mut (*wr).ring) == 0 {
        let sqf = unsafe atomic::load_u32((*wr).ring.sq_flags, 1);
        if (sqf & (sc_uring::IORING_SQ_TASKRUN | sc_uring::IORING_SQ_CQ_OVERFLOW)) != 0 {
            let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
        }
    }
    if unsafe wr_reap_cqes(wr) {
        woke = true;
    }
    return woke;
}

@platform(linux)
fn uring_pending(me: usize) bool {
    let wr = uring_load_wr(me);
    if wr == null {
        return false;
    }
    return unsafe ((*wr).inflight > 0 || (*wr).ring.pending_sqes > 0);
}

@platform(linux)
fn uring_park_wait(me: usize, timeout_ns: i64) bool {
    let wr = uring_load_wr(me);
    if wr == null {
        return false;
    }
    unsafe wr_arm_wake(wr);
    if unsafe atomic::load_usize(&mut (*wr).cancel_head, 4) != 0 || unsafe atomic::load_usize(
        &mut (*wr).bcancel_head,
        4,
    ) != 0 || unsafe atomic::load_u64(&mut (*wr).close_req_gen, 4) != unsafe (*wr).close_done_gen {
        return uring_poll_worker(me) || unsafe atomic::load_i32(&mut unsafe G_PROACTOR_STOPPING, 1) != 0;
    }
    let has_to = timeout_ns >= 0;
    let to_ns = if has_to {
        timeout_ns as u64
    } else {
        0u64
    };
    let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 1, has_to, to_ns);
    let woke = uring_poll_worker(me);
    return woke || unsafe atomic::load_i32(&mut unsafe G_PROACTOR_STOPPING, 1) != 0;
}

@platform(linux)
fn uring_wake(me: usize) {
    let wr = uring_load_wr(me);
    if wr != null {
        unsafe sc_uring::sc_uring_wake(&mut (*wr).ring);
    }
}

@platform(linux)
fn uring_worker_exit(me: usize) {
    if me >= MAX_WRINGS {
        return;
    }
    let slot = ((&mut unsafe G_WRINGS[me]) as *mut *mut WorkerRing) as *mut usize;
    let raw = unsafe atomic::swap_usize(slot, 0, 4);
    let wr = ptr::from_addr_mut::<WorkerRing>(raw);
    if wr == null {
        return;
    }
    // Drain any remaining ops before unmapping the ring.
    if unsafe (*wr).inflight > 0 {
        unsafe wr_submit_cancel_all(wr);
        let mut spins: i32 = 0;
        while unsafe (*wr).inflight > 0 && spins < 64 {
            let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 1, true, 5000000u64);
            let _ = unsafe wr_drain_cancels(wr);
            let _ = unsafe wr_reap_cqes(wr);
            spins = spins + 1;
        }
    }
    let _ = unsafe wr_drain_cancels(wr);
    unsafe sc_uring::sc_uring_destroy(&mut (*wr).ring);
    unsafe stdlib::free(ptr::from_addr_mut::<void>(wr as usize));
    let _ = unsafe atomic::sub_i32(&mut unsafe G_ACTIVE_RINGS, 1, 4);
}

@platform(linux)
fn ensure_uring_hooks() {
    if unsafe atomic::load_i32(&mut unsafe G_HOOKS_INSTALLED, 1) == 2 {
        return;
    }
    if unsafe atomic::cas_i32(&mut unsafe G_HOOKS_INSTALLED, 0, 1, false, 4, 0) {
        unsafe runtime::set_io_hooks(uring_poll_worker, uring_pending, uring_park_wait, uring_wake, uring_worker_exit);
        unsafe atomic::store_i32(&mut unsafe G_HOOKS_INSTALLED, 2, 2);
        return;
    }
    while unsafe atomic::load_i32(&mut unsafe G_HOOKS_INSTALLED, 1) != 2 {
        sc_runtime::sc_rt_cpu_relax();
    }
}

@platform(linux)
fn ensure_worker_ring(me: usize) *mut WorkerRing {
    if me >= MAX_WRINGS {
        return null;
    }
    let existing = uring_load_wr(me);
    if existing != null {
        return existing;
    }
    let caps = probe_uring_once();
    if caps == 0 {
        return null;
    }
    ensure_uring_hooks();
    let wr = (unsafe stdlib::calloc(1, sizeof(WorkerRing))) as *mut WorkerRing;
    if wr == null {
        return null;
    }
    unsafe (*wr).idx = me;
    if unsafe sc_uring::sc_uring_init(&mut (*wr).ring, RING_SQ_ENTRIES, RING_CQ_ENTRIES, caps) != 0 {
        unsafe stdlib::free(ptr::from_addr_mut::<void>(wr as usize));
        return null;
    }
    unsafe wr_arm_wake(wr);
    let _ = unsafe atomic::add_i32(&mut unsafe G_ACTIVE_RINGS, 1, 4);
    let slot = ((&mut unsafe G_WRINGS[me]) as *mut *mut WorkerRing) as *mut usize;
    unsafe atomic::store_usize(slot, wr as usize, 2);
    return wr;
}

@platform(linux)
fn commit_uring_op(p: *mut void) {
    let op = p as *mut UringOp;
    let me = sc_runtime::sc_rt_widx_get();
    if me < 0 || unsafe atomic::load_i32(&mut unsafe G_PROACTOR_STOPPING, 4) != 0 {
        unsafe (*op).result = -125; // -ECANCELED
        unsafe (*op).state = OP_DONE;
        let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
        return;
    }
    let wr = ensure_worker_ring(me as usize);
    if wr == null {
        unsafe (*op).result = -38; // -ENOSYS
        unsafe (*op).state = OP_DONE;
        let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
        return;
    }
    let sqe = unsafe wr_get_sqe(wr);
    if sqe == null {
        unsafe (*op).result = -11; // -EAGAIN
        unsafe (*op).state = OP_DONE;
        let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
        return;
    }
    unsafe {
        (*op).owner = me;
        (*op).state = OP_INFLIGHT;
        wr_link_op(wr, op);
        (*wr).inflight = (*wr).inflight + 1;
        *sqe = (*op).sqe;
        (*sqe).user_data = (op as usize) as u64;
        if (*wr).ring.pending_sqes >= RING_BATCH_FLUSH {
            let _ = sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
        }
    }
}

@platform(linux)
fn commit_uring_disarm(p: *mut void) {
    let op = p as *mut UringOp;
    let owner = unsafe (*op).owner;
    if owner < 0 || owner as usize >= MAX_WRINGS {
        let _ = unsafe runtime::wake_as((*op).co, (*op).ack, runtime::WR_IO);
        return;
    }
    let wr = uring_load_wr(owner as usize);
    if wr == null {
        let _ = unsafe runtime::wake_as((*op).co, (*op).ack, runtime::WR_IO);
        return;
    }
    let hp = &mut unsafe (*wr).cancel_head;
    let mut old = unsafe atomic::load_usize(hp, 1);
    loop {
        unsafe (*op).cnext = old;
        if unsafe atomic::cas_usize(hp, old, op as usize, true, 4, 1) {
            break;
        }
        old = unsafe atomic::load_usize(hp, 1);
    }
    unsafe sc_uring::sc_uring_wake(&mut (*wr).ring);
    unsafe runtime::wake_all_workers();
}

/// Submit one pre-filled SQE on the current coroutine's worker ring and park until completion,
/// deadline, cancellation, or shutdown. Returns `(completed_by_io, cqe_res, cqe_flags)`.
@platform(linux)
pub unsafe fn uring_submit_sqe(sqe: sc_uring::IoUringSqe, fd_note: i32, deadline: u64, need_notif: bool) (
    bool,
    i32,
    u32
) {
    let co = runtime::current();
    if co == null {
        return (false, -38, 0);
    }
    unsafe runtime::wait_note_co(co, runtime::WK_IO, fd_note as usize);
    atomic::fence(4);
    if unsafe atomic::load_i32(&mut unsafe G_PROACTOR_STOPPING, 4) != 0 {
        unsafe runtime::wait_clear_co(co);
        return (false, -125, 0);
    }
    let mut op = UringOp {
        co: co,
        token: 0,
        ack: 0,
        owner: -1,
        state: OP_NEW,
        result: -125,
        cqe_flags: 0,
        need_notif: if need_notif {
            1
        } else {
            0
        },
        got_data: 0,
        got_notif: 0,
        pad0: 0,
        sqe: sqe,
        cnext: 0,
        anext: null,
        aprev: null,
    };
    let token = unsafe runtime::park_begin(co);
    op.token = token;
    let reason = unsafe runtime::park_timed(token, deadline, commit_uring_op, &mut op, true);
    if deadline != 0 {
        unsafe runtime::cancel_timer(co);
    }
    let ok = reason == runtime::WR_IO;
    if !ok {
        op.ack = unsafe runtime::park_begin(co);
        let _ = unsafe runtime::park_timed(op.ack, 0, commit_uring_disarm, &mut op, false);
    }
    unsafe runtime::wait_clear_co(co);
    unsafe runtime::park_done(co);
    if runtime::cancel_after_wait(true) {
        return (false, -125, 0);
    }
    return (ok, op.result, op.cqe_flags);
}

@platform(linux)
fn commit_uring_batch(p: *mut void) {
    let bw = p as *mut BatchWait;
    let me = sc_runtime::sc_rt_widx_get();
    if me < 0 || unsafe atomic::load_i32(&mut unsafe G_PROACTOR_STOPPING, 4) != 0 {
        let total = unsafe (*bw).total;
        for i in 0..total {
            unsafe (*bw).results[i] = -125;
        }
        unsafe (*bw).done = total;
        let _ = unsafe runtime::wake_as((*bw).co, (*bw).token, runtime::WR_IO);
        return;
    }
    let wr = ensure_worker_ring(me as usize);
    if wr == null {
        let total = unsafe (*bw).total;
        for i in 0..total {
            unsafe (*bw).results[i] = -38;
        }
        unsafe (*bw).done = total;
        let _ = unsafe runtime::wake_as((*bw).co, (*bw).token, runtime::WR_IO);
        return;
    }
    unsafe (*bw).owner = me;
    let total = unsafe (*bw).total;
    for i in 0..total {
        let sqe = unsafe wr_get_sqe(wr);
        if sqe == null {
            unsafe {
                (*bw).results[i] = -11;
                (*bw).done = (*bw).done + 1;
            }
            continue;
        }
        let slot = unsafe ((*bw).slots + i);
        unsafe {
            (*slot).parent = bw;
            (*slot).index = i;
            *sqe = (*bw).sqes[i];
            (*sqe).user_data = (slot as usize) as u64 | UD_BATCH_TAG;
            (*wr).inflight = (*wr).inflight + 1;
        }
    }
    let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    if unsafe (*bw).done == total {
        let _ = unsafe runtime::wake_as((*bw).co, (*bw).token, runtime::WR_IO);
    }
}

@platform(linux)
fn commit_uring_batch_disarm(p: *mut void) {
    let bw = p as *mut BatchWait;
    let owner = unsafe (*bw).owner;
    if owner < 0 || owner as usize >= MAX_WRINGS {
        let _ = unsafe runtime::wake_as((*bw).co, (*bw).ack, runtime::WR_IO);
        return;
    }
    let wr = uring_load_wr(owner as usize);
    if wr == null {
        let _ = unsafe runtime::wake_as((*bw).co, (*bw).ack, runtime::WR_IO);
        return;
    }
    let hp = &mut unsafe (*wr).bcancel_head;
    let mut old = unsafe atomic::load_usize(hp, 1);
    loop {
        unsafe (*bw).cnext = old;
        if unsafe atomic::cas_usize(hp, old, bw as usize, true, 4, 1) {
            break;
        }
        old = unsafe atomic::load_usize(hp, 1);
    }
    unsafe sc_uring::sc_uring_wake(&mut (*wr).ring);
    unsafe runtime::wake_all_workers();
}

/// Submit `count` SQEs in one worker commit and park the calling coroutine once until all complete.
@platform(linux)
pub unsafe fn uring_submit_batch(sqes: *const sc_uring::IoUringSqe, results: *mut i32, count: usize) bool {
    if count == 0 {
        return true;
    }
    let co = runtime::current();
    if co == null {
        return false;
    }
    let mut slots = Vector::<BatchSlot>::with_capacity(count);
    for i in 0..count {
        slots.push(BatchSlot { parent: null, index: i });
    }
    unsafe runtime::wait_note_co(co, runtime::WK_IO, 0);
    atomic::fence(4);
    let mut bw = BatchWait {
        co: co,
        token: 0,
        ack: 0,
        owner: -1,
        cancelled: 0,
        total: count,
        done: 0,
        sqes: sqes,
        results: results,
        slots: slots.as_mut_ptr(),
        cnext: 0,
    };
    let token = unsafe runtime::park_begin(co);
    bw.token = token;
    let reason = unsafe runtime::park_timed(token, 0, commit_uring_batch, &mut bw, true);
    let ok = reason == runtime::WR_IO;
    if !ok {
        bw.ack = unsafe runtime::park_begin(co);
        let _ = unsafe runtime::park_timed(bw.ack, 0, commit_uring_batch_disarm, &mut bw, false);
    }
    unsafe runtime::wait_clear_co(co);
    unsafe runtime::park_done(co);
    if runtime::cancel_after_wait(true) {
        return false;
    }
    return ok;
}

// High-level Linux `io_uring` operations used by `std::parallel::io` and `std::net`.

@platform(linux)
pub unsafe fn uring_read(fd: i32, buf: *mut u8, len: usize, offset: i64, deadline: u64) isize {
    loop {
        let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_READ;
        sqe.fd = fd;
        sqe.addr = (buf as usize) as u64;
        sqe.len = if len > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            len as u32
        };
        sqe.off = offset as u64;
        let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, deadline, false);
        if !ok {
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !unsafe uring_poll(fd, false, deadline) {
                return -1;
            }
            continue;
        }
        if res < 0 {
            errno::set_errno(-res);
            return -1;
        }
        return res as isize;
    }
}

@platform(linux)
pub unsafe fn uring_write(fd: i32, buf: *const u8, len: usize, offset: i64, deadline: u64) isize {
    loop {
        let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_WRITE;
        sqe.fd = fd;
        sqe.addr = (buf as usize) as u64;
        sqe.len = if len > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            len as u32
        };
        sqe.off = offset as u64;
        let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, deadline, false);
        if !ok {
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !unsafe uring_poll(fd, true, deadline) {
                return -1;
            }
            continue;
        }
        if res < 0 {
            errno::set_errno(-res);
            return -1;
        }
        return res as isize;
    }
}

@platform(linux)
pub unsafe fn uring_recv(fd: i32, buf: *mut u8, len: usize, flags: u32, deadline: u64) isize {
    loop {
        let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_RECV;
        sqe.fd = fd;
        sqe.addr = (buf as usize) as u64;
        sqe.len = if len > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            len as u32
        };
        sqe.op_flags = flags;
        let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, deadline, false);
        if !ok {
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !unsafe uring_poll(fd, false, deadline) {
                return -1;
            }
            continue;
        }
        if res < 0 {
            errno::set_errno(-res);
            return -1;
        }
        return res as isize;
    }
}

@platform(linux)
pub unsafe fn uring_send(fd: i32, buf: *const u8, len: usize, flags: u32, deadline: u64) isize {
    loop {
        let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_SEND;
        sqe.fd = fd;
        sqe.addr = (buf as usize) as u64;
        sqe.len = if len > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            len as u32
        };
        sqe.op_flags = flags | sc_uring::MSG_NOSIGNAL;
        let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, deadline, false);
        if !ok {
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !unsafe uring_poll(fd, true, deadline) {
                return -1;
            }
            continue;
        }
        if res < 0 {
            errno::set_errno(-res);
            return -1;
        }
        return res as isize;
    }
}

@platform(linux)
pub unsafe fn uring_send_zc(fd: i32, buf: *const u8, len: usize, flags: u32, deadline: u64) isize {
    if (probe_uring_once() & sc_uring::CAP_SEND_ZC) == 0 {
        return unsafe uring_send(fd, buf, len, flags, deadline);
    }
    loop {
        let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_SEND_ZC;
        sqe.fd = fd;
        sqe.addr = (buf as usize) as u64;
        sqe.len = if len > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            len as u32
        };
        sqe.op_flags = flags | sc_uring::MSG_NOSIGNAL;
        let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, deadline, true);
        if !ok {
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !unsafe uring_poll(fd, true, deadline) {
                return -1;
            }
            continue;
        }
        if res < 0 {
            errno::set_errno(-res);
            return -1;
        }
        return res as isize;
    }
}

@platform(linux)
pub unsafe fn uring_accept(lfd: i32, deadline: u64) i32 {
    loop {
        let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_ACCEPT;
        sqe.fd = lfd;
        sqe.op_flags = sc_uring::SOCK_NONBLOCK | sc_uring::SOCK_CLOEXEC;
        let (ok, res, _) = unsafe uring_submit_sqe(sqe, lfd, deadline, false);
        if !ok {
            errno::set_errno(125); // ECANCELED
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !unsafe uring_poll(lfd, false, deadline) {
                errno::set_errno(125);
                return -1;
            }
            continue;
        }
        if res < 0 {
            errno::set_errno(-res);
            return -1;
        }
        let one: i32 = 1;
        let _ = unsafe setsockopt(res, IPPROTO_TCP_SOL, TCP_NODELAY_OPT, (&one) as *const i32, sizeof(i32) as u32);
        return res;
    }
}

@platform(linux)
pub unsafe fn uring_poll(fd: i32, write: bool, deadline: u64) bool {
    loop {
        let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_POLL_ADD;
        sqe.fd = fd;
        sqe.op_flags = if write {
            sc_uring::POLLOUT_MASK | sc_uring::POLLERR_MASK | sc_uring::POLLHUP_MASK
        } else {
            sc_uring::POLLIN_MASK | sc_uring::POLLERR_MASK | sc_uring::POLLHUP_MASK
        };
        let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, deadline, false);
        if !ok {
            return false;
        }
        if res == -4 || res == -11 {
            continue;
        }
        return res >= 0;
    }
}

@platform(linux)
pub unsafe fn uring_readv(fd: i32, iovs: *const sc_uring::Iovec, iovcnt: u32, offset: i64) isize {
    let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_READV;
    sqe.fd = fd;
    sqe.addr = (iovs as usize) as u64;
    sqe.len = iovcnt;
    sqe.off = offset as u64;
    let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, 0, false);
    if !ok {
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return res as isize;
}

@platform(linux)
pub unsafe fn uring_writev(fd: i32, iovs: *const sc_uring::Iovec, iovcnt: u32, offset: i64) isize {
    let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_WRITEV;
    sqe.fd = fd;
    sqe.addr = (iovs as usize) as u64;
    sqe.len = iovcnt;
    sqe.off = offset as u64;
    let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, 0, false);
    if !ok {
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return res as isize;
}

@platform(linux)
pub unsafe fn uring_openat(path_cstr: *const char, flags: u32, mode: u32) i32 {
    if (probe_uring_once() & sc_uring::CAP_OPENAT) == 0 || runtime::current() == null {
        return unsafe fcntl::open(path_cstr, flags as i32, mode);
    }
    let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_OPENAT;
    sqe.fd = sc_uring::AT_FDCWD;
    sqe.addr = (path_cstr as usize) as u64;
    sqe.len = mode;
    sqe.op_flags = flags;
    let (ok, res, _) = unsafe uring_submit_sqe(sqe, -1, 0, false);
    if !ok {
        errno::set_errno(125);
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return res;
}

@platform(linux)
pub unsafe fn uring_close(fd: i32) i32 {
    if runtime::current() == null {
        return unsafe unistd::close(fd);
    }
    let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_CLOSE;
    sqe.fd = fd;
    let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, 0, false);
    if !ok {
        return unsafe unistd::close(fd);
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return 0;
}

@platform(linux)
pub unsafe fn uring_fsync(fd: i32, datasync: bool) i32 {
    let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_FSYNC;
    sqe.fd = fd;
    sqe.op_flags = if datasync {
        sc_uring::IORING_FSYNC_DATASYNC
    } else {
        0u32
    };
    let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, 0, false);
    if !ok {
        errno::set_errno(125);
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return 0;
}

@platform(linux)
pub unsafe fn uring_statx_size(fd: i32) i64 {
    if (probe_uring_once() & sc_uring::CAP_STATX) == 0 || runtime::current() == null {
        return -1;
    }
    let mut stx = unsafe Reflect::zeroed::<sc_uring::StatxBuf>();
    let empty: [u8; 1] = [0u8];
    let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_STATX;
    sqe.fd = fd;
    sqe.addr = (((&empty[0]) as *const u8) as usize) as u64;
    sqe.off = (((&mut stx) as *mut sc_uring::StatxBuf) as usize) as u64;
    sqe.len = sc_uring::STATX_BASIC_STATS;
    sqe.op_flags = sc_uring::AT_EMPTY_PATH;
    let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd, 0, false);
    if !ok || res < 0 {
        return -1;
    }
    return stx.stx_size as i64;
}

@platform(linux)
pub unsafe fn uring_splice(fd_in: i32, off_in: i64, fd_out: i32, off_out: i64, len: u32) isize {
    let mut sqe = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_SPLICE;
    sqe.fd = fd_out;
    sqe.off = off_out as u64;
    sqe.addr = off_in as u64;
    sqe.len = len;
    sqe.splice_fd_in = fd_in;
    let (ok, res, _) = unsafe uring_submit_sqe(sqe, fd_out, 0, false);
    if !ok {
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return res as isize;
}

/// Cancel any in-flight `io_uring` operations on `fd` across all active worker rings before close.
@platform(linux)
pub fn cancel_fd(fd: i32) {
    if unsafe atomic::load_i32(&mut unsafe G_ACTIVE_RINGS, 1) == 0 {
        return;
    }
    if runtime::tasks_waiting(runtime::WK_IO) == 0 {
        return;
    }
    let me = sc_runtime::sc_rt_widx_get();
    let my_wr = if me >= 0 {
        uring_load_wr(me as usize)
    } else {
        null
    };
    for i in 0..MAX_WRINGS {
        let wr = uring_load_wr(i);
        if wr == null {
            continue;
        }
        if me >= 0 && i == me as usize {
            if unsafe (*wr).inflight > 0 {
                unsafe wr_submit_cancel_fd(wr, fd);
                let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
            }
            continue;
        }
        if unsafe atomic::load_usize(&mut (*wr).inflight, 1) == 0 {
            continue;
        }
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*wr).close_spin);
        let n = unsafe (*wr).close_n;
        if n < CLOSE_FD_CAP {
            unsafe {
                (*wr).close_fds[n] = fd;
                (*wr).close_n = n + 1;
            }
        } else {
            unsafe (*wr).close_overflow = 1;
        }
        let target = unsafe (*wr).close_req_gen + 1;
        unsafe atomic::store_u64(&mut (*wr).close_req_gen, target, 2);
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*wr).close_spin);
        unsafe sc_uring::sc_uring_wake(&mut (*wr).ring);
        unsafe runtime::wake_all_workers();
        let mut spins: i32 = 0;
        while unsafe atomic::load_u64(&mut (*wr).close_done_gen, 1) < target && spins < 41024 {
            if uring_load_wr(i) == null {
                break;
            }
            if my_wr != null {
                let _ = unsafe wr_drain_cancels(my_wr);
            }
            if spins < 1024 {
                sc_runtime::sc_rt_thread_yield();
            } else {
                if (spins & 63) == 0 {
                    unsafe sc_uring::sc_uring_wake(&mut (*wr).ring);
                    unsafe runtime::wake_all_workers();
                }
                sc_runtime::sc_rt_sleep_ns(50000);
            }
            spins = spins + 1;
        }
        // Never leave a stale fd queued in `close_fds` after giving up, or a future socket
        // reusing `fd` would be spuriously cancelled when worker `i` eventually drains.
        if uring_load_wr(i) != null && unsafe atomic::load_u64(&mut (*wr).close_done_gen, 1) < target {
            unsafe sc_runtime::sc_rt_spin_lock(&mut (*wr).close_spin);
            let cur_n = unsafe (*wr).close_n;
            let mut w: usize = 0;
            for k in 0..cur_n {
                if unsafe (*wr).close_fds[k] != fd {
                    if w != k {
                        unsafe (*wr).close_fds[w] = unsafe (*wr).close_fds[k];
                    }
                    w = w + 1;
                }
            }
            unsafe (*wr).close_n = w;
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*wr).close_spin);
        }
    }
}

/// Cancel and settle all in-flight operations across every active per-worker `io_uring` ring.
@platform(linux)
pub fn shutdown() {
    if unsafe atomic::load_i32(&mut unsafe G_ACTIVE_RINGS, 1) == 0 {
        return;
    }
    unsafe atomic::store_i32(&mut unsafe G_PROACTOR_STOPPING, 1, 4);
    unsafe runtime::wake_all_workers();
    let mut spins: i32 = 0;
    while runtime::tasks_waiting(runtime::WK_IO) != 0 && spins < 200000 {
        if spins % 64 == 0 {
            unsafe runtime::wake_all_workers();
        }
        sc_runtime::sc_rt_thread_yield();
        spins = spins + 1;
    }
    unsafe atomic::store_i32(&mut unsafe G_PROACTOR_STOPPING, 0, 4);
}

// ==========================================================================================================
// Windows: native IOCP overlapped completion proactor (sockets + files, zero FD_SETSIZE cap)
// ==========================================================================================================

@platform(windows)
const IOCP_OP_RECV: i32 = 1;
@platform(windows)
const IOCP_OP_SEND: i32 = 2;
@platform(windows)
const IOCP_OP_READ_FILE: i32 = 3;
@platform(windows)
const IOCP_OP_WRITE_FILE: i32 = 4;

@platform(windows)
const IOP_NEW: i32 = 0;
@platform(windows)
const IOP_INFLIGHT: i32 = 1;
@platform(windows)
const IOP_DONE: i32 = 2;
@platform(windows)
const IOP_CANCELLED: i32 = 3;

// `ov` MUST remain field 0 (`@ordered`) so `entry.overlapped as *mut IocpOp` recovers the record.
@platform(windows)
@no_const
@ordered
struct IocpOp {
    pub ov: sc_iocp::Overlapped,
    pub wbuf: sc_iocp::WsaBuf,
    pub wsa_flags: u32,
    pub kind: i32,
    pub fd: i32,
    pub pad0: i32,
    pub handle: *mut void,
    pub offset: u64,
    pub buf: *mut u8,
    pub len: u32,
    pub state: i32, // atomic IOP_*
    pub co: *mut runtime::Coroutine,
    pub token: u32,
    pub ack: u32,
    pub result: isize,
}

@platform(windows)
@no_const
struct IocpEngine {
    pub port: *mut void,
    pub thread: *mut void,
    pub stopping: i32, // atomic
    pub inflight: i32, // atomic
}

@platform(windows)
static mut G_IOCP_MODE: i32 = 0; // 0 = uninit, 1 = wsapoll fallback forced, 2 = iocp active
@platform(windows)
static mut G_IOCP_STATE: i32 = 0; // 0 = off, 1 = starting, 2 = running, 3 = stopping
@platform(windows)
static mut G_IOCP: *mut IocpEngine = null;

@platform(windows)
pub fn uring_active() bool {
    return false;
}

@platform(windows)
pub fn iocp_active() bool {
    let mp = &mut unsafe G_IOCP_MODE;
    let m = unsafe atomic::load_i32(mp, 1);
    if m != 0 {
        return m == 2;
    }
    let e = stdlib::get_env("SC_IO_BACKEND");
    if e.is_some() {
        let v = e.unwrap();
        let s = v.as_str();
        if s == "wsapoll" || s == "select" || s == "reactor" {
            unsafe atomic::store_i32(mp, 1, 2);
            return false;
        }
    }
    unsafe atomic::store_i32(mp, 2, 2);
    return true;
}

@platform(windows)
pub fn backend_name() str<'static> {
    if iocp_active() {
        return "iocp";
    }
    return "wsapoll";
}

@platform(windows)
pub fn capabilities() IoCaps {
    let on = iocp_active();
    return IoCaps {
        per_worker_rings: false,
        async_files: on,
        multishot: false,
        buf_ring: false,
        fixed_buffers: false,
        fixed_files: false,
        send_zc: false,
        splice: false,
        single_issuer: false,
        defer_taskrun: false,
    };
}

@platform(windows)
fn iocp_loop(arg: *mut void) *mut void {
    let eng = arg as *mut IocpEngine;
    let mut entries = unsafe Reflect::zeroed::<[sc_iocp::OverlappedEntry; 256]>();
    loop {
        let stopping = unsafe atomic::load_i32(&mut (*eng).stopping, 4) != 0;
        if stopping && unsafe atomic::load_i32(&mut (*eng).inflight, 4) == 0 {
            break;
        }
        let to = if stopping {
            50
        } else {
            -1
        };
        let n = unsafe sc_iocp::sc_iocp_wait((*eng).port, &mut entries[0], 256, to);
        if n <= 0 {
            continue;
        }
        for i in 0..n as usize {
            let e = &entries[i];
            if e.completion_key == sc_iocp::WAKE_KEY || e.overlapped == null {
                continue;
            }
            let op = e.overlapped as *mut IocpOp;
            let h = if unsafe ((*op).kind == IOCP_OP_RECV || (*op).kind == IOCP_OP_SEND) {
                ptr::from_addr_mut::<void>(((unsafe (*op).fd) as u32) as usize)
            } else {
                unsafe (*op).handle
            };
            unsafe (*op).result = unsafe sc_iocp::sc_iocp_decode_entry(h, e);
            let _ = unsafe atomic::sub_i32(&mut (*eng).inflight, 1, 4);
            let prev = unsafe atomic::swap_i32(&mut (*op).state, IOP_DONE, 4);
            if prev == IOP_CANCELLED {
                let _ = unsafe runtime::wake_as((*op).co, (*op).ack, runtime::WR_IO);
            } else {
                let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
            }
        }
    }
    return null;
}

@platform(windows)
fn ensure_iocp() *mut IocpEngine {
    let sp = &mut unsafe G_IOCP_STATE;
    loop {
        let st = unsafe atomic::load_i32(sp, 1);
        if st == 2 {
            return unsafe G_IOCP;
        }
        if st == 3 {
            return null;
        }
        if st == 0 && unsafe atomic::cas_i32(sp, 0, 1, false, 4, 0) {
            let port = unsafe sc_iocp::sc_iocp_new();
            if port == null {
                unsafe atomic::store_i32(sp, 0, 4);
                return null;
            }
            let eng = (unsafe stdlib::calloc(1, sizeof(IocpEngine))) as *mut IocpEngine;
            if eng == null {
                unsafe sc_iocp::sc_iocp_free(port);
                unsafe atomic::store_i32(sp, 0, 4);
                return null;
            }
            unsafe {
                *eng = IocpEngine { port: port, thread: null, stopping: 0, inflight: 0 };
            }
            let mut th: *mut void = null;
            if unsafe sc_runtime::sc_rt_thread_create(&mut th, iocp_loop, eng) != 0 {
                unsafe sc_iocp::sc_iocp_free(port);
                unsafe stdlib::free(eng);
                unsafe atomic::store_i32(sp, 0, 4);
                return null;
            }
            unsafe (*eng).thread = th;
            unsafe G_IOCP = eng;
            unsafe atomic::store_i32(sp, 2, 2);
            return eng;
        }
        sc_runtime::sc_rt_thread_yield();
    }
}

@platform(windows)
fn commit_iocp_op(p: *mut void) {
    let op = p as *mut IocpOp;
    let eng = ensure_iocp();
    if eng == null || unsafe atomic::load_i32(&mut (*eng).stopping, 4) != 0 {
        unsafe (*op).result = (-sc_iocp::ERROR_OPERATION_ABORTED) as isize;
        unsafe atomic::store_i32(&mut (*op).state, IOP_DONE, 4);
        let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
        return;
    }
    let _ = unsafe atomic::add_i32(&mut (*eng).inflight, 1, 4);
    unsafe atomic::store_i32(&mut (*op).state, IOP_INFLIGHT, 4);
    let kind = unsafe (*op).kind;
    let rc: i32 = if kind == IOCP_OP_RECV {
        let _ = unsafe sc_iocp::sc_iocp_attach_socket((*eng).port, (*op).fd, 1);
        unsafe sc_iocp::sc_iocp_wsa_recv((*op).fd, &mut (*op).wbuf, &mut (*op).wsa_flags, &mut (*op).ov)
    } else if kind == IOCP_OP_SEND {
        let _ = unsafe sc_iocp::sc_iocp_attach_socket((*eng).port, (*op).fd, 1);
        unsafe sc_iocp::sc_iocp_wsa_send((*op).fd, &mut (*op).wbuf, &mut (*op).ov)
    } else if kind == IOCP_OP_READ_FILE {
        unsafe sc_iocp::sc_iocp_read_file((*op).handle, (*op).buf, (*op).len, (*op).offset, &mut (*op).ov)
    } else {
        unsafe sc_iocp::sc_iocp_write_file((*op).handle, (*op).buf, (*op).len, (*op).offset, &mut (*op).ov)
    };
    if rc != 0 {
        // Immediate error or immediate EOF: no completion packet was queued to IOCP.
        let _ = unsafe atomic::sub_i32(&mut (*eng).inflight, 1, 4);
        unsafe (*op).result = if rc == 1 {
            0
        } else {
            rc as isize
        };
        unsafe atomic::store_i32(&mut (*op).state, IOP_DONE, 4);
        let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
    }
}

@platform(windows)
fn commit_iocp_cancel(p: *mut void) {
    let op = p as *mut IocpOp;
    let prev = unsafe atomic::swap_i32(&mut (*op).state, IOP_CANCELLED, 4);
    if prev == IOP_DONE {
        let _ = unsafe runtime::wake_as((*op).co, (*op).ack, runtime::WR_IO);
        return;
    }
    let kind = unsafe (*op).kind;
    if kind == IOCP_OP_RECV || kind == IOCP_OP_SEND {
        let _ = unsafe sc_iocp::sc_iocp_cancel_socket((*op).fd, &mut (*op).ov);
    } else {
        let _ = unsafe sc_iocp::sc_iocp_cancel((*op).handle, &mut (*op).ov);
    }
}

@platform(windows)
unsafe fn iocp_run_op(kind: i32, fd: i32, handle: *mut void, buf: *mut u8, len: usize, offset: u64, deadline: u64) isize {
    let co = runtime::current();
    if co == null {
        return -1;
    }
    let clamped: u32 = if len > 0x7FFFFFFFusize {
        0x7FFFFFFFu32
    } else {
        len as u32
    };
    unsafe runtime::wait_note_co(co, runtime::WK_IO, fd as usize);
    atomic::fence(4);
    let mut op = IocpOp {
        ov: unsafe Reflect::zeroed::<sc_iocp::Overlapped>(),
        wbuf: sc_iocp::WsaBuf { len: clamped, pad: 0, buf: buf },
        wsa_flags: 0,
        kind: kind,
        fd: fd,
        pad0: 0,
        handle: handle,
        offset: offset,
        buf: buf,
        len: clamped,
        state: IOP_NEW,
        co: co,
        token: 0,
        ack: 0,
        result: -1,
    };
    let token = unsafe runtime::park_begin(co);
    op.token = token;
    let reason = unsafe runtime::park_timed(token, deadline, commit_iocp_op, &mut op, true);
    if deadline != 0 {
        unsafe runtime::cancel_timer(co);
    }
    let ok = reason == runtime::WR_IO;
    if !ok {
        op.ack = unsafe runtime::park_begin(co);
        let _ = unsafe runtime::park_timed(op.ack, 0, commit_iocp_cancel, &mut op, false);
    }
    unsafe runtime::wait_clear_co(co);
    unsafe runtime::park_done(co);
    if runtime::cancel_after_wait(true) {
        return -1;
    }
    return if ok {
        op.result
    } else {
        -1
    };
}

@platform(windows)
pub unsafe fn iocp_socket_read(fd: i32, buf: *mut u8, len: usize, deadline: u64) isize {
    return unsafe iocp_run_op(IOCP_OP_RECV, fd, null, buf, len, 0, deadline);
}

@platform(windows)
pub unsafe fn iocp_socket_write(fd: i32, buf: *const u8, len: usize, deadline: u64) isize {
    return unsafe iocp_run_op(IOCP_OP_SEND, fd, null, ptr::cast_mut::<u8>(buf), len, 0, deadline);
}

@platform(windows)
pub unsafe fn iocp_file_open(path: str, read: bool, write: bool, create: bool, truncate: bool) *mut void {
    let np = switch ppath::native(path, IoOp::Open) {
        Ok(v) => v,
        Err(_) => {
            return sc_iocp::invalid_handle();
        },
    };
    let h = unsafe sc_iocp::sc_iocp_open_file(np.ptr(), read, write, create, truncate);
    if h != sc_iocp::invalid_handle() {
        let eng = ensure_iocp();
        if eng != null {
            let _ = unsafe sc_iocp::sc_iocp_attach_handle((*eng).port, h, 1);
        }
    }
    return h;
}

@platform(windows)
pub unsafe fn iocp_file_read_at(h: *mut void, offset: u64, buf: *mut u8, len: usize, deadline: u64) isize {
    return unsafe iocp_run_op(IOCP_OP_READ_FILE, -1, h, buf, len, offset, deadline);
}

@platform(windows)
pub unsafe fn iocp_file_write_at(h: *mut void, offset: u64, buf: *const u8, len: usize, deadline: u64) isize {
    return unsafe iocp_run_op(IOCP_OP_WRITE_FILE, -1, h, ptr::cast_mut::<u8>(buf), len, offset, deadline);
}

@platform(windows)
pub fn cancel_fd(fd: i32) {
    if fd >= 0 && unsafe atomic::load_i32(&mut unsafe G_IOCP_STATE, 1) == 2 {
        let _ = unsafe sc_iocp::sc_iocp_cancel_socket(fd, null);
    }
}

@platform(windows)
pub fn shutdown() {
    let sp = &mut unsafe G_IOCP_STATE;
    let st = unsafe atomic::load_i32(sp, 4);
    if st != 2 || !unsafe atomic::cas_i32(sp, 2, 3, false, 4, 0) {
        return;
    }
    let eng = unsafe G_IOCP;
    unsafe atomic::store_i32(&mut (*eng).stopping, 1, 4);
    unsafe sc_iocp::sc_iocp_wake((*eng).port);
    let _ = unsafe sc_runtime::sc_rt_thread_join((*eng).thread);
    unsafe sc_iocp::sc_iocp_free((*eng).port);
    unsafe stdlib::free(eng);
    unsafe G_IOCP = null;
    unsafe atomic::store_i32(sp, 0, 4);
}

// ==========================================================================================================
// macOS, iOS, Android, WASI: capability queries and no-op proactor hooks (handled by kqueue/epoll/blocking)
// ==========================================================================================================

@platform(macos | ios | android | wasm)
pub fn uring_active() bool {
    return false;
}

@platform(macos | ios | android | wasm)
pub fn iocp_active() bool {
    return false;
}

@platform(macos | ios)
pub fn backend_name() str<'static> {
    return "kqueue";
}

@platform(android)
pub fn backend_name() str<'static> {
    return "epoll";
}

@platform(wasm)
pub fn backend_name() str<'static> {
    return "wasi";
}

@platform(macos | ios | android | wasm)
pub fn capabilities() IoCaps {
    return IoCaps {
        per_worker_rings: false,
        async_files: true,
        multishot: false,
        buf_ring: false,
        fixed_buffers: false,
        fixed_files: false,
        send_zc: false,
        splice: false,
        single_issuer: false,
        defer_taskrun: false,
    };
}

@platform(macos | ios | android | wasm)
pub fn cancel_fd(_fd: i32) {}

@platform(macos | ios | android | wasm)
pub fn shutdown() {}
