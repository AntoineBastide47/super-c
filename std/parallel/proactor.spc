// Completion-based I/O proactor: per-worker `io_uring` rings on Linux (falling back to `epoll`)
// and IOCP overlapped completions on Windows. Lives under `std::parallel` so the runtime omits
// preemption ticks and mid-cleanup cancellation edges across ring submissions and park hand-offs.

import atomic;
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
    /// Whether each scheduler worker owns a dedicated completion ring.
    pub per_worker_rings: bool,
    /// Whether file operations run natively through the completion backend.
    pub async_files: bool,
    /// Whether multishot accept and receive operations are supported.
    pub multishot: bool,
    /// Whether kernel-managed provided buffer rings are supported.
    pub buf_ring: bool,
    /// Whether pre-registered fixed buffers are supported.
    pub fixed_buffers: bool,
    /// Whether pre-registered fixed file descriptor tables are supported.
    pub fixed_files: bool,
    /// Whether zero-copy socket send (`IORING_OP_SEND_ZC`) is supported.
    pub send_zc: bool,
    /// Whether asynchronous `splice` is supported.
    pub splice: bool,
    /// Whether `IORING_SETUP_SINGLE_ISSUER` is enabled on worker rings.
    pub single_issuer: bool,
    /// Whether `IORING_SETUP_DEFER_TASKRUN` is enabled on worker rings.
    pub defer_taskrun: bool,
}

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

@platform(linux)
const UD_WAKE: u64 = 1;
@platform(linux)
const UD_CANCEL: u64 = 2;
@platform(linux)
const UD_BATCH_TAG: u64 = 3;
@platform(linux)
const UD_TAG_MASK: u64 = 3;

@platform(linux)
const OP_NEW: i32 = 0;
@platform(linux)
const OP_INFLIGHT: i32 = 1;
@platform(linux)
const OP_DONE: i32 = 2;
@platform(linux)
const OP_CANCELLED: i32 = 3;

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

@platform(linux)
static mut G_WRINGS: [*mut WorkerRing; MAX_WRINGS] = [[0] = null as *mut WorkerRing];

// Single in-flight Linux `io_uring` operation record linking a parked coroutine to its SQE/CQE.
// Owned by the submitting coroutine's stack (or ring cancel list until kernel CQE arrival); `state`
// arbitrates completion vs cancellation via atomic CAS, and zero-copy ops wait for both `got_data` and `got_notif`.
@platform(linux)
@no_const
struct UringOp {
    pub co: *mut runtime::Coroutine, // parked coroutine to wake on completion
    pub token: u32, // coroutine park-generation token
    pub ack: u32, // atomic handoff flag ensuring coroutine is safely parked before resume
    pub owner: i32, // scheduler worker index owning the `WorkerRing` that submitted this op
    pub state: i32, // atomic lifecycle state (`OP_PENDING`, `OP_DONE`, `OP_CANCELLED`)
    pub result: i32, // CQE `res` written by the ring reaper before waking `co`
    pub cqe_flags: u32, // CQE `flags` (e.g., buffer ID for provided-buffer rings)
    pub need_notif: u8, // non-zero for zero-copy sends requiring a second `IORING_CQE_F_NOTIF` CQE
    pub got_data: u8, // set once the primary data CQE arrives
    pub got_notif: u8, // set once the zero-copy buffer-release notification CQE arrives
    pub pad0: u8,
    pub sqe: sc_uring::IoUringSqe, // prepared submission entry copied into the ring SQ
    pub cnext: usize, // Treiber-stack next pointer on `WorkerRing.cancel_head`
    pub anext: *mut UringOp, // doubly-linked active-ops list on the owning `WorkerRing`
    pub aprev: *mut UringOp,
}

// Per-SQE CQE user_data tag identifying one element of a multi-op `BatchWait`.
@platform(linux)
@no_const
struct BatchSlot {
    pub parent: *mut BatchWait,
    pub index: usize, // index into `parent.results`
}

// Multi-SQE `io_uring` batch completion barrier parking one coroutine until all `total` ops finish.
@platform(linux)
@no_const
struct BatchWait {
    pub co: *mut runtime::Coroutine,
    pub token: u32,
    pub ack: u32,
    pub owner: i32, // submitting worker index
    pub cancelled: i32, // atomic flag set when the waiting coroutine is cancelled before completion
    pub total: usize, // total submitted SQEs in this batch
    pub done: usize, // completed CQE count; wakes `co` when `done == total`
    pub sqes: *const sc_uring::IoUringSqe,
    pub results: *mut i32, // caller-supplied result array of length `total`
    pub slots: *mut BatchSlot, // parallel `BatchSlot` tags passed via SQE `user_data`
    pub cnext: usize, // Treiber-stack next pointer on `WorkerRing.bcancel_head`
}

@platform(linux)
const CLOSE_FD_CAP: usize = 64;

// Per-scheduler-worker Linux `io_uring` ring state owned exclusively by one worker thread.
// Cross-thread cancellations push lock-free onto `cancel_head`/`bcancel_head`; cross-thread closes
// enqueue under `close_spin` and synchronize via `close_req_gen`/`close_done_gen`.
@platform(linux)
@no_const
struct WorkerRing {
    pub ring: sc_uring::Uring,
    pub inflight: usize, // active un-reaped SQEs on `ring`
    pub active_head: *mut UringOp, // doubly-linked list of active single ops (worker-thread-only)
    pub cancel_head: usize, // lock-free Treiber stack of `*mut UringOp` awaiting `ASYNC_CANCEL`
    pub bcancel_head: usize, // lock-free Treiber stack of `*mut BatchWait` awaiting cancel
    pub close_spin: i32, // spinlock guarding `close_fds` and `close_n`
    pub close_overflow: i32, // set if `close_fds` overflowed, forcing a full active-op scan
    pub close_n: usize,
    pub close_fds: [i32; CLOSE_FD_CAP],
    pub close_req_gen: u64, // incremented on each close request
    pub close_done_gen: u64, // advanced by worker after draining cancellations for `close_req_gen`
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

/// Returns whether per-worker `io_uring` rings are active.
@platform(linux)
pub fn uring_active() bool {
    return probe_uring_once() != 0;
}

/// Returns the probed `io_uring` capability bitmask.
@platform(linux)
pub fn uring_caps() u32 {
    return probe_uring_once();
}

/// Returns whether Windows IOCP completion I/O is active (`false` on Linux).
@platform(linux)
pub fn iocp_active() bool {
    return false;
}

/// Returns the name of the active I/O backend (`"io_uring"` or `"epoll"`).
@platform(linux)
pub fn backend_name() str<'static> {
    if uring_active() {
        return "io_uring";
    }
    return "epoll";
}

/// Returns the runtime capability set for the active Linux I/O backend.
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

@platform(linux)
unsafe fn wr_get_sqe(wr: *mut WorkerRing) *mut sc_uring::IoUringSqe {
    let sqe = sc_uring::sc_uring_get_sqe(&mut (*wr).ring);
    if sqe != null {
        return sqe;
    }
    let _ = sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    let sqe2 = sc_uring::sc_uring_get_sqe(&mut (*wr).ring);
    if sqe2 != null {
        return sqe2;
    }
    let _ = wr_reap_cqes(wr);
    let _ = sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    return sc_uring::sc_uring_get_sqe(&mut (*wr).ring);
}

@platform(linux)
unsafe fn wr_arm_wake(wr: *mut WorkerRing) {
    if (*wr).ring.wake_armed != 0 {
        return;
    }
    let sqe = wr_get_sqe(wr);
    if sqe == null {
        return;
    }
    {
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
    {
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
    {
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
    let sqe = wr_get_sqe(wr);
    if sqe == null {
        return;
    }
    {
        (*sqe).opcode = sc_uring::IORING_OP_ASYNC_CANCEL;
        (*sqe).addr = ud;
        (*sqe).user_data = UD_CANCEL;
    }
}

@platform(linux)
unsafe fn wr_submit_cancel_fd(wr: *mut WorkerRing, fd: i32) {
    let sqe = wr_get_sqe(wr);
    if sqe == null {
        return;
    }
    {
        (*sqe).opcode = sc_uring::IORING_OP_ASYNC_CANCEL;
        (*sqe).fd = fd;
        (*sqe).op_flags = sc_uring::IORING_ASYNC_CANCEL_FD | sc_uring::IORING_ASYNC_CANCEL_ALL;
        (*sqe).user_data = UD_CANCEL;
    }
}

@platform(linux)
unsafe fn wr_submit_cancel_all(wr: *mut WorkerRing) {
    if ((*wr).ring.caps & sc_uring::CAP_COOP_TASKRUN) != 0 {
        let sqe = wr_get_sqe(wr);
        if sqe != null {
            {
                (*sqe).opcode = sc_uring::IORING_OP_ASYNC_CANCEL;
                (*sqe).op_flags = sc_uring::IORING_ASYNC_CANCEL_ANY | sc_uring::IORING_ASYNC_CANCEL_ALL;
                (*sqe).user_data = UD_CANCEL;
            }
            return;
        }
    }
    let mut cur = (*wr).active_head;
    while cur != null {
        let nxt = (*cur).anext;
        wr_submit_cancel_ud(wr, (cur as usize) as u64);
        cur = nxt;
    }
}

@platform(linux)
unsafe fn wr_drain_cancels(wr: *mut WorkerRing) bool {
    let mut woke = false;
    let raw = atomic::swap_usize(&mut (*wr).cancel_head, 0, 4);
    let mut cur = ptr::from_addr_mut::<UringOp>(raw);
    let mut need_flush = false;
    while cur != null {
        let nxt = ptr::from_addr_mut::<UringOp>((*cur).cnext);
        (*cur).cnext = 0;
        let st = (*cur).state;
        if st == OP_DONE {
            let _ = runtime::wake_as((*cur).co, (*cur).ack, runtime::WR_IO);
            woke = true;
        } else if st == OP_INFLIGHT {
            (*cur).state = OP_CANCELLED;
            wr_submit_cancel_ud(wr, (cur as usize) as u64);
            need_flush = true;
        }
        cur = nxt;
    }
    let braw = atomic::swap_usize(&mut (*wr).bcancel_head, 0, 4);
    let mut bcur = ptr::from_addr_mut::<BatchWait>(braw);
    while bcur != null {
        let nxt = ptr::from_addr_mut::<BatchWait>((*bcur).cnext);
        (*bcur).cnext = 0;
        if (*bcur).done >= (*bcur).total {
            let _ = runtime::wake_as((*bcur).co, (*bcur).ack, runtime::WR_IO);
            woke = true;
        } else {
            (*bcur).cancelled = 1;
            let total = (*bcur).total;
            for i in 0..total {
                let slot = (*bcur).slots + i;
                wr_submit_cancel_ud(wr, (slot as usize) as u64 | UD_BATCH_TAG);
            }
            need_flush = true;
        }
        bcur = nxt;
    }
    let mut close_target: u64 = 0;
    let mut have_close = false;
    if atomic::load_u64(&mut (*wr).close_req_gen, 1) != (*wr).close_done_gen {
        let mut fds: [i32; CLOSE_FD_CAP] = [0; CLOSE_FD_CAP];
        let mut nclose: usize = 0;
        let mut overflow = false;
        sc_runtime::sc_rt_spin_lock(&mut (*wr).close_spin);
        close_target = (*wr).close_req_gen;
        nclose = (*wr).close_n;
        overflow = (*wr).close_overflow != 0;
        for i in 0..nclose {
            fds[i] = (*wr).close_fds[i];
        }
        {
            (*wr).close_n = 0;
            (*wr).close_overflow = 0;
        }
        sc_runtime::sc_rt_spin_unlock(&mut (*wr).close_spin);
        have_close = true;
        if (*wr).inflight > 0 {
            if overflow {
                wr_submit_cancel_all(wr);
                need_flush = true;
            } else {
                for i in 0..nclose {
                    wr_submit_cancel_fd(wr, fds[i]);
                    need_flush = true;
                }
            }
        }
    }
    if need_flush {
        let _ = sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 0, false, 0);
    }
    if have_close {
        atomic::store_u64(&mut (*wr).close_done_gen, close_target, 2);
    }
    return woke;
}

@platform(linux)
unsafe fn wr_reap_cqes(wr: *mut WorkerRing) bool {
    let mut woke = false;
    let mut cqe = Reflect::zeroed::<sc_uring::IoUringCqe>();
    while sc_uring::sc_uring_peek_cqe(&mut (*wr).ring, &mut cqe) {
        let ud = cqe.user_data;
        if ud == UD_WAKE {
            sc_uring::sc_uring_drain_wake(&mut (*wr).ring);
            if (cqe.flags & sc_uring::IORING_CQE_F_MORE) == 0 {
                (*wr).ring.wake_armed = 0;
            }
            continue;
        }
        if ud == UD_CANCEL || ud == 0 {
            continue;
        }
        if (ud & UD_TAG_MASK) == UD_BATCH_TAG {
            let slot = ptr::from_addr_mut::<BatchSlot>((ud & ~UD_TAG_MASK) as usize);
            let bw = (*slot).parent;
            let idx = (*slot).index;
            (*bw).results[idx] = cqe.res;
            (*bw).done = (*bw).done + 1;
            if (*wr).inflight > 0 {
                (*wr).inflight = (*wr).inflight - 1;
            }
            if (*bw).done == (*bw).total {
                if (*bw).cancelled != 0 {
                    let _ = runtime::wake_as((*bw).co, (*bw).ack, runtime::WR_IO);
                } else {
                    let _ = runtime::wake_as((*bw).co, (*bw).token, runtime::WR_IO);
                }
                woke = true;
            }
            continue;
        }
        let op = ptr::from_addr_mut::<UringOp>(ud as usize);
        if (*op).need_notif != 0 {
            if (cqe.flags & sc_uring::IORING_CQE_F_NOTIF) != 0 {
                (*op).got_notif = 1;
            } else {
                (*op).result = cqe.res;
                (*op).cqe_flags = cqe.flags;
                (*op).got_data = 1;
                if (cqe.flags & sc_uring::IORING_CQE_F_MORE) == 0 {
                    (*op).got_notif = 1;
                }
            }
            if (*op).got_data == 0 || (*op).got_notif == 0 {
                continue;
            }
        } else {
            (*op).result = cqe.res;
            (*op).cqe_flags = cqe.flags;
        }
        wr_unlink_op(wr, op);
        if (*wr).inflight > 0 {
            (*wr).inflight = (*wr).inflight - 1;
        }
        if (*op).state == OP_CANCELLED {
            let _ = runtime::wake_as((*op).co, (*op).ack, runtime::WR_IO);
            woke = true;
        } else {
            (*op).state = OP_DONE;
            if runtime::wake_as((*op).co, (*op).token, runtime::WR_IO) {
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
    let p = unsafe atomic::load_usize(((&mut G_WRINGS[me]) as *mut *mut WorkerRing) as *mut usize, 1);
    return ptr::from_addr_mut::<WorkerRing>(p);
}

@platform(linux)
fn uring_poll_worker(me: usize) bool {
    let wr = uring_load_wr(me);
    if wr == null {
        return false;
    }
    let mut woke = unsafe wr_drain_cancels(wr);
    if unsafe atomic::load_i32(&mut G_PROACTOR_STOPPING, 1) != 0 && unsafe (*wr).inflight > 0 {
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
        return uring_poll_worker(me) || unsafe atomic::load_i32(&mut G_PROACTOR_STOPPING, 1) != 0;
    }
    let has_to = timeout_ns >= 0;
    let to_ns = if has_to {
        timeout_ns as u64
    } else {
        0u64
    };
    let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut (*wr).ring, 1, has_to, to_ns);
    let woke = uring_poll_worker(me);
    return woke || unsafe atomic::load_i32(&mut G_PROACTOR_STOPPING, 1) != 0;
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
    let _ = unsafe atomic::sub_i32(&mut G_ACTIVE_RINGS, 1, 4);
}

@platform(linux)
fn ensure_uring_hooks() {
    if unsafe atomic::load_i32(&mut G_HOOKS_INSTALLED, 1) == 2 {
        return;
    }
    if unsafe atomic::cas_i32(&mut G_HOOKS_INSTALLED, 0, 1, false, 4, 0) {
        unsafe runtime::set_io_hooks(uring_poll_worker, uring_pending, uring_park_wait, uring_wake, uring_worker_exit);
        unsafe atomic::store_i32(&mut G_HOOKS_INSTALLED, 2, 2);
        return;
    }
    while unsafe atomic::load_i32(&mut G_HOOKS_INSTALLED, 1) != 2 {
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
    if unsafe sc_uring::sc_uring_init(&mut (*wr).ring, RING_SQ_ENTRIES, RING_CQ_ENTRIES, caps) != 0 {
        unsafe stdlib::free(ptr::from_addr_mut::<void>(wr as usize));
        return null;
    }
    unsafe wr_arm_wake(wr);
    let _ = unsafe atomic::add_i32(&mut G_ACTIVE_RINGS, 1, 4);
    let slot = ((&mut unsafe G_WRINGS[me]) as *mut *mut WorkerRing) as *mut usize;
    unsafe atomic::store_usize(slot, wr as usize, 2);
    return wr;
}

@platform(linux)
fn commit_uring_op(p: *mut void) {
    let op = p as *mut UringOp;
    let me = sc_runtime::sc_rt_widx_get();
    if me < 0 || unsafe atomic::load_i32(&mut G_PROACTOR_STOPPING, 4) != 0 {
        unsafe (*op).result = -125;
        unsafe (*op).state = OP_DONE;
        let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
        return;
    }
    let wr = ensure_worker_ring(me as usize);
    if wr == null {
        unsafe (*op).result = -38;
        unsafe (*op).state = OP_DONE;
        let _ = unsafe runtime::wake_as((*op).co, (*op).token, runtime::WR_IO);
        return;
    }
    let sqe = unsafe wr_get_sqe(wr);
    if sqe == null {
        unsafe (*op).result = -11;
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

/// Submits one pre-filled `sqe` on the current worker's `io_uring` ring and parks until
/// completion, `deadline`, cancellation, or shutdown.
///
/// Returns `(completed_by_io, cqe_res, cqe_flags)`. When `need_notif` is true, waits for both
/// the data CQE and the zero-copy notification CQE.
///
/// Safety: Any pointers referenced inside `sqe` must remain valid until the kernel posts all
/// expected CQEs (including cancellation settlement).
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
    runtime::wait_note_co(co, runtime::WK_IO, fd_note as usize);
    atomic::fence(4);
    if atomic::load_i32(&mut G_PROACTOR_STOPPING, 4) != 0 {
        runtime::wait_clear_co(co);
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
    let token = runtime::park_begin(co);
    op.token = token;
    let reason = runtime::park_timed(token, deadline, commit_uring_op, &mut op, true);
    if deadline != 0 {
        runtime::cancel_timer(co);
    }
    let ok = reason == runtime::WR_IO;
    if !ok {
        op.ack = runtime::park_begin(co);
        let _ = runtime::park_timed(op.ack, 0, commit_uring_disarm, &mut op, false);
    }
    runtime::wait_clear_co(co);
    runtime::park_done(co);
    if runtime::cancel_after_wait(true) {
        return (false, -125, 0);
    }
    return (ok, op.result, op.cqe_flags);
}

@platform(linux)
fn commit_uring_batch(p: *mut void) {
    let bw = p as *mut BatchWait;
    let me = sc_runtime::sc_rt_widx_get();
    if me < 0 || unsafe atomic::load_i32(&mut G_PROACTOR_STOPPING, 4) != 0 {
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

/// Submits `count` SQEs in one worker commit and parks the current coroutine until all finish.
///
/// Returns `true` when executed via `io_uring`, writing each CQE result into `results[0..count]`.
///
/// Safety: `sqes` must point to `count` valid SQEs, `results` must point to `count` writable
/// `i32` slots, and all buffers referenced by `sqes` must outlive the call.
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
    runtime::wait_note_co(co, runtime::WK_IO, 0);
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
    let token = runtime::park_begin(co);
    bw.token = token;
    let reason = runtime::park_timed(token, 0, commit_uring_batch, &mut bw, true);
    let ok = reason == runtime::WR_IO;
    if !ok {
        bw.ack = runtime::park_begin(co);
        let _ = runtime::park_timed(bw.ack, 0, commit_uring_batch_disarm, &mut bw, false);
    }
    runtime::wait_clear_co(co);
    runtime::park_done(co);
    if runtime::cancel_after_wait(true) {
        return false;
    }
    return ok;
}

@platform(linux)
unsafe fn uring_rw_loop(
    opcode: u8,
    fd: i32,
    addr: u64,
    len: usize,
    off: u64,
    op_flags: u32,
    poll_write: bool,
    zc: bool,
    deadline: u64,
) isize {
    loop {
        let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = opcode;
        sqe.fd = fd;
        sqe.addr = addr;
        sqe.len = if len > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            len as u32
        };
        sqe.off = off;
        sqe.op_flags = op_flags;
        let (ok, res, _) = uring_submit_sqe(sqe, fd, deadline, zc);
        if !ok {
            errno::set_errno(
                if res < 0 {
                    -res
                } else {
                    125
                },
            );
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !uring_poll(fd, poll_write, deadline) {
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

/// Performs a completion-driven read of up to `len` bytes from `fd` at `offset` into `buf`.
///
/// Safety: `buf` must be writable for `len` bytes for the duration of the operation.
@platform(linux)
pub unsafe fn uring_read(fd: i32, buf: *mut u8, len: usize, offset: i64, deadline: u64) isize {
    return uring_rw_loop(
        sc_uring::IORING_OP_READ,
        fd,
        (buf as usize) as u64,
        len,
        offset as u64,
        0,
        false,
        false,
        deadline,
    );
}

/// Performs a completion-driven write of up to `len` bytes from `buf` to `fd` at `offset`.
///
/// Safety: `buf` must be readable for `len` bytes for the duration of the operation.
@platform(linux)
pub unsafe fn uring_write(fd: i32, buf: *const u8, len: usize, offset: i64, deadline: u64) isize {
    return uring_rw_loop(
        sc_uring::IORING_OP_WRITE,
        fd,
        (buf as usize) as u64,
        len,
        offset as u64,
        0,
        true,
        false,
        deadline,
    );
}

/// Receives up to `len` bytes from socket `fd` into `buf` with `flags` via `io_uring`.
///
/// Safety: `buf` must be writable for `len` bytes for the duration of the operation.
@platform(linux)
pub unsafe fn uring_recv(fd: i32, buf: *mut u8, len: usize, flags: u32, deadline: u64) isize {
    return uring_rw_loop(sc_uring::IORING_OP_RECV, fd, (buf as usize) as u64, len, 0, flags, false, false, deadline);
}

/// Sends up to `len` bytes from `buf` on socket `fd` with `flags` via `io_uring`.
///
/// Safety: `buf` must be readable for `len` bytes for the duration of the operation.
@platform(linux)
pub unsafe fn uring_send(fd: i32, buf: *const u8, len: usize, flags: u32, deadline: u64) isize {
    return uring_rw_loop(
        sc_uring::IORING_OP_SEND,
        fd,
        (buf as usize) as u64,
        len,
        0,
        flags | sc_uring::MSG_NOSIGNAL,
        true,
        false,
        deadline,
    );
}

/// Sends up to `len` bytes zero-copy (`IORING_OP_SEND_ZC`) from `buf` on socket `fd`.
///
/// Safety: `buf` must remain readable and unmodified until the kernel releases its DMA reference.
@platform(linux)
pub unsafe fn uring_send_zc(fd: i32, buf: *const u8, len: usize, flags: u32, deadline: u64) isize {
    if (probe_uring_once() & sc_uring::CAP_SEND_ZC) == 0 {
        return uring_send(fd, buf, len, flags, deadline);
    }
    return uring_rw_loop(
        sc_uring::IORING_OP_SEND_ZC,
        fd,
        (buf as usize) as u64,
        len,
        0,
        flags | sc_uring::MSG_NOSIGNAL,
        true,
        true,
        deadline,
    );
}

/// Accepts a non-blocking connection on listening socket `lfd` via `io_uring`.
///
/// Safety: `lfd` must remain an open listening socket until the call returns.
@platform(linux)
pub unsafe fn uring_accept(lfd: i32, deadline: u64) i32 {
    loop {
        let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_ACCEPT;
        sqe.fd = lfd;
        sqe.op_flags = sc_uring::SOCK_NONBLOCK | sc_uring::SOCK_CLOEXEC;
        let (ok, res, _) = uring_submit_sqe(sqe, lfd, deadline, false);
        if !ok {
            errno::set_errno(125);
            return -1;
        }
        if res == -4 {
            continue;
        }
        if res == -11 {
            if !uring_poll(lfd, false, deadline) {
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
        let _ = setsockopt(res, IPPROTO_TCP_SOL, TCP_NODELAY_OPT, (&one) as *const i32, sizeof(i32) as u32);
        return res;
    }
}

/// Polls `fd` for readability (`write == false`) or writability (`write == true`) via `io_uring`.
///
/// Safety: `fd` must remain open until the call returns.
@platform(linux)
pub unsafe fn uring_poll(fd: i32, write: bool, deadline: u64) bool {
    loop {
        let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
        sqe.opcode = sc_uring::IORING_OP_POLL_ADD;
        sqe.fd = fd;
        sqe.op_flags = if write {
            sc_uring::POLLOUT_MASK | sc_uring::POLLERR_MASK | sc_uring::POLLHUP_MASK
        } else {
            sc_uring::POLLIN_MASK | sc_uring::POLLERR_MASK | sc_uring::POLLHUP_MASK
        };
        let (ok, res, _) = uring_submit_sqe(sqe, fd, deadline, false);
        if !ok {
            errno::set_errno(
                if res < 0 {
                    -res
                } else {
                    125
                },
            );
            return false;
        }
        if res == -4 || res == -11 {
            continue;
        }
        if res < 0 {
            errno::set_errno(-res);
            return false;
        }
        return true;
    }
}

/// Performs a vectored read of `iovcnt` buffers from `fd` at `offset` via `io_uring`.
///
/// Safety: `iovs` must point to `iovcnt` valid `Iovec` entries whose buffers remain writable.
@platform(linux)
pub unsafe fn uring_readv(fd: i32, iovs: *const sc_uring::Iovec, iovcnt: u32, offset: i64) isize {
    let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_READV;
    sqe.fd = fd;
    sqe.addr = (iovs as usize) as u64;
    sqe.len = iovcnt;
    sqe.off = offset as u64;
    let (ok, res, _) = uring_submit_sqe(sqe, fd, 0, false);
    if !ok {
        errno::set_errno(
            if res < 0 {
                -res
            } else {
                125
            },
        );
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return res as isize;
}

/// Performs a vectored write of `iovcnt` buffers to `fd` at `offset` via `io_uring`.
///
/// Safety: `iovs` must point to `iovcnt` valid `Iovec` entries whose buffers remain readable.
@platform(linux)
pub unsafe fn uring_writev(fd: i32, iovs: *const sc_uring::Iovec, iovcnt: u32, offset: i64) isize {
    let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_WRITEV;
    sqe.fd = fd;
    sqe.addr = (iovs as usize) as u64;
    sqe.len = iovcnt;
    sqe.off = offset as u64;
    let (ok, res, _) = uring_submit_sqe(sqe, fd, 0, false);
    if !ok {
        errno::set_errno(
            if res < 0 {
                -res
            } else {
                125
            },
        );
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return res as isize;
}

/// Opens `path_cstr` relative to `AT_FDCWD` via `IORING_OP_OPENAT`.
///
/// Safety: `path_cstr` must be a valid NUL-terminated path string until the call returns.
@platform(linux)
pub unsafe fn uring_openat(path_cstr: *const char, flags: u32, mode: u32) i32 {
    if (probe_uring_once() & sc_uring::CAP_OPENAT) == 0 || runtime::current() == null {
        return fcntl::open(path_cstr, flags as i32, mode);
    }
    let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_OPENAT;
    sqe.fd = sc_uring::AT_FDCWD;
    sqe.addr = (path_cstr as usize) as u64;
    sqe.len = mode;
    sqe.op_flags = flags;
    let (ok, res, _) = uring_submit_sqe(sqe, -1, 0, false);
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

/// Closes `fd` asynchronously via `IORING_OP_CLOSE`.
///
/// Safety: `fd` must be owned by the caller and not concurrently closed elsewhere.
@platform(linux)
pub unsafe fn uring_close(fd: i32) i32 {
    if runtime::current() == null {
        return unistd::close(fd);
    }
    let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_CLOSE;
    sqe.fd = fd;
    let (ok, res, _) = uring_submit_sqe(sqe, fd, 0, false);
    if !ok {
        return unistd::close(fd);
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return 0;
}

/// Flushes `fd` via `IORING_OP_FSYNC` (or `IORING_FSYNC_DATASYNC` when `datasync` is true).
///
/// Safety: `fd` must remain open until the call returns.
@platform(linux)
pub unsafe fn uring_fsync(fd: i32, datasync: bool) i32 {
    let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_FSYNC;
    sqe.fd = fd;
    sqe.op_flags = if datasync {
        sc_uring::IORING_FSYNC_DATASYNC
    } else {
        0u32
    };
    let (ok, res, _) = uring_submit_sqe(sqe, fd, 0, false);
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

/// Queries the byte size of `fd` via `IORING_OP_STATX`.
///
/// Safety: `fd` must remain open until the call returns.
@platform(linux)
pub unsafe fn uring_statx_size(fd: i32) i64 {
    if (probe_uring_once() & sc_uring::CAP_STATX) == 0 || runtime::current() == null {
        return -1;
    }
    let mut stx = Reflect::zeroed::<sc_uring::StatxBuf>();
    let empty: [u8; 1] = [0u8];
    let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_STATX;
    sqe.fd = fd;
    sqe.addr = (((&empty[0]) as *const u8) as usize) as u64;
    sqe.off = (((&mut stx) as *mut sc_uring::StatxBuf) as usize) as u64;
    sqe.len = sc_uring::STATX_BASIC_STATS;
    sqe.op_flags = sc_uring::AT_EMPTY_PATH;
    let (ok, res, _) = uring_submit_sqe(sqe, fd, 0, false);
    if !ok || res < 0 {
        return -1;
    }
    return stx.stx_size as i64;
}

/// Splices up to `len` bytes between `fd_in` and `fd_out` via `IORING_OP_SPLICE`.
///
/// Safety: Both `fd_in` and `fd_out` must remain open until the call returns.
@platform(linux)
pub unsafe fn uring_splice(fd_in: i32, off_in: i64, fd_out: i32, off_out: i64, len: u32) isize {
    let mut sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
    sqe.opcode = sc_uring::IORING_OP_SPLICE;
    sqe.fd = fd_out;
    sqe.off = off_out as u64;
    sqe.addr = off_in as u64;
    sqe.len = len;
    sqe.splice_fd_in = fd_in;
    let (ok, res, _) = uring_submit_sqe(sqe, fd_out, 0, false);
    if !ok {
        errno::set_errno(
            if res < 0 {
                -res
            } else {
                125
            },
        );
        return -1;
    }
    if res < 0 {
        errno::set_errno(-res);
        return -1;
    }
    return res as isize;
}

/// Cancels any in-flight `io_uring` operations referencing `fd` across all worker rings.
@platform(linux)
pub fn cancel_fd(fd: i32) {
    if unsafe atomic::load_i32(&mut G_ACTIVE_RINGS, 1) == 0 {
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

/// Cancels and settles all in-flight operations across every per-worker `io_uring` ring.
@platform(linux)
pub fn shutdown() {
    if unsafe atomic::load_i32(&mut G_ACTIVE_RINGS, 1) == 0 {
        return;
    }
    unsafe atomic::store_i32(&mut G_PROACTOR_STOPPING, 1, 4);
    unsafe runtime::wake_all_workers();
    let mut spins: i32 = 0;
    while runtime::tasks_waiting(runtime::WK_IO) != 0 && spins < 200000 {
        if spins % 64 == 0 {
            unsafe runtime::wake_all_workers();
        }
        sc_runtime::sc_rt_thread_yield();
        spins = spins + 1;
    }
    unsafe atomic::store_i32(&mut G_PROACTOR_STOPPING, 0, 4);
}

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

@platform(windows)
// Per-operation Windows IOCP overlapped record; `@ordered` places `ov` at offset 0 so the IOCP
// completion thread recovers `*mut IocpOp` directly from the returned `LPOVERLAPPED` pointer.
@no_const
@ordered
struct IocpOp {
    pub ov: sc_iocp::Overlapped, // Win32 OVERLAPPED header (must remain at offset 0)
    pub wbuf: sc_iocp::WsaBuf,
    pub wsa_flags: u32,
    pub kind: i32, // operation tag (file read/write, socket recv/send, etc.)
    pub fd: i32,
    pub pad0: i32,
    pub handle: *mut void, // Win32 `HANDLE` or `SOCKET` associated with the IOCP port
    pub offset: u64, // file byte offset mirrored into `ov`
    pub buf: *mut u8,
    pub len: u32,
    pub state: i32, // atomic completion/cancellation state
    pub co: *mut runtime::Coroutine,
    pub token: u32,
    pub ack: u32,
    pub result: isize, // transferred byte count or negated errno written before wake
}

// Process-global Windows IOCP completion port and background poller thread state.
@platform(windows)
@no_const
struct IocpEngine {
    pub port: *mut void, // `CreateIoCompletionPort` handle
    pub thread: *mut void, // dedicated completion-reaper OS thread handle
    pub stopping: i32, // atomic shutdown flag checked by the reaper loop
    pub inflight: i32, // atomic count of uncompleted `IocpOp`s
}

@platform(windows)
static mut G_IOCP_MODE: i32 = 0;
@platform(windows)
static mut G_IOCP_STATE: i32 = 0;
@platform(windows)
static mut G_IOCP: *mut IocpEngine = null;

/// Returns whether `io_uring` is active (`false` on Windows).
@platform(windows)
pub fn uring_active() bool {
    return false;
}

/// Returns whether Windows IOCP completion I/O is active.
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

/// Returns the name of the active Windows I/O backend (`"iocp"` or `"poll"`).
@platform(windows)
pub fn backend_name() str<'static> {
    if iocp_active() {
        return "iocp";
    }
    return "wsapoll";
}

/// Returns the runtime capability set for the active Windows I/O backend.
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
    runtime::wait_note_co(co, runtime::WK_IO, fd as usize);
    atomic::fence(4);
    let mut op = IocpOp {
        ov: Reflect::zeroed::<sc_iocp::Overlapped>(),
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
    let token = runtime::park_begin(co);
    op.token = token;
    let reason = runtime::park_timed(token, deadline, commit_iocp_op, &mut op, true);
    if deadline != 0 {
        runtime::cancel_timer(co);
    }
    let ok = reason == runtime::WR_IO;
    if !ok {
        op.ack = runtime::park_begin(co);
        let _ = runtime::park_timed(op.ack, 0, commit_iocp_cancel, &mut op, false);
    }
    runtime::wait_clear_co(co);
    runtime::park_done(co);
    if runtime::cancel_after_wait(true) {
        return -1;
    }
    return if ok {
        op.result
    } else {
        -1
    };
}

/// Receives up to `len` bytes from socket `fd` into `buf` via IOCP overlapped I/O.
///
/// Safety: `buf` must be writable for `len` bytes until the overlapped operation completes.
@platform(windows)
pub unsafe fn iocp_socket_read(fd: i32, buf: *mut u8, len: usize, deadline: u64) isize {
    return iocp_run_op(IOCP_OP_RECV, fd, null, buf, len, 0, deadline);
}

/// Sends up to `len` bytes from `buf` on socket `fd` via IOCP overlapped I/O.
///
/// Safety: `buf` must be readable for `len` bytes until the overlapped operation completes.
@platform(windows)
pub unsafe fn iocp_socket_write(fd: i32, buf: *const u8, len: usize, deadline: u64) isize {
    return iocp_run_op(IOCP_OP_SEND, fd, null, ptr::cast_mut::<u8>(buf), len, 0, deadline);
}

/// Opens `path` with `FILE_FLAG_OVERLAPPED` and associates the handle with the IOCP port.
///
/// Safety: Caller owns the returned Win32 `HANDLE` and must close it when done.
@platform(windows)
pub unsafe fn iocp_file_open(path: str, read: bool, write: bool, create: bool, truncate: bool) *mut void {
    let np = switch ppath::native(path, IoOp::Open) {
        Ok(v) => v,
        Err(_) => {
            return sc_iocp::invalid_handle();
        },
    };
    let h = sc_iocp::sc_iocp_open_file(np.ptr(), read, write, create, truncate);
    if h != sc_iocp::invalid_handle() {
        let eng = ensure_iocp();
        if eng != null {
            let _ = sc_iocp::sc_iocp_attach_handle((*eng).port, h, 1);
        }
    }
    return h;
}

/// Reads up to `len` bytes from overlapped file handle `h` at `offset` into `buf` via IOCP.
///
/// Safety: `h` must be an IOCP-associated handle and `buf` must be writable for `len` bytes.
@platform(windows)
pub unsafe fn iocp_file_read_at(h: *mut void, offset: u64, buf: *mut u8, len: usize, deadline: u64) isize {
    return iocp_run_op(IOCP_OP_READ_FILE, -1, h, buf, len, offset, deadline);
}

/// Writes up to `len` bytes from `buf` to overlapped file handle `h` at `offset` via IOCP.
///
/// Safety: `h` must be an IOCP-associated handle and `buf` must be readable for `len` bytes.
@platform(windows)
pub unsafe fn iocp_file_write_at(h: *mut void, offset: u64, buf: *const u8, len: usize, deadline: u64) isize {
    return iocp_run_op(IOCP_OP_WRITE_FILE, -1, h, ptr::cast_mut::<u8>(buf), len, offset, deadline);
}

/// Cancels pending overlapped IOCP operations on `fd`.
@platform(windows)
pub fn cancel_fd(fd: i32) {
    if fd >= 0 && unsafe atomic::load_i32(&mut G_IOCP_STATE, 1) == 2 {
        let _ = unsafe sc_iocp::sc_iocp_cancel_socket(fd, null);
    }
}

/// Stops the IOCP completion thread and drains pending operations.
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

/// Returns whether `io_uring` is active (`false` on this platform).
@platform(macos | ios | android | wasm)
pub fn uring_active() bool {
    return false;
}

/// Returns whether Windows IOCP is active (`false` on this platform).
@platform(macos | ios | android | wasm)
pub fn iocp_active() bool {
    return false;
}

/// Returns the active I/O backend name (`"kqueue"`).
@platform(macos | ios)
pub fn backend_name() str<'static> {
    return "kqueue";
}

/// Returns the active I/O backend name (`"epoll"`).
@platform(android)
pub fn backend_name() str<'static> {
    return "epoll";
}

/// Returns the active I/O backend name (`"poll"`).
@platform(wasm)
pub fn backend_name() str<'static> {
    return "wasi";
}

/// Returns the runtime capability set for this platform (all proactor features false).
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

/// Cancels in-flight proactor operations on `_fd` (no-op on readiness-only backends).
@platform(macos | ios | android | wasm)
pub fn cancel_fd(_fd: i32) {}

/// Shuts down the proactor (no-op on readiness-only backends).
@platform(macos | ios | android | wasm)
pub fn shutdown() {}
