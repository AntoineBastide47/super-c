// Task-aware non-blocking I/O reactor (`kqueue`, `epoll`, `WSAPoll`) and completion-based fast paths
// (Linux per-worker `io_uring`, Windows overlapped IOCP).
// A single reactor thread owns per-fd records and waiter lists; coroutines publish stack-allocated
// `IoWait` nodes via an atomic command list and reclaim frames either on `WR_IO` or after a second
// acknowledgement park following disarm. Calling `io::close` advances the fd generation and wakes
// pending waiters immediately.
import sc_runtime;
import atomic;
import sc_io;
import std::parallel::runtime as runtime;
import std::parallel::proactor as proactor;
import std::time;
import std::mem::cache as mem_cache;
import std::mem::ptr;

@platform(linux)
import sc_uring;

/// Active I/O backend feature flags discovered at runtime.
pub type IoCaps = proactor::IoCaps;

/// Return the active I/O backend name (`"io_uring"`, `"epoll"`, `"iocp"`, `"wsapoll"`, `"kqueue"`, or `"wasi"`).
pub fn backend_name() str<'static> {
    return proactor::backend_name();
}

/// Return runtime capability flags supported by the active I/O backend on this host.
pub fn capabilities() IoCaps {
    return proactor::capabilities();
}

const CLOSE: i32 = 0;
const RD: i32 = 1;
const WR: i32 = 2;
const REC_MAX: usize = 4194304;
const REC_INIT: usize = 64;
const NS_NEW: i32 = 0;
const NS_ARMED: i32 = 1;
const NS_FIRED: i32 = 2;
const NS_CANCELLED: i32 = 3;
const IO_STATS: bool = false;

/// Return `true` when reactor diagnostic counters are compiled in (`IO_STATS`).
pub const fn io_stats_on() bool {
    return IO_STATS;
}

/// Process-lifetime reactor counters returned by [`io_stats`] (all zero unless `IO_STATS` is enabled).
pub struct IoStats {
    pub arms: u64, /// arm commands processed
    pub disarms: u64, /// disarm commands processed
    pub sets: u64, /// OS poller registrations issued
    pub polls: u64, /// blocking poller wait calls
    pub events: u64, /// readiness events delivered by the poller
    pub wakes: u64, /// coroutine parks claimed by readiness events
    pub pipe_wakes: u64, /// wake-pipe writes issued by command pushers
    pub batches: u64, /// wake chains handed to the scheduler
    pub stale: u64, /// readiness events that arrived with no live waiter
    pub records: u64, /// descriptor records currently allocated in the table
}

/// Frame-allocated pending I/O wait node published to the reactor command list; internal linkage struct.
@no_const
pub struct IoWait
    invariant self.heap == null || Global::owns(self.heap, sizeof(IoWait), alignof(IoWait))
{
    pub co: *mut runtime::Coroutine, /// waiting coroutine
    pub token: u32, /// primary park token claimed by readiness
    pub ack: u32, /// secondary park token claimed on disarm acknowledgement
    pub fd: i32, /// watched descriptor number
    pub dir: i32, /// wait direction (`RD` or `WR`)
    pub state: i32, /// node lifecycle state (`NS_*`)
    pub rc: i32, /// worker-side poller registration result (`0` ok, `1` ready, `-1` failed)
    pub gen: u32, /// descriptor generation captured at link time
    pub seq: u64, /// `PollState.events` snapshot taken before worker registration
    pub anext: usize, /// tagged command-list link for arm command
    pub dnext: usize, /// tagged command-list link for disarm command
    pub lnext: *mut IoWait, /// reactor-owned waiter list link
    heap: *mut IoWait,
}

const CMD_ARM: usize = 0;
const CMD_DISARM: usize = 1;
const CMD_MASK: usize = 1;

/// Reactor-owned per-descriptor waiter lists and generation state; internal linkage struct.
@no_const
pub struct FdRec {
    pub rd: *mut IoWait, /// read waiter list head
    pub wr: *mut IoWait, /// write waiter list head
    pub evt: u64, /// event sequence when last readiness fired
    pub gen: u32, /// generation bumped on [`close`]
    pub known: u8, /// non-zero if poller interest is registered
    pub stale: u8, /// bitmask of directions with stale readiness
}

@arch(x86_64 | aarch64)
static_assert(sizeof(FdRec) == 32, "FdRec is one per descriptor number: keep it at 32 bytes");

// Packed poller event output buffer storing `(fd, dir_mask, flags)` triples from `sc_io::poll`.
@no_const
struct EvBuf {
    pub e: [i32; 3 * sc_io::EV_MAX as usize],
}

// Parallel generation-tag buffer returned alongside `EvBuf` to discard stale kernel readiness events.
@no_const
struct GenBuf {
    pub g: [u32; sc_io::EV_MAX as usize],
}

const CH_CAP: usize = 3 * sc_io::EV_MAX as usize;

// Pending kevent/epoll registration change batch accumulated before a single poller commit.
@no_const
struct ChBuf {
    pub fds: [i32; CH_CAP],
    pub dirs: [i32; CH_CAP], // requested readiness direction mask per fd
    pub n: usize, // active change count (`<= CH_CAP`)
}

@platform(!wasm)
fn ch_append(ch: &mut ChBuf, fd: i32, dir: i32) {
    if (dir & RD) != 0 && ch.n < CH_CAP {
        ch.fds[ch.n] = fd;
        ch.dirs[ch.n] = RD;
        ch.n = ch.n + 1;
    }
    if (dir & WR) != 0 && ch.n < CH_CAP {
        ch.fds[ch.n] = fd;
        ch.dirs[ch.n] = WR;
        ch.n = ch.n + 1;
    }
}

@platform(!wasm)
fn ch_remove(ch: &mut ChBuf, fd: i32) {
    let mut w: usize = 0;
    for i in 0..ch.n {
        if ch.fds[i] != fd {
            if w != i {
                ch.fds[w] = ch.fds[i];
                ch.dirs[w] = ch.dirs[i];
            }
            w = w + 1;
        }
    }
    ch.n = w;
}

@platform(wasm)
fn ch_remove(_ch: &mut ChBuf, _fd: i32) {}

/// Cache-line-isolated reactor sleep flag and monotonic event counter; internal linkage struct.
@no_const
pub struct PollState {
    pub sleeping: i32, /// atomic flag set while the reactor is entering or inside poll
    pub events: u64, /// atomic count of readiness events delivered
}

/// Reactor singleton state owned by the reactor thread; internal linkage struct.
@no_const
pub struct Reactor
    invariant owns_array::<FdRec, Global>(self.recs, self.nrec)
    invariant Global::owns(self.regs, (REG_SLOTS + 1) * R_ALIGN, R_ALIGN)
{
    pub poller: *mut void, /// opaque platform poller handle
    pub thread: *mut void, /// opaque reactor OS thread handle
    recs: *mut FdRec,
    nrec: usize,
    pub deferred: i32, /// disarm acknowledgements awaiting an in-flight arm
    regs: *mut i32,
    pub cmds: mem_cache::CachePadded<usize>, /// atomic tagged command-list head (`CMD_*`)
    pub poll: mem_cache::CachePadded<PollState>, /// reactor sleep/event state on its own cache line
    pub st: IoStats, /// cumulative counters for this reactor instance
}

const R_ALIGN: usize = mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE;

// Intrusive singly-linked batch of coroutines woken by a single I/O poll cycle for bulk scheduling.
@no_const
struct Batch {
    pub head: *mut runtime::Coroutine,
    pub tail: *mut runtime::Coroutine,
    pub n: i32,
}

static mut G_STATE: i32 = 0;

static mut G_REACTOR: *mut Reactor = null
    invariant G_REACTOR == null || Global::owns(G_REACTOR, reactor_bytes(), R_ALIGN);

// Cache-line-isolated atomic counter of active I/O waiters to prevent false sharing across workers.
@no_const
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
struct UsersLine {
    pub count: i32,
}

static mut G_USERS_LINE: UsersLine = UsersLine { count: 0 };

static mut G_CLOSING: i32 = 0;
const REG_SLOTS: usize = 64;

static mut G_CLOSES: u64 = 0;

static mut G_STATS: IoStats = IoStats {
    arms: 0,
    disarms: 0,
    sets: 0,
    polls: 0,
    events: 0,
    wakes: 0,
    pipe_wakes: 0,
    batches: 0,
    stale: 0,
    records: 0,
};

/// Return accumulated reactor counters across stopped and currently running reactor instances.
pub fn io_stats() IoStats {
    let mut s = IoStats {
        arms: 0,
        disarms: 0,
        sets: 0,
        polls: 0,
        events: 0,
        wakes: 0,
        pipe_wakes: 0,
        batches: 0,
        stale: 0,
        records: 0,
    };
    let sp = ((&mut s) as *mut IoStats) as *mut u64;
    let gp = ((&mut unsafe G_STATS) as *mut IoStats) as *mut u64;
    for i in 0..sizeof(IoStats) / sizeof(u64) {
        unsafe sp[i] = unsafe atomic::load_u64(gp + i, 0);
    }
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 1) == 2 {
        let r = unsafe G_REACTOR;
        s.arms = s.arms + unsafe atomic::load_u64(&mut (*r).st.arms, 0);
        s.disarms = s.disarms + unsafe atomic::load_u64(&mut (*r).st.disarms, 0);
        s.sets = s.sets + unsafe atomic::load_u64(&mut (*r).st.sets, 0);
        s.polls = s.polls + unsafe atomic::load_u64(&mut (*r).st.polls, 0);
        s.events = s.events + unsafe atomic::load_u64(&mut (*r).st.events, 0);
        s.wakes = s.wakes + unsafe atomic::load_u64(&mut (*r).st.wakes, 0);
        s.pipe_wakes = s.pipe_wakes + unsafe atomic::load_u64(&mut (*r).st.pipe_wakes, 0);
        s.batches = s.batches + unsafe atomic::load_u64(&mut (*r).st.batches, 0);
        s.stale = s.stale + unsafe atomic::load_u64(&mut (*r).st.stale, 0);
        s.records = unsafe atomic::load_u64(&mut (*r).st.records, 0);
    }
    return s;
}

/// Return a diagnostic snapshot of tasks currently inside an I/O wait.
pub fn pending_waits() usize {
    return runtime::tasks_waiting(runtime::WK_IO);
}

fn stat_add(p: *mut u64, n: u64) {
    unsafe atomic::store_u64(p, atomic::load_u64(p, 0) + n, 0);
}

fn batch_add(b: &mut Batch, co: *mut runtime::Coroutine) {
    unsafe (*co).run.next = null;
    if b.tail == null {
        b.head = co;
    } else {
        unsafe (*b.tail).run.next = co as *mut runtime::Runnable;
    }
    b.tail = co;
    b.n = b.n + 1;
}

fn batch_flush(r: *mut Reactor, b: &mut Batch) {
    if b.n == 0 {
        return;
    }
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.batches, 1);
    }
    unsafe runtime::run_claimed(b.head, b.tail, b.n);
    b.head = null;
    b.tail = null;
    b.n = 0;
}

fn rec_for(r: *mut Reactor, fd: i32) *mut FdRec {
    let i = fd as usize;
    if i >= unsafe (*r).nrec {
        let mut cap = unsafe (*r).nrec;
        while cap <= i {
            cap = cap * 2;
        }
        let mut g = Global {};
        let t = (unsafe g.alloc(array_bytes::<FdRec>(cap), alignof(FdRec))) as *mut FdRec;
        let old = unsafe (*r).recs;
        let n = unsafe (*r).nrec;
        for k in 0..n {
            unsafe t[k] = unsafe old[k];
        }
        for k in n..cap {
            unsafe t[k] = FdRec { rd: null, wr: null, evt: 0, gen: 0, known: 0, stale: 0 };
        }
        set_recs(r, t, cap);
        if io_stats_on() {
            unsafe atomic::store_u64(&mut (*r).st.records, cap as u64, 0);
        }
    }
    return unsafe ((*r).recs + i);
}

fn set_recs(r: *mut Reactor, t: *mut FdRec, cap: usize)
    requires owns_array::<FdRec, Global>(t, cap)
{
    let (old, n) = unsafe ((*r).recs, (*r).nrec);
    unsafe (*r).recs = t;
    unsafe (*r).nrec = cap;
    let mut g = Global {};
    unsafe g.dealloc(old, array_bytes::<FdRec>(n), alignof(FdRec));
}

fn reg_enter(r: *mut Reactor) *mut i32 {
    let wi = sc_runtime::sc_rt_widx_get();
    let slot = if wi < 0 {
        0usize
    } else {
        1 + wi as usize % REG_SLOTS
    };
    let f = unsafe ((*r).regs + slot * (R_ALIGN / 4));
    loop {
        let _ = unsafe atomic::add_i32(f, 1, 4);
        if unsafe atomic::load_i32(&mut G_CLOSING, 4) == 0 {
            return f;
        }
        let _ = unsafe atomic::sub_i32(f, 1, 4);
        while unsafe atomic::load_i32(&mut G_CLOSING, 4) != 0 {
            sc_runtime::sc_rt_cpu_relax();
        }
    }
}

fn reg_leave(f: *mut i32) {
    let _ = unsafe atomic::sub_i32(f, 1, 2);
}

@platform(wasm)
fn register(r: *mut Reactor, fd: i32, want: i32, known: i32) i32 {
    let f = reg_enter(r);
    let rc = unsafe sc_io::sc_io_set((*r).poller, fd, want, known);
    reg_leave(f);
    return rc;
}

@platform(wasm)
fn set_interest(r: *mut Reactor, fd: i32, rec: *mut FdRec, want: i32) i32 {
    if io_stats_on() {
        let _ = unsafe atomic::add_u64(&mut (*r).st.sets, 1, 0);
    }
    let rc = register(r, fd, want, unsafe (*rec).known);
    if rc == 0 {
        unsafe (*rec).known = 1;
    }
    return rc;
}

fn list_of(rec: *mut FdRec, dir: i32) *mut *mut IoWait {
    if dir == RD {
        return &mut unsafe (*rec).rd;
    }
    return &mut unsafe (*rec).wr;
}

fn fire_list(r: *mut Reactor, head: *mut *mut IoWait, reason: u32, b: &mut Batch) {
    let mut n = unsafe head[0];
    unsafe head[0] = null;
    while n != null {
        let next = unsafe (*n).lnext;
        unsafe (*n).state = NS_FIRED;
        if unsafe runtime::claim_wake((*n).co, (*n).token, reason) {
            batch_add(b, unsafe (*n).co);
            if reason == runtime::WR_IO && io_stats_on() {
                stat_add(&mut unsafe (*r).st.wakes, 1);
            }
        }
        n = next;
    }
}

fn settle_node(n: *mut IoWait, reason: u32, b: &mut Batch) {
    unsafe (*n).state = NS_FIRED;
    if unsafe runtime::claim_wake((*n).co, (*n).token, reason) {
        batch_add(b, unsafe (*n).co);
    }
}

fn ack(n: *mut IoWait, b: &mut Batch) {
    unsafe (*n).state = NS_FIRED;
    if !unsafe runtime::claim_wake((*n).co, (*n).ack, runtime::WR_IO) {
        panic("reactor: the acknowledgement park has exactly one waker");
    }
    batch_add(b, unsafe (*n).co);
}

@platform(!wasm)
fn do_arm_link(r: *mut Reactor, n: *mut IoWait, b: &mut Batch, ch: &mut ChBuf) {
    let fd = unsafe (*n).fd;
    let dir = unsafe (*n).dir;
    if unsafe sc_io::sc_io_is_internal((*r).poller, fd) {
        settle_node(n, runtime::WR_TIMEOUT, b);
        return;
    }
    let rec = rec_for(r, fd);
    let head = list_of(rec, dir);
    unsafe (*n).lnext = unsafe head[0];
    unsafe head[0] = n;
    unsafe (*n).state = NS_ARMED;
    unsafe (*n).gen = unsafe (*rec).gen;
    unsafe (*rec).known = 1;
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.sets, 1);
    }
    ch_append(ch, fd, dir);
}

@platform(wasm)
fn do_arm_link(r: *mut Reactor, n: *mut IoWait, b: &mut Batch, _ch: &mut ChBuf) {
    if unsafe (*n).rc != 0 {
        settle_node(
            n,
            if unsafe (*n).rc > 0 {
                runtime::WR_IO
            } else {
                runtime::WR_TIMEOUT
            },
            b,
        );
        return;
    }
    let fd = unsafe (*n).fd;
    let dir = unsafe (*n).dir;
    let rec = rec_for(r, fd);
    let head = list_of(rec, dir);
    unsafe (*n).lnext = unsafe head[0];
    unsafe head[0] = n;
    unsafe (*n).state = NS_ARMED;
    unsafe (*n).gen = unsafe (*rec).gen;
    unsafe (*rec).known = 1;
    let mut again: i32 = 0;
    if (unsafe (*rec).stale & dir) != 0 {
        unsafe (*rec).stale = (unsafe (*rec).stale & ~dir) as u8;
        again = dir;
    }
    if unsafe (*rec).evt > unsafe (*n).seq {
        again = again | dir;
    }
    if again != 0 && set_interest(r, fd, rec, again) != 0 {
        fire_list(r, &mut unsafe (*rec).rd, runtime::WR_TIMEOUT, b);
        fire_list(r, &mut unsafe (*rec).wr, runtime::WR_TIMEOUT, b);
    }
}

fn do_arm(r: *mut Reactor, n: *mut IoWait, b: &mut Batch, ch: &mut ChBuf) {
    if unsafe (*n).dir == CLOSE {
        do_close(r, n, ch);
        return;
    }
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.arms, 1);
    }
    if unsafe (*n).state == NS_CANCELLED {
        unsafe (*r).deferred = unsafe (*r).deferred - 1;
        ack(n, b);
        return;
    }
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 4) == 3 {
        settle_node(n, runtime::WR_TIMEOUT, b);
        return;
    }
    do_arm_link(r, n, b, ch);
}

fn do_close(r: *mut Reactor, n: *mut IoWait, ch: &mut ChBuf) {
    let fd = unsafe (*n).fd;
    ch_remove(ch, fd);
    if fd as usize < unsafe (*r).nrec {
        let rec = unsafe ((*r).recs + fd as usize);
        unsafe (*rec).gen = unsafe (*rec).gen + 1;
        unsafe (*rec).known = 0;
        unsafe (*rec).stale = (RD | WR) as u8;
        let mut b = Batch { head: null, tail: null, n: 0 };
        fire_list(r, &mut unsafe (*rec).rd, runtime::WR_TIMEOUT, &mut b);
        fire_list(r, &mut unsafe (*rec).wr, runtime::WR_TIMEOUT, &mut b);
        batch_flush(r, &mut b);
    }
    let blk = unsafe (*n).heap;
    unsafe (*n).heap = null;
    if blk != null {
        let mut g = Global {};
        unsafe g.dealloc(blk, sizeof(IoWait), alignof(IoWait));
    }
}

fn unlink(r: *mut Reactor, n: *mut IoWait) {
    let rec = unsafe ((*r).recs + (*n).fd as usize);
    if unsafe (*rec).gen != unsafe (*n).gen {
        panic("reactor: a waiter outlived its descriptor's generation");
    }
    let mut pp = list_of(rec, unsafe (*n).dir);
    while unsafe pp[0] != n {
        pp = &mut unsafe (*pp[0]).lnext;
    }
    unsafe pp[0] = unsafe (*n).lnext;
    unsafe (*n).state = NS_FIRED;
}

fn do_disarm(r: *mut Reactor, n: *mut IoWait, b: &mut Batch) {
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.disarms, 1);
    }
    if unsafe (*n).state == NS_NEW {
        unsafe (*n).state = NS_CANCELLED;
        unsafe (*r).deferred = unsafe (*r).deferred + 1;
        return;
    }
    if unsafe (*n).state == NS_ARMED {
        unlink(r, n);
    }
    ack(n, b);
}

fn cmd_link(v: usize) *mut usize {
    let n = ptr::from_addr_mut::<IoWait>(v & ~CMD_MASK);
    let tag = v & CMD_MASK;
    if tag == CMD_DISARM {
        return &mut unsafe (*n).dnext;
    }
    return &mut unsafe (*n).anext;
}

@platform(!wasm)
fn flush_changelist(r: *mut Reactor, ch: &mut ChBuf, evs: &mut EvBuf, gens: &mut GenBuf, b: &mut Batch) {
    if ch.n == 0 {
        return;
    }
    let batch_n = if ch.n > sc_io::EV_MAX as usize {
        sc_io::EV_MAX as usize
    } else {
        ch.n
    };
    let f = reg_enter(r);
    let n = unsafe sc_io::sc_io_wait_batch(
        (*r).poller,
        &ch.fds[0],
        &ch.dirs[0],
        batch_n as i32,
        &mut evs.e[0],
        sc_io::EV_MAX,
        0,
    );
    reg_leave(f);
    let rem = ch.n - batch_n;
    for i in 0..rem {
        ch.fds[i] = ch.fds[batch_n + i];
        ch.dirs[i] = ch.dirs[batch_n + i];
    }
    ch.n = rem;
    if n < 0 {
        panic("reactor: the poller failed");
    }
    if n > 0 {
        for i in 0..n as usize {
            let fd = evs.e[3 * i];
            if fd >= 0 {
                gens.g[i] = unsafe (*rec_for(r, fd)).gen;
            }
        }
        process_events(r, evs, gens, n, b, ch);
    }
}

@platform(!wasm)
fn flush_changelist_if_full(r: *mut Reactor, ch: &mut ChBuf, evs: &mut EvBuf, gens: &mut GenBuf, b: &mut Batch) {
    if ch.n >= sc_io::EV_MAX as usize {
        flush_changelist(r, ch, evs, gens, b);
        batch_flush(r, b);
    }
}

@platform(wasm)
fn flush_changelist_if_full(_r: *mut Reactor, _ch: &mut ChBuf, _evs: &mut EvBuf, _gens: &mut GenBuf, _b: &mut Batch) {}

@platform(!wasm)
fn drain_changelist(r: *mut Reactor, ch: &mut ChBuf, evs: &mut EvBuf, gens: &mut GenBuf, b: &mut Batch) {
    while ch.n > 0 {
        flush_changelist(r, ch, evs, gens, b);
        batch_flush(r, b);
        drain_commands(r, b, ch, evs, gens);
    }
}

@platform(wasm)
fn drain_changelist(_r: *mut Reactor, _ch: &mut ChBuf, _evs: &mut EvBuf, _gens: &mut GenBuf, _b: &mut Batch) {}

@platform(!wasm)
fn rearm_interest(r: *mut Reactor, fd: i32, _rec: *mut FdRec, rearm: i32, _b: &mut Batch, ch: &mut ChBuf) {
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.sets, 1);
    }
    ch_append(ch, fd, rearm);
}

@platform(wasm)
fn rearm_interest(r: *mut Reactor, fd: i32, rec: *mut FdRec, rearm: i32, b: &mut Batch, _ch: &mut ChBuf) {
    let rc = set_interest(r, fd, rec, rearm);
    if rc != 0 {
        if (rearm & RD) != 0 {
            fire_list(r, &mut unsafe (*rec).rd, runtime::WR_TIMEOUT, b);
        }
        if (rearm & WR) != 0 {
            fire_list(r, &mut unsafe (*rec).wr, runtime::WR_TIMEOUT, b);
        }
    }
}

fn drain_commands(r: *mut Reactor, b: &mut Batch, ch: &mut ChBuf, evs: &mut EvBuf, gens: &mut GenBuf) {
    let mut v = unsafe atomic::swap_usize((*r).cmds.as_mut_ptr(), 0, 4);
    if v == 0 {
        return;
    }
    let mut prev: usize = 0;
    while v != 0 {
        let link = cmd_link(v);
        let next = unsafe link[0];
        unsafe link[0] = prev;
        prev = v;
        v = next;
    }
    v = prev;
    while v != 0 {
        let n = ptr::from_addr_mut::<IoWait>(v & ~CMD_MASK);
        let tag = v & CMD_MASK;
        v = unsafe cmd_link(v)[0];
        if tag == CMD_DISARM {
            do_disarm(r, n, b);
        } else {
            do_arm(r, n, b, ch);
            flush_changelist_if_full(r, ch, evs, gens, b);
        }
    }
}

fn process_events(r: *mut Reactor, evs: &mut EvBuf, gens: &GenBuf, n: i32, b: &mut Batch, ch: &mut ChBuf) {
    if n <= 0 {
        return;
    }
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.events, n as u64);
    }
    let mut ev_seq = unsafe (*r).poll.get().events;
    for i in 0..n as usize {
        let fd = evs.e[3 * i];
        let ready = evs.e[3 * i + 1];
        let dropped = evs.e[3 * i + 2];
        if fd < 0 {
            continue;
        }
        let rec = rec_for(r, fd);
        ev_seq = ev_seq + 1;
        unsafe (*rec).evt = ev_seq;
        let closed = unsafe (*rec).gen != gens.g[i];
        if (ready & sc_io::ERR) != 0 {
            if !closed {
                if (dropped & RD) != 0 {
                    fire_list(r, &mut unsafe (*rec).rd, runtime::WR_TIMEOUT, b);
                }
                if (dropped & WR) != 0 {
                    fire_list(r, &mut unsafe (*rec).wr, runtime::WR_TIMEOUT, b);
                }
            }
            continue;
        }
        let unowned = dropped & ~(if unsafe (*rec).rd != null {
            RD
        } else {
            0
        } | if unsafe (*rec).wr != null {
            WR
        } else {
            0
        });
        if unowned != 0 {
            unsafe (*rec).stale = (unsafe (*rec).stale | unowned) as u8;
            if io_stats_on() {
                stat_add(&mut unsafe (*r).st.stale, 1);
            }
        }
        if !closed {
            if (ready & RD) != 0 {
                fire_list(r, &mut unsafe (*rec).rd, runtime::WR_IO, b);
            }
            if (ready & WR) != 0 {
                fire_list(r, &mut unsafe (*rec).wr, runtime::WR_IO, b);
            }
        }
        let mut want: i32 = 0;
        if unsafe (*rec).rd != null {
            want = want | RD;
        }
        if unsafe (*rec).wr != null {
            want = want | WR;
        }
        let rearm = want & dropped;
        if rearm != 0 {
            rearm_interest(r, fd, rec, rearm, b, ch);
        }
    }
    unsafe atomic::store_u64(&mut (*r).poll.get_mut().events, ev_seq, 4);
}

fn settle_all(r: *mut Reactor, b: &mut Batch) {
    for i in 0..unsafe (*r).nrec {
        let rec = unsafe ((*r).recs + i);
        fire_list(r, &mut unsafe (*rec).rd, runtime::WR_TIMEOUT, b);
        fire_list(r, &mut unsafe (*rec).wr, runtime::WR_TIMEOUT, b);
    }
}

fn reactor_main(arg: *mut void) *mut void {
    unsafe sc_runtime::sc_rt_stack_guard_install();
    let r = arg as *mut Reactor;
    let mut evs = EvBuf {};
    let mut gens = GenBuf {};
    let mut fevs = EvBuf {};
    let mut fgens = GenBuf {};
    let mut ch = ChBuf { n: 0 };
    let mut b = Batch { head: null, tail: null, n: 0 };
    let mut settled = false;
    let sp = (&mut unsafe G_STATE) as *mut i32;
    loop {
        drain_commands(r, &mut b, &mut ch, &mut fevs, &mut fgens);
        drain_changelist(r, &mut ch, &mut fevs, &mut fgens, &mut b);
        if unsafe atomic::load_i32(sp, 4) == 3 {
            if !settled {
                settle_all(r, &mut b);
                settled = true;
            }
            batch_flush(r, &mut b);
            if runtime::tasks_waiting(runtime::WK_IO) == 0 && unsafe atomic::cas_i32(
                &mut G_USERS_LINE.count,
                0,
                -1,
                false,
                4,
                4,
            ) {
                drain_commands(r, &mut b, &mut ch, &mut fevs, &mut fgens);
                batch_flush(r, &mut b);
                break;
            }
        }
        batch_flush(r, &mut b);
        unsafe atomic::store_i32(&mut (*r).poll.get_mut().sleeping, 1, 4);
        if unsafe atomic::load_usize((*r).cmds.as_mut_ptr(), 4) != 0 {
            unsafe atomic::store_i32(&mut (*r).poll.get_mut().sleeping, 0, 4);
            continue;
        }
        if io_stats_on() {
            stat_add(&mut unsafe (*r).st.polls, 1);
        }
        let n = unsafe sc_io::sc_io_wait(
            (*r).poller,
            &mut evs.e[0],
            sc_io::EV_MAX,
            if settled || (*r).deferred > 0 {
                1
            } else {
                -1
            },
        );
        unsafe atomic::store_i32(&mut (*r).poll.get_mut().sleeping, 0, 4);
        if n < 0 {
            panic("reactor: the poller failed");
        }
        for i in 0..n as usize {
            let fd = evs.e[3 * i];
            if fd >= 0 {
                gens.g[i] = unsafe (*rec_for(r, fd)).gen;
            }
        }
        drain_commands(r, &mut b, &mut ch, &mut fevs, &mut fgens);
        process_events(r, &mut evs, &gens, n, &mut b, &mut ch);
    }
    return null;
}

fn push_cmd(r: *mut Reactor, n: *mut IoWait, tag: usize, wake: bool) {
    let tagged = n as usize | tag;
    let link = cmd_link(tagged);
    loop {
        let head = unsafe atomic::load_usize((*r).cmds.as_mut_ptr(), 0);
        unsafe link[0] = head;
        if unsafe atomic::cas_usize((*r).cmds.as_mut_ptr(), head, tagged, false, 4, 0) {
            break;
        }
    }
    if wake && unsafe atomic::load_i32(&mut (*r).poll.get_mut().sleeping, 4) != 0 {
        if io_stats_on() {
            let _ = unsafe atomic::add_u64(&mut (*r).st.pipe_wakes, 1, 0);
        }
        unsafe sc_io::sc_io_wake((*r).poller);
    }
}

const fn reactor_bytes() usize {
    return (sizeof(Reactor) + R_ALIGN - 1) / R_ALIGN * R_ALIGN;
}

fn free_reactor(r: *mut Reactor)
    requires r == null || Global::owns(r, reactor_bytes(), R_ALIGN)
{
    if r == null {
        return;
    }
    let (recs, nrec, regs) = unsafe ((*r).recs, (*r).nrec, (*r).regs);
    let mut g = Global {};
    unsafe g.dealloc(r, reactor_bytes(), R_ALIGN);
    unsafe g.dealloc(recs, array_bytes::<FdRec>(nrec), alignof(FdRec));
    unsafe g.dealloc(regs, (REG_SLOTS + 1) * R_ALIGN, R_ALIGN);
}

fn build_reactor() *mut Reactor
    panics if true
    ensures |r| Global::owns(r, reactor_bytes(), R_ALIGN)
{
    let poller = unsafe sc_io::sc_io_new();
    if poller == null {
        panic("reactor: cannot create the I/O poller");
    }
    let mut g = Global {};
    let r = (unsafe g.alloc(alloc_size(reactor_bytes()), R_ALIGN)) as *mut Reactor;
    let recs = (unsafe g.alloc(array_bytes::<FdRec>(REC_INIT), alignof(FdRec))) as *mut FdRec;
    let regs = (unsafe g.alloc((REG_SLOTS + 1) * R_ALIGN, R_ALIGN)) as *mut i32;
    for k in 0..(REG_SLOTS + 1) * (R_ALIGN / 4) {
        unsafe regs[k] = 0;
    }
    for k in 0..REC_INIT {
        unsafe recs[k] = FdRec { rd: null, wr: null, evt: 0, gen: 0, known: 0, stale: 0 };
    }
    unsafe r[0] = Reactor {
        poller: poller,
        thread: null,
        recs: recs,
        nrec: REC_INIT,
        deferred: 0,
        regs: regs,
        cmds: mem_cache::CachePadded::<usize>::new(0usize),
        poll: mem_cache::CachePadded::<PollState>::new(PollState { sleeping: 0, events: 0 }),
        st: IoStats {
            arms: 0,
            disarms: 0,
            sets: 0,
            polls: 0,
            events: 0,
            wakes: 0,
            pipe_wakes: 0,
            batches: 0,
            stale: 0,
            records: REC_INIT as u64,
        },
    };
    let mut h: *mut void = null;
    if unsafe sc_runtime::sc_rt_thread_create(&mut h, reactor_main, r) != 0 {
        unsafe sc_io::sc_io_free(poller);
        free_reactor(r);
        panic("reactor: cannot create the poller thread");
    }
    unsafe (*r).thread = h;
    unsafe sc_runtime::sc_rt_diag_chain(io_diag);
    return r;
}

// Fixed-size stack scratch buffer for lock-free diagnostic formatting without heap allocation.
@no_const
struct DiagLine {
    pub b: [u8; 160],
    pub n: usize, // bytes written into `b`
}

extend DiagLine {
    fn put(self: &mut Self, s: str) {
        for i in 0..s.len() {
            if self.n < 160 {
                self.b[self.n] = s[i];
                self.n = self.n + 1;
            }
        }
    }
    fn num(self: &mut Self, v: u64) {
        let mut d: [u8; 20] = [[0] = 0u8];
        let mut k: usize = 0;
        let mut x = v;
        loop {
            d[k] = (x % 10) as u8 + b'0';
            k = k + 1;
            x = x / 10;
            if x == 0 || k == 20 {
                break;
            }
        }
        while k > 0 && self.n < 160 {
            k = k - 1;
            self.b[self.n] = d[k];
            self.n = self.n + 1;
        }
    }
    fn snum(self: &mut Self, v: i64) {
        if v < 0 {
            self.put("-");
            self.num((0 - (v + 1)) as u64 + 1);
        } else {
            self.num(v as u64);
        }
    }
    fn end(self: &mut Self) {
        self.put("\n");
        unsafe sc_runtime::sc_rt_diag_write(&self.b[0], self.n);
        self.n = 0;
    }
}

fn diag_len(head: usize) u64 {
    let mut n: u64 = 0;
    let mut w = ptr::from_addr_mut::<IoWait>(head);
    while w != null && n < 100000 {
        n = n + 1;
        w = ptr::from_addr_mut::<IoWait>(
            unsafe atomic::load_usize(((&mut (*w).lnext) as *mut *mut IoWait) as *mut usize, 0),
        );
    }
    return n;
}

fn io_diag() {
    let r = unsafe G_REACTOR;
    let mut l = DiagLine { b: [[0] = 0u8], n: 0 };
    l.put("--- reactor: state ");
    l.snum(unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 0));
    if r == null {
        l.end();
        return;
    }
    l.put(" sleeping ");
    l.snum(unsafe atomic::load_i32(&mut (*r).poll.get_mut().sleeping, 0));
    l.put(" events ");
    l.num(unsafe atomic::load_u64(&mut (*r).poll.get_mut().events, 0));
    l.put(" commands queued ");
    l.num(
        if unsafe atomic::load_usize((*r).cmds.as_mut_ptr(), 0) != 0 {
            1u64
        } else {
            0u64
        },
    );
    l.put(" deferred acks ");
    l.snum(unsafe atomic::load_i32(&mut (*r).deferred, 0));
    l.put(" closing ");
    l.snum(unsafe atomic::load_i32(&mut G_CLOSING, 0));
    l.put(" users ");
    l.snum(unsafe atomic::load_i32(&mut G_USERS_LINE.count, 0));
    l.put(" closes ");
    l.num(unsafe atomic::load_u64(&mut G_CLOSES, 0));
    l.end();
    let recs = ptr::from_addr_mut::<FdRec>(
        unsafe atomic::load_usize(((&mut (*r).recs) as *mut *mut FdRec) as *mut usize, 0),
    );
    let nrec = unsafe atomic::load_usize(&mut (*r).nrec, 0);
    for i in 0..nrec {
        let rec = unsafe (recs + i);
        let rd = unsafe atomic::load_usize(((&mut (*rec).rd) as *mut *mut IoWait) as *mut usize, 0);
        let wr = unsafe atomic::load_usize(((&mut (*rec).wr) as *mut *mut IoWait) as *mut usize, 0);
        let stale = unsafe atomic::load_u8(&mut (*rec).stale, 0);
        if rd == 0 && wr == 0 && stale == 0 {
            continue;
        }
        l.put("fd ");
        l.num(i as u64);
        l.put(": read waiters ");
        l.num(diag_len(rd));
        l.put(" write waiters ");
        l.num(diag_len(wr));
        l.put(" stale ");
        l.num(stale);
        l.put(" known ");
        l.num(unsafe atomic::load_u8(&mut (*rec).known, 0));
        l.put(" gen ");
        l.num(unsafe atomic::load_u32(&mut (*rec).gen, 0));
        l.put(" last event ");
        l.num(unsafe atomic::load_u64(&mut (*rec).evt, 0));
        l.end();
    }
}

/// Return the active [`Reactor`], starting it lazily if needed, or null if shutdown is in progress.
pub fn ensure_reactor() *mut Reactor {
    unsafe {
        let sp = (&mut G_STATE) as *mut i32;
        loop {
            let st = atomic::load_i32(sp, 1);
            if st == 2 {
                return G_REACTOR;
            }
            if st == 3 || st == 4 {
                return null;
            }
            if st == 0 && atomic::cas_i32(sp, 0, 1, false, 4, 0) {
                let _ = atomic::cas_i32(&mut G_USERS_LINE.count, -1, 0, false, 4, 4);
                let r = build_reactor();
                G_REACTOR = r;
                atomic::store_i32(sp, 2, 2);
                return r;
            }
            sc_runtime::sc_rt_thread_yield();
        }
    }
}

fn admit() *mut Reactor {
    if ensure_reactor() == null {
        return null;
    }
    if unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 4) != 2 {
        return null;
    }
    return unsafe G_REACTOR;
}

@platform(!wasm)
fn commit_arm(p: *mut void) {
    let n = p as *mut IoWait;
    let _ = unsafe atomic::add_i32(&mut G_USERS_LINE.count, 1, 4);
    let r = unsafe G_REACTOR;
    unsafe (*n).rc = 0;
    let f = reg_enter(r);
    push_cmd(r, n, CMD_ARM, true);
    reg_leave(f);
    let _ = unsafe atomic::sub_i32(&mut G_USERS_LINE.count, 1, 4);
}

@platform(wasm)
fn commit_arm(p: *mut void) {
    let n = p as *mut IoWait;
    let _ = unsafe atomic::add_i32(&mut G_USERS_LINE.count, 1, 4);
    let r = unsafe G_REACTOR;
    if io_stats_on() {
        let _ = unsafe atomic::add_u64(&mut (*r).st.sets, 1, 0);
    }
    let closes = unsafe atomic::load_u64(&mut G_CLOSES, 4);
    let seq = unsafe atomic::load_u64(&mut (*r).poll.get_mut().events, 4);
    unsafe (*n).seq = seq;
    let rc = register(r, unsafe (*n).fd, unsafe (*n).dir, 1);
    unsafe (*n).rc = rc;
    push_cmd(r, n, CMD_ARM, rc != 0);
    if rc == 0 && (unsafe atomic::load_u64(&mut (*r).poll.get_mut().events, 4) != seq || unsafe atomic::load_u64(
        &mut G_CLOSES,
        4,
    ) != closes) && unsafe atomic::load_i32(&mut (*r).poll.get_mut().sleeping, 4) != 0 {
        unsafe sc_io::sc_io_wake((*r).poller);
    }
    let _ = unsafe atomic::sub_i32(&mut G_USERS_LINE.count, 1, 4);
}

fn commit_disarm(p: *mut void) {
    let _ = unsafe atomic::add_i32(&mut G_USERS_LINE.count, 1, 4);
    push_cmd(unsafe G_REACTOR, p as *mut IoWait, CMD_DISARM, true);
    let _ = unsafe atomic::sub_i32(&mut G_USERS_LINE.count, 1, 4);
}

/// Wait until `fd` is ready for reading (`write == false`) or writing (`write == true`), or until
/// monotonic `deadline` (`0` = unbounded) expires; returns `true` if ready, `false` on timeout,
/// cancellation, reactor shutdown, or invalid descriptor.
///
/// Parks coroutines without blocking their worker thread; plain OS threads block directly.
pub fn wait_until(fd: i32, write: bool, deadline: u64) bool {
    let co = runtime::current();
    if co == null {
        let w = if write {
            1
        } else {
            0
        };
        loop {
            let mut ms: i32 = -1;
            if deadline != 0 {
                let left = time::remaining_ns(deadline) / 1000000;
                ms = if left >= 2147483647 {
                    2147483647
                } else {
                    left as i32 + 1
                };
            }
            let rc = unsafe sc_io::sc_io_wait_fd(fd, w, ms);
            if rc != 0 || ms != 2147483647 {
                return rc > 0;
            }
        }
    }
    if fd < 0 {
        return true;
    }
    if fd as usize >= REC_MAX {
        panic("reactor: descriptor number beyond the record table");
    }
    unsafe runtime::wait_note_co(co, runtime::WK_IO, fd as usize);
    atomic::fence(4);
    let r = admit();
    if r == null {
        unsafe runtime::wait_clear_co(co);
        return false;
    }
    let mut n = IoWait {
        co: co,
        token: 0,
        ack: 0,
        fd: fd,
        dir: if write {
            WR
        } else {
            RD
        },
        state: NS_NEW,
        rc: 0,
        gen: 0,
        seq: 0,
        anext: 0,
        dnext: 0,
        lnext: null,
        heap: null,
    };
    let token = unsafe runtime::park_begin(co);
    n.token = token;
    let reason = unsafe runtime::park_timed(token, deadline, commit_arm, &mut n, true);
    if deadline != 0 {
        unsafe runtime::cancel_timer(co);
    }
    let ready = reason == runtime::WR_IO;
    if !ready {
        n.ack = unsafe runtime::park_begin(co);
        let _ = unsafe runtime::park_timed(n.ack, 0, commit_disarm, &mut n, false);
    }
    unsafe runtime::wait_clear_co(co);
    unsafe runtime::park_done(co);
    if runtime::cancel_after_wait(true) {
        return false;
    }
    return ready;
}

/// Close `fd` and notify the reactor so pending waiters settle immediately as not ready and future
/// reuses of `fd` start a fresh generation; returns the underlying `close` result.
pub fn close(fd: i32) i32 {
    if fd < 0 {
        return unsafe sc_io::sc_io_close(fd);
    }
    proactor::cancel_fd(fd);
    let sp = (&mut unsafe G_STATE) as *mut i32;
    let cp = &mut unsafe G_USERS_LINE.count;
    let mut c = unsafe atomic::load_i32(cp, 4);
    while c >= 0 && !unsafe atomic::cas_i32(cp, c, c + 1, false, 4, 4) {
        c = unsafe atomic::load_i32(cp, 4);
    }
    if c < 0 {
        return unsafe sc_io::sc_io_close(fd);
    }
    let st = unsafe atomic::load_i32(sp, 4);
    if st != 2 && st != 3 {
        let rc = unsafe sc_io::sc_io_close(fd);
        let _ = unsafe atomic::sub_i32(cp, 1, 4);
        return rc;
    }
    let r = unsafe G_REACTOR;
    let mut n: *mut IoWait = null;
    if st == 2 {
        let mut g = Global {};
        n = (unsafe g.alloc(sizeof(IoWait), alignof(IoWait))) as *mut IoWait;
        unsafe n[0] = IoWait {
            co: null,
            token: 0,
            ack: 0,
            fd: fd,
            dir: CLOSE,
            state: NS_NEW,
            rc: 0,
            gen: 0,
            seq: 0,
            anext: 0,
            dnext: 0,
            lnext: null,
            heap: n,
        };
    }
    let _ = unsafe atomic::add_i32(&mut G_CLOSING, 1, 4);
    for slot in 0..REG_SLOTS + 1 {
        let f = unsafe ((*r).regs + slot * (R_ALIGN / 4));
        while unsafe atomic::load_i32(f, 4) != 0 {
            sc_runtime::sc_rt_cpu_relax();
        }
    }
    let rc = unsafe sc_io::sc_io_close(fd);
    unsafe sc_io::sc_io_forget((*r).poller, fd);
    if n != null {
        let _ = unsafe atomic::add_u64(&mut G_CLOSES, 1, 4);
        push_cmd(r, n, CMD_ARM, true);
    }
    let _ = unsafe atomic::sub_i32(&mut G_CLOSING, 1, 4);
    let _ = unsafe atomic::sub_i32(cp, 1, 4);
    return rc;
}

/// Wait until `fd` is readable, returning `false` on cancellation, shutdown, or unwatchable descriptor.
pub fn wait_readable(fd: i32) bool {
    return wait_until(fd, false, 0);
}

/// Wait until `fd` is writable, returning `false` on cancellation, shutdown, or unwatchable descriptor.
pub fn wait_writable(fd: i32) bool {
    return wait_until(fd, true, 0);
}

/// Read from `fd` into `buf`, parking the coroutine when non-blocking I/O would block (Linux `io_uring` or readiness reactor).
@platform(linux)
pub fn read(fd: i32, buf: []mut u8) isize {
    let use_uring = runtime::current() != null && proactor::uring_active();
    loop {
        let n = unsafe sc_io::sc_io_read(fd, buf.ptr, buf.len());
        if n >= 0 {
            return n;
        }
        if sc_io::sc_io_would_block() == 0 {
            return n;
        }
        let ok = if use_uring {
            unsafe proactor::uring_poll(fd, false, 0)
        } else {
            wait_until(fd, false, 0)
        };
        if !ok {
            return -1;
        }
    }
}

/// Read from `fd` into `buf`, parking the coroutine via overlapped IOCP or the readiness reactor (Windows).
@platform(windows)
pub fn read(fd: i32, buf: []mut u8) isize {
    let use_iocp = runtime::current() != null && proactor::iocp_active();
    loop {
        let n = unsafe sc_io::sc_io_read(fd, buf.ptr, buf.len());
        if n >= 0 {
            return n;
        }
        if sc_io::sc_io_would_block() == 0 {
            return n;
        }
        if use_iocp {
            return unsafe proactor::iocp_socket_read(fd, buf.ptr, buf.len(), 0);
        }
        if !wait_until(fd, false, 0) {
            return -1;
        }
    }
}

/// Read from `fd` into `buf`, parking the coroutine via the readiness reactor on `EAGAIN`.
@platform(macos | ios | android | wasm)
pub fn read(fd: i32, buf: []mut u8) isize {
    loop {
        let n = unsafe sc_io::sc_io_read(fd, buf.ptr, buf.len());
        if n >= 0 {
            return n;
        }
        if sc_io::sc_io_would_block() == 0 {
            return n;
        }
        if !wait_until(fd, false, 0) {
            return -1;
        }
    }
}

/// Write all bytes of `buf` to `fd`, parking the coroutine when non-blocking I/O would block (Linux `io_uring` or readiness reactor).
@platform(linux)
pub fn write(fd: i32, buf: []u8) isize {
    let use_uring = runtime::current() != null && proactor::uring_active();
    let mut at: usize = 0;
    while at < buf.len() {
        let n = unsafe sc_io::sc_io_write(fd, buf.ptr + at, buf.len() - at);
        if n > 0 {
            at = at + n as usize;
            continue;
        }
        if n == 0 {
            break;
        }
        if sc_io::sc_io_would_block() == 0 {
            return n;
        }
        let ok = if use_uring {
            unsafe proactor::uring_poll(fd, true, 0)
        } else {
            wait_until(fd, true, 0)
        };
        if !ok {
            break;
        }
    }
    return at as isize;
}

/// Write all bytes of `buf` to `fd`, parking the coroutine via overlapped IOCP or the readiness reactor (Windows).
@platform(windows)
pub fn write(fd: i32, buf: []u8) isize {
    let use_iocp = runtime::current() != null && proactor::iocp_active();
    let mut at: usize = 0;
    while at < buf.len() {
        let n = unsafe sc_io::sc_io_write(fd, buf.ptr + at, buf.len() - at);
        if n > 0 {
            at = at + n as usize;
            continue;
        }
        if n == 0 {
            break;
        }
        if sc_io::sc_io_would_block() == 0 {
            return n;
        }
        if use_iocp {
            let k = unsafe proactor::iocp_socket_write(fd, buf.ptr + at, buf.len() - at, 0);
            if k > 0 {
                at = at + k as usize;
                continue;
            }
            if k == 0 {
                break;
            }
            return k;
        }
        if !wait_until(fd, true, 0) {
            break;
        }
    }
    return at as isize;
}

/// Write all bytes of `buf` to `fd`, parking the coroutine via the readiness reactor on `EAGAIN`.
@platform(macos | ios | android | wasm)
pub fn write(fd: i32, buf: []u8) isize {
    let mut at: usize = 0;
    while at < buf.len() {
        let n = unsafe sc_io::sc_io_write(fd, buf.ptr + at, buf.len() - at);
        if n > 0 {
            at = at + n as usize;
            continue;
        }
        if n == 0 {
            break;
        }
        if sc_io::sc_io_would_block() == 0 {
            return n;
        }
        if !wait_until(fd, true, 0) {
            break;
        }
    }
    return at as isize;
}

/// Accept one connection on listening socket `lfd` before `deadline` (`0` = unbounded), returning
/// the new non-blocking socket descriptor or `-1` (Linux `io_uring` or readiness reactor).
@platform(linux)
pub fn accept(lfd: i32, deadline: u64) i32 {
    if runtime::current() != null && proactor::uring_active() {
        return unsafe proactor::uring_accept(lfd, deadline);
    }
    loop {
        let fd = unsafe sc_io::sc_tcp_accept(lfd);
        if fd >= 0 {
            return fd;
        }
        if sc_io::sc_io_would_block() == 0 {
            return -1;
        }
        if !wait_until(lfd, false, deadline) {
            return -1;
        }
    }
}

/// Accept one connection on listening socket `lfd` before `deadline` (`0` = unbounded), returning
/// the new non-blocking socket descriptor or `-1`.
@platform(!linux)
pub fn accept(lfd: i32, deadline: u64) i32 {
    loop {
        let fd = unsafe sc_io::sc_tcp_accept(lfd);
        if fd >= 0 {
            return fd;
        }
        if sc_io::sc_io_would_block() == 0 {
            return -1;
        }
        if !wait_until(lfd, false, deadline) {
            return -1;
        }
    }
}

/// Send `buf` on `fd` using zero-copy `IORING_OP_SEND_ZC` when supported, parking until both
/// completion and buffer-reclaim notifications arrive so `buf` is safe to reuse on return.
@platform(linux)
pub fn send_zc(fd: i32, buf: []u8) isize {
    if runtime::current() != null && proactor::uring_active() {
        let mut at: usize = 0;
        while at < buf.len() {
            let n = unsafe proactor::uring_send_zc(fd, buf.ptr + at, buf.len() - at, 0, 0);
            if n > 0 {
                at = at + n as usize;
                continue;
            }
            if n == 0 {
                break;
            }
            return n;
        }
        return at as isize;
    }
    return write(fd, buf);
}

/// Send `buf` on `fd` (delegates to [`write`] on platforms without zero-copy send).
@platform(!linux)
pub fn send_zc(fd: i32, buf: []u8) isize {
    return write(fd, buf);
}

/// Transfer up to `len` bytes directly between `fd_in` (at `off_in`, `-1` for streams) and `fd_out`
/// (at `off_out`, `-1` for streams) using `IORING_OP_SPLICE` when available.
@platform(linux)
pub fn splice(fd_in: i32, off_in: i64, fd_out: i32, off_out: i64, len: usize) isize {
    if len == 0 {
        return 0;
    }
    if runtime::current() != null && proactor::uring_active() && (proactor::uring_caps() & sc_uring::CAP_SPLICE) != 0 {
        let clamped: u32 = if len > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            len as u32
        };
        return unsafe proactor::uring_splice(fd_in, off_in, fd_out, off_out, clamped);
    }
    return splice_fallback(fd_in, fd_out, len);
}

/// Transfer up to `len` bytes from `fd_in` to `fd_out` via a buffered read/write fallback.
@platform(!linux)
pub fn splice(fd_in: i32, _off_in: i64, fd_out: i32, _off_out: i64, len: usize) isize {
    if len == 0 {
        return 0;
    }
    return splice_fallback(fd_in, fd_out, len);
}

fn splice_fallback(fd_in: i32, fd_out: i32, len: usize) isize {
    let mut tmp: [u8; 8192] = [0u8; 8192];
    let mut moved: usize = 0;
    while moved < len {
        let want = if len - moved < 8192 {
            len - moved
        } else {
            8192
        };
        let n = read(fd_in, &mut tmp[0..want]);
        if n < 0 {
            return if moved > 0 {
                moved as isize
            } else {
                n
            };
        }
        if n == 0 {
            break;
        }
        let w = write(fd_out, &tmp[0..n as usize]);
        if w < 0 {
            return if moved > 0 {
                moved as isize
            } else {
                w
            };
        }
        moved = moved + w as usize;
        if w < n {
            break;
        }
    }
    return moved as isize;
}

/// Stop the reactor thread, settle all pending waits as not ready, and release the OS poller.
///
/// Idempotent; call once from the main thread. Subsequent waits start a fresh reactor.
pub fn shutdown() {
    proactor::shutdown();
    let sp = (&mut unsafe G_STATE) as *mut i32;
    loop {
        let st = unsafe atomic::load_i32(sp, 4);
        if st == 2 && unsafe atomic::cas_i32(sp, 2, 3, false, 4, 0) {
            break;
        }
        if st == 0 && unsafe atomic::cas_i32(sp, 0, 4, false, 4, 0) {
            while runtime::tasks_waiting(runtime::WK_IO) != 0 {
                sc_runtime::sc_rt_thread_yield();
            }
            unsafe atomic::store_i32(sp, 0, 4);
            return;
        }
        if st != 0 && st != 1 && st != 2 {
            return;
        }
        sc_runtime::sc_rt_thread_yield();
    }
    let r = unsafe G_REACTOR;
    unsafe sc_io::sc_io_wake((*r).poller);
    if unsafe sc_runtime::sc_rt_thread_join((*r).thread) != 0 {
        panic("reactor: cannot join the poller thread at shutdown");
    }
    unsafe sc_io::sc_io_free((*r).poller);
    if io_stats_on() {
        let gp = ((&mut unsafe G_STATS) as *mut IoStats) as *mut u64;
        let rp = ((&mut unsafe (*r).st) as *mut IoStats) as *mut u64;
        for i in 0..sizeof(IoStats) / sizeof(u64) - 1 {
            let _ = unsafe atomic::add_u64(gp + i, rp[i], 0);
        }
    }
    let gone = unsafe G_REACTOR;
    unsafe G_REACTOR = null;
    free_reactor(gone);
    unsafe atomic::store_i32(sp, 0, 4);
    let _ = unsafe atomic::cas_i32(&mut G_USERS_LINE.count, -1, 0, false, 4, 4);
}

/// Tears down the I/O reactor and proactor at process exit unless runtime shutdown was already attempted.
@export("__sc_parallel_io_auto_shutdown")
pub fn auto_shutdown() {
    if runtime::shutdown_attempted() {
        return;
    }
    shutdown();
}
