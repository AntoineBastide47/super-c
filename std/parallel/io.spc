// The reactor: park a coroutine on a file descriptor instead of a thread. Import with
// `import std::parallel::io;`.
//
//     let ok = io::wait_readable(fd);     // this worker runs other tasks meanwhile
//     let n = io::read(fd, buf);          // reads, parking whenever the descriptor is not ready
//
// `blocking::call` makes a blocking call SAFE by moving it to a thread that is allowed to block, which
// costs a thread per concurrent operation. This costs a registration instead: one reactor thread runs the
// platform poller (kqueue, io_uring/epoll, or WSAPoll) and turns readiness into a wake, so ten thousand tasks waiting
// on ten thousand descriptors are ten thousand parked coroutines and one thread.
//
// Ownership is what makes it safe. The reactor thread is the ONLY thread that touches the per-descriptor
// records and the waiter lists; every other thread talks to it through a command list. A wait is a node
// in the waiting task's own frame, linked into the record of its descriptor by the reactor and unlinked by
// the reactor before the task is woken, so nothing is allocated per wait and no reference to a frame
// outlives the frame. Waits carry the task's park token: the reactor claims it exactly like a timer or a
// cancellation does, and exactly one wake reason wins a park. The operating-system registration itself is
// idempotent and thread-safe, so the worker that publishes an arm also registers the interest: the
// readiness event is then what wakes the reactor, and an arm costs no wake of its own. The reactor
// registers again only where directions must be combined, or where an event found no waiter yet (the
// worker's one-shot may have fired before the reactor saw the node), and never removes an interest: a
// one-shot that fires is gone, a closed descriptor is gone, and an interest left by an expired wait fires
// at most once into an empty list.
//
// The reclamation argument. A frame can end only when `wait_until` returns, and it returns either because
// the reactor claimed the park with `WR_IO` (having already unlinked the node, its last touch) or, on any
// other wake reason, after a second park that the reactor ends by acknowledging the node's removal. The
// operating-system cookie is the descriptor number, not a pointer: an event that arrives for a descriptor
// whose waiters are gone finds an empty list. Records are indexed by descriptor number and never freed
// while the reactor runs, so no event batch can reach reclaimed storage. Read and write waits on one
// descriptor are two lists and one combined interest; several waiters in one direction are all woken by
// its event and each retries its operation. A descriptor number reused under a stale wait is registered
// afresh by the next arm, so the new descriptor's waiter fires; the stale waiter's wake is spurious, which
// the wait contract allows. A close reported through `io::close` (every `net` handle does) is stronger:
// the record's generation moves on, its waiters settle as not ready at once, and an arm whose
// registration raced the close registers again and fails.
//
// Readiness-based on every platform. Windows watches SOCKETS ONLY: a socket is not a CRT file descriptor
// there, and its select() backend caps the simultaneously parked descriptors at FD_SETSIZE; arming past
// that reports the wait as not ready rather than silently dropping it. WASI preview 1 has no poller and
// no second thread: there only a plain-thread wait (poll on its one descriptor) works, a task's wait
// panics when it starts the reactor, and every `net` call fails with ENOTSUP.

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

/// Active I/O backend capabilities discovered at runtime.
pub type IoCaps = proactor::IoCaps;

/// Name of the active I/O backend (`"io_uring"`, `"epoll"`, `"iocp"`, `"wsapoll"`, `"kqueue"`, or `"wasi"`).
pub fn backend_name() str<'static> {
    return proactor::backend_name();
}

/// Feature flags supported by the active I/O backend on this host.
pub fn capabilities() IoCaps {
    return proactor::capabilities();
}

// Interest and readiness bits, as the poller spells them; `CLOSE` marks a command node that reports a
// closed descriptor rather than a wait.
const CLOSE: i32 = 0;
const RD: i32 = 1;
const WR: i32 = 2;
// Descriptor numbers the record table may grow to hold: a wait past it is a programmer error.
const REC_MAX: usize = 4194304;
// First record table: enough for a small program without a resize.
const REC_INIT: usize = 64;
// `IoWait.state`, written by the reactor once the node is published.
const NS_NEW: i32 = 0; // filled by the task, not yet processed
const NS_ARMED: i32 = 1; // linked in its record's list
const NS_FIRED: i32 = 2; // unlinked: an event, a failure or shutdown settled it
const NS_CANCELLED: i32 = 3; // its disarm arrived before its arm: acknowledged when the arm does
// Compile-time switch for the reactor counters: `io_stats()` reads them; off, nothing is counted.
const IO_STATS: bool = false;

/// Is the reactor compiled with its counters? A `const fn`, so the emitter folds every `if` on it.
pub const fn io_stats_on() bool {
    return IO_STATS;
}

/// Reactor counters (all process-lifetime, summed over reactors started and stopped), zero unless
/// `IO_STATS` is on.
pub struct IoStats {
    pub arms: u64, // arm commands processed
    pub disarms: u64, // disarm commands processed (timeouts, cancellations, shutdown)
    pub sets: u64, // poller registration calls (by workers and by the reactor)
    pub polls: u64, // blocking poller waits
    pub events: u64, // readiness events received
    pub wakes: u64, // park claims won by readiness
    pub pipe_wakes: u64, // wake-pipe writes by command pushers
    pub batches: u64, // wake chains handed to the scheduler
    pub stale: u64, // events that found no waiter (a later arm in that direction registers again)
    pub records: u64, // records the table holds now (its retained memory is this times the record size)
}

// A pending wait: lives in the waiting task's frame (see the reclamation argument above). The task fills it
// and publishes it through the park hand-off; from then on only the reactor reads or writes it, except
// `ack`, which the task writes before publishing its disarm and the reactor reads after popping that.
@no_const
pub struct IoWait
    invariant self.heap == null || Global::owns(self.heap, sizeof(IoWait), alignof(IoWait))
{
    pub co: *mut runtime::Coroutine,
    pub token: u32, // the wait's park token: what a readiness event claims
    pub ack: u32, // the acknowledgement park's token: what the disarm's completion claims
    pub fd: i32,
    pub dir: i32, // RD or WR
    pub state: i32, // NS_*
    pub rc: i32, // the worker's registration result: 0 registered, 1 always ready, -1 failed
    pub gen: u32, // the record's generation when this node was linked: see `FdRec.gen`
    pub seq: u64, // `Reactor.events` as the worker read it BEFORE registering: see `commit_arm`
    pub anext: usize, // command-list link while the arm command is queued (tagged, see `push_cmd`)
    pub dnext: usize, // the same for the disarm command
    pub lnext: *mut IoWait, // the record's waiter list
    heap: *mut IoWait, // a close command's own block, which the reactor frees; null for a wait in a frame
}

// Command tags, in the low bit of a queued node pointer.
const CMD_ARM: usize = 0;
const CMD_DISARM: usize = 1;
const CMD_MASK: usize = 1;

// One descriptor's state: its waiters in each direction, whether the backend still holds a registration
// for it (epoll keeps a fired one-shot registration, disabled, until the descriptor closes), the
// directions whose last event found no waiter (`stale`: the next arm in such a direction registers again,
// because the one-shot the event consumed may have been that arm's own, registered by its worker before
// the reactor saw the node), the event count when this descriptor's last event was delivered (`evt`: an
// arm whose worker registered before that event may have had its one-shot consumed by it, whoever the
// event woke, so `do_arm` registers it again), and the record's generation: bumped by every close
// reported through `io::close`, so the number's next file starts a new generation, every waiter of the
// old one has been settled, and a node is only ever unlinked from the generation that linked it.
@no_const
pub struct FdRec {
    pub rd: *mut IoWait,
    pub wr: *mut IoWait,
    pub evt: u64,
    pub gen: u32,
    pub known: u8, // 0 or 1
    pub stale: u8, // RD | WR bits
}

// Sized for 8-byte pointers; smaller on wasm32.
@arch(x86_64 | aarch64)
static_assert(sizeof(FdRec) == 32, "FdRec is one per descriptor number: keep it at 32 bytes");

// A batch of poller events: `sc_io::EV_MAX` triples (descriptor, ready bits, dropped bits). Wrapped in a
// struct so it is zero-initialized: reading an uninitialized array is (rightly) rejected.
@no_const
struct EvBuf {
    pub e: [i32; 3 * sc_io::EV_MAX as usize],
}

// Per-event pre-drain descriptor generations, parallel to `EvBuf`.
@no_const
struct GenBuf {
    pub g: [u32; sc_io::EV_MAX as usize],
}

const CH_CAP: usize = 3 * sc_io::EV_MAX as usize;

// Batched `(fd, dir)` one-shot registrations accumulated by `reactor_main` on native targets and submitted
// in chunks of up to `sc_io::EV_MAX` per `sc_io_wait_batch` call.
@no_const
struct ChBuf {
    pub fds: [i32; CH_CAP],
    pub dirs: [i32; CH_CAP],
    pub n: usize,
}

@platform(!wasm)
fn ch_append(ch: &mut ChBuf, fd: i32, dir: i32) {
    if (dir & RD) != 0 && ch.n < CH_CAP {
        unsafe ch.fds[ch.n] = fd;
        unsafe ch.dirs[ch.n] = RD;
        ch.n = ch.n + 1;
    }
    if (dir & WR) != 0 && ch.n < CH_CAP {
        unsafe ch.fds[ch.n] = fd;
        unsafe ch.dirs[ch.n] = WR;
        ch.n = ch.n + 1;
    }
}

@platform(!wasm)
fn ch_remove(ch: &mut ChBuf, fd: i32) {
    let mut w: usize = 0;
    for i in 0..ch.n {
        if unsafe ch.fds[i] != fd {
            if w != i {
                unsafe {
                    ch.fds[w] = ch.fds[i];
                    ch.dirs[w] = ch.dirs[i];
                }
            }
            w = w + 1;
        }
    }
    ch.n = w;
}

@platform(wasm)
fn ch_remove(_ch: &mut ChBuf, _fd: i32) {}

// Line-aligned (see `reactor_bytes`), with the fields workers write and the fields the reactor reads on
// every event on separate lines: the command head takes a compare-and-swap from every worker that arms,
// and must not invalidate the line the reactor finds its poller and table on.
@no_const
pub struct PollState {
    pub sleeping: i32, // atomic: the reactor is in, or about to enter, its blocking poll
    pub events: u64, // atomic: readiness events delivered so far; workers read it around their registration
}

@no_const
pub struct Reactor
    invariant owns_array::<FdRec, Global>(self.recs, self.nrec)
    invariant Global::owns(self.regs, (REG_SLOTS + 1) * R_ALIGN, R_ALIGN)
{
    pub poller: *mut void,
    pub thread: *mut void,
    recs: *mut FdRec, // the record table, indexed by descriptor number; reactor-owned
    nrec: usize,
    pub deferred: i32, // acknowledgements waiting for an arm still on its way: see `do_disarm`
    regs: *mut i32, // REG_SLOTS + 1 registration counters, one line each: see `G_CLOSING`
    pub cmds: mem_cache::CachePadded<usize>, // atomic: the command list head, tagged with CMD_*, 0 when empty
    pub poll: mem_cache::CachePadded<PollState>,
    pub st: IoStats,
}

const R_ALIGN: usize = mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE;

// A chain of claimed tasks, linked through their run headers, handed to the scheduler in one operation.
@no_const
struct Batch {
    pub head: *mut runtime::Coroutine,
    pub tail: *mut runtime::Coroutine,
    pub n: i32,
}

static mut G_STATE: i32 = 0; // 0 uninit / 1 building / 2 ready / 3 stopping / 4 stopping with no reactor

static mut G_REACTOR: *mut Reactor = null
    invariant G_REACTOR == null || Global::owns(G_REACTOR, reactor_bytes(), R_ALIGN);

// Close calls and park hand-offs still accessing the reactor. Padded to its own 128-byte cache line so
// worker increments/decrements on every `commit_arm` never dirty the read-mostly `G_STATE`/`G_REACTOR`/
// `G_CLOSING`/`G_CLOSES` line.
@no_const
@align(mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE as u32)
struct UsersLine {
    pub count: i32,
}

static mut G_USERS_LINE: UsersLine = UsersLine { count: 0 };

// Closes in progress: raised around every close(2) of a descriptor the reactor may hold, so that no
// registration overlaps it. On macOS a close that overlaps a concurrent registration of the same socket
// wedges both threads in the kernel for good (measured: every run of a registration racing a close),
// so a registering thread counts itself in (`reg_enter`), and a closer waits for every count to reach
// zero before it closes. Registering threads back off while a close is pending, so a close never waits
// for more than the registrations already under way. The close report is published before the flag drops,
// so it precedes every arm on a file that reuses the number.
static mut G_CLOSING: i32 = 0;
// Registration counters, one cache line per slot: slot 0 is the reactor thread, slot 1 + (worker index
// mod REG_SLOTS) a worker; sharing a slot is safe, it only makes two workers wait for each other's close.
const REG_SLOTS: usize = 64;

// Closes reported so far. A worker reads it before registering an interest and after publishing the arm:
// a change means a close raced the arm, whose event may never come and whose report the reactor may have
// processed already, so the arm needs the wake it otherwise does without (see `commit_arm`).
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

/// The reactor counters (see `IoStats`): the totals of every reactor stopped so far plus the running one.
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
    // The stopped reactors' totals: `shutdown` adds to them while this may run.
    let sp = ((&mut s) as *mut IoStats) as *mut u64;
    let gp = ((&mut unsafe G_STATS) as *mut IoStats) as *mut u64;
    for i in 0..sizeof(IoStats) / sizeof(u64) {
        unsafe sp[i] = unsafe atomic::load_u64(gp + i, 0);
    }
    // The running reactor's pointer is ordered by the acquire of state 2, as its builder publishes it.
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 1) == 2 {
        let r = unsafe G_REACTOR;
        // Relaxed reads of counters only the reactor thread writes: a snapshot, not a fence.
        s.arms = s.arms + unsafe atomic::load_u64(&mut unsafe (*r).st.arms, 0);
        s.disarms = s.disarms + unsafe atomic::load_u64(&mut unsafe (*r).st.disarms, 0);
        s.sets = s.sets + unsafe atomic::load_u64(&mut unsafe (*r).st.sets, 0);
        s.polls = s.polls + unsafe atomic::load_u64(&mut unsafe (*r).st.polls, 0);
        s.events = s.events + unsafe atomic::load_u64(&mut unsafe (*r).st.events, 0);
        s.wakes = s.wakes + unsafe atomic::load_u64(&mut unsafe (*r).st.wakes, 0);
        s.pipe_wakes = s.pipe_wakes + unsafe atomic::load_u64(&mut unsafe (*r).st.pipe_wakes, 0);
        s.batches = s.batches + unsafe atomic::load_u64(&mut unsafe (*r).st.batches, 0);
        s.stale = s.stale + unsafe atomic::load_u64(&mut unsafe (*r).st.stale, 0);
        s.records = unsafe atomic::load_u64(&mut unsafe (*r).st.records, 0);
    }
    return s;
}

/// Tasks inside an I/O wait (admitted or about to be, parked, or waiting for the reactor's
/// acknowledgement): zero once every task has left its wait. Diagnostics only; the count is a snapshot,
/// read from the task registry.
pub fn pending_waits() usize {
    return runtime::tasks_waiting(runtime::WK_IO);
}

fn stat_add(p: *mut u64, n: u64) {
    unsafe atomic::store_u64(p, unsafe atomic::load_u64(p, 0) + n, 0);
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

// Hand the batch to the scheduler. Every task in it holds a won claim, so none can run, complete or be
// woken by anyone else until this: the bounded flush delay is one command drain or one event batch.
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

// The record for `fd`, growing the table to reach it. Reactor thread only; nothing points into the table
// (waiters carry their descriptor number), so a resize moves nothing but the records.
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
            unsafe atomic::store_u64(&mut unsafe (*r).st.records, cap as u64, 0);
        }
    }
    return unsafe ((*r).recs + i);
}

// Give reactor `r` the record table `t` of `cap` records; the table it held goes back to the heap.
fn set_recs(r: *mut Reactor, t: *mut FdRec, cap: usize)
    requires owns_array::<FdRec, Global>(t, cap)
{
    let (old, n) = unsafe ((*r).recs, (*r).nrec);
    unsafe (*r).recs = t;
    unsafe (*r).nrec = cap;
    let mut g = Global {};
    unsafe g.dealloc(old, array_bytes::<FdRec>(n), alignof(FdRec));
}

// Count this thread into its registration slot, backing off while a close is pending (see `G_CLOSING`).
// Returns the slot to leave through `reg_leave`.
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
        if unsafe atomic::load_i32(&mut unsafe G_CLOSING, 4) == 0 {
            return f;
        }
        let _ = unsafe atomic::sub_i32(f, 1, 4);
        while unsafe atomic::load_i32(&mut unsafe G_CLOSING, 4) != 0 {
            sc_runtime::sc_rt_cpu_relax();
        }
    }
}

fn reg_leave(f: *mut i32) {
    let _ = unsafe atomic::sub_i32(f, 1, 2);
}

// Register `want` in `fd` from any thread, excluded against closes: 0 done, 1 always ready, -1 failed.
@platform(wasm)
fn register(r: *mut Reactor, fd: i32, want: i32, known: i32) i32 {
    let f = reg_enter(r);
    let rc = unsafe sc_io::sc_io_set((*r).poller, fd, want, known);
    reg_leave(f);
    return rc;
}

// Add `want` to the poller's interest in `fd`: 0 done, 1 the descriptor is always ready, -1 failed.
@platform(wasm)
fn set_interest(r: *mut Reactor, fd: i32, rec: *mut FdRec, want: i32) i32 {
    if io_stats_on() {
        // Workers count registrations too (`commit_arm`): an atomic add, unlike the reactor's own counters.
        let _ = unsafe atomic::add_u64(&mut unsafe (*r).st.sets, 1, 0);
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

// Wake every waiter of one list with `reason` and empty it. A claim lost to a timeout or a cancellation
// leaves the task to send its disarm; a claim won ends the wait here.
fn fire_list(r: *mut Reactor, head: *mut *mut IoWait, reason: u32, b: &mut Batch) {
    let mut n = unsafe head[0];
    unsafe head[0] = null;
    while n != null {
        let next = unsafe (*n).lnext;
        unsafe (*n).state = NS_FIRED;
        // The last touch of `n`: on a won claim the frame may end as soon as the batch is flushed.
        if unsafe runtime::claim_wake((*n).co, (*n).token, reason) {
            batch_add(b, unsafe (*n).co);
            if reason == runtime::WR_IO && io_stats_on() {
                stat_add(&mut unsafe (*r).st.wakes, 1);
            }
        }
        n = next;
    }
}

// Settle one node outside any list: wake it with `reason`; a lost claim leaves it to the disarm.
fn settle_node(n: *mut IoWait, reason: u32, b: &mut Batch) {
    unsafe (*n).state = NS_FIRED;
    if unsafe runtime::claim_wake((*n).co, (*n).token, reason) {
        batch_add(b, unsafe (*n).co);
    }
}

// Acknowledge a disarm: the wait is over for the reactor, and the task's frame may end.
fn ack(n: *mut IoWait, b: &mut Batch) {
    unsafe (*n).state = NS_FIRED;
    // The acknowledgement park is untimed and non-cancellable: this claim is its only waker.
    if !unsafe runtime::claim_wake((*n).co, (*n).ack, runtime::WR_IO) {
        panic("reactor: the acknowledgement park has exactly one waker");
    }
    batch_add(b, unsafe (*n).co);
}

// An arm command. The worker registered the interest itself before publishing (see `commit_arm`) and
// left the result in the node: a descriptor the poller cannot watch is always ready (the task retries
// its syscall at once); a real failure (a closed descriptor, the platform's registration limit) reports
// the wait as not ready. Otherwise the waiter is linked, and the reactor registers again only where it
// must: when the direction's last event found no waiter (the worker's one-shot may have been consumed
// before this node was seen).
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
        // An event on this descriptor was delivered after the worker registered: the one-shot it consumed
        // may have been this node's, whichever waiters that event woke, so the interest is set again.
        again = again | dir;
    }
    if again != 0 && set_interest(r, fd, rec, again) != 0 {
        // The descriptor cannot be watched any more (closed under its waiters, most often): every wait on
        // it reports not ready, the same answer a failed first registration gives.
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
        // A deadline beat this arm's publication and the disarm is already waiting for it.
        unsafe (*r).deferred = unsafe (*r).deferred - 1;
        ack(n, b);
        return;
    }
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 4) == 3 {
        // Shutting down: the wait is settled as not ready; its disarm follows and is acknowledged.
        settle_node(n, runtime::WR_TIMEOUT, b);
        return;
    }
    do_arm_link(r, n, b, ch);
}

// A closed descriptor, reported by `close`: the number's next file is a new generation. Every waiter of
// the old one settles as not ready at once (its syscall would fail anyway), and the record forgets the
// backend state, so an arm whose registration raced the close registers again and learns of it.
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
    // The command's block leaves the record (it holds no block after), then goes back to the heap.
    let blk = unsafe (*n).heap;
    unsafe (*n).heap = null;
    if blk != null {
        let mut g = Global {};
        unsafe g.dealloc(blk, sizeof(IoWait), alignof(IoWait));
    }
}

// Take an armed node off its record's list.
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

// A disarm command: the wait ended by another wake reason. Unlink the node if it is still armed, then
// acknowledge, which lets the task's frame end. The interest stays with the poller: a one-shot that fires
// into an empty list is ignored, and removing it would cost a call on every expired wait.
fn do_disarm(r: *mut Reactor, n: *mut IoWait, b: &mut Batch) {
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.disarms, 1);
    }
    if unsafe (*n).state == NS_NEW {
        // The arm has not arrived yet (its worker's hand-off lost the race with the deadline): the
        // acknowledgement waits for it, so the node is never linked after its frame ends. The arm's push
        // brings no wake, so the reactor polls with a bound while an acknowledgement is deferred.
        unsafe (*n).state = NS_CANCELLED;
        unsafe (*r).deferred = unsafe (*r).deferred + 1;
        return;
    }
    if unsafe (*n).state == NS_ARMED {
        unlink(r, n);
    }
    ack(n, b);
}

// The queue link a tagged node pointer travels on.
fn cmd_link(v: usize) *mut usize {
    let n = ptr::from_addr_mut::<IoWait>(v & ~CMD_MASK);
    let tag = v & CMD_MASK;
    if tag == CMD_DISARM {
        return &mut unsafe (*n).dnext;
    }
    return &mut unsafe (*n).anext;
}

// Flush up to `sc_io::EV_MAX` queued changelist registrations with a non-blocking poll (`timeout_ms = 0`)
// under `reg_enter`/`reg_leave`, processing any ready events or `EV_ERROR` entries returned.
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
        unsafe {
            ch.fds[i] = ch.fds[batch_n + i];
            ch.dirs[i] = ch.dirs[batch_n + i];
        }
    }
    ch.n = rem;
    if n < 0 {
        panic("reactor: the poller failed");
    }
    if n > 0 {
        for i in 0..n as usize {
            let fd = unsafe evs.e[3 * i];
            if fd >= 0 {
                unsafe gens.g[i] = unsafe (*rec_for(r, fd)).gen;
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
        // The descriptor cannot be watched any more: its remaining waits report not ready.
        if (rearm & RD) != 0 {
            fire_list(r, &mut unsafe (*rec).rd, runtime::WR_TIMEOUT, b);
        }
        if (rearm & WR) != 0 {
            fire_list(r, &mut unsafe (*rec).wr, runtime::WR_TIMEOUT, b);
        }
    }
}

// Take every queued command and run them oldest first, so a wait's arm precedes its disarm whenever both
// were published in that order.
fn drain_commands(r: *mut Reactor, b: &mut Batch, ch: &mut ChBuf, evs: &mut EvBuf, gens: &mut GenBuf) {
    let mut v = unsafe atomic::swap_usize((*r).cmds.as_mut_ptr(), 0, 4);
    if v == 0 {
        return;
    }
    // The list is newest first; reverse it through the same links.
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

// Deliver one event batch: wake the waiters of every ready direction, then re-arm what the backend let go
// of while waiters remain (epoll disables a whole descriptor when either direction fires).
fn process_events(r: *mut Reactor, evs: &mut EvBuf, gens: &GenBuf, n: i32, b: &mut Batch, ch: &mut ChBuf) {
    if n <= 0 {
        return;
    }
    if io_stats_on() {
        stat_add(&mut unsafe (*r).st.events, n as u64);
    }
    // Single writer (`reactor_main`): accumulate the event stamp locally and publish `(*r).events` once at
    // the end of the batch (before `sleeping = 1`) instead of executing `n` SeqCst RMWs inside the loop.
    let mut ev_seq = unsafe (*r).poll.get().events;
    for i in 0..n as usize {
        let fd = unsafe evs.e[3 * i];
        let ready = unsafe evs.e[3 * i + 1];
        let dropped = unsafe evs.e[3 * i + 2];
        if fd < 0 {
            continue;
        }
        // The worker registers before it publishes its arm, so a descriptor's first event can come before
        // the arm grew the table to it: the record is made here, or the event and its stale mark are lost.
        let rec = rec_for(r, fd);
        ev_seq = ev_seq + 1;
        unsafe (*rec).evt = ev_seq;
        let closed = unsafe (*rec).gen != unsafe gens.g[i];
        if (ready & sc_io::ERR) != 0 {
            // A batched changelist registration failed (`EBADF`, `EINVAL`, ...): settle the waiters of the
            // failed direction as not ready, matching `sc_io_set < 0`.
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
        // A direction is stale only when the backend dropped an interest there that no waiter had:
        // an end-of-file sets both ready bits, but consumes only the filter that fired.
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
        // If `drain_commands` processed a `CLOSE` for `fd`, this event may belong to the closed file
        // rather than to a post-close waiter on the reused number: do not wake post-close waiters from
        // it. Re-arming below causes a genuinely ready new descriptor to fire on the next poll while an
        // unready one stays parked.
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
    unsafe atomic::store_u64(&mut unsafe (*r).poll.get_mut().events, ev_seq, 4);
}

// Shutdown: every armed wait is settled as not ready; its disarm follows and is acknowledged.
fn settle_all(r: *mut Reactor, b: &mut Batch) {
    for i in 0..unsafe (*r).nrec {
        let rec = unsafe ((*r).recs + i);
        fire_list(r, &mut unsafe (*rec).rd, runtime::WR_TIMEOUT, b);
        fire_list(r, &mut unsafe (*rec).wr, runtime::WR_TIMEOUT, b);
    }
}

// The reactor thread: drain commands, deliver events, sleep in the poller; at shutdown, settle every wait
// and keep acknowledging disarms until no admitted wait remains, then leave.
fn reactor_main(arg: *mut void) *mut void {
    unsafe sc_runtime::sc_rt_stack_guard_install(); // report an overflow rather than dying on a bare fault
    let r = arg as *mut Reactor;
    let mut evs = EvBuf {};
    let mut gens = GenBuf {};
    // Separate buffers for `flush_changelist` so flushing mid-`drain_commands` never clobbers `evs`/`gens`
    // returned by the blocking `sc_io_wait` before `process_events` consumes them.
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
            // Every task that can still reach this reactor has recorded an I/O wait: none left means
            // nothing more will be admitted. Counted users finish publishing and waking before it leaves.
            if runtime::tasks_waiting(runtime::WK_IO) == 0 && unsafe atomic::cas_i32(
                &mut unsafe G_USERS_LINE.count,
                0,
                -1,
                false,
                4,
                4,
            ) {
                // A user counts out after its last poller access, and a close that comes from here on finds
                // the count negative and reports nothing: what the list holds now is all it will hold.
                drain_commands(r, &mut b, &mut ch, &mut fevs, &mut fgens);
                batch_flush(r, &mut b);
                break;
            }
        }
        batch_flush(r, &mut b);
        // Sleep only with an empty command list: a pusher that sees `sleeping` writes the wake pipe, and
        // one that pushed before this store is caught by the load after it (both sides SeqCst).
        unsafe atomic::store_i32(&mut unsafe (*r).poll.get_mut().sleeping, 1, 4);
        if unsafe atomic::load_usize((*r).cmds.as_mut_ptr(), 4) != 0 {
            unsafe atomic::store_i32(&mut unsafe (*r).poll.get_mut().sleeping, 0, 4);
            continue;
        }
        if io_stats_on() {
            stat_add(&mut unsafe (*r).st.polls, 1);
        }
        // Poll with a bound while an acknowledgement waits for an arm that brings no wake, and while
        // stopping (a task that recorded its wait and then found the reactor stopping clears the record
        // without a wake); otherwise sleep until an event or a wake.
        let n = unsafe sc_io::sc_io_wait(
            (*r).poller,
            &mut evs.e[0],
            sc_io::EV_MAX,
            if settled || unsafe (*r).deferred > 0 {
                1
            } else {
                -1
            },
        );
        unsafe atomic::store_i32(&mut unsafe (*r).poll.get_mut().sleeping, 0, 4);
        if n < 0 {
            panic("reactor: the poller failed");
        }
        // Snapshot each returned descriptor's generation before draining commands so `process_events`
        // detects a `CLOSE` that raced this batch (ensuring the record exists so `do_close` bumps it).
        for i in 0..n as usize {
            let fd = unsafe evs.e[3 * i];
            if fd >= 0 {
                unsafe gens.g[i] = unsafe (*rec_for(r, fd)).gen;
            }
        }
        // Commands before events: a worker registers its interest right after publishing its arm, so
        // the event that woke this poll may belong to a node still on the command list.
        drain_commands(r, &mut b, &mut ch, &mut fevs, &mut fgens);
        process_events(r, &mut evs, &gens, n, &mut b, &mut ch);
    }
    return null;
}

// Queue a command for the reactor: one compare-and-swap on the list head, then, for a command no event
// will announce, a wake-pipe write if the reactor is asleep (see `reactor_main`). Runs on a worker in the
// park hand-off, so it never waits.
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
    if wake && unsafe atomic::load_i32(&mut unsafe (*r).poll.get_mut().sleeping, 4) != 0 {
        if io_stats_on() {
            // Pushers run on any thread: an atomic add.
            let _ = unsafe atomic::add_u64(&mut unsafe (*r).st.pipe_wakes, 1, 0);
        }
        unsafe sc_io::sc_io_wake((*r).poller);
    }
}

// The reactor record's allocation, line-aligned: the record rounded up to a line.
const fn reactor_bytes() usize {
    return (sizeof(Reactor) + R_ALIGN - 1) / R_ALIGN * R_ALIGN;
}

// Free reactor record `r`, then its record table and counters, which it holds until it goes.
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
        // Nothing has seen `r`: release the poller and the record, then stop (a reactor that never
        // polls would park every I/O task forever).
        unsafe sc_io::sc_io_free(poller);
        free_reactor(r);
        panic("reactor: cannot create the poller thread");
    }
    unsafe (*r).thread = h;
    unsafe sc_runtime::sc_rt_diag_chain(io_diag);
    return r;
}

// One line of the timeout dump, built without allocating (it runs in a signal handler).
@no_const
struct DiagLine {
    pub b: [u8; 160],
    pub n: usize,
}

extend DiagLine {
    fn put(self: &mut Self, s: str) {
        for i in 0..s.len() {
            if self.n < 160 {
                unsafe self.b[self.n] = s[i];
                self.n = self.n + 1;
            }
        }
    }
    fn num(self: &mut Self, v: u64) {
        let mut d: [u8; 20] = [[0] = 0u8];
        let mut k: usize = 0;
        let mut x = v;
        loop {
            unsafe d[k] = (x % 10) as u8 + b'0';
            k = k + 1;
            x = x / 10;
            if x == 0 || k == 20 {
                break;
            }
        }
        while k > 0 && self.n < 160 {
            k = k - 1;
            unsafe self.b[self.n] = unsafe d[k];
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

// The length of a waiter list, read without the reactor's ownership: bounded, since it may be changing.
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

// The reactor's state, for a test that ran past its timeout (`sc_rt_diag_chain`): the reactor thread's
// own fields read with relaxed loads, so a value may be torn between fields but never undefined.
fn io_diag() {
    let r = unsafe G_REACTOR;
    let mut l = DiagLine { b: [[0] = 0u8], n: 0 };
    l.put("--- reactor: state ");
    l.snum(unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 0));
    if r == null {
        l.end();
        return;
    }
    l.put(" sleeping ");
    l.snum(unsafe atomic::load_i32(&mut unsafe (*r).poll.get_mut().sleeping, 0));
    l.put(" events ");
    l.num(unsafe atomic::load_u64(&mut unsafe (*r).poll.get_mut().events, 0));
    l.put(" commands queued ");
    l.num(
        if unsafe atomic::load_usize((*r).cmds.as_mut_ptr(), 0) != 0 {
            1u64
        } else {
            0u64
        },
    );
    l.put(" deferred acks ");
    l.snum(unsafe atomic::load_i32(&mut unsafe (*r).deferred, 0));
    l.put(" closing ");
    l.snum(unsafe atomic::load_i32(&mut unsafe G_CLOSING, 0));
    l.put(" users ");
    l.snum(unsafe atomic::load_i32(&mut unsafe G_USERS_LINE.count, 0));
    l.put(" closes ");
    l.num(unsafe atomic::load_u64(&mut unsafe G_CLOSES, 0));
    l.end();
    let recs = ptr::from_addr_mut::<FdRec>(
        unsafe atomic::load_usize(((&mut (*r).recs) as *mut *mut FdRec) as *mut usize, 0),
    );
    let nrec = unsafe atomic::load_usize(&mut unsafe (*r).nrec, 0);
    for i in 0..nrec {
        let rec = unsafe (recs + i);
        let rd = unsafe atomic::load_usize(((&mut (*rec).rd) as *mut *mut IoWait) as *mut usize, 0);
        let wr = unsafe atomic::load_usize(((&mut (*rec).wr) as *mut *mut IoWait) as *mut usize, 0);
        let stale = unsafe atomic::load_u8(&mut unsafe (*rec).stale, 0);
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
        l.num(unsafe atomic::load_u8(&mut unsafe (*rec).known, 0));
        l.put(" gen ");
        l.num(unsafe atomic::load_u32(&mut unsafe (*rec).gen, 0));
        l.put(" last event ");
        l.num(unsafe atomic::load_u64(&mut unsafe (*rec).evt, 0));
        l.end();
    }
}

/// Start the reactor if it is not running and return it; null while a shutdown is in progress (a wait
/// that begins then reports not ready: waiting for the restart would hold the stopping reactor's exit,
/// which waits for every recorded I/O wait to clear). `pub` for linkage.
pub fn ensure_reactor() *mut Reactor {
    // `G_REACTOR` is ordered by `G_STATE`, which the compiler cannot see: the CAS winner publishes the
    // pointer and THEN releases state 2, and every reader acquires state 2 first, so the write
    // happens-before every read. That handshake is what this `unsafe` asserts.
    unsafe {
        let sp = (&mut G_STATE) as *mut i32; // order codes: 0 Relaxed, 1 Acquire, 2 Release, 4 SeqCst
        loop {
            let st = unsafe atomic::load_i32(sp, 1);
            if st == 2 {
                return G_REACTOR;
            }
            if st == 3 || st == 4 {
                return null;
            }
            if st == 0 && unsafe atomic::cas_i32(sp, 0, 1, false, 4, 0) {
                // Closers count in again if a previous reactor's mark is still there (`shutdown` clears it).
                // A closer that counted in while no reactor ran keeps its count: a plain store lost it,
                // and its count out then left -1 under a running reactor, whose stop waited for good.
                let _ = unsafe atomic::cas_i32(&mut G_USERS_LINE.count, -1, 0, false, 4, 4);
                let r = build_reactor();
                G_REACTOR = r;
                unsafe atomic::store_i32(sp, 2, 2);
                return r;
            }
            // Being built.
            sc_runtime::sc_rt_thread_yield();
        }
    }
}

// Admit one wait. The caller has already recorded its wait kind (a fence orders that record before the
// state load below); the stopping reactor's exit check reads the state, then scans those records, both
// sequentially consistent, so a task that saw the reactor accepting is counted until it has cleared its
// record, and the reactor it read stays alive that long. Null when the reactor is stopping.
fn admit() *mut Reactor {
    if ensure_reactor() == null {
        return null;
    }
    if unsafe atomic::load_i32((&mut unsafe G_STATE) as *mut i32, 4) != 2 {
        return null;
    }
    return unsafe G_REACTOR;
}

// The park hand-offs: publish the command once the coroutine's context is saved. Doing it here rather than
// before the park is the whole trick: the reactor cannot wake a coroutine it does not know about, and it
// does not know about this one until its context is safely stored.
@platform(!wasm)
fn commit_arm(p: *mut void) {
    let n = p as *mut IoWait;
    // The task's wait record protects this increment until the command is published. Keep the
    // reactor alive after publication too: another worker can already have ended that wait.
    let _ = unsafe atomic::add_i32(&mut unsafe G_USERS_LINE.count, 1, 4);
    let r = unsafe G_REACTOR;
    // Native backends batch one-shot registrations in `reactor_main`: worker threads only push to the
    // lock-free command stack and wake the reactor if asleep (coalesced via `wake_pending`).
    // Hold `reg_enter` across `push_cmd` so a post-close arm on a reused descriptor number cannot
    // overtake the closer's `CLOSE` report on `(*r).cmds` (see `close`).
    unsafe (*n).rc = 0;
    let f = reg_enter(r);
    push_cmd(r, n, CMD_ARM, true);
    reg_leave(f);
    let _ = unsafe atomic::sub_i32(&mut unsafe G_USERS_LINE.count, 1, 4);
}

@platform(wasm)
fn commit_arm(p: *mut void) {
    let n = p as *mut IoWait;
    // The task's wait record protects this increment until the command is published. Keep the
    // reactor alive after publication too: another worker can already have ended that wait.
    let _ = unsafe atomic::add_i32(&mut unsafe G_USERS_LINE.count, 1, 4);
    let r = unsafe G_REACTOR;
    // Register, then publish: an event that lands before the node is seen marks the record stale and
    // the arm registers again (see `do_arm`). A failed registration brings no event, so only then is the
    // reactor woken for the command.
    if io_stats_on() {
        // Workers count concurrently: an atomic add, unlike the reactor's own counters.
        let _ = unsafe atomic::add_u64(&mut unsafe (*r).st.sets, 1, 0);
    }
    let closes = unsafe atomic::load_u64(&mut unsafe G_CLOSES, 4);
    let seq = unsafe atomic::load_u64(&mut unsafe (*r).poll.get_mut().events, 4);
    unsafe (*n).seq = seq;
    let rc = register(r, unsafe (*n).fd, unsafe (*n).dir, 1);
    unsafe (*n).rc = rc;
    // Nothing touches `n` after the push: the reactor may acknowledge it and the frame may end at once.
    push_cmd(r, n, CMD_ARM, rc != 0);
    // The push brings no wake of its own: the event this registration raises is the wake. That event can
    // be delivered, and consumed, BEFORE the push lands (the reactor drains commands, then events, then
    // sleeps), and then nothing else would ever drain this arm. The event count says whether any event
    // was delivered since the registration; if one was and the reactor sleeps, it is woken, and `do_arm`
    // registers again where the descriptor's own stamp says the one-shot may be gone. The ordering is the
    // sleep protocol's (both sides sequentially consistent): a reactor that read the command list after
    // this push drains it, and one that read it before did so after counting the event, which this load
    // then sees. Likewise a close between the two reads may have taken the registration with it (the
    // kernel drops a closed descriptor's interests) after its report was processed, leaving this arm with
    // no event and no wake. A close after the push is ordered behind the arm on the command list.
    if rc == 0 && (unsafe atomic::load_u64(&mut unsafe (*r).poll.get_mut().events, 4) != seq || unsafe atomic::load_u64(
        &mut unsafe G_CLOSES,
        4,
    ) != closes) && unsafe atomic::load_i32(&mut unsafe (*r).poll.get_mut().sleeping, 4) != 0 {
        unsafe sc_io::sc_io_wake((*r).poller);
    }
    let _ = unsafe atomic::sub_i32(&mut unsafe G_USERS_LINE.count, 1, 4);
}

fn commit_disarm(p: *mut void) {
    let _ = unsafe atomic::add_i32(&mut unsafe G_USERS_LINE.count, 1, 4);
    push_cmd(unsafe G_REACTOR, p as *mut IoWait, CMD_DISARM, true);
    let _ = unsafe atomic::sub_i32(&mut unsafe G_USERS_LINE.count, 1, 4);
}

/// Wait until `fd` is ready in the given direction, or until `deadline` (a `time::deadline_in` value; 0
/// waits indefinitely). Reports whether it became ready: `false` means the deadline passed first, the wait
/// was cancelled, the reactor is shutting down, or the descriptor could not be watched.
///
/// From a coroutine this PARKS, freeing the worker. From any other thread it blocks that thread, which is
/// what it would have done anyway.
pub fn wait_until(fd: i32, write: bool, deadline: u64) bool {
    let co = runtime::current();
    if co == null {
        // Not a coroutine: nothing to park, so wait on the one descriptor. A poll(2) rather than a
        // poller of its own: that meant building and tearing down a kqueue per call.
        let w = if write {
            1
        } else {
            0
        };
        // poll(2) takes its timeout as an `int` of milliseconds, so a longer wait is several polls, each
        // ending early only by readiness or an error. Bounded by the deadline.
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
        // Never a descriptor: ready, so the caller's syscall reports the real error.
        return true;
    }
    if fd as usize >= REC_MAX {
        panic("reactor: descriptor number beyond the record table");
    }
    // The wait record comes BEFORE admission: see `admit`.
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
        // The deadline, a cancellation or shutdown won the park: the reactor may still hold the node,
        // armed or not yet processed. Park again until it has let go; that park has exactly one waker.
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

/// Close `fd` and tell the reactor, so that every task waiting on it is settled at once as not ready and
/// the number's next file starts a fresh record generation. Returns what close(2) returned. Sockets
/// closed any other way leave their waiters to their deadlines.
pub fn close(fd: i32) i32 {
    if fd < 0 {
        return unsafe sc_io::sc_io_close(fd);
    }
    proactor::cancel_fd(fd);
    let sp = (&mut unsafe G_STATE) as *mut i32;
    // Count in before reading the state: a stopping reactor waits for the count (see `reactor_main`). A
    // negative count means a stopping reactor has left: it saw no admitted wait, so nothing is registering.
    // Every failed attempt is another closer's successful one.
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
        // No reactor: nothing can be registering the descriptor.
        let rc = unsafe sc_io::sc_io_close(fd);
        let _ = unsafe atomic::sub_i32(cp, 1, 4);
        return rc;
    }
    // Stopping (3) still needs the exclusion: a wait admitted before the stop may be registering now. A
    // stopping reactor settles every wait as not ready and keeps no record past its exit, so it gets no
    // report.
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
    // No registration may overlap the close (see `G_CLOSING`): raise the flag, wait out the ones under
    // way, close, report, lower it.
    let _ = unsafe atomic::add_i32(&mut unsafe G_CLOSING, 1, 4);
    for slot in 0..REG_SLOTS + 1 {
        let f = unsafe ((*r).regs + slot * (R_ALIGN / 4));
        while unsafe atomic::load_i32(f, 4) != 0 {
            sc_runtime::sc_rt_cpu_relax();
        }
    }
    let rc = unsafe sc_io::sc_io_close(fd);
    unsafe sc_io::sc_io_forget((*r).poller, fd);
    if n != null {
        // Counted before the report is published, so an arm that saw the old count and then finds the new
        // one knows its registration may have died with the descriptor.
        let _ = unsafe atomic::add_u64(&mut unsafe G_CLOSES, 1, 4);
        // Published before the flag drops: a file that takes the number after close(2) registers its first
        // wait only then, so that arm is ordered behind this report and the report cannot settle it.
        push_cmd(r, n, CMD_ARM, true);
    }
    let _ = unsafe atomic::sub_i32(&mut unsafe G_CLOSING, 1, 4);
    let _ = unsafe atomic::sub_i32(cp, 1, 4);
    return rc;
}

/// Wait until `fd` can be read without blocking. Reports whether it became readable: `false` for the
/// reasons `wait_until` gives, less the deadline.
pub fn wait_readable(fd: i32) bool {
    return wait_until(fd, false, 0);
}

/// Wait until `fd` can be written without blocking. Reports whether it became writable, as `wait_readable`.
pub fn wait_writable(fd: i32) bool {
    return wait_until(fd, true, 0);
}

/// Read from `fd`, parking whenever it is not ready. Uses per-worker `io_uring` completions on Linux
/// and overlapped IOCP on Windows when running inside a coroutine; falls back to the readiness reactor
/// (`kqueue`, `epoll`, `wsapoll`) otherwise.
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

/// Write all of `buf` to `fd`, parking whenever it is not ready. Uses per-worker `io_uring` completions
/// on Linux and overlapped IOCP on Windows when running inside a coroutine.
@platform(linux)
pub fn write(fd: i32, buf: []u8) isize {
    let use_uring = runtime::current() != null && proactor::uring_active();
    let mut at: usize = 0;
    while at < buf.len() {
        let n = unsafe sc_io::sc_io_write(fd, unsafe (buf.ptr + at), buf.len() - at);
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

@platform(windows)
pub fn write(fd: i32, buf: []u8) isize {
    let use_iocp = runtime::current() != null && proactor::iocp_active();
    let mut at: usize = 0;
    while at < buf.len() {
        let n = unsafe sc_io::sc_io_write(fd, unsafe (buf.ptr + at), buf.len() - at);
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
            let k = unsafe proactor::iocp_socket_write(fd, unsafe (buf.ptr + at), buf.len() - at, 0);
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

@platform(macos | ios | android | wasm)
pub fn write(fd: i32, buf: []u8) isize {
    let mut at: usize = 0;
    while at < buf.len() {
        let n = unsafe sc_io::sc_io_write(fd, unsafe (buf.ptr + at), buf.len() - at);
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

/// Accept one connection on `lfd` (with optional monotonic `deadline`, 0 = none), returning the new
/// non-blocking socket descriptor or `-1`. Uses `IORING_OP_ACCEPT` on Linux `io_uring`.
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

/// Zero-copy send of all bytes in `buf` over socket `fd`. On Linux 6.0+ `io_uring`, uses
/// `IORING_OP_SEND_ZC` and parks until both the completion CQE and the `IORING_CQE_F_NOTIF` CQE
/// arrive, so the caller's borrowed slice is safe to reuse or drop on return. Falls back to `write`
/// elsewhere.
@platform(linux)
pub fn send_zc(fd: i32, buf: []u8) isize {
    if runtime::current() != null && proactor::uring_active() {
        let mut at: usize = 0;
        while at < buf.len() {
            let n = unsafe proactor::uring_send_zc(fd, unsafe (buf.ptr + at), buf.len() - at, 0, 0);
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

@platform(!linux)
pub fn send_zc(fd: i32, buf: []u8) isize {
    return write(fd, buf);
}

/// Kernel-to-kernel transfer of up to `len` bytes from `fd_in` (at `off_in`, `-1` for pipes/sockets)
/// to `fd_out` (at `off_out`, `-1` for pipes/sockets). Uses `IORING_OP_SPLICE` on Linux `io_uring`
/// and a buffered copy fallback elsewhere.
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

/// Stop the reactor and release its poller. Idempotent. Call it once, from the main thread. Every wait
/// still pending is settled as not ready (its task resumes and finds its operation failed), every wait
/// started meanwhile reports not ready at once, and the thread is joined only when no wait references the
/// reactor. A later wait starts a fresh reactor.
pub fn shutdown() {
    proactor::shutdown();
    let sp = (&mut unsafe G_STATE) as *mut i32;
    loop {
        let st = unsafe atomic::load_i32(sp, 4);
        if st == 2 && unsafe atomic::cas_i32(sp, 2, 3, false, 4, 0) {
            break;
        }
        if st == 0 && unsafe atomic::cas_i32(sp, 0, 4, false, 4, 0) {
            // No reactor, but a wait may have recorded itself and not yet admitted itself (see `admit`):
            // it would start a reactor after this shutdown and wait on it. State 4 turns it away as not
            // ready. With no reactor every I/O wait record is in that window, so the records clear at once;
            // the order is the stopping reactor's (the state store, then the record scan, both SeqCst).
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
    // The reactor re-reads the state after every wake.
    unsafe sc_io::sc_io_wake((*r).poller);
    if unsafe sc_runtime::sc_rt_thread_join((*r).thread) != 0 {
        panic("reactor: cannot join the poller thread at shutdown");
    }
    unsafe sc_io::sc_io_free((*r).poller);
    if io_stats_on() {
        // Every counter but `records` (the running reactor's table, not a total), atomically: `io_stats`
        // may read the totals meanwhile.
        let gp = ((&mut unsafe G_STATS) as *mut IoStats) as *mut u64;
        let rp = ((&mut unsafe (*r).st) as *mut IoStats) as *mut u64;
        for i in 0..sizeof(IoStats) / sizeof(u64) - 1 {
            let _ = unsafe atomic::add_u64(gp + i, unsafe rp[i], 0);
        }
    }
    // The record leaves the static, then goes.
    let gone = unsafe G_REACTOR;
    unsafe G_REACTOR = null;
    free_reactor(gone);
    unsafe atomic::store_i32(sp, 0, 4);
    // Clear the reactor's leaving mark once the state says no reactor runs (a closer that counts in from
    // here on closes plainly). A compare-and-swap, as the builder's: a reactor started since may already
    // have cleared it and have closers counted in.
    let _ = unsafe atomic::cas_i32(&mut unsafe G_USERS_LINE.count, -1, 0, false, 4, 4);
}
