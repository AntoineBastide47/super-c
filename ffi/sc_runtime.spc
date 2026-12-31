// The platform substrate of the concurrency runtime: monotonic clock, CPU count, the current-coroutine and
// worker thread-locals, address-based parking, spinlocks, guard-paged stacks, OS threads and locks, and a
// stackful context switch. These are the raw, unsafe building blocks the Super-C scheduler is built on;
// prefer `std/parallel/platform.spc` for the safe pieces. Import with `import sc_runtime;`. Every call
// requires `unsafe` except the queries (clock, cycle counter, page size, CPU count, worker index, parked
// count, stack bytes, inline context size), the spin and yield hints, and `sc_rt_sleep_ns`.
//
// Targets: POSIX (macOS, Linux) parks threads on a static parking lot over per-thread pthread condition
// variables and maps stacks with mmap; Windows x86-64 parks on WaitOnAddress, locks with SRWLOCK and
// CONDITION_VARIABLE, and grows committed stacks from a vectored exception handler; wasm32 has one thread,
// so a wait that would block returns and what needs a second thread or stack fails at the call. The
// context switch is hand-written assembly for x86-64 (System V and Windows) and AArch64; wasm has none.
import atomic;
import errno;
import stdio;
import stdlib;
import std::mem::ptr;

// Parking is the one piece with a per-OS backing LIBRARY: POSIX parks on pthread condition variables
// (libpthread), except bionic, which keeps those entry points in libc and ships no such library to name.
// Windows parks on WaitOnAddress, which lives in the synchronization API set rather than kernel32's
// import library: omit the flag and the link fails on those three symbols alone.
@platform(macos | linux | ios)
@link("pthread")
extern "C" {}

@platform(windows)
@link("synchronization")
extern "C" {}

/// `sc_rt_fail_arm` operations: the substrate's fallible calls, one constant each.
pub const FAIL_THREAD_CREATE: i32 = 1;
pub const FAIL_THREAD_JOIN: i32 = 2;
pub const FAIL_THREAD_DETACH: i32 = 3;
pub const FAIL_STACK_MAP: i32 = 4;
pub const FAIL_STACK_GUARD: i32 = 5;
/// The substrate's own allocations: thread handles, locks, condition variables, contexts.
pub const FAIL_ALLOC: i32 = 6;
pub const FAIL_STACK_RELEASE: i32 = 7;
const FAIL_NONE: i32 = 0;

// Memory-order codes of `atomic`.
const RELAXED: i32 = 0;
const ACQUIRE: i32 = 1;
const RELEASE: i32 = 2;
const ACQ_REL: i32 = 3;

extern "C" "stdlib.h" {
    @import("getenv")
    fn c_getenv(name: *const char) *const char;
}

// Entry points of the program's runtime (std/rt/base.spc), bound by C symbol: the stack
// overflow report arms a thread (its stack bounds when known; the signal stack to release at its end, or
// null), releases that signal stack, records the task stack size the message quotes, and on Windows
// reports an exhausted coroutine stack.
extern "C" {
    @platform(!wasm)
    @import("__sc_stack_arm")
    fn rt_stack_arm(lo: usize, hi: usize) *mut void;
    @platform(!wasm)
    @import("__sc_stack_disarm")
    fn rt_stack_disarm(alt: *mut void);
    @platform(!wasm)
    @import("__sc_stack_task_size")
    fn rt_stack_task_size(bytes: usize);
    @platform(windows)
    @import("__sc_stack_overflow")
    fn rt_stack_overflow();
}

// ---- fatal errors and failure injection -------------------------------------------------------------

// The substrate's contract for a state it cannot recover from: say what, then abort.
fn die(what: str) {
    let err = stdio::stderr();
    unsafe stdio::fputs("super-c: ".ptr() as *const char, err);
    unsafe stdio::fwrite(what.ptr(), 1, what.len(), err);
    unsafe stdio::fputs("\n".ptr() as *const char, err);
    unsafe stdio::fflush(err);
    stdlib::abort();
}

static mut FAIL_KIND: i32 = 0;
static mut FAIL_LEFT: u32 = 0;

/// Failure injection for the substrate's tests: the `nth` call (1-based) of the operation `kind` (the
/// `FAIL_*` constants) fails the way the OS would (a null handle, a nonzero code), then the hook disarms
/// itself; `nth` 0 disarms. One relaxed load on each operation's slow path, nothing on a switch or park.
pub unsafe fn sc_rt_fail_arm(kind: i32, nth: u32) {
    atomic::store_u32(&mut FAIL_LEFT, nth, RELAXED);
    let mut k = FAIL_NONE;
    if nth != 0 {
        k = kind;
    }
    atomic::store_i32(&mut FAIL_KIND, k, RELEASE);
}

// Whether the armed failure is `kind` and this is its nth call; the hit disarms the hook.
fn fail_hit(kind: i32) bool {
    if unsafe atomic::load_i32(&mut FAIL_KIND, ACQUIRE) != kind {
        return false;
    }
    // The count reaches zero on exactly one call; a call that finds it at zero already does not hit.
    if unsafe atomic::sub_u32(&mut FAIL_LEFT, 1, ACQ_REL) != 1 {
        return false;
    }
    unsafe atomic::store_i32(&mut FAIL_KIND, FAIL_NONE, RELEASE);
    return true;
}

// The substrate's own heap blocks (handles, locks, condvars, contexts), under the ALLOC hook.
fn rt_alloc(n: usize, zeroed: bool) *mut void {
    if fail_hit(FAIL_ALLOC) {
        return null;
    }
    if zeroed {
        return unsafe stdlib::calloc(1, n);
    }
    return unsafe stdlib::malloc(n);
}

// ---- stack accounting -----------------------------------------------------------------------------
// One relaxed add per stack map or unmap, next to a syscall that costs microseconds.
static mut STACK_BYTES: usize = 0;

/// Bytes currently mapped for task stacks, guard pages included: what `sc_rt_stack_alloc` handed out and
/// `sc_rt_stack_free` has not taken back. Stacks are mapped, so neither the allocator counters nor the
/// resident set (untouched pages) show them.
pub fn sc_rt_stack_bytes() usize {
    return unsafe atomic::load_usize(&mut STACK_BYTES, RELAXED);
}

fn stack_note(bytes: usize, mapped: bool) {
    if mapped {
        unsafe atomic::add_usize(&mut STACK_BYTES, bytes, RELAXED);
    } else {
        unsafe atomic::sub_usize(&mut STACK_BYTES, bytes, RELAXED);
    }
}

// ---- thread-locals --------------------------------------------------------------------------------
// Every use of a thread-local goes through an accessor the C compiler cannot inline, so its address is
// computed on the thread that runs the use: a coroutine that parks can resume on another worker.
@thread_local
static mut TLS_SLOT: *mut void = null;
@thread_local
static mut WIDX_SLOT: i32 = -1;

/// Store this thread's running-coroutine pointer.
pub unsafe fn sc_rt_tls_set(p: *mut void) {
    TLS_SLOT = p;
}

/// This thread's running-coroutine pointer, null before `sc_rt_tls_set`.
pub unsafe fn sc_rt_tls_get() *mut void {
    return TLS_SLOT;
}

/// Which pool worker this thread is (-1 off the pool): how a push finds its own run deque. Separate from
/// the coroutine slot, so a worker finds its deque while a coroutine is switched onto it.
pub unsafe fn sc_rt_widx_set(i: i32) {
    WIDX_SLOT = i;
}

/// This thread's worker index, -1 off the pool.
pub fn sc_rt_widx_get() i32 {
    return unsafe WIDX_SLOT;
}

// The current region of std::alloc::stack: the running coroutine's while a worker has switched into one
// (`sc_rt_stk_enter`), else this thread's own; null until made. A region is an address range from
// `sc_rt_region_reserve` whose first word is its length in bytes.
@thread_local
static mut STK_SLOT: *mut void = null;
// This thread's own region while a coroutine runs on the thread.
@thread_local
static mut STK_THREAD: *mut void = null;
// A coroutine runs on this thread.
@thread_local
static mut STK_TASK: bool = false;
// The regions made and not yet released: one relaxed add per region, next to its system calls.
static mut STK_LIVE: usize = 0;

/// The std::alloc::stack regions that exist: made by `sc_rt_stk_adopt` and not yet released.
pub fn sc_rt_stk_live() usize {
    return unsafe atomic::load_usize(&mut STK_LIVE, RELAXED);
}

/// The current region of std::alloc::stack: the running coroutine's, else this thread's; null when it has
/// none.
pub fn sc_rt_stk_get() *mut void {
    return unsafe STK_SLOT;
}

/// Make new region `r` current: the running coroutine's, which the scheduler keeps with the coroutine and
/// releases when its body returns, or else this thread's, released when the thread exits.
pub unsafe fn sc_rt_stk_adopt(r: *mut void) {
    atomic::add_usize(&mut STK_LIVE, 1, RELAXED);
    STK_SLOT = r;
    if !STK_TASK {
        stk_release_at_exit(r);
    }
}

/// The scheduler switches into a coroutine whose region is `r` (null for none).
pub unsafe fn sc_rt_stk_enter(r: *mut void) {
    STK_THREAD = STK_SLOT;
    STK_SLOT = r;
    STK_TASK = true;
}

/// The coroutine has switched back to the scheduler: its region (null for none), which the scheduler keeps.
pub unsafe fn sc_rt_stk_leave() *mut void {
    let r = STK_SLOT;
    STK_SLOT = STK_THREAD;
    STK_THREAD = null;
    STK_TASK = false;
    return r;
}

/// Release region `r` and every block in it.
pub unsafe fn sc_rt_stk_release(r: *mut void) {
    sc_rt_region_release(r, *(r as *const usize));
    atomic::sub_usize(&mut STK_LIVE, 1, RELAXED);
}

// The destructor of a thread's region (`stk_release_at_exit`): the thread is exiting.
@platform(!wasm)
fn stk_exit(r: *mut void) {
    if unsafe STK_SLOT == r {
        unsafe STK_SLOT = null;
    }
    unsafe sc_rt_stk_release(r);
}

// ---- spin hint, cycle counter, spinlock -------------------------------------------------------------

// Processor operations (`lir::ir::SYS_*`): each backend expands them for its target.
extern "C" {
    fn sc_sys_spin();
    fn sc_sys_cycles() u64;
}

/// One spin hint: what a worker runs between look-again attempts before it parks. It stays runnable.
/// `pause` (x86-64) stops the pipeline speculating past the loop; `isb` (arm64), not `yield`, which is a
/// no-op on Apple cores, so the loop would poll the line many times more; wasm has no spin instruction,
/// so a compiler barrier.
pub fn sc_rt_cpu_relax() {
    unsafe sc_sys_spin();
}

/// A cheap monotone cycle counter for the scheduler's compile-gated statistics (rdtsc, cntvct). Not
/// comparable across cores or machines: only differences on one thread mean anything.
@arch(!wasm32)
pub fn sc_rt_cycles() u64 {
    return unsafe sc_sys_cycles();
}
/// A cheap monotone counter for the scheduler's compile-gated statistics: the monotonic clock.
@arch(wasm32)
pub fn sc_rt_cycles() u64 {
    return sc_rt_now_ns();
}

/// A spinlock over a plain i32 (0 free, 1 held), for critical sections too short to be worth a mutex: on
/// macOS a contended pthread mutex is two syscalls, this is a cache-line handoff. Not recursive; never
/// block while holding it. The backoff to a thread yield covers a descheduled holder.
pub unsafe fn sc_rt_spin_lock(word: *mut i32)
    panics if false
{
    loop {
        if atomic::swap_i32(word, 1, ACQUIRE) == 0 {
            return;
        }
        // Read-only until it looks free again: hammering the exchange would bounce the line.
        let mut n = 0;
        while atomic::load_i32(word, RELAXED) != 0
            invariant 0 <= n && n <= 4096
        {
            if n == 4096 {
                n = 0;
                sc_rt_thread_yield();
            }
            sc_rt_cpu_relax();
            n += 1;
        }
    }
}

/// Release a spin word taken by `sc_rt_spin_lock`.
pub unsafe fn sc_rt_spin_unlock(word: *mut i32) {
    atomic::store_i32(word, 0, RELEASE);
}

// ---- mutex parking-lot buckets ----------------------------------------------------------------------
// Static storage for the task-aware mutex's waiter queues: 64 line-sized buckets, picked by a Fibonacci
// hash of the lock's address. Zero is exactly the empty state.
const BUCKET_BITS: u64 = 6;
const BUCKETS: usize = 64;

// The bucket of `addr` in either parking lot: the hash keeps the top BUCKET_BITS bits.
const fn addr_bucket(addr: *const void) usize {
    return (((addr as usize >> 4) as u64).wrapping_mul(0x9E3779B97F4A7C15u64) >> 64 - BUCKET_BITS) as usize;
}

// The layout std/parallel/sync.spc's `LotBucket` reads. 128-byte aligned so adjacent buckets never
// false-share on Apple Silicon's 128-byte cache lines.
@align(128)
@ordered
struct MutexBucket {
    pub lock: i32,
    pub pad: i32,
    pub head: *mut void,
    pub tail: *mut void,
}

static mut MUTEX_LOT: [MutexBucket; 64] = [MutexBucket { lock: 0, pad: 0, head: null, tail: null }; 64];

/// One 64-byte static bucket of the mutex parking lot, keyed by the lock's address. Static so a waker may
/// touch it after the mutex itself was freed; the queue discipline lives in std/parallel/sync.spc.
pub unsafe fn sc_rt_lot_bucket(addr: *mut void) *mut void {
    return (&mut MUTEX_LOT[addr_bucket(addr)]) as *mut MutexBucket;
}

// ---- lock-order tracking ----------------------------------------------------------------------------
// A deadlock is reported the first time two locks are taken in OPPOSITE orders, not the first time the
// program hangs: an inversion that deadlocks one run in a thousand is found on the run that takes both.
// The order graph is a set of edges "a was held when b was taken", keyed by an ID the lock carries in its
// own `id` word (given on its first tracked acquisition, under the lock), not by its address: a lock
// moves with the value it guards. The held set is per THREAD: a coroutine that parks holding a lock and
// resumes on another worker is not followed, and `release` of a lock this thread does not hold is
// ignored. That costs recall and never invents a report. Compiled in only under LOCKDEP (the `race`
// profile): the hooks sit on a lock fast path of one CAS, and everywhere else they are empty.
const LO_HELD: usize = 32;
const LO_EDGES: usize = 4096;

struct LoEdge {
    pub a: u32,
    pub b: u32,
}

@thread_local
static mut LO_HELD_IDS: [u32; 32] = [0u32; 32];
@thread_local
static mut LO_NHELD: usize = 0;
static mut LO_EDGE: [LoEdge; 4096] = [LoEdge { a: 0, b: 0 }; 4096];
static mut LO_NEDGE: usize = 0;
static mut LO_NEXT: u32 = 0; // the last ID given out; 0 means "no ID yet"
static mut LO_LOCK: i32 = 0;
static mut LO_STATE: i32 = 0; // 0 unknown, 1 off, 2 report, 3 abort

// Whether SC_LOCK_ORDER turns tracking on. Every thread resolves this on its first lock, each racer
// computes the same value from the same environment, so relaxed atomics make the race defined.
fn lo_on() bool {
    let mut st = unsafe atomic::load_i32(&mut LO_STATE, RELAXED);
    if st == 0 {
        let e = unsafe c_getenv("SC_LOCK_ORDER".ptr() as *const char);
        st = 1;
        if e != null && (unsafe e[0]) as u8 != 0 && (unsafe e[0]) as u8 != b'0' {
            st = 2;
            if (unsafe e[0]) as u8 == b'f' || (unsafe e[0]) as u8 == b'F' {
                st = 3;
            }
        }
        unsafe atomic::store_i32(&mut LO_STATE, st, RELAXED);
    }
    return st >= 2;
}

/// Record the lock whose identity word is `id` as held by this thread (lock-order checking builds only).
pub unsafe fn sc_rt_lockdep_acquire(id: *mut u32) {
    if LOCKDEP {
        if !lo_on() {
            return;
        }
        if unsafe *id == 0 {
            unsafe *id = (unsafe atomic::add_u32(&mut LO_NEXT, 1, RELAXED)).wrapping_add(1);
        }
        let lock = unsafe *id;
        let n = unsafe LO_NHELD;
        if n > 0 {
            unsafe sc_rt_spin_lock(&mut LO_LOCK);
            for i in 0..n {
                let h = unsafe LO_HELD_IDS[i];
                if h == lock {
                    continue; // a recursive take: not an inversion
                }
                let mut seen = 0;
                for k in 0..unsafe LO_NEDGE {
                    if unsafe LO_EDGE[k].a == lock && unsafe LO_EDGE[k].b == h {
                        unsafe stdio::fputs(
                            "lock order inversion: this pair has already been taken the other way round\n".ptr() as *const char,
                            stdio::stderr(),
                        );
                        seen = 1;
                        break;
                    }
                    if unsafe LO_EDGE[k].a == h && unsafe LO_EDGE[k].b == lock {
                        seen = 2; // already recorded
                        break;
                    }
                }
                if seen == 0 && unsafe LO_NEDGE < LO_EDGES {
                    unsafe LO_EDGE[LO_NEDGE] = LoEdge { a: h, b: lock };
                    unsafe LO_NEDGE += 1;
                }
                if seen == 1 && unsafe atomic::load_i32(&mut LO_STATE, RELAXED) >= 3 {
                    unsafe sc_rt_spin_unlock(&mut LO_LOCK);
                    stdlib::abort();
                }
            }
            unsafe sc_rt_spin_unlock(&mut LO_LOCK);
        }
        if unsafe LO_NHELD < LO_HELD {
            unsafe LO_HELD_IDS[LO_NHELD] = lock;
            unsafe LO_NHELD += 1;
        }
    }
}

/// Record the lock as released.
pub unsafe fn sc_rt_lockdep_release(id: *mut u32) {
    if LOCKDEP {
        if !lo_on() {
            return;
        }
        let lock = unsafe *id;
        let mut i = unsafe LO_NHELD;
        while i > 0 {
            i -= 1;
            if unsafe LO_HELD_IDS[i] == lock {
                for k in i..unsafe LO_NHELD - 1 {
                    unsafe LO_HELD_IDS[k] = unsafe LO_HELD_IDS[k + 1];
                }
                unsafe LO_NHELD -= 1;
                return;
            }
        }
    }
}

/// Drop the lock from the order graph before it is freed.
pub unsafe fn sc_rt_lockdep_forget(id: *mut u32) {
    if LOCKDEP {
        if !lo_on() || unsafe *id == 0 {
            return;
        }
        let lock = unsafe *id;
        unsafe sc_rt_spin_lock(&mut LO_LOCK);
        let mut w: usize = 0;
        for k in 0..unsafe LO_NEDGE {
            if unsafe LO_EDGE[k].a != lock && unsafe LO_EDGE[k].b != lock {
                unsafe LO_EDGE[w] = LoEdge { a: unsafe LO_EDGE[k].a, b: unsafe LO_EDGE[k].b };
                w += 1;
            }
        }
        unsafe LO_NEDGE = w;
        unsafe sc_rt_spin_unlock(&mut LO_LOCK);
    }
}

// ---- POSIX bindings ---------------------------------------------------------------------------------

extern "C" "time.h" {
    @platform(!windows)
    struct timespec {
        pub tv_sec: i64,
        pub tv_nsec: isize,
    }
    @platform(macos | ios | linux | android)
    fn clock_gettime(clock: i32, ts: *mut timespec) i32;
    @platform(!windows)
    fn nanosleep(req: *const timespec, rem: *mut timespec) i32;
    @platform(macos | ios)
    const CLOCK_MONOTONIC: i32 = 6;
    @platform(linux | android)
    const CLOCK_MONOTONIC: i32 = 1;
}

// Darwin values the build's strict POSIX level hides (<time.h>, <sys/mman.h> and <unistd.h> define them
// only for _DARWIN_C_SOURCE), as the macOS SDK defines them.
@platform(macos | ios)
const CLOCK_MONOTONIC_RAW: i32 = 4;
@platform(macos | ios)
const MAP_ANON: i32 = 0x1000;
@platform(macos | ios)
const MADV_FREE_REUSABLE: i32 = 7;
@platform(macos | ios)
const MADV_FREE_REUSE: i32 = 8;
@platform(macos | ios)
const SC_NPROCESSORS_ONLN: i32 = 58;
// glibc defines MADV_DONTNEED only for _DEFAULT_SOURCE.
@platform(linux | android)
const MADV_DONTNEED: i32 = 4;

@platform(macos | ios | linux | android)
extern "C" "unistd.h" {
    @import("sysconf")
    fn c_sysconf(name: i32) isize;
    @import("write")
    fn c_write(fd: i32, buf: *const void, n: usize) isize;
    @import("close")
    fn c_close(fd: i32) i32;
    @platform(macos | ios)
    @import("_SC_PAGESIZE")
    const SC_PAGESIZE: i32 = 29;
    @platform(linux | android)
    @import("_SC_PAGESIZE")
    const SC_PAGESIZE: i32 = 30;
    @platform(linux | android)
    @import("_SC_NPROCESSORS_ONLN")
    const SC_NPROCESSORS_ONLN: i32 = 84;
}

@platform(macos | ios | linux | android)
extern "C" "sched.h" {
    fn sched_yield() i32;
}

@platform(macos | ios | linux | android)
extern "C" "errno.h" {
    const EINTR: i32 = 4;
    const ENOMEM: i32 = 12;
    const EFAULT: i32 = 14;
    const EINVAL: i32 = 22;
    @platform(macos | ios)
    const ETIMEDOUT: i32 = 60;
    @platform(linux | android)
    const ETIMEDOUT: i32 = 110;
    @platform(macos | ios)
    const EAGAIN: i32 = 35;
    @platform(linux | android)
    const EAGAIN: i32 = 11;
}

@platform(macos | ios | linux | android)
extern "C" "fcntl.h" {
    @import("open")
    fn c_open(path: *const char, flags: i32, ...) i32;
    const O_WRONLY: i32 = 1;
    @platform(macos | ios)
    const O_APPEND: i32 = 8;
    @platform(linux | android)
    const O_APPEND: i32 = 0o2000;
    @platform(macos | ios)
    const O_CREAT: i32 = 0x200;
    @platform(linux | android)
    const O_CREAT: i32 = 0o100;
}

@platform(macos | ios | linux | android)
extern "C" "sys/mman.h" {
    fn mmap(addr: *mut void, len: usize, prot: i32, flags: i32, fd: i32, off: i64) *mut void;
    fn munmap(addr: *mut void, len: usize) i32;
    fn mprotect(addr: *mut void, len: usize, prot: i32) i32;
    const PROT_NONE: i32 = 0;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_PRIVATE: i32 = 2;
    const MAP_FIXED: i32 = 0x10;
    @platform(linux | android)
    @import("MAP_ANONYMOUS")
    const MAP_ANON: i32 = 0x20;
}

// Declared by the headers only above the build's strict POSIX level, so these carry their own prototypes.
@platform(macos | ios | linux | android)
extern "C" {
    fn madvise(addr: *mut void, len: usize, advice: i32) i32;
}

@platform(macos | ios | linux | android)
extern "C" "pthread.h" {
    @platform(macos | ios)
    @layout(64, 8)
    type pthread_mutex_t;
    @platform(linux | android)
    @arch(x86_64)
    @layout(40, 8)
    type pthread_mutex_t;
    @platform(linux | android)
    @arch(aarch64)
    @layout(48, 8)
    type pthread_mutex_t;
    @layout(48, 8)
    type pthread_cond_t;
    @platform(macos | ios)
    @layout(16, 8)
    type pthread_condattr_t;
    @platform(linux | android)
    @arch(x86_64)
    @layout(4, 4)
    type pthread_condattr_t;
    @platform(linux | android)
    @arch(aarch64)
    @layout(8, 4)
    type pthread_condattr_t;
    @platform(linux | android)
    @arch(x86_64)
    @layout(56, 8)
    type pthread_attr_t;
    @platform(linux | android)
    @arch(aarch64)
    @layout(64, 8)
    type pthread_attr_t;
    @layout(sizeof(usize), sizeof(usize))
    type pthread_t;
    @platform(macos | ios)
    @layout(8, 8)
    type pthread_key_t;
    @platform(linux | android)
    @layout(4, 4)
    type pthread_key_t;

    fn pthread_mutex_init(m: *mut pthread_mutex_t, attr: *const void) i32;
    fn pthread_mutex_destroy(m: *mut pthread_mutex_t) i32;
    fn pthread_mutex_lock(m: *mut pthread_mutex_t) i32;
    fn pthread_mutex_unlock(m: *mut pthread_mutex_t) i32;
    fn pthread_cond_init(c: *mut pthread_cond_t, attr: *const pthread_condattr_t) i32;
    fn pthread_cond_destroy(c: *mut pthread_cond_t) i32;
    fn pthread_cond_wait(c: *mut pthread_cond_t, m: *mut pthread_mutex_t) i32;
    fn pthread_cond_timedwait(c: *mut pthread_cond_t, m: *mut pthread_mutex_t, deadline: *const timespec) i32;
    fn pthread_cond_signal(c: *mut pthread_cond_t) i32;
    @platform(linux | android)
    fn pthread_condattr_init(a: *mut pthread_condattr_t) i32;
    @platform(linux | android)
    fn pthread_condattr_setclock(a: *mut pthread_condattr_t, clock: i32) i32;
    @platform(linux | android)
    fn pthread_condattr_destroy(a: *mut pthread_condattr_t) i32;
    fn pthread_create(out: *mut pthread_t, attr: *const void, entry: fn(*mut void) *mut void, arg: *mut void) i32;
    fn pthread_join(t: pthread_t, ret: *mut *mut void) i32;
    fn pthread_detach(t: pthread_t) i32;
    fn pthread_self() pthread_t;
    fn pthread_key_create(key: *mut pthread_key_t, dtor: fn(*mut void)) i32;
    fn pthread_setspecific(key: pthread_key_t, value: *const void) i32;
    @platform(linux | android)
    fn pthread_attr_getstack(a: *const pthread_attr_t, addr: *mut *mut void, size: *mut usize) i32;
    @platform(linux | android)
    fn pthread_attr_destroy(a: *mut pthread_attr_t) i32;
}

// Non-portable pthread calls the build's strict POSIX level hides: their own prototypes.
@platform(macos | ios)
extern "C" {
    fn pthread_cond_timedwait_relative_np(c: *mut pthread_cond_t, m: *mut pthread_mutex_t, rel: *const timespec) i32;
}
@platform(linux | android)
extern "C" {
    fn pthread_getattr_np(t: pthread_t, a: *mut pthread_attr_t) i32;
}

// `sa_mask` of `struct sigaction`: an integer on Darwin, a struct of words on glibc.
@platform(macos | ios)
type sigset_t = u32;

@platform(macos | ios | linux | android)
extern "C" "signal.h" {
    @platform(linux | android)
    @import("sigset_t")
    struct sigset_t {
        @import("__val")
        pub val: [u64; 16],
    }
    // `sa_handler` is the header's macro over the handler union's first member.
    @platform(macos | ios)
    struct sigaction {
        @import("sa_handler")
        pub handler: fn(i32),
        pub sa_mask: sigset_t,
        pub sa_flags: i32,
    }
    @platform(linux | android)
    struct sigaction {
        @import("sa_handler")
        pub handler: fn(i32),
        pub sa_mask: sigset_t,
        pub sa_flags: i32,
        pub sa_restorer: fn(),
    }
    @import("sigaction")
    fn c_sigaction(sig: i32, act: *const sigaction, old: *mut sigaction) i32;
    fn sigemptyset(set: *mut sigset_t) i32;
    @platform(macos | ios)
    const SIGURG: i32 = 16;
    @platform(linux | android)
    const SIGURG: i32 = 23;
    @platform(macos | ios)
    const SA_RESTART: i32 = 2;
    @platform(linux | android)
    const SA_RESTART: i32 = 0x10000000;
}

// The bits of `sa_handler`, which holds SIG_DFL (0) or SIG_IGN (1) in place of a handler.
@platform(macos | ios | linux | android)
union HandlerBits {
    pub f: fn(i32),
    pub p: *mut void,
}

// ---- POSIX clock, CPUs, sleep -------------------------------------------------------------------

/// Monotonic clock in nanoseconds since an unspecified epoch.
@platform(macos | ios)
pub fn sc_rt_now_ns() u64 {
    // CLOCK_MONOTONIC on Darwin ticks in microseconds; the raw clock keeps the nanoseconds a spawn latency
    // is measured in.
    let mut ts = timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe clock_gettime(CLOCK_MONOTONIC_RAW, &mut ts);
    return (ts.tv_sec as u64).wrapping_mul(1000000000).wrapping_add(ts.tv_nsec as u64);
}
/// Monotonic clock in nanoseconds since an unspecified epoch.
@platform(linux | android)
pub fn sc_rt_now_ns() u64 {
    let mut ts = timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe clock_gettime(CLOCK_MONOTONIC, &mut ts);
    return (ts.tv_sec as u64).wrapping_mul(1000000000).wrapping_add(ts.tv_nsec as u64);
}

/// Online core count (at least 1).
@platform(macos | ios | linux | android)
pub fn sc_rt_ncpu() usize {
    let n = unsafe c_sysconf(SC_NPROCESSORS_ONLN);
    if n > 0 {
        return n as usize;
    }
    return 1;
}

/// The page size, bytes: what a stack mapping and a reclaim are measured in.
@platform(macos | ios | linux | android)
pub fn sc_rt_page_size() usize {
    return (unsafe c_sysconf(SC_PAGESIZE)) as usize;
}

/// Sleep the calling OS thread for `ns` nanoseconds; zero or negative returns at once. Only for a thread
/// that is not running a coroutine: a coroutine parks on the scheduler's timer heap instead.
@platform(macos | ios | linux | android)
pub fn sc_rt_sleep_ns(ns: i64) {
    if ns <= 0 {
        return;
    }
    let mut ts = timespec { tv_sec: ns / 1000000000, tv_nsec: (ns % 1000000000) as isize };
    let mut rem = timespec { tv_sec: 0, tv_nsec: 0 };
    // Resume the remaining time after a signal.
    while unsafe nanosleep(&ts, &mut rem) != 0 && errno::errno() == EINTR {
        ts = rem;
    }
}

/// Yield this thread to the OS scheduler: the backoff a spin loop takes so a descheduled holder can run.
@platform(macos | ios | linux | android)
pub fn sc_rt_thread_yield() {
    unsafe sched_yield();
}

// ---- Native OS futex parking (macOS os_sync_wait_on_address, Linux SYS_futex) ----------------------
// Direct kernel compare-and-wait on the 32-bit word: zero user-space locks, zero per-thread mutex/condvar
// allocations, and zero syscalls when a wake lands before the wait enters the kernel.
@platform(macos | ios)
const OS_CLOCK_MACH_ABSOLUTE_TIME: u32 = 32;

@platform(macos | ios)
extern "C" {
    fn os_sync_wait_on_address(addr: *mut void, value: u64, size: usize, flags: u32) i32;
    fn os_sync_wait_on_address_with_timeout(
        addr: *mut void,
        value: u64,
        size: usize,
        flags: u32,
        clockid: u32,
        timeout_ns: u64,
    ) i32;
    fn os_sync_wake_by_address_any(addr: *mut void, size: usize, flags: u32) i32;
    fn os_sync_wake_by_address_all(addr: *mut void, size: usize, flags: u32) i32;
}

@platform(linux | android)
extern "C" {
    fn syscall(number: isize, ...) isize;
}

@platform(linux | android)
@arch(x86_64)
const SYS_FUTEX: isize = 202;

@platform(linux | android)
@arch(aarch64)
const SYS_FUTEX: isize = 98;

@platform(linux | android)
const FUTEX_WAIT_PRIVATE: isize = 128;

@platform(linux | android)
const FUTEX_WAKE_PRIVATE: isize = 129;

@platform(macos | ios | linux | android)
static mut G_PARKED: usize = 0;

// Timed waits measure the monotonic clock, so a wall-clock step moves no timeout. Linux binds each
// condvar to CLOCK_MONOTONIC; Darwin has no such attribute and waits a relative span instead.
@platform(macos | ios)
fn cond_init_mono(c: *mut pthread_cond_t) {
    unsafe pthread_cond_init(c, null);
}
@platform(linux | android)
fn cond_init_mono(c: *mut pthread_cond_t) {
    let mut a = unsafe zeroed::<pthread_condattr_t>();
    unsafe pthread_condattr_init(&mut a);
    unsafe pthread_condattr_setclock(&mut a, CLOCK_MONOTONIC);
    unsafe pthread_cond_init(c, &a);
    unsafe pthread_condattr_destroy(&mut a);
}

// The absolute CLOCK_MONOTONIC time `rel_ns` from now.
@platform(macos | ios | linux | android)
fn mono_deadline(rel_ns: i64) timespec {
    let mut ts = timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe clock_gettime(CLOCK_MONOTONIC, &mut ts);
    let ns = ts.tv_nsec as i64 + rel_ns % 1000000000;
    ts.tv_sec += rel_ns / 1000000000 + ns / 1000000000;
    ts.tv_nsec = (ns % 1000000000) as isize;
    return ts;
}

// pthread_cond_timedwait against a CLOCK_MONOTONIC `deadline`, on a condvar from `cond_init_mono`.
@platform(macos | ios)
fn cond_wait_until(c: *mut pthread_cond_t, m: *mut pthread_mutex_t, deadline: &timespec) i32 {
    let mut now = timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe clock_gettime(CLOCK_MONOTONIC, &mut now);
    let left = (deadline.tv_sec - now.tv_sec) * 1000000000 + (deadline.tv_nsec - now.tv_nsec) as i64;
    if left <= 0 {
        return ETIMEDOUT;
    }
    let rel = timespec { tv_sec: left / 1000000000, tv_nsec: (left % 1000000000) as isize };
    return unsafe pthread_cond_timedwait_relative_np(c, m, &rel);
}
@platform(linux | android)
fn cond_wait_until(c: *mut pthread_cond_t, m: *mut pthread_mutex_t, deadline: &timespec) i32 {
    return unsafe pthread_cond_timedwait(c, m, deadline);
}

/// Park while `*word == expected` until an unpark of `word` or, for `timeout_ns >= 0`, the deadline;
/// `timeout_ns < 0` waits forever. Wakeups may be spurious: re-check the condition in a loop. The
/// unparker publishes the new state to `*word` before unparking, and an unpark reads nothing through the
/// address: the word may be in a frame the waiter has already left.
@platform(macos | ios)
pub unsafe fn sc_rt_park(word: *mut i32, expected: i32, timeout_ns: i64) {
    if atomic::load_i32(word, ACQUIRE) != expected {
        return;
    }
    let val = (expected as u32) as u64;
    let _ = atomic::add_usize(&mut G_PARKED, 1, RELAXED);
    if timeout_ns < 0 {
        loop {
            let rc = os_sync_wait_on_address(word, val, 4, 0);
            if rc >= 0 {
                break;
            }
            let e = errno::errno();
            if e != EINTR && e != EFAULT {
                break;
            }
            if atomic::load_i32(word, ACQUIRE) != expected {
                break;
            }
        }
    } else if timeout_ns > 0 {
        let deadline = sc_rt_now_ns() + timeout_ns as u64;
        loop {
            let now = sc_rt_now_ns();
            if now >= deadline {
                break;
            }
            let rc = os_sync_wait_on_address_with_timeout(word, val, 4, 0, OS_CLOCK_MACH_ABSOLUTE_TIME, deadline - now);
            if rc >= 0 {
                break;
            }
            let e = errno::errno();
            if e == ETIMEDOUT {
                if sc_rt_now_ns() >= deadline {
                    break;
                }
            } else if e != EINTR && e != EFAULT {
                break;
            }
            if atomic::load_i32(word, ACQUIRE) != expected {
                break;
            }
        }
    }
    let _ = atomic::sub_usize(&mut G_PARKED, 1, RELAXED);
}

/// Park while `*word == expected` until an unpark of `word` or, for `timeout_ns >= 0`, the deadline;
/// `timeout_ns < 0` waits forever. Wakeups may be spurious: re-check the condition in a loop.
@platform(linux | android)
pub unsafe fn sc_rt_park(word: *mut i32, expected: i32, timeout_ns: i64) {
    if atomic::load_i32(word, ACQUIRE) != expected {
        return;
    }
    let _ = atomic::add_usize(&mut G_PARKED, 1, RELAXED);
    if timeout_ns < 0 {
        loop {
            let rc = syscall(SYS_FUTEX, word, FUTEX_WAIT_PRIVATE, expected as isize, null, null, 0);
            if rc == 0 || errno::errno() != EINTR {
                break;
            }
            if atomic::load_i32(word, ACQUIRE) != expected {
                break;
            }
        }
    } else if timeout_ns > 0 {
        let deadline = sc_rt_now_ns() + timeout_ns as u64;
        loop {
            let now = sc_rt_now_ns();
            if now >= deadline {
                break;
            }
            let rem = (deadline - now) as i64;
            let ts = timespec { tv_sec: rem / 1000000000, tv_nsec: (rem % 1000000000) as isize };
            let rc = syscall(SYS_FUTEX, word, FUTEX_WAIT_PRIVATE, expected as isize, &ts, null, 0);
            if rc == 0 {
                break;
            }
            let e = errno::errno();
            if e == ETIMEDOUT {
                if sc_rt_now_ns() >= deadline {
                    break;
                }
            } else if e != EINTR {
                break;
            }
            if atomic::load_i32(word, ACQUIRE) != expected {
                break;
            }
        }
    }
    let _ = atomic::sub_usize(&mut G_PARKED, 1, RELAXED);
}

/// Wake one thread parked on `word`.
@platform(macos | ios)
pub unsafe fn sc_rt_unpark_one(word: *mut i32) {
    let _ = os_sync_wake_by_address_any(word, 4, 0);
}

/// Wake one thread parked on `word`.
@platform(linux | android)
pub unsafe fn sc_rt_unpark_one(word: *mut i32) {
    let _ = syscall(SYS_FUTEX, word, FUTEX_WAKE_PRIVATE, 1 as isize, null, null, 0);
}

/// Wake every thread parked on `word`.
@platform(macos | ios)
pub unsafe fn sc_rt_unpark_all(word: *mut i32) {
    let _ = os_sync_wake_by_address_all(word, 4, 0);
}

/// Wake every thread parked on `word`.
@platform(linux | android)
pub unsafe fn sc_rt_unpark_all(word: *mut i32) {
    let _ = syscall(SYS_FUTEX, word, FUTEX_WAKE_PRIVATE, 2147483647 as isize, null, null, 0);
}

/// Threads parked in the kernel wait: for a test that must wait until its threads are asleep.
/// Zero on a backend that keeps no records (Windows, wasm).
@platform(macos | ios | linux | android)
pub fn sc_rt_parked() usize {
    return unsafe atomic::load_usize(&mut G_PARKED, RELAXED);
}

// ---- POSIX stacks -------------------------------------------------------------------------------

/// A guard-paged stack: an inaccessible page sits just below the returned usable low end, so an overflow
/// faults instead of corrupting memory. Returns the usable low end (the stack grows down from low+size),
/// or null: a `size` that is zero, not a whole number of pages or too large to add a guard page to is
/// rejected before anything is mapped, and a mapping whose guard cannot be installed is unmapped again.
/// Free with the same `size`. The whole stack is mapped; pages fault in as it is used.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_stack_alloc(size: usize) *mut void {
    let pg = sc_rt_page_size();
    if size == 0 || size % pg != 0 || size > usize::MAX - pg {
        return null;
    }
    if fail_hit(FAIL_STACK_MAP) {
        return null;
    }
    let total = size + pg;
    let m = mmap(null, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if m as usize == usize::MAX {
        return null; // MAP_FAILED
    }
    // A stack without its guard page is not handed out: an overflow on it would corrupt whatever the
    // kernel mapped below instead of faulting.
    if fail_hit(FAIL_STACK_GUARD) || mprotect(m, pg, PROT_NONE) != 0 {
        if munmap(m, total) != 0 {
            die("cannot release a task stack");
        }
        return null;
    }
    stack_note(total, true);
    return m as *mut u8 + pg;
}

/// Release a stack from `sc_rt_stack_alloc` (`usable` and `size` as returned). A release the OS refuses
/// is fatal: the runtime cannot account for a mapping it no longer owns.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_stack_free(usable: *mut void, size: usize) {
    let pg = sc_rt_page_size();
    if fail_hit(FAIL_STACK_RELEASE) || munmap(usable as *mut u8 - pg, size + pg) != 0 {
        die("cannot release a task stack");
    }
    stack_note(size + pg, false);
}

/// Give the pages of an IDLE cached stack back to the OS, keeping the mapping and its guard; the next use
/// faults zero pages back in. 0 on success. Never for a live stack.
@platform(macos | ios)
pub unsafe fn sc_rt_stack_reclaim(usable: *mut void, size: usize) i32 {
    // MADV_FREE_REUSABLE lowers the resident count at once; plain MADV_FREE only marks the pages for
    // reclaim under pressure and leaves them counted until then.
    return madvise(usable, size, MADV_FREE_REUSABLE);
}
/// Give the pages of an IDLE cached stack back to the OS, keeping the mapping and its guard; the next use
/// faults zero pages back in. 0 on success. Never for a live stack.
@platform(linux | android)
pub unsafe fn sc_rt_stack_reclaim(usable: *mut void, size: usize) i32 {
    return madvise(usable, size, MADV_DONTNEED);
}

/// The pages of a reclaimed stack are about to be used again: macOS counts MADV_FREE_REUSABLE pages out of
/// the footprint until told otherwise. The call cannot fail on a mapping this process owns.
@platform(macos | ios)
pub unsafe fn sc_rt_stack_reuse(usable: *mut void, size: usize) {
    madvise(usable, size, MADV_FREE_REUSE);
}
/// The pages of a reclaimed stack are about to be used again: a touch is all this platform needs.
@platform(linux | android)
pub unsafe fn sc_rt_stack_reuse(_usable: *mut void, _size: usize) {}

/// Record the usable task stack size the overflow report quotes.
@platform(!wasm)
pub unsafe fn sc_rt_stack_note_size(bytes: usize) {
    rt_stack_task_size(bytes);
}

/// Reserve `len` bytes of address space, a whole number of pages, with no access and no memory behind
/// them: a region of std::alloc::stack. Null when the system refuses.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_region_reserve(len: usize) *mut void {
    let m = mmap(null, len, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if m as usize == usize::MAX {
        return null; // MAP_FAILED
    }
    return m;
}

/// Back the pages `[p, p + len)` of a reservation with zero-filled memory that can be read and written.
/// False when the system refuses.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_region_commit(p: *mut void, len: usize) bool {
    return mprotect(p, len, PROT_READ | PROT_WRITE) == 0;
}

/// Give the committed pages `[p, p + len)` of a reservation back to the system: their memory is freed and
/// they are reserved again, as `sc_rt_region_reserve` left them. A refusal is fatal.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_region_decommit(p: *mut void, len: usize) {
    if mmap(p, len, PROT_NONE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0) != p {
        die("cannot give back the pages of a Stack region");
    }
}

/// Release the reservation `[p, p + len)`. A release the OS refuses is fatal.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_region_release(p: *mut void, len: usize) {
    if munmap(p, len) != 0 {
        die("cannot release a Stack region");
    }
}

// The key whose destructor releases a thread's region when the thread exits, created by the first thread
// that makes one.
@platform(macos | ios | linux | android)
static mut STK_KEY: pthread_key_t = unsafe zeroed::<pthread_key_t>();
@platform(macos | ios | linux | android)
static mut STK_KEY_STATE: i32 = 0; // 0 not created, 1 being created, 2 created

@platform(macos | ios | linux | android)
fn stk_release_at_exit(r: *mut void) {
    let st = (unsafe &mut STK_KEY_STATE) as *mut i32;
    if unsafe atomic::load_i32(st, ACQUIRE) != 2 {
        if unsafe atomic::cas_i32(st, 0, 1, false, ACQUIRE, RELAXED) {
            if unsafe pthread_key_create(&mut STK_KEY, stk_exit) != 0 {
                die("cannot create the thread key of Stack regions");
            }
            unsafe atomic::store_i32(st, 2, RELEASE);
        }
        while unsafe atomic::load_i32(st, ACQUIRE) != 2 {
            sc_rt_thread_yield();
        }
    }
    if unsafe pthread_setspecific(STK_KEY, r) != 0 {
        die("cannot record a thread's Stack region");
    }
}

// ---- POSIX stack-overflow reporting ---------------------------------------------------------------
// The handler is the program's own (std/rt/base.spc, armed for the main thread before main); each thread the
// runtime starts arms itself here. Each thread's signal stack is released when the thread exits, through
// a thread-specific key: a pool that restarts starts new threads, and each would otherwise keep a mapping.
@platform(macos | ios | linux | android)
static mut SIGSTK_KEY: pthread_key_t = unsafe zeroed::<pthread_key_t>();
@platform(macos | ios | linux | android)
static mut SIGSTK_STATE: i32 = 0; // 0 not created, 1 being created, 2 settled
@platform(macos | ios | linux | android)
static mut SIGSTK_KEYED: bool = false;

@platform(macos | ios | linux | android)
fn sigstk_drop(m: *mut void) {
    unsafe rt_stack_disarm(m);
}

// Create the key once; every caller returns whether it exists.
@platform(macos | ios | linux | android)
fn sigstk_keyed() bool {
    let st = (unsafe &mut SIGSTK_STATE) as *mut i32;
    if unsafe atomic::load_i32(st, ACQUIRE) == 0 && unsafe atomic::cas_i32(st, 0, 1, false, ACQUIRE, RELAXED) {
        unsafe SIGSTK_KEYED = unsafe pthread_key_create(&mut SIGSTK_KEY, sigstk_drop) == 0;
        unsafe atomic::store_i32(st, 2, RELEASE);
    }
    while unsafe atomic::load_i32(st, ACQUIRE) != 2 {
        sc_rt_thread_yield();
    }
    return unsafe SIGSTK_KEYED;
}

/// Arm this thread to report a stack overflow, its own stack's or a coroutine's, instead of dying on a bare
/// fault: every thread the runtime starts calls it first. It gives the thread a signal stack of its own (the
/// thread's exit releases it) and records its stack bounds. No-op on wasm.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_stack_guard_install() {
    // Without the key the signal stack cannot be released at thread exit, so the thread does without.
    if !sigstk_keyed() {
        return;
    }
    let (lo, hi) = own_stack_bounds();
    let m = rt_stack_arm(lo, hi);
    if m != null && pthread_setspecific(SIGSTK_KEY, m) != 0 {
        rt_stack_disarm(m);
    }
}

// The bounds of this thread's stack, so a fault at its guard reads as an overflow wherever the stack
// pointer is; (0, 0) when unknown. The program's runtime reads them itself on macOS.
@platform(macos | ios)
const fn own_stack_bounds() (usize, usize) {
    return (0, 0);
}
@platform(linux | android)
fn own_stack_bounds() (usize, usize) {
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    let mut at = unsafe zeroed::<pthread_attr_t>();
    if unsafe pthread_getattr_np(pthread_self(), &mut at) == 0 {
        let mut addr: *mut void = null;
        let mut size: usize = 0;
        if unsafe pthread_attr_getstack(&at, &mut addr, &mut size) == 0 {
            lo = addr as usize;
            hi = lo.wrapping_add(size);
        }
        unsafe pthread_attr_destroy(&mut at);
    }
    return (lo, hi);
}

// Block-count per-thread buffer hooks (defined in `std::rt::base`, no-ops outside `-fblock-counts`).
extern "C" {
    fn __sc_bc_has_hooks() i32;
    fn __sc_bc_on_thread_enter();
    fn __sc_bc_on_thread_exit();
}

@platform(!wasm)
struct ThreadStart {
    pub entry: fn(*mut void) *mut void,
    pub arg: *mut void,
}

// ---- POSIX threads and locks ----------------------------------------------------------------------

@platform(macos | ios | linux | android)
fn posix_thread_tramp(p: *mut void) *mut void {
    let t = unsafe *(p as *mut ThreadStart);
    unsafe stdlib::free(p);
    unsafe __sc_bc_on_thread_enter();
    let r = t.entry(t.arg);
    unsafe __sc_bc_on_thread_exit();
    return r;
}

/// Start an OS thread running `entry(arg)`: 0 on success with `*out` the handle `sc_rt_thread_join`
/// consumes (a handle never joined or detached leaks the thread's bookkeeping), else an errno value.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_thread_create(out: *mut *mut void, entry: fn(*mut void) *mut void, arg: *mut void) i32
    requires pre_of(entry, arg)
    ensures |r| r != 0 ==> pre_of(entry, arg)
    panics if true
{
    // A heap `pthread_t` rather than a cast: `pthread_t` is opaque and need not fit a pointer.
    let h = rt_alloc(sizeof(pthread_t), false);
    if h == null {
        return ENOMEM;
    }
    let mut rc = EAGAIN;
    if !fail_hit(FAIL_THREAD_CREATE) {
        if __sc_bc_has_hooks() != 0 {
            let t = rt_alloc(sizeof(ThreadStart), false) as *mut ThreadStart;
            if t == null {
                stdlib::free(h);
                return ENOMEM;
            }
            *t = ThreadStart { entry: entry, arg: arg };
            rc = pthread_create(h as *mut pthread_t, null, posix_thread_tramp, t);
            if rc != 0 {
                stdlib::free(t);
            }
        } else {
            rc = pthread_create(h as *mut pthread_t, null, entry, arg);
        }
    }
    if rc != 0 {
        stdlib::free(h);
        return rc;
    }
    *out = h;
    return 0;
}

/// Wait for a thread from `sc_rt_thread_create`; 0 on success, which releases the handle. A failed join
/// keeps it: the thread may still be running, and the caller aborts.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_thread_join(handle: *mut void) i32 {
    if handle == null || fail_hit(FAIL_THREAD_JOIN) {
        return EINVAL;
    }
    let mut ret: *mut void = null;
    let rc = pthread_join(*(handle as *mut pthread_t), &mut ret);
    if rc == 0 {
        stdlib::free(handle);
    }
    return rc;
}

/// Give up the right to join: the thread runs on and the OS releases it at exit; the handle is consumed
/// either way. 0 on success; nonzero means the handle named no joinable thread, a programmer error the
/// caller treats as fatal.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_thread_detach(handle: *mut void) i32 {
    if handle == null {
        return EINVAL;
    }
    let mut rc = EINVAL;
    if !fail_hit(FAIL_THREAD_DETACH) {
        rc = pthread_detach(*(handle as *mut pthread_t));
    }
    stdlib::free(handle);
    return rc;
}

/// A NON-recursive mutex, released by the thread that took it; null when allocation fails.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_mutex_new() *mut void {
    let m = rt_alloc(sizeof(pthread_mutex_t), false);
    if m != null {
        pthread_mutex_init(m as *mut pthread_mutex_t, null);
    }
    return m;
}

/// Destroy a mutex from `sc_rt_mutex_new` (null is ignored).
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_mutex_free(m: *mut void) {
    if m != null {
        pthread_mutex_destroy(m as *mut pthread_mutex_t);
        stdlib::free(m);
    }
}

/// Block until the mutex is held.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_mutex_lock(m: *mut void) {
    pthread_mutex_lock(m as *mut pthread_mutex_t);
}

/// Release a mutex the caller holds.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_mutex_unlock(m: *mut void) {
    pthread_mutex_unlock(m as *mut pthread_mutex_t);
}

/// A condition variable paired with a held `sc_rt_mutex_*`; null when allocation fails.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_cond_new() *mut void {
    let c = rt_alloc(sizeof(pthread_cond_t), false);
    if c != null {
        cond_init_mono(c as *mut pthread_cond_t);
    }
    return c;
}

/// Destroy a condition variable from `sc_rt_cond_new` (null is ignored).
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_cond_free(c: *mut void) {
    if c != null {
        pthread_cond_destroy(c as *mut pthread_cond_t);
        stdlib::free(c);
    }
}

/// Release `m`, sleep until signaled, reacquire `m`; spurious wakeups are possible.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_cond_wait(c: *mut void, m: *mut void) {
    pthread_cond_wait(c as *mut pthread_cond_t, m as *mut pthread_mutex_t);
}

/// Like `sc_rt_cond_wait`, but also returns once `rel_ns` nanoseconds have passed (negative waits forever);
/// nonzero exactly when the deadline woke it.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_cond_timedwait_ns(c: *mut void, m: *mut void, rel_ns: i64) i32 {
    let cv = c as *mut pthread_cond_t;
    let mx = m as *mut pthread_mutex_t;
    if rel_ns < 0 {
        return pthread_cond_wait(cv, mx);
    }
    let ts = mono_deadline(rel_ns);
    return cond_wait_until(cv, mx, &ts);
}

/// Wake one waiter.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_cond_signal(c: *mut void) {
    pthread_cond_signal(c as *mut pthread_cond_t);
}

// ---- POSIX test-timeout diagnostics ---------------------------------------------------------------
// In a test's process tree (SC_TEST_DIAG names the test's capture file) the runner asks each process for
// its state with SIGURG: the program's runtime appends its threads' stacks to that file, and a library
// adds its own state after them with `sc_rt_diag_chain` (std's reactor does), through `sc_rt_diag_write`.
// Any other process keeps SIGURG as it was. The dumps run in the handler, so they read with relaxed loads
// and only write.
@platform(macos | ios | linux | android)
const DIAG_MAX: usize = 4;
@platform(macos | ios | linux | android)
const DIAG_PATH_MAX: usize = 1024;

@platform(macos | ios | linux | android)
static mut DIAG_FNS: [Option<fn()>; 4] = [Option::<fn()>::None; 4];
@platform(macos | ios | linux | android)
static mut DIAG_N: usize = 0;
@platform(macos | ios | linux | android)
static mut DIAG_LOCK: i32 = 0;
@platform(macos | ios | linux | android)
static mut DIAG_PATH: [u8; 1024] = [0u8; 1024];
@platform(macos | ios | linux | android)
static mut DIAG_FD: i32 = -1;
// Storage for the action SIGURG had before: the runtime's own dump, run first.
@platform(macos | ios | linux | android)
static mut DIAG_PREV: sigaction = unsafe zeroed::<sigaction>();

@platform(macos | ios | linux | android)
fn diag_run(sig: i32) {
    // The runtime's own dump first: the process header and every thread's stack. SIG_DFL is 0, SIG_IGN 1.
    let prev = HandlerBits { f: unsafe DIAG_PREV.handler };
    if prev.p as usize > 1 {
        prev.f(sig);
    }
    unsafe DIAG_FD = unsafe c_open(((&DIAG_PATH[0]) as *const u8) as *const char, O_WRONLY | O_APPEND | O_CREAT, 0o644);
    if unsafe DIAG_FD < 0 {
        return;
    }
    let n = unsafe atomic::load_usize(&mut DIAG_N, ACQUIRE);
    for i in 0..n {
        switch unsafe DIAG_FNS[i] {
            Some(f) => f(),
            None => {},
        }
    }
    unsafe c_close(DIAG_FD);
    unsafe DIAG_FD = -1;
}

/// Test-timeout diagnostics: in a test's process tree, run `dump` when the runner asks for the state after
/// a timeout, after the runtime's stack dump (it runs in a signal handler: relaxed loads,
/// `sc_rt_diag_write` only); a no-op elsewhere.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_diag_chain(dump: fn()) {
    let on = c_getenv("SC_TEST_DIAG".ptr() as *const char);
    if on == null {
        return;
    }
    let mut len: usize = 0;
    while on[len] as u8 != 0 {
        len += 1;
        if len >= DIAG_PATH_MAX {
            return;
        }
    }
    if len == 0 {
        return;
    }
    let lock = (&mut DIAG_LOCK) as *mut i32;
    while atomic::swap_i32(lock, 1, ACQUIRE) != 0 {
        sc_rt_cpu_relax();
    }
    let n = DIAG_N;
    let mut known = false;
    for i in 0..n {
        switch DIAG_FNS[i] {
            Some(f) => {
                known = known || f == dump;
            },
            None => {},
        }
    }
    if !known && n < DIAG_MAX {
        DIAG_FNS[n] = Some(dump);
        atomic::store_usize(&mut DIAG_N, n + 1, RELEASE);
        if n == 0 {
            for i in 0..len + 1 {
                DIAG_PATH[i] = on[i] as u8;
            }
            let mut sa = zeroed::<sigaction>();
            sigemptyset(&mut sa.sa_mask);
            sa.sa_flags = SA_RESTART;
            sa.handler = diag_run;
            c_sigaction(SIGURG, &sa, &mut DIAG_PREV);
        }
    }
    atomic::store_i32(lock, 0, RELEASE);
}

/// Write `n` bytes to the test's capture file, from a `sc_rt_diag_chain` dump.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_diag_write(p: *const u8, n: usize) {
    if DIAG_FD < 0 {
        return;
    }
    c_write(DIAG_FD, p, n);
}

// ---- Windows bindings -------------------------------------------------------------------------------

@platform(windows)
extern "C" "windows.h" {
    // A union whose other members (two halves) lie inside `QuadPart`.
    @import("LARGE_INTEGER")
    union LARGE_INTEGER {
        @import("QuadPart")
        pub quad: i64,
    }
    // The first member is an anonymous union named through its `dwOemId`.
    @import("SYSTEM_INFO")
    struct SYSTEM_INFO {
        @import("dwOemId")
        pub oem_id: u32,
        @import("dwPageSize")
        pub page_size: u32,
        @import("lpMinimumApplicationAddress")
        pub min_addr: *mut void,
        @import("lpMaximumApplicationAddress")
        pub max_addr: *mut void,
        @import("dwActiveProcessorMask")
        pub active_mask: usize,
        @import("dwNumberOfProcessors")
        pub ncpu: u32,
        @import("dwProcessorType")
        pub cpu_type: u32,
        @import("dwAllocationGranularity")
        pub granularity: u32,
        @import("wProcessorLevel")
        pub cpu_level: u16,
        @import("wProcessorRevision")
        pub cpu_revision: u16,
    }
    @import("SRWLOCK")
    struct SRWLOCK {
        @import("Ptr")
        pub ptr: *mut void,
    }
    @import("CONDITION_VARIABLE")
    struct CONDITION_VARIABLE {
        @import("Ptr")
        pub ptr: *mut void,
    }
    @import("EXCEPTION_RECORD")
    struct EXCEPTION_RECORD {
        @import("ExceptionCode")
        pub code: u32,
        @import("ExceptionFlags")
        pub flags: u32,
        @import("ExceptionRecord")
        pub chained: *mut EXCEPTION_RECORD,
        @import("ExceptionAddress")
        pub address: *mut void,
        @import("NumberParameters")
        pub nparams: u32,
        @import("ExceptionInformation")
        pub info: [usize; 15],
    }
    @import("EXCEPTION_POINTERS")
    struct EXCEPTION_POINTERS {
        @import("ExceptionRecord")
        pub record: *mut EXCEPTION_RECORD,
        @import("ContextRecord")
        pub context: *mut void,
    }
    @layout(8, 8)
    type PVECTORED_EXCEPTION_HANDLER;

    fn QueryPerformanceFrequency(f: *mut LARGE_INTEGER) i32;
    fn QueryPerformanceCounter(c: *mut LARGE_INTEGER) i32;
    fn GetSystemInfo(si: *mut SYSTEM_INFO);
    fn Sleep(ms: u32);
    fn SwitchToThread() i32;
    fn WaitOnAddress(addr: *mut void, cmp: *mut void, size: usize, ms: u32) i32;
    fn WakeByAddressSingle(addr: *mut void);
    fn WakeByAddressAll(addr: *mut void);
    fn VirtualAlloc(addr: *mut void, size: usize, kind: u32, protect: u32) *mut void;
    fn VirtualFree(addr: *mut void, size: usize, kind: u32) i32;
    fn FlsAlloc(callback: fn(*mut void)) u32;
    fn FlsSetValue(index: u32, value: *mut void) i32;
    fn AddVectoredExceptionHandler(first: u32, handler: PVECTORED_EXCEPTION_HANDLER) *mut void;
    fn WaitForSingleObject(h: *mut void, ms: u32) u32;
    fn CloseHandle(h: *mut void) i32;
    fn InitializeSRWLock(l: *mut SRWLOCK);
    fn AcquireSRWLockExclusive(l: *mut SRWLOCK);
    fn ReleaseSRWLockExclusive(l: *mut SRWLOCK);
    fn InitializeConditionVariable(c: *mut CONDITION_VARIABLE);
    fn SleepConditionVariableSRW(c: *mut CONDITION_VARIABLE, l: *mut SRWLOCK, ms: u32, flags: u32) i32;
    fn WakeConditionVariable(c: *mut CONDITION_VARIABLE);
    fn GetLastError() u32;

    const INFINITE: u32 = 0xFFFFFFFF;
    const WAIT_OBJECT_0: u32 = 0;
    const ERROR_TIMEOUT: u32 = 1460;
    const MEM_COMMIT: u32 = 0x1000;
    const MEM_RESERVE: u32 = 0x2000;
    const MEM_RELEASE: u32 = 0x8000;
    const MEM_DECOMMIT: u32 = 0x4000;
    const MEM_RESET: u32 = 0x80000;
    const FLS_OUT_OF_INDEXES: u32 = 0xFFFFFFFF;
    const PAGE_NOACCESS: u32 = 1;
    const PAGE_READWRITE: u32 = 4;
    const PAGE_GUARD: u32 = 0x100;
    const STATUS_GUARD_PAGE_VIOLATION: u32 = 0x80000001;
    const EXCEPTION_ACCESS_VIOLATION: u32 = 0xC0000005;
    const EXCEPTION_STACK_OVERFLOW: u32 = 0xC00000FD;
    const EXCEPTION_CONTINUE_SEARCH: i32 = 0;
    const EXCEPTION_CONTINUE_EXECUTION: i32 = -1;
}

@platform(windows)
extern "C" "process.h" {
    fn _beginthreadex(
        security: *mut void,
        stack: u32,
        entry: fn(*mut void) u32,
        arg: *mut void,
        flags: u32,
        id: *mut u32,
    ) usize;
}

// A vectored exception handler as AddVectoredExceptionHandler takes it. Its C result type is `LONG`, a C
// `long`, which has no Super-C spelling of its own (`i32` is C `int`): the two are one ABI type on Windows,
// so the function's address passes through this union.
@platform(windows)
@arch(x86_64)
union VehBits {
    pub f: fn(*mut EXCEPTION_POINTERS) i32,
    pub h: PVECTORED_EXCEPTION_HANDLER,
}

@platform(windows)
fn system_info() SYSTEM_INFO {
    let mut si = unsafe zeroed::<SYSTEM_INFO>();
    unsafe GetSystemInfo(&mut si);
    return si;
}

// ---- Windows clock, CPUs, sleep, parking ---------------------------------------------------------

// The counter frequency is fixed at boot; every thread may cache it, so the cache is a relaxed atomic.
@platform(windows)
static mut QPC_FREQ: i64 = 0;

/// Monotonic clock in nanoseconds since an unspecified epoch.
@platform(windows)
pub fn sc_rt_now_ns() u64 {
    let mut f = unsafe atomic::load_i64(&mut QPC_FREQ, RELAXED);
    if f == 0 {
        let mut q = LARGE_INTEGER { quad: 0 };
        unsafe QueryPerformanceFrequency(&mut q);
        f = q.quad;
        unsafe atomic::store_i64(&mut QPC_FREQ, f, RELAXED);
    }
    let mut c = LARGE_INTEGER { quad: 0 };
    unsafe QueryPerformanceCounter(&mut c);
    // Scaled in floating point: (ticks / freq) seconds to ns without overflowing.
    return (c.quad as f64 * 1e9 / f as f64) as u64;
}

/// Online core count (at least 1).
@platform(windows)
pub fn sc_rt_ncpu() usize {
    let n = system_info().ncpu;
    if n != 0 {
        return n as usize;
    }
    return 1;
}

/// The page size, bytes: what a stack mapping and a reclaim are measured in.
@platform(windows)
pub fn sc_rt_page_size() usize {
    return system_info().page_size as usize;
}

/// Sleep the calling OS thread for `ns` nanoseconds (millisecond granularity, all Sleep offers); zero or
/// negative returns at once. Only for a thread that is not running a coroutine.
@platform(windows)
pub fn sc_rt_sleep_ns(ns: i64) {
    if ns <= 0 {
        return;
    }
    // Sleep counts in scheduler ticks (15.6 ms by default) and can return up to a tick early; loop until
    // the monotonic clock reaches the deadline (same contract as `sc_rt_park` below).
    let deadline = sc_rt_now_ns() + ns as u64;
    loop {
        let now = sc_rt_now_ns();
        if now >= deadline {
            return;
        }
        let rem = deadline - now;
        let ms = (rem + 999999) / 1000000;
        let dur: u32 = if ms > 0xFFFFFFFEu64 {
            0xFFFFFFFEu32
        } else {
            ms as u32
        };
        unsafe Sleep(dur);
    }
}

/// Yield this thread to the OS scheduler: the backoff a spin loop takes so a descheduled holder can run.
@platform(windows)
pub fn sc_rt_thread_yield() {
    unsafe SwitchToThread();
}

/// Park while `*word == expected` until an unpark of `word` or, for `timeout_ns >= 0`, the deadline;
/// `timeout_ns < 0` waits forever. Wakeups may be spurious: re-check the condition in a loop.
@platform(windows)
pub unsafe fn sc_rt_park(word: *mut i32, expected: i32, timeout_ns: i64) {
    let mut cmp = expected;
    if timeout_ns < 0 {
        WaitOnAddress(word, &mut cmp, 4, INFINITE);
        return;
    }
    // WaitOnAddress counts its timeout in scheduler ticks (15.6 ms by default), so a timed wait can return
    // up to a tick EARLY, and spuriously as well: wait again for what remains until the word changes or
    // the deadline passes. The remainder rounds UP to whole milliseconds, else the last one would spin.
    let deadline = sc_rt_now_ns() + timeout_ns as u64;
    loop {
        if atomic::load_i32(word, ACQUIRE) != expected {
            return;
        }
        let now = sc_rt_now_ns();
        if now >= deadline {
            return;
        }
        let ms64 = (deadline - now + 999999) / 1000000;
        let ms: u32 = if ms64 > 0xFFFFFFFEu64 {
            0xFFFFFFFEu32
        } else {
            ms64 as u32
        };
        WaitOnAddress(word, &mut cmp, 4, ms);
    }
}

/// Wake one thread parked on `word`.
@platform(windows)
pub unsafe fn sc_rt_unpark_one(word: *mut i32) {
    WakeByAddressSingle(word);
}

/// Wake every thread parked on `word`.
@platform(windows)
pub unsafe fn sc_rt_unpark_all(word: *mut i32) {
    WakeByAddressAll(word);
}

/// Threads parked with a record an unpark finds: zero, as this backend keeps no records.
@platform(windows | wasm)
pub fn sc_rt_parked() usize {
    return 0;
}

// ---- Windows stacks -------------------------------------------------------------------------------
// How much of a coroutine stack is committed up front. Windows charges commit against RAM + pagefile the
// moment it is asked for, touched or not, so committing 256 KiB per task would charge 2.5 GB for ten
// thousand mostly shallow tasks. This is above a typical task's high-water mark (about 16 KiB measured),
// so the growth path is reached only by deep ones.
@platform(windows)
const STK_INIT: usize = 32768;
// The bottom of a coroutine stack the overflow report runs in (TEB GuaranteedStackBytes, what
// SetThreadStackGuarantee sets for a thread): the kernel raises STATUS_STACK_OVERFLOW while this much is
// left. Without it the exception record alone, with its AVX-512 register state, fills the last page.
@platform(windows)
const STK_GUARANTEE: usize = 16384;
// The TEB fields the stack machinery lives in, read through gs: DeallocationStack is past the end of the
// NT_TIB the headers declare.
@platform(windows)
const TEB_STACK_BASE: usize = 0x08;
@platform(windows)
const TEB_STACK_LIMIT: usize = 0x10;
@platform(windows)
const TEB_DEALLOC: usize = 0x1478;

// The gs segment's words (`lir::ir::SYS_GSLOAD`, `SYS_GSSTORE`).
@platform(windows)
@arch(x86_64)
extern "C" {
    fn sc_sys_gs_load(off: usize) usize;
    fn sc_sys_gs_store(off: usize, v: usize);
}

@platform(windows)
@arch(x86_64)
fn teb_read(off: usize) usize {
    return unsafe sc_sys_gs_load(off);
}

@platform(windows)
@arch(x86_64)
fn teb_write(off: usize, v: usize) {
    unsafe sc_sys_gs_store(off, v);
}

// Where a stack's committed region starts, given its usable low end and size.
@platform(windows)
fn stk_initial_limit(base: usize, size: usize, pg: usize) usize {
    let mut init = STK_INIT;
    if size < init {
        init = size;
    }
    return base + size - init & ~(pg - 1);
}

/// A guard-paged stack: the low page is reserved and never committed, so an overflow faults instead of
/// walking into whatever is below. Returns the usable low end, or null (a `size` that is zero, not a whole
/// number of pages or too large for a guard page is rejected before any reservation). Only the top 32 KiB
/// is committed; the rest commits on demand as the task grows into it. Free with the same `size`.
@platform(windows)
pub unsafe fn sc_rt_stack_alloc(size: usize) *mut void {
    let pg = sc_rt_page_size();
    if size == 0 || size % pg != 0 || size > usize::MAX - pg {
        return null;
    }
    if fail_hit(FAIL_STACK_MAP) {
        return null;
    }
    let m = VirtualAlloc(null, size + pg, MEM_RESERVE, PAGE_NOACCESS) as usize;
    if m == 0 {
        return null;
    }
    let lim = stk_initial_limit(m + pg, size, pg);
    // The live part, plus one PAGE_GUARD page under it whose first touch asks for more.
    let mut ok = !fail_hit(FAIL_STACK_GUARD);
    ok = ok && VirtualAlloc(ptr::from_addr_mut::<void>(lim), m + pg + size - lim, MEM_COMMIT, PAGE_READWRITE) != null;
    if ok && lim - pg >= m + pg {
        ok = VirtualAlloc(ptr::from_addr_mut::<void>(lim - pg), pg, MEM_COMMIT, PAGE_READWRITE | PAGE_GUARD) != null;
    }
    if !ok {
        VirtualFree(ptr::from_addr_mut::<void>(m), 0, MEM_RELEASE);
        return null;
    }
    stack_note(size + pg, true);
    return ptr::from_addr_mut::<void>(m + pg);
}

/// Release a stack from `sc_rt_stack_alloc` (`usable` and `size` as returned). A release the OS refuses
/// is fatal: the runtime cannot account for a mapping it no longer owns.
@platform(windows)
pub unsafe fn sc_rt_stack_free(usable: *mut void, size: usize) {
    let pg = sc_rt_page_size();
    if fail_hit(FAIL_STACK_RELEASE) || VirtualFree(ptr::from_addr_mut::<void>(usable as usize - pg), 0, MEM_RELEASE) == 0 {
        die("cannot release a task stack");
    }
    stack_note(size + pg, false);
}

/// Give the pages of an IDLE cached stack back to the OS, keeping the reservation and its guard. 0 on
/// success. Never for a live stack.
@platform(windows)
pub unsafe fn sc_rt_stack_reclaim(usable: *mut void, size: usize) i32 {
    // MEM_RESET marks the pages discardable; a later touch may read stale or zero data, which a stack
    // about to be re-armed never relies on.
    if VirtualAlloc(usable, size, MEM_RESET, PAGE_READWRITE) != null {
        return 0;
    }
    return -1;
}

/// The pages of a reclaimed stack are about to be used again: a touch after MEM_RESET recommits a page.
@platform(windows)
pub unsafe fn sc_rt_stack_reuse(_usable: *mut void, _size: usize) {}

// The thread's OWN stack, recorded when the thread arms itself. A fault on it is the OS's business:
// ntdll grows thread stacks itself.
@platform(windows)
@thread_local
static mut THREAD_STACK_BASE: usize = 0;
// Cached at install: the handler queries nothing it can avoid. Every thread stores the same value.
@platform(windows)
static mut PAGE_SIZE: usize = 4096;
@platform(windows)
static mut VEH_ONCE: i32 = 0;

// Grow the running coroutine stack into its reservation, or report that there is nothing left to grow
// into. Touching the PAGE_GUARD page raises STATUS_GUARD_PAGE_VIOLATION once and clears the guard bit, so
// the faulting page is already usable here: commit further down and re-arm a guard below the new floor.
@platform(windows)
@arch(x86_64)
fn stack_veh(ep: *mut EXCEPTION_POINTERS) i32 {
    let rec = unsafe (*ep).record;
    let code = unsafe (*rec).code;
    if code != STATUS_GUARD_PAGE_VIOLATION && code != EXCEPTION_ACCESS_VIOLATION && code != EXCEPTION_STACK_OVERFLOW {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    let own = unsafe THREAD_STACK_BASE;
    if own == 0 || teb_read(TEB_STACK_BASE) == own {
        return EXCEPTION_CONTINUE_SEARCH; // the thread's own stack: leave it to the system
    }
    // The switch puts the coroutine's StackBase/StackLimit/DeallocationStack in the TEB, so the kernel
    // grows a coroutine stack itself as a thread stack, but never past DeallocationStack: that it reports
    // as STATUS_STACK_OVERFLOW with NO address attached, so this test comes before every test that reads
    // one. On a coroutine stack the code means one thing: the task and the process cannot go on.
    if code == EXCEPTION_STACK_OVERFLOW {
        unsafe rt_stack_overflow();
    }
    if unsafe (*rec).nparams < 2 {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    let pg = unsafe atomic::load_usize(&mut PAGE_SIZE, RELAXED);
    let addr = unsafe (*rec).info[1];
    let limit = teb_read(TEB_STACK_LIMIT);
    let dealloc = teb_read(TEB_DEALLOC);
    if addr >= limit || addr < dealloc {
        return EXCEPTION_CONTINUE_SEARCH; // not this stack's growth region
    }
    // One page above the reservation stays uncommitted, and the guarantee above it is the report's:
    // growth stops there.
    let floor = dealloc + pg + STK_GUARANTEE;
    let mut want = addr & ~(pg - 1);
    if want > pg {
        want -= pg; // a page of headroom, so the next frame does not fault at once
    }
    if want < floor {
        // Room for the report, as the kernel gives it on its own path; it reports whether or not this
        // commits.
        unsafe VirtualAlloc(
            ptr::from_addr_mut::<void>(dealloc + pg),
            limit - (dealloc + pg),
            MEM_COMMIT,
            PAGE_READWRITE,
        );
        unsafe rt_stack_overflow();
    }
    if unsafe VirtualAlloc(ptr::from_addr_mut::<void>(want), limit - want, MEM_COMMIT, PAGE_READWRITE) == null {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    if want - pg >= floor {
        unsafe VirtualAlloc(ptr::from_addr_mut::<void>(want - pg), pg, MEM_COMMIT, PAGE_READWRITE | PAGE_GUARD);
    }
    teb_write(TEB_STACK_LIMIT, want); // the switch saves this, so the growth travels with the task
    return EXCEPTION_CONTINUE_EXECUTION;
}

/// Arm this thread to report a stack overflow instead of dying on a bare fault: every thread the runtime
/// starts calls it first. It keeps a stack guarantee for the report on the thread's own stack, and
/// installs the vectored exception handler that grows and reports coroutine stacks.
@platform(windows)
@arch(aarch64)
pub unsafe fn sc_rt_stack_guard_install() {
    // A fiber's stack grows as the OS sees fit: only the report on the thread's own stack.
    rt_stack_arm(0, 0);
}

/// Arm this thread to report a stack overflow instead of dying on a bare fault: every thread the runtime
/// starts calls it first. It keeps a stack guarantee for the report on the thread's own stack, and
/// installs the vectored exception handler that grows and reports coroutine stacks.
@platform(windows)
@arch(x86_64)
pub unsafe fn sc_rt_stack_guard_install() {
    unsafe atomic::store_usize(&mut PAGE_SIZE, sc_rt_page_size(), RELAXED);
    unsafe THREAD_STACK_BASE = teb_read(TEB_STACK_BASE);
    unsafe rt_stack_arm(0, 0);
    if unsafe atomic::cas_i32(&mut VEH_ONCE, 0, 1, false, ACQ_REL, RELAXED) {
        let v = VehBits { f: stack_veh };
        unsafe AddVectoredExceptionHandler(1, v.h);
    }
}

/// Reserve `len` bytes of address space, a whole number of pages, with no access and no memory behind
/// them: a region of std::alloc::stack. Null when the system refuses.
@platform(windows)
pub unsafe fn sc_rt_region_reserve(len: usize) *mut void {
    return VirtualAlloc(null, len, MEM_RESERVE, PAGE_NOACCESS);
}

/// Back the pages `[p, p + len)` of a reservation with zero-filled memory that can be read and written.
/// False when the system refuses.
@platform(windows)
pub unsafe fn sc_rt_region_commit(p: *mut void, len: usize) bool {
    return VirtualAlloc(p, len, MEM_COMMIT, PAGE_READWRITE) != null;
}

/// Give the committed pages `[p, p + len)` of a reservation back to the system: their memory is freed and
/// they are reserved again, as `sc_rt_region_reserve` left them. A refusal is fatal.
@platform(windows)
pub unsafe fn sc_rt_region_decommit(p: *mut void, len: usize) {
    if VirtualFree(p, len, MEM_DECOMMIT) == 0 {
        die("cannot give back the pages of a Stack region");
    }
}

/// Release the reservation `[p, p + len)`. A release the OS refuses is fatal.
@platform(windows)
pub unsafe fn sc_rt_region_release(p: *mut void, _len: usize) {
    if VirtualFree(p, 0, MEM_RELEASE) == 0 {
        die("cannot release a Stack region");
    }
}

// The fiber-local slot whose callback releases a thread's region when the thread exits, allocated by the
// first thread that makes one. A coroutine never stores in it, so on a thread that runs fibers the slot of
// the thread's own fiber holds the region.
@platform(windows)
static mut STK_FLS: u32 = 0;
@platform(windows)
static mut STK_FLS_STATE: i32 = 0; // 0 not allocated, 1 being allocated, 2 allocated

@platform(windows)
fn stk_release_at_exit(r: *mut void) {
    let st = (unsafe &mut STK_FLS_STATE) as *mut i32;
    if unsafe atomic::load_i32(st, ACQUIRE) != 2 {
        if unsafe atomic::cas_i32(st, 0, 1, false, ACQUIRE, RELAXED) {
            unsafe STK_FLS = unsafe FlsAlloc(stk_exit);
            if unsafe STK_FLS == FLS_OUT_OF_INDEXES {
                die("cannot allocate the fiber-local slot of Stack regions");
            }
            unsafe atomic::store_i32(st, 2, RELEASE);
        }
        while unsafe atomic::load_i32(st, ACQUIRE) != 2 {
            sc_rt_thread_yield();
        }
    }
    if unsafe FlsSetValue(STK_FLS, r) == 0 {
        die("cannot record a thread's Stack region");
    }
}

// ---- Windows threads and locks --------------------------------------------------------------------
// `_beginthreadex` rather than CreateThread: it sets up and tears down the C runtime's per-thread state.
// The pthread-shaped entry is adapted here; the pair is heap allocated because the OS passes one argument.
@platform(windows)
fn thread_tramp(p: *mut void) u32 {
    let t = unsafe *(p as *mut ThreadStart);
    unsafe stdlib::free(p);
    unsafe __sc_bc_on_thread_enter();
    t.entry(t.arg);
    unsafe __sc_bc_on_thread_exit();
    return 0;
}

/// Start an OS thread running `entry(arg)`: 0 on success with `*out` the handle `sc_rt_thread_join`
/// consumes (a handle never joined or detached leaks the thread's bookkeeping), else nonzero.
@platform(windows)
pub unsafe fn sc_rt_thread_create(out: *mut *mut void, entry: fn(*mut void) *mut void, arg: *mut void) i32
    requires pre_of(entry, arg)
    ensures |r| r != 0 ==> pre_of(entry, arg)
    panics if true
{
    let t = rt_alloc(sizeof(ThreadStart), false) as *mut ThreadStart;
    if t == null {
        return -1;
    }
    *t = ThreadStart { entry: entry, arg: arg };
    let mut h: usize = 0;
    if !fail_hit(FAIL_THREAD_CREATE) {
        h = _beginthreadex(null, 0, thread_tramp, t, 0, null);
    }
    if h == 0 {
        stdlib::free(t);
        return -1;
    }
    *out = ptr::from_addr_mut::<void>(h);
    return 0;
}

/// Wait for a thread from `sc_rt_thread_create`; 0 on success, which releases the handle.
@platform(windows)
pub unsafe fn sc_rt_thread_join(handle: *mut void) i32 {
    if handle == null || fail_hit(FAIL_THREAD_JOIN) {
        return -1;
    }
    if WaitForSingleObject(handle, INFINITE) != WAIT_OBJECT_0 {
        return -1;
    }
    CloseHandle(handle);
    return 0;
}

/// Give up the right to join: the thread runs on and the OS releases it at exit; the handle is consumed.
/// 0 on success; nonzero means the handle named no joinable thread, a programmer error.
@platform(windows)
pub unsafe fn sc_rt_thread_detach(handle: *mut void) i32 {
    if handle == null || fail_hit(FAIL_THREAD_DETACH) {
        return -1;
    }
    if CloseHandle(handle) != 0 {
        return 0;
    }
    return -1;
}

/// A NON-recursive mutex (an SRWLOCK), released by the thread that took it; null when allocation fails.
@platform(windows)
pub unsafe fn sc_rt_mutex_new() *mut void {
    let m = rt_alloc(sizeof(SRWLOCK), false);
    if m != null {
        InitializeSRWLock(m as *mut SRWLOCK);
    }
    return m;
}

/// Destroy a mutex from `sc_rt_mutex_new`: an SRWLOCK has no destroy call.
@platform(windows)
pub unsafe fn sc_rt_mutex_free(m: *mut void) {
    stdlib::free(m);
}

/// Block until the mutex is held.
@platform(windows)
pub unsafe fn sc_rt_mutex_lock(m: *mut void) {
    AcquireSRWLockExclusive(m as *mut SRWLOCK);
}

/// Release a mutex the caller holds.
@platform(windows)
pub unsafe fn sc_rt_mutex_unlock(m: *mut void) {
    ReleaseSRWLockExclusive(m as *mut SRWLOCK);
}

/// A condition variable paired with a held `sc_rt_mutex_*`; null when allocation fails.
@platform(windows)
pub unsafe fn sc_rt_cond_new() *mut void {
    let c = rt_alloc(sizeof(CONDITION_VARIABLE), false);
    if c != null {
        InitializeConditionVariable(c as *mut CONDITION_VARIABLE);
    }
    return c;
}

/// Destroy a condition variable from `sc_rt_cond_new`: it has no destroy call.
@platform(windows)
pub unsafe fn sc_rt_cond_free(c: *mut void) {
    stdlib::free(c);
}

/// Release `m`, sleep until signaled, reacquire `m`; spurious wakeups are possible.
@platform(windows)
pub unsafe fn sc_rt_cond_wait(c: *mut void, m: *mut void) {
    SleepConditionVariableSRW(c as *mut CONDITION_VARIABLE, m as *mut SRWLOCK, INFINITE, 0);
}

/// Like `sc_rt_cond_wait`, but also returns once `rel_ns` nanoseconds have passed (negative waits forever);
/// nonzero exactly when the deadline woke it.
@platform(windows)
pub unsafe fn sc_rt_cond_timedwait_ns(c: *mut void, m: *mut void, rel_ns: i64) i32 {
    let mut ms = INFINITE;
    if rel_ns >= 0 {
        // A sub-millisecond deadline must still be a deadline, not an indefinite wait.
        let ms64 = rel_ns / 1000000;
        ms = if ms64 <= 0 {
            1
        } else if ms64 > 0xFFFFFFFEi64 {
            0xFFFFFFFEu32
        } else {
            ms64 as u32
        };
    }
    if SleepConditionVariableSRW(c as *mut CONDITION_VARIABLE, m as *mut SRWLOCK, ms, 0) != 0 {
        return 0;
    }
    if GetLastError() == ERROR_TIMEOUT {
        return 1;
    }
    return -1;
}

/// Wake one waiter.
@platform(windows)
pub unsafe fn sc_rt_cond_signal(c: *mut void) {
    WakeConditionVariable(c as *mut CONDITION_VARIABLE);
}

/// Test-timeout diagnostics: this platform has no signal to ask with, so nothing is chained.
@platform(windows | wasm)
pub unsafe fn sc_rt_diag_chain(_dump: fn()) {}

/// Write to the test's capture file from a `sc_rt_diag_chain` dump: no dump runs on this platform.
@platform(windows | wasm)
pub unsafe fn sc_rt_diag_write(_p: *const u8, _n: usize) {}

// ---- wasm ---------------------------------------------------------------------------------------
// wasm32 has ONE thread of execution and no signals, no mmap and no addressable call stack. The substrate
// is still provided in full, so the single-threaded half of `std/parallel` (Arc, atomics, an uncontended
// Mutex, a channel drained by the same thread) compiles and runs. What needs a second thread or a second
// stack fails at the call. A wait that would block is a deadlock here: nothing else runs to publish the
// word it waits on.
@platform(wasm)
extern "C" "wasi/api.h" {
    @import("__wasi_clock_time_get")
    fn wasi_clock_time_get(clock: u32, precision: u64, out: *mut u64) u16;
    @import("__WASI_CLOCKID_MONOTONIC")
    const WASI_CLOCKID_MONOTONIC: u32 = 1;
}

/// Monotonic clock in nanoseconds since an unspecified epoch.
@platform(wasm)
pub fn sc_rt_now_ns() u64 {
    let mut t: u64 = 0;
    unsafe wasi_clock_time_get(WASI_CLOCKID_MONOTONIC, 1, &mut t);
    return t;
}

@platform(wasm)
extern "C" {
    fn sc_wasm_thread_spawn(arg: *mut void) i32;
    fn sc_wasm_wait32(word: *mut i32, expected: i32, timeout_ns: i64) i32;
    fn sc_wasm_notify(word: *mut i32, count: i32) i32;
    fn sc_wasm_tls_size() usize;
    fn sc_wasm_tls_align() usize;
    fn sc_wasm_sched_yield();
}

@platform(wasm)
const WASM_THREADED: bool = (TARGET_FEATURES[0] >> 61 & 1) != 0;

@platform(wasm)
const fn wasm_threaded() bool {
    return WASM_THREADED;
}

@platform(wasm)
const WASM_EAGAIN: i32 = 6;
@platform(wasm)
const WASM_EINVAL: i32 = 28;
@platform(wasm)
const WASM_ENOMEM: i32 = 48;

@platform(wasm)
const WASM_THREAD_STACK_DEFAULT: usize = 1 * 1024 * 1024;
@platform(wasm)
static mut WASM_THREAD_STACK_BYTES: usize = WASM_THREAD_STACK_DEFAULT;

// Descriptor shared between `sc_runtime` and `wasi_thread_start` asm trampoline in `std/rt/libc_threads.spc`.
@platform(wasm)
@ordered
struct WasmThread {
    stack_top: usize, // offset 0
    tls_ptr: usize, // offset 4
    done: i32, // offset 8
    detached: i32, // offset 12
    entry: fn(*mut void) *mut void, // offset 16
    arg: *mut void, // offset 20
    next_retired: *mut WasmThread, // offset 24
}

@platform(wasm)
static mut WASM_RETIRED_LOCK: i32 = 0;
@platform(wasm)
static mut WASM_RETIRED_HEAD: *mut WasmThread = null;

@platform(wasm)
unsafe fn wasm_futex_lock(w: *mut i32) {
    if atomic::cas_i32(w, 0, 1, false, ACQUIRE, RELAXED) {
        return;
    }
    for _ in 0..32 {
        if atomic::load_i32(w, RELAXED) == 0 && atomic::cas_i32(w, 0, 1, false, ACQUIRE, RELAXED) {
            return;
        }
        sc_rt_cpu_relax();
    }
    loop {
        if atomic::load_i32(w, RELAXED) == 2 || atomic::cas_i32(w, 1, 2, false, RELAXED, RELAXED) {
            let _ = sc_wasm_wait32(w, 2, -1);
        }
        if atomic::cas_i32(w, 0, 2, false, ACQUIRE, RELAXED) {
            return;
        }
    }
}

@platform(wasm)
unsafe fn wasm_futex_unlock(w: *mut i32) {
    if atomic::swap_i32(w, 0, RELEASE) == 2 {
        let _ = sc_wasm_notify(w, 1);
    }
}

@platform(wasm)
unsafe fn wasm_reap_retired() {
    let head = ((&WASM_RETIRED_HEAD) as *const *mut WasmThread) as *const usize;
    if atomic::load_usize(head, RELAXED) == 0 {
        return;
    }
    wasm_futex_lock(&mut WASM_RETIRED_LOCK);
    let mut prev: *mut WasmThread = null;
    let mut cur = ptr::from_addr_mut::<WasmThread>(atomic::load_usize(head, RELAXED));
    while cur != null {
        let next = (*cur).next_retired;
        if atomic::load_i32(&(*cur).done, ACQUIRE) != 0 {
            if prev == null {
                atomic::store_usize(
                    ((&mut WASM_RETIRED_HEAD) as *mut *mut WasmThread) as *mut usize,
                    next as usize,
                    RELAXED,
                );
            } else {
                (*prev).next_retired = next;
            }
            stdlib::free(cur);
        } else {
            prev = cur;
        }
        cur = next;
    }
    wasm_futex_unlock(&mut WASM_RETIRED_LOCK);
}

@platform(wasm)
fn wasm_parse_ncpu(p: *const char) usize {
    if p == null {
        return 0;
    }
    let mut v: usize = 0;
    let mut i: usize = 0;
    loop {
        let c = unsafe *(p as *const u8 + i);
        if c < b'0' || c > b'9' {
            break;
        }
        v = v.wrapping_mul(10).wrapping_add(c.wrapping_sub(b'0') as usize);
        if v > 256 {
            return 256;
        }
        i = i.wrapping_add(1);
    }
    return v;
}

/// Online core count: reads `SC_NCPU`/`WASI_THREADS_NCPU` when compiled with `+atomics`, else `1`.
@platform(wasm)
pub fn sc_rt_ncpu() usize {
    if !wasm_threaded() {
        return 1;
    }
    let mut n = wasm_parse_ncpu(unsafe c_getenv("SC_NCPU".ptr() as *const char));
    if n == 0 {
        n = wasm_parse_ncpu(unsafe c_getenv("WASI_THREADS_NCPU".ptr() as *const char));
    }
    return if n == 0 {
        1usize
    } else {
        n
    };
}

/// The page size, bytes: the wasm page.
@platform(wasm)
pub fn sc_rt_page_size() usize {
    return 65536;
}

/// Sleep the calling thread for `ns` nanoseconds; zero or negative returns at once.
@platform(wasm)
pub fn sc_rt_sleep_ns(ns: i64) {
    if ns <= 0 {
        return;
    }
    let ts = timespec { tv_sec: ns / 1000000000, tv_nsec: (ns % 1000000000) as isize };
    unsafe nanosleep(&ts, null);
}

/// Yield this thread to the WASI scheduler when `+atomics` is enabled.
@platform(wasm)
pub fn sc_rt_thread_yield() {
    if wasm_threaded() {
        unsafe sc_wasm_sched_yield();
    }
}

/// Park on `word` using `memory.atomic.wait32` when `+atomics` is enabled, or sleep/return on single-threaded Wasm.
@platform(wasm)
pub unsafe fn sc_rt_park(word: *mut i32, expected: i32, timeout_ns: i64) {
    if wasm_threaded() {
        let _ = sc_wasm_wait32(word, expected, timeout_ns);
        return;
    }
    if timeout_ns > 0 {
        sc_rt_sleep_ns(timeout_ns);
    }
}

/// Wake one thread parked on `word`.
@platform(wasm)
pub unsafe fn sc_rt_unpark_one(word: *mut i32) {
    if wasm_threaded() {
        let _ = sc_wasm_notify(word, 1);
    }
}

/// Wake every thread parked on `word`.
@platform(wasm)
pub unsafe fn sc_rt_unpark_all(word: *mut i32) {
    if wasm_threaded() {
        let _ = sc_wasm_notify(word, 0x7FFFFFFF);
    }
}

/// A task stack without a guard page (wasm has no mprotect): `size` a nonzero multiple of the wasm page,
/// else null. Free with the same `size`.
@platform(wasm)
pub unsafe fn sc_rt_stack_alloc(size: usize) *mut void {
    if size == 0 || size % 65536 != 0 {
        return null;
    }
    if fail_hit(FAIL_STACK_MAP) || fail_hit(FAIL_STACK_GUARD) {
        return null;
    }
    let m = stdlib::malloc(size);
    if m != null {
        stack_note(size, true);
    }
    return m;
}

/// Release a stack from `sc_rt_stack_alloc`.
@platform(wasm)
pub unsafe fn sc_rt_stack_free(usable: *mut void, size: usize) {
    if fail_hit(FAIL_STACK_RELEASE) {
        die("cannot release a task stack");
    }
    stack_note(size, false);
    stdlib::free(usable);
}

/// Reclaim an idle stack's pages: wasm cannot, so -1.
@platform(wasm)
pub unsafe fn sc_rt_stack_reclaim(_usable: *mut void, _size: usize) i32 {
    return -1;
}

/// The pages of a reclaimed stack are about to be used again: nothing to tell.
@platform(wasm)
pub unsafe fn sc_rt_stack_reuse(_usable: *mut void, _size: usize) {}

/// Arm the stack-overflow report: the engine reports an exhausted call stack itself.
@platform(wasm)
pub unsafe fn sc_rt_stack_guard_install() {}

/// Record the desired shadow-stack size for spawned Wasm worker threads (accepted range: 256 KiB..=16 MiB).
@platform(wasm)
pub unsafe fn sc_rt_stack_note_size(bytes: usize) {
    if bytes >= 256 * 1024 && bytes <= 16 * 1024 * 1024 {
        atomic::store_usize(&mut WASM_THREAD_STACK_BYTES, bytes, RELAXED);
    }
}

/// Start a WASI thread via `wasi:thread-spawn` when compiled with `+atomics`, or abort on single-threaded Wasm.
@platform(wasm)
pub unsafe fn sc_rt_thread_create(out: *mut *mut void, entry: fn(*mut void) *mut void, arg: *mut void) i32
    requires pre_of(entry, arg)
    ensures |r| r != 0 ==> pre_of(entry, arg)
    panics if true
{
    if !wasm_threaded() {
        die("wasm has one thread; 'thread::spawn' has nothing to run the closure on");
        return -1;
    }
    if fail_hit(FAIL_THREAD_CREATE) {
        return WASM_EAGAIN;
    }
    wasm_reap_retired();
    let stack_bytes = atomic::load_usize(&WASM_THREAD_STACK_BYTES, RELAXED);
    let tsz = sc_wasm_tls_size();
    let raw_al = sc_wasm_tls_align();
    let tal = if raw_al < 16 {
        16usize
    } else {
        raw_al
    };
    let tls_alloc = if tsz == 0 {
        16usize
    } else {
        tsz
    };
    let hdr_pad = sizeof(WasmThread) + 15usize;
    if tal - 1 > usize::MAX - hdr_pad {
        return WASM_ENOMEM;
    }
    let mut total = hdr_pad + (tal - 1);
    if tls_alloc > usize::MAX - total {
        return WASM_ENOMEM;
    }
    total += tls_alloc;
    if stack_bytes > usize::MAX - total {
        return WASM_ENOMEM;
    }
    total += stack_bytes;
    let d = rt_alloc(total, false) as *mut WasmThread;
    if d == null {
        return WASM_ENOMEM;
    }
    let base = d as usize;
    let tls_ptr = base + sizeof(WasmThread) + (tal - 1) & ~(tal - 1);
    let stack_top = tls_ptr + tls_alloc + stack_bytes + 15usize & ~15usize;
    *d = WasmThread {
        stack_top: stack_top,
        tls_ptr: tls_ptr,
        done: 0,
        detached: 0,
        entry: entry,
        arg: arg,
        next_retired: null,
    };
    let tid = sc_wasm_thread_spawn(d);
    if tid < 0 {
        stdlib::free(d);
        return WASM_EAGAIN;
    }
    *out = d;
    return 0;
}

/// Join a WASI thread by waiting on its completion word, then releasing its descriptor, stack, and TLS block.
@platform(wasm)
pub unsafe fn sc_rt_thread_join(handle: *mut void) i32 {
    if !wasm_threaded() || handle == null {
        return -1;
    }
    if fail_hit(FAIL_THREAD_JOIN) {
        return WASM_EINVAL;
    }
    let d = handle as *mut WasmThread;
    while atomic::load_i32(&(*d).done, ACQUIRE) == 0 {
        let _ = sc_wasm_wait32(&mut (*d).done, 0, -1);
    }
    stdlib::free(d);
    wasm_reap_retired();
    return 0;
}

/// Detach a WASI thread: frees immediately if already finished, else queues for later reaping.
@platform(wasm)
pub unsafe fn sc_rt_thread_detach(handle: *mut void) i32 {
    if !wasm_threaded() || handle == null {
        return -1;
    }
    if fail_hit(FAIL_THREAD_DETACH) {
        return WASM_EINVAL;
    }
    let d = handle as *mut WasmThread;
    atomic::store_i32(&mut (*d).detached, 1, RELEASE);
    if atomic::load_i32(&(*d).done, ACQUIRE) != 0 {
        stdlib::free(d);
        return 0;
    }
    wasm_futex_lock(&mut WASM_RETIRED_LOCK);
    let head_mut = ((&mut WASM_RETIRED_HEAD) as *mut *mut WasmThread) as *mut usize;
    (*d).next_retired = ptr::from_addr_mut::<WasmThread>(atomic::load_usize(head_mut, RELAXED));
    atomic::store_usize(head_mut, d as usize, RELAXED);
    wasm_futex_unlock(&mut WASM_RETIRED_LOCK);
    return 0;
}

/// A mutex on wasm: futex-backed when compiled with `+atomics`, or a single-thread held flag otherwise.
@platform(wasm)
pub unsafe fn sc_rt_mutex_new() *mut void {
    return rt_alloc(4, true);
}

/// Destroy a mutex from `sc_rt_mutex_new`.
@platform(wasm)
pub unsafe fn sc_rt_mutex_free(m: *mut void) {
    stdlib::free(m);
}

/// Take the mutex.
@platform(wasm)
pub unsafe fn sc_rt_mutex_lock(m: *mut void) {
    if wasm_threaded() {
        wasm_futex_lock(m as *mut i32);
        return;
    }
    let held = m as *mut i32;
    if *held != 0 {
        die("deadlock: mutex locked twice on wasm's single thread");
    }
    *held = 1;
}

/// Release the mutex.
@platform(wasm)
pub unsafe fn sc_rt_mutex_unlock(m: *mut void) {
    if wasm_threaded() {
        wasm_futex_unlock(m as *mut i32);
        return;
    }
    *(m as *mut i32) = 0;
}

/// A condition variable on wasm: futex sequence word when `+atomics` is enabled; null when allocation fails.
@platform(wasm)
pub unsafe fn sc_rt_cond_new() *mut void {
    return rt_alloc(4, true);
}

/// Destroy a condition variable from `sc_rt_cond_new`.
@platform(wasm)
pub unsafe fn sc_rt_cond_free(c: *mut void) {
    stdlib::free(c);
}

/// Wait for a signal while releasing `m`.
@platform(wasm)
pub unsafe fn sc_rt_cond_wait(c: *mut void, m: *mut void) {
    if !wasm_threaded() {
        die("deadlock: condition wait on wasm's single thread");
        return;
    }
    let seq = c as *mut i32;
    let s = atomic::load_i32(seq, ACQUIRE);
    sc_rt_mutex_unlock(m);
    let _ = sc_wasm_wait32(seq, s, -1);
    sc_rt_mutex_lock(m);
}

/// Wait up to `rel_ns` nanoseconds with `m` released; returns 1 on timeout, 0 on wake.
@platform(wasm)
pub unsafe fn sc_rt_cond_timedwait_ns(c: *mut void, m: *mut void, rel_ns: i64) i32 {
    if !wasm_threaded() {
        sc_rt_mutex_unlock(m);
        if rel_ns > 0 {
            sc_rt_sleep_ns(rel_ns);
        }
        sc_rt_mutex_lock(m);
        return 1;
    }
    let seq = c as *mut i32;
    let s = atomic::load_i32(seq, ACQUIRE);
    sc_rt_mutex_unlock(m);
    let rc = if rel_ns <= 0 {
        2
    } else {
        sc_wasm_wait32(seq, s, rel_ns)
    };
    sc_rt_mutex_lock(m);
    return if rc == 2 {
        1
    } else {
        0
    };
}

/// Wake one waiter parked on `c`.
@platform(wasm)
pub unsafe fn sc_rt_cond_signal(c: *mut void) {
    if !wasm_threaded() {
        return;
    }
    let seq = c as *mut i32;
    let _ = atomic::add_i32(seq, 1, ACQ_REL);
    let _ = sc_wasm_notify(seq, 1);
}

// Stackful coroutines need a second stack to switch to, and wasm's call stack is not addressable.

/// An empty context block (nothing to switch to on wasm); null when allocation fails.
@platform(wasm)
pub unsafe fn sc_rt_ctx_alloc() *mut void {
    return rt_alloc(1, true);
}

/// Contexts live on the heap here: 0.
@platform(wasm)
pub fn sc_rt_ctx_inline_size() usize {
    return 0;
}

/// Release what an inline context holds: nothing on wasm.
@platform(wasm)
pub unsafe fn sc_rt_ctx_drop(_ctx: *mut void) {}

/// Arm a context: nothing to arm on wasm.
@platform(wasm)
pub unsafe fn sc_rt_ctx_init(_ctx: *mut void, _stack: *mut void, _size: usize, _entry: fn(*mut void), _arg: *mut void) {}

/// Switch contexts: wasm cannot, so this reports and aborts.
@platform(wasm)
pub unsafe fn sc_rt_ctx_switch(_from: *mut void, _to: *mut void) {
    die("'launch' needs a stackful context switch, which wasm does not provide");
}

/// Release a context block from `sc_rt_ctx_alloc`.
@platform(wasm)
pub unsafe fn sc_rt_ctx_free(ctx: *mut void) {
    stdlib::free(ctx);
}

// No regions: std::alloc::stack takes its blocks from `Global` on wasm, and the one thread never exits.
@platform(wasm)
pub unsafe fn sc_rt_region_reserve(_len: usize) *mut void {
    return null;
}
@platform(wasm)
pub unsafe fn sc_rt_region_commit(_p: *mut void, _len: usize) bool {
    return false;
}
@platform(wasm)
pub unsafe fn sc_rt_region_decommit(_p: *mut void, _len: usize) {
    die("wasm has no Stack regions");
}
@platform(wasm)
pub unsafe fn sc_rt_region_release(_p: *mut void, _len: usize) {
    die("wasm has no Stack regions");
}
@platform(wasm)
fn stk_release_at_exit(_r: *mut void) {}

// ---- stackful context switch ------------------------------------------------------------------------
// `sc_ctx_swap(save_sp, to_sp)` pushes the callee-saved set onto the running stack, stores the resulting
// sp through its first argument, and pops the same layout off the second: a suspended context is that one
// stack pointer, and `sc_rt_ctx_init` starts a coroutine by forging the frame by hand. Everything not
// saved is caller-saved and already spilled by the call that got here. The floating-point control state
// (MXCSR and the x87 control word, FPCR) travels with the coroutine: a task that sets a rounding mode
// keeps it across a park. `sc_ctx_entry` is where a forged frame's final `ret` lands: it moves the saved
// argument into the first argument register and calls the coroutine body, which switches away instead
// of returning; a return traps. Not shadow-stack safe: the first resume returns to a forged address, so a
// build with user-space CET needs -fcf-protection=none.
// The instructions, their unwind directives and the frame layouts per target are `target::ctxswitch`'s.

// The whole of the switch and of its entry (`lir::ir::SYS_CTXSWAP`, `SYS_CTXENTRY`).
@platform(!wasm)
extern "C" {
    fn sc_sys_ctx_swap(save_sp: *mut *mut void, to_sp: *mut void);
    fn sc_sys_ctx_entry();
}

@platform(macos | ios | linux | android)
@unsafe(naked)
unsafe fn sc_ctx_swap(save_sp: *mut *mut void, to_sp: *mut void) {
    sc_sys_ctx_swap(save_sp, to_sp);
}

@platform(macos | ios | linux | android)
@unsafe(naked)
fn sc_ctx_entry() {
    sc_sys_ctx_entry();
}

@platform(windows)
@arch(x86_64)
@unsafe(naked)
unsafe fn sc_ctx_swap(save_sp: *mut *mut void, to_sp: *mut void) {
    unsafe sc_sys_ctx_swap(save_sp, to_sp);
}

@platform(windows)
@arch(x86_64)
@unsafe(naked)
fn sc_ctx_entry() {
    unsafe sc_sys_ctx_entry();
}

// Windows on arm64 switches fibers: `sc_rt_ctx_switch` returns before this call, which nothing defines.
@platform(windows)
@arch(aarch64)
extern "C" {
    fn sc_ctx_swap(save_sp: *mut *mut void, to_sp: *mut void);
}

// A context: the stack pointer of its saved frame (null until the first switch away fills it in).
@platform(!wasm)
struct Ctx {
    pub sp: *mut void,
}

// Windows on arm64 has no hand-written switch: an OS fiber runs each context, at one call into the OS
// per switch. A fiber owns its stack, so the context is a heap block (`sc_rt_ctx_inline_size` is 0).
@platform(windows)
@arch(aarch64)
struct FiberCtx {
    pub fiber: *mut void,
    pub is_root: bool,
    pub entry: fn(*mut void),
    pub arg: *mut void,
}

@platform(windows)
@arch(aarch64)
extern "C" "windows.h" {
    fn CreateFiber(size: usize, start: fn(*mut void), param: *mut void) *mut void;
    fn ConvertThreadToFiber(param: *mut void) *mut void;
    fn SwitchToFiber(fiber: *mut void);
    fn DeleteFiber(fiber: *mut void);
}

// The start of a fiber: the body of its context.
@platform(windows)
@arch(aarch64)
fn fiber_entry(p: *mut void) {
    let c = p as *mut FiberCtx;
    unsafe (*c).entry((*c).arg);
}

/// Arm `ctx` to run `entry(arg)` on a fiber of `size` bytes of stack; the fiber owns its stack, so
/// `stack` is unused.
@platform(windows)
@arch(aarch64)
pub unsafe fn sc_rt_ctx_init(ctx: *mut void, _stack: *mut void, size: usize, entry: fn(*mut void), arg: *mut void) {
    let c = ctx as *mut FiberCtx;
    (*c).entry = entry;
    (*c).arg = arg;
    (*c).fiber = CreateFiber(size, fiber_entry, ctx);
}

// A function's address, as a forged frame holds it. Windows on arm64 forges no frame (`FiberCtx`).
@platform(macos | ios | linux | android)
union CodeBits {
    pub entry: fn(*mut void),
    pub tramp: fn(),
    pub p: *mut void,
}
@platform(windows)
@arch(x86_64)
union CodeBits {
    pub entry: fn(*mut void),
    pub tramp: fn(),
    pub p: *mut void,
}

// A forged frame must carry a LEGAL floating-point control word: zero unmasks every SSE exception on
// x86-64, so the first inexact multiply of a fresh coroutine would trap. Seed it from the thread that arms
// the context, the state that thread would have handed over anyway.
// The floating-point control state stored at `slot` (`lir::ir::SYS_FPSAVE`); `p` read and escaped by a
// compiler barrier (`SYS_KEEP`).
@platform(!wasm)
extern "C" {
    fn sc_sys_fp_save(slot: *mut void);
    fn sc_sys_keep(p: *mut void);
}

/// Make an empty context for the current thread's root: its state is captured on the first switch away.
/// Null when allocation fails.
@platform(!wasm)
pub unsafe fn sc_rt_ctx_alloc() *mut void {
    if PLATFORM == Platform::Windows && ARCH == Arch::AArch64 {
        return rt_alloc(sizeof(FiberCtx), true);
    }
    return rt_alloc(sizeof(Ctx), true);
}

/// Bytes an inline context needs: a context fits inside the task record (zeroed before its first init).
@platform(!wasm)
pub const fn sc_rt_ctx_inline_size() usize {
    if PLATFORM == Platform::Windows && ARCH == Arch::AArch64 {
        return 0;
    }
    return sizeof(Ctx);
}

/// Release what a context holds besides its bytes (Windows on arm64: its OS fiber); frees nothing.
@platform(!wasm)
pub unsafe fn sc_rt_ctx_drop(ctx: *mut void) {
    if PLATFORM == Platform::Windows && ARCH == Arch::AArch64 {
        // A thread converted to a fiber keeps it: only a created fiber is deleted.
        let w = ctx as *mut FiberCtx;
        if (*w).fiber != null && !(*w).is_root {
            DeleteFiber((*w).fiber);
        }
        (*w).fiber = null;
    }
}

// The System V and AArch64 frames in 8-byte slots.
@platform(macos | ios | linux | android)
@arch(x86_64)
const CTX_FRAME: usize = 8;
@platform(macos | ios | linux | android)
@arch(aarch64)
const CTX_FRAME: usize = 22;

// Write the slots the first swap-in pops: the body and its argument ride in callee-saved registers
// because they survive that pop unchanged; the frame pointer slot stays zero, so a backtrace stops at the
// coroutine boundary.
@platform(macos | ios | linux | android)
@arch(x86_64)
fn forge(f: *mut *mut void, body: *mut void, arg: *mut void, tramp: *mut void) {
    unsafe sc_sys_fp_save(f); // MXCSR + x87 control word
    unsafe f[3] = arg; // r13
    unsafe f[4] = body; // r12
    unsafe f[7] = tramp; // the return address of the trailing `ret`
}
@platform(macos | ios | linux | android)
@arch(aarch64)
fn forge(f: *mut *mut void, body: *mut void, arg: *mut void, tramp: *mut void) {
    unsafe sc_sys_fp_save(f + 20); // FPCR
    unsafe f[0] = body; // x19
    unsafe f[1] = arg; // x20
    unsafe f[11] = tramp; // x30, so the trailing `ret` lands on the trampoline
}

/// Arm `ctx` to run `entry(arg)` on `stack` (`size` bytes); the first `sc_rt_ctx_switch` into it starts
/// it. An `entry` that returns traps: a coroutine hands control back with a switch, never a return.
@platform(macos | ios | linux | android)
pub unsafe fn sc_rt_ctx_init(ctx: *mut void, stack: *mut void, size: usize, entry: fn(*mut void), arg: *mut void) {
    let c = ctx as *mut Ctx;
    // The frame below the stack's end rounded down to 16 bytes, reached from `stack` itself.
    let below = size - (stack as usize + size & 15);
    let f = (stack as *mut u8 + (below - CTX_FRAME * 8)) as *mut *mut void;
    for i in 0..CTX_FRAME {
        f[i] = null;
    }
    let body = CodeBits { entry: entry };
    let tramp = CodeBits { tramp: sc_ctx_entry };
    forge(f, body.p, arg, tramp.p);
    // The ONLY reader of this frame is the switch, which the optimizer cannot see: it would otherwise
    // delete these stores as dead, and the coroutine would resume into a frame of zeros.
    sc_sys_keep(f);
    (*c).sp = f;
}

/// Arm `ctx` to run `entry(arg)` on `stack` (`size` bytes); the first `sc_rt_ctx_switch` into it starts
/// it. An `entry` that returns traps: a coroutine hands control back with a switch, never a return.
@platform(windows)
@arch(x86_64)
pub unsafe fn sc_rt_ctx_init(ctx: *mut void, stack: *mut void, size: usize, entry: fn(*mut void), arg: *mut void) {
    let pg = sc_rt_page_size();
    let base = stack as usize;
    let top = base + size & ~15usize;
    // 264 bytes of frame, the return address above it, and 16 zero bytes below StackBase so SEH
    // unwinding through `sc_ctx_entry` lands strictly inside the stack on a zero return address.
    let f = ptr::from_addr_mut::<*mut void>(top - 288);
    for i in 0..36 {
        unsafe f[i] = null;
    }
    let body = CodeBits { entry: entry };
    let tramp = CodeBits { tramp: sc_ctx_entry };
    unsafe sc_sys_fp_save(f + 31); // MXCSR + x87 control word
    unsafe f[24] = body.p; // r12
    unsafe f[25] = arg; // r13
    unsafe f[28] = ptr::from_addr_mut::<void>(top); // StackBase: the high end this coroutine runs on
    unsafe f[29] = ptr::from_addr_mut::<void>(stk_initial_limit(base, size, pg)); // StackLimit: lowest COMMITTED byte
    unsafe f[30] = ptr::from_addr_mut::<void>(base - pg); // DeallocationStack: the reservation, guard page included
    unsafe f[32] = ptr::from_addr_mut::<void>(STK_GUARANTEE); // GuaranteedStackBytes, read as its low 4 bytes
    unsafe f[33] = tramp.p; // the return address of the trailing `ret`
    // The ONLY reader of this frame is the switch, which the optimizer cannot see: it would otherwise
    // delete these stores as dead.
    unsafe sc_sys_keep(f);
    unsafe (*(ctx as *mut Ctx)).sp = f;
}

/// Save the running context into `from` and resume `to`.
@platform(!wasm)
pub unsafe fn sc_rt_ctx_switch(from: *mut void, to: *mut void) {
    if PLATFORM == Platform::Windows && ARCH == Arch::AArch64 {
        let wf = from as *mut FiberCtx;
        if (*wf).fiber == null {
            // The first switch away from a thread makes the thread a fiber.
            (*wf).fiber = ConvertThreadToFiber(null);
            (*wf).is_root = true;
        }
        SwitchToFiber((*(to as *mut FiberCtx)).fiber);
        return;
    }
    let f = from as *mut Ctx;
    let t = to as *mut Ctx;
    sc_ctx_swap(&mut (*f).sp, (*t).sp);
}

/// Release a context from `sc_rt_ctx_alloc`.
@platform(!wasm)
pub unsafe const fn sc_rt_ctx_free(ctx: *mut void) {
    sc_rt_ctx_drop(ctx);
    stdlib::free(ctx);
}
