// Dedicated OS thread pool for blocking calls (`call`, `call_c`, `@blocking` extern shims).
// Offloads blocking work from scheduler worker threads while parking the calling coroutine (plain OS
// threads block; pool threads execute inline to avoid self-deadlock). Bounds concurrency to
// `MAX_THREADS` and queued jobs to `MAX_PENDING` with frame-allocated admission waiters.
// Non-cancellable `call` jobs live in the caller's stack frame; cancellable `call_c` jobs use
// reference-counted heap records recycled up to `CACHE_BUDGET` bytes.
import atomic;
import sc_runtime;
import stdlib;
import std::parallel::runtime as runtime;
import std::parallel::platform as platform;
import std::mem::ptr;
import std::parallel::rec_cache as rc;

/// Maximum concurrent OS threads started by the blocking pool.
pub const MAX_THREADS: usize = 64;
/// Maximum accepted blocking calls queued waiting for a pool thread before admission backpressure applies.
pub const MAX_PENDING: usize = 1024;
/// Default grace window in nanoseconds used by [`shutdown`] before aborting on stuck calls.
pub const SHUTDOWN_GRACE_NS: u64 = 1000000000;
/// Maximum retained byte budget for recycled cancellable [`call_c`] job records.
pub const CACHE_BUDGET: usize = 65536;
const IDLE_NS_DEFAULT: i64 = 10000000000;
const SPIN_MIN: i32 = 32;
const SPIN_MAX: i32 = 512;
const CACHE_MIN: usize = rc::CACHE_MIN;
const CLASSES: usize = rc::CLASSES;
const POOL_THREAD: i32 = -2;

static mut G_STATE: i32 = 0;
static mut G_POOL: *mut Pool = null
    invariant G_POOL == null || Global::owns(G_POOL, sizeof(Pool), alignof(Pool));
static mut G_EXT: usize = 0;
static mut G_IDLE_NS: i64 = IDLE_NS_DEFAULT;
static mut G_PUBLISH_DELAY_NS: i64 = 0;
static mut G_AT_EXIT: bool = false;
static mut G_SHUTDOWN_TRIED: i32 = 0;

/// Intrusive job header enqueued onto the blocking pool; internal linkage struct.
@no_const
pub struct Job
    invariant self.unit == null || rc_share(self.unit, 0, 1)
{
    pub next: *mut Job, /// intrusive queue next pointer
    pub run: fn(*mut Job) void, /// trampoline invoked on the pool thread
    pub co: *mut runtime::Coroutine, /// waiting coroutine, or null for plain OS thread
    pub token: u32, /// coroutine park token
    pub done: i32, /// atomic completion latch for plain OS thread callers
    pub t: *mut PThread, /// executing pool thread, or null when run inline
    unit: *mut void,
}

/// Frame-allocated admission waiter node for a coroutine parked at [`MAX_PENDING`]; internal linkage struct.
@no_const
pub struct Admit {
    pub co: *mut runtime::Coroutine, /// parked coroutine awaiting admission
    pub token: u32, /// park token claimed on admission or shutdown
    pub next: *mut Admit, /// intrusive FIFO queue link
}

/// Per-thread state record for a blocking pool OS thread; internal linkage struct.
@no_const
pub struct PThread
    invariant self.next == null || Global::owns(self.next, sizeof(PThread), alignof(PThread))
{
    pub handle: *mut void, /// opaque OS thread handle
    next: *mut PThread,
    pub inext: *mut PThread, /// intrusive idle-stack link
    pub pool: *mut Pool, /// owning blocking pool
    pub published: i32, /// atomic flag set once `handle` is stored
    pub park: i32, /// atomic futex park word (`0` idle-stack, `1` notified, `2` parked)
    pub wakes: i32, /// atomic count of pending unpark calls owed to this thread
    pub covering: i32, /// non-zero if this thread transitioned directly to spinner
}

/// Consistent snapshot of blocking pool counters returned by [`stats`].
pub struct Stats {
    pub live: usize, /// active threads able to accept work
    pub starting: usize, /// reserved slots with thread creation in progress
    pub idle: usize, /// live threads currently parked idle
    pub queued: usize, /// accepted jobs waiting for a thread
    pub running: usize, /// jobs currently executing on pool threads
    pub peak_threads: usize, /// peak `live + starting` count observed
    pub peak_queued: usize, /// peak queued job count observed
    pub created: usize, /// total threads created over pool lifetime
    pub exited: usize, /// retired threads awaiting join
    pub reaped: usize, /// retired threads already joined
    pub admit_waits: usize, /// total admission waits incurred at `MAX_PENDING`
    pub cache_bytes: usize, /// bytes currently retained in the `call_c` record cache
}

/// Summary of outstanding state returned by [`try_shutdown`].
pub struct ShutdownReport {
    pub queued: usize, /// accepted jobs still queued at deadline
    pub running: usize, /// jobs still executing at deadline
    pub threads: usize, /// threads not yet retired or still starting
    pub released: bool, /// `true` when the pool fully drained and released its resources
}

/// Blocking pool singleton state; internal linkage struct.
@no_const
pub struct Pool
    invariant self.live_list == null || Global::owns(self.live_list, sizeof(PThread), alignof(PThread))
    invariant self.retired == null || Global::owns(self.retired, sizeof(PThread), alignof(PThread))
{
    pub spin: i32, /// queue spinlock guarding non-atomic fields
    pub head: *mut Job, /// queue head pointer (written atomically for lock-free spinner checks)
    pub tail: *mut Job, /// queue tail pointer
    pub idle_head: *mut PThread, /// LIFO stack of parked idle threads
    pub idle: usize, /// number of threads on `idle_head`
    pub live: usize, /// live worker count
    pub starting: usize, /// threads currently starting
    pub running: usize, /// actively executing job count
    pub spinner: i32, /// non-zero while one thread is spinning for incoming jobs
    pub spin_budget: i32, /// adaptive spin iteration budget
    pub shutting: i32, /// non-zero once shutdown has begun
    live_list: *mut PThread,
    retired: *mut PThread,
    pub admit_head: *mut Admit, /// FIFO head of coroutines awaiting admission
    pub admit_tail: *mut Admit, /// FIFO tail of coroutines awaiting admission
    pub ext_waiters: usize, /// plain OS threads waiting on `admit_gen`
    pub admit_gen: i32, /// atomic generation counter for plain-thread admission waits
    pub done_gen: i32, /// atomic generation counter for shutdown drain waits
    pub peak_threads: usize, /// high-water thread count
    pub peak_queued: usize, /// high-water queued count
    pub created: usize, /// cumulative threads created
    pub exited: usize, /// retired threads not yet reaped
    pub reaped: usize, /// retired threads reaped
    pub admit_waits: usize, /// cumulative admission waits
    pub pad_q: Array<u64, 16>, /// cache-line padding before `queued`
    pub queued: usize, /// atomic accepted-but-not-started job count
    pub pad_w: Array<u64, 15>, /// cache-line padding before `wakes`
    pub wakes: usize, /// atomic stack head of claimed coroutine wakes pending handoff
    pub pad_c: Array<u64, 15>, /// cache-line padding separating record cache lock
    pub cache_spin: i32, /// spinlock protecting recycled `call_c` record freelists
    pub cache_bytes: usize, /// current bytes retained across `c0`..`c6`
    c0: rc::RecList<0>,
    c1: rc::RecList<1>,
    c2: rc::RecList<2>,
    c3: rc::RecList<3>,
    c4: rc::RecList<4>,
    c5: rc::RecList<5>,
    c6: rc::RecList<6>,
}

@platform(!wasm)
fn build_pool() *mut Pool
    panics if true
    ensures |r| Global::owns(r, sizeof(Pool), alignof(Pool))
{
    let mut g = Global {};
    let p = (unsafe g.alloc(sizeof(Pool), alignof(Pool))) as *mut Pool;
    unsafe p[0] = Pool {
        spin: 0,
        head: null,
        tail: null,
        idle_head: null,
        idle: 0,
        live: 0,
        starting: 0,
        running: 0,
        spinner: 0,
        spin_budget: SPIN_MAX,
        shutting: 0,
        live_list: null,
        retired: null,
        admit_head: null,
        admit_tail: null,
        ext_waiters: 0,
        admit_gen: 0,
        done_gen: 0,
        peak_threads: 0,
        peak_queued: 0,
        created: 0,
        exited: 0,
        reaped: 0,
        admit_waits: 0,
        pad_q: Array::<u64, 16> {},
        queued: 0,
        pad_w: Array::<u64, 15> {},
        wakes: 0,
        pad_c: Array::<u64, 15> {},
        cache_spin: 0,
        cache_bytes: 0,
        c0: rc::RecList::<0>::empty(),
        c1: rc::RecList::<1>::empty(),
        c2: rc::RecList::<2>::empty(),
        c3: rc::RecList::<3>::empty(),
        c4: rc::RecList::<4>::empty(),
        c5: rc::RecList::<5>::empty(),
        c6: rc::RecList::<6>::empty(),
    };
    return p;
}

@platform(!wasm)
fn ensure_pool() *mut Pool {
    unsafe {
        let sp = (&mut G_STATE) as *mut i32;
        let st = atomic::load_i32(sp, 4);
        if st == 2 {
            return G_POOL;
        }
        if st == 3 {
            return null;
        }
        if atomic::cas_i32(sp, 0, 1, false, 4, 0) {
            let p = build_pool();
            G_POOL = p;
            if !G_AT_EXIT {
                G_AT_EXIT = true;
                let _ = stdlib::atexit(exit_release);
            }
            atomic::store_i32(sp, 2, 4);
            return p;
        }
        loop {
            let s = atomic::load_i32(sp, 4);
            if s == 2 {
                return G_POOL;
            }
            if s == 3 {
                return null;
            }
            sc_runtime::sc_rt_thread_yield();
        }
    }
}

@platform(wasm)
fn ensure_pool() *mut Pool {
    return null;
}

@platform(!wasm)
fn exit_release() {
    if !on_pool_thread() && unsafe atomic::load_i32(&mut G_SHUTDOWN_TRIED, 1) == 0 && !runtime::shutdown_attempted() {
        let _ = try_shutdown(SHUTDOWN_GRACE_NS);
    }
}

/// Set the idle retirement timeout for blocking pool threads in nanoseconds (negative disables timeout).
pub fn set_idle_ns(ns: i64) {
    unsafe atomic::store_i64(&mut G_IDLE_NS, ns, 0);
}

/// Inject an artificial delay in nanoseconds before newly created pool threads publish their handle (test hook).
pub fn set_publish_delay_ns(ns: i64) {
    unsafe atomic::store_i64(&mut G_PUBLISH_DELAY_NS, ns, 0);
}

fn lock(p: *mut Pool) {
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*p).spin);
}

fn unlock(p: *mut Pool) {
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*p).spin);
}

fn head_store(p: *mut Pool, j: *mut Job) {
    unsafe atomic::store_usize(((&mut (*p).head) as *mut *mut Job) as *mut usize, j as usize, 0);
}

fn on_pool_thread() bool {
    return sc_runtime::sc_rt_widx_get() == POOL_THREAD;
}

fn done_bump(p: *mut Pool) {
    let _ = unsafe atomic::add_i32(&mut (*p).done_gen, 1, 3);
    unsafe sc_runtime::sc_rt_unpark_all(&mut (*p).done_gen);
}

fn reap(p: *mut Pool)
    panics if true
{
    let mut t = unsafe (*p).retired;
    if t == null {
        return;
    }
    unsafe (*p).retired = null;
    unlock(p);
    let mut n: usize = 0;
    while t != null
        invariant t == null || Global::owns(t, sizeof(PThread), alignof(PThread))
    {
        if unsafe sc_runtime::sc_rt_thread_join((*t).handle) != 0 {
            panic("blocking pool: cannot join an exited pool thread");
        }
        while unsafe atomic::load_i32(&mut (*t).wakes, 1) != 0 {
            sc_runtime::sc_rt_thread_yield();
        }
        t = free_thread(t);
        n = n + 1;
    }
    lock(p);
    unsafe (*p).exited = unsafe (*p).exited - n;
    unsafe (*p).reaped = unsafe (*p).reaped + n;
}

fn free_thread(t: *mut PThread) *mut PThread
    requires Global::owns(t, sizeof(PThread), alignof(PThread))
    ensures |r| r == null || Global::owns(r, sizeof(PThread), alignof(PThread))
{
    let nx = unsafe (*t).next;
    let mut g = Global {};
    unsafe g.dealloc(t, sizeof(PThread), alignof(PThread));
    return nx;
}

fn push_live(p: *mut Pool, t: *mut PThread, h: *mut void)
    requires Global::owns(t, sizeof(PThread), alignof(PThread))
{
    let old = unsafe (*p).live_list;
    unsafe (*p).live_list = t;
    unsafe (*t).handle = h;
    unsafe (*t).next = old;
}

// Post-unlock action returned while releasing the blocking-pool mutex so waking or thread
// creation runs outside the lock.
struct Post {
    pub wake: *mut PThread, // idle pool worker to unpark, or null
    pub spawn: bool, // true when caller must spawn a fresh pool worker thread
}

fn plan(p: *mut Pool) Post {
    let mut post = Post { wake: null, spawn: false };
    if unsafe (*p).spinner != 0 && unsafe (*(*p).head).next == null {
        return post;
    }
    let mut need_unpark = false;
    let t = pop_idle(p, &mut need_unpark);
    if t != null {
        if need_unpark {
            post.wake = t;
        }
        return post;
    }
    let n = unsafe (*p).live + unsafe (*p).starting;
    if n >= MAX_THREADS {
        return post;
    }
    unsafe (*p).starting = unsafe (*p).starting + 1;
    if n + 1 > unsafe (*p).peak_threads {
        unsafe (*p).peak_threads = n + 1;
    }
    post.spawn = true;
    return post;
}

fn pop_idle(p: *mut Pool, need_unpark: &mut bool) *mut PThread {
    let t = unsafe (*p).idle_head;
    if t == null {
        *need_unpark = false;
        return null;
    }
    unsafe (*p).idle_head = unsafe (*t).inext;
    unsafe (*p).idle = unsafe (*p).idle - 1;
    let was = unsafe atomic::swap_i32(&mut (*t).park, 1, 3);
    if was == 2 {
        let _ = unsafe atomic::add_i32(&mut (*t).wakes, 1, 2);
        *need_unpark = true;
    } else {
        *need_unpark = false;
    }
    return t;
}

fn wake_thread(t: *mut PThread) {
    unsafe sc_runtime::sc_rt_unpark_one(&mut (*t).park);
    let _ = unsafe atomic::sub_i32(&mut (*t).wakes, 1, 3);
}

fn post_run(p: *mut Pool, post: Post) {
    if post.wake != null {
        wake_thread(post.wake);
    }
    if post.spawn {
        spawn_thread(p);
    }
}

fn spawn_thread(p: *mut Pool) {
    let mut g = Global {};
    let t = (unsafe g.alloc(sizeof(PThread), alignof(PThread))) as *mut PThread;
    unsafe t[0] = PThread {
        handle: null,
        next: null,
        inext: null,
        pool: p,
        published: 0,
        park: 0,
        wakes: 0,
        covering: 0,
    };
    let mut h: *mut void = null;
    let rc = unsafe sc_runtime::sc_rt_thread_create(&mut h, pool_main, t);
    let delay = unsafe atomic::load_i64(&mut G_PUBLISH_DELAY_NS, 0);
    if rc == 0 && delay > 0 {
        sc_runtime::sc_rt_sleep_ns(delay);
    }
    lock(p);
    if rc == 0 {
        reap(p);
        unsafe (*p).starting = unsafe (*p).starting - 1;
        push_live(p, t, h);
        unsafe (*p).live = unsafe (*p).live + 1;
        unsafe (*p).created = unsafe (*p).created + 1;
        unsafe atomic::store_i32(&mut (*t).published, 1, 2);
        unlock(p);
        unsafe sc_runtime::sc_rt_unpark_all(&mut (*t).published);
        return;
    }
    unsafe (*p).starting = unsafe (*p).starting - 1;
    let _ = free_thread(t);
    let stranded = unsafe (*p).live == 0 && unsafe (*p).starting == 0 && unsafe (*p).head != null;
    done_bump(p);
    unlock(p);
    if stranded {
        panic("blocking pool: cannot create a thread and none is running");
    }
    eprintln("super-c: blocking pool: thread creation failed with code {}; the job waits for a live thread", rc);
}

fn retire(p: *mut Pool, t: *mut PThread) {
    let nx = unsafe (*t).next;
    if unsafe (*p).live_list == t {
        unsafe (*p).live_list = nx;
    } else {
        let mut q = unsafe (*p).live_list;
        while unsafe (*q).next != t {
            q = unsafe (*q).next;
        }
        unsafe (*q).next = nx;
    }
    unsafe (*t).next = unsafe (*p).retired;
    unsafe (*p).retired = t;
    unsafe (*p).live = unsafe (*p).live - 1;
    unsafe (*p).exited = unsafe (*p).exited + 1;
    done_bump(p);
}

fn idle_unlink(p: *mut Pool, t: *mut PThread) {
    let mut pp = (&mut unsafe (*p).idle_head) as *mut *mut PThread;
    while unsafe pp[0] != t {
        pp = &mut unsafe (*pp[0]).inext;
    }
    unsafe pp[0] = unsafe (*t).inext;
    unsafe (*p).idle = unsafe (*p).idle - 1;
}

fn admit_next(p: *mut Pool) {
    let _ = unsafe atomic::sub_usize(&mut (*p).queued, 1, 3);
    let mut a = unsafe (*p).admit_head;
    while a != null {
        unsafe (*p).admit_head = unsafe (*a).next;
        if unsafe (*p).admit_head == null {
            unsafe (*p).admit_tail = null;
        }
        if unsafe runtime::wake((*a).co, (*a).token) {
            break;
        }
        a = unsafe (*p).admit_head;
    }
    if unsafe (*p).ext_waiters != 0 {
        let _ = unsafe atomic::add_i32(&mut (*p).admit_gen, 1, 3);
        unsafe sc_runtime::sc_rt_unpark_all(&mut (*p).admit_gen);
    }
}

fn idle_park(p: *mut Pool, t: *mut PThread) bool {
    unsafe atomic::store_i32(&mut (*t).park, 0, 2);
    unsafe (*t).inext = unsafe (*p).idle_head;
    unsafe (*p).idle_head = t;
    unsafe (*p).idle = unsafe (*p).idle + 1;
    unlock(p);
    let deadline = runtime::deadline_after((unsafe atomic::load_i64(&mut G_IDLE_NS, 0)) as u64);
    if unsafe atomic::cas_i32(&mut (*t).park, 0, 2, false, 4, 1) {
        while unsafe atomic::load_i32(&mut (*t).park, 1) == 2 {
            let now = platform::now_ns();
            if now >= deadline {
                break;
            }
            unsafe sc_runtime::sc_rt_park(&mut (*t).park, 2, (deadline - now) as i64);
        }
    }
    lock(p);
    if unsafe atomic::swap_i32(&mut (*t).park, 0, 1) == 1 {
        return true;
    }
    idle_unlink(p, t);
    return false;
}

fn pool_main(arg: *mut void) *mut void {
    let t = arg as *mut PThread;
    let p = unsafe (*t).pool;
    unsafe sc_runtime::sc_rt_widx_set(POOL_THREAD);
    unsafe sc_runtime::sc_rt_stack_guard_install();
    while unsafe atomic::load_i32(&mut (*t).published, 1) == 0 {
        unsafe sc_runtime::sc_rt_park(&mut (*t).published, 0, -1);
    }
    lock(p);
    loop {
        let j = unsafe (*p).head;
        if j != null {
            if unsafe (*t).covering != 0 {
                unsafe (*t).covering = 0;
                unsafe (*p).spinner = 0;
            }
            head_store(p, unsafe (*j).next);
            if unsafe (*j).next == null {
                unsafe (*p).tail = null;
            }
            unsafe (*p).running = unsafe (*p).running + 1;
            unsafe (*j).t = t;
            admit_next(p);
            unlock(p);
            let run = unsafe (*j).run;
            run(j);
            lock(p);
            continue;
        }
        if unsafe (*p).shutting != 0 {
            if unsafe (*t).covering != 0 {
                unsafe (*t).covering = 0;
                unsafe (*p).spinner = 0;
            }
            break;
        }
        if unsafe (*t).covering != 0 || unsafe (*p).spinner == 0 {
            unsafe (*t).covering = 0;
            unsafe (*p).spinner = 1;
            if spin_for_work(p) || unsafe (*p).head != null || unsafe (*p).shutting != 0 {
                continue;
            }
        }
        if !idle_park(p, t) && unsafe (*p).head == null && unsafe (*p).shutting == 0 {
            break;
        }
    }
    retire(p, t);
    unlock(p);
    return null;
}

fn spin_for_work(p: *mut Pool) bool {
    let budget = unsafe (*p).spin_budget;
    unlock(p);
    let mut spins: i32 = 0;
    let mut found = false;
    while spins < budget {
        if unsafe atomic::load_usize(((&mut (*p).head) as *mut *mut Job) as *mut usize, 1) != 0 {
            found = true;
            break;
        }
        sc_runtime::sc_rt_cpu_relax();
        spins = spins + 1;
    }
    lock(p);
    unsafe (*p).spinner = 0;
    if found {
        if budget < SPIN_MAX {
            unsafe (*p).spin_budget = budget * 2;
        }
    } else if budget > SPIN_MIN {
        unsafe (*p).spin_budget = budget / 2;
    }
    return found;
}

fn release(j: *mut Job) {
    let t = unsafe (*j).t;
    if t == null {
        return;
    }
    let p = unsafe (*t).pool;
    lock(p);
    unsafe (*p).running = unsafe (*p).running - 1;
    if unsafe (*p).shutting != 0 {
        done_bump(p);
    } else if unsafe (*p).spinner == 0 {
        unsafe (*p).spinner = 1;
        unsafe (*t).covering = 1;
    }
    unlock(p);
}

fn enqueue(p: *mut Pool, j: *mut Job) Post {
    unsafe (*j).next = null;
    if unsafe (*p).tail == null {
        head_store(p, j);
    } else {
        unsafe (*(*p).tail).next = j;
    }
    unsafe (*p).tail = j;
    let q = unsafe atomic::load_usize(&mut (*p).queued, 0);
    if q > unsafe (*p).peak_queued {
        unsafe (*p).peak_queued = q;
    }
    return plan(p);
}

fn commit_submit(a: *mut void) {
    let j = a as *mut Job;
    let p = unsafe G_POOL;
    lock(p);
    if unsafe (*p).shutting != 0 {
        let _ = unsafe atomic::sub_usize(&mut (*p).queued, 1, 3);
        unlock(p);
        let run = unsafe (*j).run;
        run(j);
        return;
    }
    let post = enqueue(p, j);
    unlock(p);
    post_run(p, post);
}

fn reserve(p: *mut Pool) bool {
    let mut q = unsafe atomic::load_usize(&mut (*p).queued, 0);
    while q < MAX_PENDING {
        if unsafe atomic::cas_usize(&mut (*p).queued, q, q + 1, false, 3, 0) {
            return true;
        }
        q = unsafe atomic::load_usize(&mut (*p).queued, 0);
    }
    return false;
}

fn commit_unlock(a: *mut void) {
    unsafe sc_runtime::sc_rt_spin_unlock(a as *mut i32);
}

fn admit(co: *mut runtime::Coroutine, cancellable: bool, cancelled: &mut bool) *mut Pool {
    atomic::fence(4);
    let p = ensure_pool();
    if p == null {
        return null;
    }
    if reserve(p) {
        return p;
    }
    lock(p);
    loop {
        if unsafe (*p).shutting != 0 {
            unlock(p);
            return null;
        }
        if reserve(p) {
            unlock(p);
            return p;
        }
        unsafe (*p).admit_waits = unsafe (*p).admit_waits + 1;
        let token = unsafe runtime::park_begin(co);
        let mut a = Admit { co: co, token: token, next: null };
        let ap = &mut a;
        if unsafe (*p).admit_tail == null {
            unsafe (*p).admit_head = ap;
        } else {
            unsafe (*(*p).admit_tail).next = ap;
        }
        unsafe (*p).admit_tail = ap;
        let reason = unsafe runtime::park_timed(token, 0, commit_unlock, &mut (*p).spin, cancellable);
        lock(p);
        admit_unlink(p, ap);
        if reason == runtime::WR_CANCEL || reason == runtime::WR_SHUTDOWN {
            unlock(p);
            *cancelled = true;
            return null;
        }
    }
}

fn admit_unlink(p: *mut Pool, ap: *mut Admit) {
    let mut prev: *mut Admit = null;
    let mut cur = unsafe (*p).admit_head;
    while cur != null && cur != ap {
        prev = cur;
        cur = unsafe (*cur).next;
    }
    if cur != ap {
        return;
    }
    if prev == null {
        unsafe (*p).admit_head = unsafe (*ap).next;
    } else {
        unsafe (*prev).next = unsafe (*ap).next;
    }
    if unsafe (*p).admit_tail == ap {
        unsafe (*p).admit_tail = prev;
    }
}

fn submit_ext(p: *mut Pool, j: *mut Job) bool {
    lock(p);
    while unsafe (*p).shutting == 0 && !reserve(p) {
        unsafe (*p).admit_waits = unsafe (*p).admit_waits + 1;
        unsafe (*p).ext_waiters = unsafe (*p).ext_waiters + 1;
        let gen = unsafe atomic::load_i32(&mut (*p).admit_gen, 1);
        unlock(p);
        unsafe sc_runtime::sc_rt_park(&mut (*p).admit_gen, gen, -1);
        lock(p);
        unsafe (*p).ext_waiters = unsafe (*p).ext_waiters - 1;
    }
    if unsafe (*p).shutting != 0 {
        unlock(p);
        return false;
    }
    let post = enqueue(p, j);
    unlock(p);
    post_run(p, post);
    return true;
}

fn wait_ext(j: *mut Job) {
    runtime::replay_release();
    while unsafe atomic::load_i32(&mut (*j).done, 1) == 0 {
        unsafe sc_runtime::sc_rt_park(&mut (*j).done, 0, -1);
    }
}

fn settle(j: *mut Job) {
    let co = unsafe (*j).co;
    if co != null {
        let token = unsafe (*j).token;
        if unsafe runtime::claim_wake(co, token, runtime::WR_BLOCKING) {
            wake_push(co);
        }
        return;
    }
    unsafe atomic::store_i32(&mut (*j).done, 1, 2);
    unsafe sc_runtime::sc_rt_unpark_all(&mut (*j).done);
}

fn wake_push(co: *mut runtime::Coroutine) {
    let p = unsafe G_POOL;
    let hp = (&mut unsafe (*p).wakes) as *mut usize;
    loop {
        let old = unsafe atomic::load_usize(hp, 0);
        unsafe (*co).run.next = ptr::from_addr_mut::<runtime::Runnable>(old);
        if unsafe atomic::cas_usize(hp, old, co as usize, true, 3, 0) {
            if old == 0 {
                wake_flush(hp);
            }
            return;
        }
    }
}

fn wake_flush(hp: *mut usize) {
    let got = unsafe atomic::swap_usize(hp, 0, 3);
    let tail = ptr::from_addr_mut::<runtime::Coroutine>(got);
    let mut head: *mut runtime::Coroutine = null;
    let mut cur = tail;
    let mut n: i32 = 0;
    while cur != null {
        let nx = (unsafe (*cur).run.next) as *mut runtime::Coroutine;
        unsafe (*cur).run.next = head as *mut runtime::Runnable;
        head = cur;
        cur = nx;
        n = n + 1;
    }
    unsafe runtime::run_claimed(head, tail, n);
}

// Stack-allocated blocking-pool job record for `run`/`spawn_blocking` returning `T`.
// `@no_const` with `job` first so the pool callback recovers `*mut Call<F, T>` from `*mut Job`.
@no_const
struct Call<F, T> {
    pub job: Job, // intrusive queue header (must stay first for pointer recovery)
    pub body: F, // user closure moved into the blocking worker
    pub value: T, // return slot written by the worker before signalling `job.done`
}

// Uninitialized storage overlay avoiding default-construction of `Call`/`CCall` records before placement.
union Frame<R> {
    pub rec: R,
    pub none: u8,
}

/// Pool-thread trampoline for [`call`]; internal linkage hook.
///
/// Safety: `j` must point to the embedded `Job` header of a live `CallJob<F, T>` frame awaiting completion.
pub unsafe fn run_call<F: fn move() T + Send, T>(j: *mut Job) {
    let rp = j as *mut Call<F, T>;
    let f = (*rp).body;
    (*rp).value = f();
    release(j);
    settle(j);
}

fn call_ext<F: fn move() T + Send + 'static, T: Send>(f: F) T {
    if on_pool_thread() {
        return f();
    }
    let _ = unsafe atomic::add_usize(&mut G_EXT, 1, 4);
    let p = ensure_pool();
    if p == null {
        let _ = unsafe atomic::sub_usize(&mut G_EXT, 1, 4);
        return f();
    }
    let mut fr = Frame::<Call<F, T>> { none: 0 };
    let rp = ((&mut fr) as *mut Frame<Call<F, T>>) as *mut Call<F, T>;
    unsafe (*rp).job = Job {
        next: null,
        run: unsafe run_call::<F, T>,
        co: null,
        token: 0,
        done: 0,
        t: null,
        unit: null,
    };
    unsafe (*rp).body = f;
    if submit_ext(p, rp as *mut Job) {
        wait_ext(rp as *mut Job);
    } else {
        let g = unsafe (*rp).body;
        unsafe (*rp).value = g();
    }
    let _ = unsafe atomic::sub_usize(&mut G_EXT, 1, 4);
    let v = unsafe {
        (*rp).value
    };
    return v;
}

/// Execute blocking closure `f` on the blocking OS thread pool and return its result.
///
/// Parks the calling coroutine without stalling its scheduler worker; plain OS threads block and
/// blocking pool threads run `f` inline. Not a cancellation point.
pub fn call<F: fn move() T + Send + 'static, T: Send>(f: F) T {
    let co = runtime::current();
    if co == null {
        return call_ext::<F, T>(f);
    }
    runtime::wait_note(runtime::WK_BLOCKING, 0);
    let mut cancelled = false;
    let p = admit(co, false, &mut cancelled);
    if p == null {
        runtime::wait_clear();
        return f();
    }
    let mut fr = Frame::<Call<F, T>> { none: 0 };
    let rp = ((&mut fr) as *mut Frame<Call<F, T>>) as *mut Call<F, T>;
    let token = unsafe runtime::park_begin(co);
    unsafe (*rp).job = Job {
        next: null,
        run: unsafe run_call::<F, T>,
        co: co,
        token: token,
        done: 0,
        t: null,
        unit: null,
    };
    unsafe (*rp).body = f;
    let reason = unsafe runtime::park_timed(token, 0, commit_submit, rp, false);
    if reason != runtime::WR_BLOCKING {
        panic("a non-cancellable blocking park has exactly one waker");
    }
    let v = unsafe {
        (*rp).value
    };
    unsafe runtime::park_done(co);
    runtime::wait_clear();
    return v;
}

// Blocking-pool job record for raw `fn(*mut void)` fire-and-wait callbacks (`run_raw`).
@no_const
struct Raw {
    pub job: Job, // intrusive queue header
    pub run: fn(*mut void) void,
    pub env: *mut void, // opaque caller-owned argument pointer valid until completion
}

/// Pool-thread trampoline for [`run_blocking`]; internal linkage hook.
///
/// Safety: `j` must point to the embedded `Job` header of a live `RawJob` frame awaiting completion.
pub unsafe fn run_raw(j: *mut Job) {
    let rp = j as *mut Raw;
    let run = (*rp).run;
    let env = (*rp).env;
    run(env);
    release(j);
    settle(j);
}

/// Execute `run(env)` on the blocking pool, parking the calling coroutine until it returns; ABI hook
/// invoked by compiler-generated `@blocking` extern wrappers.
///
/// Safety: `run` and `env` must remain valid until `run_blocking` returns.
@export("__sc_blocking_run")
pub unsafe fn run_blocking(run: fn(*mut void) void, env: *mut void) {
    if on_pool_thread() {
        run(env);
        return;
    }
    let mut fr = Frame::<Raw> { none: 0 };
    let rp = ((&mut fr) as *mut Frame<Raw>) as *mut Raw;
    (*rp).job = Job { next: null, run: run_raw, co: null, token: 0, done: 0, t: null, unit: null };
    (*rp).run = run;
    (*rp).env = env;
    let co = runtime::current();
    if co == null {
        let _ = atomic::add_usize(&mut G_EXT, 1, 4);
        let p = ensure_pool();
        if p == null {
            let _ = atomic::sub_usize(&mut G_EXT, 1, 4);
            run(env);
            return;
        }
        if submit_ext(p, rp as *mut Job) {
            wait_ext(rp as *mut Job);
        } else {
            run(env);
        }
        let _ = atomic::sub_usize(&mut G_EXT, 1, 4);
        return;
    }
    runtime::wait_note(runtime::WK_BLOCKING, 0);
    let mut cancelled = false;
    let p = admit(co, false, &mut cancelled);
    if p == null {
        runtime::wait_clear();
        run(env);
        return;
    }
    let token = runtime::park_begin(co);
    (*rp).job = Job { next: null, run: run_raw, co: co, token: token, done: 0, t: null, unit: null };
    let reason = runtime::park_timed(token, 0, commit_submit, rp, false);
    if reason != runtime::WR_BLOCKING {
        panic("a non-cancellable blocking park has exactly one waker");
    }
    runtime::park_done(co);
    runtime::wait_clear();
}

const BS_PENDING: i32 = 0;
const BS_COMPLETE: i32 = 1;
const BS_ABANDONED: i32 = 2;

// Heap-allocated cancellable blocking-pool job record shared between caller and worker thread.
// Reference-counted via atomic `refs` (initialized to 2) so whichever side finishes last frees it.
@no_const
struct CCall<F, T> {
    pub job: Job, // intrusive queue header
    @counter("crec_guard")
    pub refs: i32, // atomic refcount (caller + worker; deallocated on 1 -> 0)
    pub state: i32, // atomic completion/cancellation state tag
    pub body: F,
    pub value: T, // valid only when `state` transitions to completed before caller cancels
}

const fn crec_bytes<F, T>() usize
    ensures |r| r != 0 && r as int <= isize::MAX as int
{
    return rec_size(sizeof(CCall<F, T>));
}

spec fn crec_guard<F, T>(rp: *mut CCall<F, T>) bool {
    return Global::owns(rp, crec_bytes::<F, T>(), 16);
}

const fn rec_size(bytes: usize) usize
    requires bytes as int <= isize::MAX as int
    ensures |r| r != 0 && r as int <= isize::MAX as int
{
    if bytes > CACHE_MIN << CLASSES - 1 {
        return bytes;
    }
    for c in 0..CLASSES - 1 {
        if bytes <= CACHE_MIN << c {
            return CACHE_MIN << c;
        }
    }
    return CACHE_MIN << CLASSES - 1;
}

const fn size_class(size: usize) usize
    ensures |c| c == CLASSES || c < CLASSES && size == CACHE_MIN << c
{
    for c in 0..CLASSES {
        if size == CACHE_MIN << c {
            return c;
        }
    }
    return CLASSES;
}

fn cache_take(p: *mut Pool, c: usize) *mut void
    requires c < CLASSES
    ensures |r| r == null || Global::owns(r, CACHE_MIN << c, 16)
{
    return switch c {
        0 => unsafe (*p).c0.take(),
        1 => unsafe (*p).c1.take(),
        2 => unsafe (*p).c2.take(),
        3 => unsafe (*p).c3.take(),
        4 => unsafe (*p).c4.take(),
        5 => unsafe (*p).c5.take(),
        _ => unsafe (*p).c6.take(),
    };
}

fn cache_give(p: *mut Pool, c: usize, b: *mut void)
    requires c < CLASSES && Global::owns(b, CACHE_MIN << c, 16)
{
    switch c {
        0 => unsafe (*p).c0.give(b),
        1 => unsafe (*p).c1.give(b),
        2 => unsafe (*p).c2.give(b),
        3 => unsafe (*p).c3.give(b),
        4 => unsafe (*p).c4.give(b),
        5 => unsafe (*p).c5.give(b),
        _ => unsafe (*p).c6.give(b),
    }
}

fn cache_alloc(p: *mut Pool, size: usize) *mut void
    requires size != 0 && size as int <= isize::MAX as int
    ensures |r| Global::owns(r, size, 16)
    panics if true
{
    let c = size_class(size);
    if c < CLASSES {
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*p).cache_spin);
        let b = cache_take(p, c);
        if b != null {
            unsafe (*p).cache_bytes = unsafe (*p).cache_bytes - size;
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*p).cache_spin);
            return b;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*p).cache_spin);
    }
    let mut g = Global {};
    return unsafe g.alloc(size, 16);
}

fn cache_free(p: *mut Pool, blk: *mut void, size: usize)
    requires Global::owns(blk, size, 16)
    panics if true
{
    let c = size_class(size);
    if c < CLASSES {
        unsafe sc_runtime::sc_rt_spin_lock(&mut (*p).cache_spin);
        if unsafe (*p).cache_bytes + size <= CACHE_BUDGET {
            cache_give(p, c, blk);
            unsafe (*p).cache_bytes = unsafe (*p).cache_bytes + size;
            unsafe sc_runtime::sc_rt_spin_unlock(&mut (*p).cache_spin);
            return;
        }
        unsafe sc_runtime::sc_rt_spin_unlock(&mut (*p).cache_spin);
    }
    let mut g = Global {};
    unsafe g.dealloc(blk, size, 16);
}

fn cache_drain(p: *mut Pool) {
    unsafe (*p).c0.drain();
    unsafe (*p).c1.drain();
    unsafe (*p).c2.drain();
    unsafe (*p).c3.drain();
    unsafe (*p).c4.drain();
    unsafe (*p).c5.drain();
    unsafe (*p).c6.drain();
    unsafe (*p).cache_bytes = 0;
}

fn crec_drop<F, T>(rp: *mut CCall<F, T>)
    requires rc_share(rp, 0, 1)
    panics if true
{
    let prev = unsafe atomic::sub_i32(&mut (*rp).refs, 1, 3);
    if prev == 1 {
        cache_free(unsafe G_POOL, rp, crec_bytes::<F, T>());
    }
}

/// Pool-thread trampoline for [`call_c`]; internal linkage hook.
///
/// Safety: `j` must point to the embedded `Job` header of a reference-counted `CCallJob<F, T>` record.
pub unsafe fn run_ccall<F: fn move() T + Send, T>(j: *mut Job) {
    let rp = j as *mut CCall<F, T>;
    let u = (*j).unit as *mut CCall<F, T>;
    (*j).unit = null;
    if u == null {
        panic("blocking: a call_c job without its unit");
    }
    let f = (*rp).body;
    (*rp).value = f();
    release(j);
    if atomic::cas_i32(&mut (*rp).state, BS_PENDING, BS_COMPLETE, false, 4, 0) {
        settle(j);
    } else {
        let vp = (&mut (*rp).value) as *mut T;
        vp.free();
    }
    crec_drop::<F, T>(u);
}

/// Cancellable variant of [`call`] returning `None` if the calling task is cancelled while waiting.
///
/// Note: abandoning a call does not interrupt `f`; when `f` eventually returns, the pool thread
/// destroys the unclaimed result and recycles the record.
pub fn call_c<F: fn move() T + Send + 'static, T: Send>(f: F) Option<T> {
    let co = runtime::current();
    if co == null {
        return Some(call_ext::<F, T>(f));
    }
    runtime::wait_note(runtime::WK_BLOCKING, 0);
    let mut cancelled = false;
    let p = admit(co, true, &mut cancelled);
    if p == null {
        runtime::wait_clear();
        if cancelled {
            let _ = runtime::cancel_after_wait(true);
            return None;
        }
        return Some(f());
    }
    let rp = cache_alloc(p, crec_bytes::<F, T>()) as *mut CCall<F, T>;
    let token = unsafe runtime::park_begin(co);
    unsafe (*rp).state = BS_PENDING;
    unsafe (*rp).body = f;
    unsafe (*rp).refs = 2;
    let jp = rp as *mut Job;
    unsafe *jp = Job { next: null, run: unsafe run_ccall::<F, T>, co: co, token: token, done: 0, t: null, unit: rp };
    let _ = unsafe runtime::park_timed(token, 0, commit_submit, rp, true);
    if runtime::cancel_after_wait(true) {
        if !unsafe atomic::cas_i32(&mut (*rp).state, BS_PENDING, BS_ABANDONED, false, 4, 0) {
            let vp = (&mut unsafe (*rp).value) as *mut T;
            vp.free();
        }
        crec_drop::<F, T>(rp);
        unsafe runtime::park_done(co);
        runtime::wait_clear();
        return None;
    }
    let v = unsafe {
        (*rp).value
    };
    crec_drop::<F, T>(rp);
    unsafe runtime::park_done(co);
    runtime::wait_clear();
    return Some(v);
}

/// Return a snapshot of blocking pool counters (all zeros if the pool has not started).
pub fn stats() Stats {
    let mut s = Stats {
        live: 0,
        starting: 0,
        idle: 0,
        queued: 0,
        running: 0,
        peak_threads: 0,
        peak_queued: 0,
        created: 0,
        exited: 0,
        reaped: 0,
        admit_waits: 0,
        cache_bytes: 0,
    };
    let st = unsafe atomic::load_i32((&mut G_STATE) as *mut i32, 4);
    if st != 2 && st != 3 {
        return s;
    }
    let p = unsafe G_POOL;
    lock(p);
    s.live = unsafe (*p).live;
    s.starting = unsafe (*p).starting;
    s.idle = unsafe (*p).idle;
    s.queued = unsafe atomic::load_usize(&mut (*p).queued, 0);
    s.running = unsafe (*p).running;
    s.peak_threads = unsafe (*p).peak_threads;
    s.peak_queued = unsafe (*p).peak_queued;
    s.created = unsafe (*p).created;
    s.exited = unsafe (*p).exited;
    s.reaped = unsafe (*p).reaped;
    s.admit_waits = unsafe (*p).admit_waits;
    unlock(p);
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*p).cache_spin);
    s.cache_bytes = unsafe (*p).cache_bytes;
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*p).cache_spin);
    return s;
}

fn queued_jobs(p: *mut Pool) usize {
    let mut n: usize = 0;
    let mut j = unsafe (*p).head;
    while j != null {
        n = n + 1;
        j = unsafe (*j).next;
    }
    return n;
}

/// Close the blocking pool, drain accepted jobs and retire threads up to `grace_ns` nanoseconds,
/// and return a [`ShutdownReport`] of any remaining work.
///
/// Idempotent; must not be called from a blocking pool thread.
pub fn try_shutdown(grace_ns: u64) ShutdownReport {
    let mut r = ShutdownReport { queued: 0, running: 0, threads: 0, released: true };
    let sp = (&mut unsafe G_STATE) as *mut i32;
    let st = unsafe atomic::load_i32(sp, 4);
    if st != 2 && st != 3 {
        return r;
    }
    if on_pool_thread() {
        panic("blocking pool: try_shutdown from a pool thread would wait for itself");
    }
    unsafe atomic::store_i32(&mut G_SHUTDOWN_TRIED, 1, 4);
    unsafe atomic::store_i32(sp, 3, 4);
    let p = unsafe G_POOL;
    let deadline = runtime::deadline_after(grace_ns);
    lock(p);
    if unsafe (*p).shutting == 0 {
        unsafe (*p).shutting = 1;
        while unsafe (*p).idle_head != null {
            let mut need_unpark = false;
            let t = pop_idle(p, &mut need_unpark);
            if need_unpark {
                wake_thread(t);
            }
        }
        let mut a = unsafe (*p).admit_head;
        unsafe (*p).admit_head = null;
        unsafe (*p).admit_tail = null;
        while a != null {
            let nx = unsafe (*a).next;
            let _ = unsafe runtime::wake((*a).co, (*a).token);
            a = nx;
        }
        if unsafe (*p).ext_waiters != 0 {
            let _ = unsafe atomic::add_i32(&mut (*p).admit_gen, 1, 3);
            unsafe sc_runtime::sc_rt_unpark_all(&mut (*p).admit_gen);
        }
    }
    loop {
        reap(p);
        if unsafe (*p).retired != null {
            continue;
        }
        let left = unsafe (*p).head != null || unsafe (*p).running != 0 || unsafe (*p).live != 0 || unsafe (*p).starting != 0;
        if !left {
            break;
        }
        let now = platform::now_ns();
        if now >= deadline {
            break;
        }
        let gen = unsafe atomic::load_i32(&mut (*p).done_gen, 1);
        unlock(p);
        unsafe sc_runtime::sc_rt_park(&mut (*p).done_gen, gen, (deadline - now) as i64);
        lock(p);
    }
    r.queued = queued_jobs(p);
    r.running = unsafe (*p).running;
    r.threads = unsafe (*p).live + unsafe (*p).starting;
    unlock(p);
    if r.queued != 0 || r.running != 0 || r.threads != 0 {
        r.released = false;
        return r;
    }
    while unsafe atomic::load_usize(&mut G_EXT, 4) != 0 || runtime::tasks_waiting(runtime::WK_BLOCKING) != 0 {
        if platform::now_ns() >= deadline {
            r.released = false;
            return r;
        }
        sc_runtime::sc_rt_sleep_ns(200000);
    }
    cache_drain(p);
    let gone = unsafe G_POOL;
    unsafe G_POOL = null;
    if gone != null {
        let mut g = Global {};
        unsafe g.dealloc(gone, sizeof(Pool), alignof(Pool));
    }
    unsafe atomic::store_i32(sp, 0, 4);
    unsafe atomic::store_i32(&mut G_SHUTDOWN_TRIED, 0, 4);
    return r;
}

/// Stop the blocking pool with [`SHUTDOWN_GRACE_NS`] grace period and abort if unreturned work remains.
///
/// Call once from the main thread before `runtime::shutdown()`.
pub fn shutdown() {
    let r = try_shutdown(SHUTDOWN_GRACE_NS);
    if r.released {
        return;
    }
    eprintln(
        "super-c: blocking pool not released at shutdown: {} call(s) queued, {} running, {} thread(s) outstanding",
        r.queued,
        r.running,
        r.threads,
    );
    stdlib::abort();
}

/// Tears down the blocking pool at process exit unless shutdown was already attempted.
@export("__sc_parallel_blocking_auto_shutdown")
pub fn auto_shutdown() {
    if unsafe atomic::load_i32(&mut G_SHUTDOWN_TRIED, 1) != 0 || runtime::shutdown_attempted() {
        return;
    }
    shutdown();
}
