// The item job runner: a dependency graph of bounded jobs executed on a fixed worker pool over
// lockless queues. A job runs once every job it depends on has completed; the job that completes
// the last dependency pushes it into the lockless ready queue. One worker (`jobs == 1`) runs the
// graph in its stable order on the calling thread, with no runtime, so the serial pipeline and the
// parallel one execute one code path over one graph.
import stdlib;
import atomic;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import std::mem::cache as mem_cache;
import std::numa as numa;
import driver::taskctl as tctl;

const EMPTY_JOB: u32 = 0xFFFFFFFFu32;
pub(package) const NO_GROUP: u32 = 0xFFFFFFFFu32;

const SCHED_LINE: usize = mem_cache::DESTRUCTIVE_INTERFERENCE_SIZE;
const LVL_STRIDE: usize = SCHED_LINE / 8;

// Spread large shared job-graph arrays across NUMA nodes on multi-socket hosts so workers share
// aggregate memory bandwidth instead of saturating the launching node's memory controller.
fn interleave_u32(p: *mut u32, count: usize) {
    if count >= 16384 && numa::node_count() > 1 {
        let _ = unsafe numa::set_memory_policy(p, count * 4, numa::MemPolicy::Interleave(0));
    }
}

/// A job graph: `pending[j]` counts the dependencies job `j` still waits for, `succ` (CSR by
/// job) lists the jobs that wait for it, `order` is the serial execution order (a topological
/// order: every job after its dependencies), `est` the estimated bytes each job puts in flight
/// for the memory gate, `cost` its estimated work (any unit; 0 counts as 1), `level` optional
/// per-job level (workers drain levels bottom-up so jobs waiting on strictly lower-level callees
/// rarely stall and never deadlock), `group` optional per-job exclusion group (`NO_GROUP` =
/// ungrouped; lower group id = higher priority; at most one worker runs a group at a time so
/// workers never stall on per-module locks), and `sort_cost` orders initially-ready jobs by
/// descending rank/cost (LPT).
pub(package) struct Jobs {
    pub(package) n: usize,
    pub(package) pending: Vector<u32>,
    pub(package) succ_off: Vector<u32>,
    pub(package) succ: Vector<u32>,
    pub(package) order: Vector<u32>,
    pub(package) est: Vector<u64>,
    pub(package) cost: Vector<u64>,
    pub(package) level: Vector<u32>,
    pub(package) group: Vector<u32>,
    pub(package) sort_cost: bool,
}

extend Jobs {
    /// `n` jobs with the dependencies in `edges` (`pred << 32 | succ`, each pair once) and the
    /// serial order `order` (every job after its dependencies).
    pub(package) fn from_edges(n: usize, edges: &Vector<u64>, order: Vector<u32>) Jobs {
        let mut j = Jobs::independent(n);
        // Every edge must run forward in the serial order: a backward one is a cycle, which the
        // parallel path would wait on forever.
        let mut pos = Vector::<u32>::new();
        pos.resize_default(n);
        for k in 0..order.len() {
            pos.set(order[k] as usize, k as u32);
        }
        for i in 0..edges.len() {
            assert(
                pos[(edges[i] >> 32) as usize] < pos[(edges[i] & 0xFFFFFFFFu64) as usize],
                "job graph edge against the serial order",
            );
        }
        j.order = order;
        j.succ_off.clear();
        j.succ_off.resize_default(n + 1);
        for i in 0..edges.len() {
            let a = (edges[i] >> 32) as usize;
            let b = (edges[i] & 0xFFFFFFFFu64) as usize;
            j.succ_off.set(a + 1, j.succ_off[a + 1] + 1);
            j.pending.set(b, j.pending[b] + 1);
        }
        for i in 0..n {
            j.succ_off.set(i + 1, j.succ_off[i + 1] + j.succ_off[i]);
        }
        j.succ.resize_default(edges.len());
        let mut fill = Vector::<u32>::new();
        fill.resize_default(n);
        for i in 0..edges.len() {
            let a = (edges[i] >> 32) as usize;
            j.succ.set((j.succ_off[a] + fill[a]) as usize, (edges[i] & 0xFFFFFFFFu64) as u32);
            fill.set(a, fill[a] + 1);
        }
        return j;
    }

    /// `n` independent jobs in index order.
    pub(package) fn independent(n: usize) Jobs {
        let mut j = Jobs {
            n: n,
            pending: Vector::<u32>::new(),
            succ_off: Vector::<u32>::new(),
            succ: Vector::<u32>::new(),
            order: Vector::<u32>::new(),
            est: Vector::<u64>::new(),
            cost: Vector::<u64>::new(),
            level: Vector::<u32>::new(),
            group: Vector::<u32>::new(),
            sort_cost: false,
        };
        j.pending.resize_default(n);
        j.succ_off.resize_default(n + 1);
        j.est.resize_default(n);
        j.cost.resize_default(n);
        j.order.reserve(n);
        for i in 0..n {
            j.order.push(i as u32);
        }
        return j;
    }
}

const fn sort_desc_u64(ids: &mut Vector<u32>, keys: &Vector<u64>) {
    let n = ids.len();
    if n < 2 {
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        sift_u64(ids, keys, start, n);
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        let tmp = ids[0];
        ids.set(0, ids[end]);
        ids.set(end, tmp);
        sift_u64(ids, keys, 0, end);
    }
}

const fn less_desc_u64(a: u32, b: u32, keys: &Vector<u64>) bool {
    let ka = keys[a as usize];
    let kb = keys[b as usize];
    if ka != kb {
        return ka < kb;
    }
    return a > b;
}

const fn sift_u64(ids: &mut Vector<u32>, keys: &Vector<u64>, mut root: usize, end: usize) {
    loop {
        let left = root * 2 + 1;
        if left >= end {
            return;
        }
        let mut pick = left;
        let right = left + 1;
        if right < end && less_desc_u64(ids[right], ids[left], keys) {
            pick = right;
        }
        if !less_desc_u64(ids[pick], ids[root], keys) {
            return;
        }
        let tmp = ids[root];
        ids.set(root, ids[pick]);
        ids.set(pick, tmp);
        root = pick;
    }
}

const fn sort_desc_u32(ids: &mut Vector<u32>, keys: &Vector<u32>) {
    let n = ids.len();
    if n < 2 {
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        sift_u32(ids, keys, start, n);
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        let tmp = ids[0];
        ids.set(0, ids[end]);
        ids.set(end, tmp);
        sift_u32(ids, keys, 0, end);
    }
}

const fn less_desc_u32(a: u32, b: u32, keys: &Vector<u32>) bool {
    let ka = keys[a as usize];
    let kb = keys[b as usize];
    if ka != kb {
        return ka < kb;
    }
    return a > b;
}

const fn sift_u32(ids: &mut Vector<u32>, keys: &Vector<u32>, mut root: usize, end: usize) {
    loop {
        let left = root * 2 + 1;
        if left >= end {
            return;
        }
        let mut pick = left;
        let right = left + 1;
        if right < end && less_desc_u32(ids[right], ids[left], keys) {
            pick = right;
        }
        if !less_desc_u32(ids[pick], ids[root], keys) {
            return;
        }
        let tmp = ids[root];
        ids.set(root, ids[pick]);
        ids.set(pick, tmp);
        root = pick;
    }
}

fn delay_if(j: u32, seed: u32) {
    if seed != 0 {
        let h = j.wrapping_mul(0x9E3779B1u32) ^ seed.wrapping_mul(0x85EBCA6Bu32);
        prt::sleep_ns(((h >> 24 & 3) as i64 + 1) * 100000);
    }
}

fn compute_ranks(g: &Jobs) Vector<u32> {
    let mut rank = Vector::<u32>::new();
    rank.resize_default(g.n);
    let mut k = g.order.len();
    while k > 0 {
        k -= 1;
        let j = g.order[k] as usize;
        let mut best: u64 = 0;
        for e in g.succ_off[j] as usize..g.succ_off[j + 1] as usize {
            let s = rank[g.succ[e] as usize] as u64;
            if s > best {
                best = s;
            }
        }
        let sum = best + if g.cost[j] == 0 {
            1u64
        } else {
            g.cost[j]
        };
        rank.set(
            j,
            if sum > 0xFFFFFFFFu64 {
                0xFFFFFFFFu32
            } else {
                sum as u32
            },
        );
    }
    return rank;
}

// ============================================================================
// Mode A: Independent jobs (`g.succ.len() == 0`) — single lockless fetch_add
// ============================================================================

struct IndepWorker {
    g: *const Jobs,
    ready: *const u32,
    n: usize,
    next: *mut usize,
    run: fn(*mut void, u32, usize) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
    seed: u32,
    wid: usize,
}

unsafe extend IndepWorker as Send {}

fn run_indep_worker(w: IndepWorker) {
    let run = w.run;
    loop {
        let k = unsafe atomic::add_usize(w.next, 1, 0);
        if k >= w.n {
            return;
        }
        let j = unsafe *(w.ready + k);
        delay_if(j, w.seed);
        if w.ctl != null {
            (unsafe &*w.ctl).acquire(unsafe (&*w.g).est[j as usize]);
        }
        run(w.ctx, j, w.wid);
        if w.ctl != null {
            (unsafe &*w.ctl).release(unsafe (&*w.g).est[j as usize]);
        }
    }
}

// ============================================================================
// Mode B: Level-aware / plain DAG — lockless flat slices per level.
// Workers pop bottom-up starting from `floor` so lower-level dependencies finish
// before higher-level jobs wait on them, guaranteeing deadlock freedom.
// ============================================================================

@ordered
struct DagState {
    // Line 0+: read-only job graph & dispatch pointers (never mutated by workers).
    g: *const Jobs,
    pend: *mut u32,
    buf: *mut u32,
    lvl_off: *const usize,
    lvl_head: *mut usize, // strided by `LVL_STRIDE` usizes so each level sits on its own cache line
    lvl_tail: *mut usize, // strided by `LVL_STRIDE` usizes so each level sits on its own cache line
    nlevels: usize,
    has_levels: bool,
    run: fn(*mut void, u32, usize) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
    seed: u32,
    // Separate cache lines for hot cross-worker atomics (`floor`, `done`, `waiters` + wake lock).
    floor: mem_cache::CachePadded<UnsafeCell<usize>>,
    done: mem_cache::CachePadded<UnsafeCell<usize>>,
    waiters: mem_cache::CachePadded<UnsafeCell<u32>>,
    wake_mu: psync::Mutex<u32>,
    wake_cv: psync::Condvar,
}

struct DagWorker {
    st: *const DagState,
    wid: usize,
}

unsafe extend DagWorker as Send {}

fn dag_has_ready_any(st: &DagState) bool {
    let f = unsafe atomic::load_usize(st.floor.get().get(), 4);
    for l in f..st.nlevels {
        let end = unsafe *(st.lvl_off + l + 1);
        let h = unsafe atomic::load_usize(unsafe (st.lvl_head + l * LVL_STRIDE), 4);
        if h >= end {
            continue;
        }
        if h < unsafe atomic::load_usize(unsafe (st.lvl_tail + l * LVL_STRIDE), 4) {
            return true;
        }
        if unsafe atomic::load_u32(unsafe (st.buf + h), 4) != EMPTY_JOB {
            return true;
        }
    }
    return false;
}

fn dag_finish_job(st: &DagState, g: &Jobs, j: u32) bool {
    let mut pushed: usize = 0;
    for k in g.succ_off[j as usize] as usize..g.succ_off[j as usize + 1] as usize {
        let s = g.succ[k];
        let left = unsafe atomic::sub_u32(unsafe (st.pend + s as usize), 1, 3);
        if left == 1 {
            let sl = if st.has_levels {
                g.level[s as usize] as usize
            } else {
                0
            };
            let pos = unsafe atomic::add_usize(unsafe (st.lvl_tail + sl * LVL_STRIDE), 1, 0);
            unsafe atomic::store_u32(unsafe (st.buf + pos), s, 4);
            pushed += 1;
        }
    }
    let prev_done = unsafe atomic::add_usize(st.done.get().get(), 1, 4);
    if prev_done + 1 >= g.n {
        if unsafe atomic::load_u32(st.waiters.get().get(), 4) != 0 {
            let _g = st.wake_mu.lock();
            st.wake_cv.notify_all();
        }
        return true;
    }
    if pushed > 0 && unsafe atomic::load_u32(st.waiters.get().get(), 4) != 0 {
        let _g = st.wake_mu.lock();
        if pushed == 1 {
            st.wake_cv.notify_one();
        } else {
            st.wake_cv.notify_some(pushed);
        }
    }
    return false;
}

fn run_dag_worker(w: DagWorker) {
    let st = unsafe &*w.st;
    let g = unsafe &*st.g;
    let n = g.n;
    let run = st.run;
    loop {
        let mut j = EMPTY_JOB;
        let mut f = unsafe atomic::load_usize(st.floor.get().get(), 0);
        let mut saw_inflight = false;
        let mut l = f;
        while l < st.nlevels {
            let end = unsafe *(st.lvl_off + l + 1);
            let h = unsafe atomic::load_usize(unsafe (st.lvl_head + l * LVL_STRIDE), 0);
            if h >= end {
                if l == f {
                    let _ = unsafe atomic::cas_usize(st.floor.get().get(), f, f + 1, true, 0, 0);
                    f += 1;
                }
                l += 1;
                continue;
            }
            let v = unsafe atomic::load_u32(unsafe (st.buf + h), 1);
            if v != EMPTY_JOB {
                if unsafe atomic::cas_usize(unsafe (st.lvl_head + l * LVL_STRIDE), h, h + 1, true, 1, 0) {
                    j = v;
                    break;
                }
                continue;
            }
            if h < unsafe atomic::load_usize(unsafe (st.lvl_tail + l * LVL_STRIDE), 0) {
                saw_inflight = true;
                break;
            }
            l += 1;
        }
        if j == EMPTY_JOB {
            if unsafe atomic::load_usize(st.done.get().get(), 1) >= n {
                return;
            }
            if saw_inflight {
                prt::yield_now();
                continue;
            }
            let _ = unsafe atomic::add_u32(st.waiters.get().get(), 1, 4);
            let guard = st.wake_mu.lock();
            if !dag_has_ready_any(st) && unsafe atomic::load_usize(st.done.get().get(), 4) < n {
                st.wake_cv.wait_masked(&guard);
            }
            let _ = unsafe atomic::sub_u32(st.waiters.get().get(), 1, 4);
            continue;
        }
        delay_if(j, st.seed);
        if st.ctl != null {
            (unsafe &*st.ctl).acquire(g.est[j as usize]);
        }
        run(st.ctx, j, w.wid);
        if st.ctl != null {
            (unsafe &*st.ctl).release(g.est[j as usize]);
        }
        if dag_finish_job(st, g, j) {
            return;
        }
    }
}

// ============================================================================
// Mode C: Grouped DAG (`g.group.len() == g.n`) — lockless per-group queues
// backed by a compact `u64` ready bitset and atomic `grp_busy` ownership flags.
// Workers never stall on per-module locks and drain consecutive ready jobs of
// the same module in hot cache.
// ============================================================================

@ordered
struct GrpState {
    // Line 0+: read-only dispatch & group-table pointers.
    g: *const Jobs,
    pend: *mut u32,
    buf: *mut u32,
    grp_off: *const usize,
    grp_head: *mut usize,
    grp_tail: *mut usize,
    grp_busy: *mut u32,
    grp_ready: *mut u64,
    ngroups: usize, // `0..ngroups` are exclusive groups; bucket `ngroups` is ungrouped
    nwords: usize,
    run: fn(*mut void, u32, usize) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
    seed: u32,
    // Separate cache lines for hot completion counter vs sleeper wake state.
    done: mem_cache::CachePadded<UnsafeCell<usize>>,
    waiters: mem_cache::CachePadded<UnsafeCell<u32>>,
    wake_mu: psync::Mutex<u32>,
    wake_cv: psync::Condvar,
}

struct GrpWorker {
    st: *const GrpState,
    wid: usize,
}

unsafe extend GrpWorker as Send {}

fn grp_push(st: &GrpState, s: u32, own_gr: usize) bool {
    let g = unsafe &*st.g;
    let raw = g.group[s as usize];
    let gr = if raw == NO_GROUP {
        st.ngroups
    } else {
        raw as usize
    };
    let pos = unsafe atomic::add_usize(unsafe (st.grp_tail + gr), 1, 4);
    unsafe atomic::store_u32(unsafe (st.buf + pos), s, 4);
    if gr < st.ngroups {
        if gr != own_gr {
            let _ = unsafe atomic::or_u64(unsafe (st.grp_ready + (gr >> 6)), 1u64 << (gr & 63) as u64, 4);
            return true;
        }
        return false;
    }
    return true;
}

fn grp_has_claimable(st: &GrpState) bool {
    // Check ungrouped bucket first.
    let ug = st.ngroups;
    let uh = unsafe atomic::load_usize(unsafe (st.grp_head + ug), 4);
    if uh < unsafe *(st.grp_off + ug + 1) && uh < unsafe atomic::load_usize(unsafe (st.grp_tail + ug), 4) {
        return true;
    }
    for wi in 0..st.nwords {
        let mut w = unsafe atomic::load_u64(unsafe (st.grp_ready + wi), 4);
        while w != 0 {
            let bit = w & 0u64.wrapping_sub(w);
            let gr = wi * 64 + bit.trailing_zeros();
            if gr < st.ngroups && unsafe atomic::load_u32(unsafe (st.grp_busy + gr), 4) == 0 {
                return true;
            }
            w ^= bit;
        }
    }
    return false;
}

fn grp_pop_ungrouped(st: &GrpState, inflight: &mut bool) u32 {
    let ug = st.ngroups;
    let end = unsafe *(st.grp_off + ug + 1);
    loop {
        let h = unsafe atomic::load_usize(unsafe (st.grp_head + ug), 0);
        if h >= end {
            return EMPTY_JOB;
        }
        let v = unsafe atomic::load_u32(unsafe (st.buf + h), 1);
        if v != EMPTY_JOB {
            if unsafe atomic::cas_usize(unsafe (st.grp_head + ug), h, h + 1, true, 1, 0) {
                return v;
            }
            continue;
        }
        if h < unsafe atomic::load_usize(unsafe (st.grp_tail + ug), 0) {
            *inflight = true;
        }
        return EMPTY_JOB;
    }
}

fn grp_run_one(st: &GrpState, j: u32, wid: usize, own_gr: usize) bool {
    let g = unsafe &*st.g;
    delay_if(j, st.seed);
    if st.ctl != null {
        (unsafe &*st.ctl).acquire(g.est[j as usize]);
    }
    let run = st.run;
    run(st.ctx, j, wid);
    if st.ctl != null {
        (unsafe &*st.ctl).release(g.est[j as usize]);
    }
    let mut wake_other: usize = 0;
    for k in g.succ_off[j as usize] as usize..g.succ_off[j as usize + 1] as usize {
        let s = g.succ[k];
        let left = unsafe atomic::sub_u32(unsafe (st.pend + s as usize), 1, 3);
        if left == 1 && grp_push(st, s, own_gr) {
            wake_other += 1;
        }
    }
    let prev_done = unsafe atomic::add_usize(st.done.get().get(), 1, 4);
    if prev_done + 1 >= g.n {
        if unsafe atomic::load_u32(st.waiters.get().get(), 4) != 0 {
            let _g = st.wake_mu.lock();
            st.wake_cv.notify_all();
        }
        return true;
    }
    if wake_other > 0 && unsafe atomic::load_u32(st.waiters.get().get(), 4) != 0 {
        let _g = st.wake_mu.lock();
        if wake_other == 1 {
            st.wake_cv.notify_one();
        } else {
            st.wake_cv.notify_some(wake_other);
        }
    }
    return false;
}

fn run_grp_worker(w: GrpWorker) {
    let st = unsafe &*w.st;
    let g = unsafe &*st.g;
    let n = g.n;
    loop {
        // 1. Prioritize ungrouped jobs (e.g., prelude gate or cross-module SCCs).
        let mut saw_inflight = false;
        let uj = grp_pop_ungrouped(st, &mut saw_inflight);
        if uj != EMPTY_JOB {
            if grp_run_one(st, uj, w.wid, st.ngroups) {
                return;
            }
            continue;
        }
        // 2. Claim the highest-priority (lowest index) ready, unowned group.
        let mut claimed = st.ngroups;
        for wi in 0..st.nwords {
            let mut bits = unsafe atomic::load_u64(unsafe (st.grp_ready + wi), 1);
            while bits != 0 {
                let bit = bits & 0u64.wrapping_sub(bits);
                let gr = wi * 64 + bit.trailing_zeros();
                if gr < st.ngroups && unsafe atomic::load_u32(unsafe (st.grp_busy + gr), 0) == 0 {
                    if unsafe atomic::cas_u32(unsafe (st.grp_busy + gr), 0, 1, true, 1, 0) {
                        claimed = gr;
                        break;
                    }
                }
                bits ^= bit;
            }
            if claimed < st.ngroups {
                break;
            }
        }
        if claimed < st.ngroups {
            // We exclusively own `claimed`: drain its ready jobs in hot cache.
            let gr = claimed;
            let hp = unsafe (st.grp_head + gr);
            let tp = unsafe (st.grp_tail + gr);
            let mut h = unsafe atomic::load_usize(hp, 0);
            loop {
                let t = unsafe atomic::load_usize(tp, 1);
                if h >= t {
                    break;
                }
                let mut v = unsafe atomic::load_u32(unsafe (st.buf + h), 1);
                while v == EMPTY_JOB {
                    prt::yield_now();
                    v = unsafe atomic::load_u32(unsafe (st.buf + h), 1);
                }
                h += 1;
                unsafe atomic::store_usize(hp, h, 2);
                if grp_run_one(st, v, w.wid, gr) {
                    unsafe atomic::store_u32(unsafe (st.grp_busy + gr), 0, 2);
                    return;
                }
            }
            // Clear ready bit, release ownership, and Dekker re-check against concurrent pushes.
            let bit = 1u64 << (gr & 63) as u64;
            let _ = unsafe atomic::and_u64(unsafe (st.grp_ready + (gr >> 6)), ~bit, 4);
            unsafe atomic::store_u32(unsafe (st.grp_busy + gr), 0, 4);
            if h < unsafe atomic::load_usize(tp, 4) {
                let _ = unsafe atomic::or_u64(unsafe (st.grp_ready + (gr >> 6)), bit, 4);
                if unsafe atomic::load_u32(st.waiters.get().get(), 4) != 0 {
                    let _g = st.wake_mu.lock();
                    st.wake_cv.notify_one();
                }
            }
            continue;
        }
        if unsafe atomic::load_usize(st.done.get().get(), 1) >= n {
            return;
        }
        if saw_inflight {
            prt::yield_now();
            continue;
        }
        let _ = unsafe atomic::add_u32(st.waiters.get().get(), 1, 4);
        let guard = st.wake_mu.lock();
        if !grp_has_claimable(st) && unsafe atomic::load_usize(st.done.get().get(), 4) < n {
            st.wake_cv.wait_masked(&guard);
        }
        let _ = unsafe atomic::sub_u32(st.waiters.get().get(), 1, 4);
    }
}

struct PlainWrap {
    run: fn(*mut void, u32) void,
    ctx: *mut void,
}

fn plain_trampoline(ctx: *mut void, j: u32, _wid: usize) {
    let w = unsafe &*(ctx as *const PlainWrap);
    let f = w.run;
    f(w.ctx, j);
}

/// Run every job of `g` through `run(ctx, job)`: in `order` on the calling thread when `workers`
/// is 1, else on a fixed pool of `workers` workers over lockless queues.
pub(package) fn run_jobs(
    g: &mut Jobs,
    workers: u32,
    run: fn(*mut void, u32) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
) {
    let mut w = PlainWrap { run: run, ctx: ctx };
    run_jobs_workers(g, workers, plain_trampoline, &mut w, ctl);
}

/// Run every job of `g` through `run(ctx, job, worker_id)`, where `worker_id` is in `0..nworkers`
/// (`0` when serial), giving each worker a stable slot index with no pool lock.
pub(package) fn run_jobs_workers(
    g: &mut Jobs,
    workers: u32,
    run: fn(*mut void, u32, usize) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
) {
    if workers <= 1 || g.n <= 1 {
        for k in 0..g.order.len() {
            run(ctx, g.order[k], 0);
        }
        return;
    }
    prt::set_worker_count(workers as usize);
    prt::set_stack_size(8usize << 20); // the checker's expression recursion outgrows the default task stack
    let nworkers = (workers as usize).min(g.n);
    let mut seed: u32 = 0;
    if let Some(dv) = stdlib::get_env("SC_TASK_DELAY") {
        seed = dv.as_str().parse_u32().unwrap_or(0);
        if seed == 0 {
            seed = 1;
        }
    }

    // Mode A: independent jobs (`g.succ.len() == 0`).
    if g.succ.len() == 0 {
        let mut ready = Vector::<u32>::with_capacity(g.n);
        if g.sort_cost {
            for j in 0..g.n {
                ready.push(j as u32);
            }
            sort_desc_u64(&mut ready, &g.cost);
        } else {
            let mut top: usize = 0;
            for j in 1..g.n {
                if g.cost[j] > g.cost[top] {
                    top = j;
                }
            }
            ready.push(top as u32);
            for j in 0..g.n {
                if j != top {
                    ready.push(j as u32);
                }
            }
        }
        let wg = psync::WaitGroup::new();
        wg.add(nworkers as i64);
        let mut next: usize = 0;
        let next_ptr: *mut usize = &mut next;
        let ready_ptr: *const u32 = ready.as_ptr();
        let gp: *const Jobs = g;
        for wid in 0..nworkers {
            let wgc = wg.clone();
            let iw = IndepWorker {
                g: gp,
                ready: ready_ptr,
                n: g.n,
                next: next_ptr,
                run: run,
                ctx: ctx,
                ctl: ctl,
                seed: seed,
                wid: wid,
            };
            launch || {
                run_indep_worker(iw);
                wgc.done();
            };
        }
        wg.wait_masked();
        return;
    }

    let rank = compute_ranks(g);

    // Mode C: grouped DAG (`g.group.len() == g.n`, exclusive per-group scheduling).
    if g.group.len() == g.n {
        let mut ngroups: usize = 0;
        for j in 0..g.n {
            if g.group[j] != NO_GROUP && g.group[j] as usize + 1 > ngroups {
                ngroups = g.group[j] as usize + 1;
            }
        }
        let nbuckets = ngroups + 1;
        let mut grp_off = Vector::<usize>::new();
        grp_off.resize_default(nbuckets + 1);
        for j in 0..g.n {
            let gr = if g.group[j] == NO_GROUP {
                ngroups
            } else {
                g.group[j] as usize
            };
            grp_off.set(gr + 1, grp_off[gr + 1] + 1);
        }
        for gr in 0..nbuckets {
            grp_off.set(gr + 1, grp_off[gr + 1] + grp_off[gr]);
        }
        let mut buf = Vector::<u32>::with_capacity(g.n);
        for _ in 0..g.n {
            buf.push(EMPTY_JOB);
        }
        let mut grp_head = Vector::<usize>::with_capacity(nbuckets);
        let mut grp_tail = Vector::<usize>::with_capacity(nbuckets);
        for gr in 0..nbuckets {
            grp_head.push(grp_off[gr]);
            grp_tail.push(grp_off[gr]);
        }
        let mut grp_busy = Vector::<u32>::new();
        grp_busy.resize_default(ngroups.max(1));
        let nwords = (ngroups + 63) / 64;
        let mut grp_ready = Vector::<u64>::new();
        grp_ready.resize_default(nwords.max(1));

        let mut ready = Vector::<u32>::new();
        for j in 0..g.n {
            if g.pending[j] == 0 {
                ready.push(j as u32);
            }
        }
        if g.sort_cost {
            sort_desc_u32(&mut ready, &rank);
        }
        for i in 0..ready.len() {
            let j = ready[i];
            let gr = if g.group[j as usize] == NO_GROUP {
                ngroups
            } else {
                g.group[j as usize] as usize
            };
            let pos = grp_tail[gr];
            buf.set(pos, j);
            grp_tail.set(gr, pos + 1);
            if gr < ngroups {
                grp_ready.set(gr >> 6, grp_ready[gr >> 6] | 1u64 << (gr & 63) as u64);
            }
        }
        let pend: *mut u32 = g.pending.index_mut(0);
        if g.succ.len() > 0 {
            interleave_u32(g.succ.index_mut(0), g.succ.len());
        }
        interleave_u32(pend, g.n);
        interleave_u32(buf.index_mut(0), g.n);
        let st = GrpState {
            g: g,
            pend: pend,
            buf: buf.index_mut(0),
            grp_off: grp_off.as_ptr(),
            grp_head: grp_head.index_mut(0),
            grp_tail: grp_tail.index_mut(0),
            grp_busy: grp_busy.index_mut(0),
            grp_ready: grp_ready.index_mut(0),
            ngroups: ngroups,
            nwords: nwords,
            run: run,
            ctx: ctx,
            ctl: ctl,
            seed: seed,
            done: mem_cache::CachePadded::<UnsafeCell<usize>>::new(UnsafeCell::new(0usize)),
            waiters: mem_cache::CachePadded::<UnsafeCell<u32>>::new(UnsafeCell::new(0u32)),
            wake_mu: psync::Mutex::<u32>::new(0),
            wake_cv: psync::Condvar::new(),
        };
        let wg = psync::WaitGroup::new();
        wg.add(nworkers as i64);
        let stp: *const GrpState = &st;
        for wid in 0..nworkers {
            let wgc = wg.clone();
            let gw = GrpWorker { st: stp, wid: wid };
            launch || {
                run_grp_worker(gw);
                wgc.done();
            };
        }
        wg.wait_masked();
        return;
    }

    // Mode B: plain or level-aware DAG.
    let has_levels = g.level.len() == g.n;
    let mut nlevels: usize = 1;
    if has_levels {
        let mut ml: u32 = 0;
        for j in 0..g.n {
            if g.level[j] > ml {
                ml = g.level[j];
            }
        }
        nlevels = ml as usize + 1;
    }
    let mut lvl_off = Vector::<usize>::new();
    lvl_off.resize_default(nlevels + 1);
    if has_levels {
        for j in 0..g.n {
            let l = g.level[j] as usize;
            lvl_off.set(l + 1, lvl_off[l + 1] + 1);
        }
        for l in 0..nlevels {
            lvl_off.set(l + 1, lvl_off[l + 1] + lvl_off[l]);
        }
    } else {
        lvl_off.set(1, g.n);
    }

    let mut buf = Vector::<u32>::with_capacity(g.n);
    for _ in 0..g.n {
        buf.push(EMPTY_JOB);
    }
    let mut lvl_head = Vector::<usize>::with_capacity(nlevels * LVL_STRIDE);
    let mut lvl_tail = Vector::<usize>::with_capacity(nlevels * LVL_STRIDE);
    for l in 0..nlevels {
        lvl_head.push(lvl_off[l]);
        lvl_tail.push(lvl_off[l]);
        for _ in 1..LVL_STRIDE {
            lvl_head.push(0);
            lvl_tail.push(0);
        }
    }

    let mut ready = Vector::<u32>::new();
    let mut top: usize = 0;
    for j in 0..g.n {
        if g.pending[j] == 0 {
            if ready.len() == 0 || rank[j] > rank[ready[top] as usize] {
                top = ready.len();
            }
            ready.push(j as u32);
        }
    }
    if g.sort_cost {
        sort_desc_u32(&mut ready, &rank);
        for i in 0..ready.len() {
            let j = ready[i];
            let sl = if has_levels {
                g.level[j as usize] as usize
            } else {
                0
            };
            let pos = lvl_tail[sl * LVL_STRIDE];
            buf.set(pos, j);
            lvl_tail.set(sl * LVL_STRIDE, pos + 1);
        }
    } else if ready.len() > 0 {
        let j0 = ready[top];
        let sl0 = if has_levels {
            g.level[j0 as usize] as usize
        } else {
            0
        };
        let p0 = lvl_tail[sl0 * LVL_STRIDE];
        buf.set(p0, j0);
        lvl_tail.set(sl0 * LVL_STRIDE, p0 + 1);
        for i in 0..ready.len() {
            if i != top {
                let j = ready[i];
                let sl = if has_levels {
                    g.level[j as usize] as usize
                } else {
                    0
                };
                let pos = lvl_tail[sl * LVL_STRIDE];
                buf.set(pos, j);
                lvl_tail.set(sl * LVL_STRIDE, pos + 1);
            }
        }
    }

    let pend: *mut u32 = g.pending.index_mut(0);
    if g.succ.len() > 0 {
        interleave_u32(g.succ.index_mut(0), g.succ.len());
    }
    interleave_u32(pend, g.n);
    interleave_u32(buf.index_mut(0), g.n);
    let st = DagState {
        g: g,
        pend: pend,
        buf: buf.index_mut(0),
        lvl_off: lvl_off.as_ptr(),
        lvl_head: lvl_head.index_mut(0),
        lvl_tail: lvl_tail.index_mut(0),
        nlevels: nlevels,
        has_levels: has_levels,
        run: run,
        ctx: ctx,
        ctl: ctl,
        seed: seed,
        floor: mem_cache::CachePadded::<UnsafeCell<usize>>::new(UnsafeCell::new(0usize)),
        done: mem_cache::CachePadded::<UnsafeCell<usize>>::new(UnsafeCell::new(0usize)),
        waiters: mem_cache::CachePadded::<UnsafeCell<u32>>::new(UnsafeCell::new(0u32)),
        wake_mu: psync::Mutex::<u32>::new(0),
        wake_cv: psync::Condvar::new(),
    };
    let wg = psync::WaitGroup::new();
    wg.add(nworkers as i64);
    let stp: *const DagState = &st;
    for wid in 0..nworkers {
        let wgc = wg.clone();
        let dw = DagWorker { st: stp, wid: wid };
        launch || {
            run_dag_worker(dw);
            wgc.done();
        };
    }
    wg.wait_masked();
}
