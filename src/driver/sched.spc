// The item job runner: a dependency graph of bounded jobs executed on a fixed worker pool over
// lockless queues. A job runs once every job it depends on has completed; the job that completes
// the last dependency pushes it into the lockless ready queue. One worker (`jobs == 1`) runs the
// graph in its stable order on the calling thread, with no runtime, so the serial pipeline and the
// parallel one execute one code path over one graph.
import stdlib;
import std::parallel::atomics as atm;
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
fn interleave_bytes(p: *mut void, bytes: usize) {
    if bytes >= 16384 * 4 && numa::node_count() > 1 {
        let _ = unsafe numa::set_memory_policy(p, bytes, numa::MemPolicy::Interleave(0));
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

struct IndepState {
    g: *const Jobs,
    ready: Vector<u32>,
    next: atm::Atomic<usize>,
    run: fn(*mut void, u32, usize) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
    seed: u32,
}

struct IndepWorker {
    st: *const IndepState,
    wid: usize,
}

unsafe extend IndepWorker as Send {}

fn run_indep_worker(w: IndepWorker) {
    let st = unsafe &*w.st;
    let g = unsafe &*st.g;
    let n = st.ready.len();
    let run = st.run;
    loop {
        let k = st.next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if k >= n {
            return;
        }
        let j = st.ready[k];
        delay_if(j, st.seed);
        if st.ctl != null {
            let ctl = unsafe &*st.ctl;
            ctl.acquire(g.est[j as usize]);
            run(st.ctx, j, w.wid);
            ctl.release(g.est[j as usize]);
        } else {
            run(st.ctx, j, w.wid);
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
    // Line 0+: read-only job graph & dispatch tables (never mutated by workers).
    g: *const Jobs,
    pend: Vector<atm::Atomic<u32>>,
    buf: Vector<atm::Atomic<u32>>,
    lvl_off: Vector<usize>,
    lvl_head: Vector<atm::Atomic<usize>>, // strided by `LVL_STRIDE` usizes so each level sits on its own cache line
    lvl_tail: Vector<atm::Atomic<usize>>, // strided by `LVL_STRIDE` usizes so each level sits on its own cache line
    nlevels: usize,
    has_levels: bool,
    run: fn(*mut void, u32, usize) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
    seed: u32,
    // Separate cache lines for hot cross-worker atomics (`floor`, `done`, `waiters` + wake lock).
    floor: mem_cache::CachePadded<atm::Atomic<usize>>,
    done: mem_cache::CachePadded<atm::Atomic<usize>>,
    waiters: mem_cache::CachePadded<atm::Atomic<u32>>,
    wake_mu: psync::Mutex<u32>,
    wake_cv: psync::Condvar,
}

struct DagWorker {
    st: *const DagState,
    wid: usize,
}

unsafe extend DagWorker as Send {}

fn dag_has_ready_any(st: &DagState) bool {
    let f = st.floor.get().load(atm::MemoryOrder::SeqCst);
    for l in f..st.nlevels {
        let end = st.lvl_off[l + 1];
        let h = st.lvl_head.at(l * LVL_STRIDE).load(atm::MemoryOrder::SeqCst);
        if h >= end {
            continue;
        }
        if h < st.lvl_tail.at(l * LVL_STRIDE).load(atm::MemoryOrder::SeqCst) {
            return true;
        }
        if st.buf.at(h).load(atm::MemoryOrder::SeqCst) != EMPTY_JOB {
            return true;
        }
    }
    return false;
}

fn dag_finish_job(st: &DagState, g: &Jobs, j: u32) bool {
    let mut pushed: usize = 0;
    for k in g.succ_off[j as usize] as usize..g.succ_off[j as usize + 1] as usize {
        let s = g.succ[k];
        let left = st.pend.at(s as usize).fetch_sub(1, atm::MemoryOrder::AcqRel);
        if left == 1 {
            let sl = if st.has_levels {
                g.level[s as usize] as usize
            } else {
                0
            };
            let pos = st.lvl_tail.at(sl * LVL_STRIDE).fetch_add(1, atm::MemoryOrder::Relaxed);
            st.buf.at(pos).store(s, atm::MemoryOrder::SeqCst);
            pushed += 1;
        }
    }
    let prev_done = st.done.get().fetch_add(1, atm::MemoryOrder::SeqCst);
    if prev_done + 1 >= g.n {
        if st.waiters.get().load(atm::MemoryOrder::SeqCst) != 0 {
            let _g = st.wake_mu.lock();
            st.wake_cv.notify_all();
        }
        return true;
    }
    if pushed > 0 && st.waiters.get().load(atm::MemoryOrder::SeqCst) != 0 {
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
        let mut f = st.floor.get().load(atm::MemoryOrder::Relaxed);
        let mut saw_inflight = false;
        let mut l = f;
        while l < st.nlevels {
            let end = st.lvl_off[l + 1];
            let h = st.lvl_head.at(l * LVL_STRIDE).load(atm::MemoryOrder::Relaxed);
            if h >= end {
                if l == f {
                    let _ = st.floor.get().compare_exchange_weak(
                        f,
                        f + 1,
                        atm::MemoryOrder::Relaxed,
                        atm::MemoryOrder::Relaxed,
                    );
                    f += 1;
                }
                l += 1;
                continue;
            }
            let v = st.buf.at(h).load(atm::MemoryOrder::Acquire);
            if v != EMPTY_JOB {
                if st.lvl_head.at(l * LVL_STRIDE).compare_exchange_weak(
                    h,
                    h + 1,
                    atm::MemoryOrder::Acquire,
                    atm::MemoryOrder::Relaxed,
                ) {
                    j = v;
                    break;
                }
                continue;
            }
            if h < st.lvl_tail.at(l * LVL_STRIDE).load(atm::MemoryOrder::Relaxed) {
                saw_inflight = true;
                break;
            }
            l += 1;
        }
        if j == EMPTY_JOB {
            if st.done.get().load(atm::MemoryOrder::Acquire) >= n {
                return;
            }
            if saw_inflight {
                prt::yield_now();
                continue;
            }
            let _ = st.waiters.get().fetch_add(1, atm::MemoryOrder::SeqCst);
            let guard = st.wake_mu.lock();
            if !dag_has_ready_any(st) && st.done.get().load(atm::MemoryOrder::SeqCst) < n {
                st.wake_cv.wait_masked(&guard);
            }
            let _ = st.waiters.get().fetch_sub(1, atm::MemoryOrder::SeqCst);
            continue;
        }
        delay_if(j, st.seed);
        if st.ctl != null {
            let ctl = unsafe &*st.ctl;
            ctl.acquire(g.est[j as usize]);
            run(st.ctx, j, w.wid);
            ctl.release(g.est[j as usize]);
        } else {
            run(st.ctx, j, w.wid);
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
    // Line 0+: read-only dispatch & group tables.
    g: *const Jobs,
    pend: Vector<atm::Atomic<u32>>,
    buf: Vector<atm::Atomic<u32>>,
    grp_off: Vector<usize>,
    grp_head: Vector<atm::Atomic<usize>>,
    grp_tail: Vector<atm::Atomic<usize>>,
    grp_busy: Vector<atm::Atomic<u32>>,
    grp_ready: Vector<atm::Atomic<u64>>,
    ngroups: usize, // `0..ngroups` are exclusive groups; bucket `ngroups` is ungrouped
    nwords: usize,
    run: fn(*mut void, u32, usize) void,
    ctx: *mut void,
    ctl: *const tctl::Ctl,
    seed: u32,
    // Separate cache lines for hot completion counter vs sleeper wake state.
    done: mem_cache::CachePadded<atm::Atomic<usize>>,
    waiters: mem_cache::CachePadded<atm::Atomic<u32>>,
    wake_mu: psync::Mutex<u32>,
    wake_cv: psync::Condvar,
}

struct GrpWorker {
    st: *const GrpState,
    wid: usize,
}

unsafe extend GrpWorker as Send {}

fn grp_push(st: &GrpState, g: &Jobs, s: u32, own_gr: usize) bool {
    let raw = g.group[s as usize];
    let gr = if raw == NO_GROUP {
        st.ngroups
    } else {
        raw as usize
    };
    let pos = st.grp_tail.at(gr).fetch_add(1, atm::MemoryOrder::SeqCst);
    st.buf.at(pos).store(s, atm::MemoryOrder::SeqCst);
    if gr < st.ngroups {
        if gr != own_gr {
            let _ = st.grp_ready.at(gr >> 6).fetch_or(1u64 << (gr & 63) as u64, atm::MemoryOrder::SeqCst);
            return true;
        }
        return false;
    }
    return true;
}

fn grp_has_claimable(st: &GrpState) bool {
    // Check ungrouped bucket first.
    let ug = st.ngroups;
    let uh = st.grp_head.at(ug).load(atm::MemoryOrder::SeqCst);
    if uh < st.grp_off[ug + 1] && uh < st.grp_tail.at(ug).load(atm::MemoryOrder::SeqCst) {
        return true;
    }
    for wi in 0..st.nwords {
        let mut w = st.grp_ready.at(wi).load(atm::MemoryOrder::SeqCst);
        while w != 0 {
            let bit = w & 0u64.wrapping_sub(w);
            let gr = wi * 64 + bit.trailing_zeros();
            if gr < st.ngroups && st.grp_busy.at(gr).load(atm::MemoryOrder::SeqCst) == 0 {
                return true;
            }
            w ^= bit;
        }
    }
    return false;
}

fn grp_pop_ungrouped(st: &GrpState, inflight: &mut bool) u32 {
    let ug = st.ngroups;
    let end = st.grp_off[ug + 1];
    loop {
        let h = st.grp_head.at(ug).load(atm::MemoryOrder::Relaxed);
        if h >= end {
            return EMPTY_JOB;
        }
        let v = st.buf.at(h).load(atm::MemoryOrder::Acquire);
        if v != EMPTY_JOB {
            if st.grp_head.at(ug).compare_exchange_weak(h, h + 1, atm::MemoryOrder::Acquire, atm::MemoryOrder::Relaxed) {
                return v;
            }
            continue;
        }
        if h < st.grp_tail.at(ug).load(atm::MemoryOrder::Relaxed) {
            *inflight = true;
        }
        return EMPTY_JOB;
    }
}

fn grp_run_one(st: &GrpState, g: &Jobs, j: u32, wid: usize, own_gr: usize) bool {
    delay_if(j, st.seed);
    let run = st.run;
    if st.ctl != null {
        let ctl = unsafe &*st.ctl;
        ctl.acquire(g.est[j as usize]);
        run(st.ctx, j, wid);
        ctl.release(g.est[j as usize]);
    } else {
        run(st.ctx, j, wid);
    }
    let mut wake_other: usize = 0;
    for k in g.succ_off[j as usize] as usize..g.succ_off[j as usize + 1] as usize {
        let s = g.succ[k];
        let left = st.pend.at(s as usize).fetch_sub(1, atm::MemoryOrder::AcqRel);
        if left == 1 && grp_push(st, g, s, own_gr) {
            wake_other += 1;
        }
    }
    let prev_done = st.done.get().fetch_add(1, atm::MemoryOrder::SeqCst);
    if prev_done + 1 >= g.n {
        if st.waiters.get().load(atm::MemoryOrder::SeqCst) != 0 {
            let _g = st.wake_mu.lock();
            st.wake_cv.notify_all();
        }
        return true;
    }
    if wake_other > 0 && st.waiters.get().load(atm::MemoryOrder::SeqCst) != 0 {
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
            if grp_run_one(st, g, uj, w.wid, st.ngroups) {
                return;
            }
            continue;
        }
        // 2. Claim the highest-priority (lowest index) ready, unowned group.
        let mut claimed = st.ngroups;
        for wi in 0..st.nwords {
            let mut bits = st.grp_ready.at(wi).load(atm::MemoryOrder::Acquire);
            while bits != 0 {
                let bit = bits & 0u64.wrapping_sub(bits);
                let gr = wi * 64 + bit.trailing_zeros();
                if gr < st.ngroups && st.grp_busy.at(gr).load(atm::MemoryOrder::Relaxed) == 0 {
                    if st.grp_busy.at(gr).compare_exchange_weak(
                        0,
                        1,
                        atm::MemoryOrder::Acquire,
                        atm::MemoryOrder::Relaxed,
                    ) {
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
            let hp = st.grp_head.at(gr);
            let tp = st.grp_tail.at(gr);
            let mut h = hp.load(atm::MemoryOrder::Relaxed);
            loop {
                let t = tp.load(atm::MemoryOrder::Acquire);
                if h >= t {
                    break;
                }
                let mut v = st.buf.at(h).load(atm::MemoryOrder::Acquire);
                while v == EMPTY_JOB {
                    prt::yield_now();
                    v = st.buf.at(h).load(atm::MemoryOrder::Acquire);
                }
                h += 1;
                hp.store(h, atm::MemoryOrder::Release);
                if grp_run_one(st, g, v, w.wid, gr) {
                    st.grp_busy.at(gr).store(0, atm::MemoryOrder::Release);
                    return;
                }
            }
            // Clear ready bit, release ownership, and Dekker re-check against concurrent pushes.
            let bit = 1u64 << (gr & 63) as u64;
            let _ = st.grp_ready.at(gr >> 6).fetch_and(~bit, atm::MemoryOrder::SeqCst);
            st.grp_busy.at(gr).store(0, atm::MemoryOrder::SeqCst);
            if h < tp.load(atm::MemoryOrder::SeqCst) {
                let _ = st.grp_ready.at(gr >> 6).fetch_or(bit, atm::MemoryOrder::SeqCst);
                if st.waiters.get().load(atm::MemoryOrder::SeqCst) != 0 {
                    let _g = st.wake_mu.lock();
                    st.wake_cv.notify_one();
                }
            }
            continue;
        }
        if st.done.get().load(atm::MemoryOrder::Acquire) >= n {
            return;
        }
        if saw_inflight {
            prt::yield_now();
            continue;
        }
        let _ = st.waiters.get().fetch_add(1, atm::MemoryOrder::SeqCst);
        let guard = st.wake_mu.lock();
        if !grp_has_claimable(st) && st.done.get().load(atm::MemoryOrder::SeqCst) < n {
            st.wake_cv.wait_masked(&guard);
        }
        let _ = st.waiters.get().fetch_sub(1, atm::MemoryOrder::SeqCst);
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
        let st = IndepState {
            g: g,
            ready: ready,
            next: atm::Atomic::<usize>::new(0),
            run: run,
            ctx: ctx,
            ctl: ctl,
            seed: seed,
        };
        let stp: *const IndepState = &st;
        for wid in 0..nworkers {
            let wgc = wg.clone();
            let iw = IndepWorker { st: stp, wid: wid };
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
        let mut buf = Vector::<atm::Atomic<u32>>::with_capacity(g.n);
        for _ in 0..g.n {
            buf.push(atm::Atomic::<u32>::new(EMPTY_JOB));
        }
        let mut grp_head = Vector::<atm::Atomic<usize>>::with_capacity(nbuckets);
        let mut grp_tail = Vector::<atm::Atomic<usize>>::with_capacity(nbuckets);
        for gr in 0..nbuckets {
            grp_head.push(atm::Atomic::<usize>::new(grp_off[gr]));
            grp_tail.push(atm::Atomic::<usize>::new(grp_off[gr]));
        }
        let mut grp_busy = Vector::<atm::Atomic<u32>>::with_capacity(ngroups.max(1));
        for _ in 0..ngroups.max(1) {
            grp_busy.push(atm::Atomic::<u32>::new(0));
        }
        let nwords = (ngroups + 63) / 64;
        let mut grp_ready = Vector::<atm::Atomic<u64>>::with_capacity(nwords.max(1));
        for _ in 0..nwords.max(1) {
            grp_ready.push(atm::Atomic::<u64>::new(0));
        }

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
            let pos = grp_tail.at(gr).load(atm::MemoryOrder::Relaxed);
            buf.at(pos).store(j, atm::MemoryOrder::Relaxed);
            grp_tail.at(gr).store(pos + 1, atm::MemoryOrder::Relaxed);
            if gr < ngroups {
                let prev = grp_ready.at(gr >> 6).load(atm::MemoryOrder::Relaxed);
                grp_ready.at(gr >> 6).store(prev | 1u64 << (gr & 63) as u64, atm::MemoryOrder::Relaxed);
            }
        }
        let mut pend = Vector::<atm::Atomic<u32>>::with_capacity(g.n);
        for j in 0..g.n {
            pend.push(atm::Atomic::<u32>::new(g.pending[j]));
        }
        if g.succ.len() > 0 {
            interleave_bytes(g.succ.as_mut_ptr(), g.succ.len() * 4);
        }
        interleave_bytes(pend.as_mut_ptr(), g.n * 4);
        interleave_bytes(buf.as_mut_ptr(), g.n * 4);
        let st = GrpState {
            g: g,
            pend: pend,
            buf: buf,
            grp_off: grp_off,
            grp_head: grp_head,
            grp_tail: grp_tail,
            grp_busy: grp_busy,
            grp_ready: grp_ready,
            ngroups: ngroups,
            nwords: nwords,
            run: run,
            ctx: ctx,
            ctl: ctl,
            seed: seed,
            done: mem_cache::CachePadded::<atm::Atomic<usize>>::new(atm::Atomic::<usize>::new(0usize)),
            waiters: mem_cache::CachePadded::<atm::Atomic<u32>>::new(atm::Atomic::<u32>::new(0u32)),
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

    let mut buf = Vector::<atm::Atomic<u32>>::with_capacity(g.n);
    for _ in 0..g.n {
        buf.push(atm::Atomic::<u32>::new(EMPTY_JOB));
    }
    let mut lvl_head = Vector::<atm::Atomic<usize>>::with_capacity(nlevels * LVL_STRIDE);
    let mut lvl_tail = Vector::<atm::Atomic<usize>>::with_capacity(nlevels * LVL_STRIDE);
    for l in 0..nlevels {
        lvl_head.push(atm::Atomic::<usize>::new(lvl_off[l]));
        lvl_tail.push(atm::Atomic::<usize>::new(lvl_off[l]));
        for _ in 1..LVL_STRIDE {
            lvl_head.push(atm::Atomic::<usize>::new(0));
            lvl_tail.push(atm::Atomic::<usize>::new(0));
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
            let pos = lvl_tail.at(sl * LVL_STRIDE).load(atm::MemoryOrder::Relaxed);
            buf.at(pos).store(j, atm::MemoryOrder::Relaxed);
            lvl_tail.at(sl * LVL_STRIDE).store(pos + 1, atm::MemoryOrder::Relaxed);
        }
    } else if ready.len() > 0 {
        let j0 = ready[top];
        let sl0 = if has_levels {
            g.level[j0 as usize] as usize
        } else {
            0
        };
        let p0 = lvl_tail.at(sl0 * LVL_STRIDE).load(atm::MemoryOrder::Relaxed);
        buf.at(p0).store(j0, atm::MemoryOrder::Relaxed);
        lvl_tail.at(sl0 * LVL_STRIDE).store(p0 + 1, atm::MemoryOrder::Relaxed);
        for i in 0..ready.len() {
            if i != top {
                let j = ready[i];
                let sl = if has_levels {
                    g.level[j as usize] as usize
                } else {
                    0
                };
                let pos = lvl_tail.at(sl * LVL_STRIDE).load(atm::MemoryOrder::Relaxed);
                buf.at(pos).store(j, atm::MemoryOrder::Relaxed);
                lvl_tail.at(sl * LVL_STRIDE).store(pos + 1, atm::MemoryOrder::Relaxed);
            }
        }
    }

    let mut pend = Vector::<atm::Atomic<u32>>::with_capacity(g.n);
    for j in 0..g.n {
        pend.push(atm::Atomic::<u32>::new(g.pending[j]));
    }
    if g.succ.len() > 0 {
        interleave_bytes(g.succ.as_mut_ptr(), g.succ.len() * 4);
    }
    interleave_bytes(pend.as_mut_ptr(), g.n * 4);
    interleave_bytes(buf.as_mut_ptr(), g.n * 4);
    let st = DagState {
        g: g,
        pend: pend,
        buf: buf,
        lvl_off: lvl_off,
        lvl_head: lvl_head,
        lvl_tail: lvl_tail,
        nlevels: nlevels,
        has_levels: has_levels,
        run: run,
        ctx: ctx,
        ctl: ctl,
        seed: seed,
        floor: mem_cache::CachePadded::<atm::Atomic<usize>>::new(atm::Atomic::<usize>::new(0usize)),
        done: mem_cache::CachePadded::<atm::Atomic<usize>>::new(atm::Atomic::<usize>::new(0usize)),
        waiters: mem_cache::CachePadded::<atm::Atomic<u32>>::new(atm::Atomic::<u32>::new(0u32)),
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
