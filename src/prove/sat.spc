// The SAT solver of the contract prover: conflict-driven clause learning over a CNF (`blast::Cnf`),
// with two watched literals (each watch with the clause's other watched literal), first-UIP learning
// with minimization, LBD-based clause reduction, gated root-level failed-literal probing,
// activity-ordered decisions, saved phases and Luby restarts. It is not trusted: a
// refutation writes an LRAT proof (`proof`) that the kernel checks (`Lrat::check`). Each learned
// clause names its hints, the clauses that unit propagation over the negated clause uses, in order:
// the unit clauses of the level-0 literals it reads, the reasons of the resolved and dropped literals
// by trail position, then the conflict.
//
// A literal is `var << 1 | negated`. Clause ids: the CNF's clauses are 1 to m in order; each step of
// the proof adds the next one.
import prove::terms as *;
import prove::blast as *;
import std::simd;

// The answers of `solve`.
pub(package) const SAT_MODEL: u8 = 0;
pub(package) const SAT_REFUTED: u8 = 1;
pub(package) const SAT_ABORT: u8 = 2;

// The conflicts between restarts, times the Luby sequence.
const RESTART_UNIT: u32 = 64;
// Initial conflict threshold and growth step for learned-clause database reduction.
const REDUCE_INIT: u32 = 2000;
const REDUCE_STEP: u32 = 500;
// Keep core (LBD <= 2) and mid-tier (LBD <= 6) learned clauses; only evict high-LBD clauses.
const REDUCE_KEEP_LBD: u16 = 6;
// Root-level failed-literal probing gates, caps, and continue status.
const PROBE_CONT: u8 = 0;
const PROBE_MIN_CLAUSES: usize = 200;
const PROBE_MAX_DRY: u32 = 8;
const PROBE_DRY_STEPS: u32 = 256;
const PROBE_MAX_STEPS: u32 = 4096;
// Clause status flags (`Sat.cflag`).
const CF_LIVE: u8 = 0;
const CF_DELETED: u8 = 1;
const CF_LOCKED: u8 = 2;
// The proof's u32 words, and the activity or increment past which all are halved 30 times.
const PROOF_MAX: usize = 1 << 22;
const ACT_MAX: u64 = 1 << 60;

// A literal's value (`Sat.val`, by literal).
const V_UNSET: u8 = 0;
const V_TRUE: u8 = 1;
const V_FALSE: u8 = 2;
// High bit of a `wlink` entry: set when the watched clause has length 2 (binary clause fast path).
const BIN_BIT: u64 = 1u64 << 63;

pub(package) struct Sat {
    // Clause `c`: its literals [cstart[c], cstart[c] + clen[c]) of `pool`, its proof id. The first two
    // literals are the watched ones.
    cstart: Vector<u32>,
    clen: Vector<u32>,
    cid: Vector<u32>,
    lbd: Vector<u16>,
    cflag: Vector<u8>,
    nclauses: usize,
    cl_cap: usize,
    p_cstart: *mut u32,
    p_clen: *mut u32,
    p_cid: *mut u32,
    p_lbd: *mut u16,
    p_cflag: *mut u8,
    orig_clauses: u32,
    pool: Vector<u32>,
    pool_len: usize,
    pool_cap: usize,
    p_pool: *mut u32,
    // Watch lists: node `2c + k` watches literal `pool[cstart[c] + k]`; `whead` per literal, and per
    // node `wlink`: `BIN_BIT (when len == 2) | other_lit << 32 | next_node`.
    whead: Vector<u32>,
    p_whead: *mut u32,
    wlink: Vector<u64>,
    p_wlink: *mut u64,
    nl: usize,
    val: Vector<u8>,
    p_val: *mut u8,
    level: Vector<u32>,
    p_level: *mut u32,
    reason: Vector<u32>,
    p_reason: *mut u32,
    tpos: Vector<u32>,
    p_tpos: *mut u32,
    unit: Vector<u32>, // the proof id of a level-0 variable's unit clause
    p_unit: *mut u32,
    phase: Vector<bool>,
    p_phase: *mut bool,
    phase_dirty: bool,
    act: Vector<u64>,
    p_act: *mut u64,
    bumped: Vector<u32>,
    p_bumped: *mut u32,
    bumped_len: usize,
    inc: u64,
    // The decision order: the variables of activity above 0 in a max-heap (`hpos`: a variable's place,
    // NONE outside), the others by index from `cursor` on; every unassigned variable is in one of them.
    heap: Vector<u32>,
    p_heap: *mut u32,
    heap_len: usize,
    hpos: Vector<u32>,
    p_hpos: *mut u32,
    cursor: u32,
    // Literal `l` is in the clause `load` reads when `lmark[l] == lstamp`.
    lmark: Vector<u32>,
    p_lmark: *mut u32,
    lstamp: u32,
    trail: Vector<u32>,
    p_trail: *mut u32,
    trail_len: usize,
    lims: Vector<u32>,
    p_lims: *mut u32,
    lims_len: usize,
    qhead: usize,
    seen: Vector<u8>, // 0 unseen, 1 in conflict/removable, 2 known non-redundant in current conflict
    p_seen: *mut u8,
    learnt: Vector<u32>,
    p_learnt: *mut u32,
    learnt_len: usize,
    hints: Vector<u64>, // trail position << 32 | clause id
    p_hints: *mut u64,
    hints_len: usize,
    units: Vector<u32>,
    p_units: *mut u32,
    units_len: usize,
    touched: Vector<u32>,
    p_touched: *mut u32,
    touched_len: usize,
    mstack: Vector<u32>,
    p_mstack: *mut u32,
    lv_mark: Vector<u32>,
    p_lv_mark: *mut u32,
    lv_stamp: u32,
    reduce_cands: Vector<u64>,
    probe_deg: Vector<u32>,
    probe_skip: Vector<u32>,
    p_probe_skip: *mut u32,
    probe_stamp: u32,
    conflicts: u32,
    next_reduce: u32,
    reduce_inc: u32,
    next_id: u32,
    pub(package) steps: u32,
    pub(package) proof: Vector<u32>,
    proof_len: usize,
    proof_cap: usize,
    p_proof: *mut u32,
}

extend Sat {
    pub(package) const fn new() Sat {
        return Sat { inc: 1, next_id: 1, next_reduce: REDUCE_INIT, reduce_inc: REDUCE_INIT };
    }

    @noinline
    fn grow_clauses(self: &mut Self, need: usize) {
        let mut nc = self.cl_cap * 2;
        if nc < 64 {
            nc = 64;
        }
        if nc < need {
            nc = need;
        }
        self.cstart.resize_default(nc);
        self.clen.resize_default(nc);
        self.cid.resize_default(nc);
        self.lbd.resize_default(nc);
        self.cflag.resize_default(nc);
        self.wlink.resize_default(2 * nc);
        self.cl_cap = nc;
        self.p_cstart = self.cstart.as_mut_ptr();
        self.p_clen = self.clen.as_mut_ptr();
        self.p_cid = self.cid.as_mut_ptr();
        self.p_lbd = self.lbd.as_mut_ptr();
        self.p_cflag = self.cflag.as_mut_ptr();
        self.p_wlink = self.wlink.as_mut_ptr();
    }

    @noinline
    fn grow_pool(self: &mut Self, need: usize) {
        let mut nc = self.pool_cap * 2;
        if nc < 256 {
            nc = 256;
        }
        if nc < need {
            nc = need;
        }
        self.pool.resize_default(nc);
        self.pool_cap = nc;
        self.p_pool = self.pool.as_mut_ptr();
    }

    @noinline
    fn grow_proof(self: &mut Self, need: usize) {
        let mut nc = self.proof_cap * 2;
        if nc < 256 {
            nc = 256;
        }
        if nc < need {
            nc = need;
        }
        self.proof.resize_default(nc);
        self.proof_cap = nc;
        self.p_proof = self.proof.as_mut_ptr();
    }

    // Whether variable `v` is true in the model `solve` found.
    pub(package) const fn holds(self: &Self, v: u32) bool {
        return unsafe self.p_val[(v << 1) as usize] == V_TRUE;
    }

    // The decision level at which `solve` assigned variable `v`.
    pub(package) const fn level_of(self: &Self, v: u32) u32 {
        return unsafe self.p_level[v as usize];
    }

    // Whether variable `v` was forced at decision level 0.
    pub(package) const fn root_fixed(self: &Self, v: u32) bool {
        return unsafe self.p_val[(v << 1) as usize] != V_UNSET && unsafe self.p_level[v as usize] == 0;
    }

    // Current VSIDS activity of variable `v`.
    pub(package) const fn activity(self: &Self, v: u32) u64 {
        return unsafe self.p_act[v as usize];
    }

    // Decide `cnf` within `budget` steps: SAT_MODEL (a model, `holds`), SAT_REFUTED (`proof` derives the
    // empty clause) or SAT_ABORT.
    pub(package) fn solve(self: &mut Self, cnf: &Cnf, budget: u32) u8 {
        return self.solve_in(cnf, budget, true);
    }

    // Decide `cnf` within `budget` steps with root-level failed-literal probing controlled by `do_probe`.
    pub(package) fn solve_in(self: &mut Self, cnf: &Cnf, budget: u32, do_probe: bool) u8 {
        let empty = Vector::<u32>::new();
        return self.solve_prior(cnf, budget, do_probe, &empty);
    }

    // Decide `cnf` within `budget` steps, seeding initial VSIDS activity on `prior` variables in order
    // so circuit equivalence checks branch on primary input/control bits before internal Tseitin gates.
    pub(package) fn solve_prior(self: &mut Self, cnf: &Cnf, budget: u32, do_probe: bool, prior: &Vector<u32>) u8 {
        self.reset(cnf.nv);
        let nc = cnf.ends_len;
        if nc > self.cl_cap {
            self.grow_clauses(nc);
        }
        if cnf.lits_len > self.pool_cap {
            self.grow_pool(cnf.lits_len);
        }
        self.steps = 0;
        let mut s: u32 = 0;
        self.next_id = nc as u32 + 1;
        let ep = cnf.p_ends;
        let clits = cnf.p_lits;
        for j in 0..nc {
            let e = unsafe ep[j];
            if !self.load(clits, s, e, j as u32 + 1) {
                return SAT_REFUTED;
            }
            s = e;
        }
        self.orig_clauses = self.nclauses as u32;
        if budget == 0 {
            return SAT_ABORT;
        }
        let c0 = self.propagate();
        if self.steps > budget || self.proof_len > PROOF_MAX {
            return SAT_ABORT;
        }
        if c0 != NONE {
            self.refute_at_root(c0);
            return SAT_REFUTED;
        }
        if do_probe && self.nclauses >= PROBE_MIN_CLAUSES && self.trail_len < cnf.nv as usize {
            let pr = self.probe(budget);
            if pr != PROBE_CONT {
                return pr;
            }
        }
        if prior.len() != 0 {
            let np = prior.len();
            let prp = prior.as_ptr();
            for j in 0..np {
                let v = unsafe prp[j];
                if v == 0 || v >= cnf.nv {
                    continue;
                }
                let vi = v as usize;
                let w = (np - j) as u64 << 2;
                let cur_a = unsafe self.p_act[vi];
                if cur_a == 0 {
                    unsafe self.p_bumped[self.bumped_len] = v;
                    self.bumped_len += 1;
                }
                if w > cur_a {
                    unsafe self.p_act[vi] = w;
                }
                if unsafe self.p_val[(v << 1) as usize] == V_UNSET {
                    let hp = unsafe self.p_hpos[vi];
                    if hp == NONE {
                        self.heap_push(v);
                    } else {
                        self.heap_up(hp);
                    }
                }
            }
        }
        let mut luby_u: u32 = 1;
        let mut luby_v: u32 = 1;
        let mut left = RESTART_UNIT;
        for _k in 0..budget {
            let c = self.propagate();
            if self.steps > budget || self.proof_len > PROOF_MAX {
                return SAT_ABORT;
            }
            if c != NONE {
                if self.lims_len == 0 {
                    self.refute_at_root(c);
                    return SAT_REFUTED;
                }
                self.conflicts += 1;
                self.analyze(c);
                left = left.saturating_sub(1);
                continue;
            }
            if left == 0 {
                // Luby: (u, v) -> (u & -u == v) ? (u + 1, 1) : (u, 2v).
                if (luby_u & luby_u.wrapping_neg()) == luby_v {
                    luby_u += 1;
                    luby_v = 1;
                } else {
                    luby_v = luby_v.saturating_mul(2);
                }
                left = RESTART_UNIT.saturating_mul(luby_v);
                self.backtrack(0);
                if self.conflicts >= self.next_reduce {
                    self.reduce_db();
                }
                continue;
            }
            if self.conflicts >= self.next_reduce {
                self.reduce_db();
            }
            let v = self.pick_var();
            if v == NONE {
                return SAT_MODEL;
            }
            unsafe self.p_lims[self.lims_len] = self.trail_len as u32;
            self.lims_len += 1;
            self.assign(v << 1 | (!unsafe self.p_phase[v as usize]) as u32, NONE);
        }
        return SAT_ABORT;
    }

    // Empty state for `nv` variables: the arrays keep their buffers, with sparse reset of activity/heap.
    fn reset(self: &mut Self, nv: u32) {
        self.nclauses = 0;
        self.orig_clauses = 0;
        self.pool_len = 0;
        let nl = 2 * nv as usize;
        self.nl = nl;
        self.whead.assign_fill(nl, NONE);
        self.val.assign_fill(nl, V_UNSET);
        let n = nv as usize;
        if self.level.len() < n {
            self.level.resize_default(n);
            self.reason.resize_default(n);
            self.tpos.resize_default(n);
            self.unit.resize_default(n);
            self.seen.resize_default(n);
            self.trail.resize_default(n);
            self.lims.resize_default(n);
            self.heap.resize_default(n);
            self.bumped.resize_default(n);
            self.touched.resize_default(n);
            self.mstack.resize_default(n);
        }
        if self.learnt.len() < n + 2 {
            self.learnt.resize_default(n + 2);
            self.hints.resize_default(n + 2);
            self.units.resize_default(n + 2);
        }
        let hpp = self.heap.as_ptr();
        let hposp = self.hpos.as_mut_ptr();
        for j in 0..self.heap_len {
            unsafe hposp[(unsafe hpp[j]) as usize] = NONE;
        }
        self.heap_len = 0;
        if self.hpos.len() < n {
            let old = self.hpos.len();
            self.hpos.reserve(n - old);
            for _ in old..n {
                self.hpos.push(NONE);
            }
        }
        let bmp = self.bumped.as_ptr();
        let actp = self.act.as_mut_ptr();
        for j in 0..self.bumped_len {
            unsafe actp[(unsafe bmp[j]) as usize] = 0;
        }
        self.bumped_len = 0;
        if self.act.len() < n {
            self.act.resize_default(n);
        }
        if self.phase_dirty || self.phase.len() < n {
            self.phase.assign_fill(n, false);
            self.phase_dirty = false;
        }
        if self.lmark.len() < nl {
            self.lmark.resize_default(nl);
        }
        if self.lv_mark.len() <= n {
            self.lv_mark.resize_default(n + 1);
        }
        if self.probe_skip.len() < nl {
            self.probe_skip.resize_default(nl);
        }
        self.p_whead = self.whead.as_mut_ptr();
        self.p_val = self.val.as_mut_ptr();
        self.p_level = self.level.as_mut_ptr();
        self.p_reason = self.reason.as_mut_ptr();
        self.p_tpos = self.tpos.as_mut_ptr();
        self.p_unit = self.unit.as_mut_ptr();
        self.p_phase = self.phase.as_mut_ptr();
        self.p_act = self.act.as_mut_ptr();
        self.p_bumped = self.bumped.as_mut_ptr();
        self.p_heap = self.heap.as_mut_ptr();
        self.p_hpos = self.hpos.as_mut_ptr();
        self.p_lmark = self.lmark.as_mut_ptr();
        self.p_trail = self.trail.as_mut_ptr();
        self.p_lims = self.lims.as_mut_ptr();
        self.p_seen = self.seen.as_mut_ptr();
        self.p_learnt = self.learnt.as_mut_ptr();
        self.p_hints = self.hints.as_mut_ptr();
        self.p_units = self.units.as_mut_ptr();
        self.p_touched = self.touched.as_mut_ptr();
        self.p_mstack = self.mstack.as_mut_ptr();
        self.p_lv_mark = self.lv_mark.as_mut_ptr();
        self.p_probe_skip = self.probe_skip.as_mut_ptr();
        self.p_proof = self.proof.as_mut_ptr();
        self.proof_cap = self.proof.len();
        self.proof_len = 0;
        self.cursor = 0;
        self.trail_len = 0;
        self.lims_len = 0;
        self.touched_len = 0;
        self.learnt_len = 0;
        self.hints_len = 0;
        self.units_len = 0;
        self.reduce_cands.clear_copy();
        self.qhead = 0;
        self.inc = 1;
        self.conflicts = 0;
        self.next_reduce = REDUCE_INIT;
        self.reduce_inc = REDUCE_INIT;
        self.next_id = 1;
    }

    fn load_unit(self: &mut Self, l: u32, id: u32) bool {
        let lv = unsafe self.p_val[l as usize];
        if lv == V_TRUE {
            return true;
        }
        if lv == V_FALSE {
            unsafe self.p_units[0] = unsafe self.p_unit[(l >> 1) as usize];
            unsafe self.p_units[1] = id;
            self.units_len = 2;
            self.empty_step();
            return false;
        }
        self.assign(l, NONE);
        unsafe self.p_unit[(l >> 1) as usize] = id;
        return true;
    }

    // Clause [s, e) of `clits` with proof id `id`: dropped when it holds both a literal and its negation,
    // assigned at level 0 when it is a unit. False when it refutes the clauses loaded before (the
    // proof then ends with the empty clause).
    fn load(self: &mut Self, clits: *const u32, s: u32, e: u32, id: u32) bool {
        let raw = e - s;
        let start = self.pool_len;
        let pp = self.p_pool;
        if raw == 2 {
            let l0 = unsafe clits[s as usize];
            let l1 = unsafe clits[(s + 1) as usize];
            if l0 == (l1 ^ 1) {
                return true;
            }
            if l0 != l1 {
                unsafe pp[start] = l0;
                unsafe pp[start + 1] = l1;
                self.pool_len = start + 2;
                self.add_clause(start as u32, 2, id, 0);
                return true;
            }
            return self.load_unit(l0, id);
        }
        if raw == 3 {
            let l0 = unsafe clits[s as usize];
            let l1 = unsafe clits[(s + 1) as usize];
            let l2 = unsafe clits[(s + 2) as usize];
            if l0 == (l1 ^ 1) || l0 == (l2 ^ 1) || l1 == (l2 ^ 1) {
                return true;
            }
            if l0 != l1 && l0 != l2 && l1 != l2 {
                unsafe pp[start] = l0;
                unsafe pp[start + 1] = l1;
                unsafe pp[start + 2] = l2;
                self.pool_len = start + 3;
                self.add_clause(start as u32, 3, id, 0);
                return true;
            }
        }
        if raw == 1 {
            return self.load_unit(unsafe clits[s as usize], id);
        }
        self.lstamp = self.lstamp.wrapping_add(1);
        if self.lstamp == 0 {
            self.lmark.as_mut_slice().fill(0);
            self.lstamp = 1;
        }
        let st = self.lstamp;
        let lmp = self.p_lmark;
        let mut p = start;
        for j in s..e {
            let l = unsafe clits[j as usize];
            if unsafe lmp[(l ^ 1) as usize] == st {
                return true;
            }
            if unsafe lmp[l as usize] != st {
                unsafe lmp[l as usize] = st;
                unsafe pp[p] = l;
                p += 1;
            }
        }
        let n = (p - start) as u32;
        if n == 0 {
            self.step0(id);
            return false;
        }
        if n == 1 {
            return self.load_unit(unsafe pp[start], id);
        }
        self.pool_len = p;
        self.add_clause(start as u32, n, id, 0);
        return true;
    }

    // The proof step that derives the empty clause from the hint `id`, itself empty.
    fn step0(self: &mut Self, id: u32) {
        unsafe self.p_units[0] = id;
        self.units_len = 1;
        self.empty_step();
    }

    // The empty clause, from the hints in `units`.
    fn empty_step(self: &mut Self) {
        let nu = self.units_len;
        let need = self.proof_len + 3 + nu;
        if need > self.proof_cap {
            self.grow_proof(need);
        }
        let pf = self.p_proof;
        let mut p = self.proof_len;
        unsafe pf[p] = self.next_id;
        self.next_id += 1;
        unsafe pf[p + 1] = 0;
        unsafe pf[p + 2] = nu as u32;
        p += 3;
        let up = self.p_units;
        for j in 0..nu {
            unsafe pf[p + j] = unsafe up[j];
        }
        self.proof_len = p + nu;
        self.proof.truncate_copy(self.proof_len);
        self.proof_cap = self.proof_len;
    }

    @always_inline
    fn add_clause(self: &mut Self, start: u32, n: u32, id: u32, clause_lbd: u16) u32 {
        let c = self.nclauses;
        if unlikely(c == self.cl_cap) {
            self.grow_clauses(c + 1);
        }
        self.nclauses = c + 1;
        unsafe self.p_cstart[c] = start;
        unsafe self.p_clen[c] = n;
        unsafe self.p_cid[c] = id;
        unsafe self.p_lbd[c] = clause_lbd;
        unsafe self.p_cflag[c] = CF_LIVE;
        let bin = if n == 2 {
            BIN_BIT
        } else {
            0u64
        };
        let pp = self.p_pool;
        let l0 = (unsafe pp[start as usize]) as usize;
        let l1 = (unsafe pp[(start + 1) as usize]) as usize;
        let wh = self.p_whead;
        let wl = self.p_wlink;
        let c32 = c as u32;
        let w0 = 2 * c;
        unsafe wl[w0] = bin | l1 as u64 << 32 | (unsafe wh[l0]) as u64;
        unsafe wh[l0] = 2 * c32;
        unsafe wl[w0 + 1] = bin | l0 as u64 << 32 | (unsafe wh[l1]) as u64;
        unsafe wh[l1] = 2 * c32 + 1;
        return c32;
    }

    @always_inline
    fn assign(self: &mut Self, l: u32, r: u32) {
        let v = (l >> 1) as usize;
        let vp = self.p_val;
        unsafe vp[l as usize] = V_TRUE;
        unsafe vp[(l ^ 1) as usize] = V_FALSE;
        let lv = self.lims_len as u32;
        unsafe self.p_level[v] = lv;
        unsafe self.p_reason[v] = r;
        let tn = self.trail_len;
        unsafe self.p_tpos[v] = tn as u32;
        unsafe self.p_trail[tn] = l;
        self.trail_len = tn + 1;
        if lv == 0 && r != NONE {
            self.unit_step(l, r);
        }
    }

    // The unit clause of `l`, propagated at level 0 by clause `r`: its hints are the units of `r`'s
    // other literals, then `r`.
    @noinline
    fn unit_step(self: &mut Self, l: u32, r: u32) {
        let id = self.next_id;
        self.next_id += 1;
        let s = (unsafe self.p_cstart[r as usize]) as usize;
        let n = (unsafe self.p_clen[r as usize]) as usize;
        let need = self.proof_len + 4 + n;
        if need > self.proof_cap {
            self.grow_proof(need);
        }
        let pf = self.p_proof;
        let mut p = self.proof_len;
        unsafe pf[p] = id;
        unsafe pf[p + 1] = 1;
        unsafe pf[p + 2] = l;
        unsafe pf[p + 3] = n as u32;
        p += 4;
        let pp = self.p_pool;
        let up = self.p_unit;
        for j in s..s + n {
            let m = unsafe pp[j];
            if m != l {
                unsafe pf[p] = unsafe up[(m >> 1) as usize];
                p += 1;
            }
        }
        unsafe pf[p] = unsafe self.p_cid[r as usize];
        self.proof_len = p + 1;
        unsafe up[(l >> 1) as usize] = id;
    }

    // Scan `pp[start..end]` (with `end - start >= 8`) for a non-false literal using 8-lane SIMD gather.
    // Outlined so short-clause propagation pays zero SIMD prologue or vector register spills.
    @noinline
    const fn scan_long_clause(val: []u8, pp: *const u32, start: usize, end: usize) usize {
        let vfalse = Simd::<u8, 8>::splat(V_FALSE);
        let all_on = Mask::<8>::splat(true);
        let mut j = start;
        while j + 8 <= end {
            let lits = unsafe simd::load_unaligned::<u32, 8>(pp + j);
            let lvals = unsafe simd::gather_unchecked(val, lits, all_on, vfalse);
            let eq = lvals.equal(vfalse);
            if !eq.all() {
                let nfb = eq.to_bits() ^ 0xFFu64;
                return j + nfb.trailing_zeros();
            }
            j += 8;
        }
        let vp = val.as_ptr();
        while j < end {
            if unsafe vp[(unsafe pp[j]) as usize] != V_FALSE {
                return j;
            }
            j += 1;
        }
        return 0;
    }

    // Propagate the trail from `qhead`: the clause in conflict, or NONE.
    fn propagate(self: &mut Self) u32 {
        let mut steps = self.steps;
        let max_q = self.trail_len + self.nl;
        let vp = self.p_val;
        let wh = self.p_whead;
        let wl = self.p_wlink;
        let pp = self.p_pool;
        let cs = self.p_cstart;
        let cl = self.p_clen;
        let tp = self.p_trail;
        let max_w = 2 * self.nclauses + 1;
        for _q in 0..max_q {
            if self.qhead >= self.trail_len {
                self.steps = steps;
                return NONE;
            }
            let f = unsafe tp[self.qhead] ^ 1;
            self.qhead += 1;
            let mut prev = NONE;
            let mut node = unsafe wh[f as usize];
            for _w in 0..max_w {
                if node == NONE {
                    break;
                }
                steps += 1;
                let link = unsafe wl[node as usize];
                let next = link as u32;
                let other = (link >> 32 & 0x7FFFFFFFu64) as u32;
                let ov = unsafe vp[other as usize];
                if ov == V_TRUE {
                    prev = node;
                    node = next;
                    continue;
                }
                let c = node >> 1;
                if (link & BIN_BIT) != 0 {
                    if ov == V_FALSE {
                        self.steps = steps;
                        self.qhead = self.trail_len;
                        return c;
                    }
                    self.assign(other, c);
                    prev = node;
                    node = next;
                    continue;
                }
                let k = (node & 1) as usize;
                let s = (unsafe cs[c as usize]) as usize;
                let n = (unsafe cl[c as usize]) as usize;
                if n == 3 {
                    let m = unsafe pp[s + 2];
                    if unsafe vp[m as usize] != V_FALSE {
                        unsafe pp[s + 2] = f;
                        unsafe pp[s + k] = m;
                        if prev == NONE {
                            unsafe wh[f as usize] = next;
                        } else {
                            unsafe wl[prev as usize] = unsafe wl[prev as usize] & 0xFFFFFFFF00000000 | next as u64;
                        }
                        unsafe wl[node as usize] = other as u64 << 32 | (unsafe wh[m as usize]) as u64;
                        unsafe wh[m as usize] = node;
                        let pn = (node ^ 1) as usize;
                        unsafe wl[pn] = m as u64 << 32 | unsafe wl[pn] & 0xFFFFFFFF;
                        node = next;
                        continue;
                    }
                    if ov == V_FALSE {
                        self.steps = steps;
                        self.qhead = self.trail_len;
                        return c;
                    }
                    self.assign(other, c);
                    prev = node;
                    node = next;
                    continue;
                }
                let end = s + n;
                let mut found: usize = 0;
                if n >= 10 {
                    found = Sat::scan_long_clause(&self.val, pp, s + 2, end);
                } else {
                    for j in s + 2..end {
                        if unsafe vp[(unsafe pp[j]) as usize] != V_FALSE {
                            found = j;
                            break;
                        }
                    }
                }
                if found != 0 {
                    let m = unsafe pp[found];
                    unsafe pp[found] = f;
                    unsafe pp[s + k] = m;
                    if prev == NONE {
                        unsafe wh[f as usize] = next;
                    } else {
                        unsafe wl[prev as usize] = unsafe wl[prev as usize] & 0xFFFFFFFF00000000 | next as u64;
                    }
                    unsafe wl[node as usize] = other as u64 << 32 | (unsafe wh[m as usize]) as u64;
                    unsafe wh[m as usize] = node;
                    // The other watch's other literal is now `m`.
                    let pn = (node ^ 1) as usize;
                    unsafe wl[pn] = m as u64 << 32 | unsafe wl[pn] & 0xFFFFFFFF;
                    node = next;
                    continue;
                }
                if ov == V_FALSE {
                    self.steps = steps;
                    self.qhead = self.trail_len;
                    return c;
                }
                self.assign(other, c);
                prev = node;
                node = next;
            }
        }
        self.steps = steps;
        return NONE;
    }

    // The empty clause from conflict `c` at level 0: the units of its literals, then `c`.
    fn refute_at_root(self: &mut Self, c: u32) {
        let s = (unsafe self.p_cstart[c as usize]) as usize;
        let n = (unsafe self.p_clen[c as usize]) as usize;
        let pp = self.p_pool;
        let up = self.p_unit;
        let uout = self.p_units;
        for j in 0..n {
            unsafe uout[j] = unsafe up[(unsafe pp[s + j] >> 1) as usize];
        }
        unsafe uout[n] = unsafe self.p_cid[c as usize];
        self.units_len = n + 1;
        self.empty_step();
    }

    // First-UIP learning from conflict `c`: the learned clause, its proof step, the backjump and the
    // assignment it asserts.
    fn analyze(self: &mut Self, c0: u32) {
        let lp = self.p_learnt;
        let hp = self.p_hints;
        let uout = self.p_units;
        unsafe lp[0] = NONE;
        self.learnt_len = 1;
        self.hints_len = 0;
        self.units_len = 0;
        self.touched_len = 0;
        let top = self.lims_len as u32;
        let mut count: u32 = 0;
        let mut abs_lv: u64 = 0;
        let mut c = c0;
        let mut p = NONE;
        let mut idx = self.trail_len;
        let cs = self.p_cstart;
        let cl = self.p_clen;
        let pp = self.p_pool;
        let sp = self.p_seen;
        let lvp = self.p_level;
        let up = self.p_unit;
        let tp = self.p_trail;
        let rp = self.p_reason;
        let tpp = self.p_tpos;
        let cidp = self.p_cid;
        let tchm = self.p_touched;
        for _r in 0..self.trail_len + 1 {
            let s = (unsafe cs[c as usize]) as usize;
            let end = s + (unsafe cl[c as usize]) as usize;
            for j in s..end {
                let q = unsafe pp[j];
                let v = (q >> 1) as usize;
                if q == p || unsafe sp[v] != 0 {
                    continue;
                }
                unsafe sp[v] = 1;
                unsafe tchm[self.touched_len] = v as u32;
                self.touched_len += 1;
                self.bump(v as u32);
                let lv = unsafe lvp[v];
                if lv == 0 {
                    unsafe uout[self.units_len] = unsafe up[v];
                    self.units_len += 1;
                } else if lv == top {
                    count += 1;
                } else {
                    unsafe lp[self.learnt_len] = q;
                    self.learnt_len += 1;
                    abs_lv |= 1u64 << (lv & 63) as u64;
                }
            }
            for _t in 0..idx {
                idx -= 1;
                if unsafe sp[(unsafe tp[idx] >> 1) as usize] == 1 {
                    break;
                }
            }
            p = unsafe tp[idx];
            count -= 1;
            if count == 0 {
                break;
            }
            c = unsafe rp[(p >> 1) as usize];
            unsafe hp[self.hints_len] = (unsafe tpp[(p >> 1) as usize]) as u64 << 32 | (unsafe cidp[c as usize]) as u64;
            self.hints_len += 1;
        }
        unsafe lp[0] = p ^ 1;
        let n_uip = self.hints_len;
        // Drop each literal whose reason's other literals are in the clause, at level 0, or dropped the
        // same way: their reasons join the hints.
        let mut o: usize = 1;
        for j in 1..self.learnt_len {
            let q = unsafe lp[j];
            if unsafe rp[(q >> 1) as usize] == NONE || !self.redundant(q >> 1, abs_lv) {
                unsafe lp[o] = q;
                o += 1;
            }
        }
        self.learnt_len = o;
        let clause_lbd = self.learnt_lbd();
        let total = self.hints_len;
        let rev_only = total == n_uip;
        if !rev_only {
            // `0..n_uip` is strictly descending in trail position; reverse it into ascending order first.
            for j in 0..n_uip / 2 {
                let a = unsafe hp[j];
                let b = unsafe hp[n_uip - 1 - j];
                unsafe hp[j] = b;
                unsafe hp[n_uip - 1 - j] = a;
            }
            if total - n_uip <= 48 {
                for j in n_uip..total {
                    let key = unsafe hp[j];
                    let mut p2 = j;
                    while p2 > 0 && unsafe hp[p2 - 1] > key {
                        unsafe hp[p2] = unsafe hp[p2 - 1];
                        p2 -= 1;
                    }
                    unsafe hp[p2] = key;
                }
            } else {
                sort_u64_ptr(hp, total);
            }
        }
        for j in 0..self.touched_len {
            unsafe sp[(unsafe tchm[j]) as usize] = 0;
        }
        self.inc += self.inc / 19 + 1;
        if self.inc > ACT_MAX {
            self.rescale();
        }
        // The step: the units, the reasons by trail position, the conflict.
        let id = self.next_id;
        self.next_id += 1;
        let ll = self.learnt_len;
        let nu = self.units_len;
        let need = self.proof_len + ll + nu + total + 4;
        if unlikely(need > self.proof_cap) {
            self.grow_proof(need);
        }
        let pf = self.p_proof;
        let mut pw = self.proof_len;
        unsafe pf[pw] = id;
        unsafe pf[pw + 1] = ll as u32;
        pw += 2;
        for j in 0..ll {
            unsafe pf[pw + j] = unsafe lp[j];
        }
        pw += ll;
        unsafe pf[pw] = (nu + total + 1) as u32;
        pw += 1;
        for j in 0..nu {
            unsafe pf[pw + j] = unsafe uout[j];
        }
        pw += nu;
        if rev_only {
            for j in 0..n_uip {
                unsafe pf[pw + j] = (unsafe hp[n_uip - 1 - j]) as u32;
            }
        } else {
            for j in 0..total {
                unsafe pf[pw + j] = (unsafe hp[j]) as u32;
            }
        }
        pw += total;
        unsafe pf[pw] = unsafe cidp[c0 as usize];
        self.proof_len = pw + 1;
        // Backjump to the highest level among the other literals, which goes second (watched).
        let mut back: u32 = 0;
        for j in 1..ll {
            let lv = unsafe lvp[(unsafe lp[j] >> 1) as usize];
            if lv > back {
                back = lv;
                let x = unsafe lp[1];
                unsafe lp[1] = unsafe lp[j];
                unsafe lp[j] = x;
            }
        }
        self.backtrack(back);
        let l = unsafe lp[0];
        if ll == 1 {
            self.assign(l, NONE);
            unsafe up[(l >> 1) as usize] = id;
            return;
        }
        let start = self.pool_len;
        if unlikely(start + ll > self.pool_cap) {
            self.grow_pool(start + ll);
        }
        let pp2 = self.p_pool;
        for j in 0..ll {
            unsafe pp2[start + j] = unsafe lp[j];
        }
        self.pool_len = start + ll;
        let r = self.add_clause(start as u32, ll as u32, id, clause_lbd);
        self.assign(l, r);
    }

    // Distinct decision levels among literals of `self.learnt` (called before backjumping).
    fn learnt_lbd(self: &mut Self) u16 {
        let mut count: u32 = 1;
        let ll = self.learnt_len;
        if ll > 1 {
            self.lv_stamp = self.lv_stamp.wrapping_add(1);
            if self.lv_stamp == 0 {
                self.lv_mark.as_mut_slice().fill(0);
                self.lv_stamp = 1;
            }
            let lvp = self.p_level;
            let mp = self.p_lv_mark;
            let lp = self.p_learnt;
            let st = self.lv_stamp;
            for j in 1..ll {
                let lv = (unsafe lvp[(unsafe lp[j] >> 1) as usize]) as usize;
                if unsafe mp[lv] != st {
                    unsafe mp[lv] = st;
                    count += 1;
                }
            }
        }
        return pick(count > 0xFFFF, 0xFFFFu16, count as u16);
    }

    // Drop the worst half of non-binary, non-glue learned clauses and sweep them from watch lists.
    // Proof entries stay in `self.proof` so earlier LRAT ids remain valid; deleted clauses are never
    // referenced again because they are unlinked from watches and not locked as trail reasons.
    fn reduce_db(self: &mut Self) {
        self.next_reduce = self.conflicts.saturating_add(self.reduce_inc);
        self.reduce_inc = self.reduce_inc.saturating_add(REDUCE_STEP);
        let tp = self.p_trail;
        let rp = self.p_reason;
        let cfp = self.p_cflag;
        let clp = self.p_clen;
        let lbdp = self.p_lbd;
        for j in 0..self.trail_len {
            let r = unsafe rp[(unsafe tp[j] >> 1) as usize];
            if r != NONE && r >= self.orig_clauses {
                unsafe cfp[r as usize] = CF_LOCKED;
            }
        }
        self.reduce_cands.clear_copy();
        let nc = self.nclauses;
        for c in self.orig_clauses as usize..nc {
            if unsafe cfp[c] == CF_LIVE {
                let cl = unsafe clp[c];
                let lb = unsafe lbdp[c];
                if cl > 2 && lb > REDUCE_KEEP_LBD {
                    let cl16: u64 = pick(cl > 0xFFFF, 0xFFFFu64, cl);
                    self.reduce_cands.push(lb as u64 << 48 | cl16 << 32 | c as u64);
                }
            }
        }
        let m = self.reduce_cands.len();
        if m >= 2 {
            sort_u64(&mut self.reduce_cands);
            let keep = m / 2;
            let rcp = self.reduce_cands.as_ptr();
            for j in keep..m {
                let c = (unsafe rcp[j] & 0xFFFFFFFFu64) as usize;
                unsafe cfp[c] = CF_DELETED;
            }
            self.sweep_deleted_watches();
        }
        for j in 0..self.trail_len {
            let r = unsafe rp[(unsafe tp[j] >> 1) as usize];
            if r != NONE && r >= self.orig_clauses && unsafe cfp[r as usize] == CF_LOCKED {
                unsafe cfp[r as usize] = CF_LIVE;
            }
        }
    }

    // Unlink all watch nodes belonging to `CF_DELETED` clauses in one pass per literal.
    const fn sweep_deleted_watches(self: &mut Self) {
        let nl = self.nl;
        let max_w = 2 * self.nclauses + 1;
        let wh = self.p_whead;
        let wl = self.p_wlink;
        let cf = self.p_cflag;
        for l in 0..nl {
            let mut prev = NONE;
            let mut node = unsafe wh[l];
            for _w in 0..max_w {
                if node == NONE {
                    break;
                }
                let link = unsafe wl[node as usize];
                let next = link as u32;
                if unsafe cf[(node >> 1) as usize] == CF_DELETED {
                    if prev == NONE {
                        unsafe wh[l] = next;
                    } else {
                        unsafe wl[prev as usize] = unsafe wl[prev as usize] & 0xFFFFFFFF00000000 | next as u64;
                    }
                } else {
                    prev = node;
                }
                node = next;
            }
        }
    }

    // Advance the generation stamp used by root-level probing to skip already-covered literals.
    fn next_probe_stamp(self: &mut Self) u32 {
        self.probe_stamp = self.probe_stamp.wrapping_add(1);
        if self.probe_stamp == 0 {
            self.probe_skip.as_mut_slice().fill(0);
            self.probe_stamp = 1;
        }
        return self.probe_stamp;
    }

    // Gated root-level failed-literal probing: assume top binary-implication candidates at level 1,
    // derive level-0 units via 1-UIP `analyze` on conflict, and propagate at level 0.
    // Returns PROBE_CONT to continue CDCL, SAT_REFUTED on root refutation, or SAT_ABORT on budget exhaustion.
    fn probe(self: &mut Self, budget: u32) u8 {
        let pb = budget / 64;
        let probe_budget = pick(pb > PROBE_MAX_STEPS, PROBE_MAX_STEPS, pb);
        if probe_budget == 0 {
            return PROBE_CONT;
        }
        let probe_limit = self.steps.saturating_add(probe_budget);
        let nl = self.nl;
        self.probe_deg.assign_fill(nl, 0);
        let mut has_bin = false;
        let clp = self.p_clen;
        let csp = self.p_cstart;
        let ppp = self.p_pool;
        let vpp = self.p_val;
        let pdp = self.probe_deg.as_mut_ptr();
        let orig_n = self.orig_clauses as usize;
        for c in 0..orig_n {
            if unsafe clp[c] != 2 {
                continue;
            }
            let s = (unsafe csp[c]) as usize;
            let l0 = unsafe ppp[s];
            let l1 = unsafe ppp[s + 1];
            if unsafe vpp[l0 as usize] != V_UNSET || unsafe vpp[l1 as usize] != V_UNSET {
                continue;
            }
            let p0 = (l0 ^ 1) as usize;
            let p1 = (l1 ^ 1) as usize;
            let d0 = unsafe pdp[p0];
            if d0 < 0xFFFF {
                unsafe pdp[p0] = d0 + 1;
            }
            let d1 = unsafe pdp[p1];
            if d1 < 0xFFFF {
                unsafe pdp[p1] = d1 + 1;
            }
            has_bin = true;
        }
        if !has_bin {
            return PROBE_CONT;
        }
        // Pack 1-hop binary out-degree in the low 16 bits and 2-hop chain score in the high 16 bits.
        for c in 0..orig_n {
            if unsafe clp[c] != 2 {
                continue;
            }
            let s = (unsafe csp[c]) as usize;
            let l0 = unsafe ppp[s];
            let l1 = unsafe ppp[s + 1];
            if unsafe vpp[l0 as usize] != V_UNSET || unsafe vpp[l1 as usize] != V_UNSET {
                continue;
            }
            let d1 = unsafe pdp[l1 as usize] & 0xFFFF;
            let d0 = unsafe pdp[l0 as usize] & 0xFFFF;
            let q0 = (l0 ^ 1) as usize;
            let cur0 = unsafe pdp[q0];
            let hi0 = (cur0 >> 16).saturating_add(d1);
            unsafe pdp[q0] = pick(hi0 > 0xFFFF, 0xFFFFu32, hi0) << 16 | cur0 & 0xFFFF;
            let q1 = (l1 ^ 1) as usize;
            let cur1 = unsafe pdp[q1];
            let hi1 = (cur1 >> 16).saturating_add(d0);
            unsafe pdp[q1] = pick(hi1 > 0xFFFF, 0xFFFFu32, hi1) << 16 | cur1 & 0xFFFF;
        }
        self.reduce_cands.clear_copy();
        for l in 0..nl {
            let deg = unsafe pdp[l];
            if deg >> 16 == 0 || unsafe vpp[l] != V_UNSET {
                continue;
            }
            let is_root: u64 = pick((unsafe pdp[l ^ 1] & 0xFFFF) == 0, 1u64, 0u64);
            let score: u64 = ((deg >> 16) + (deg & 0xFFFF)) as u64 & 0x7FFFFFFFu64;
            let tie: u64 = 0xFFFFFFFFu32 - l as u32;
            self.reduce_cands.push(is_root << 63 | score << 32 | tie);
        }
        let m = self.reduce_cands.len();
        if m == 0 {
            return PROBE_CONT;
        }
        sort_u64(&mut self.reduce_cands);
        let rcp = self.reduce_cands.as_ptr();
        let mut skip_stamp = self.next_probe_stamp();
        let mut dry: u32 = 0;
        let mut dry_steps: u32 = 0;
        let psp = self.p_probe_skip;
        let tp = self.p_trail;
        for k in 0..m {
            if self.steps >= probe_limit || self.proof_len > PROOF_MAX || dry >= PROBE_MAX_DRY || dry_steps >= PROBE_DRY_STEPS {
                break;
            }
            let key = unsafe rcp[m - 1 - k];
            let l = 0xFFFFFFFFu32 - (key & 0xFFFFFFFFu64) as u32;
            if unsafe vpp[l as usize] != V_UNSET || unsafe psp[l as usize] == skip_stamp {
                continue;
            }
            let s0 = self.steps;
            let base = self.trail_len;
            unsafe self.p_lims[self.lims_len] = base as u32;
            self.lims_len += 1;
            self.assign(l, NONE);
            let c = self.propagate();
            if self.steps > budget || self.proof_len > PROOF_MAX {
                self.unwind_trail(base, 0, false);
                return SAT_ABORT;
            }
            if c != NONE {
                self.analyze(c);
                let rc = self.propagate();
                if self.steps > budget || self.proof_len > PROOF_MAX {
                    return SAT_ABORT;
                }
                if rc != NONE {
                    self.refute_at_root(rc);
                    return SAT_REFUTED;
                }
                skip_stamp = self.next_probe_stamp();
                dry = 0;
                dry_steps = 0;
            } else {
                for j in base..self.trail_len {
                    unsafe psp[(unsafe tp[j]) as usize] = skip_stamp;
                }
                self.unwind_trail(base, 0, false);
                dry += 1;
                dry_steps = dry_steps.saturating_add(self.steps - s0);
            }
        }
        return PROBE_CONT;
    }

    // Whether variable `v` of the learned clause follows from the others: every literal of its reason
    // is in the clause, at level 0, or follows the same way. Uses MiniSat's `abstractLevel` bitmask and
    // per-conflict failed-variable marking (`seen == 2`) to prune unreachable levels in O(1).
    const fn redundant(self: &mut Self, v0: u32, abs_lv: u64) bool {
        let top = self.touched_len;
        let nh = self.hints_len;
        let nu = self.units_len;
        let msp = self.p_mstack;
        unsafe msp[0] = v0;
        let mut msn: usize = 1;
        let rp = self.p_reason;
        let tpp = self.p_tpos;
        let cidp = self.p_cid;
        let cs = self.p_cstart;
        let cl = self.p_clen;
        let pp = self.p_pool;
        let sp = self.p_seen;
        let lvp = self.p_level;
        let up = self.p_unit;
        let tchm = self.p_touched;
        let hp = self.p_hints;
        let uout = self.p_units;
        unsafe hp[self.hints_len] = (unsafe tpp[v0 as usize]) as u64 << 32 | (unsafe cidp[(unsafe rp[v0 as usize]) as usize]) as u64;
        self.hints_len += 1;
        let mut bad_u = NONE;
        for _k in 0..self.trail_len + 1 {
            if msn == 0 {
                return true;
            }
            msn -= 1;
            let v = unsafe msp[msn];
            let r = (unsafe rp[v as usize]) as usize;
            let s = (unsafe cs[r]) as usize;
            let end = s + (unsafe cl[r]) as usize;
            let mut ok = true;
            for j in s..end {
                let u = unsafe pp[j] >> 1;
                if u == v {
                    continue;
                }
                let ui = u as usize;
                let st = unsafe sp[ui];
                if st == 1 {
                    continue;
                }
                if st == 2 {
                    ok = false;
                    break;
                }
                let lv = unsafe lvp[ui];
                if lv != 0 && (unsafe rp[ui] == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                    bad_u = u;
                    ok = false;
                    break;
                }
                unsafe sp[ui] = 1;
                unsafe tchm[self.touched_len] = u;
                self.touched_len += 1;
                if lv == 0 {
                    unsafe uout[self.units_len] = unsafe up[ui];
                    self.units_len += 1;
                } else {
                    unsafe hp[self.hints_len] = (unsafe tpp[ui]) as u64 << 32 | (unsafe cidp[(unsafe rp[ui]) as usize]) as u64;
                    self.hints_len += 1;
                    unsafe msp[msn] = u;
                    msn += 1;
                }
            }
            if !ok {
                break;
            }
        }
        for j in top..self.touched_len {
            unsafe sp[(unsafe tchm[j]) as usize] = 0;
        }
        self.touched_len = top;
        if bad_u != NONE {
            unsafe sp[bad_u as usize] = 2;
            unsafe tchm[self.touched_len] = bad_u;
            self.touched_len += 1;
        }
        self.hints_len = nh;
        self.units_len = nu;
        return false;
    }

    const fn unwind_trail(self: &mut Self, keep: usize, lims_len: usize, save_phase: bool) {
        let tn = self.trail_len;
        if tn > keep {
            if save_phase {
                self.phase_dirty = true;
            }
            let tp = self.p_trail;
            let vp = self.p_val;
            let ph = self.p_phase;
            let hp = self.p_hpos;
            let ap = self.p_act;
            let mut j = tn;
            while j > keep {
                j -= 1;
                let l = unsafe tp[j];
                let v = l >> 1;
                let vi = v as usize;
                unsafe vp[l as usize] = V_UNSET;
                unsafe vp[(l ^ 1) as usize] = V_UNSET;
                if save_phase {
                    unsafe ph[vi] = (l & 1) == 0;
                }
                if unsafe hp[vi] == NONE {
                    if unsafe ap[vi] != 0 {
                        self.heap_push(v);
                    } else if v < self.cursor {
                        self.cursor = v;
                    }
                }
            }
            self.trail_len = keep;
        }
        self.lims_len = lims_len;
        self.qhead = keep;
    }

    const fn backtrack(self: &mut Self, lv: u32) {
        if self.lims_len as u32 <= lv {
            return;
        }
        let keep = (unsafe self.p_lims[lv as usize]) as usize;
        self.unwind_trail(keep, lv as usize, true);
    }

    // ---- decisions: a max-heap of the variables by activity ---------------------------------------

    // Every activity and the increment halved 30 times: each stays below 2 * ACT_MAX. Built in place
    // with Floyd O(n) heapify (zero allocation).
    const fn rescale(self: &mut Self) {
        let mut o: usize = 0;
        let bmp = self.p_bumped;
        let ap = self.p_act;
        for j in 0..self.bumped_len {
            let v = unsafe bmp[j];
            let nv = unsafe ap[v as usize] >> 30;
            unsafe ap[v as usize] = nv;
            if nv != 0 {
                unsafe bmp[o] = v;
                o += 1;
            }
        }
        self.bumped_len = o;
        self.inc = (self.inc >> 30) + 1;
        let n = self.heap_len;
        let mut p = n / 2;
        while p > 0 {
            p -= 1;
            self.heap_down(p as u32);
        }
    }

    // Raise the activity of `v`: an unassigned variable leaves the index order for the heap.
    @always_inline
    const fn bump(self: &mut Self, v: u32) {
        let vi = v as usize;
        let ap = self.p_act;
        let old = unsafe ap[vi];
        if old == 0 {
            unsafe self.p_bumped[self.bumped_len] = v;
            self.bumped_len += 1;
        }
        let na = old + self.inc;
        unsafe ap[vi] = na;
        if na > ACT_MAX {
            self.rescale();
        }
        let p = unsafe self.p_hpos[vi];
        if p != NONE {
            self.heap_up(p);
        } else if unsafe self.p_val[(v << 1) as usize] == V_UNSET && unsafe ap[vi] != 0 {
            self.heap_push(v);
        }
    }

    // The unassigned variable of highest activity, the lower index first, NONE when every variable has a
    // value: the heap's first unassigned one, or the first unassigned one of activity 0 from `cursor`.
    const fn pick_var(self: &mut Self) u32 {
        let nv = (self.nl >> 1) as u32;
        let vp = self.p_val;
        let hp = self.p_hpos;
        let ap = self.p_act;
        let heapp = self.p_heap;
        for _k in 0..nv + 1 {
            if self.cursor >= nv {
                break;
            }
            let ci = self.cursor as usize;
            if unsafe vp[ci << 1] == V_UNSET && unsafe hp[ci] == NONE && unsafe ap[ci] == 0 {
                break;
            }
            self.cursor += 1;
        }
        for _k in 0..nv + 1 {
            if self.heap_len == 0 {
                break;
            }
            let v = unsafe heapp[0];
            if unsafe vp[(v << 1) as usize] == V_UNSET && self.cursor < nv && self.before(self.cursor, v) {
                return self.cursor;
            }
            self.heap_len -= 1;
            let last = unsafe heapp[self.heap_len];
            unsafe hp[v as usize] = NONE;
            if self.heap_len != 0 {
                unsafe heapp[0] = last;
                unsafe hp[last as usize] = 0;
                self.heap_down(0);
            }
            if unsafe vp[(v << 1) as usize] == V_UNSET {
                return v;
            }
        }
        return pick(self.cursor < nv, self.cursor, NONE);
    }

    @always_inline
    const fn heap_push(self: &mut Self, v: u32) {
        let p = self.heap_len as u32;
        unsafe self.p_heap[self.heap_len] = v;
        self.heap_len += 1;
        unsafe self.p_hpos[v as usize] = p;
        self.heap_up(p);
    }

    // Whether variable `a` goes before `b`: higher activity, then lower index.
    @always_inline
    const fn before(self: &Self, a: u32, b: u32) bool {
        let ap = self.p_act;
        let x = unsafe ap[a as usize];
        let y = unsafe ap[b as usize];
        return x > y || x == y && a < b;
    }

    const fn heap_up(self: &mut Self, p0: u32) {
        let mut p = p0;
        let hp = self.p_heap;
        let pos = self.p_hpos;
        let ap = self.p_act;
        let v = unsafe hp[p as usize];
        let av = unsafe ap[v as usize];
        for _k in 0..32 {
            if p == 0 {
                break;
            }
            let up = p - 1 >> 1;
            let u = unsafe hp[up as usize];
            let au = unsafe ap[u as usize];
            if !(av > au || av == au && v < u) {
                break;
            }
            unsafe hp[p as usize] = u;
            unsafe pos[u as usize] = p;
            p = up;
        }
        unsafe hp[p as usize] = v;
        unsafe pos[v as usize] = p;
    }

    const fn heap_down(self: &mut Self, p0: u32) {
        let mut p = p0;
        let n = self.heap_len as u32;
        let hp = self.p_heap;
        let pos = self.p_hpos;
        let ap = self.p_act;
        let v = unsafe hp[p as usize];
        let av = unsafe ap[v as usize];
        for _k in 0..32 {
            let mut ch = (p << 1) + 1;
            if ch >= n {
                break;
            }
            let mut u = unsafe hp[ch as usize];
            let mut au = unsafe ap[u as usize];
            if ch + 1 < n {
                let r = unsafe hp[(ch + 1) as usize];
                let ar = unsafe ap[r as usize];
                if ar > au || ar == au && r < u {
                    ch += 1;
                    u = r;
                    au = ar;
                }
            }
            if !(au > av || au == av && u < v) {
                break;
            }
            unsafe hp[p as usize] = u;
            unsafe pos[u as usize] = p;
            p = ch;
        }
        unsafe hp[p as usize] = v;
        unsafe pos[v as usize] = p;
    }
}
