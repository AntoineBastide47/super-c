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
    orig_clauses: u32,
    pool: Vector<u32>,
    // Watch lists: node `2c + k` watches literal `pool[cstart[c] + k]`; `whead` per literal, and per
    // node `wlink`: `BIN_BIT (when len == 2) | other_lit << 32 | next_node`.
    whead: Vector<u32>,
    wlink: Vector<u64>,
    val: Vector<u8>,
    level: Vector<u32>,
    reason: Vector<u32>,
    tpos: Vector<u32>,
    unit: Vector<u32>, // the proof id of a level-0 variable's unit clause
    phase: Vector<bool>,
    phase_dirty: bool,
    act: Vector<u64>,
    bumped: Vector<u32>,
    inc: u64,
    // The decision order: the variables of activity above 0 in a max-heap (`hpos`: a variable's place,
    // NONE outside), the others by index from `cursor` on; every unassigned variable is in one of them.
    heap: Vector<u32>,
    hpos: Vector<u32>,
    cursor: u32,
    // Literal `l` is in the clause `load` reads when `lmark[l] == lstamp`.
    lmark: Vector<u32>,
    lstamp: u32,
    trail: Vector<u32>,
    lims: Vector<u32>,
    qhead: usize,
    seen: Vector<u8>, // 0 unseen, 1 in conflict/removable, 2 known non-redundant in current conflict
    learnt: Vector<u32>,
    hints: Vector<u64>, // trail position << 32 | clause id
    units: Vector<u32>,
    touched: Vector<u32>,
    mstack: Vector<u32>,
    lv_mark: Vector<u32>,
    lv_stamp: u32,
    reduce_cands: Vector<u64>,
    probe_deg: Vector<u32>,
    probe_skip: Vector<u32>,
    probe_stamp: u32,
    conflicts: u32,
    next_reduce: u32,
    reduce_inc: u32,
    next_id: u32,
    pub(package) steps: u32,
    pub(package) proof: Vector<u32>,
}

extend Sat {
    pub(package) const fn new() Sat {
        return Sat { inc: 1, next_id: 1, next_reduce: REDUCE_INIT, reduce_inc: REDUCE_INIT };
    }

    // Whether variable `v` is true in the model `solve` found.
    pub(package) const fn holds(self: &Self, v: u32) bool {
        return self.val[(v << 1) as usize] == V_TRUE;
    }

    // The decision level at which `solve` assigned variable `v`.
    pub(package) const fn level_of(self: &Self, v: u32) u32 {
        return self.level[v as usize];
    }

    // Whether variable `v` was forced at decision level 0.
    pub(package) const fn root_fixed(self: &Self, v: u32) bool {
        return self.val[(v << 1) as usize] != V_UNSET && self.level[v as usize] == 0;
    }

    // Current VSIDS activity of variable `v`.
    pub(package) const fn activity(self: &Self, v: u32) u64 {
        return self.act[v as usize];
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
        let nc = cnf.ends.len();
        self.cstart.reserve(nc);
        self.clen.reserve(nc);
        self.cid.reserve(nc);
        self.lbd.reserve(nc);
        self.cflag.reserve(nc);
        self.wlink.reserve(2 * nc);
        self.pool.reserve(cnf.lits.len());
        self.steps = 0;
        let mut s: u32 = 0;
        self.next_id = nc as u32 + 1;
        for j in 0..nc {
            let e = cnf.ends[j];
            if !self.load(cnf, s, e, j as u32 + 1) {
                return SAT_REFUTED;
            }
            s = e;
        }
        self.orig_clauses = self.cstart.len() as u32;
        if budget == 0 {
            return SAT_ABORT;
        }
        let c0 = self.propagate();
        if self.steps > budget || self.proof.len() > PROOF_MAX {
            return SAT_ABORT;
        }
        if c0 != NONE {
            self.refute_at_root(c0);
            return SAT_REFUTED;
        }
        if do_probe && self.cstart.len() >= PROBE_MIN_CLAUSES && self.trail.len() < cnf.nv as usize {
            let pr = self.probe(budget);
            if pr != PROBE_CONT {
                return pr;
            }
        }
        if prior.len() != 0 {
            let np = prior.len();
            for j in 0..np {
                let v = prior[j];
                if v == 0 || v >= cnf.nv {
                    continue;
                }
                let vi = v as usize;
                let w = (np - j) as u64 << 2;
                if self.act[vi] == 0 {
                    self.bumped.push(v);
                }
                if w > self.act[vi] {
                    self.act.set(vi, w);
                }
                if self.val[(v << 1) as usize] == V_UNSET {
                    if self.hpos[vi] == NONE {
                        self.heap_push(v);
                    } else {
                        self.heap_up(self.hpos[vi]);
                    }
                }
            }
        }
        let mut luby_u: u32 = 1;
        let mut luby_v: u32 = 1;
        let mut left = RESTART_UNIT;
        for _k in 0..budget {
            let c = self.propagate();
            if self.steps > budget || self.proof.len() > PROOF_MAX {
                return SAT_ABORT;
            }
            if c != NONE {
                if self.lims.len() == 0 {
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
            self.lims.push(self.trail.len() as u32);
            self.assign(v << 1 | (!self.phase[v as usize]) as u32, NONE);
        }
        return SAT_ABORT;
    }

    // Empty state for `nv` variables: the arrays keep their buffers, with sparse reset of activity/heap.
    fn reset(self: &mut Self, nv: u32) {
        self.cstart.clear();
        self.clen.clear();
        self.cid.clear();
        self.lbd.clear();
        self.cflag.clear();
        self.orig_clauses = 0;
        self.pool.clear();
        let nl = 2 * nv as usize;
        self.wlink.clear();
        self.whead.assign_fill(nl, NONE);
        self.val.assign_fill(nl, V_UNSET);
        let n = nv as usize;
        if self.trail.capacity() < n {
            self.trail.reserve(n);
        }
        if self.level.len() < n {
            self.level.resize_default(n);
            self.reason.resize_default(n);
            self.tpos.resize_default(n);
            self.unit.resize_default(n);
            self.seen.resize_default(n);
        }
        for j in 0..self.heap.len() {
            self.hpos.set(self.heap[j] as usize, NONE);
        }
        self.heap.clear();
        if self.hpos.len() < n {
            let old = self.hpos.len();
            self.hpos.reserve(n - old);
            for _ in old..n {
                self.hpos.push(NONE);
            }
        }
        for j in 0..self.bumped.len() {
            self.act.set(self.bumped[j] as usize, 0);
        }
        self.bumped.clear();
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
        self.cursor = 0;
        self.trail.clear();
        self.lims.clear();
        self.proof.clear();
        self.reduce_cands.clear();
        self.qhead = 0;
        self.inc = 1;
        self.conflicts = 0;
        self.next_reduce = REDUCE_INIT;
        self.reduce_inc = REDUCE_INIT;
        self.next_id = 1;
    }

    fn load_unit(self: &mut Self, l: u32, id: u32) bool {
        if self.val[l as usize] == V_TRUE {
            return true;
        }
        if self.val[l as usize] == V_FALSE {
            self.units.clear();
            self.units.push(self.unit[(l >> 1) as usize]);
            self.units.push(id);
            self.empty_step();
            return false;
        }
        self.assign(l, NONE);
        self.unit.set((l >> 1) as usize, id);
        return true;
    }

    // Clause [s, e) of `cnf` with proof id `id`: dropped when it holds both a literal and its negation,
    // assigned at level 0 when it is a unit. False when it refutes the clauses loaded before (the
    // proof then ends with the empty clause).
    fn load(self: &mut Self, cnf: &Cnf, s: u32, e: u32, id: u32) bool {
        let raw = e - s;
        let start = self.pool.len() as u32;
        if raw == 2 {
            let l0 = cnf.lits[s as usize];
            let l1 = cnf.lits[(s + 1) as usize];
            if l0 == (l1 ^ 1) {
                return true;
            }
            if l0 != l1 {
                self.pool.push(l0);
                self.pool.push(l1);
                self.add_clause(start, 2, id, 0);
                return true;
            }
            return self.load_unit(l0, id);
        }
        if raw == 3 {
            let l0 = cnf.lits[s as usize];
            let l1 = cnf.lits[(s + 1) as usize];
            let l2 = cnf.lits[(s + 2) as usize];
            if l0 == (l1 ^ 1) || l0 == (l2 ^ 1) || l1 == (l2 ^ 1) {
                return true;
            }
            if l0 != l1 && l0 != l2 && l1 != l2 {
                self.pool.push(l0);
                self.pool.push(l1);
                self.pool.push(l2);
                self.add_clause(start, 3, id, 0);
                return true;
            }
        }
        if raw == 1 {
            return self.load_unit(cnf.lits[s as usize], id);
        }
        self.lstamp = self.lstamp.wrapping_add(1);
        if self.lstamp == 0 {
            self.lmark.as_mut_slice().fill(0);
            self.lstamp = 1;
        }
        for j in s..e {
            let l = cnf.lits[j as usize];
            if self.lmark[(l ^ 1) as usize] == self.lstamp {
                self.pool.truncate(start as usize);
                return true;
            }
            if self.lmark[l as usize] != self.lstamp {
                self.lmark.set(l as usize, self.lstamp);
                self.pool.push(l);
            }
        }
        let n = self.pool.len() as u32 - start;
        if n == 0 {
            self.step0(id);
            return false;
        }
        if n == 1 {
            let l = self.pool[start as usize];
            self.pool.truncate(start as usize);
            return self.load_unit(l, id);
        }
        self.add_clause(start, n, id, 0);
        return true;
    }

    // The proof step that derives the empty clause from the hint `id`, itself empty.
    fn step0(self: &mut Self, id: u32) {
        self.units.clear();
        self.units.push(id);
        self.empty_step();
    }

    // The empty clause, from the hints in `units`.
    fn empty_step(self: &mut Self) {
        self.proof.push(self.next_id);
        self.next_id += 1;
        self.proof.push(0);
        self.proof.push(self.units.len() as u32);
        self.proof.extend_copy(&self.units);
    }

    @always_inline
    fn add_clause(self: &mut Self, start: u32, n: u32, id: u32, clause_lbd: u16) u32 {
        let c = self.cstart.len() as u32;
        self.cstart.push(start);
        self.clen.push(n);
        self.cid.push(id);
        self.lbd.push(clause_lbd);
        self.cflag.push(CF_LIVE);
        let bin = if n == 2 {
            BIN_BIT
        } else {
            0u64
        };
        let pp = self.pool.as_ptr();
        let l0 = (unsafe pp[start as usize]) as usize;
        let l1 = (unsafe pp[(start + 1) as usize]) as usize;
        let wh = self.whead.as_mut_ptr();
        self.wlink.push(bin | l1 as u64 << 32 | (unsafe wh[l0]) as u64);
        unsafe wh[l0] = 2 * c;
        self.wlink.push(bin | l0 as u64 << 32 | (unsafe wh[l1]) as u64);
        unsafe wh[l1] = 2 * c + 1;
        return c;
    }

    @always_inline
    fn assign(self: &mut Self, l: u32, r: u32) {
        let v = (l >> 1) as usize;
        let vp = self.val.as_mut_ptr();
        unsafe vp[l as usize] = V_TRUE;
        unsafe vp[(l ^ 1) as usize] = V_FALSE;
        let lv = self.lims.len() as u32;
        unsafe self.level.as_mut_ptr()[v] = lv;
        unsafe self.reason.as_mut_ptr()[v] = r;
        unsafe self.tpos.as_mut_ptr()[v] = self.trail.len() as u32;
        self.trail.push(l);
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
        self.proof.push(id);
        self.proof.push(1);
        self.proof.push(l);
        let s = self.cstart[r as usize];
        let n = self.clen[r as usize];
        self.proof.push(n);
        for j in s..s + n {
            let m = self.pool[j as usize];
            if m != l {
                self.proof.push(self.unit[(m >> 1) as usize]);
            }
        }
        self.proof.push(self.cid[r as usize]);
        self.unit.set((l >> 1) as usize, id);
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
        let max_q = self.trail.len() + self.val.len();
        let vp = self.val.as_ptr();
        let wl = self.wlink.as_mut_ptr();
        let pp = self.pool.as_mut_ptr();
        let max_w = self.wlink.len() + 1;
        for _q in 0..max_q {
            if self.qhead >= self.trail.len() {
                self.steps = steps;
                return NONE;
            }
            let f = unsafe self.trail.as_ptr()[self.qhead] ^ 1;
            self.qhead += 1;
            let mut prev = NONE;
            let mut node = unsafe self.whead.as_ptr()[f as usize];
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
                        self.qhead = self.trail.len();
                        return c;
                    }
                    self.assign(other, c);
                    prev = node;
                    node = next;
                    continue;
                }
                let k = (node & 1) as usize;
                let s = (unsafe self.cstart.as_ptr()[c as usize]) as usize;
                let n = (unsafe self.clen.as_ptr()[c as usize]) as usize;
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
                    let wh = self.whead.as_mut_ptr();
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
                    self.qhead = self.trail.len();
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
        self.units.clear();
        let s = self.cstart[c as usize];
        for j in s..s + self.clen[c as usize] {
            self.units.push(self.unit[(self.pool[j as usize] >> 1) as usize]);
        }
        self.units.push(self.cid[c as usize]);
        self.empty_step();
    }

    // First-UIP learning from conflict `c`: the learned clause, its proof step, the backjump and the
    // assignment it asserts.
    fn analyze(self: &mut Self, c0: u32) {
        self.learnt.clear();
        self.learnt.push(NONE);
        self.hints.clear();
        self.units.clear();
        self.touched.clear();
        let top = self.lims.len() as u32;
        let mut count: u32 = 0;
        let mut abs_lv: u64 = 0;
        let mut c = c0;
        let mut p = NONE;
        let mut idx = self.trail.len();
        let cs = self.cstart.as_ptr();
        let cl = self.clen.as_ptr();
        let pp = self.pool.as_ptr();
        let sp = self.seen.as_mut_ptr();
        let lvp = self.level.as_ptr();
        let up = self.unit.as_ptr();
        let tp = self.trail.as_ptr();
        let rp = self.reason.as_ptr();
        let tpp = self.tpos.as_ptr();
        let cidp = self.cid.as_ptr();
        for _r in 0..self.trail.len() + 1 {
            let s = (unsafe cs[c as usize]) as usize;
            let end = s + (unsafe cl[c as usize]) as usize;
            for j in s..end {
                let q = unsafe pp[j];
                let v = (q >> 1) as usize;
                if q == p || unsafe sp[v] != 0 {
                    continue;
                }
                unsafe sp[v] = 1;
                self.touched.push(v as u32);
                self.bump(v as u32);
                let lv = unsafe lvp[v];
                if lv == 0 {
                    self.units.push(unsafe up[v]);
                } else if lv == top {
                    count += 1;
                } else {
                    self.learnt.push(q);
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
            self.hints.push((unsafe tpp[(p >> 1) as usize]) as u64 << 32 | (unsafe cidp[c as usize]) as u64);
        }
        self.learnt.set(0, p ^ 1);
        let n_uip = self.hints.len();
        // Drop each literal whose reason's other literals are in the clause, at level 0, or dropped the
        // same way: their reasons join the hints.
        let mut o: usize = 1;
        for j in 1..self.learnt.len() {
            let q = self.learnt[j];
            if unsafe rp[(q >> 1) as usize] == NONE || !self.redundant(q >> 1, abs_lv) {
                self.learnt.set(o, q);
                o += 1;
            }
        }
        self.learnt.truncate(o);
        let clause_lbd = self.learnt_lbd();
        let rev_only = self.hints.len() == n_uip;
        if !rev_only {
            // `0..n_uip` is strictly descending in trail position; reverse it first so sort sees a long run.
            let hp = self.hints.as_mut_ptr();
            for j in 0..n_uip / 2 {
                let a = unsafe hp[j];
                let b = unsafe hp[n_uip - 1 - j];
                unsafe hp[j] = b;
                unsafe hp[n_uip - 1 - j] = a;
            }
            self.hints.sort();
        }
        let tch = self.touched.as_ptr();
        for j in 0..self.touched.len() {
            unsafe sp[(unsafe tch[j]) as usize] = 0;
        }
        self.inc += self.inc / 19 + 1;
        if self.inc > ACT_MAX {
            self.rescale();
        }
        // The step: the units, the reasons by trail position, the conflict.
        let id = self.next_id;
        self.next_id += 1;
        self.proof.reserve(self.learnt.len() + self.units.len() + self.hints.len() + 4);
        self.proof.push(id);
        self.proof.push(self.learnt.len() as u32);
        self.proof.extend_copy(&self.learnt);
        self.proof.push((self.units.len() + self.hints.len() + 1) as u32);
        self.proof.extend_copy(&self.units);
        let hp = self.hints.as_ptr();
        if rev_only {
            for j in 0..n_uip {
                self.proof.push((unsafe hp[n_uip - 1 - j]) as u32);
            }
        } else {
            for j in 0..self.hints.len() {
                self.proof.push((unsafe hp[j]) as u32);
            }
        }
        self.proof.push(unsafe cidp[c0 as usize]);
        // Backjump to the highest level among the other literals, which goes second (watched).
        let mut back: u32 = 0;
        let lp = self.learnt.as_mut_ptr();
        for j in 1..self.learnt.len() {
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
        if self.learnt.len() == 1 {
            self.assign(l, NONE);
            unsafe self.unit.as_mut_ptr()[(l >> 1) as usize] = id;
            return;
        }
        let start = self.pool.len() as u32;
        self.pool.extend_copy(&self.learnt);
        let r = self.add_clause(start, self.learnt.len() as u32, id, clause_lbd);
        self.assign(l, r);
    }

    // Distinct decision levels among literals of `self.learnt` (called before backjumping).
    fn learnt_lbd(self: &mut Self) u16 {
        let mut count: u32 = 1;
        if self.learnt.len() > 1 {
            self.lv_stamp = self.lv_stamp.wrapping_add(1);
            if self.lv_stamp == 0 {
                self.lv_mark.as_mut_slice().fill(0);
                self.lv_stamp = 1;
            }
            let lvp = self.level.as_ptr();
            let mp = self.lv_mark.as_mut_ptr();
            let lp = self.learnt.as_ptr();
            let st = self.lv_stamp;
            for j in 1..self.learnt.len() {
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
        for j in 0..self.trail.len() {
            let r = self.reason[(self.trail[j] >> 1) as usize];
            if r != NONE && r >= self.orig_clauses {
                self.cflag.set(r as usize, CF_LOCKED);
            }
        }
        self.reduce_cands.clear();
        let nc = self.cstart.len();
        for c in self.orig_clauses as usize..nc {
            if self.cflag[c] == CF_LIVE && self.clen[c] > 2 && self.lbd[c] > REDUCE_KEEP_LBD {
                let cl = self.clen[c];
                let cl16: u64 = pick(cl > 0xFFFF, 0xFFFFu64, cl);
                self.reduce_cands.push(self.lbd[c] as u64 << 48 | cl16 << 32 | c as u64);
            }
        }
        let m = self.reduce_cands.len();
        if m >= 2 {
            self.reduce_cands.sort();
            let keep = m / 2;
            for j in keep..m {
                let c = (self.reduce_cands[j] & 0xFFFFFFFFu64) as usize;
                self.cflag.set(c, CF_DELETED);
            }
            self.sweep_deleted_watches();
        }
        for j in 0..self.trail.len() {
            let r = self.reason[(self.trail[j] >> 1) as usize];
            if r != NONE && r >= self.orig_clauses && self.cflag[r as usize] == CF_LOCKED {
                self.cflag.set(r as usize, CF_LIVE);
            }
        }
    }

    // Unlink all watch nodes belonging to `CF_DELETED` clauses in one pass per literal.
    const fn sweep_deleted_watches(self: &mut Self) {
        let nl = self.whead.len();
        let max_w = self.wlink.len() + 1;
        let wh = self.whead.as_mut_ptr();
        let wl = self.wlink.as_mut_ptr();
        let cf = self.cflag.as_ptr();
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

    const fn add_2hop(self: &mut Self, p: usize, d: u32) {
        if d != 0 {
            let cur = self.probe_deg[p];
            let hi = (cur >> 16).saturating_add(d);
            let hi16 = pick(hi > 0xFFFF, 0xFFFFu32, hi);
            self.probe_deg.set(p, hi16 << 16 | cur & 0xFFFF);
        }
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
        let nl = self.val.len();
        self.probe_deg.assign_fill(nl, 0);
        let mut has_bin = false;
        for c in 0..self.orig_clauses as usize {
            if self.clen[c] != 2 {
                continue;
            }
            let s = self.cstart[c] as usize;
            let l0 = self.pool[s];
            let l1 = self.pool[s + 1];
            if self.val[l0 as usize] != V_UNSET || self.val[l1 as usize] != V_UNSET {
                continue;
            }
            let p0 = (l0 ^ 1) as usize;
            let p1 = (l1 ^ 1) as usize;
            if self.probe_deg[p0] < 0xFFFF {
                self.probe_deg.set(p0, self.probe_deg[p0] + 1);
            }
            if self.probe_deg[p1] < 0xFFFF {
                self.probe_deg.set(p1, self.probe_deg[p1] + 1);
            }
            has_bin = true;
        }
        if !has_bin {
            return PROBE_CONT;
        }
        // Pack 1-hop binary out-degree in the low 16 bits and 2-hop chain score in the high 16 bits.
        for c in 0..self.orig_clauses as usize {
            if self.clen[c] != 2 {
                continue;
            }
            let s = self.cstart[c] as usize;
            let l0 = self.pool[s];
            let l1 = self.pool[s + 1];
            if self.val[l0 as usize] != V_UNSET || self.val[l1 as usize] != V_UNSET {
                continue;
            }
            let d1 = self.probe_deg[l1 as usize] & 0xFFFF;
            let d0 = self.probe_deg[l0 as usize] & 0xFFFF;
            self.add_2hop((l0 ^ 1) as usize, d1);
            self.add_2hop((l1 ^ 1) as usize, d0);
        }
        self.reduce_cands.clear();
        for l in 0..nl {
            let deg = self.probe_deg[l];
            if deg >> 16 == 0 || self.val[l] != V_UNSET {
                continue;
            }
            let is_root: u64 = pick((self.probe_deg[l ^ 1] & 0xFFFF) == 0, 1u64, 0u64);
            let score: u64 = ((deg >> 16) + (deg & 0xFFFF)) as u64 & 0x7FFFFFFFu64;
            let tie: u64 = 0xFFFFFFFFu32 - l as u32;
            self.reduce_cands.push(is_root << 63 | score << 32 | tie);
        }
        let m = self.reduce_cands.len();
        if m == 0 {
            return PROBE_CONT;
        }
        self.reduce_cands.sort();
        let mut skip_stamp = self.next_probe_stamp();
        let mut dry: u32 = 0;
        let mut dry_steps: u32 = 0;
        for k in 0..m {
            if self.steps >= probe_limit || self.proof.len() > PROOF_MAX || dry >= PROBE_MAX_DRY || dry_steps >= PROBE_DRY_STEPS {
                break;
            }
            let key = self.reduce_cands[m - 1 - k];
            let l = 0xFFFFFFFFu32 - (key & 0xFFFFFFFFu64) as u32;
            if self.val[l as usize] != V_UNSET || self.probe_skip[l as usize] == skip_stamp {
                continue;
            }
            let s0 = self.steps;
            let base = self.trail.len();
            self.lims.push(base as u32);
            self.assign(l, NONE);
            let c = self.propagate();
            if self.steps > budget || self.proof.len() > PROOF_MAX {
                self.unwind_trail(base, 0, false);
                return SAT_ABORT;
            }
            if c != NONE {
                self.analyze(c);
                let rc = self.propagate();
                if self.steps > budget || self.proof.len() > PROOF_MAX {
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
                for j in base..self.trail.len() {
                    self.probe_skip.set(self.trail[j] as usize, skip_stamp);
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
    fn redundant(self: &mut Self, v0: u32, abs_lv: u64) bool {
        let top = self.touched.len();
        let nh = self.hints.len();
        let nu = self.units.len();
        self.mstack.clear();
        self.mstack.push(v0);
        let rp = self.reason.as_ptr();
        let tpp = self.tpos.as_ptr();
        let cidp = self.cid.as_ptr();
        let cs = self.cstart.as_ptr();
        let cl = self.clen.as_ptr();
        let pp = self.pool.as_ptr();
        let sp = self.seen.as_mut_ptr();
        let lvp = self.level.as_ptr();
        let up = self.unit.as_ptr();
        self.hints.push(
            (unsafe tpp[v0 as usize]) as u64 << 32 | (unsafe cidp[(unsafe rp[v0 as usize]) as usize]) as u64,
        );
        let mut bad_u = NONE;
        for _k in 0..self.trail.len() + 1 {
            if self.mstack.len() == 0 {
                return true;
            }
            let v = self.mstack.pop().unwrap();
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
                self.touched.push(u);
                if lv == 0 {
                    self.units.push(unsafe up[ui]);
                } else {
                    self.hints.push((unsafe tpp[ui]) as u64 << 32 | (unsafe cidp[(unsafe rp[ui]) as usize]) as u64);
                    self.mstack.push(u);
                }
            }
            if !ok {
                break;
            }
        }
        let tch = self.touched.as_ptr();
        for j in top..self.touched.len() {
            unsafe sp[(unsafe tch[j]) as usize] = 0;
        }
        self.touched.truncate(top);
        if bad_u != NONE {
            unsafe sp[bad_u as usize] = 2;
            self.touched.push(bad_u);
        }
        self.hints.truncate(nh);
        self.units.truncate(nu);
        return false;
    }

    fn unwind_trail(self: &mut Self, keep: usize, lims_len: usize, save_phase: bool) {
        let tn = self.trail.len();
        if tn > keep {
            if save_phase {
                self.phase_dirty = true;
            }
            let tp = self.trail.as_ptr();
            let vp = self.val.as_mut_ptr();
            let ph = self.phase.as_mut_ptr();
            let hp = self.hpos.as_ptr();
            let ap = self.act.as_ptr();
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
            self.trail.truncate(keep);
        }
        self.lims.truncate(lims_len);
        self.qhead = keep;
    }

    fn backtrack(self: &mut Self, lv: u32) {
        if self.lims.len() as u32 <= lv {
            return;
        }
        let keep = self.lims[lv as usize] as usize;
        self.unwind_trail(keep, lv as usize, true);
    }

    // ---- decisions: a max-heap of the variables by activity ---------------------------------------

    // Every activity and the increment halved 30 times: each stays below 2 * ACT_MAX. Built in place
    // with Floyd O(n) heapify (zero allocation).
    fn rescale(self: &mut Self) {
        let mut o: usize = 0;
        for j in 0..self.bumped.len() {
            let v = self.bumped[j];
            let nv = self.act[v as usize] >> 30;
            self.act.set(v as usize, nv);
            if nv != 0 {
                self.bumped.set(o, v);
                o += 1;
            }
        }
        self.bumped.truncate(o);
        self.inc = (self.inc >> 30) + 1;
        let n = self.heap.len();
        let mut p = n / 2;
        while p > 0 {
            p -= 1;
            self.heap_down(p as u32);
        }
    }

    // Raise the activity of `v`: an unassigned variable leaves the index order for the heap.
    @always_inline
    fn bump(self: &mut Self, v: u32) {
        let vi = v as usize;
        let ap = self.act.as_mut_ptr();
        let old = unsafe ap[vi];
        if old == 0 {
            self.bumped.push(v);
        }
        let na = old + self.inc;
        unsafe ap[vi] = na;
        if na > ACT_MAX {
            self.rescale();
        }
        let p = unsafe self.hpos.as_ptr()[vi];
        if p != NONE {
            self.heap_up(p);
        } else if unsafe self.val.as_ptr()[(v << 1) as usize] == V_UNSET && unsafe ap[vi] != 0 {
            self.heap_push(v);
        }
    }

    // The unassigned variable of highest activity, the lower index first, NONE when every variable has a
    // value: the heap's first unassigned one, or the first unassigned one of activity 0 from `cursor`.
    fn pick_var(self: &mut Self) u32 {
        let nv = (self.val.len() >> 1) as u32;
        let vp = self.val.as_ptr();
        let hp = self.hpos.as_mut_ptr();
        let ap = self.act.as_ptr();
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
            if self.heap.len() == 0 {
                break;
            }
            let v = unsafe self.heap.as_ptr()[0];
            if unsafe vp[(v << 1) as usize] == V_UNSET && self.cursor < nv && self.before(self.cursor, v) {
                return self.cursor;
            }
            let last = self.heap.pop().unwrap();
            unsafe hp[v as usize] = NONE;
            if self.heap.len() != 0 {
                unsafe self.heap.as_mut_ptr()[0] = last;
                unsafe hp[last as usize] = 0;
                self.heap_down(0);
            }
            if unsafe vp[(v << 1) as usize] == V_UNSET {
                return v;
            }
        }
        return pick(self.cursor < nv, self.cursor, NONE);
    }

    fn heap_push(self: &mut Self, v: u32) {
        let p = self.heap.len() as u32;
        self.heap.push(v);
        unsafe self.hpos.as_mut_ptr()[v as usize] = p;
        self.heap_up(p);
    }

    // Whether variable `a` goes before `b`: higher activity, then lower index.
    const fn before(self: &Self, a: u32, b: u32) bool {
        let ap = self.act.as_ptr();
        let x = unsafe ap[a as usize];
        let y = unsafe ap[b as usize];
        return x > y || x == y && a < b;
    }

    const fn heap_up(self: &mut Self, p0: u32) {
        let mut p = p0;
        let hp = self.heap.as_mut_ptr();
        let pos = self.hpos.as_mut_ptr();
        let ap = self.act.as_ptr();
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
        let n = self.heap.len() as u32;
        let hp = self.heap.as_mut_ptr();
        let pos = self.hpos.as_mut_ptr();
        let ap = self.act.as_ptr();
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
