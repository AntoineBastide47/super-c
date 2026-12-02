// The SAT solver of the contract prover: conflict-driven clause learning over a CNF (`blast::Cnf`),
// with two watched literals (each watch with the clause's other watched literal), first-UIP learning
// with minimization, activity-ordered decisions, saved phases and Luby restarts. It is not trusted: a
// refutation writes an LRAT proof (`proof`) that the kernel checks (`Lrat::check`). Each learned
// clause names its hints, the clauses that unit propagation over the negated clause uses, in order:
// the unit clauses of the level-0 literals it reads, the reasons of the resolved and dropped literals
// by trail position, then the conflict.
//
// A literal is `var << 1 | negated`. Clause ids: the CNF's clauses are 1 to m in order; each step of
// the proof adds the next one.
import prove::terms as *;
import prove::blast as *;

// The answers of `solve`.
pub(package) const SAT_MODEL: u8 = 0;
pub(package) const SAT_REFUTED: u8 = 1;
pub(package) const SAT_ABORT: u8 = 2;

// The conflicts between restarts, times the Luby sequence.
const RESTART_UNIT: u32 = 64;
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
    next_id: u32,
    pub(package) steps: u32,
    pub(package) proof: Vector<u32>,
}

extend Sat {
    pub(package) const fn new() Sat {
        return Sat { inc: 1, next_id: 1 };
    }

    // Whether variable `v` is true in the model `solve` found.
    pub(package) const fn holds(self: &Self, v: u32) bool {
        return self.val[(v << 1) as usize] == V_TRUE;
    }

    // The decision level at which `solve` assigned variable `v`.
    pub(package) const fn level_of(self: &Self, v: u32) u32 {
        return self.level[v as usize];
    }

    // Decide `cnf` within `budget` steps: SAT_MODEL (a model, `holds`), SAT_REFUTED (`proof` derives the
    // empty clause) or SAT_ABORT.
    pub(package) fn solve(self: &mut Self, cnf: &Cnf, budget: u32) u8 {
        self.reset(cnf.nv);
        let nc = cnf.ends.len();
        self.cstart.reserve(nc);
        self.clen.reserve(nc);
        self.cid.reserve(nc);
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
                continue;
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
        self.pool.clear();
        let nl = 2 * nv as usize;
        self.wlink.clear();
        self.whead.assign_fill(nl, NONE);
        self.val.assign_fill(nl, V_UNSET);
        let n = nv as usize;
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
        self.cursor = 0;
        self.trail.clear();
        self.lims.clear();
        self.proof.clear();
        self.qhead = 0;
        self.inc = 1;
        self.next_id = 1;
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
                self.add_clause(start, 2, id);
                return true;
            }
            // Duplicate -> unit clause l0.
            if self.val[l0 as usize] == V_TRUE {
                return true;
            }
            if self.val[l0 as usize] == V_FALSE {
                self.units.clear();
                self.units.push(self.unit[(l0 >> 1) as usize]);
                self.units.push(id);
                self.empty_step();
                return false;
            }
            self.assign(l0, NONE);
            self.unit.set((l0 >> 1) as usize, id);
            return true;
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
                self.add_clause(start, 3, id);
                return true;
            }
        }
        if raw == 1 {
            let l = cnf.lits[s as usize];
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
        self.add_clause(start, n, id);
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
    fn add_clause(self: &mut Self, start: u32, n: u32, id: u32) u32 {
        let c = self.cstart.len() as u32;
        self.cstart.push(start);
        self.clen.push(n);
        self.cid.push(id);
        let bin = if n == 2 {
            BIN_BIT
        } else {
            0u64
        };
        let l0 = self.pool[start as usize];
        let l1 = self.pool[(start + 1) as usize];
        self.wlink.push(bin | l1 as u64 << 32 | self.whead[l0 as usize] as u64);
        self.whead.set(l0 as usize, 2 * c);
        self.wlink.push(bin | l0 as u64 << 32 | self.whead[l1 as usize] as u64);
        self.whead.set(l1 as usize, 2 * c + 1);
        return c;
    }

    @always_inline
    fn assign(self: &mut Self, l: u32, r: u32) {
        let v = (l >> 1) as usize;
        self.val.set(l as usize, V_TRUE);
        self.val.set((l ^ 1) as usize, V_FALSE);
        self.level.set(v, self.lims.len() as u32);
        self.reason.set(v, r);
        self.tpos.set(v, self.trail.len() as u32);
        self.trail.push(l);
        if self.lims.len() == 0 && r != NONE {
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

    // Propagate the trail from `qhead`: the clause in conflict, or NONE.
    fn propagate(self: &mut Self) u32 {
        let mut steps = self.steps;
        let max_q = self.trail.len() + self.val.len();
        for _q in 0..max_q {
            if self.qhead >= self.trail.len() {
                self.steps = steps;
                return NONE;
            }
            let f = self.trail[self.qhead] ^ 1;
            self.qhead += 1;
            let mut prev = NONE;
            let mut node = self.whead[f as usize];
            let max_w = self.wlink.len() + 1;
            for _w in 0..max_w {
                if node == NONE {
                    break;
                }
                steps += 1;
                let link = self.wlink[node as usize];
                let next = link as u32;
                let other = (link >> 32 & 0x7FFFFFFFu64) as u32;
                let ov = self.val[other as usize];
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
                let k = node & 1;
                let s = self.cstart[c as usize];
                let n = self.clen[c as usize];
                let mut moved = false;
                for j in s + 2..s + n {
                    let m = self.pool[j as usize];
                    if self.val[m as usize] != V_FALSE {
                        self.pool.set(j as usize, f);
                        self.pool.set((s + k) as usize, m);
                        if prev == NONE {
                            self.whead.set(f as usize, next);
                        } else {
                            self.wlink.set(prev as usize, self.wlink[prev as usize] & 0xFFFFFFFF00000000 | next as u64);
                        }
                        self.wlink.set(node as usize, other as u64 << 32 | self.whead[m as usize] as u64);
                        self.whead.set(m as usize, node);
                        // The other watch's other literal is now `m`.
                        let pn = (node ^ 1) as usize;
                        self.wlink.set(pn, m as u64 << 32 | self.wlink[pn] & 0xFFFFFFFF);
                        moved = true;
                        break;
                    }
                }
                if moved {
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
        for _r in 0..self.trail.len() + 1 {
            let s = self.cstart[c as usize];
            for j in s..s + self.clen[c as usize] {
                let q = self.pool[j as usize];
                let v = (q >> 1) as usize;
                if q == p || self.seen[v] != 0 {
                    continue;
                }
                self.seen.set(v, 1);
                self.touched.push(v as u32);
                self.bump(v as u32);
                let lv = self.level[v];
                if lv == 0 {
                    self.units.push(self.unit[v]);
                } else if lv == top {
                    count += 1;
                } else {
                    self.learnt.push(q);
                    abs_lv |= 1u64 << (lv & 63) as u64;
                }
            }
            for _t in 0..idx {
                idx -= 1;
                if self.seen[(self.trail[idx] >> 1) as usize] == 1 {
                    break;
                }
            }
            p = self.trail[idx];
            count -= 1;
            if count == 0 {
                break;
            }
            c = self.reason[(p >> 1) as usize];
            self.hints.push(self.tpos[(p >> 1) as usize] as u64 << 32 | self.cid[c as usize] as u64);
        }
        self.learnt.set(0, p ^ 1);
        let n_uip = self.hints.len();
        // Drop each literal whose reason's other literals are in the clause, at level 0, or dropped the
        // same way: their reasons join the hints.
        let mut o: usize = 1;
        for j in 1..self.learnt.len() {
            let q = self.learnt[j];
            if self.reason[(q >> 1) as usize] == NONE || !self.redundant(q >> 1, abs_lv) {
                self.learnt.set(o, q);
                o += 1;
            }
        }
        self.learnt.truncate(o);
        let rev_only = self.hints.len() == n_uip;
        if !rev_only {
            // `0..n_uip` is strictly descending in trail position; reverse it first so sort sees a long run.
            for j in 0..n_uip / 2 {
                let a = self.hints[j];
                let b = self.hints[n_uip - 1 - j];
                self.hints.set(j, b);
                self.hints.set(n_uip - 1 - j, a);
            }
            self.hints.sort();
        }
        for j in 0..self.touched.len() {
            self.seen.set(self.touched[j] as usize, 0);
        }
        self.inc += self.inc / 19 + 1;
        if self.inc > ACT_MAX {
            self.rescale();
        }
        // The step: the units, the reasons by trail position, the conflict.
        let id = self.next_id;
        self.next_id += 1;
        self.proof.push(id);
        self.proof.push(self.learnt.len() as u32);
        self.proof.extend_copy(&self.learnt);
        self.proof.push((self.units.len() + self.hints.len() + 1) as u32);
        self.proof.extend_copy(&self.units);
        if rev_only {
            for j in 0..n_uip {
                self.proof.push(self.hints[n_uip - 1 - j] as u32);
            }
        } else {
            for j in 0..self.hints.len() {
                self.proof.push(self.hints[j] as u32);
            }
        }
        self.proof.push(self.cid[c0 as usize]);
        // Backjump to the highest level among the other literals, which goes second (watched).
        let mut back: u32 = 0;
        for j in 1..self.learnt.len() {
            let lv = self.level[(self.learnt[j] >> 1) as usize];
            if lv > back {
                back = lv;
                let x = self.learnt[1];
                self.learnt.set(1, self.learnt[j]);
                self.learnt.set(j, x);
            }
        }
        self.backtrack(back);
        let l = self.learnt[0];
        if self.learnt.len() == 1 {
            self.assign(l, NONE);
            self.unit.set((l >> 1) as usize, id);
            return;
        }
        let start = self.pool.len() as u32;
        self.pool.extend_copy(&self.learnt);
        let r = self.add_clause(start, self.learnt.len() as u32, id);
        self.assign(l, r);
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
        self.hints.push(self.tpos[v0 as usize] as u64 << 32 | self.cid[self.reason[v0 as usize] as usize] as u64);
        let mut bad_u = NONE;
        for _k in 0..self.trail.len() + 1 {
            if self.mstack.len() == 0 {
                return true;
            }
            let v = self.mstack.pop().unwrap();
            let r = self.reason[v as usize] as usize;
            let s = self.cstart[r];
            let mut ok = true;
            for j in s..s + self.clen[r] {
                let u = self.pool[j as usize] >> 1;
                if u == v {
                    continue;
                }
                let st = self.seen[u as usize];
                if st == 1 {
                    continue;
                }
                if st == 2 {
                    ok = false;
                    break;
                }
                let lv = self.level[u as usize];
                if lv != 0 && (self.reason[u as usize] == NONE || (abs_lv & 1u64 << (lv & 63) as u64) == 0) {
                    bad_u = u;
                    ok = false;
                    break;
                }
                self.seen.set(u as usize, 1);
                self.touched.push(u);
                if lv == 0 {
                    self.units.push(self.unit[u as usize]);
                } else {
                    self.hints.push(
                        self.tpos[u as usize] as u64 << 32 | self.cid[self.reason[u as usize] as usize] as u64,
                    );
                    self.mstack.push(u);
                }
            }
            if !ok {
                break;
            }
        }
        for j in top..self.touched.len() {
            self.seen.set(self.touched[j] as usize, 0);
        }
        self.touched.truncate(top);
        if bad_u != NONE {
            self.seen.set(bad_u as usize, 2);
            self.touched.push(bad_u);
        }
        self.hints.truncate(nh);
        self.units.truncate(nu);
        return false;
    }

    fn backtrack(self: &mut Self, lv: u32) {
        if self.lims.len() as u32 <= lv {
            return;
        }
        let keep = self.lims[lv as usize] as usize;
        let tn = self.trail.len();
        if tn > keep {
            self.phase_dirty = true;
            let mut j = tn;
            while j > keep {
                j -= 1;
                let l = self.trail[j];
                let v = l >> 1;
                self.val.set(l as usize, V_UNSET);
                self.val.set((l ^ 1) as usize, V_UNSET);
                self.phase.set(v as usize, (l & 1) == 0);
                if self.hpos[v as usize] == NONE {
                    if self.act[v as usize] != 0 {
                        self.heap_push(v);
                    } else if v < self.cursor {
                        self.cursor = v;
                    }
                }
            }
            self.trail.truncate(keep);
        }
        self.lims.truncate(lv as usize);
        self.qhead = keep;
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
    fn bump(self: &mut Self, v: u32) {
        let old = self.act[v as usize];
        if old == 0 {
            self.bumped.push(v);
        }
        self.act.set(v as usize, old + self.inc);
        if self.act[v as usize] > ACT_MAX {
            self.rescale();
        }
        let p = self.hpos[v as usize];
        if p != NONE {
            self.heap_up(p);
        } else if self.val[(v << 1) as usize] == V_UNSET && self.act[v as usize] != 0 {
            self.heap_push(v);
        }
    }

    // The unassigned variable of highest activity, the lower index first, NONE when every variable has a
    // value: the heap's first unassigned one, or the first unassigned one of activity 0 from `cursor`.
    fn pick_var(self: &mut Self) u32 {
        let nv = (self.val.len() >> 1) as u32;
        for _k in 0..nv + 1 {
            if self.cursor >= nv || self.in_order(self.cursor) {
                break;
            }
            self.cursor += 1;
        }
        for _k in 0..nv + 1 {
            if self.heap.len() == 0 {
                break;
            }
            let v = self.heap[0];
            if self.val[(v << 1) as usize] == V_UNSET && self.cursor < nv && self.before(self.cursor, v) {
                return self.cursor;
            }
            let last = self.heap.pop().unwrap();
            self.hpos.set(v as usize, NONE);
            if self.heap.len() != 0 {
                self.heap.set(0, last);
                self.hpos.set(last as usize, 0);
                self.heap_down(0);
            }
            if self.val[(v << 1) as usize] == V_UNSET {
                return v;
            }
        }
        return pick(self.cursor < nv, self.cursor, NONE);
    }

    // Whether unassigned variable `v` waits in the index order: outside the heap, of activity 0.
    const fn in_order(self: &Self, v: u32) bool {
        return self.val[(v << 1) as usize] == V_UNSET && self.hpos[v as usize] == NONE && self.act[v as usize] == 0;
    }

    fn heap_push(self: &mut Self, v: u32) {
        let p = self.heap.len() as u32;
        self.heap.push(v);
        self.hpos.set(v as usize, p);
        self.heap_up(p);
    }

    // Whether variable `a` goes before `b`: higher activity, then lower index.
    const fn before(self: &Self, a: u32, b: u32) bool {
        let x = self.act[a as usize];
        let y = self.act[b as usize];
        return x > y || x == y && a < b;
    }

    const fn heap_up(self: &mut Self, p0: u32) {
        let mut p = p0;
        let v = self.heap[p as usize];
        let av = self.act[v as usize];
        for _k in 0..32 {
            if p == 0 {
                break;
            }
            let up = p - 1 >> 1;
            let u = self.heap[up as usize];
            let au = self.act[u as usize];
            if !(av > au || av == au && v < u) {
                break;
            }
            self.heap.set(p as usize, u);
            self.hpos.set(u as usize, p);
            p = up;
        }
        self.heap.set(p as usize, v);
        self.hpos.set(v as usize, p);
    }

    const fn heap_down(self: &mut Self, p0: u32) {
        let mut p = p0;
        let n = self.heap.len() as u32;
        let v = self.heap[p as usize];
        let av = self.act[v as usize];
        for _k in 0..32 {
            let mut ch = (p << 1) + 1;
            if ch >= n {
                break;
            }
            let mut u = self.heap[ch as usize];
            let mut au = self.act[u as usize];
            if ch + 1 < n {
                let r = self.heap[(ch + 1) as usize];
                let ar = self.act[r as usize];
                if ar > au || ar == au && r < u {
                    ch += 1;
                    u = r;
                    au = ar;
                }
            }
            if !(au > av || au == av && u < v) {
                break;
            }
            self.heap.set(p as usize, u);
            self.hpos.set(u as usize, p);
            p = ch;
        }
        self.heap.set(p as usize, v);
        self.hpos.set(v as usize, p);
    }
}
