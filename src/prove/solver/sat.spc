// Prover CDCL(T)/CEGAR solver loop, clause learning, and SAT model extraction.
import prove::solver::core as *;
import prove::solver::arith as *;
import ast::ast as *;
import prove::terms as *;
import prove::kernel as *;
import prove::blast as *;
import prove::sat as *;
import std::simd;

extend Solver {
    pub(package) fn implies_bits(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32, splits: &Vector<u64>) u8 {
        self.dirty = true;
        self.model.clear_copy();
        self.mval.clear_copy();
        if tm.is_true(goal) {
            return 1;
        }
        for j in 0..hyps.len() {
            if hyps[j] == goal || tm.is_false(hyps[j]) {
                return 1;
            }
        }
        if self.steps > self.limit {
            return 3;
        }
        let heavy = Solver::has_float_terms(tm, hyps, goal);
        self.bits_is_float = heavy;
        if self.bits_pool != null {
            let bp = unsafe &*self.bits_pool;
            let mut slot = bp.take(heavy);
            self.heavy_held = heavy;
            self.swap_bits_slot(slot.deref_mut());
            let r = self.implies_bits_inner(tm, hyps, goal, splits);
            self.swap_bits_slot(slot.deref_mut());
            let rel_extra = !heavy && self.heavy_held;
            self.heavy_held = false;
            bp.give(slot, heavy, rel_extra);
            if rel_extra {
                bp.release_heavy_permit();
            }
            return r;
        }
        let r = self.implies_bits_inner(tm, hyps, goal, splits);
        self.kn.reset_inc();
        self.sat.inc_reset();
        return r;
    }

    fn implies_bits_inner(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32, splits: &Vector<u64>) u8 {
        if !self.kn.blast_all_cegar(tm, hyps, goal) {
            return 0;
        }
        let b0 = self.sat_budget(SAT_STEPS);
        let r0 = self.solve_bits_cegar(tm, b0, false);
        if r0 == SAT_REFUTED {
            return pick(self.kn.blast_covered_lr(), 1u8, 3u8);
        }
        if r0 == SAT_MODEL {
            self.sat_model();
            return 2;
        }
        if self.steps > self.limit {
            return 3;
        }
        if !self.bits_is_float && self.kn.bits().has_nonlin && self.kn.bits().cnf.nv >= 20000 {
            return 3;
        }
        if self.kn.bits().has_unrefined() {
            self.ensure_heavy_permit();
            if !self.kn.bits_mut().refine_all_abst(tm) {
                return 3;
            }
        }
        let mut svars = replace(&mut self.s_imp_svars, Vector::<u32>::new());
        let mut lvars = replace(&mut self.s_imp_lvars, Vector::<u32>::new());
        let mut bv = replace(&mut self.s_imp_bv, Vector::<u32>::new());
        svars.clear_copy();
        lvars.clear_copy();
        bv.clear_copy();
        {
            let bl = self.kn.bits();
            for s in 0..splits.len() {
                let u = (splits[s] >> 16) as u32;
                let bi = (splits[s] & 0xFFFF) as usize;
                let xu = tm.ref_at(u);
                if xu.w == 0 || xu.w == W_INT || xu.w == W_BOOL || bi >= xu.w as usize {
                    continue;
                }
                let mut is_lf = false;
                for li in 0..bl.leaves.len() {
                    if bl.leaves[li] == u {
                        is_lf = true;
                        break;
                    }
                }
                if !is_lf {
                    continue;
                }
                bl.leaf_bits(u, &mut bv);
                if bi < bv.len() && bv[bi] != L_TRUE && bv[bi] != L_FALSE {
                    svars.push(bv[bi] >> 1);
                }
            }
            for j in 0..bl.leaves.len() {
                let u = bl.leaves[j];
                let xu = tm.ref_at(u);
                if xu.w == 0 || xu.w == W_INT || xu.w == W_BOOL || xu.w > 64 {
                    continue;
                }
                bl.leaf_bits(u, &mut bv);
                let n = bv.len().min(xu.w as usize);
                for bi in 0..n {
                    if bv[bi] != L_TRUE && bv[bi] != L_FALSE {
                        lvars.push(bv[bi] >> 1);
                    }
                }
            }
        }
        self.s_imp_bv = bv;
        if svars.len() != 0 {
            let b1 = self.sat_budget(SAT_STEPS);
            let r1 = self.sat.solve_prior_checked(self.kn.blast_begin_lr(), b1, true, &svars);
            let _ = self.spend(self.sat.steps / SAT_STEP_COST);
            if r1 == SAT_REFUTED {
                self.s_imp_svars = svars;
                self.s_imp_lvars = lvars;
                return pick(self.kn.blast_covered_lr(), 1u8, 3u8);
            }
            if r1 == SAT_MODEL {
                self.sat_model();
                self.s_imp_svars = svars;
                self.s_imp_lvars = lvars;
                return 2;
            }
            if self.steps > self.limit {
                self.s_imp_svars = svars;
                self.s_imp_lvars = lvars;
                return 3;
            }
        }
        let ans = self.implies_bits_rec(&svars, &lvars, 0);
        self.s_imp_svars = svars;
        self.s_imp_lvars = lvars;
        return ans;
    }

    fn implies_bits_rec(self: &mut Self, svars: &Vector<u32>, lvars: &Vector<u32>, depth: u32) u8 {
        if self.steps > self.limit {
            return 3;
        }
        let max_depth: u32 = if svars.len() == 0 {
            4u32
        } else if svars.len() <= 11 {
            svars.len() as u32
        } else {
            6u32
        };
        if depth > 0 {
            let step_cap = pick(depth >= max_depth, SAT_STEPS, 150000u32);
            let budget = self.sat_budget(step_cap);
            let r = self.sat.solve_checked(self.kn.blast_begin_lr(), budget, false);
            let _ = self.spend(self.sat.steps / SAT_STEP_COST);
            if r == SAT_REFUTED {
                return pick(self.kn.blast_covered_lr(), 1u8, 3u8);
            }
            if r == SAT_MODEL {
                self.sat_model();
                return 2;
            }
            if depth >= max_depth || self.steps > self.limit {
                return 3;
            }
        }
        let mut best_v: u32 = 0;
        for s in 0..svars.len() {
            let v = svars[s];
            if !self.sat.root_fixed(v) {
                best_v = v;
                break;
            }
        }
        if best_v == 0 {
            let mut best_act: u64 = 0;
            for j in 0..lvars.len() {
                let v = lvars[j];
                if self.sat.root_fixed(v) {
                    continue;
                }
                let a = self.sat.activity(v);
                if best_v == 0 || a > best_act {
                    best_v = v;
                    best_act = a;
                }
            }
        }
        if best_v == 0 {
            if depth > 0 && depth < max_depth {
                let fb = self.sat_budget(SAT_STEPS);
                let fr = self.sat.solve_checked(self.kn.blast_begin_lr(), fb, false);
                let _ = self.spend(self.sat.steps / SAT_STEP_COST);
                if fr == SAT_REFUTED && self.kn.blast_covered_lr() {
                    return 1;
                }
                if fr == SAT_MODEL {
                    self.sat_model();
                    return 2;
                }
            }
            return 3;
        }
        self.kn.blast_push(best_v << 1 | 1);
        let r0 = self.implies_bits_rec(svars, lvars, depth + 1);
        self.kn.blast_pop();
        if r0 != 1 {
            return r0;
        }
        self.kn.blast_push(best_v << 1);
        let r1 = self.implies_bits_rec(svars, lvars, depth + 1);
        self.kn.blast_pop();
        return r1;
    }

    /// Top-level untrusted DPLL(T) entailment check: decides whether `hyps |- goal` holds by refuting
    /// `hyps /\ !goal`. Every positive result (`true`) is backed by a TCB `kernel.spc` check (theory proof
    /// or LRAT bit-blast certificate); retries once with `lp.ovf.wide = true` if 256-bit Simplex overflows.
    pub(package) fn implies(self: &mut Self, tm: &Terms, hyps: &Vector<u32>, goal: u32, bits: bool) bool {
        self.dirty = true;
        self.bits_aborted = false;
        self.model.clear_copy();
        self.mval.clear_copy();
        // Phase 1: syntactic trivial checks (`goal == true`, `goal in hyps`, or `false in hyps`).
        if tm.is_true(goal) {
            return true;
        }
        for j in 0..hyps.len() {
            if hyps[j] == goal || tm.is_false(hyps[j]) {
                return true;
            }
        }
        if self.steps > self.limit {
            return false;
        }
        let mut lits = replace(&mut self.s_imp_lits, Vector::<u64>::new());
        let mut cuts = replace(&mut self.s_imp_cuts, Vector::<u32>::new());
        let mut part = replace(&mut self.s_imp_part, Vector::<u64>::new());
        let mut root0 = NONE_LIT;
        let mut int_neq = NONE;
        // Phase 2: unit-clause fast path (`unit_lits`), then up to 2 DPLL(T) passes (normal + wide LP retry).
        let mut int_neq_g = false;
        let uk = self.unit_lits(tm, hyps, goal, &mut lits, &mut root0, &mut int_neq, &mut int_neq_g);
        if uk == 1 {
            self.s_imp_lits = lits;
            self.s_imp_cuts = cuts;
            self.s_imp_part = part;
            return true;
        }
        let mut out = false;
        self.lp.ovf.wide = tm.big_seen;
        for lp_pass in 0..2u32 {
            if lp_pass == 1 {
                if out || self.lp.ovf.wide || !(self.lp.ovf_seen || self.lp.ovf.hit) || self.steps > self.limit {
                    break;
                }
                self.lp.ovf.wide = true;
            }
            self.lp.ovf_seen = false;
            self.lp.ovf.hit = false;
            self.kn.begin();
            if uk == 2 {
                if int_neq == NONE {
                    if self.lemma_with(tm, &lits, root0, bits, true) {
                        out = true;
                        break;
                    }
                } else {
                    let gt = tlit(int_neq, SEL_GT, true);
                    let lt = tlit(int_neq, SEL_LT, true);
                    let r_gt = pick(root0 == NONE_LIT && int_neq_g, gt, root0);
                    let r_lt = pick(root0 == NONE_LIT && int_neq_g, lt, root0);
                    let base_n = lits.len();
                    lits.push(gt);
                    let ok1 = self.lemma_with(tm, &lits, r_gt, bits, true);
                    lits.truncate_copy(base_n);
                    if ok1 {
                        part.clear_copy();
                        part.push(lt);
                        part.extend_copy(&lits);
                        if self.lemma_with(tm, &part, r_lt, bits, true) {
                            out = true;
                            break;
                        }
                    }
                }
                continue;
            }
            let use_inc = !bits;
            let mut base_fail = replace(&mut self.s_base_fail, Vector::<u64>::new());
            base_fail.clear_copy();
            let mut retried_proof = false;
            for _r in 0..SPLITS_MAX + 1 {
                if use_inc {
                    if !self.kn.seal_inc(tm, hyps, goal) {
                        break;
                    }
                    let sb = self.sat_budget(SAT_STEPS);
                    let r = self.sat.solve_inc(self.kn.skeleton(), self.kn.sk_inc_gen, self.kn.sk_assump, sb);
                    if !self.spend(self.sat.steps / SAT_STEP_COST) {
                        break;
                    }
                    if r == SAT_REFUTED {
                        out = self.kn.covered_inc(self.sat.proof_slice());
                        break;
                    }
                    if r == SAT_ABORT && self.sat.inc_proof_over() && !retried_proof {
                        retried_proof = true;
                        self.kn.reset_inc();
                        self.sat.inc_reset();
                        continue;
                    }
                    if r != SAT_MODEL {
                        break;
                    }
                } else {
                    self.kn.reset_inc();
                    if !self.kn.seal(tm, hyps, goal) {
                        break;
                    }
                    let sb = self.sat_budget(SAT_STEPS);
                    let r = self.sat.solve_checked(self.kn.sk_lr_begin(), sb, false);
                    if !self.spend(self.sat.steps / SAT_STEP_COST) {
                        break;
                    }
                    if r == SAT_REFUTED {
                        out = self.kn.covered_lr();
                        break;
                    }
                    if r != SAT_MODEL {
                        break;
                    }
                }
                let mut root = NONE_LIT;
                lits.clear_copy();
                cuts.clear_copy();
                if !self.model_lits(tm, hyps, goal, &mut lits, &mut cuts, &mut root) {
                    break;
                }
                let mut done = false;
                let n0 = self.kn.lemma_count();
                let mut prev: usize = 0;
                let mut q: usize = 0;
                while q < cuts.len() {
                    let is_base = q == 0;
                    if self.facts_mode && _r == 0 && !is_base {
                        break;
                    }
                    let n = cuts[q] as usize;
                    q = pick(is_base, 1usize, q * 2);
                    if n == 0 || n == prev || n >= lits.len() {
                        continue;
                    }
                    prev = n;
                    if is_base && base_fail.len() == n && lits[0..n] == base_fail.as_slice() {
                        continue;
                    }
                    part.clear_copy();
                    part.extend_from_slice(lits[0..n]);
                    let s0 = self.steps;
                    let try_bits = bits && is_base;
                    if self.lemma_with(tm, &part, root, try_bits, false) {
                        self.minimize(tm, &lits, &cuts, root, try_bits, false, n0, self.steps - s0, _r);
                        done = true;
                        break;
                    }
                    if is_base && !self.sat_cut && !self.lp.ovf.hit && !self.lp.ovf_seen {
                        base_fail.clear_copy();
                        base_fail.extend_copy(&part);
                    }
                }
                if !done {
                    let s0 = self.steps;
                    if !self.lemma_with(tm, &lits, root, bits, true) {
                        break;
                    }
                    self.minimize(tm, &lits, &cuts, root, bits, true, n0, self.steps - s0, _r);
                }
            }
            self.s_base_fail = base_fail;
        }
        self.s_imp_lits = lits;
        self.s_imp_cuts = cuts;
        self.s_imp_part = part;
        return out;
    }

    // Tries dropping choice literals (latest first) from the last lemma to strengthen blocking clauses;
    // skips early bit-blasted lemmas whose LRAT UNSAT core is already exact.
    fn minimize(
        self: &mut Self,
        tm: &Terms,
        lits: &Vector<u64>,
        cuts: &Vector<u32>,
        root: u64,
        bits: bool,
        guess: bool,
        n0: usize,
        cost: u32,
        round: u32,
    ) {
        if cuts.len() == 0 || cuts.len() == 1 && lits.len() <= cuts[0] as usize + 1 || self.kn.lemma_count() == n0 {
            return;
        }
        if self.last_lemma_bits && round < 4 && !self.cc_big && !self.lp.big {
            return;
        }
        let min_bits = bits && self.last_lemma_bits;
        let only_fixed = min_bits && self.kn.last_blast_exact && round < 8;
        if only_fixed && self.kn.last_blast_fixed.len() == 0 {
            return;
        }
        let mut cur = replace(&mut self.s_min_cur, Vector::<u64>::new());
        self.kn.last_lemma(&mut cur);
        self.s_min_at.clear();
        for j in cuts[0] as usize..lits.len() {
            let lj = lits[j];
            if !self.s_min_at.contains_key(&lj) {
                self.s_min_at.insert(lj, j as u32);
            }
        }
        let mut ch = replace(&mut self.s_min_ch, Vector::<u64>::new());
        ch.clear_copy();
        for j in 0..cur.len() {
            if let Some(p) = self.s_min_at.get(&cur[j]) {
                if !only_fixed || self.kn.last_blast_fixed.contains(&cur[j]) {
                    ch.push((*p) as u64 << 32 | j as u64);
                }
            }
        }
        if ch.len() == 0 || ch.len() == 1 && cuts[0] > 0 && (!guess || !self.sat_cut) && !self.cc_big && !self.lp.big {
            self.s_min_cur = cur;
            self.s_min_ch = ch;
            return;
        }
        let mut first = replace(&mut self.s_min_first, Vector::<u64>::new());
        first.clear_copy();
        first.extend_copy(&cur);
        ch.sort();
        let mut m0 = replace(&mut self.s_min_model, Vector::<u32>::new());
        let mut v0 = replace(&mut self.s_min_mval, Vector::<Num>::new());
        m0.clear_copy();
        m0.extend_copy(&self.model);
        v0.clear_copy();
        v0.extend_copy(&self.mval);
        let mut trial = replace(&mut self.s_min_trial, Vector::<u64>::new());
        let max_tries: u32 = pick(min_bits, 2u32, MIN_TRIES);
        let trial_cost = pick(min_bits, (cost + 1) / 2, cost);
        let mut tries: u32 = 0;
        let mut k = ch.len();
        while k > 0 && tries < max_tries {
            k -= 1;
            let lit = first[(ch[k] & 0xFFFFFFFFu64) as usize];
            if !cur.contains(&lit) {
                continue;
            }
            trial.clear_copy();
            for j in 0..cur.len() {
                if cur[j] != lit {
                    trial.push(cur[j]);
                }
            }
            tries += 1;
            let c0 = self.kn.lemma_count();
            let lim = self.limit;
            self.limit = lim.min(self.steps.saturating_add(trial_cost));
            let ok = self.lemma_with(tm, &trial, root, min_bits, guess);
            self.limit = lim;
            if ok {
                if self.kn.lemma_count() > c0 {
                    self.kn.last_lemma(&mut cur);
                } else {
                    let tmp = cur;
                    cur = trial;
                    trial = tmp;
                }
            }
        }
        self.s_min_model = replace(&mut self.model, m0);
        self.s_min_mval = replace(&mut self.mval, v0);
        self.s_min_cur = cur;
        self.s_min_ch = ch;
        self.s_min_first = first;
        self.s_min_trial = trial;
    }

    fn unit_lits(
        self: &mut Self,
        tm: &Terms,
        hyps: &Vector<u32>,
        goal: u32,
        out: &mut Vector<u64>,
        root: &mut u64,
        int_neq: &mut u32,
        int_neq_g: &mut bool,
    ) u8 {
        let nt = tm.ts.len();
        if self.lit_slots.len() < nt {
            self.lit_slots.resize_default(nt);
        }
        self.lit_now = self.lit_now.wrapping_add(1);
        if self.lit_now == 0 {
            zero_vec(&mut self.lit_slots);
            self.lit_now = 1;
            self.ref_now = 1;
        }
        let now = self.lit_now;
        let lsp = self.lit_slots.as_mut_ptr();
        out.clear_copy();
        *root = NONE_LIT;
        *int_neq = NONE;
        *int_neq_g = false;
        self.ml_todo.clear_copy();
        for j in 0..hyps.len() {
            self.ml_todo.push(hyps[j] as u64 << 2 | 1);
        }
        self.ml_todo.push(goal as u64 << 2 | 2);
        for _s in 0..FACTS_MAX * 4 {
            if self.ml_todo.len() == 0 {
                if *int_neq != NONE {
                    let nx = tm.ref_at(*int_neq);
                    if nx.a == nx.b {
                        return 1;
                    }
                    let eq_lit = tlit(*int_neq, SEL_ATOM, nx.op == T_EQ);
                    let ti = (*int_neq) as usize;
                    let sl = unsafe &lsp[ti];
                    if sl.lit_stamp == now && (sl.lit_bits & 1u8 << (eq_lit & 7) as u8) != 0 {
                        return 1;
                    }
                }
                return 2;
            }
            let e = self.ml_todo.pop().unwrap();
            let mut t = (e >> 2) as u32;
            let g = e & 2;
            let mut pos = (e & 1) != 0;
            let mut tx = tm.ref_at(t);
            let mut op = tx.op;
            for _u in 0..FACTS_MAX * 4 {
                if op == T_NOT {
                    t = tx.a;
                    pos = !pos;
                    tx = tm.ref_at(t);
                    op = tx.op;
                    continue;
                }
                if op == T_AND && pos || op == T_OR && !pos {
                    self.ml_todo.push(tx.a as u64 << 2 | g | pos as u64);
                    t = tx.b;
                    tx = tm.ref_at(t);
                    op = tx.op;
                    continue;
                }
                break;
            }
            let xa = tx.a;
            let xb = tx.b;
            if op == T_BOOL {
                if tm.is_true(t) != pos {
                    return 1;
                }
                continue;
            }
            if op == T_AND || op == T_OR {
                return 0;
            }
            if (op == T_EQ || op == T_NE) && tm.is_bool(xa) && tm.is_bool(xb) {
                return 0;
            }
            if (op == T_EQ || op == T_NE) && tm.is_int(xa) && tm.is_int(xb) && op == T_EQ != pos {
                if *int_neq == NONE {
                    *int_neq = t;
                    *int_neq_g = g != 0;
                    continue;
                }
                if *int_neq == t {
                    if g != 0 {
                        *int_neq_g = true;
                    }
                    continue;
                }
                return 0;
            }
            let lit = tlit(t, SEL_ATOM, pos);
            let ti = t as usize;
            let bit = 1u8 << (lit & 7) as u8;
            let opp = 1u8 << ((lit ^ 1) & 7) as u8;
            let sl = unsafe (lsp + ti);
            if unsafe (*sl).lit_stamp == now {
                let lb = unsafe (*sl).lit_bits;
                if (lb & opp) != 0 {
                    return 1;
                }
                if (lb & bit) != 0 {
                    if g != 0 && *root == NONE_LIT && op != T_VAR {
                        *root = lit;
                    }
                    continue;
                }
                unsafe (*sl).lit_bits = lb | bit;
            } else {
                unsafe (*sl).lit_stamp = now;
                unsafe (*sl).lit_bits = bit;
            }
            if g != 0 && *root == NONE_LIT && op != T_VAR {
                *root = lit;
            }
            out.push(lit);
        }
        return 0;
    }

    fn model_forced(self: &mut Self, tm: &Terms, t: u32, rl: u32) bool {
        let ti = t as usize;
        let sl0 = self.model_slots[ti].ml_stamp_val;
        if (sl0 & 0x7FFFu16) == self.m_now {
            return sl0 >> 15 != 0;
        }
        let ts = tm.ts.as_slice();
        if unlikely(ti >= ts.len()) {
            return false;
        }
        let tx = &ts[ti];
        let op = tx.op;
        let xa = tx.a;
        let xb = tx.b;
        let res = if op == T_BOOL {
            true
        } else if op == T_NOT {
            self.model_forced(tm, xa, rl)
        } else if op == T_AND || op == T_OR {
            let v = self.model_val(tm, t);
            if op == T_OR == v {
                if self.model_val(tm, xa) == v {
                    self.model_forced(tm, xa, rl) || self.model_val(tm, xb) == v && self.model_forced(tm, xb, rl)
                } else {
                    self.model_forced(tm, xb, rl)
                }
            } else {
                self.model_forced(tm, xa, rl) && self.model_forced(tm, xb, rl)
            }
        } else if (op == T_EQ || op == T_NE) && tm.is_bool(xa) && tm.is_bool(xb) {
            self.model_forced(tm, xa, rl) && self.model_forced(tm, xb, rl)
        } else {
            let a = self.kn.skel().atom_var(t, SEL_ATOM);
            a != NONE && self.sat.level_of(a) <= rl
        };
        self.model_slots[ti].ml_stamp_val = self.m_now | res as u16 << 15;
        return res;
    }

    fn model_val(self: &mut Self, tm: &Terms, t: u32) bool {
        let ti = t as usize;
        let sv = self.model_slots[ti].mv_stamp_val;
        if (sv & 0x7FFFu16) == self.m_now {
            return sv >> 15 != 0;
        }
        let ts = tm.ts.as_slice();
        if unlikely(ti >= ts.len()) {
            return false;
        }
        let tx = &ts[ti];
        let op = tx.op;
        let xa = tx.a;
        let xb = tx.b;
        let v = if op == T_BOOL {
            tx.k_ix != 0
        } else if op == T_NOT {
            !self.model_val(tm, xa)
        } else if op == T_AND {
            self.model_val(tm, xa) && self.model_val(tm, xb)
        } else if op == T_OR {
            self.model_val(tm, xa) || self.model_val(tm, xb)
        } else if (op == T_EQ || op == T_NE) && xa as usize < ts.len() && ts[xa as usize].w == W_BOOL && xb as usize < ts.len() && ts[xb as usize].w == W_BOOL {
            self.model_val(tm, xa) == self.model_val(tm, xb) == (op == T_EQ)
        } else {
            let a = self.kn.skel().atom_var(t, SEL_ATOM);
            a != NONE && self.sat.holds(a)
        };
        self.model_slots[ti].mv_stamp_val = self.m_now | v as u16 << 15;
        return v;
    }

    // Extracts theory literals needed by the skeleton SAT model into `out`, taking forced level-0
    // literals before deferred choices and recording prefix lengths before each choice in `cuts`.
    @always_inline
    fn model_lits(
        self: &mut Self,
        tm: &Terms,
        hyps: &Vector<u32>,
        goal: u32,
        out: &mut Vector<u64>,
        cuts: &mut Vector<u32>,
        root: &mut u64,
    ) bool {
        let nt = tm.ts.len();
        if self.model_slots.len() < nt {
            self.model_slots.resize_default(nt);
        }
        self.m_now = self.m_now.wrapping_add(1) & 0x7FFFu16;
        if self.m_now == 0 {
            zero_vec(&mut self.model_slots);
            self.m_now = 1;
        }
        if self.lit_slots.len() < nt {
            self.lit_slots.resize_default(nt);
        }
        self.lit_now = self.lit_now.wrapping_add(1);
        self.ref_now = self.ref_now.wrapping_add(1);
        if self.lit_now == 0 || self.ref_now == 0 {
            zero_vec(&mut self.lit_slots);
            self.lit_now = 1;
            self.ref_now = 1;
        }
        if self.eqc_pair.len() != 0 {
            self.eqc_map.clear();
            self.eqc_pair.clear_copy();
        }
        self.lit_indexed = 0;
        let rl = self.sat.root_level();
        self.ml_todo.clear_copy();
        // Phase 1: seed worklists from hypotheses (`+`) and negated goal (`-`), then drain forced literals
        // before popping deferred propositional choices (recording prefix cutpoints in `cuts`).
        self.ml_split_g.clear_copy();
        self.ml_split_h.clear_copy();
        for j in 0..hyps.len() {
            self.ml_todo.push(hyps[j] as u64 << 2 | 1);
        }
        self.ml_todo.push(goal as u64 << 2 | 2);
        for _s in 0..FACTS_MAX * 4 {
            let mut deferred = false;
            if self.ml_todo.len() == 0 {
                if self.ml_split_g.len() != 0 {
                    cuts.push(out.len() as u32);
                    self.ml_todo.push(self.ml_split_g.pop().unwrap());
                    deferred = true;
                } else if self.ml_split_h.len() != 0 {
                    cuts.push(out.len() as u32);
                    self.ml_todo.push(self.ml_split_h.pop().unwrap());
                    deferred = true;
                } else {
                    return true;
                }
            }
            let e0 = self.ml_todo.pop().unwrap();
            let mut t = (e0 >> 2) as u32;
            let g = e0 & 2;
            let mut pos = (e0 & 1) != 0;
            let ts = tm.ts.as_slice();
            let mut tx = &ts[t as usize];
            let mut op = tx.op;
            for _u in 0..FACTS_MAX * 4 {
                if op == T_NOT {
                    t = tx.a;
                    pos = !pos;
                    tx = &ts[t as usize];
                    op = tx.op;
                    continue;
                }
                if op == T_AND && pos || op == T_OR && !pos {
                    self.ml_todo.push(tx.a as u64 << 2 | g | pos as u64);
                    t = tx.b;
                    tx = &ts[t as usize];
                    op = tx.op;
                    continue;
                }
                break;
            }
            if op == T_BOOL {
                continue;
            }
            let e = t as u64 << 2 | g | pos as u64;
            let xa = tx.a;
            let xb = tx.b;
            let mut lit = NONE_LIT;
            if op == T_AND || op == T_OR {
                if !deferred && !self.model_forced(tm, t, rl) {
                    if g != 0 {
                        self.ml_split_g.push(e);
                    } else {
                        self.ml_split_h.push(e);
                    }
                    continue;
                }
                if unlikely(self.lit_indexed < out.len()) {
                    self.sync_lit_index(tm, out);
                }
                if self.refuted(tm, xa, !pos, REFUTE_DEPTH) || self.refuted(tm, xb, !pos, REFUTE_DEPTH) {
                    continue;
                }
                let side = if self.refuted(tm, xa, pos, REFUTE_DEPTH) {
                    xb
                } else if self.model_val(tm, xa) == pos || self.refuted(tm, xb, pos, REFUTE_DEPTH) {
                    xa
                } else {
                    xb
                };
                self.ml_todo.push(side as u64 << 2 | g | pos as u64);
                continue;
            }
            if op == T_EQ || op == T_NE {
                let wa = ts[xa as usize].w;
                let wb = ts[xb as usize].w;
                if wa == W_BOOL && wb == W_BOOL {
                    if !deferred && !self.model_forced(tm, t, rl) {
                        if g != 0 {
                            self.ml_split_g.push(e);
                        } else {
                            self.ml_split_h.push(e);
                        }
                        continue;
                    }
                    let va = self.model_val(tm, xa);
                    let vb = self.model_val(tm, xb);
                    if va == vb {
                        lit = tlit(t, SEL_ATOM, op == T_EQ);
                    }
                    self.ml_todo.push(xa as u64 << 2 | g | va as u64);
                    self.ml_todo.push(xb as u64 << 2 | g | vb as u64);
                } else if wa != W_BOOL && wa != 0 && wb != W_BOOL && wb != 0 && op == T_EQ != pos {
                    let lt_var = self.kn.skel().atom_var(t, SEL_LT);
                    if !deferred && !(lt_var != NONE && self.sat.level_of(lt_var) <= rl) {
                        if g != 0 {
                            self.ml_split_g.push(e);
                        } else {
                            self.ml_split_h.push(e);
                        }
                        continue;
                    }
                    lit = if lt_var != NONE && self.sat.holds(lt_var) {
                        tlit(t, SEL_LT, true)
                    } else {
                        tlit(t, SEL_GT, true)
                    };
                } else {
                    lit = tlit(t, SEL_ATOM, pos);
                }
            } else {
                lit = tlit(t, SEL_ATOM, pos);
            }
            if lit != NONE_LIT {
                if g != 0 && *root == NONE_LIT && op != T_VAR {
                    *root = lit;
                }
                if !self.has_lit(lit) {
                    out.push(lit);
                }
            }
        }
        return false;
    }

    fn sync_lit_index(self: &mut Self, tm: &Terms, lits: &Vector<u64>) {
        if self.lit_indexed >= lits.len() {
            return;
        }
        let nt = tm.ts.len();
        if self.lit_slots.len() < nt {
            self.lit_slots.resize_default(nt);
        }
        let now = self.lit_now;
        let ls = lits.as_slice();
        let lsp = self.lit_slots.as_mut_ptr();
        let n = ls.len();
        let mut changed = false;
        for j in self.lit_indexed..n {
            let l = ls[j];
            let ti = (l >> 3) as usize;
            let bit = 1u8 << (l & 7) as u8;
            let sl = unsafe (lsp + ti);
            if unsafe (*sl).lit_stamp == now {
                let old = unsafe (*sl).lit_bits;
                if (old & bit) == 0 {
                    unsafe (*sl).lit_bits = old | bit;
                    changed = true;
                }
            } else {
                unsafe (*sl).lit_stamp = now;
                unsafe (*sl).lit_bits = bit;
                changed = true;
            }
            if (l >> 1 & 3) == SEL_ATOM {
                let y = tm.ref_at(ti as u32);
                if (y.op == T_EQ || y.op == T_NE) && y.op == T_EQ == ((l & 1) == 1) {
                    let (k2, v2) = pick(tm.ref_at(y.b).op == T_INT, (y.b, y.a), (y.a, y.b));
                    if tm.ref_at(k2).op == T_INT && tm.ref_at(v2).op != T_INT {
                        let vk = v2 as u64;
                        switch self.eqc_map.get(&vk) {
                            None => {
                                let idx = self.eqc_pair.len() as u32;
                                self.eqc_pair.push(ti as u64 | NONE as u64 << 32);
                                self.eqc_map.insert(vk, idx);
                            },
                            Some(idxp) => {
                                let idx = (*idxp) as usize;
                                let pair = self.eqc_pair[idx];
                                if (pair >> 32) as u32 == NONE {
                                    let t1 = (pair & 0xFFFFFFFFu64) as u32;
                                    let y1 = tm.ref_at(t1);
                                    let k1 = pick(tm.ref_at(y1.b).op == T_INT, y1.b, y1.a);
                                    if tm.ref_at(k1).k_ix != tm.ref_at(k2).k_ix && *tm.num_ref(tm.ref_at(k1)) != *tm.num_ref(
                                        tm.ref_at(k2),
                                    ) {
                                        self.eqc_pair.set(idx, t1 as u64 | ti as u64 << 32);
                                    }
                                }
                            },
                        }
                    }
                }
            }
        }
        self.lit_indexed = lits.len();
        if changed {
            self.ref_now = self.ref_now.wrapping_add(1);
            if unlikely(self.ref_now == 0) {
                let lsp2 = self.lit_slots.as_mut_ptr();
                for j in 0..self.lit_slots.len() {
                    unsafe lsp2[j].ref_stamp = 0;
                }
                self.ref_now = 1;
            }
        }
    }

    @always_inline
    const fn has_lit(self: &Self, lit: u64) bool {
        let ti = (lit >> 3) as usize;
        if ti >= self.lit_slots.len() {
            return false;
        }
        let sl = unsafe (self.lit_slots.as_ptr() + ti);
        return unsafe (*sl).lit_stamp == self.lit_now && (unsafe (*sl).lit_bits & 1u8 << (lit & 7) as u8) != 0;
    }

    /// Resets transient solver state between functions/queries and decommits oversized scratch buffers
    /// above `VA_CAP` (8 MiB) while retaining small warm capacities (`KEEP`) to avoid repeated heap churn.
    pub(package) fn forget(self: &mut Self) {
        if !self.dirty {
            return;
        }
        self.dirty = false;
        // Phase 1: reset incremental SAT, failure caches, and linear/LP working arrays.
        self.sat.inc_reset();
        const KEEP: usize = 16384;
        const VA_CAP: usize = 8 * 1024 * 1024;
        self.cc_valid = false;
        self.fails.clear_keeping(4096);
        vec_decommit_keep(&mut self.fatom, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.fval_i64, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.fval_big, KEEP, VA_CAP);
        if self.fstart.capacity() * sizeof(u32) > VA_CAP {
            self.fstart = Vector::<u32>::new();
            self.fstart.push(0);
        } else {
            vec_decommit_trunc(&mut self.fstart, 1, KEEP, VA_CAP);
        }
        if self.warm.len() > 4096 {
            self.warm = Map::<u32, Num>::new();
        } else {
            self.warm.clear();
        }
        self.kn.shrink();
        self.sat.shrink(true);
        self.lp.shrink();
        self.pf.shrink();
        vec_decommit_keep(&mut self.model, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.mval, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lin, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.stack, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lrows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.lpool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.erows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.epool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.crows, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cpool, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.frames, KEEP, VA_CAP);
        // Phase 2: trim generation-stamped model/literal/ring/suggest scratch tables and reset their epochs.
        vec_decommit_keep(&mut self.fixes, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.gden, KEEP, VA_CAP);
        if self.model_slots.len() > 32768 {
            vec_decommit_keep(&mut self.model_slots, KEEP, VA_CAP);
            self.m_now = 0;
        }
        if self.lit_slots.len() > 8192 {
            vec_decommit_keep(&mut self.lit_slots, KEEP, VA_CAP);
            self.lit_now = 0;
            self.ref_now = 0;
        }
        self.eqc_map.clear_keeping(4096);
        vec_decommit_keep(&mut self.eqc_pair, KEEP, VA_CAP);
        self.eqm_head.clear_keeping(4096);
        vec_decommit_keep(&mut self.eqm_prev, KEEP, VA_CAP);
        if self.bv_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.bv_stamp, KEEP, VA_CAP);
            self.bv_now = 0;
        }
        if self.ring_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.ring_stamp, KEEP, VA_CAP);
            self.ring_now = 0;
        }
        vec_decommit_keep(&mut self.ring_lspan, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ring_bloom, KEEP, VA_CAP);
        self.leaf_ix.clear_keeping(4096);
        vec_decommit_keep(&mut self.leaf_span, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.leaf_bloom, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.leaf_data, KEEP, VA_CAP);
        self.leaf_tm_ptr = 0;
        self.leaf_tm_len = 0;
        vec_decommit_keep(&mut self.sort_buf, KEEP, VA_CAP);
        if self.ratom_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.ratom_stamp, KEEP, VA_CAP);
            self.ratom_now = 0;
        }
        if self.op_seen_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.op_seen_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.op_flags, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.op_form_h, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.op_model_h, KEEP, VA_CAP);
            self.op_seen_now = 0;
        }
        if self.s_ht.len() > 32768 {
            vec_decommit_keep(&mut self.s_ht, KEEP, VA_CAP);
            self.s_ht_now = 0;
        }
        vec_decommit_keep(&mut self.s_bh_slot, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_active, KEEP, VA_CAP);
        // Phase 3: trim congruence-closure, proof-tree, and bit-blasting/LP sub-arena capacities.
        vec_decommit_keep(&mut self.s_bnext, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_multi, KEEP, VA_CAP);
        if self.seen.len() > 32768 {
            vec_decommit_keep(&mut self.seen, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.sedge, KEEP, VA_CAP);
            self.now = 0;
        }
        vec_decommit_keep(&mut self.cc_prev_lits, KEEP, VA_CAP);
        self.cc_tm_ptr = 0;
        self.cc_tm_gen = 0;
        vec_decommit_keep(&mut self.cc_term, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_consts, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sels, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_apps, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_seq_at, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_seq_viewa, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.rep, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.next, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.size, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ostart, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.olist, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.uhead, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.unext, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.uval, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.ehead, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_k_terms, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_h, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_id, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_base, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.cc_sig_comm, KEEP, VA_CAP);
        if self.cc_lit_stamp.len() > 32768 {
            vec_decommit_keep(&mut self.cc_lit_stamp, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_p1, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_p2, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_i1, KEEP, VA_CAP);
            vec_decommit_keep(&mut self.cc_lit_i2, KEEP, VA_CAP);
            self.cc_lit_now = 0;
        }
        vec_decommit_keep(&mut self.edges, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.enext, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.pend, KEEP, VA_CAP);
        self.uf.clear_keeping(8192);
        self.cc_ix.clear_keeping(8192);
        self.sig.clear_keeping(8192);
        self.sig_base_valid = false;
        self.sig_undo.clear_copy();
        self.cc_sig_base_undo.clear_copy();
        self.cc_init_cong.clear_copy();
        self.memo.clear_keeping(8192);
        self.eqk.clear_keeping(8192);
        self.tested.clear_keeping(8192);
        self.stated_eqs.clear_keeping(8192);
        self.eq_seen.clear_keeping(8192);
        self.opp_seen.clear_keeping(8192);
        self.ag_byv.clear_keeping(8192);
        self.ag_sig.clear_keeping(8192);
        self.br_ix.clear_keeping(8192);
        self.sel_views.clear_keeping(32768);
        self.kuf.ix.clear_keeping(8192);
        self.s_min_at.clear_keeping(8192);
        const VA_SM: usize = 8 * 1024 * 1024;
        vec_decommit_keep(&mut self.ag_val, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_has, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_held, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_size, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_next, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_pos, KEEP, VA_SM);
        vec_decommit_keep(&mut self.ag_neg, KEEP, VA_SM);
        vec_decommit_keep(&mut self.jroot, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_atoms, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_ea, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_eb, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_ek, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_er, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_has_lo, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_has_hi, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_lo, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_hi, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_lo_id, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_hi_id, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_lo_d, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_hi_d, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_log_prev, KEEP, VA_SM);
        vec_decommit_keep(&mut self.br_log_r, KEEP, VA_SM);
        vec_decommit_keep(&mut self.sim_val, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.sim_model, KEEP, VA_CAP);
        vec_decommit_keep(&mut self.s_imp_lits, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_imp_cuts, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_imp_part, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_cur, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_ch, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_first, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_trial, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_model, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_min_mval, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_bits_sub, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_bits_in, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_bits_rest, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_ref_iseq, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_ref_cands, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_ref_sure, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_exp_path, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_exp_args, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_two, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_va, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_vb, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_vt, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_cegar_ref, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_class_fs, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_first, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_second, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_ra, KEEP, VA_SM);
        vec_decommit_keep(&mut self.s_nla_rb, KEEP, VA_SM);
    }

    fn lemma_with(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, bits: bool, guess: bool) bool {
        if self.kn.subsumed(lits) {
            return true;
        }
        let mut key = lits_hash(lits) ^ root.wrapping_mul(0x9E3779B97F4A7C15);
        key = key ^ bits as u64 << 1 ^ guess as u64 << 2 ^ self.nla_allowed as u64 << 3 ^ self.lp.ovf.wide as u64 << 4;
        if let Some(e) = self.fails.get(&key) {
            let (start, end) = (self.fstart[(*e) as usize] as usize, self.fstart[(*e) as usize + 1] as usize);
            self.model.clear_copy();
            self.mval.clear_copy();
            for q in start..end {
                let fa = self.fatom[q];
                let fv = self.fval_i64[q];
                if (fa & 0x80000000u32) == 0 {
                    self.model.push(fa);
                    self.mval.push(Num::from_i64(fv));
                } else {
                    self.model.push(fa & 0x7FFFFFFFu32);
                    self.mval.push(self.fval_big[fv as usize]);
                }
            }
            return false;
        }
        self.sat_cut = false;
        if self.lemma_found(tm, lits, root, bits, guess) {
            return true;
        }
        if self.steps <= self.limit && !self.gave_up && !self.sat_cut {
            if self.fails.len() >= FAILS_KEPT {
                self.fails.clear();
                self.fatom.clear_copy();
                self.fval_i64.clear_copy();
                self.fval_big.clear_copy();
                self.fstart.truncate_copy(1);
            }
            self.fails.insert(key, (self.fstart.len() - 1) as u32);
            let n = self.model.len();
            self.fatom.reserve(n);
            self.fval_i64.reserve(n);
            for q in 0..n {
                let a = self.model[q];
                let v = self.mval[q];
                if fits_i64(&v) && (a & 0x80000000u32) == 0 {
                    self.fatom.push(a);
                    self.fval_i64.push(v.limb(0) as i64);
                } else {
                    let bi = self.fval_big.len() as i64;
                    self.fval_big.push(v);
                    self.fatom.push(a | 0x80000000u32);
                    self.fval_i64.push(bi);
                }
            }
            self.fstart.push(self.fatom.len() as u32);
        }
        return false;
    }

    fn lemma_found(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, bits: bool, guess: bool) bool {
        self.cc_big = false;
        self.lp.big = false;
        self.last_lemma_bits = false;
        if let Some(built) = self.kn.state(tm, lits) {
            let ovf0 = self.lp.ovf_seen;
            self.lp.ovf_seen = false;
            self.lp.ovf.hit = false;
            let mut ref_ok = self.refute(tm, built.get(), guess);
            let ref_ovf = self.lp.ovf.hit || self.lp.ovf_seen;
            if !ref_ok && !self.lp.ovf.wide && ref_ovf && built.get().rows.len() <= 128 {
                self.lp.ovf.wide = true;
                ref_ok = self.refute(tm, built.get(), guess);
                self.lp.ovf.wide = false;
            }
            self.lp.ovf_seen = ovf0 || ref_ovf;
            if ref_ok {
                if self.kn.lemma(tm, built, &self.pf) {
                    return true;
                }
            } else {
                self.kn.recycle(built);
            }
        }
        if guess && (self.cc_big || self.lp.big) && root != NONE_LIT && self.ring_refute(tm, lits, root, guess) {
            return true;
        }
        let mut sub = replace(&mut self.s_bits_sub, Vector::<u64>::new());
        let mut in_sub = replace(&mut self.s_bits_in, Vector::<bool>::new());
        let mut res = false;
        for pass in 0..2u32 {
            sub.clear_copy();
            in_sub.clear_copy();
            let mut bounded = false;
            if bits && Solver::has_bits(tm, lits) {
                self.cone(tm, lits, root, &mut in_sub);
                for j in 0..lits.len() {
                    if !in_sub[j] {
                        continue;
                    }
                    let t = (lits[j] >> 3) as u32;
                    if self.names_exact(tm, t, pass == 0) {
                        bounded = bounded || pass == 0 && !self.names_exact(tm, t, false);
                        in_sub.set(j, false);
                        if lits[j] == root {
                            sub.clear_copy();
                            break;
                        }
                    } else {
                        sub.push(lits[j]);
                    }
                }
            }
            if self.bits_refute(tm, lits, &sub, &in_sub, guess, pass == 0) {
                self.last_lemma_bits = true;
                res = true;
                break;
            }
            if !bounded {
                break;
            }
        }
        self.s_bits_sub = sub;
        self.s_bits_in = in_sub;
        return res;
    }

    const fn eval_model_u128(self: &Self, bits: &Vector<u32>) u128 {
        let n = bits.len().min(128);
        let mut u: u128 = 0;
        for i in 0..n {
            if self.bit_of(bits[i]) {
                u |= 1u128 << i;
            }
        }
        return u;
    }

    const fn eval_model_i64(self: &Self, bits: &Vector<u32>) i64 {
        let n = bits.len();
        if n == 0 {
            return 0;
        }
        let mut u: u64 = 0;
        for i in 0..n {
            if self.bit_of(bits[i]) {
                u |= 1u64 << i as u64;
            }
        }
        if n < 64 && self.bit_of(bits[n - 1]) {
            u |= ~((1u64 << n as u64) - 1);
        }
        return u as i64;
    }

    fn ensure_heavy_permit(self: &mut Self) {
        if self.bits_pool != null && !self.heavy_held {
            unsafe (*self.bits_pool).acquire_heavy_permit();
            self.heavy_held = true;
        }
    }

    // Runs up to 4 CEGAR bit-blasting refinement rounds: solves the abstracted CNF (trying SIMD
    // simulation first when `use_sim`), checks any SAT witness against every unrefined `AbstEntry`
    // (`T_MUL`/`T_DIV`/`T_REM`), and incrementally blasts exact circuits only for violated ops.
    fn solve_bits_cegar(self: &mut Self, tm: &Terms, budget: u32, use_sim: bool) u8 {
        let mut rem_budget = budget;
        let mut va = replace(&mut self.s_cegar_va, Vector::<u32>::new());
        let mut vb = replace(&mut self.s_cegar_vb, Vector::<u32>::new());
        let mut vt = replace(&mut self.s_cegar_vt, Vector::<u32>::new());
        let mut refine_ids = replace(&mut self.s_cegar_ref, Vector::<u32>::new());
        let mut out_r: u8 = SAT_ABORT;
        // Phase 1: iterative solve-and-check loop; returns immediately on UNSAT or genuine SAT model.
        for round in 0..4u32 {
            self.sim_active = false;
            let r = if use_sim && self.kn.bits().simulate(&mut self.sim_val, &mut self.sim_model) {
                self.sim_active = true;
                self.sat.steps = 0;
                SAT_MODEL
            } else {
                let mut step_cap = rem_budget;
                if !self.bits_is_float && self.kn.bits().has_nonlin && self.kn.bits().cnf.nv >= 20000 && step_cap > 128000 {
                    step_cap = 128000;
                }
                let res = self.sat.solve_checked(self.kn.blast_begin_lr(), step_cap, true);
                let spent_s = self.sat.steps;
                let _ = self.spend(spent_s / SAT_STEP_COST);
                rem_budget = rem_budget.saturating_sub(spent_s);
                res
            };
            if r != SAT_MODEL || !self.kn.bits().has_unrefined() {
                out_r = r;
                break;
            }
            if round >= 2 {
                self.ensure_heavy_permit();
                if !self.kn.bits_mut().refine_all_abst(tm) {
                    self.sim_active = false;
                    out_r = SAT_ABORT;
                    break;
                }
                if rem_budget == 0 {
                    self.sim_active = false;
                    out_r = SAT_ABORT;
                    break;
                }
                continue;
            }
            refine_ids.clear_copy();
            let na = self.kn.bits().abst.len();
            for i in 0..na {
                let e = self.kn.bits().abst[i];
                if e.refined {
                    continue;
                }
                let x = tm.at(e.t);
                let mut ok_entry = false;
                if x.op == T_MUL && e.kk <= 128 {
                    if self.kn.bits_mut().term_bits(tm, x.a, e.kk, &mut va) && self.kn.bits_mut().term_bits(
                        tm,
                        x.b,
                        e.kk,
                        &mut vb,
                    ) {
                        vt.clear_copy();
                        for bi in 0..e.kk as usize {
                            vt.push(self.kn.bits().vecs[e.start as usize + bi]);
                        }
                        let au = self.eval_model_u128(&va);
                        let bu = self.eval_model_u128(&vb);
                        let tu = self.eval_model_u128(&vt);
                        let mask: u128 = if e.kk == 128 {
                            ~0u128
                        } else {
                            (1u128 << e.kk as usize) - 1
                        };
                        ok_entry = (au.wrapping_mul(&bu) & mask) == (tu & mask);
                    }
                } else if x.op != T_MUL && e.kk <= 64 {
                    let wa = tm.ref_at(x.a).w;
                    let wb = tm.ref_at(x.b).w;
                    let op_w = if exact_w(wa) || exact_w(wb) {
                        64u32
                    } else {
                        (wa as u32 + 1).max(wb as u32 + 1)
                    };
                    if op_w <= 63 && self.kn.bits_mut().term_bits(tm, x.a, op_w, &mut va) && self.kn.bits_mut().term_bits(
                        tm,
                        x.b,
                        op_w,
                        &mut vb,
                    ) {
                        vt.clear_copy();
                        for bi in 0..e.kk as usize {
                            vt.push(self.kn.bits().vecs[e.start as usize + bi]);
                        }
                        let av = self.eval_model_i64(&va);
                        let bv = self.eval_model_i64(&vb);
                        let tv = self.eval_model_i64(&vt);
                        if bv == 0 {
                            ok_entry = true;
                        } else if !(av == i64::MIN && bv == -1) {
                            let qv = av / bv;
                            let rv = av % bv;
                            let mut defined = true;
                            if !exact_w(x.w) {
                                let (lo, hi) = Terms::range(x.w, x.sg);
                                if fits_i64(&lo) && fits_i64(&hi) {
                                    defined = qv >= lo.to_i64() && qv <= hi.to_i64();
                                } else {
                                    defined = false;
                                }
                            }
                            if !defined {
                                ok_entry = true;
                            } else {
                                ok_entry = pick(x.op == T_DIV, qv == tv, rv == tv);
                            }
                        }
                    }
                }
                if !ok_entry {
                    refine_ids.push(i as u32);
                }
            }
            if refine_ids.len() == 0 {
                out_r = SAT_MODEL;
                break;
            }
            let mut need_heavy = false;
            for j in 0..refine_ids.len() {
                let re = self.kn.bits().abst[refine_ids[j] as usize];
                if re.kk > 65 || tm.ref_at(re.t).op != T_MUL {
                    need_heavy = true;
                    break;
                }
            }
            if need_heavy {
                self.ensure_heavy_permit();
            }
            let mut failed_ref = false;
            for j in 0..refine_ids.len() {
                if !self.kn.bits_mut().refine_one(tm, refine_ids[j] as usize) {
                    failed_ref = true;
                    break;
                }
            }
            if failed_ref || rem_budget == 0 {
                self.sim_active = false;
                out_r = SAT_ABORT;
                break;
            }
        }
        va.clear_copy();
        vb.clear_copy();
        vt.clear_copy();
        refine_ids.clear_copy();
        self.s_cegar_va = va;
        self.s_cegar_vb = vb;
        self.s_cegar_vt = vt;
        self.s_cegar_ref = refine_ids;
        if out_r == SAT_ABORT {
            self.sim_active = false;
        }
        return out_r;
    }

    fn bits_refute(
        self: &mut Self,
        tm: &Terms,
        lits: &Vector<u64>,
        sub: &Vector<u64>,
        in_sub: &Vector<bool>,
        guess: bool,
        strict: bool,
    ) bool {
        if sub.len() == 0 || !Solver::has_bits(tm, sub) {
            return false;
        }
        let heavy = Solver::has_float_lits(tm, sub);
        self.bits_is_float = heavy;
        if self.bits_pool != null {
            let bp = unsafe &*self.bits_pool;
            let mut slot = bp.take(heavy);
            self.heavy_held = heavy;
            self.swap_bits_slot(slot.deref_mut());
            let ok = self.bits_refute_inner(tm, lits, sub, in_sub, guess, strict);
            self.swap_bits_slot(slot.deref_mut());
            let rel_extra = !heavy && self.heavy_held;
            self.heavy_held = false;
            bp.give(slot, heavy, rel_extra);
            if rel_extra {
                bp.release_heavy_permit();
            }
            return ok;
        }
        return self.bits_refute_inner(tm, lits, sub, in_sub, guess, strict);
    }

    fn bits_refute_inner(
        self: &mut Self,
        tm: &Terms,
        lits: &Vector<u64>,
        sub: &Vector<u64>,
        in_sub: &Vector<bool>,
        guess: bool,
        strict: bool,
    ) bool {
        if self.kn.blast_cegar(tm, sub) {
            if self.bits_pool == null {
                self.kn.reset_inc();
                self.sat.inc_reset();
            }
            let main_cap = pick(self.bits_cap != 0, self.bits_cap, SAT_STEPS);
            let cap = pick(guess, main_cap, SAT_EARLY_STEPS.min(main_cap));
            let budget = self.sat_budget(cap);
            let r = self.solve_bits_cegar(tm, budget, true);
            if r == SAT_REFUTED {
                self.sim_active = false;
                return self.kn.blast_lemma_lr();
            }
            if r == SAT_MODEL {
                self.sat_model();
            } else if r == SAT_ABORT {
                self.bits_aborted = true;
            }
            self.sim_active = false;
            self.sat_cut = self.sat_cut || r == SAT_ABORT && (budget < cap || self.bits_cap != 0);
            if r != SAT_MODEL || !guess {
                return false;
            }
            let mut rest = replace(&mut self.s_bits_rest, Vector::<u64>::new());
            rest.clear_copy();
            for j in 0..lits.len() {
                if !in_sub[j] && !self.names_exact(tm, (lits[j] >> 3) as u32, strict) {
                    rest.push(lits[j]);
                }
            }
            let mut ok2 = false;
            if Solver::has_bits(tm, &rest) && self.kn.blast_cegar(tm, &rest) {
                let b2 = self.sat_budget(cap);
                let r2 = self.solve_bits_cegar(tm, b2, true);
                self.sim_active = false;
                if r2 == SAT_REFUTED {
                    ok2 = self.kn.blast_lemma_lr();
                } else if r2 == SAT_ABORT {
                    self.bits_aborted = true;
                    self.sat_cut = self.sat_cut || b2 < cap || self.bits_cap != 0;
                }
            }
            self.s_bits_rest = rest;
            return ok2;
        }
        return false;
    }

    fn refuted(self: &mut Self, tm: &Terms, t0: u32, pos0: bool, depth0: u32) bool {
        let ts = tm.ts.as_slice();
        let mut t = t0;
        let mut pos = pos0;
        let mut depth = depth0;
        let mut tx = &ts[t as usize];
        let mut op = tx.op;
        if op == T_NOT || op == T_BOOL || op == T_EQ || op == T_NE {
            for _ in 0..REFUTE_DEPTH + 1 {
                if op == T_NOT {
                    if depth == 0 {
                        return false;
                    }
                    t = tx.a;
                    pos = !pos;
                    depth -= 1;
                } else if op == T_BOOL {
                    return tx.k_ix != 0 != pos;
                } else if (op == T_EQ || op == T_NE) && depth != 0 {
                    let xa = tx.a;
                    let ax = &ts[xa as usize];
                    if ax.w == W_BOOL {
                        let xb = tx.b;
                        let bx = &ts[xb as usize];
                        if bx.op == T_BOOL {
                            let same = bx.k_ix != 0 == (op == T_EQ);
                            t = xa;
                            pos = pos == same;
                            depth -= 1;
                        } else if ax.op == T_BOOL {
                            let same = ax.k_ix != 0 == (op == T_EQ);
                            t = xb;
                            pos = pos == same;
                            depth -= 1;
                        } else {
                            break;
                        }
                    } else {
                        break;
                    }
                } else {
                    break;
                }
                tx = &ts[t as usize];
                op = tx.op;
            }
        }
        if op == T_AND || op == T_OR {
            if depth == 0 {
                return false;
            }
            return self.refuted_conj(tm, t, depth << 1 | pos as u32);
        }
        let sl_a = self.lit_slots[t as usize];
        if sl_a.lit_stamp == self.lit_now && (sl_a.lit_bits & pick(pos, 1u8, 2u8)) != 0 {
            return true;
        }
        if op == T_EQ || op == T_NE {
            if op == T_EQ == pos && self.eqc_pair.len() != 0 {
                let xa = tx.a;
                let aw = ts[xa as usize].w;
                if aw != W_BOOL && aw != 0 {
                    return self.refuted_eqc_slow(tm, t, pos);
                }
            }
            return false;
        }
        if op == T_LT || op == T_LE {
            let xa = tx.a;
            let xb = tx.b;
            let ax = &ts[xa as usize];
            let bx = &ts[xb as usize];
            if ax.w != W_BOOL && ax.w != 0 && bx.w != W_BOOL && bx.w != 0 {
                let op_a = ax.op;
                let op_b = bx.op;
                if op_a == T_INT || op_b == T_INT || op_a == T_REM || op_a == T_BAND || op_b == T_REM || op_b == T_BAND {
                    return self.refuted_ord_slow(tm, t, pos);
                }
            }
        }
        return false;
    }

    @noinline
    fn refuted_conj(self: &mut Self, tm: &Terms, t: u32, pos_depth: u32) bool {
        let pos = (pos_depth & 1) != 0;
        let depth = pos_depth >> 1;
        let ti = t as usize;
        let tbit = pick(pos, 128u8, 64u8);
        let sl0 = self.lit_slots[ti];
        if sl0.lit_stamp == self.lit_now && (sl0.lit_bits & tbit) != 0 {
            return true;
        }
        let d1 = (depth + 1).min(15) as u8;
        if sl0.ref_stamp == self.ref_now {
            let fd = sl0.ref_depth;
            let cur = if pos {
                fd >> 4
            } else {
                fd & 0xFu8
            };
            if cur >= d1 {
                return false;
            }
        }
        let tx = &tm.ts[ti];
        let op = tx.op;
        let xa = tx.a;
        let xb = tx.b;
        let ra = self.refuted(tm, xa, pos, depth - 1);
        let res = if op == T_AND == pos {
            ra || self.refuted(tm, xb, pos, depth - 1)
        } else {
            ra && self.refuted(tm, xb, pos, depth - 1)
        };
        let sl = self.lit_slots.index_mut(ti);
        if res {
            if sl.lit_stamp == self.lit_now {
                sl.lit_bits = sl.lit_bits | tbit;
            } else {
                sl.lit_stamp = self.lit_now;
                sl.lit_bits = tbit;
            }
        } else if sl.ref_stamp != self.ref_now {
            sl.ref_stamp = self.ref_now;
            sl.ref_depth = if pos {
                d1 << 4
            } else {
                d1
            };
        } else {
            let old = sl.ref_depth;
            let nv = if pos {
                if old >> 4 < d1 {
                    old & 0xFu8 | d1 << 4
                } else {
                    old
                }
            } else if (old & 0xFu8) < d1 {
                old & 0xF0u8 | d1
            } else {
                old
            };
            sl.ref_depth = nv;
        }
        return res;
    }

    @cold
    @noinline
    fn refuted_eqc_slow(self: &mut Self, tm: &Terms, t: u32, pos: bool) bool {
        let tsp = tm.ts.as_ptr();
        let tx = unsafe &tsp[t as usize];
        let xa = tx.a;
        let xb = tx.b;
        let ax = unsafe &tsp[xa as usize];
        let bx = unsafe &tsp[xb as usize];
        let (k, v, kop, vop) = if bx.op == T_INT {
            (xb, xa, bx.op, ax.op)
        } else {
            (xa, xb, ax.op, bx.op)
        };
        if kop == T_INT && vop != T_INT {
            let vk = v as u64;
            if let Some(idxp) = self.eqc_map.get(&vk) {
                let pair = self.eqc_pair[(*idxp) as usize];
                let t1 = (pair & 0xFFFFFFFFu64) as u32;
                let y1 = unsafe &tsp[t1 as usize];
                let k1 = pick(unsafe tsp[y1.b as usize].op == T_INT, y1.b, y1.a);
                let conflict_t = if unsafe tsp[k1 as usize].k_ix != unsafe tsp[k as usize].k_ix && tm.num_at(k1) != tm.num_at(
                    k,
                ) {
                    t1
                } else {
                    (pair >> 32) as u32
                };
                if conflict_t != NONE {
                    let conflict_lit = tlit(conflict_t, SEL_ATOM, unsafe tsp[conflict_t as usize].op == T_EQ);
                    let mut two = replace(&mut self.s_two, Vector::<u64>::new());
                    two.clear_copy();
                    two.push(conflict_lit);
                    two.push(tlit(t, SEL_ATOM, pos));
                    let ok = self.lemma_with(tm, &two, NONE_LIT, false, false);
                    self.s_two = two;
                    return ok;
                }
            }
        }
        return false;
    }

    @cold
    @noinline
    const fn refuted_ord_slow(self: &Self, tm: &Terms, t: u32, pos: bool) bool {
        let tx = &tm.ts[t as usize];
        let strict = tx.op == T_LT;
        let xa = tx.a;
        let xb = tx.b;
        if pos {
            if let Some(al) = tm.low(xa) {
                if let Some(bh) = tm.high(xb) {
                    return bh < al || strict && bh == al;
                }
            }
        } else if let Some(ah) = tm.high(xa) {
            if let Some(bl) = tm.low(xb) {
                return ah < bl || !strict && ah == bl;
            }
        }
        return false;
    }

    const fn sat_budget(self: &Self, cap: u32) u32 {
        return cap.min((self.limit + 1 - self.steps.min(self.limit)).saturating_mul(SAT_STEP_COST));
    }

    fn cone(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, in_sub: &mut Vector<bool>) {
        in_sub.clear_copy();
        in_sub.reserve(lits.len());
        self.uf.clear();
        self.ufirst.clear_copy();
        let mut r = 0usize;
        for j in 0..lits.len() {
            let f = self.unknowns(tm, (lits[j] >> 3) as u32);
            self.ufirst.push(f);
            if lits[j] == root {
                r = j;
            }
        }
        let r0 = self.find(self.ufirst[r]);
        for j in 0..lits.len() {
            in_sub.push(j == r || r0 != NONE && self.find(self.ufirst[j]) == r0);
        }
    }

    @inline
    fn bv_reset(self: &mut Self, nt: usize) u16 {
        if unlikely(self.bv_stamp.len() < nt) {
            let nl = nt.max(self.bv_stamp.len() * 2);
            vec_grow_zero_u16(&mut self.bv_stamp, nl);
        }
        self.bv_now = self.bv_now.wrapping_add(1);
        if unlikely(self.bv_now == 0) {
            zero_vec(&mut self.bv_stamp);
            self.bv_now = 1;
        }
        return self.bv_now;
    }

    // Goal-directed relevance slicing (`ring_refute`): expands up to 2 leaf-sharing rings around `root`
    // using 128-bit Bloom filters and tries `refute` on the small slice before solving the full literal set.
    fn ring_refute(self: &mut Self, tm: &Terms, lits: &Vector<u64>, root: u64, guess: bool) bool {
        let n = lits.len();
        let nt = tm.ts.len();
        if unlikely(self.ring_stamp.len() < nt) {
            let nl = nt.max(self.ring_stamp.len() * 2);
            vec_grow_zero_u16(&mut self.ring_stamp, nl);
        }
        self.ring_now = self.ring_now.wrapping_add(1);
        if unlikely(self.ring_now == 0) {
            zero_vec(&mut self.ring_stamp);
            self.ring_now = 1;
        }
        let rnow = self.ring_now;
        let tptr = (tm as *const Terms) as usize;
        if unlikely(tptr != self.leaf_tm_ptr || nt < self.leaf_tm_len) {
            self.leaf_ix.clear();
            self.leaf_span.clear_copy();
            self.leaf_bloom.clear_copy();
            self.leaf_data.clear_copy();
            self.leaf_tm_ptr = tptr;
        }
        self.leaf_tm_len = nt;
        let mut lspan = replace(&mut self.ring_lspan, Vector::<u64>::new());
        let mut taken = replace(&mut self.ring_taken, Vector::<bool>::new());
        let mut add = replace(&mut self.ring_add, Vector::<u32>::new());
        let mut sub = replace(&mut self.ring_sub, Vector::<u64>::new());
        const RING_BLOOM_STACK: usize = 256;
        let mut sbloom: [u64x2; 256] = [u64x2::splat(0u64); 256];
        let use_heap_bloom = n > RING_BLOOM_STACK;
        let mut bloom = if use_heap_bloom {
            let mut b = replace(&mut self.ring_bloom, Vector::<u64x2>::new());
            b.clear_copy();
            b.reserve(n);
            b
        } else {
            Vector::<u64x2>::new()
        };
        lspan.clear_copy();
        taken.clear_copy();
        lspan.reserve(n);
        taken.reserve(n);
        let lp_ptr = lits.as_slice();
        // Phase 1: build cached per-literal leaf-term Bloom fingerprints and seed the root ring.
        let mut cur_bloom = u64x2::splat(0u64);
        let mut ldata = replace(&mut self.leaf_data, Vector::<u32>::new());
        for j in 0..n {
            let lit = lp_ptr[j];
            let t = (lit >> 3) as u32;
            let (ci, added) = self.leaf_ix.get_or_insert(t, self.leaf_span.len() as u32);
            let mut sp: u64 = 0;
            let bm = if added {
                let s0 = ldata.len();
                self.leaves_of(tm, t, &mut ldata);
                let s1 = ldata.len();
                let mut m0: u64 = 0;
                let mut m1: u64 = 0;
                for q in s0..s1 {
                    let h = (ldata[q] as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
                    let bit = 1u64 << (h >> 58);
                    let hi = h >> 57 & 1;
                    m0 |= bit & hi.wrapping_sub(1);
                    m1 |= bit & 0u64.wrapping_sub(hi);
                }
                let v = u64x2::from_array([m0, m1]);
                sp = s0 as u64 << 32 | (s1 - s0) as u64 + 1;
                self.leaf_span.push(sp);
                self.leaf_bloom.push(v);
                v
            } else {
                sp = self.leaf_span[ci as usize];
                self.leaf_bloom[ci as usize]
            };
            let s0 = (sp >> 32) as usize;
            let s1 = s0 + ((sp & 0xFFFFFFFFu64) as usize - 1);
            lspan.push(s0 as u64 << 32 | s1 as u64);
            if use_heap_bloom {
                bloom.push(bm);
            } else {
                sbloom[j] = bm;
            }
            let is_root = lit == root;
            if is_root {
                cur_bloom = cur_bloom | bm;
                for q in s0..s1 {
                    self.ring_stamp[ldata[q] as usize] = rnow;
                }
            }
            taken.push(is_root);
        }
        let mut prev: usize = 0;
        let mut refuted = false;
        let bp: []u64x2 = if use_heap_bloom {
            bloom.as_slice()
        } else {
            &sbloom[0..n]
        };
        // Phase 2: grow 2 relevance rings by shared leaf terms and test each slice via `refute`.
        for depth in 0..2u32 {
            add.clear_copy();
            let mut next_bloom = cur_bloom;
            for j in 0..n {
                if taken[j] {
                    continue;
                }
                let bm = bp[j];
                if simd::reduce_or(bm & cur_bloom) == 0 {
                    continue;
                }
                let sp = lspan[j];
                let s0 = (sp >> 32) as usize;
                let s1 = (sp & 0xFFFFFFFFu64) as usize;
                let mut hit = false;
                for q in s0..s1 {
                    if self.ring_stamp[ldata[q] as usize] == rnow {
                        hit = true;
                        break;
                    }
                }
                if hit {
                    taken[j] = true;
                    if depth == 0 {
                        next_bloom = next_bloom | bm;
                        for q in s0..s1 {
                            add.push(ldata[q]);
                        }
                    }
                }
            }
            if depth == 0 {
                cur_bloom = next_bloom;
                for q in 0..add.len() {
                    self.ring_stamp[add[q] as usize] = rnow;
                }
            }
            sub.clear_copy();
            for j in 0..n {
                if taken[j] {
                    sub.push(lp_ptr[j]);
                }
            }
            if sub.len() != prev && sub.len() < n {
                prev = sub.len();
                let lim = self.limit;
                self.limit = lim.min(self.steps.saturating_add(RING_STEPS));
                let mut ok = false;
                if let Some(built) = self.kn.state(tm, &sub) {
                    if self.refute(tm, built.get(), guess) {
                        ok = self.kn.lemma(tm, built, &self.pf);
                    } else {
                        self.kn.recycle(built);
                    }
                }
                self.limit = lim;
                if ok {
                    refuted = true;
                    break;
                }
            }
            if add.len() == 0 {
                break;
            }
        }
        self.leaf_data = ldata;
        self.ring_lspan = lspan;
        if use_heap_bloom {
            self.ring_bloom = bloom;
        }
        self.ring_taken = taken;
        self.ring_add = add;
        self.ring_sub = sub;
        return refuted;
    }

    fn leaves_of(self: &mut Self, tm: &Terms, t: u32, out: &mut Vector<u32>) {
        let x0 = tm.ref_at(t);
        let op0 = x0.op;
        if op0 == T_INT || op0 == T_BOOL {
            return;
        }
        if op0 == T_VAR || op0 == T_SEL {
            out.push(t);
            return;
        }
        let now = self.bv_reset(tm.ts.len());
        let bvp = self.bv_stamp.as_mut_slice();
        bvp[t as usize] = now;
        self.queue.clear_copy();
        self.queue.push(t);
        let ap = tm.args.as_slice();
        for _s in 0..LIN_MAX * 16 {
            if self.queue.len() == 0 {
                break;
            }
            let u = self.queue.pop().unwrap();
            let x = tm.ref_at(u);
            let op = x.op;
            if op == T_INT || op == T_BOOL {
                continue;
            }
            let arith = (LEAVES_ARITH_MASK >> op as u64 & 1u64) != 0;
            if !arith {
                out.push(u);
            }
            if arith || op != T_SEL && op != T_VAR {
                if pooled(op) {
                    let start = x.a as usize;
                    let end = start + x.b as usize;
                    self.queue.reserve(x.b as usize);
                    let mut j = start;
                    while j + 4 <= end {
                        let c0 = ap[j];
                        let c1 = ap[j + 1];
                        let c2 = ap[j + 2];
                        let c3 = ap[j + 3];
                        if bvp[c0 as usize] != now {
                            bvp[c0 as usize] = now;
                            self.queue.push(c0);
                        }
                        if bvp[c1 as usize] != now {
                            bvp[c1 as usize] = now;
                            self.queue.push(c1);
                        }
                        if bvp[c2 as usize] != now {
                            bvp[c2 as usize] = now;
                            self.queue.push(c2);
                        }
                        if bvp[c3 as usize] != now {
                            bvp[c3 as usize] = now;
                            self.queue.push(c3);
                        }
                        j += 4;
                    }
                    while j < end {
                        let c = ap[j];
                        if bvp[c as usize] != now {
                            bvp[c as usize] = now;
                            self.queue.push(c);
                        }
                        j += 1;
                    }
                } else if (NO_OPND_MASK >> op as u64 & 1u64) == 0 {
                    let ca = x.a;
                    if bvp[ca as usize] != now {
                        bvp[ca as usize] = now;
                        self.queue.push(ca);
                    }
                    if !unary_op(op) {
                        let cb = x.b;
                        if bvp[cb as usize] != now {
                            bvp[cb as usize] = now;
                            self.queue.push(cb);
                        }
                    }
                }
            }
        }
    }

    fn unknowns(self: &mut Self, tm: &Terms, t: u32) u32 {
        let now = self.bv_reset(tm.ts.len());
        self.queue.clear_copy();
        self.queue.push(t);
        let mut first = NONE;
        for _s in 0..LIN_MAX * 16 {
            if self.queue.len() == 0 {
                break;
            }
            let u = self.queue.pop().unwrap();
            if self.bv_stamp[u as usize] == now {
                continue;
            }
            self.bv_stamp[u as usize] = now;
            let x = tm.ref_at(u);
            let op = x.op;
            if op == T_INT || op == T_BOOL {
                continue;
            }
            if (ARITH_INT_MASK >> op as u64 & 1u64) != 0 {
                if self.bv_stamp[x.a as usize] != now {
                    self.queue.push(x.a);
                }
                if (UNARY_INT_MASK >> op as u64 & 1u64) == 0 && self.bv_stamp[x.b as usize] != now {
                    self.queue.push(x.b);
                }
                continue;
            }
            if float_op(op) {
                if op == T_FFMA {
                    for j in x.a..x.a + x.b {
                        let c = tm.args[j as usize];
                        if self.bv_stamp[c as usize] != now {
                            self.queue.push(c);
                        }
                    }
                } else {
                    if self.bv_stamp[x.a as usize] != now {
                        self.queue.push(x.a);
                    }
                    if !unary_op(op) && self.bv_stamp[x.b as usize] != now {
                        self.queue.push(x.b);
                    }
                }
                continue;
            }
            if is_count(tm, x) {
                let c = tm.args[x.a as usize];
                if self.bv_stamp[c as usize] != now {
                    self.queue.push(c);
                }
            }
            if first == NONE {
                first = u;
            } else {
                let a = self.find(first);
                let b = self.find(u);
                if a != b {
                    self.uf.insert(b, a);
                }
            }
        }
        return first;
    }

    pub(module) fn find(self: &mut Self, u: u32) u32 {
        if u == NONE {
            return NONE;
        }
        let mut x = u;
        for _k in 0..self.uf.len() + 1 {
            let (p, _) = self.uf.get_or_insert(x, x);
            if p == x {
                break;
            }
            let g = *self.uf.get(&p).unwrap();
            self.uf.insert(x, g);
            x = g;
        }
        return x;
    }

    fn names_exact(self: &mut Self, tm: &Terms, t: u32, strict: bool) bool {
        let now = self.bv_reset(tm.ts.len());
        let bvp = self.bv_stamp.as_mut_slice();
        self.queue.clear_copy();
        self.queue.push(t);
        for _s in 0..LIN_MAX * 16 {
            if self.queue.len() == 0 {
                return false;
            }
            let u = self.queue.pop().unwrap();
            if bvp[u as usize] == now {
                continue;
            }
            bvp[u as usize] = now;
            let x = tm.ref_at(u);
            let op = x.op;
            if tm.is_int(u) && exact_w(x.w) && (strict || (EXACT_KEEP_MASK >> op as u64 & 1u64) == 0) {
                return true;
            }
            if op == T_CALL || op == T_VAR {
                continue;
            }
            if pooled(op) {
                let ap = tm.args.as_slice();
                for j in x.a..x.a + x.b {
                    let c = ap[j as usize];
                    if bvp[c as usize] != now {
                        self.queue.push(c);
                    }
                }
            } else if (NO_OPND_MASK >> op as u64 & 1u64) == 0 {
                if bvp[x.a as usize] != now {
                    self.queue.push(x.a);
                }
                if !unary_op(op) && bvp[x.b as usize] != now {
                    self.queue.push(x.b);
                }
            }
        }
        return true;
    }

    const fn has_bits(tm: &Terms, lits: &Vector<u64>) bool {
        for j in 0..lits.len() {
            if (tm.bitty[(lits[j] >> 3) as usize] & 1) != 0 {
                return true;
            }
        }
        return false;
    }

    const fn has_float_lits(tm: &Terms, lits: &Vector<u64>) bool {
        for j in 0..lits.len() {
            if (tm.bitty[(lits[j] >> 3) as usize] & 2) != 0 {
                return true;
            }
        }
        return false;
    }

    const fn has_float_terms(tm: &Terms, hyps: &Vector<u32>, goal: u32) bool {
        if (tm.bitty[goal as usize] & 2) != 0 {
            return true;
        }
        for j in 0..hyps.len() {
            if (tm.bitty[hyps[j] as usize] & 2) != 0 {
                return true;
            }
        }
        return false;
    }

    fn sat_model(self: &mut Self) {
        self.model.clear_copy();
        self.mval.clear_copy();
        let bl = self.kn.bits();
        let mut v = replace(&mut self.s_exp_args, Vector::<u32>::new());
        v.clear_copy();
        for j in 0..bl.leaves.len() {
            let t = bl.leaves[j];
            bl.leaf_bits(t, &mut v);
            let n = v.len();
            let mut x = Num::zero();
            for i in 0..n {
                x = x + x + wide(self.bit_of(v[n - 1 - i]) as i64);
            }
            if n > 0 && self.bit_of(v[n - 1]) {
                x = x - Num::one().shl(n);
            }
            self.model.push(t);
            self.mval.push(x);
        }
        self.s_exp_args = v;
    }

    const fn bit_of(self: &Self, l: u32) bool {
        if l == L_TRUE {
            return true;
        }
        if l == L_FALSE {
            return false;
        }
        let v = (l >> 1) as usize;
        let h = if self.sim_active {
            self.sim_model[v]
        } else {
            self.sat.holds(v as u32)
        };
        return h == ((l & 1) == 0);
    }
}
