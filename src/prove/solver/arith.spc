// Prover linear/nonlinear arithmetic refutation, branch-and-bound, and cuts.
import prove::solver::core as *;
import prove::solver::cc as *;
import ast::ast as *;
import prove::terms as *;
import prove::kernel as *;
import prove::blast as *;
import prove::sat as *;
import std::simd;

extend Solver {
    // Nelson-Oppen theory refutation loop (untrusted search producing a `Proof` checked by TCB `kernel.spc`):
    // combines congruence closure (`cc_build`/`cc_run`), fast bound propagation (`bound_refute_st`),
    // branch-and-bound Simplex (`bb`), and interface-equality suggestion/splitting (`suggest`/`agreed`).
    pub(module) fn refute(self: &mut Self, tm: &Terms, st: &Stated, guess: bool) bool {
        if st.rows.len() == 0 && st.eqs.len() == 0 {
            return false;
        }
        self.pf.clear();
        self.cc_on = false;
        self.cut_for = NONE;
        let nt = tm.ts.len();
        if unlikely(self.ratom_stamp.len() < nt) {
            let nl = nt.max(self.ratom_stamp.len() * 2);
            self.ratom_stamp.resize_default(nl);
        }
        self.ratom_now = self.ratom_now.wrapping_add(1);
        if unlikely(self.ratom_now == 0) {
            zero_vec(&mut self.ratom_stamp);
            self.ratom_now = 1;
        }
        // Phase 1: stamp active atoms referenced by linear rows and index stated equalities.
        let ranow = self.ratom_now;
        let n_rows = st.rows.len();
        if n_rows != 0 {
            let neqs_in = st.eqs.len();
            let use_eq_map = neqs_in > 4;
            let eqp = st.eqs.as_slice();
            if use_eq_map {
                self.stated_eqs.clear();
                for j in 0..neqs_in {
                    let e = eqp[j];
                    let u = (e >> 32) as u32;
                    let v = e as u32;
                    self.stated_eqs.insert(pair(u.min(v), u.max(v)), 1);
                }
            }
            let rap = self.ratom_stamp.as_mut_slice();
            let rowp = st.rows.as_slice();
            let poolp = st.pool.as_slice();
            for r in 0..n_rows {
                let x = rowp[r];
                if neqs_in != 0 && x.len == 2 && x.k.is_zero() {
                    let p0 = poolp[x.start as usize];
                    let p1 = poolp[x.start as usize + 1];
                    let is_opp = if likely((p0.c.raw & 1) == 0 && (p1.c.raw & 1) == 0) {
                        p0.c.raw.wrapping_add(p1.c.raw) == 0 && p0.c.raw != 0x8000000000000000u64
                    } else {
                        p0.c.is_opposite(&p1.c)
                    };
                    if is_opp {
                        let (u, v) = (p0.atom, p1.atom);
                        let pk = pair(u.min(v), u.max(v));
                        let skip = if use_eq_map {
                            self.stated_eqs.contains_key(&pk)
                        } else {
                            let mut hit = false;
                            for ej in 0..neqs_in {
                                let e = eqp[ej];
                                let eu = (e >> 32) as u32;
                                let ev = e as u32;
                                if pair(eu.min(ev), eu.max(ev)) == pk {
                                    hit = true;
                                    break;
                                }
                            }
                            hit
                        };
                        if skip {
                            continue;
                        }
                    }
                }
                for j in x.start..x.start + x.len {
                    rap[poolp[j as usize].atom as usize] = ranow;
                }
            }
            if st.has_mul {
                let n_pool = st.pool.len();
                for j in 0..n_pool {
                    let x = tm.ref_at(poolp[j].atom);
                    if x.op != T_MUL || tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT {
                        continue;
                    }
                    let (xa, xb) = (x.a, x.b);
                    for side in 0..2 {
                        self.lin.clear_copy();
                        let mut k = Num::zero();
                        if lin_form(tm, pick(side == 0, xa, xb), Num::one(), &mut k, &mut self.lin, &mut self.stack) {
                            let rap2 = self.ratom_stamp.as_mut_slice();
                            let ln = self.lin.len();
                            for q in 0..ln {
                                rap2[self.lin[q].atom as usize] = ranow;
                            }
                        }
                    }
                }
            }
        }
        self.eqf.clear_copy();
        // Phase 2: build congruence closure and check pure-EUF / select-array conflicts before running LP.
        self.eqk.clear();
        self.tested.clear();
        if st.eqs.len() != 0 || st.lits.len() != 0 && st.neqs.len() != 0 {
            if !self.cc_build(tm, st) {
                return false;
            }
            let eqs = st.eqs.as_slice();
            let neq_e = eqs.len();
            self.pend.reserve(neq_e);
            let cfl = self.cc_ix.fast_len();
            let cfp = self.cc_ix.fast_mut_ptr();
            let cfn = self.cc_ix.stamp_now();
            for j in 0..neq_e {
                let e = eqs[j];
                let t0 = (e >> 32) as u32;
                let t1 = e as u32;
                let u = if likely(t0 as usize < cfl) && unsafe cfp[t0 as usize].stamp == cfn {
                    unsafe cfp[t0 as usize].val
                } else {
                    *self.cc_ix.get(&t0).unwrap()
                };
                let v = if likely(t1 as usize < cfl) && unsafe cfp[t1 as usize].stamp == cfn {
                    unsafe cfp[t1 as usize].val
                } else {
                    *self.cc_ix.get(&t1).unwrap()
                };
                self.pend.push(Edge { u: u, v: v, p: j as u32, q: NONE, kind: E_IN });
            }
            self.lit_edges(tm, st);
            switch self.cc_run(tm, st) {
                Some(c) => {
                    if c {
                        return true;
                    }
                },
                None => {
                    return false;
                },
            }
            self.opp_row_edges(tm, st);
            if self.pend.len() != 0 {
                switch self.cc_run(tm, st) {
                    Some(c) => {
                        if c {
                            return true;
                        }
                    },
                    None => {
                        return false;
                    },
                }
            }
            if self.class_row(tm, st) {
                return true;
            }
        }
        // Phase 3: cheap bound-propagation refutation fast path for large linear systems (`>= 48` rows).
        if st.rows.len() >= 48 {
            let broot = self.bound_refute_st(tm, st);
            if broot != NONE {
                self.pf.facts.clear_copy();
                self.pf.trees.push(Tree { root: broot, ha: NONE, hb: NONE, upto: 0 });
                self.pf.end = X_LA;
                self.pf.p = (self.pf.trees.len() - 1) as u32;
                return true;
            }
        }
        let mut tests: u32 = 0;
        let mut is_eq = replace(&mut self.s_ref_iseq, Vector::<bool>::new());
        let mut cands = replace(&mut self.s_ref_cands, Vector::<u64>::new());
        let mut sure = replace(&mut self.s_ref_sure, Vector::<bool>::new());
        is_eq.clear_copy();
        // Phase 4: main Nelson-Oppen fixpoint (`ROUNDS_MAX`): assemble linear rows, solve LIA/NIA via `bb`,
        // verify model agreement (`agreed`), and propagate or case-split implied equalities.
        let mut has_is_eq = false;
        let mut res = false;
        for _round in 0..ROUNDS_MAX {
            if self.cc_on && !self.eq_rows(tm) {
                break;
            }
            self.rows_of(tm, st, NONE, NONE);
            let upto = self.pf.facts.len() as u32;
            let has_prod = if !st.has_mul && self.eqf.len() == 0 && self.crows.len() == 0 {
                false
            } else {
                self.pool_products(tm)
            };
            let (mut r, mut root) = self.bb(tm, self.warm.len() != 0 && !has_prod);
            let shifts: [usize; 2] = if self.lp.ovf.wide {
                [NUM_BITS / 2 - 8, NUM_BITS / 4]
            } else {
                [NUM_NARROW / 2 - 8, NUM_NARROW / 4]
            };
            for shift in shifts {
                if r == L_ABORT && self.lp.ovf.hit && self.keep_small_rows(shift) {
                    let again = self.bb(tm, false);
                    r = again.0;
                    root = again.1;
                }
            }
            if r == L_ABORT {
                if self.same_form_refute(tm, st) {
                    res = true;
                    break;
                }
                break;
            }
            if r == L_CONFLICT {
                self.pf.trees.push(Tree { root: root, ha: NONE, hb: NONE, upto: upto });
                self.pf.end = X_LA;
                self.pf.p = (self.pf.trees.len() - 1) as u32;
                res = true;
                break;
            }
            self.keep_model();
            self.wit = true;
            if !self.cc_on {
                if !st.has_app && st.eqs.len() == 0 && st.neqs.len() == 0 && st.lits.len() == 0 {
                    break;
                }
                if !self.cc_build(tm, st) {
                    break;
                }
                self.opp_row_edges(tm, st);
            }
            let mut merged = self.pend.len() != 0;
            cands.clear_copy();
            sure.clear_copy();
            if !self.suggest(tm, st, true, &mut cands, &mut sure) {
                break;
            }
            for pass in 0..3u32 {
                if pass >= 1 && (merged || !guess) {
                    break;
                }
                if pass == 1 {
                    let mut open = false;
                    for k in 0..cands.len() {
                        open = open || !sure[k] && !self.tested.contains_key(&cands[k]);
                    }
                    if open && self.wit && self.agreed(tm, st) {
                        break;
                    }
                    if open && !has_is_eq && st.rows.len() + self.eqf.len() * 2 >= 8 {
                        self.eq_row_mask(st, &mut is_eq);
                        has_is_eq = true;
                    }
                    if !open || !has_is_eq {
                        continue;
                    }
                    let mut eq_tests: u32 = 0;
                    self.eq_seen.clear();
                    for k in 0..cands.len() {
                        if sure[k] || self.tested.contains_key(&cands[k]) {
                            continue;
                        }
                        if eq_tests >= TESTS_MAX {
                            break;
                        }
                        if !self.eq_seen.insert_if_new(cands[k], 1) {
                            continue;
                        }
                        let u = (cands[k] >> 32) as u32;
                        let v = cands[k] as u32;
                        if self.rep[u as usize] == self.rep[v as usize] {
                            self.tested.insert(cands[k], 1);
                            continue;
                        }
                        let a = self.cc_term[u as usize];
                        let b = self.cc_term[v as usize];
                        eq_tests += 1;
                        let t1 = self.implied_eq(tm, st, &is_eq, a, b);
                        if t1 == NONE {
                            continue;
                        }
                        let t2 = self.implied_eq(tm, st, &is_eq, b, a);
                        if t2 == NONE {
                            continue;
                        }
                        self.tested.insert(cands[k], 1);
                        self.pend.push(Edge { u: u, v: v, p: t1, q: t2, kind: E_ARITH });
                        merged = true;
                    }
                    continue;
                }
                for k in 0..cands.len() {
                    if sure[k] != (pass == 0) || self.tested.contains_key(&cands[k]) {
                        continue;
                    }
                    let u = (cands[k] >> 32) as u32;
                    let v = cands[k] as u32;
                    let a = self.cc_term[u as usize];
                    let b = self.cc_term[v as usize];
                    if pass != 0 && self.wit && self.parted(tm, a, b) {
                        self.tested.insert(cands[k], 1);
                        continue;
                    }
                    if tests >= TESTS_MAX {
                        break;
                    }
                    tests += 1;
                    self.tested.insert(cands[k], 1);
                    if self.rep[u as usize] == self.rep[v as usize] {
                        continue;
                    }
                    let t1 = if pass == 0 {
                        self.implied_same(tm, a, b)
                    } else {
                        self.implied(tm, st, a, b)
                    };
                    if t1 == NONE {
                        continue;
                    }
                    let t2 = if pass == 0 {
                        self.implied_same(tm, b, a)
                    } else {
                        self.implied(tm, st, b, a)
                    };
                    if t2 == NONE {
                        continue;
                    }
                    self.pend.push(Edge { u: u, v: v, p: t1, q: t2, kind: E_ARITH });
                    merged = true;
                }
            }
            if !merged {
                res = self.nla_attempt(tm, st);
                break;
            }
            switch self.cc_run(tm, st) {
                Some(c) => {
                    if c {
                        res = true;
                        break;
                    }
                },
                None => {
                    break;
                },
            }
        }
        self.s_ref_iseq = is_eq;
        self.s_ref_cands = cands;
        self.s_ref_sure = sure;
        return res;
    }

    fn class_row(self: &mut Self, tm: &Terms, st: &Stated) bool {
        for r in 0..st.rows.len() {
            let x = st.rows[r];
            if x.len < 2 || !(Num::zero() < x.k) {
                continue;
            }
            let u0 = switch self.cc_ix.get(&st.pool[x.start as usize].atom) {
                Some(u) => *u,
                None => {
                    continue;
                },
            };
            let mut sum = Num::zero();
            let mut one = true;
            for j in x.start..x.start + x.len {
                let t = st.pool[j as usize];
                switch ck(sum.checked_add(&t.c)) {
                    Some(s) => sum = s,
                    None => {
                        one = false;
                    },
                }
                switch self.cc_ix.get(&t.atom) {
                    Some(u) => {
                        one = one && self.rep[(*u) as usize] == self.rep[u0 as usize];
                    },
                    None => {
                        one = false;
                    },
                }
            }
            if !one || !sum.is_zero() {
                continue;
            }
            let mut fs = replace(&mut self.s_class_fs, Vector::<u32>::new());
            fs.clear_copy();
            for j in x.start + 1..x.start + x.len {
                let u = *self.cc_ix.get(&st.pool[j as usize].atom).unwrap();
                let f = if u == u0 {
                    NONE
                } else {
                    self.explain(u0, u, 0)
                };
                if u != u0 && f == NONE {
                    fs.clear_copy();
                    break;
                }
                if f != NONE {
                    fs.push(f);
                }
            }
            if fs.len() == 0 {
                self.s_class_fs = fs;
                continue;
            }
            self.lrows.clear_copy();
            self.lpool.clear_copy();
            self.lin.clear_copy();
            for j in x.start..x.start + x.len {
                self.lin.push(st.pool[j as usize]);
            }
            self.push_lrow(x.k, RowRef { i: r as u32, kind: RW_IN });
            for j in 0..fs.len() {
                let f = self.pf.facts[fs[j] as usize];
                for d in 0..2 {
                    let (a, b) = pick(d == 0, (f.a, f.b), (f.b, f.a));
                    self.push_diff_lrow(
                        tm,
                        a,
                        b,
                        Num::zero(),
                        RowRef { i: fs[j], kind: pick(d == 0, RW_EQ_LE, RW_EQ_GE) },
                    );
                }
            }
            fs.clear_copy();
            self.s_class_fs = fs;
            let upto = self.pf.facts.len() as u32;
            let (res, root) = self.bb(tm, false);
            if res == L_CONFLICT {
                self.pf.trees.push(Tree { root: root, ha: NONE, hb: NONE, upto: upto });
                self.pf.end = X_LA;
                self.pf.p = (self.pf.trees.len() - 1) as u32;
                return true;
            }
        }
        return false;
    }

    fn same_form_refute(self: &mut Self, tm: &Terms, st: &Stated) bool {
        if !self.cc_on && !self.cc_build(tm, st) {
            return false;
        }
        let mut cands = replace(&mut self.s_ref_cands, Vector::<u64>::new());
        let mut sure = replace(&mut self.s_ref_sure, Vector::<bool>::new());
        cands.clear_copy();
        sure.clear_copy();
        if !self.suggest(tm, st, false, &mut cands, &mut sure) {
            self.s_ref_cands = cands;
            self.s_ref_sure = sure;
            return false;
        }
        let mut sm = false;
        for k in 0..cands.len() {
            if !sure[k] || !self.tested.insert_if_new(cands[k], 1) {
                continue;
            }
            let u = (cands[k] >> 32) as u32;
            let v = cands[k] as u32;
            if self.rep[u as usize] == self.rep[v as usize] {
                continue;
            }
            let a = self.cc_term[u as usize];
            let b = self.cc_term[v as usize];
            let t1 = self.implied_same(tm, a, b);
            if t1 == NONE {
                continue;
            }
            let t2 = self.implied_same(tm, b, a);
            if t2 == NONE {
                continue;
            }
            self.pend.push(Edge { u: u, v: v, p: t1, q: t2, kind: E_ARITH });
            sm = true;
        }
        cands.clear_copy();
        sure.clear_copy();
        self.s_ref_cands = cands;
        self.s_ref_sure = sure;
        if !sm {
            return false;
        }
        switch self.cc_run(tm, st) {
            Some(c) => {
                if c {
                    return true;
                }
            },
            None => {
                return false;
            },
        }
        return self.class_row(tm, st);
    }

    fn implied_same(self: &mut Self, tm: &Terms, a: u32, b: u32) u32 {
        self.lrows.clear_copy();
        self.lpool.clear_copy();
        self.push_diff_lrow(tm, a, b, Num::one(), RowRef { i: NONE, kind: RW_HYP });
        if self.lrows.len() != 1 || self.lrows[0].len != 0 || !(Num::zero() < self.lrows[0].k) {
            return NONE;
        }
        let upto = self.pf.facts.len() as u32;
        let (r, root) = self.bb(tm, false);
        if r != L_CONFLICT {
            return NONE;
        }
        self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
        return (self.pf.trees.len() - 1) as u32;
    }

    fn implied(self: &mut Self, tm: &Terms, st: &Stated, a: u32, b: u32) u32 {
        self.rows_of(tm, st, a, b);
        self.keep_linked(tm);
        let upto = self.pf.facts.len() as u32;
        let (r, root) = self.bb(tm, true);
        self.wit = r == L_FEAS;
        if r != L_CONFLICT {
            return NONE;
        }
        self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
        return (self.pf.trees.len() - 1) as u32;
    }

    fn row_eq_opp(st: &Stated, i: usize, j: usize) bool {
        let x = st.rows[i];
        let y = st.rows[j];
        if x.len != y.len || x.len == 0 || !x.k.is_opposite(&y.k) {
            return false;
        }
        for q in 0..x.len {
            let a = st.pool[(x.start + q) as usize];
            let b = st.pool[(y.start + q) as usize];
            if a.atom != b.atom || !a.c.is_opposite(&b.c) {
                return false;
            }
        }
        return true;
    }

    fn eq_row_mask(self: &mut Self, st: &Stated, out: &mut Vector<bool>) {
        let n = st.rows.len();
        out.assign_fill(n, false);
        let mut i: usize = 0;
        let mut rem: usize = 0;
        while i + 1 < n {
            if Solver::row_eq_opp(st, i, i + 1) {
                out.set(i, true);
                out.set(i + 1, true);
                i += 2;
            } else {
                rem += (st.rows[i].len != 0) as usize;
                i += 1;
            }
        }
        if i < n && st.rows[i].len != 0 {
            rem += 1;
        }
        if rem < 2 {
            return;
        }
        self.eqm_head.clear();
        vec_simd_fill_u32(&mut self.eqm_prev, n, NONE);
        for r in 0..n {
            if out[r] || st.rows[r].len == 0 {
                continue;
            }
            let x = st.rows[r];
            let mut h: u64 = hmix(0x9E3779B97F4A7C15, x.len);
            for q in 0..x.len {
                h = hmix(h, st.pool[(x.start + q) as usize].atom);
            }
            let mut hprev = NONE;
            if let Some(p) = self.eqm_head.get(&h) {
                hprev = *p;
                let mut cur = hprev;
                for _s in 0..n {
                    if cur == NONE {
                        break;
                    }
                    if Solver::row_eq_opp(st, cur as usize, r) {
                        out.set(cur as usize, true);
                        out.set(r, true);
                        break;
                    }
                    cur = self.eqm_prev[cur as usize];
                }
            }
            if !out[r] {
                self.eqm_prev.set(r, hprev);
                self.eqm_head.insert(h, r as u32);
            }
        }
    }

    fn load_rows(self: &mut Self, tm: &Terms, st: &Stated, mask: []bool, full: bool) {
        self.lrows.clear_copy();
        self.lpool.clear_copy();
        let nr_st = st.rows.len();
        self.lrows.reserve(nr_st + self.eqf.len() * 2);
        self.lpool.reserve(st.pool.len() + self.eqf.len() * 2);
        let filt = mask.len() != 0;
        let sts = st.pool.as_slice();
        let rows_s = st.rows.as_slice();
        for r in 0..nr_st {
            if filt && !mask[r] {
                continue;
            }
            let x = rows_s[r];
            let s = x.start as usize;
            let n = x.len as usize;
            if self.cc_on && n == 2 && x.k.is_zero() && self.same_class(&sts[s], &sts[s + 1]) {
                continue;
            }
            let mut unit = n == 0;
            if !unit {
                for j in s..s + n {
                    let cr = sts[j].c.raw;
                    if cr == 2u64 || cr == 0xFFFFFFFFFFFFFFFEu64 {
                        unit = true;
                        break;
                    }
                }
            }
            if unit {
                let start = self.lpool.len() as u32;
                for j in s..s + n {
                    self.lpool.push(sts[j]);
                }
                self.lrows.push(LRow { k: x.k, start: start, len: x.len, r: RowRef { i: r as u32, kind: RW_IN } });
            } else if let Some(g) = coef_gcd(&st.pool, s, s + n) {
                let div_g = !g.is_zero() && g != Num::one();
                let start = self.lpool.len() as u32;
                if div_g {
                    for j in s..s + n {
                        let t = sts[j];
                        self.lpool.push(LinTerm { c: t.c.div_euclid(&g), atom: t.atom });
                    }
                    let k = Num::zero() - (Num::zero() - x.k).div_euclid(&g);
                    self.lrows.push(LRow { k: k, start: start, len: x.len, r: RowRef { i: r as u32, kind: RW_IN } });
                } else {
                    for j in s..s + n {
                        self.lpool.push(sts[j]);
                    }
                    self.lrows.push(LRow { k: x.k, start: start, len: x.len, r: RowRef { i: r as u32, kind: RW_IN } });
                }
            }
        }
        let one = Num::one();
        let mone = wide(-1);
        let zero = Num::zero();
        for j in 0..self.eqf.len() {
            let fi = self.eqf[j];
            let f = self.pf.facts[fi as usize];
            let op_a = tm.ref_at(f.a).op;
            let op_b = tm.ref_at(f.b).op;
            let plain_a = op_a != T_INT && op_a != T_ADD && op_a != T_SUB && op_a != T_NEG && op_a != T_MUL;
            let plain_b = op_b != T_INT && op_b != T_ADD && op_b != T_SUB && op_b != T_NEG && op_b != T_MUL;
            if plain_a && plain_b {
                if f.a == f.b {
                    let s0 = self.lpool.len() as u32;
                    self.lrows.push(LRow { k: zero, start: s0, len: 0, r: RowRef { i: fi, kind: RW_EQ_LE } });
                    self.lrows.push(LRow { k: zero, start: s0, len: 0, r: RowRef { i: fi, kind: RW_EQ_GE } });
                } else {
                    let (lo, hi, c_lo, c_hi) = pick(f.a < f.b, (f.a, f.b, one, mone), (f.b, f.a, mone, one));
                    let s0 = self.lpool.len() as u32;
                    self.lpool.push(LinTerm { c: c_lo, atom: lo });
                    self.lpool.push(LinTerm { c: c_hi, atom: hi });
                    self.lrows.push(LRow { k: zero, start: s0, len: 2, r: RowRef { i: fi, kind: RW_EQ_LE } });
                    let s1 = self.lpool.len() as u32;
                    self.lpool.push(LinTerm { c: c_hi, atom: lo });
                    self.lpool.push(LinTerm { c: c_lo, atom: hi });
                    self.lrows.push(LRow { k: zero, start: s1, len: 2, r: RowRef { i: fi, kind: RW_EQ_GE } });
                }
            } else {
                self.lin.clear_copy();
                let mut k0 = zero;
                if lin_form(tm, f.a, one, &mut k0, &mut self.lin, &mut self.stack) && lin_form(
                    tm,
                    f.b,
                    mone,
                    &mut k0,
                    &mut self.lin,
                    &mut self.stack,
                ) {
                    let n0 = self.lin.len();
                    switch merge_terms(&mut self.lin, 0, n0) {
                        Some(n) => {
                            if let Some(g) = coef_gcd(&self.lin, 0, n) {
                                let div_g = !g.is_zero() && g != one;
                                let (k_le, k_ge) = if div_g {
                                    for i in 0..n {
                                        let t = self.lin[i];
                                        self.lin.set(i, LinTerm { c: t.c.div_euclid(&g), atom: t.atom });
                                    }
                                    (zero - (zero - k0).div_euclid(&g), zero - k0.div_euclid(&g))
                                } else {
                                    (k0, zero - k0)
                                };
                                let s0 = self.lpool.len() as u32;
                                for i in 0..n {
                                    self.lpool.push(self.lin[i]);
                                }
                                self.lrows.push(
                                    LRow { k: k_le, start: s0, len: n as u32, r: RowRef { i: fi, kind: RW_EQ_LE } },
                                );
                                let s1 = self.lpool.len() as u32;
                                for i in 0..n {
                                    let t = self.lin[i];
                                    self.lpool.push(LinTerm { c: zero - t.c, atom: t.atom });
                                }
                                self.lrows.push(
                                    LRow { k: k_ge, start: s1, len: n as u32, r: RowRef { i: fi, kind: RW_EQ_GE } },
                                );
                            }
                        },
                        None => {
                            self.lp.ovf_seen = true;
                        },
                    }
                }
            }
        }
        if full && self.cut_for != self.eqf.len() as u32 {
            self.eliminate();
            self.cut_for = self.eqf.len() as u32;
        }
        for j in 0..self.crows.len() {
            let x = self.crows[j];
            let start = self.lpool.len() as u32;
            for q in x.start..x.start + x.len {
                self.lpool.push(self.cpool[q as usize]);
            }
            self.lrows.push(LRow { k: x.k, start: start, len: x.len, r: x.r });
        }
        if full && self.nla_on {
            self.nla_rows(tm, st);
        }
    }

    fn implied_eq(self: &mut Self, tm: &Terms, st: &Stated, is_eq: &Vector<bool>, a: u32, b: u32) u32 {
        self.load_rows(tm, st, is_eq.as_slice(), false);
        let n_before = self.lrows.len();
        self.push_diff_lrow(tm, a, b, Num::one(), RowRef { i: NONE, kind: RW_HYP });
        if self.lrows.len() == n_before {
            return NONE;
        }
        self.keep_linked(tm);
        if self.lrows.len() <= 1 && (self.lrows.len() == 0 || self.lrows[0].len != 0) {
            return NONE;
        }
        let full_rows = st.rows.len() + self.eqf.len() * 2;
        if self.lrows.len() > 32 || self.lrows.len() * 2 >= full_rows {
            return NONE;
        }
        self.wit = false;
        let upto = self.pf.facts.len() as u32;
        let dr = self.lp.try_diff_i64(tm, &self.lrows, &self.lpool, &self.warm, true);
        if dr == L_FEAS {
            return NONE;
        }
        if dr == L_CONFLICT {
            if !self.spend(1) {
                return NONE;
            }
            let root = self.new_node();
            if !self.leaf(root) {
                return NONE;
            }
            self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
            return (self.pf.trees.len() - 1) as u32;
        }
        if !self.lp.load(tm, &self.lrows, &self.lpool, &self.warm, true) {
            return NONE;
        }
        if !self.spend(1) {
            return NONE;
        }
        let cost = 1 + (self.lp.nr * self.lp.nv / PIVOT_CELLS) as u32;
        let room = ((self.limit + 1 - self.steps.min(self.limit)) / cost + 1).min(32);
        let p0 = self.lp.pivots;
        let r = self.lp.check(room);
        let _ = self.spend((self.lp.pivots - p0).saturating_mul(cost));
        if r != L_CONFLICT {
            return NONE;
        }
        let root = self.new_node();
        if !self.leaf(root) {
            return NONE;
        }
        self.pf.trees.push(Tree { root: root, ha: a, hb: b, upto: upto });
        return (self.pf.trees.len() - 1) as u32;
    }

    fn same_class(self: &Self, p: &LinTerm, q: &LinTerm) bool {
        if !p.c.is_opposite(&q.c) || !(p.c == Num::one() || q.c == Num::one()) {
            return false;
        }
        let (u, v) = (self.cc_ix.get(&p.atom), self.cc_ix.get(&q.atom));
        if u.is_none() || v.is_none() {
            return false;
        }
        return self.rep[(*u.unwrap()) as usize] == self.rep[(*v.unwrap()) as usize];
    }

    fn push_diff_lrow(self: &mut Self, tm: &Terms, a: u32, b: u32, mut k: Num, rref: RowRef) {
        self.lin.clear_copy();
        if lin_form(tm, a, Num::one(), &mut k, &mut self.lin, &mut self.stack) && lin_form(
            tm,
            b,
            wide(-1),
            &mut k,
            &mut self.lin,
            &mut self.stack,
        ) {
            self.push_lrow(k, rref);
        }
    }

    fn rows_of(self: &mut Self, tm: &Terms, st: &Stated, ha: u32, hb: u32) {
        let empty: [bool; 0] = [];
        self.load_rows(tm, st, empty, true);
        if ha != NONE {
            self.push_diff_lrow(tm, ha, hb, Num::one(), RowRef { i: NONE, kind: RW_HYP });
        }
    }

    fn nla_rows(self: &mut Self, tm: &Terms, st: &Stated) {
        let ms = self.pf.monos.len() as u32;
        for r in 0..self.lrows.len() {
            let x = self.lrows[r];
            for q in x.start..x.start + x.len {
                let a = self.lpool[q as usize].atom;
                let y = tm.ref_at(a);
                if y.op != T_MUL || tm.ref_at(y.a).op == T_INT || tm.ref_at(y.b).op == T_INT {
                    continue;
                }
                let mut seen = false;
                for j in ms..self.pf.monos.len() as u32 {
                    seen = seen || self.pf.monos[j as usize] == a;
                }
                if !seen {
                    self.pf.monos.push(a);
                }
            }
        }
        let mn = self.pf.monos.len() as u32 - ms;
        let mut added: u32 = 0;
        let mut firsts = replace(&mut self.s_nla_first, Vector::<RowRef>::new());
        let mut seconds = replace(&mut self.s_nla_second, Vector::<RowRef>::new());
        let mut ra = replace(&mut self.s_nla_ra, Vector::<LinTerm>::new());
        let mut rb = replace(&mut self.s_nla_rb, Vector::<LinTerm>::new());
        let mut done = false;
        for pi in 0..mn {
            if done {
                break;
            }
            let x = tm.ref_at(self.pf.monos[(ms + pi) as usize]);
            let (xa, xb) = (x.a, x.b);
            for side in 0..2u32 {
                if done {
                    break;
                }
                let (u, v) = if side == 0 {
                    (xa, xb)
                } else {
                    (xb, xa)
                };
                firsts.clear_copy();
                seconds.clear_copy();
                for r in 0..st.rows.len() {
                    let row = st.rows[r];
                    let mut has_u = false;
                    for j in row.start..row.start + row.len {
                        has_u = has_u || st.pool[j as usize].atom == u;
                    }
                    if has_u {
                        firsts.push(RowRef { i: r as u32, kind: RW_IN });
                    }
                    if row.len == 1 && st.pool[row.start as usize].atom == v {
                        seconds.push(RowRef { i: r as u32, kind: RW_IN });
                    }
                }
                for (t0, list) in [(u, 0u32), (v, 1u32)] {
                    if tm.low(t0).is_some() {
                        if list == 0 {
                            firsts.push(RowRef { i: t0, kind: RW_LO });
                        } else {
                            seconds.push(RowRef { i: t0, kind: RW_LO });
                        }
                    }
                    if tm.high(t0).is_some() {
                        if list == 0 {
                            firsts.push(RowRef { i: t0, kind: RW_HI });
                        } else {
                            seconds.push(RowRef { i: t0, kind: RW_HI });
                        }
                    }
                }
                for f in 0..firsts.len() {
                    if done {
                        break;
                    }
                    let mut ka = Num::zero();
                    if !self.base_row(tm, st, firsts[f], &mut ra, &mut ka) {
                        continue;
                    }
                    for g in 0..seconds.len() {
                        if added >= NLA_ROWS {
                            done = true;
                            break;
                        }
                        let mut kb = Num::zero();
                        if !self.base_row(tm, st, seconds[g], &mut rb, &mut kb) {
                            continue;
                        }
                        let mut k = Num::zero();
                        if !product_row(tm, &ra, ka, &rb, kb, &self.pf.monos, ms, mn, &mut self.lin, &mut k) {
                            continue;
                        }
                        let idx = self.pf.prods.len() as u32;
                        self.pf.prods.push(Prod { a: firsts[f], b: seconds[g], ms: ms, mn: mn });
                        self.push_lrow(k, RowRef { i: idx, kind: RW_PROD });
                        added += 1;
                    }
                }
            }
        }
        firsts.clear_copy();
        seconds.clear_copy();
        ra.clear_copy();
        rb.clear_copy();
        self.s_nla_first = firsts;
        self.s_nla_second = seconds;
        self.s_nla_ra = ra;
        self.s_nla_rb = rb;
    }

    fn tangent(self: &mut Self, tm: &Terms, cur: u32) bool {
        if self.tangents >= TANGENTS_MAX {
            return false;
        }
        let mut rx = replace(&mut self.s_nla_ra, Vector::<LinTerm>::new());
        let mut ry = replace(&mut self.s_nla_rb, Vector::<LinTerm>::new());
        let mut out_ok = false;
        let mut stop = false;
        for a in 0..self.lp.na {
            if stop {
                break;
            }
            let p = self.lp.atom[a];
            let x = tm.ref_at(p);
            if x.op != T_MUL || tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT {
                continue;
            }
            let xj = switch self.lp.ix.get(&x.a) {
                Some(v) => (*v) as usize,
                None => {
                    continue;
                },
            };
            let yj = switch self.lp.ix.get(&x.b) {
                Some(v) => (*v) as usize,
                None => {
                    continue;
                },
            };
            let m = ck(self.lp.val[xj].n.checked_mul(&self.lp.val[yj].n));
            if m.is_none() || m.unwrap() == self.lp.val[a].n {
                continue;
            }
            for cx in 0..2u32 {
                if stop {
                    break;
                }
                for cy in 0..2u32 {
                    let fx = self.bound_ref(xj, cx == 1);
                    let fy = self.bound_ref(yj, cy == 1);
                    if fx.i == NONE || fy.i == NONE {
                        continue;
                    }
                    let mut kx = Num::zero();
                    let mut ky = Num::zero();
                    if !self.factor_row(tm, fx, &mut rx, &mut kx) || !self.factor_row(tm, fy, &mut ry, &mut ky) {
                        continue;
                    }
                    let ms = self.pf.monos.len() as u32;
                    self.pf.monos.push(p);
                    let mut k = Num::zero();
                    if !product_row(tm, &rx, kx, &ry, ky, &self.pf.monos, ms, 1, &mut self.lin, &mut k) || !self.breaks(
                        &self.lin,
                        k,
                    ) {
                        self.pf.monos.truncate(ms as usize);
                        continue;
                    }
                    let idx = self.pf.prods.len() as u32;
                    self.pf.prods.push(Prod { a: fx, b: fy, ms: ms, mn: 1 });
                    if self.scoped_row(k, RowRef { i: idx, kind: RW_PROD }, cur) {
                        self.tangents += 1;
                        out_ok = true;
                    }
                    stop = true;
                    break;
                }
            }
        }
        rx.clear_copy();
        ry.clear_copy();
        self.s_nla_ra = rx;
        self.s_nla_rb = ry;
        return out_ok;
    }

    const fn bound_ref(self: &Self, j: usize, upper: bool) RowRef {
        let none = RowRef { i: NONE, kind: RW_IN };
        let (has, r) = if upper {
            (self.lp.has_hi[j], self.lp.hi_r[j])
        } else {
            (self.lp.has_lo[j], self.lp.lo_r[j])
        };
        if !has || r.i == NONE {
            return none;
        }
        let ok = r.kind == RW_LO || r.kind == RW_HI || r.kind == RW_SPLIT_LO || r.kind == RW_SPLIT_HI;
        return pick(ok, r, none);
    }

    fn bound_row(self: &Self, tm: &Terms, r: RowRef, out: &mut Vector<LinTerm>, k: &mut Num) bool {
        out.clear();
        let b = if r.kind == RW_LO {
            tm.low(r.i)
        } else {
            tm.high(r.i)
        };
        if b.is_none() {
            return false;
        }
        if r.kind == RW_LO {
            out.push(LinTerm { c: wide(-1), atom: r.i });
            *k = b.unwrap();
        } else {
            out.push(LinTerm { c: Num::one(), atom: r.i });
            *k = Num::zero() - b.unwrap();
        }
        return true;
    }

    fn factor_row(self: &Self, tm: &Terms, r: RowRef, out: &mut Vector<LinTerm>, k: &mut Num) bool {
        if r.kind != RW_SPLIT_LO && r.kind != RW_SPLIT_HI {
            return self.bound_row(tm, r, out, k);
        }
        let nd = self.pf.nodes[r.i as usize];
        out.clear();
        if r.kind == RW_SPLIT_LO {
            out.push(LinTerm { c: Num::one(), atom: nd.atom });
            *k = Num::zero() - nd.v;
            return true;
        }
        out.push(LinTerm { c: wide(-1), atom: nd.atom });
        let one = Num::one();
        switch ck(nd.v.checked_add(&one)) {
            Some(v) => *k = v,
            None => {
                return false;
            },
        }
        return true;
    }

    fn breaks(self: &Self, row: &Vector<LinTerm>, k: Num) bool {
        let mut s = k;
        for q in 0..row.len() {
            let j = switch self.lp.ix.get(&row[q].atom) {
                Some(v) => (*v) as usize,
                None => {
                    return false;
                },
            };
            if self.lp.val[j].d != Num::one() {
                return false;
            }
            switch ck(row[q].c.checked_mul(&self.lp.val[j].n)) {
                Some(m) => {
                    switch ck(s.checked_add(&m)) {
                        Some(t) => s = t,
                        None => {
                            return false;
                        },
                    }
                },
                None => {
                    return false;
                },
            }
        }
        return Num::zero() < s;
    }

    fn scoped_row_in(self: &mut Self, k: Num, r: RowRef, cur: u32, with_lo: bool, lo_r: RowRef) bool {
        let n = switch merge_terms(&mut self.lin, 0, self.lin.len()) {
            Some(v) => v,
            None => {
                self.lp.ovf_seen = true;
                return false;
            },
        };
        let g = switch coef_gcd(&self.lin, 0, n) {
            Some(v) => v,
            None => {
                return false;
            },
        };
        if n == 0 || g.is_zero() {
            return false;
        }
        let g_one = g == Num::one();
        if !g_one {
            for j in 0..n {
                let e = self.lin[j];
                self.lin.set(j, LinTerm { c: e.c.div_euclid(&g), atom: e.atom });
            }
        }
        let hi = if g_one {
            Num::zero() - k
        } else {
            (Num::zero() - k).div_euclid(&g)
        };
        let sj = self.lp.add_row(&self.lin, n);
        if sj == NONE {
            return false;
        }
        self.keep_row(n, Num::zero() - hi, r);
        let s0 = sj as usize;
        self.frames.push(
            Frame {
                lo: self.lp.lo[s0],
                hi: self.lp.hi[s0],
                lo_r: self.lp.lo_r[s0],
                hi_r: self.lp.hi_r[s0],
                node: cur,
                j: sj,
                has_lo: false,
                has_hi: false,
                right: true,
            },
        );
        self.lp.bound(s0, true, hi, r);
        if with_lo {
            let lo = if g_one {
                Num::zero() - k
            } else {
                Num::zero() - k.div_euclid(&g)
            };
            self.lp.bound(s0, false, lo, lo_r);
        }
        return true;
    }

    fn scoped_row(self: &mut Self, k: Num, r: RowRef, cur: u32) bool {
        return self.scoped_row_in(k, r, cur, false, r);
    }

    fn nla_attempt(self: &mut Self, tm: &Terms, st: &Stated) bool {
        if !self.nla_allowed || !self.has_products(tm) {
            return false;
        }
        self.nla_on = true;
        self.rows_of(tm, st, NONE, NONE);
        let upto = self.pf.facts.len() as u32;
        let (r, root) = self.bb(tm, false);
        self.nla_on = false;
        if r != L_CONFLICT {
            return false;
        }
        self.pf.trees.push(Tree { root: root, ha: NONE, hb: NONE, upto: upto });
        self.pf.end = X_LA;
        self.pf.p = (self.pf.trees.len() - 1) as u32;
        return true;
    }

    const fn pool_products(self: &Self, tm: &Terms) bool {
        for j in 0..self.lpool.len() {
            let x = tm.ref_at(self.lpool[j].atom);
            if x.op == T_MUL && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT {
                return true;
            }
        }
        return false;
    }

    const fn has_products(self: &Self, tm: &Terms) bool {
        for a in 0..self.lp.na {
            let x = tm.ref_at(self.lp.atom[a]);
            if x.op == T_MUL && tm.ref_at(x.a).op != T_INT && tm.ref_at(x.b).op != T_INT {
                return true;
            }
        }
        return false;
    }

    fn base_row(self: &Self, tm: &Terms, st: &Stated, r: RowRef, out: &mut Vector<LinTerm>, k: &mut Num) bool {
        if r.kind != RW_IN {
            return self.bound_row(tm, r, out, k);
        }
        out.clear();
        let x = st.rows[r.i as usize];
        for j in x.start..x.start + x.len {
            out.push(st.pool[j as usize]);
        }
        *k = x.k;
        return true;
    }

    // Integer Gaussian elimination over opposite-row equalities: eliminates unit-coefficient atoms and
    // records Chvatal-Gomory cuts so non-divisible gcds (`2y + 1 == 2z`) refute without branching.
    fn eliminate(self: &mut Self) {
        self.crows.clear_copy();
        self.cpool.clear_copy();
        self.erows.clear_copy();
        self.epool.clear_copy();
        let n = self.lrows.len();
        if n > ELIM_ROWS_MAX || n < 2 {
            return;
        }
        let lrp = self.lrows.as_slice();
        let lpp = self.lpool.as_slice();
        if unlikely(self.elim_rtag.len() < n) {
            self.elim_rtag.resize_default(n.max(128));
        }
        let rtag = self.elim_rtag.as_mut_slice();
        let mut pos_bloom: u64 = 0;
        let mut neg_bloom: u64 = 0;
        for i in 0..n {
            let x = lrp[i];
            if x.len != 0 {
                let t0 = lpp[x.start as usize];
                let a0 = t0.atom;
                let neg = t0.c.is_negative();
                let base = x.len << 16 | (a0 ^ a0 >> 16) & 0x7FFF;
                rtag[i] = base | pick(neg, 0x8000u32, 0u32);
                let bbit = 1u64 << ((base ^ base >> 16) & 63) as u64;
                if neg {
                    neg_bloom |= bbit;
                } else {
                    pos_bloom |= bbit;
                }
            } else {
                rtag[i] = 0xFFFFFFFFu32;
            }
        }
        let both_bloom = pos_bloom & neg_bloom;
        if both_bloom == 0 {
            return;
        }
        self.eliminate_work(n, both_bloom);
    }

    // Extracts opposing inequality pairs (`e <= 0` and `-e <= 0`) into equalities (`erows`) and performs
    // exact integer Gaussian elimination, recording derived equalities as `Fact`s in `self.pf` so
    // downstream Farkas proofs remain self-contained for TCB `kernel.spc` verification.
    @noinline
    fn eliminate_work(self: &mut Self, n: usize, both_bloom: u64) {
        // Phase 1: pair opposite-signed `lrows` sharing the same sorted linear signature into `erows`.
        let lrp = self.lrows.as_slice();
        let lpp = self.lpool.as_slice();
        let rtag = self.elim_rtag.as_mut_slice();
        for i in 0..n {
            if self.erows.len() >= ELIM_EQS_MAX {
                break;
            }
            let ti = rtag[i];
            if ti == 0xFFFFFFFFu32 {
                continue;
            }
            let base = ti & ~0x8000u32;
            if (both_bloom >> ((base ^ base >> 16) & 63) as u64 & 1u64) == 0 {
                continue;
            }
            let opp_ti = ti ^ 0x8000u32;
            let x = lrp[i];
            let x0 = lpp[x.start as usize].atom;
            let mut matched_j: usize = n;
            if i + 1 < n && rtag[i + 1] == opp_ti {
                let y = lrp[i + 1];
                if y.len == x.len && lpp[y.start as usize].atom == x0 && x.k.is_opposite(&y.k) {
                    let mut opp = true;
                    for q in 0..x.len {
                        let a = lpp[(x.start + q) as usize];
                        let b = lpp[(y.start + q) as usize];
                        if a.atom != b.atom || !a.c.is_opposite(&b.c) {
                            opp = false;
                            break;
                        }
                    }
                    if opp {
                        matched_j = i + 1;
                    }
                }
            }
            if matched_j == n {
                let rts = &rtag[0..n];
                let tv = Simd::<u32, 4>::splat(opp_ti);
                let mut j = i + 1;
                while j < n {
                    if n - j >= 4 {
                        let v = simd::load::<u32, 4>(rts, j);
                        if simd::reduce_min(v ^ tv) != 0 {
                            j += 4;
                            continue;
                        }
                    }
                    if rts[j] != opp_ti {
                        j += 1;
                        continue;
                    }
                    let y = lrp[j];
                    if y.len != x.len || lpp[y.start as usize].atom != x0 || !x.k.is_opposite(&y.k) {
                        j += 1;
                        continue;
                    }
                    let mut opp = true;
                    for q in 0..x.len {
                        let a = lpp[(x.start + q) as usize];
                        let b = lpp[(y.start + q) as usize];
                        if a.atom != b.atom || !a.c.is_opposite(&b.c) {
                            opp = false;
                            break;
                        }
                    }
                    if opp {
                        matched_j = j;
                        break;
                    }
                    j += 1;
                }
            }
            if matched_j < n {
                let y = lrp[matched_j];
                let start = self.epool.len() as u32;
                for q in x.start..x.start + x.len {
                    self.epool.push(lpp[q as usize]);
                }
                self.erows.push(ERow { k: x.k, start: start, len: x.len, pos: x.r, neg: y.r });
                rtag[matched_j] = 0xFFFFFFFFu32;
            }
        }
        // Phase 2: build 128-bit atom Bloom masks for each equality to skip disjoint row pairs quickly.
        let ne = self.erows.len();
        if ne < 2 {
            return;
        }
        if unlikely(self.elim_emask.len() < 32) {
            self.elim_emask.assign_fill(32, u64x2::splat(0u64));
        }
        let emask = self.elim_emask.as_mut_ptr();
        let eps = self.epool.as_slice();
        for ei in 0..ne {
            let ex = self.erows[ei];
            let mut m0: u64 = 0;
            let mut m1: u64 = 0;
            for q in ex.start..ex.start + ex.len {
                let h = (eps[q as usize].atom as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
                let bit = 1u64 << (h >> 58);
                let hi = h >> 57 & 1;
                m0 |= bit & hi.wrapping_sub(1);
                m1 |= bit & 0u64.wrapping_sub(hi);
            }
            unsafe emask[ei] = u64x2::from_array([m0, m1]);
        }
        // Phase 3: pivot on unit or minimum-magnitude integer coefficients to eliminate shared variables across `erows`.
        let upto = self.pf.facts.len() as u32;
        let mut changed: u32 = 0;
        for e in 0..ne {
            let ex = self.erows[e];
            let mut piv = NONE;
            let mut pc = Num::zero();
            for q in ex.start..ex.start + ex.len {
                let t = self.epool[q as usize];
                if t.c == Num::one() || t.c == wide(-1) {
                    piv = t.atom;
                    pc = t.c;
                    break;
                }
            }
            if piv == NONE {
                continue;
            }
            let ph = (piv as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
            let pbit = 1u64 << (ph >> 58);
            let phi = ph >> 57 & 1;
            let piv_mask = u64x2::from_array([pbit & phi.wrapping_sub(1), pbit & 0u64.wrapping_sub(phi)]);
            for f in 0..ne {
                if f == e || simd::reduce_or(unsafe emask[f] & piv_mask) == 0 {
                    continue;
                }
                let fx = self.erows[f];
                let mut c = Num::zero();
                for q in fx.start..fx.start + fx.len {
                    let qa = self.epool[q as usize].atom;
                    if qa >= piv {
                        if qa == piv {
                            c = self.epool[q as usize].c;
                        }
                        break;
                    }
                }
                if c.is_zero() || !self.spend(1) {
                    continue;
                }
                let mo = if pc.is_negative() {
                    ck(Num::zero().checked_sub(&c))
                } else {
                    Some(c)
                };
                if mo.is_none() || mag(mo.unwrap()).is_none() {
                    continue;
                }
                let m = mo.unwrap();
                let am = mag(m).unwrap();
                let (sp, sn) = if m.is_negative() {
                    (ex.pos, ex.neg)
                } else {
                    (ex.neg, ex.pos)
                };
                self.lin.clear_copy();
                let mut ok = true;
                for q in fx.start..fx.start + fx.len {
                    self.lin.push(self.epool[q as usize]);
                }
                for q in ex.start..ex.start + ex.len {
                    let t = self.epool[q as usize];
                    switch ck(t.c.checked_mul(&m)) {
                        Some(v) => self.lin.push(LinTerm { c: Num::zero() - v, atom: t.atom }),
                        None => {
                            ok = false;
                        },
                    }
                }
                let mut k = fx.k;
                switch ck(ex.k.checked_mul(&m)) {
                    Some(v) => {
                        switch ck(k.checked_sub(&v)) {
                            Some(d) => k = d,
                            None => {
                                ok = false;
                            },
                        }
                    },
                    None => {
                        ok = false;
                    },
                }
                let len0 = self.lin.len();
                let len = switch merge_terms(&mut self.lin, 0, len0) {
                    Some(v) if ok => v,
                    _ => {
                        self.lp.ovf_seen = true;
                        continue;
                    },
                };
                self.lin.truncate(len);
                let cp = self.add_cut(fx.pos, sp, am, upto);
                let cn = self.add_cut(fx.neg, sn, am, upto);
                if cp == NONE || cn == NONE {
                    return;
                }
                let mut has_unit = false;
                for q in 0..len {
                    let cr = self.lin[q].c.raw;
                    if cr == 2u64 || cr == 0xFFFFFFFFFFFFFFFEu64 {
                        has_unit = true;
                        break;
                    }
                }
                let g = if has_unit {
                    Num::one()
                } else {
                    switch coef_gcd(&self.lin, 0, len) {
                        Some(x) => x,
                        None => {
                            return;
                        },
                    }
                };
                let g_one = g == Num::one();
                if g.is_zero() || !g_one && !k.rem_euclid(&g).is_zero() {
                    self.push_cut_rows(cp, cn, k);
                    return;
                }
                if !g_one {
                    for q in 0..len {
                        let t = self.lin[q];
                        self.lin.set(q, LinTerm { c: t.c.div_euclid(&g), atom: t.atom });
                    }
                    k = k.div_euclid(&g);
                }
                let start = self.epool.len() as u32;
                let mut nm0: u64 = 0;
                let mut nm1: u64 = 0;
                let linp = self.lin.as_slice();
                for q in 0..len {
                    let h = (linp[q].atom as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
                    let bit = 1u64 << (h >> 58);
                    let hi = h >> 57 & 1;
                    nm0 |= bit & hi.wrapping_sub(1);
                    nm1 |= bit & 0u64.wrapping_sub(hi);
                }
                unsafe emask[f] = u64x2::from_array([nm0, nm1]);
                self.epool.extend_copy(&self.lin);
                self.erows.set(
                    f,
                    ERow {
                        k: k,
                        start: start,
                        len: len as u32,
                        pos: RowRef { i: cp, kind: RW_CUT },
                        neg: RowRef { i: cn, kind: RW_CUT },
                    },
                );
                changed |= 1u32 << f as u32;
            }
        }
        // Phase 4: append both inequality halves of each simplified equality back into `self.lrows`.
        for f in 0..ne {
            if (changed & 1u32 << f as u32) == 0 {
                continue;
            }
            let fx = self.erows[f];
            for d in 0..2 {
                self.lin.clear_copy();
                for q in fx.start..fx.start + fx.len {
                    let t = self.epool[q as usize];
                    self.lin.push(LinTerm { c: pick(d == 0, t.c, Num::zero() - t.c), atom: t.atom });
                }
                let start = self.cpool.len() as u32;
                self.cpool.extend_copy(&self.lin);
                self.crows.push(
                    LRow {
                        k: pick(d == 0, fx.k, Num::zero() - fx.k),
                        start: start,
                        len: fx.len,
                        r: pick(d == 0, fx.pos, fx.neg),
                    },
                );
            }
        }
    }

    fn add_cut(self: &mut Self, a: RowRef, b: RowRef, m: Num, upto: u32) u32 {
        if self.pf.cuts.len() >= FACTS_MAX {
            return NONE;
        }
        let ms = self.pf.mults.len() as u32;
        self.pf.mults.push(Mult { m: Num::one(), r: a });
        self.pf.mults.push(Mult { m: m, r: b });
        self.pf.cuts.push(Cut { ms: ms, mn: 2, upto: upto });
        return (self.pf.cuts.len() - 1) as u32;
    }

    fn push_cut_rows(self: &mut Self, cp: u32, cn: u32, k: Num) {
        let g = switch coef_gcd(&self.lin, 0, self.lin.len()) {
            Some(x) => x,
            None => {
                return;
            },
        };
        let one = Num::one();
        let gg = pick(g.is_zero(), one, g);
        for d in 0..2 {
            let start = self.cpool.len() as u32;
            for q in 0..self.lin.len() {
                let t = self.lin[q];
                let c = t.c.div_euclid(&gg);
                self.cpool.push(LinTerm { c: pick(d == 0, c, Num::zero() - c), atom: t.atom });
            }
            let kk = pick(d == 0, k, Num::zero() - k);
            let kc = Num::zero() - (Num::zero() - kk).div_euclid(&gg);
            self.crows.push(
                LRow {
                    k: kc,
                    start: start,
                    len: self.lin.len() as u32,
                    r: RowRef { i: pick(d == 0, cp, cn), kind: RW_CUT },
                },
            );
        }
    }

    fn push_lrow(self: &mut Self, k0: Num, r: RowRef) {
        let n0 = self.lin.len();
        let n = switch merge_terms(&mut self.lin, 0, n0) {
            Some(v) => v,
            None => {
                self.lp.ovf_seen = true;
                return;
            },
        };
        let g = switch coef_gcd(&self.lin, 0, n) {
            Some(x) => x,
            None => {
                return;
            },
        };
        let mut k = k0;
        if !g.is_zero() && g != Num::one() {
            for j in 0..n {
                let x = self.lin[j];
                self.lin.set(j, LinTerm { c: x.c.div_euclid(&g), atom: x.atom });
            }
            k = Num::zero() - (Num::zero() - k0).div_euclid(&g);
        }
        let start = self.lpool.len() as u32;
        for j in 0..n {
            self.lpool.push(self.lin[j]);
        }
        self.lrows.push(LRow { k: k, start: start, len: n as u32, r: r });
    }

    fn keep_linked(self: &mut Self, tm: &Terms) {
        let n = self.lrows.len();
        if n == 0 || self.lrows[n - 1].r.kind != RW_HYP {
            return;
        }
        if self.lrows[n - 1].len == 0 {
            if Num::zero() < self.lrows[n - 1].k {
                self.lrows.set(0, self.lrows[n - 1]);
                self.lrows.truncate(1);
            }
            return;
        }
        self.kuf.reset(0);
        self.kl_first.clear_copy();
        self.kl_first.reserve(n);
        for i in 0..n {
            let x = self.lrows[i];
            let mut f = NONE;
            for j in x.start..x.start + x.len {
                let a = self.lpool[j as usize].atom;
                let k = self.kuf.node(a);
                if f == NONE {
                    f = k;
                }
                self.kuf.join(f, k);
                let y = tm.ref_at(a);
                if y.op == T_MUL && tm.ref_at(y.a).op != T_INT && tm.ref_at(y.b).op != T_INT {
                    for o in [y.a, y.b] {
                        self.lin.clear_copy();
                        let mut c = Num::zero();
                        if !lin_form(tm, o, Num::one(), &mut c, &mut self.lin, &mut self.stack) {
                            return;
                        }
                        for q in 0..self.lin.len() {
                            let at = self.lin[q].atom;
                            let m = self.kuf.node(at);
                            self.kuf.join(f, m);
                        }
                    }
                }
            }
            self.kl_first.push(f);
        }
        let h = self.kuf.find(self.kl_first[n - 1]);
        let mut w: usize = 0;
        for i in 0..n {
            let fi = self.kl_first[i];
            if fi != NONE && self.kuf.find(fi) == h {
                self.lrows.set(w, self.lrows[i]);
                w += 1;
            }
        }
        self.lrows.truncate(w);
    }

    fn keep_small_rows(self: &mut Self, shift: usize) bool {
        let big = Num::one().shl(shift);
        let nbig = Num::zero() - big;
        let small = |x: Num| x < big && nbig < x;
        let mut w: usize = 0;
        for i in 0..self.lrows.len() {
            let x = self.lrows[i];
            let mut keep = small(x.k);
            for j in x.start..x.start + x.len {
                keep = keep && small(self.lpool[j as usize].c);
            }
            if keep {
                self.lrows.set(w, x);
                w += 1;
            }
        }
        let dropped = w < self.lrows.len();
        self.lrows.truncate(w);
        return dropped && w != 0;
    }

    // Branch-and-bound over `lrows` (warm-started when `from_warm` holds): tries root Gomory cuts on
    // fractional points, splits on fractional atoms, and linearizes violated products via `fix` at integer models.
    fn bb(self: &mut Self, tm: &Terms, from_warm: bool) (u8, u32) {
        let dr = self.lp.try_diff_i64(tm, &self.lrows, &self.lpool, &self.warm, from_warm);
        if dr == L_CONFLICT {
            if !self.spend(1) {
                return L_ABORT, NONE;
            }
            let root = self.new_node();
            if !self.leaf(root) {
                return L_ABORT, NONE;
            }
            return L_CONFLICT, root;
        }
        // Phase 1: check whether the `i64` difference-logic model already satisfies all nonlinear product terms.
        if dr == L_FEAS {
            let mut has_mul = false;
            for a in 0..self.lp.na {
                let tx = tm.ref_at(self.lp.atom[a]);
                if tx.op == T_MUL && tm.ref_at(tx.a).op != T_INT && tm.ref_at(tx.b).op != T_INT {
                    has_mul = true;
                    break;
                }
            }
            if !has_mul {
                if !self.spend(1) {
                    return L_ABORT, NONE;
                }
                for a in 0..self.lp.na {
                    self.warm.insert(self.lp.atom[a], self.lp.val[a].n);
                }
                return L_FEAS, NONE;
            }
        }
        // Phase 2: full rational Simplex + branch-and-bound DFS (Gomory cuts, fractional splits, product tangents).
        if !self.lp.load(tm, &self.lrows, &self.lpool, &self.warm, from_warm) {
            return L_ABORT, NONE;
        }
        self.frames.clear_copy();
        self.fixes.clear_copy();
        self.tangents = 0;
        let mut rounds: u32 = 0;
        let root = self.new_node();
        let mut cur = root;
        let mut made: usize = 1;
        for _it in 0..2 * NODES_MAX + 2 {
            if !self.spend(1) {
                return L_ABORT, NONE;
            }
            let cost = 1 + (self.lp.nr * self.lp.nv / PIVOT_CELLS) as u32;
            let room = (self.limit + 1 - self.steps.min(self.limit)) / cost + 1;
            let p0 = self.lp.pivots;
            let r = self.lp.check(room);
            let _ = self.spend((self.lp.pivots - p0).saturating_mul(cost));
            if r == L_ABORT {
                return L_ABORT, NONE;
            }
            if r == L_CONFLICT {
                if !self.leaf(cur) {
                    return L_ABORT, NONE;
                }
                let mut next = NONE;
                for _f in 0..NODES_MAX + 1 {
                    if self.frames.len() == 0 {
                        break;
                    }
                    let f = self.frames[self.frames.len() - 1];
                    self.restore(&f);
                    if f.right {
                        let _ = self.frames.pop();
                        continue;
                    }
                    let last = self.frames.len() - 1;
                    let mut g = f;
                    g.right = true;
                    self.frames.set(last, g);
                    let rt = self.new_node();
                    made += 1;
                    let mut nd = self.pf.nodes[f.node as usize];
                    nd.right = rt;
                    self.pf.nodes.set(f.node as usize, nd);
                    let v1 = nd.v + Num::one();
                    self.lp.bound(f.j as usize, false, v1, RowRef { i: f.node, kind: RW_SPLIT_HI });
                    next = rt;
                    break;
                }
                if next == NONE {
                    return L_CONFLICT, root;
                }
                cur = next;
                continue;
            }
            let mut j = NONE;
            let mut v = Num::zero();
            let na = self.lp.na;
            let two64_2 = Simd::<u64, 2>::splat(2);
            let mut a: usize = 0;
            while a + 4 <= na {
                let d01 = Simd::<u64, 2>::from_array([self.lp.val[a].d.raw, self.lp.val[a + 1].d.raw]);
                let d23 = Simd::<u64, 2>::from_array([self.lp.val[a + 2].d.raw, self.lp.val[a + 3].d.raw]);
                if simd::reduce_or(d01 ^ two64_2 | d23 ^ two64_2) == 0 {
                    a += 4;
                    continue;
                }
                break;
            }
            while a < na {
                let x = self.lp.val[a];
                if x.d != Num::one() {
                    j = a as u32;
                    v = x.n.div_euclid(&x.d);
                    break;
                }
                a += 1;
            }
            if j != NONE && self.frames.len() == 0 && rounds < GOMORY_ROUNDS {
                rounds += 1;
                if self.gomory() {
                    continue;
                }
            }
            if j == NONE && self.nla_on && self.tangent(tm, cur) {
                continue;
            }
            if j == NONE {
                let (fx, fj, fv) = self.fix(tm, cur);
                if fx == FX_NONE {
                    for a in 0..self.lp.na {
                        self.warm.insert(self.lp.atom[a], self.lp.val[a].n);
                    }
                    return L_FEAS, NONE;
                }
                if fx == FX_ROWS {
                    continue;
                }
                j = fj;
                v = fv;
            }
            if made + 2 > NODES_MAX {
                return L_ABORT, NONE;
            }
            self.frames.push(
                Frame {
                    lo: self.lp.lo[j as usize],
                    hi: self.lp.hi[j as usize],
                    lo_r: self.lp.lo_r[j as usize],
                    hi_r: self.lp.hi_r[j as usize],
                    node: cur,
                    j: j,
                    has_lo: self.lp.has_lo[j as usize],
                    has_hi: self.lp.has_hi[j as usize],
                    right: false,
                },
            );
            let lt = self.new_node();
            made += 1;
            self.pf.nodes.set(
                cur as usize,
                TreeNode { v: v, atom: self.lp.atom[j as usize], left: lt, right: NONE, ms: 0, mn: 0, kind: N_SPLIT },
            );
            self.lp.bound(j as usize, true, v, RowRef { i: cur, kind: RW_SPLIT_LO });
            cur = lt;
        }
        return L_ABORT, NONE;
    }

    // At an integer model violating `p == x * y`, splits an operand `y` to pin `y == c` and adds
    // scoped linear rows `p == c * x` (at most `FIXES_MAX` fixes per branch-and-bound search).
    fn fix(self: &mut Self, tm: &Terms, cur: u32) (u8, u32, Num) {
        for a in 0..self.lp.na {
            let p = self.lp.atom[a];
            let x = tm.ref_at(p);
            if x.op != T_MUL || tm.ref_at(x.a).op == T_INT || tm.ref_at(x.b).op == T_INT {
                continue;
            }
            let (xa, xb) = (x.a, x.b);
            let oa = self.lp_value(tm, xa);
            let ob = self.lp_value(tm, xb);
            let za = oa.is_some() && oa.unwrap().is_zero();
            let zb = ob.is_some() && ob.unwrap().is_zero();
            if (oa.is_none() || ob.is_none()) && !za && !zb {
                continue;
            }
            let vb = ob.unwrap_or(Num::zero());
            let m = if za || zb {
                Some(Num::zero())
            } else {
                ck(oa.unwrap().checked_mul(&vb))
            };
            if m.is_some() && m.unwrap() == self.lp.val[a].n {
                continue;
            }
            for side in 0..2u32 {
                let o = 1 - side;
                let y = pick(o == 1, x.b, x.a);
                if (za || zb) && !pick(o == 1, zb, za) {
                    continue;
                }
                let yj = switch self.lp.ix.get(&y) {
                    Some(v) => *v,
                    None => {
                        continue;
                    },
                };
                let c = self.lp.val[yj as usize].n;
                let mut known = false;
                for f in 0..self.fixes.len() {
                    known = known || self.fixes[f].j == yj && self.fixes[f].c == c;
                }
                if !known {
                    if self.fixes.len() >= FIXES_MAX {
                        continue;
                    }
                    self.fixes.push(Fix { j: yj, c: c });
                }
                let y0 = yj as usize;
                let at_hi = self.lp.has_hi[y0] && self.lp.hi[y0] == c;
                if !at_hi {
                    return FX_SPLIT, yj, c;
                }
                if !self.lp.has_lo[y0] || self.lp.lo[y0] != c {
                    return FX_SPLIT, yj, c - Num::one();
                }
                if self.fix_rows(tm, a, o, c, cur) {
                    return FX_ROWS, NONE, Num::zero();
                }
            }
        }
        return FX_NONE, NONE, Num::zero();
    }

    fn fix_rows(self: &mut Self, tm: &Terms, a: usize, o: u32, c: Num, cur: u32) bool {
        let p = self.lp.atom[a];
        let x = tm.ref_at(p);
        let other = pick(o == 1, x.a, x.b);
        self.lin.clear_copy();
        let mut k = Num::zero();
        if !lin_form(tm, p, Num::one(), &mut k, &mut self.lin, &mut self.stack) || !lin_form(
            tm,
            other,
            Num::zero() - c,
            &mut k,
            &mut self.lin,
            &mut self.stack,
        ) {
            return false;
        }
        let ri = p << 1 | o;
        return self.scoped_row_in(k, RowRef { i: ri, kind: RW_FIX_LE }, cur, true, RowRef { i: ri, kind: RW_FIX_GE });
    }

    fn keep_row(self: &mut Self, n: usize, k: Num, r: RowRef) {
        let start = self.lpool.len() as u32;
        for j in 0..n {
            self.lpool.push(self.lin[j]);
        }
        self.lrows.push(LRow { k: k, start: start, len: n as u32, r: r });
    }

    // Derives root Chvatal-Gomory cuts from fractional basic rows using only branch/bound/cut rows
    // (never split, product, or hypothesis rows) and scales fractional multipliers by their common denominator `l`.
    fn gomory(self: &mut Self) bool {
        let nr = self.lp.nr;
        let mut added: u32 = 0;
        for r in 0..nr {
            if added >= GOMORY_CUTS {
                break;
            }
            let b = self.lp.var_of[r] as usize;
            if self.lp.val[b].d != Num::one() && self.gomory_row(r) {
                added += 1;
            }
        }
        return added != 0;
    }

    fn gomory_row(self: &mut Self, r: usize) bool {
        let nv = self.lp.nv;
        let one = Num::one();
        let mut l = one;
        let ms = self.pf.mults.len();
        for j in 0..nv {
            if self.lp.row_of[j] != NONE {
                continue;
            }
            let a = self.lp.at(r, j);
            if a.n.is_zero() {
                continue;
            }
            let x = self.lp.val[j];
            let at_lo = self.lp.has_lo[j] && x.d == one && x.n == self.lp.lo[j];
            let at_hi = self.lp.has_hi[j] && x.d == one && x.n == self.lp.hi[j];
            let an = pick(at_lo || !at_hi, a.n, Num::zero() - a.n);
            let f = an.rem_euclid(&a.d);
            if f.is_zero() {
                continue;
            }
            let rr = pick(at_lo, self.lp.lo_r[j], self.lp.hi_r[j]);
            let global = rr.i != NONE && (rr.kind == RW_IN || rr.kind == RW_LO || rr.kind == RW_HI || rr.kind == RW_EQ_LE || rr.kind == RW_EQ_GE || rr.kind == RW_CUT);
            if !at_lo && !at_hi || !global || self.pf.cuts.len() >= FACTS_MAX {
                self.pf.mults.truncate(ms);
                return false;
            }
            let g = gcd(l, a.d);
            switch ck(l.div_euclid(&g).checked_mul(&a.d)) {
                Some(v) => l = v,
                None => {
                    self.pf.mults.truncate(ms);
                    return false;
                },
            }
            self.pf.mults.push(Mult { m: f, r: rr });
            self.gden.push(a.d);
        }
        let mn = self.pf.mults.len() - ms;
        let dens = self.gden.len() - mn;
        self.lin.clear_copy();
        let mut k = Num::zero();
        let mut ok = mn != 0;
        for q in 0..mn {
            if !ok {
                break;
            }
            let mut e = self.pf.mults[ms + q];
            let d = self.gden[dens + q];
            let scale = l.div_euclid(&d);
            let m = switch ck(e.m.checked_mul(&scale)) {
                Some(v) => v,
                None => {
                    ok = false;
                    continue;
                },
            };
            e.m = m;
            self.pf.mults.set(ms + q, e);
            ok = self.add_bound_row(e.r, m, &mut k);
        }
        self.gden.truncate(dens);
        if !ok {
            self.pf.mults.truncate(ms);
            return false;
        }
        let n = switch merge_terms(&mut self.lin, 0, self.lin.len()) {
            Some(v) => v,
            None => {
                self.pf.mults.truncate(ms);
                self.lp.ovf_seen = true;
                return false;
            },
        };
        self.lin.truncate(n);
        let g = switch coef_gcd(&self.lin, 0, n) {
            Some(v) => v,
            None => {
                self.pf.mults.truncate(ms);
                return false;
            },
        };
        if n == 0 || g.is_zero() {
            self.pf.mults.truncate(ms);
            return false;
        }
        let g_one = g == Num::one();
        if !g_one {
            for j in 0..n {
                let e = self.lin[j];
                self.lin.set(j, LinTerm { c: e.c.div_euclid(&g), atom: e.atom });
            }
        }
        let kc = if g_one {
            k
        } else {
            Num::zero() - (Num::zero() - k).div_euclid(&g)
        };
        let mut v = q_int(kc);
        for j in 0..n {
            let e = self.lin[j];
            let x = switch self.lp.ix.get(&e.atom) {
                Some(i) => self.lp.val[(*i) as usize],
                None => {
                    self.pf.mults.truncate(ms);
                    return false;
                },
            };
            v = q_add(v, q_mul(q_int(e.c), x, &mut self.lp.ovf), &mut self.lp.ovf);
        }
        if self.lp.ovf.hit || !q_lt(q_int(Num::zero()), v, &mut self.lp.ovf) {
            self.pf.mults.truncate(ms);
            return false;
        }
        let sj = self.lp.add_row(&self.lin, n);
        if sj == NONE {
            self.pf.mults.truncate(ms);
            return false;
        }
        self.pf.cuts.push(Cut { ms: ms as u32, mn: mn as u32, upto: self.pf.facts.len() as u32 });
        let ci = (self.pf.cuts.len() - 1) as u32;
        let rr = RowRef { i: ci, kind: RW_CUT };
        self.keep_row(n, kc, rr);
        self.lp.bound(sj as usize, true, Num::zero() - kc, rr);
        return true;
    }

    fn add_bound_row(self: &mut Self, rr: RowRef, m: Num, k: &mut Num) bool {
        let mut rk = Num::zero();
        if rr.kind == RW_LO || rr.kind == RW_HI {
            let j = switch self.lp.ix.get(&rr.i) {
                Some(v) => (*v) as usize,
                None => {
                    return false;
                },
            };
            let ec = if rr.kind == RW_LO {
                rk = self.lp.lo[j];
                wide(-1)
            } else {
                rk = Num::zero() - self.lp.hi[j];
                Num::one()
            };
            switch ck(ec.checked_mul(&m)) {
                Some(c) => self.lin.push(LinTerm { c: c, atom: rr.i }),
                None => {
                    return false;
                },
            }
        } else {
            let mut found = false;
            for q in 0..self.lrows.len() {
                let x = self.lrows[q];
                if x.r.i == rr.i && x.r.kind == rr.kind {
                    for t in x.start..x.start + x.len {
                        let e = self.lpool[t as usize];
                        switch ck(e.c.checked_mul(&m)) {
                            Some(c) => self.lin.push(LinTerm { c: c, atom: e.atom }),
                            None => {
                                return false;
                            },
                        }
                    }
                    rk = x.k;
                    found = true;
                    break;
                }
            }
            if !found {
                return false;
            }
        }
        return switch ck(rk.checked_mul(&m)) {
            Some(v) => {
                switch ck(k.checked_add(&v)) {
                    Some(s) => {
                        *k = s;
                        true
                    },
                    None => false,
                }
            },
            None => false,
        };
    }

    fn lp_value(self: &mut Self, tm: &Terms, t: u32) Option<Num> {
        switch self.lp.ix.get(&t) {
            Some(v) => {
                return Some(self.lp.val[(*v) as usize].n);
            },
            None => {},
        }
        let mut lin = replace(&mut self.lin, Vector::<LinTerm>::new());
        lin.clear_copy();
        let mut k = Num::zero();
        let ok = lin_form(tm, t, Num::one(), &mut k, &mut lin, &mut self.stack);
        let res = if ok {
            self.eval_lin_model(&lin, k, false)
        } else {
            Option::<Num>::None
        };
        self.lin = lin;
        return res;
    }

    fn new_node(self: &mut Self) u32 {
        self.pf.nodes.push(TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: 0, mn: 0, kind: N_LEAF });
        return (self.pf.nodes.len() - 1) as u32;
    }

    const fn restore(self: &mut Self, f: &Frame) {
        let j = f.j as usize;
        self.lp.lo.set(j, f.lo);
        self.lp.hi.set(j, f.hi);
        self.lp.lo_r.set(j, f.lo_r);
        self.lp.hi_r.set(j, f.hi_r);
        self.lp.has_lo.set(j, f.has_lo);
        self.lp.has_hi.set(j, f.has_hi);
    }

    fn leaf(self: &mut Self, n: u32) bool {
        let one = Num::one();
        let mut l = one;
        for j in 0..self.lp.expl.len() {
            let d = self.lp.expl[j].q.d;
            if d == one || d == l {
                continue;
            }
            let g = gcd(l, d);
            let q = if g == one {
                l
            } else {
                l.div_euclid(&g)
            };
            switch ck(q.checked_mul(&d)) {
                Some(v) => l = v,
                None => {
                    return false;
                },
            }
        }
        let ms = self.pf.mults.len() as u32;
        for j in 0..self.lp.expl.len() {
            let e = self.lp.expl[j];
            if l == e.q.d {
                self.pf.mults.push(Mult { m: e.q.n, r: e.r });
                continue;
            }
            let scale = if e.q.d == one {
                l
            } else {
                l.div_euclid(&e.q.d)
            };
            switch ck(e.q.n.checked_mul(&scale)) {
                Some(m) => self.pf.mults.push(Mult { m: m, r: e.r }),
                None => {
                    return false;
                },
            }
        }
        let mn = self.pf.mults.len() as u32 - ms;
        self.pf.nodes.set(
            n as usize,
            TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: ms, mn: mn, kind: N_LEAF },
        );
        return true;
    }

    fn keep_model(self: &mut Self) {
        self.model.clear_copy();
        self.mval.clear_copy();
        for j in 0..self.lp.na {
            self.model.push(self.lp.atom[j]);
            self.mval.push(self.lp.val[j].n);
        }
    }
}
