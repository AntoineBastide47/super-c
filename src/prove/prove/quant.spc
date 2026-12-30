// Quantifier matching and E-matching instantiation (`quant_stated`, `instantiate`, `triggers`),
// model-based instantiation, OR-factoring, and quantified goal framing.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;

extend Prover {
    pub(module) fn quant_stated(self: &mut Self, pc: &Vector<u32>, goal: u32) bool {
        return self.quant_stated_ex(pc, goal, false);
    }

    pub(module) fn quant_stated_fast(self: &mut Self, pc: &Vector<u32>, goal: u32) bool {
        return self.quant_stated_ex(pc, goal, true);
    }

    // Proves a universally quantified goal (`forall k in [lo, hi). P(k)`) directly from stated
    // quantified hypotheses in `pc` by matching identical or subsuming index ranges (`near`, `pf_near`,
    // `ext_cand`) and checking `H(k) |- G(k)` on a fresh Skolem index `k`.
    fn quant_stated_ex(self: &mut Self, pc: &Vector<u32>, goal: u32, fast_only: bool) bool {
        let gx = self.tm.at(goal);
        if gx.op == T_AND {
            return self.quant_stated_ex(pc, gx.a, fast_only) && self.quant_stated_ex(pc, gx.b, fast_only);
        }
        let cg = switch self.qof.get(&goal) {
            Some(c) => *c,
            None => {
                return false;
            },
        };
        let mut parts = self.take_u32();
        for j in 0..pc.len() {
            self.conjuncts(pc[j], &mut parts, 0);
        }
        let n_base_parts = parts.len();
        let mut exp_lo: usize = 0;
        for _lvl in 0..2 {
            let exp_hi = parts.len();
            if exp_lo >= exp_hi {
                break;
            }
            for j in exp_lo..exp_hi {
                let p = parts[j];
                if self.tflag(p, TF_INV_TERM) {
                    let db = self.def_body(p);
                    if db != NONE {
                        self.conjuncts(db, &mut parts, 0);
                    }
                }
            }
            exp_lo = exp_hi;
        }
        let mut near = self.take_u32();
        let mut nearq = self.take_u32();
        let mut pf_near = self.take_u32();
        let mut other_q = self.take_u32();
        let mut ext_cand = self.take_u32();
        let mut hit = false;
        let g_lo = self.qclo[cg as usize].lo;
        let g_hi = self.qclo[cg as usize].hi;
        let g_w = self.qclo[cg as usize].w;
        let g_sg = self.qclo[cg as usize].sg;
        let g_flags = (unsafe &*self.qclo[cg as usize].cb).quants[self.qclo[cg as usize].qi as usize].flags;
        let g_univ = (g_flags & ir::QF_EXISTS) == 0;
        // Phase 1: scan `pc` conjuncts for exact quantifier hits, range-covering candidates, and extensional candidates.
        let g_inc = g_flags & ir::QF_INCLUSIVE;
        for jr in 0..parts.len() {
            let j = parts.len() - 1 - jr;
            if parts[j] == goal {
                hit = true;
                break;
            }
            if let Some(ch_p) = self.qof.get(&parts[j]) {
                let ch = *ch_p;
                if self.quant_same(cg, ch) {
                    hit = true;
                    break;
                }
                if g_univ {
                    let cb = &self.qclo[ch as usize];
                    let qb_flags = (unsafe &*cb.cb).quants[cb.qi as usize].flags;
                    if (qb_flags & ir::QF_EXISTS) == 0 && cb.w == g_w && cb.sg == g_sg && (qb_flags & ir::QF_INCLUSIVE) == g_inc {
                        let is_base = j < n_base_parts;
                        if cb.lo == g_lo && cb.hi == g_hi {
                            if !fast_only && is_base && near.len() < QIMP_MAX {
                                near.push(ch);
                                nearq.push(parts[j]);
                            }
                            if pf_near.len() < 16 {
                                pf_near.push(ch);
                            }
                        } else {
                            if !fast_only && is_base && cb.lo == g_lo && cb.hi != g_hi && g_inc == 0 {
                                ext_cand.push(ch);
                            }
                            if other_q.len() < 32 {
                                other_q.push(ch);
                            }
                        }
                    }
                }
            }
        }
        self.put_u32(parts);
        if hit {
            self.put_u32(ext_cand);
            self.put_u32(other_q);
            self.put_u32(pf_near);
            self.put_u32(nearq);
            self.put_u32(near);
            return true;
        }
        let (w, sg) = (g_w, g_sg);
        let mut pc1 = self.take_u32();
        if ext_cand.len() != 0 {
            let one = self.tm.int(Num::one(), w, sg);
            let mut ext_checked: usize = 0;
            for j in 0..ext_cand.len() {
                let ch = ext_cand[j];
                let hs = self.qclo[ch as usize].hi;
                let top = self.tm.arith(T_ADD, hs, one, w, sg);
                let eq = self.tm.cmp(T_EQ, g_hi, top);
                if (g_hi == top || self.bool_stated(pc, eq, 0)) && self.quant_top(cg, ch) {
                    let f = self.instance(goal, cg, hs);
                    let e = *self.qinst_e.get(&(goal as u64 << 32 | hs as u64)).unwrap();
                    pc1.clear_copy();
                    pc1.extend_copy(pc);
                    pc1.push(f);
                    if self.holds_within(&pc1, self.tm.or(self.tm.cmp(T_LT, hs, g_lo), e), QIMP_STEPS) {
                        self.put_u32(pc1);
                        self.put_u32(ext_cand);
                        self.put_u32(other_q);
                        self.put_u32(pf_near);
                        self.put_u32(nearq);
                        self.put_u32(near);
                        return true;
                    }
                    ext_checked += 1;
                    if ext_checked >= QIMP_MAX {
                        break;
                    }
                }
            }
        }
        // Phase 2: filter range-covering candidates via fast `PathFacts` (`self.pf`) before full solver checks.
        self.put_u32(ext_cand);
        if (pf_near.len() != 0 || other_q.len() != 0) && self.steps + self.sv.steps < self.budget {
            self.pf.sync(&self.tm, pc);
            if self.pf.unsat {
                self.put_u32(pc1);
                self.put_u32(other_q);
                self.put_u32(pf_near);
                self.put_u32(nearq);
                self.put_u32(near);
                return true;
            }
            for j in 0..other_q.len() {
                if pf_near.len() >= 16 {
                    break;
                }
                let ch = other_q[j];
                let cb_lo = self.qclo[ch as usize].lo;
                let cb_hi = self.qclo[ch as usize].hi;
                if (cb_lo == g_lo || self.pf.entails_eq(&self.tm, cb_lo, g_lo, 0)) && (cb_hi == g_hi || self.pf.entails_eq(
                    &self.tm,
                    cb_hi,
                    g_hi,
                    0,
                )) {
                    pf_near.push(ch);
                }
            }
        }
        self.put_u32(other_q);
        if pf_near.len() == 0 && near.len() == 0 {
            self.put_u32(pc1);
            self.put_u32(pf_near);
            self.put_u32(nearq);
            self.put_u32(near);
            return false;
        }
        let k = self.tm.var(w, sg);
        let mut pr = self.take_u32();
        pr.push(self.quant_range(cg, k));
        let eg = self.body_at(cg, k, &pr);
        let pr0 = pr[0];
        let mut m0 = false;
        let mut m1 = false;
        if pf_near.len() != 0 {
            if self.pf.entails(&self.tm, eg) {
                self.put_u32(pr);
                self.put_u32(pc1);
                self.put_u32(pf_near);
                self.put_u32(nearq);
                self.put_u32(near);
                return true;
            }
            for j in 0..pf_near.len() {
                let eh = self.body_at(pf_near[j], k, &pr);
                if self.pf_body_implies(eh, eg) {
                    self.put_u32(pr);
                    self.put_u32(pc1);
                    self.put_u32(pf_near);
                    self.put_u32(nearq);
                    self.put_u32(near);
                    return true;
                }
                if j == 0 && near.len() >= 1 && pf_near[0] == near[0] {
                    m0 = self.body_shares_call(eh, eg);
                } else if j == 1 && near.len() >= 2 && pf_near[1] == near[1] {
                    m1 = self.body_shares_call(eh, eg);
                }
            }
        }
        self.put_u32(pr);
        self.put_u32(pf_near);
        if near.len() == 0 {
            self.put_u32(pc1);
            self.put_u32(nearq);
            self.put_u32(near);
            return false;
        }
        if near.len() == 2 && !m0 && m1 {
            let t_n = near[0];
            near.set(0, near[1]);
            near.set(1, t_n);
            let t_q = nearq[0];
            nearq.set(0, nearq[1]);
            nearq.set(1, t_q);
        }
        // Phase 3: Skolemize the goal at fresh `k` and check entailment from matched hypothesis instances.
        let mut found = false;
        for pass in 0..2 {
            if found {
                break;
            }
            for j in 0..near.len() {
                let eh = self.instance(nearq[j], near[j], k);
                pc1.clear_copy();
                pc1.extend_copy(pc);
                pc1.push(pr0);
                pc1.push(eh);
                let ni = replace(&mut self.no_inst, pass == 0);
                let ok = self.holds_within(&pc1, eg, pick(pass == 0, QIMP_FIRST, QIMP_STEPS));
                self.no_inst = ni;
                if ok {
                    found = true;
                    break;
                }
            }
        }
        self.put_u32(pc1);
        self.put_u32(nearq);
        self.put_u32(near);
        return found;
    }

    const fn quant_shape(self: &Self, a: u32, b: u32) bool {
        let (ca, cb) = (&self.qclo[a as usize], &self.qclo[b as usize]);
        let qa = *ca.quant();
        let qb = *cb.quant();
        return ca.lo == cb.lo && ca.hi == cb.hi && ca.w == cb.w && ca.sg == cb.sg && (qa.flags & ir::QF_EXISTS) == 0 && (qb.flags & ir::QF_EXISTS) == 0 && (qa.flags & ir::QF_INCLUSIVE) == (qb.flags & ir::QF_INCLUSIVE);
    }

    fn quant_top(self: &mut Self, a: u32, b: u32) bool {
        let (ca, cb) = (&self.qclo[a as usize], &self.qclo[b as usize]);
        let qa = *ca.quant();
        let qb = *cb.quant();
        if ca.lo != cb.lo || ca.hi == cb.hi || ca.w != cb.w || ca.sg != cb.sg || ((qa.flags | qb.flags) & (ir::QF_EXISTS | ir::QF_INCLUSIVE)) != 0 {
            return false;
        }
        let (w, sg) = (ca.w, ca.sg);
        let k = self.tm.var(w, sg);
        let none = Vector::<u32>::new();
        return self.body_at(a, k, &none) == self.body_at(b, k, &none);
    }

    pub(module) fn body_at(self: &mut Self, ci: u32, k: u32, pc: &Vector<u32>) u32 {
        let q = replace(&mut self.quiet, true);
        let e = self.quant_body(ci, k, pc);
        self.quiet = q;
        return e;
    }

    pub(module) fn claims_cover(self: &mut Self, a: u32, b: u32) bool {
        let key = a as u64 << 32 | b as u64;
        if let Some(v) = self.qcover.get(&key) {
            return *v;
        }
        let mut ok = self.quant_same(a, b);
        if !ok && self.quant_shape(a, b) {
            let (w, sg) = (self.qclo[a as usize].w, self.qclo[a as usize].sg);
            let k = self.tm.var(w, sg);
            let mut pr = Vector::<u32>::new();
            pr.push(self.quant_range(a, k));
            let ea = self.body_at(a, k, &pr);
            let eb = self.body_at(b, k, &pr);
            let mut ca = Vector::<u32>::new();
            let mut cb = Vector::<u32>::new();
            let ov0 = replace(&mut self.ov, self.qclo[a as usize].ov);
            self.claims_at(ea, 0, &mut ca);
            self.ov = self.qclo[b as usize].ov;
            self.claims_at(eb, 0, &mut cb);
            self.ov = ov0;
            ok = cb.len() != 0;
            let mut need = self.tm.boolean(true);
            let mut j: usize = 0;
            while ok && j < cb.len() {
                let (pb, kb) = (*self.held_p.get(&cb[j]).unwrap() >> 32, *self.held_k.get(&cb[j]).unwrap());
                let mut found = false;
                let mut i: usize = 0;
                while !found && i < ca.len() {
                    found = *self.held_p.get(&ca[i]).unwrap() >> 32 == pb && *self.held_k.get(&ca[i]).unwrap() == kb;
                    if found {
                        let g = self.tm.or(self.tm.not(cb[j + 1]), ca[i + 1]);
                        need = self.tm.and(need, g);
                    }
                    i += 3;
                }
                ok = found;
                j += 3;
            }
            if ok && !self.tm.is_true(need) {
                let mut hyps = pr.clone();
                hyps.push(ea);
                hyps.push(eb);
                self.add_defs(need, &mut hyps);
                ok = self.capped_at(&hyps, need, COVER_STEPS);
            }
        }
        self.qcover.insert(key, ok);
        return ok;
    }

    pub(module) fn quant_same(self: &mut Self, a: u32, b: u32) bool {
        let key = a as u64 << 32 | b as u64;
        if let Some(v) = self.qsame.get(&key) {
            return *v;
        }
        let mut same = false;
        if self.quant_shape(a, b) {
            let (w, sg) = (self.qclo[a as usize].w, self.qclo[a as usize].sg);
            let k = self.tm.var(w, sg);
            let mut pc1 = Vector::<u32>::new();
            pc1.push(self.quant_range(a, k));
            let ea = self.body_at(a, k, &pc1);
            let eb = self.body_at(b, k, &pc1);
            same = ea == eb;
        }
        self.qsame.insert(key, same);
        return same;
    }

    // Extracts the cone of hypotheses in `hyps` that share variable/atom leaves with `goal`,
    // iteratively pulling in relevant disjunctive cases (`cases == true`) when one disjunct is refuted.
    pub(module) fn near_atoms_into(self: &Self, goal: u32, hyps: &Vector<u32>, cases: bool, out: &mut Vector<u32>) {
        // Phase 1: mark every leaf atom reachable from `goal`.
        let nt = self.tm.ts.len();
        let w1 = unsafe &mut *self.tw1.get();
        w1.begin_one(nt, goal);
        let mut left = (LIN_MAX * 16) as usize;
        let mut has_var = false;
        for _k in 0..LIN_MAX * 16 {
            let cur = w1.step(&mut left);
            if cur == NONE {
                break;
            }
            if self.tm.ref_at(cur).op == T_VAR {
                has_var = true;
            } else {
                w1.push_ops(&self.tm, cur);
            }
        }
        if !has_var {
            return;
        }
        let w2 = unsafe &mut *self.tw2.get();
        let ps = unsafe &mut *self.ps.get();
        ps.na_ors.clear_copy();
        ps.na_stack.clear_copy();
        let out_now = ps.hyps_begin(nt);
        for j in 0..out.len() {
            ps.hyps_add(out[j], out_now);
        }
        // Phase 2: split `hyps` into directly-matching conjuncts and deferred `T_OR` disjunctions.
        for j in 0..hyps.len() {
            ps.na_stack.push(hyps[j]);
            for _s in 0..LIN_MAX * 16 {
                if ps.na_stack.len() == 0 {
                    break;
                }
                let t = ps.na_stack.pop().unwrap();
                let x = self.tm.ref_at(t);
                if x.op == T_AND {
                    ps.na_stack.push(x.b);
                    ps.na_stack.push(x.a);
                    continue;
                }
                if x.op == T_CALL && x.w == W_BOOL {
                    let d = match_def(&self.def_of, &self.defs, t);
                    if d != NONE {
                        let body = self.def_body_of(d, t);
                        if body != NONE {
                            ps.na_stack.push(body);
                        }
                    }
                    continue;
                }
                let y = if x.op == T_NOT {
                    self.tm.ref_at(x.a)
                } else {
                    x
                };
                let int_eq = y.op == T_EQ && x.op != T_NOT && (exact_w(self.tm.ref_at(y.a).w) || self.member_of(y.a) && self.member_of(
                    y.b,
                ));
                if y.op != T_LT && y.op != T_LE && !int_eq && (!cases || x.op != T_OR) || ps.hyps_has(t, out_now) {
                    continue;
                }
                w2.begin_one(nt, t);
                let mut l2 = (LIN_MAX * 16) as usize;
                let mut hit = false;
                for _m in 0..LIN_MAX * 16 {
                    let cur = w2.step(&mut l2);
                    if cur == NONE {
                        break;
                    }
                    if self.tm.ref_at(cur).op == T_VAR {
                        if w1.has(cur) {
                            hit = true;
                            break;
                        }
                    } else {
                        w2.push_ops(&self.tm, cur);
                    }
                }
                if hit {
                    if x.op == T_OR {
                        ps.na_ors.push(t);
                    } else {
                        ps.hyps_add(t, out_now);
                        out.push(t);
                    }
                }
            }
            ps.na_stack.clear_copy();
        }
        // Phase 3: retain `T_OR` clauses whose atoms overlap the goal cone or simplify against stated unit literals.
        if ps.na_ors.len() == 0 {
            return;
        }
        if ps.na_lits_stamp.len() < nt {
            vec_grow_zero_u16(&mut ps.na_lits_stamp, nt);
            vec_grow_zero_u32(&mut ps.na_lits_val, nt);
        }
        ps.na_lits_now = ps.na_lits_now.wrapping_add(1);
        if unlikely(ps.na_lits_now == 0) {
            zero_vec(&mut ps.na_lits_stamp);
            ps.na_lits_now = 1;
        }
        let lnow = ps.na_lits_now;
        for j in 0..hyps.len() {
            ps.na_stack.push(hyps[j]);
            for _s in 0..LIN_MAX * 16 {
                if ps.na_stack.len() == 0 {
                    break;
                }
                let t = ps.na_stack.pop().unwrap();
                let x = self.tm.at(t);
                if x.op == T_AND {
                    ps.na_stack.push(x.b);
                    ps.na_stack.push(x.a);
                } else if x.op == T_NOT {
                    let ai = x.a as usize;
                    if ai < ps.na_lits_stamp.len() {
                        ps.na_lits_stamp.set(ai, lnow);
                        ps.na_lits_val.set(ai, t);
                    }
                } else if x.op != T_OR {
                    let ti = t as usize;
                    if ti < ps.na_lits_stamp.len() {
                        ps.na_lits_stamp.set(ti, lnow);
                        ps.na_lits_val.set(ti, t);
                    }
                }
            }
            ps.na_stack.clear_copy();
        }
        for j in 0..ps.na_ors.len() {
            let mut decided = false;
            ps.na_stack.push(ps.na_ors[j]);
            for _s in 0..LIN_MAX * 16 {
                if ps.na_stack.len() == 0 {
                    break;
                }
                let t = ps.na_stack.pop().unwrap();
                let x = self.tm.at(t);
                if x.op == T_OR || x.op == T_AND {
                    ps.na_stack.push(x.b);
                    ps.na_stack.push(x.a);
                } else if x.op == T_NOT {
                    ps.na_stack.push(x.a);
                } else {
                    let ti = t as usize;
                    if ti < ps.na_lits_stamp.len() && ps.na_lits_stamp[ti] == lnow {
                        decided = true;
                        let l = ps.na_lits_val[ti];
                        if !ps.hyps_has(l, out_now) {
                            ps.hyps_add(l, out_now);
                            out.push(l);
                        }
                    }
                }
            }
            ps.na_stack.clear_copy();
            if decided {
                out.push(ps.na_ors[j]);
            }
        }
    }

    pub(module) fn ptr_pairs_into(self: &mut Self, pc: &Vector<u32>, t: u32, out: &mut Vector<u32>) {
        let mut ats = self.take_u32();
        let mut adrs = self.take_u32();
        let w = self.tw1.get_mut();
        w.begin_one(self.tm.ts.len(), t);
        let (k17, k18) = (u64_val(skey_mix(17, 0)), u64_val(skey_mix(18, 0)));
        let mut next = pc.len();
        let mut left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            let u = w.step(&mut left);
            if u == NONE {
                if left == 0 || next == 0 || ats.len() == 0 {
                    break;
                }
                next -= 1;
                w.stack.push(pc[next]);
                continue;
            }
            let x = self.tm.at(u);
            if x.op == T_CALL && x.b == 1 && self.tm.num(&x) == k17 && next == pc.len() {
                let ax = self.tm.at(self.tm.args[x.a as usize]);
                if ax.op != T_CALL || ax.b != 1 || self.tm.num(&ax) != k18 {
                    ats.push(u);
                }
            } else if x.op == T_CALL && x.b == 1 && self.tm.num(&x) == k18 {
                adrs.push(u);
            }
            w.push_ops(&self.tm, u);
        }
        for i in 0..ats.len() {
            let a = self.tm.args[self.tm.at(ats[i]).a as usize];
            for j in 0..adrs.len() {
                let q = self.tm.args[self.tm.at(adrs[j]).a as usize];
                if out.len() >= 2 * PTR_PAIRS || q == ats[i] || a == adrs[j] || self.tm.at(a).w != self.tm.at(adrs[j]).w {
                    continue;
                }
                out.push(self.tm.cmp(T_EQ, a, adrs[j]));
                out.push(self.tm.cmp(T_EQ, ats[i], q));
            }
        }
        self.put_u32(adrs);
        self.put_u32(ats);
    }

    fn has_any_var(self: &Self, t: u32) bool {
        let w = unsafe &mut *self.tw2.get();
        w.begin_one(self.tm.ts.len(), t);
        let mut left = (LIN_MAX * 16) as usize;
        for _k in 0..LIN_MAX * 16 {
            let cur = w.step(&mut left);
            if cur == NONE {
                break;
            }
            if self.tm.ref_at(cur).op == T_VAR {
                return true;
            }
            w.push_ops(&self.tm, cur);
        }
        return false;
    }

    pub(module) fn cone_into(self: &Self, goal: u32, hyps: &Vector<u32>, out: &mut Vector<u32>) {
        let nt = self.tm.ts.len();
        let w = unsafe &mut *self.tw1.get();
        let ps = unsafe &mut *self.ps.get();
        if ps.cone_vstamp.len() < nt {
            vec_grow_zero_u16(&mut ps.cone_vstamp, nt);
            ps.cone_voff.resize_default(nt);
        }
        if ps.cone_vnow == 0 {
            ps.cone_vnow = 1;
        }
        let vnow = ps.cone_vnow;
        ps.cone_pool.clear_copy();
        ps.cone_end.clear_copy();
        let nh = hyps.len();
        for k in 0..nh + 1 {
            let root = if k == 0 {
                goal
            } else {
                hyps[k - 1]
            };
            let ri = root as usize;
            if self.tm.ref_at(root).op == T_VAR {
                ps.cone_pool.push(root);
            } else if ps.cone_vstamp[ri] == vnow {
                let off = ps.cone_voff[ri] as usize;
                let vs = ps.cone_vbuf.as_slice();
                let cnt = vs[off] as usize;
                for vi in 0..cnt {
                    ps.cone_pool.push(vs[off + 1 + vi]);
                }
            } else if ps.cone_vbuf.len() < 131072 {
                let start_off = ps.cone_vbuf.len();
                ps.cone_vbuf.push(0);
                w.begin_one(nt, root);
                let mut left = (LIN_MAX * 16) as usize;
                let mut cnt: usize = 0;
                for _m in 0..LIN_MAX * 16 {
                    let cur = w.step(&mut left);
                    if cur == NONE {
                        break;
                    }
                    if self.tm.ref_at(cur).op == T_VAR {
                        ps.cone_pool.push(cur);
                        if cnt < 64 {
                            ps.cone_vbuf.push(cur);
                        }
                        cnt += 1;
                    } else {
                        w.push_ops(&self.tm, cur);
                    }
                }
                if cnt <= 64 {
                    ps.cone_vbuf.set(start_off, cnt as u32);
                    ps.cone_vstamp[ri] = vnow;
                    ps.cone_voff[ri] = start_off as u32;
                } else {
                    ps.cone_vbuf.truncate_copy(start_off);
                }
            } else {
                w.begin_one(nt, root);
                let mut left = (LIN_MAX * 16) as usize;
                for _m in 0..LIN_MAX * 16 {
                    let cur = w.step(&mut left);
                    if cur == NONE {
                        break;
                    }
                    if self.tm.ref_at(cur).op == T_VAR {
                        ps.cone_pool.push(cur);
                    } else {
                        w.push_ops(&self.tm, cur);
                    }
                }
            }
            ps.cone_end.push(ps.cone_pool.len() as u32);
        }
        if ps.cone_stamp.len() < nt {
            ps.cone_stamp.resize_default(nt);
        }
        ps.cone_now = ps.cone_now.wrapping_add(1);
        if ps.cone_now == 0 {
            zero_vec(&mut ps.cone_stamp);
            ps.cone_now = 1;
        }
        let now = ps.cone_now;
        for j in 0..ps.cone_end[0] as usize {
            ps.cone_stamp.set(ps.cone_pool[j] as usize, now);
        }
        vec_simd_fill_bool(&mut ps.cone_keep, nh, false);
        for _round in 0..nh + 1 {
            let mut changed = false;
            for k in 0..nh {
                if ps.cone_keep[k] {
                    continue;
                }
                let s = ps.cone_end[k] as usize;
                let e = ps.cone_end[k + 1] as usize;
                let mut hit = false;
                for j in s..e {
                    if ps.cone_stamp[ps.cone_pool[j] as usize] == now {
                        hit = true;
                        break;
                    }
                }
                if hit {
                    ps.cone_keep.set(k, true);
                    changed = true;
                    for j in s..e {
                        ps.cone_stamp.set(ps.cone_pool[j] as usize, now);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for k in 0..nh {
            if ps.cone_keep[k] {
                out.push(hyps[k]);
            }
        }
    }

    // Bounded ground quantifier instantiation (at most `QUANT_ROUNDS` rounds, `QUANT_TERMS` per
    // round): triggers and witnesses in `QI_TRIG`, ground ints in `QI_WIDE`, model terms in `QI_MODEL`.
    pub(module) fn instantiate(self: &mut Self, goal: u32, hyps: &mut Vector<u32>, mode: u8) bool {
        if self.no_inst || self.facts_only || self.qof.len() == 0 && self.qvalue.len() == 0 && self.exact.len() == 0 && !(self.seq_inst && self.seqeqs.len() != 0) {
            return false;
        }
        let wide = mode != QI_TRIG;
        let old_el = replace(&mut self.eager_lazy, true);
        defer {
            self.eager_lazy = old_el;
        }
        let mut mv = replace(&mut self.s_mv, Map::<u32, Num>::new());
        // Phase 1: in `QI_MODEL` mode, harvest the counterexample model assignments from `self.sv`.
        mv.clear();
        if mode == QI_MODEL {
            for j in 0..self.sv.model.len() {
                mv.insert(self.sv.model[j], self.sv.mval[j]);
            }
        }
        let mut added = false;
        let ps = unsafe &mut *self.ps.get();
        ps.inst_dnow = ps.inst_dnow.wrapping_add(1);
        if ps.inst_dnow == 0 {
            zero_vec(&mut ps.inst_done);
            ps.inst_dnow = 1;
        }
        let dnow = ps.inst_dnow;
        let mut extra = self.take_u32();
        let mut ints = self.take_u32();
        let mut reach = self.take_u32();
        let mut stack = self.take_u64();
        let mut qs = self.take_u32();
        let mut sfacts = self.take_u32();
        let mut cands = self.take_u32();
        let mut idle = self.take_u32();
        let mut vals = replace(&mut self.s_inst_vals, Vector::<Num>::new());
        vals.clear_copy();
        // Phase 2: up to `QUANT_ROUNDS` instantiation rounds: collect active triggers/ground terms,
        // match `qof`/`qvalue`/`seqeqs` closures, and append newly instantiated ground formulas to `hyps`.
        let mut ihnow: u16 = 0;
        for _r in 0..QUANT_ROUNDS {
            let nt = self.tm.ts.len();
            if ps.inst_done.len() < nt {
                ps.inst_done.resize_default(nt);
            }
            if ps.inst_stamp.len() < nt {
                ps.inst_stamp.resize_default(nt);
                ps.inst_pol.resize_default(nt);
            }
            ps.inst_now = ps.inst_now.wrapping_add(1);
            if ps.inst_now == 0 {
                zero_vec(&mut ps.inst_stamp);
                ps.inst_now = 1;
            }
            let inow = ps.inst_now;
            let has_q = self.qof.len() != 0;
            let need_reach = has_q || self.seq_inst && self.seqeqs.len() != 0;
            if has_q {
                self.fill_sure_atoms(goal, hyps);
                idle.clear_copy();
                self.idle_witnesses_into(&mut idle);
            } else {
                idle.clear_copy();
            }
            let has_qv = self.qvalue.len() != 0;
            let has_ex = self.exact.len() != 0;
            let has_qex = has_qv || has_ex;
            let stp = ps.inst_stamp.as_mut_ptr();
            let polp = ps.inst_pol.as_mut_ptr();
            let tsp = self.tm.ts.as_ptr();
            let argp = self.tm.args.as_ptr();
            let tflen = self.term_flags.len();
            let tfp = self.term_flags.as_ptr();
            ints.clear_copy();
            reach.clear_copy();
            stack.clear_copy();
            for k in 0..hyps.len() + 1 {
                let root = if k == 0 {
                    goal
                } else {
                    hyps[hyps.len() - k]
                };
                stack.push(root as u64 << 2 | pick(k == 0, 2u64, 1u64));
                for _s in 0..LIN_MAX * 16 {
                    if stack.len() == 0 {
                        break;
                    }
                    let e = stack.pop().unwrap();
                    let t = (e >> 2) as u32;
                    let p = (e & 3) as u8;
                    let ti = t as usize;
                    // Safety: all pushed term IDs and pooled arg ranges are `< tm.ts.len()` / `< tm.args.len()`.
                    let was_seen = unsafe stp[ti] == inow;
                    let old = if was_seen {
                        unsafe polp[ti]
                    } else {
                        0u8
                    };
                    if p != 0 {
                        if (old | p) == old && was_seen {
                            continue;
                        }
                        unsafe polp[ti] = old | p;
                    } else if was_seen {
                        continue;
                    } else {
                        unsafe polp[ti] = 0u8;
                    }
                    let first = !was_seen;
                    if first {
                        unsafe stp[ti] = inow;
                        if need_reach {
                            reach.push(t);
                        }
                    }
                    let x = unsafe &tsp[ti];
                    if first && wide && has_q && x.w != W_BOOL && x.w != 0 && ints.len() < QUANT_TERMS * 8 {
                        ints.push(t);
                    }
                    let tf = if ti < tflen {
                        unsafe tfp[ti]
                    } else {
                        0u32
                    };
                    if has_qex && (tf & TF_DEFINED) != 0 && (p != 0 || first) {
                        let qv = if has_qv {
                            if let Some(v) = self.qvalue.get(&t) {
                                *v
                            } else {
                                if has_ex {
                                    if let Some(ev) = self.exact.get(&t) {
                                        pick(self.tm.is_bool(*ev), *ev, NONE)
                                    } else {
                                        NONE
                                    }
                                } else {
                                    NONE
                                }
                            }
                        } else if let Some(ev) = self.exact.get(&t) {
                            pick(self.tm.is_bool(*ev), *ev, NONE)
                        } else {
                            NONE
                        };
                        if qv != NONE {
                            if let Some(i) = self.def_of.get(&t) {
                                stack.push(qv as u64 << 2 | p as u64);
                                let d = self.defs[(*i) as usize];
                                let in_hyps = if ihnow != 0 {
                                    ps.inst_hyps_has(d, ihnow)
                                } else {
                                    simd_contains_u32(hyps.as_slice(), d)
                                };
                                if !in_hyps && !simd_contains_u32(&extra, d) {
                                    extra.push(d);
                                }
                            }
                        }
                    }
                    let sk = (tf & TF_QDEF) != 0;
                    if sk && has_q && self.idle_witness(t) {
                        continue;
                    }
                    let xop = x.op;
                    let xa = x.a;
                    let xb = x.b;
                    if pooled(xop) {
                        for j in xa..xa + xb {
                            let o = unsafe argp[j as usize];
                            stack.push(o as u64 << 2);
                        }
                    } else if xop != T_INT && xop != T_BOOL && xop != T_VAR && xop != T_MREF && xop != T_PREF {
                        let cp0 = if sk || p == 0 {
                            0u8
                        } else if xop == T_NOT {
                            3 - p
                        } else if xop == T_AND || xop == T_OR {
                            p
                        } else if (xop == T_EQ || xop == T_NE) && unsafe tsp[xa as usize].w == W_BOOL {
                            3
                        } else {
                            0
                        };
                        stack.push(xa as u64 << 2 | cp0 as u64);
                        if !unary_op(xop) {
                            let cp1 = if sk || p == 0 {
                                0u8
                            } else if xop == T_AND || xop == T_OR {
                                p
                            } else if (xop == T_EQ || xop == T_NE) && unsafe tsp[xb as usize].w == W_BOOL {
                                3
                            } else {
                                0
                            };
                            stack.push(xb as u64 << 2 | cp1 as u64);
                        }
                    }
                }
                stack.clear_copy();
            }
            let mut seqadd = false;
            sfacts.clear();
            let nseq = pick(self.seq_inst, self.seqeqs.len() / 3, 0);
            if nseq != 0 {
                let mut seq_r = self.take_u32();
                let mut seq_r_ready = false;
                for q in 0..nseq {
                    let (e, x, y) = (self.seqeqs[3 * q], self.seqeqs[3 * q + 1], self.seqeqs[3 * q + 2]);
                    let ei = e as usize;
                    let stated = ei < nt && ps.inst_stamp[ei] == inow && (ps.inst_pol[ei] & 1) != 0;
                    if !stated {
                        continue;
                    }
                    if !seq_r_ready {
                        seq_r_ready = true;
                        let rlen = reach.len();
                        for r in 0..rlen {
                            let t = reach[r];
                            let op = self.tm.ref_at(t).op;
                            if op == T_SEL || op == T_CALL {
                                seq_r.push(t);
                            }
                        }
                    }
                    let xa = self.view_arr(x);
                    let ya = self.view_arr(y);
                    let srlen = seq_r.len();
                    let srp = seq_r.as_ptr();
                    for r in 0..srlen {
                        let t = unsafe srp[r];
                        let tx = self.tm.at(t);
                        if tx.op == T_SEL {
                            if tx.a != NONE && (tx.a == xa || tx.a == ya) {
                                let kx = self.tm.at(tx.b);
                                let i = pick(kx.op == T_CAST, kx.a, tx.b);
                                let ax = self.seq_at(x, i, tx.w, tx.sg);
                                let ay = self.seq_at(y, i, tx.w, tx.sg);
                                let eq = self.tm.cmp(T_EQ, ax, ay);
                                let f = self.imp(e, eq);
                                let in_hyps = if ihnow != 0 {
                                    ps.inst_hyps_has(f, ihnow)
                                } else {
                                    simd_contains_u32(hyps.as_slice(), f)
                                };
                                if !self.tm.is_true(f) && !in_hyps && !simd_contains_u32(&sfacts, f) {
                                    sfacts.push(f);
                                    seqadd = true;
                                }
                            }
                            continue;
                        }
                        let tk = self.sq_of(t);
                        if tk != SQ_AT && tk != SQ_DHAS && tk != SQ_DGET {
                            continue;
                        }
                        let sq = self.tm.args[tx.a as usize];
                        if sq != x && sq != y {
                            continue;
                        }
                        let i = self.tm.args[(tx.a + 1) as usize];
                        let kk = if let Some(v) = self.dictk.get(&e) {
                            *v
                        } else {
                            TYPE_NONE as u64
                        };
                        let (km, kt) = ((kk >> 32) as ModuleId, (kk & 0xFFFFFFFFu64) as TypeId);
                        let (ax, ay) = if tk == SQ_DHAS {
                            (self.dict_has(km, kt, x, i), self.dict_has(km, kt, y, i))
                        } else if tk == SQ_DGET {
                            (self.dict_get(km, kt, x, i, tx.w, tx.sg), self.dict_get(km, kt, y, i, tx.w, tx.sg))
                        } else {
                            (self.seq_at(x, i, tx.w, tx.sg), self.seq_at(y, i, tx.w, tx.sg))
                        };
                        let eq = self.tm.cmp(T_EQ, ax, ay);
                        let f = self.imp(e, eq);
                        let in_hyps = if ihnow != 0 {
                            ps.inst_hyps_has(f, ihnow)
                        } else {
                            simd_contains_u32(hyps.as_slice(), f)
                        };
                        if !self.tm.is_true(f) && !in_hyps && !simd_contains_u32(&sfacts, f) {
                            sfacts.push(f);
                            seqadd = true;
                        }
                    }
                }
                self.put_u32(seq_r);
            }
            if seqadd {
                let t0 = self.tm.boolean(true);
                let mut nd = self.take_u32();
                nd.extend_copy(&sfacts);
                self.add_defs_of(t0, &mut nd, DEFS_ALL);
                for j in 0..nd.len() {
                    let dj = nd[j];
                    let in_hyps = if ihnow != 0 {
                        ps.inst_hyps_has(dj, ihnow)
                    } else {
                        simd_contains_u32(hyps.as_slice(), dj)
                    };
                    if !in_hyps && !simd_contains_u32(&extra, dj) {
                        extra.push(dj);
                    }
                }
                self.put_u32(nd);
            }
            for j in 0..extra.len() {
                let ej = extra[j];
                hyps.push(ej);
                if ihnow != 0 {
                    ps.inst_hyps_add(ej, ihnow);
                }
                added = true;
            }
            extra.clear_copy();
            qs.clear_copy();
            for (t, _v) in self.qof.iter() {
                let ti = (*t) as usize;
                if ti < nt && ps.inst_stamp[ti] == inow && ps.inst_pol[ti] != 0 && ps.inst_done[ti] != dnow {
                    qs.push(*t);
                }
            }
            qs.sort();
            if qs.len() == 0 {
                if seqadd {
                    continue;
                }
                self.put_u32(extra);
                self.put_u32(ints);
                self.put_u32(reach);
                self.put_u64(stack);
                self.put_u32(qs);
                self.put_u32(sfacts);
                self.put_u32(cands);
                self.put_u32(idle);
                vals.clear_copy();
                self.s_inst_vals = vals;
                mv.clear();
                self.s_mv = mv;
                return added;
            }
            let mut op_off: [u32; 65] = [0; 65];
            let mut reach_by_op = self.take_u32();
            if !wide && qs.len() != 0 && reach.len() != 0 {
                let rlen = reach.len();
                let rp = reach.as_ptr();
                for x in 0..rlen {
                    let op = (self.tm.ref_at(unsafe rp[x]).op & 63) as usize;
                    op_off[op + 1] += 1;
                }
                let mut acc: u32 = 0;
                for oi in 0..65usize {
                    acc += op_off[oi];
                    op_off[oi] = acc;
                }
                let mut op_cur: [u32; 64] = [0; 64];
                for oi in 0..64usize {
                    op_cur[oi] = op_off[oi];
                }
                vec_prep_u32(&mut reach_by_op, rlen);
                let rop = reach_by_op.as_mut_ptr();
                for x in 0..rlen {
                    let rx = unsafe rp[x];
                    let op = (self.tm.ref_at(rx).op & 63) as usize;
                    let dst = op_cur[op] as usize;
                    op_cur[op] = (dst + 1) as u32;
                    unsafe rop[dst] = rx;
                }
            }
            if ihnow == 0 && hyps.len() > 24 {
                ihnow = ps.inst_hyps_begin(self.tm.ts.len());
                for j in 0..hyps.len() {
                    ps.inst_hyps_add(hyps[j], ihnow);
                }
            }
            let mut min_idle = NONE;
            for j in 0..idle.len() {
                if idle[j] < min_idle {
                    min_idle = idle[j];
                }
            }
            for j in 0..qs.len() {
                let q = qs[j];
                let ci = *self.qof.get(&q).unwrap();
                let c = &self.qclo[ci as usize];
                let (w, sg, own) = (c.w, c.sg, c.k);
                let ex = (c.quant().flags & ir::QF_EXISTS) != 0;
                let p = ps.inst_pol[q as usize];
                if (p & pick(ex, 2u8, 1u8)) == 0 {
                    continue;
                }
                ps.inst_done.set(q as usize, dnow);
                cands.clear_copy();
                if wide {
                    if mode != QI_MODEL || ints.len() > QUANT_TERMS {
                        cands.extend_copy(&ints);
                    }
                } else {
                    let ntrig = self.qclo[ci as usize].trig.len();
                    let rlen = reach.len();
                    let rp = reach.as_ptr();
                    let rop = reach_by_op.as_ptr();
                    let t_args = self.tm.args.as_ptr();
                    for g in 0..ntrig {
                        let tg = self.qclo[ci as usize].trig[g];
                        let tgx = self.tm.ref_at(tg);
                        let tgop = tgx.op;
                        let tgw = tgx.w;
                        let tgsg = tgx.sg;
                        if tg == own {
                            for x in 0..rlen {
                                let t = unsafe rp[x];
                                if t != own && !simd_contains_u32(&cands, t) {
                                    cands.push(t);
                                }
                            }
                        } else {
                            let s0 = op_off[(tgop & 63) as usize] as usize;
                            let s1 = op_off[(tgop & 63) as usize + 1] as usize;
                            if s0 == s1 {
                                continue;
                            }
                            let tgb = tgx.b;
                            let tg_pooled = pooled(tgop);
                            let tgkix = tgx.k_ix;
                            let tg_num = *self.tm.num_ref(tgx);
                            let tg_has_base = tgop == T_CALL && self.key_base.contains_key(&tg_num.limb(0));
                            if !tg_has_base && tg_pooled && tgb == 2 {
                                let ga0 = unsafe t_args[tgx.a as usize];
                                let ga1 = unsafe t_args[(tgx.a + 1) as usize];
                                if ga1 == own && ga0 < own {
                                    for x in s0..s1 {
                                        let rx = unsafe rop[x];
                                        if rx == tg {
                                            continue;
                                        }
                                        let ux = self.tm.ref_at(rx);
                                        if ux.b != 2 || ux.w != tgw || ux.sg != tgsg {
                                            continue;
                                        }
                                        if unsafe t_args[ux.a as usize] != ga0 {
                                            continue;
                                        }
                                        if ux.k_ix != tgkix && *self.tm.num_ref(ux) != tg_num {
                                            continue;
                                        }
                                        let t = unsafe t_args[(ux.a + 1) as usize];
                                        if !simd_contains_u32(&cands, t) {
                                            cands.push(t);
                                        }
                                    }
                                    continue;
                                }
                                if ga0 == own && ga1 < own {
                                    for x in s0..s1 {
                                        let rx = unsafe rop[x];
                                        if rx == tg {
                                            continue;
                                        }
                                        let ux = self.tm.ref_at(rx);
                                        if ux.b != 2 || ux.w != tgw || ux.sg != tgsg {
                                            continue;
                                        }
                                        if unsafe t_args[(ux.a + 1) as usize] != ga1 {
                                            continue;
                                        }
                                        if ux.k_ix != tgkix && *self.tm.num_ref(ux) != tg_num {
                                            continue;
                                        }
                                        let t = unsafe t_args[ux.a as usize];
                                        if !simd_contains_u32(&cands, t) {
                                            cands.push(t);
                                        }
                                    }
                                    continue;
                                }
                            } else if !tg_has_base && tg_pooled && tgb == 1 && unsafe t_args[tgx.a as usize] == own {
                                for x in s0..s1 {
                                    let rx = unsafe rop[x];
                                    if rx == tg {
                                        continue;
                                    }
                                    let ux = self.tm.ref_at(rx);
                                    if ux.b != 1 || ux.w != tgw || ux.sg != tgsg {
                                        continue;
                                    }
                                    if ux.k_ix != tgkix && *self.tm.num_ref(ux) != tg_num {
                                        continue;
                                    }
                                    let t = unsafe t_args[ux.a as usize];
                                    if !simd_contains_u32(&cands, t) {
                                        cands.push(t);
                                    }
                                }
                                continue;
                            }
                            for x in s0..s1 {
                                let rx = unsafe rop[x];
                                if rx == tg {
                                    continue;
                                }
                                let ux = self.tm.ref_at(rx);
                                if ux.w != tgw || ux.sg != tgsg {
                                    continue;
                                }
                                if tg_pooled && ux.b != tgb {
                                    continue;
                                }
                                if !tg_has_base && ux.k_ix != tgkix && *self.tm.num_ref(ux) != tg_num {
                                    continue;
                                }
                                let t = self.matched(tg, own, rx);
                                if t != NONE && !simd_contains_u32(&cands, t) {
                                    cands.push(t);
                                }
                            }
                        }
                    }
                }
                let mut n: usize = 0;
                vals.clear_copy();
                let lo_v: Option<Num> = if mode == QI_MODEL {
                    self.model_value(&mv, self.qclo[ci as usize].lo)
                } else {
                    None
                };
                let hi_v: Option<Num> = if mode == QI_MODEL {
                    self.model_value(&mv, self.qclo[ci as usize].hi)
                } else {
                    None
                };
                let incl = (self.qclo[ci as usize].quant().flags & ir::QF_INCLUSIVE) != 0;
                for x in 0..cands.len() {
                    let mut t = cands[x];
                    if mode == QI_MODEL {
                        let v = switch self.model_value(&mv, t) {
                            Some(v) => v,
                            None => {
                                continue;
                            },
                        };
                        let below = lo_v.is_some() && v < lo_v.unwrap();
                        let above = hi_v.is_some() && (hi_v.unwrap() < v || !incl && hi_v.unwrap() == v);
                        if below || above || vals.contains(&v) {
                            continue;
                        }
                        vals.push(v);
                    }
                    let tt = self.tm.at(t);
                    if tt.op == T_INT && (tt.w != w || tt.sg != sg) && w > W_BOOL {
                        let (lo, hi) = Terms::range(w, sg);
                        if !exact_w(w) && (self.tm.num(&tt) < lo || hi < self.tm.num(&tt)) || w == W_NAT && self.tm.num(
                            &tt,
                        ).is_negative() {
                            continue;
                        }
                        t = self.tm.int(self.tm.num(&tt), w, sg);
                    }
                    if tt.op != T_INT && exact_w(tt.w) && !exact_w(w) && w > W_BOOL {
                        let (base, c) = self.tm.off_split(t, tt.w, tt.sg);
                        if base != t && base != NONE && self.tm.at(base).w == w && self.tm.at(base).sg == sg {
                            let neg = c.is_negative();
                            let k = self.tm.int(pick(neg, Num::zero() - c, c), w, sg);
                            t = self.tm.arith(pick(neg, T_SUB, T_ADD), base, k, w, sg);
                        }
                    }
                    let tt2 = self.tm.at(t);
                    let other = tt2.w != w || tt2.sg != sg;
                    if other && (!exact_w(w) || tt2.w <= W_BOOL) || t == own || n >= QUANT_TERMS {
                        continue;
                    }
                    if t >= min_idle {
                        let mut at_idle = false;
                        for j in 0..idle.len() {
                            if self.mentions(t, idle[j]) {
                                at_idle = true;
                                break;
                            }
                        }
                        if at_idle {
                            continue;
                        }
                    }
                    n += 1;
                    let mut f = self.instance(q, ci, t);
                    if other && w != W_INT {
                        let fits = self.tm.in_type(t, w, sg);
                        f = self.imp(fits, f);
                    }
                    if !self.tm.is_true(f) {
                        let in_hyps = if ihnow != 0 {
                            ps.inst_hyps_has(f, ihnow)
                        } else {
                            simd_contains_u32(hyps.as_slice(), f)
                        };
                        if !in_hyps {
                            hyps.push(f);
                            if ihnow != 0 {
                                ps.inst_hyps_add(f, ihnow);
                            }
                            let h0 = hyps.len();
                            self.ueq_into(f, hyps);
                            if ihnow != 0 {
                                for hi in h0..hyps.len() {
                                    ps.inst_hyps_add(hyps[hi], ihnow);
                                }
                            }
                            added = true;
                        }
                    }
                }
                if !self.spend() {
                    self.put_u32(reach_by_op);
                    self.put_u32(extra);
                    self.put_u32(ints);
                    self.put_u32(reach);
                    self.put_u64(stack);
                    self.put_u32(qs);
                    self.put_u32(sfacts);
                    self.put_u32(cands);
                    self.put_u32(idle);
                    vals.clear_copy();
                    self.s_inst_vals = vals;
                    mv.clear();
                    self.s_mv = mv;
                    return added;
                }
            }
            self.put_u32(reach_by_op);
        }
        self.put_u32(extra);
        self.put_u32(ints);
        self.put_u32(reach);
        self.put_u64(stack);
        self.put_u32(qs);
        self.put_u32(sfacts);
        self.put_u32(cands);
        self.put_u32(idle);
        vals.clear_copy();
        self.s_inst_vals = vals;
        mv.clear();
        self.s_mv = mv;
        return added;
    }

    fn fill_sure_atoms(self: &Self, goal: u32, hyps: &Vector<u32>) {
        let nt = self.tm.ts.len();
        let ps = unsafe &mut *self.ps.get();
        if ps.sure_stamp.len() < nt {
            ps.sure_stamp.resize_default(nt);
            ps.sure_val.resize_default(nt);
        }
        ps.sure_now = ps.sure_now.wrapping_add(1);
        if ps.sure_now == 0 {
            zero_vec(&mut ps.sure_stamp);
            ps.sure_now = 1;
        }
        let now = ps.sure_now;
        ps.sure_list.clear_copy();
        ps.sure_stack.clear_copy();
        ps.sure_stack.push(goal as u64 << 1);
        for j in 0..hyps.len() {
            ps.sure_stack.push(hyps[j] as u64 << 1 | 1);
        }
        for _s in 0..LIN_MAX * 16 {
            if ps.sure_stack.len() == 0 {
                break;
            }
            let e = ps.sure_stack.pop().unwrap();
            let (t, v) = ((e >> 1) as u32, (e & 1) != 0);
            let ti = t as usize;
            if ps.sure_stamp[ti] == now {
                continue;
            }
            ps.sure_stamp.set(ti, now);
            ps.sure_val.set(ti, pick(v, 1u8, 2u8));
            ps.sure_list.push(t);
            let qv = if let Some(q) = self.qvalue.get(&t) {
                *q
            } else if let Some(q) = self.exact.get(&t) {
                pick(self.tm.is_bool(*q), *q, NONE)
            } else {
                NONE
            };
            if qv != NONE {
                ps.sure_stack.push(qv as u64 << 1 | v as u64);
            }
            let x = self.tm.ref_at(t);
            if x.op == T_NOT {
                ps.sure_stack.push(x.a as u64 << 1 | pick(v, 0u64, 1u64));
            } else if x.op == pick(v, T_AND, T_OR) {
                ps.sure_stack.push(x.a as u64 << 1 | v as u64);
                ps.sure_stack.push(x.b as u64 << 1 | v as u64);
            }
        }
    }

    fn idle_witnesses_into(self: &Self, out: &mut Vector<u32>) {
        let ps = self.ps.get_ref();
        for j in 0..ps.sure_list.len() {
            let q = ps.sure_list[j];
            if let Some(ci) = self.qof.get(&q) {
                let c = &self.qclo[(*ci) as usize];
                let ex = (c.quant().flags & ir::QF_EXISTS) != 0;
                if ps.sure_val[q as usize] == pick(ex, 2u8, 1u8) && c.k != NONE {
                    out.push(c.k);
                }
            }
        }
    }

    fn idle_witness(self: &Self, f: u32) bool {
        let x = self.tm.ref_at(f);
        if x.op != T_OR {
            return false;
        }
        let ps = self.ps.get_ref();
        let now = ps.sure_now;
        for q in [x.a, x.b] {
            let y = self.tm.ref_at(q);
            let (atom, want) = if y.op == T_NOT {
                (y.a, 2u8)
            } else {
                (q, 1u8)
            };
            if self.qof.contains_key(&atom) {
                let ai = atom as usize;
                return ai < ps.sure_stamp.len() && ps.sure_stamp[ai] == now && ps.sure_val[ai] == want;
            }
        }
        return false;
    }

    pub(module) fn model_instances(self: &mut Self, goal: u32, pc0: &Vector<u32>) bool {
        let mut inst = self.take_u32();
        inst.extend_copy(pc0);
        self.add_defs(goal, &mut inst);
        let mut ok = false;
        for _r in 0..MODEL_ROUNDS {
            if self.sv.model.len() == 0 || !self.instantiate(goal, &mut inst, QI_MODEL) {
                break;
            }
            if self.sv.implies(&self.tm, &inst, goal, false) {
                ok = true;
                break;
            }
        }
        self.put_u32(inst);
        return ok;
    }

    fn model_value(self: &Self, mv: &Map<u32, Num>, t: u32) Option<Num> {
        if mv.len() == 0 {
            return None;
        }
        if let Some(v) = mv.get(&t) {
            return Some(*v);
        }
        let lin = unsafe &mut *self.s_lin.get();
        let stack = unsafe &mut *self.s_lin_st.get();
        lin.clear_copy();
        let mut k = Num::zero();
        if !self.tm.is_int(t) || !lin_form(&self.tm, t, Num::one(), &mut k, lin, stack) {
            return None;
        }
        let mut s = k;
        for j in 0..lin.len() {
            let v = switch mv.get(&lin[j].atom) {
                Some(x) => *x,
                None => {
                    return None;
                },
            };
            switch ck(lin[j].c.checked_mul(&v)) {
                Some(m) => {
                    switch ck(s.checked_add(&m)) {
                        Some(r) => s = r,
                        None => {
                            return None;
                        },
                    }
                },
                None => {
                    return None;
                },
            }
        }
        return Some(s);
    }

    pub(module) fn matched(self: &Self, g: u32, k: u32, u: u32) u32 {
        if g == u {
            return NONE;
        }
        let mut t = NONE;
        let mut work: u32 = 0;
        return pick(self.match_at(g, k, u, &mut t, &mut work), t, NONE);
    }

    fn match_at(self: &Self, g: u32, k: u32, u: u32, t: &mut u32, work: &mut u32) bool {
        if g == k {
            if *t != NONE && *t != u {
                return false;
            }
            *t = u;
            return true;
        }
        *work += 1;
        if *work > MATCH_WORK {
            return false;
        }
        let gx = self.tm.ref_at(g);
        let op = gx.op;
        let leaf = op == T_INT || op == T_BOOL || op == T_VAR || op == T_MREF || op == T_PREF;
        if g == u {
            if g < k || leaf || !self.mentions(g, k) {
                return true;
            }
        } else if leaf {
            return false;
        }
        let ux = self.tm.ref_at(u);
        if op != ux.op || gx.w != ux.w || gx.sg != ux.sg {
            return false;
        }
        if gx.k_ix != ux.k_ix && *self.tm.num_ref(gx) != *self.tm.num_ref(ux) {
            if !self.same_base(*gx, *ux) || !self.mentions(g, k) {
                return false;
            }
        }
        if pooled(op) {
            if gx.b != ux.b {
                return false;
            }
            for j in 0..gx.b {
                if !self.match_at(self.tm.args[(gx.a + j) as usize], k, self.tm.args[(ux.a + j) as usize], t, work) {
                    return false;
                }
            }
            return true;
        }
        if !self.match_at(gx.a, k, ux.a, t, work) {
            return false;
        }
        if !unary_op(op) && !self.match_at(gx.b, k, ux.b, t, work) {
            return false;
        }
        return true;
    }

    fn same_base(self: &Self, gx: Term, ux: Term) bool {
        if gx.op != T_CALL {
            return false;
        }
        let gb = self.key_base.get(&self.tm.k0(&gx));
        let ub = self.key_base.get(&self.tm.k0(&ux));
        return gb.is_some() && ub.is_some() && *gb.unwrap() == *ub.unwrap();
    }

    pub(module) fn mentions(self: &Self, t: u32, k: u32) bool {
        if t == k {
            return true;
        }
        if t < k {
            return false;
        }
        let tx = self.tm.ref_at(t);
        if tx.op == T_INT || tx.op == T_BOOL || tx.op == T_VAR || tx.op == T_MREF || tx.op == T_PREF {
            return false;
        }
        let w = unsafe &mut *self.tw2.get();
        w.begin_one(self.tm.ts.len(), t);
        let mut left = MATCH_WORK as usize;
        for _s in 0..MATCH_WORK {
            let u = w.step(&mut left);
            if u == NONE {
                return w.stack.len() != 0;
            }
            if u == k {
                return true;
            }
            if u < k {
                continue;
            }
            w.push_ops(&self.tm, u);
        }
        return w.stack.len() != 0;
    }

    pub(module) fn instance(self: &mut Self, q: u32, ci: u32, t: u32) u32 {
        let key = q as u64 << 32 | t as u64;
        let f = self.instance_x(q, ci, t, key);
        if !self.asm_src.contains_key(&ci) {
            return f;
        }
        let r = self.inst_taken(q, ci, t, key);
        return self.tm.and(f, r);
    }

    fn inst_taken(self: &mut Self, q: u32, ci: u32, t: u32, key: u64) u32 {
        let tr = self.tm.boolean(true);
        let nv = self.ov_kind.len();
        let mut d = tr;
        let mut from: usize = 0;
        if let Some(x) = self.qrem_done.get(&key) {
            d = (*x >> 32) as u32;
            from = (*x & 0xFFFFFFFFu64) as usize;
        }
        if from >= nv {
            return d;
        }
        let vs = *self.asm_src.get(&ci).unwrap();
        let (v, src) = ((vs >> 32) as u32, (vs & 0xFFFFFFFFu64) as u32);
        let ex = (self.qclo[ci as usize].quant().flags & ir::QF_EXISTS) != 0;
        let mut cs2 = self.take_u32();
        for j in 0..self.asm_ci.len() {
            let c2 = self.asm_ci[j];
            let vs2 = *self.asm_src.get(&c2).unwrap();
            let (v2, s2) = ((vs2 >> 32) as u32, (vs2 & 0xFFFFFFFFu64) as u32);
            if c2 != ci && v2 == v && !(s2 != src && ((s2 & SRC_REF) != 0 && (src & SRC_REF) != 0 || ((s2 | src) & SRC_MEM) != 0)) {
                cs2.push(c2);
            }
        }
        let mut tab = self.take_u32();
        if let Some(x) = self.src_tab.get(&v) {
            tab.extend_copy(x);
        }
        if !ex && (cs2.len() != 0 || tab.len() != 0) {
            let e = *self.qinst_e.get(&key).unwrap();
            let ov0 = replace(&mut self.ov, v);
            let mut cs = self.take_u32();
            self.claims_at(e, 0, &mut cs);
            self.ov = ov0;
            let at = self.tm.and(q, self.quant_range(ci, t));
            for w in from..nv {
                if self.ov_kind[w] != OV_REMOVE || self.ov_psn[w] == NONE {
                    continue;
                }
                let st = self.ov_pst[w] as usize;
                let mut j = st;
                while j < st + self.ov_psn[w] as usize {
                    let (x, gx) = (self.ov_ps[j], self.ov_ps[j + 1]);
                    j += 2;
                    let cx = switch self.atom_ci.get(&x) {
                        Some(c) => *c,
                        None => NONE,
                    };
                    let mut other = false;
                    for c in 0..cs2.len() {
                        other = other || self.atom_in.contains_key(&(x as u64 << 32 | cs2[c] as u64)) || cx != NONE && cx != ci && self.claims_cover(
                            cs2[c],
                            cx,
                        );
                    }
                    let px = (*self.held_p.get(&x).unwrap() >> 32) as u32;
                    let mut gx2 = gx;
                    if !other && cx == NONE {
                        let mut pe = px;
                        while self.tm.at(pe).op == T_CAST {
                            pe = self.tm.at(pe).a;
                        }
                        if self.sq_of(pe) == SQ_AT {
                            let t2 = self.tm.args[(self.tm.at(pe).a + 1) as usize];
                            for c in 0..cs2.len() {
                                if other || self.tm.at(t2).w != self.qclo[cs2[c] as usize].w || !self.ci_claims(cs2[c]) {
                                    continue;
                                }
                                let ov1 = replace(&mut self.ov, self.qclo[cs2[c] as usize].ov);
                                let mut pr = self.take_u32();
                                pr.push(self.quant_range(cs2[c], t2));
                                let e2 = self.body_at(cs2[c], t2, &pr);
                                let mut c2s = self.take_u32();
                                self.claims_at(e2, 0, &mut c2s);
                                self.ov = ov1;
                                let kx = *self.held_k.get(&x).unwrap();
                                let mut i: usize = 0;
                                while !other && i < c2s.len() {
                                    if *self.held_p.get(&c2s[i]).unwrap() >> 32 == px as u64 && *self.held_k.get(
                                        &c2s[i],
                                    ).unwrap() == kx {
                                        other = true;
                                        gx2 = self.tm.and(gx, self.tm.and(pr[0], c2s[i + 1]));
                                    }
                                    i += 3;
                                }
                                self.put_u32(c2s);
                                self.put_u32(pr);
                            }
                        }
                    }
                    let mut j2: usize = 0;
                    while !other && cx == NONE && j2 < tab.len() {
                        let s2 = tab[j2 + 2];
                        if tab[j2] == x && !(s2 != src && ((s2 & SRC_REF) != 0 && (src & SRC_REF) != 0 || ((s2 | src) & SRC_MEM) != 0)) {
                            other = true;
                            gx2 = self.tm.and(gx, tab[j2 + 1]);
                        }
                        j2 += 3;
                    }
                    if !other {
                        continue;
                    }
                    let mut i: usize = 0;
                    while i < cs.len() {
                        if cs[i] != x {
                            let p = (*self.held_p.get(&cs[i]).unwrap() >> 32) as u32;
                            let g = self.tm.and(at, cs[i + 1]);
                            d = self.tm.and(d, self.apart(g, p, gx2, px));
                        }
                        i += 3;
                    }
                }
            }
            self.put_u32(cs);
        }
        self.put_u32(tab);
        self.put_u32(cs2);
        self.qrem_done.insert(key, d as u64 << 32 | nv as u64);
        return d;
    }

    fn instance_x(self: &mut Self, q: u32, ci: u32, t: u32, key: u64) u32 {
        if let Some(f) = self.qinst.get(&key) {
            return *f;
        }
        let none = Vector::<u32>::new();
        let co = replace(&mut self.chain_ovf, OVF_EXACT);
        let oo = replace(&mut self.utrig_on, false);
        let io = replace(&mut self.inst_on, true);
        let tmp_is = self.take_u32();
        let outer = replace(&mut self.inst_specd, tmp_is);
        let e = self.quant_body(ci, t, &none);
        let made = replace(&mut self.inst_specd, outer);
        self.inst_on = io;
        let mut defs = self.tm.boolean(true);
        for j in 0..made.len() {
            if self.qvalue.contains_key(&made[j]) {
                continue;
            }
            if let Some(d) = self.def_of.get(&made[j]) {
                defs = self.tm.and(defs, self.defs[(*d) as usize]);
            }
        }
        self.put_u32(made);
        self.utrig_on = oo;
        self.chain_ovf = co;
        let ex = (self.qclo[ci as usize].quant().flags & ir::QF_EXISTS) != 0;
        let inr = self.quant_range(ci, t);
        let out = self.tm.not(inr);
        let f0 = if ex {
            let ne = self.tm.not(e);
            let a = self.tm.or(out, ne);
            self.tm.or(q, a)
        } else {
            let nq = self.tm.not(q);
            let a = self.tm.or(out, e);
            self.tm.or(nq, a)
        };
        let f = self.tm.and(f0, defs);
        self.qinst.insert(key, f);
        self.qinst_e.insert(key, e);
        return f;
    }

    pub(module) fn quant_range(self: &mut Self, ci: u32, t: u32) u32 {
        let c = &self.qclo[ci as usize];
        let (lo, hi) = (c.lo, c.hi);
        let incl = (c.quant().flags & ir::QF_INCLUSIVE) != 0;
        let a = self.tm.cmp(T_LE, lo, t);
        let b = self.tm.cmp(pick(incl, T_LE, T_LT), t, hi);
        return self.tm.and(a, b);
    }

    fn quant_body(self: &mut Self, ci: u32, t: u32, pc: &Vector<u32>) u32 {
        let cbp = self.qclo[ci as usize].cb;
        let cb = unsafe &*cbp;
        let cm = self.qclo[ci as usize].cm;
        let all = self.qclo[ci as usize].all;
        let qs = cb.quants[self.qclo[ci as usize].qi as usize];
        let mut st = self.take_u32();
        st.extend_copy(&self.qclo[ci as usize].state);
        st.set(qs.var as usize, t);
        let site = ir::ContractSite { chain: qs.body, check: qs.check, kind: CT_INVARIANT, value: ir::IR_NONE };
        let has_mem = self.qclo[ci as usize].has_mem;
        let mut qmem = self.take_u32();
        if has_mem {
            qmem.extend_copy(&self.qclo[ci as usize].mem);
        }
        let mem = if has_mem {
            (&qmem) as *const Vector<u32>
        } else {
            null
        };
        let om = replace(&mut self.mem, mem);
        let ig = replace(&mut self.in_ghost, false);
        let mut qsub = self.take_u64();
        qsub.extend_copy(&self.qclo[ci as usize].subst);
        let os = replace(&mut self.subst, qsub);
        let ov0 = replace(&mut self.ov, self.qclo[ci as usize].ov);
        self.chain_depth += 1;
        let none = tok::Span { start: 0, end: 0 };
        let mut no = self.take_u64();
        let ow = cb.owner;
        let qk = pick(self.is_inv_method(ow), Prover::q_key(ow, self.qclo[ci as usize].qi), 0u64);
        let oq = replace(&mut self.cur_q, qk);
        let oci = replace(&mut self.cur_ci, ci);
        let (f, _v) = self.chain_in(cb, cm, site, &st, pc, all, none, &mut no);
        self.cur_ci = oci;
        self.cur_q = oq;
        self.chain_depth -= 1;
        self.ov = ov0;
        let used_sub = replace(&mut self.subst, os);
        self.put_u64(used_sub);
        self.put_u64(no);
        self.put_u32(st);
        self.in_ghost = ig;
        self.mem = om;
        self.put_u32(qmem);
        return f;
    }

    pub(module) fn quantifier(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        qi: u32,
        state: &mut Vector<u32>,
        pc: &Vector<u32>,
        all: bool,
    ) u32 {
        if self.facts_only {
            return self.tm.var(W_BOOL, false);
        }
        let qs = cb.quants[qi as usize];
        let lo = self.operand(cb, cm, state, qs.lo, all);
        let hi = self.operand(cb, cm, state, qs.hi, all);
        let (w, sg) = self.ty_of(cm, cb.local(qs.var).ty);
        let q = self.tm.var(W_BOOL, false);
        if !self.tm.is_int(lo) || !self.tm.is_int(hi) {
            return q;
        }
        let has_mem = self.mem != null;
        let mut mem = self.take_u32();
        if has_mem {
            mem.extend_copy(self.mem_ref());
        }
        let mut qstate = self.take_u32();
        qstate.extend_copy(state);
        let mut qsubst = self.take_u64();
        qsubst.extend_copy(&self.subst);
        let ci = self.qclo.len() as u32;
        self.qclo.push(
            QClo {
                cb: cb,
                cm: cm,
                qi: qi,
                state: qstate,
                mem: mem,
                has_mem: has_mem,
                all: all,
                lo: lo,
                hi: hi,
                k: NONE,
                trig: Vector::<u32>::new(),
                w: w,
                sg: sg,
                subst: qsubst,
                ov: self.ov,
                gift: pick(self.ov_col != NONE && self.ov == self.ov_col, self.ov_col, NONE),
            },
        );
        self.qof.insert(q, ci);
        let k = self.tm.var(w, sg);
        self.qclo.index_mut(ci as usize).k = k;
        let inr = self.quant_range(ci, k);
        let mut pck = self.take_u32();
        pck.extend_copy(pc);
        pck.push(inr);
        let tmp_ut = self.take_u32();
        let ou = replace(&mut self.utrig, tmp_ut);
        let oo = replace(&mut self.utrig_on, true);
        let e = self.quant_body(ci, k, &pck);
        self.put_u32(pck);
        let mine = replace(&mut self.utrig, ou);
        self.utrig_on = oo;
        let f = if (qs.flags & ir::QF_EXISTS) != 0 {
            let nq = self.tm.not(q);
            let a = self.tm.and(inr, e);
            self.tm.or(nq, a)
        } else {
            let ne = self.tm.not(e);
            let a = self.tm.and(inr, ne);
            self.tm.or(q, a)
        };
        self.tflag_set(f, TF_QDEF);
        self.anchor(q, f);
        let mut tr = self.take_u32();
        for j in 0..mine.len() {
            if mine[j] != k && self.mentions(mine[j], k) {
                tr.push(mine[j]);
            }
        }
        self.put_u32(mine);
        if tr.len() == 0 {
            self.put_u32(tr);
            tr = self.triggers(e, k);
        }
        self.qclo.index_mut(ci as usize).trig = tr;
        self.qclaims_apart(cb, ci, pc);
        return q;
    }

    const fn q_key(d: DefId, qi: u32) u64 {
        return skey_mix(d.module as u64 << 32 | d.node as u64, qi) | 1;
    }

    fn qclaims_apart(self: &mut Self, cb: &ir::CoreBody, ci: u32, pc: &Vector<u32>) {
        let qk = Prover::q_key(cb.owner, self.qclo[ci as usize].qi);
        if !self.ghost_fn || self.owner.module != cb.owner.module || self.owner.node != cb.owner.node || !self.is_inv_method(
            cb.owner,
        ) || self.qap_done.contains_key(&qk) || self.facts_only {
            return;
        }
        self.qap_done.insert(qk, true);
        let (w, sg) = (self.qclo[ci as usize].w, self.qclo[ci as usize].sg);
        let k1 = self.tm.var(w, sg);
        let k2 = self.tm.var(w, sg);
        let mut pc1 = self.take_u32();
        pc1.extend_copy(pc);
        pc1.push(self.quant_range(ci, k1));
        pc1.push(self.quant_range(ci, k2));
        pc1.push(self.tm.not(self.tm.cmp(T_EQ, k1, k2)));
        let n0 = self.held_all.len();
        let e1 = self.quant_body(ci, k1, &pc1);
        let n1 = self.held_all.len();
        pc1.push(e1);
        let e2 = self.quant_body(ci, k2, &pc1);
        let n2 = self.held_all.len();
        pc1.push(e2);
        let mut g = self.tm.boolean(true);
        for i in n0..n1 {
            for j in n1..n2 {
                let (h1, h2) = (self.held_all[i], self.held_all[j]);
                if *self.held_k.get(&h1).unwrap() != *self.held_k.get(&h2).unwrap() {
                    continue;
                }
                let p1 = (*self.held_p.get(&h1).unwrap() >> 32) as u32;
                let p2 = (*self.held_p.get(&h2).unwrap() >> 32) as u32;
                let d = self.apart(h1, p1, h2, p2);
                g = self.tm.and(g, d);
            }
        }
        if self.tm.is_true(g) {
            self.put_u32(pc1);
            return;
        }
        let sp = self.ast_of(cb.module).span_of_node(cb.owner.node);
        self.oblige(
            &pc1,
            g,
            OB_TYPE_INV << 56 | INV_SUB_QCLAIMS_APART << INV_SUB_SHIFT | qk & 0x3FFFFFFFFFFFFu64,
            tok::Span::new(sp.start, sp.start + 9),
            String::from_str("cannot prove that two instances of this invariant's quantifier hold distinct blocks"),
            String::from_str("each block has one holder: a quantified claim names a different block at each index"),
        );
        self.put_u32(pc1);
    }

    fn triggers(self: &Self, e: u32, k: u32) Vector<u32> {
        let mut out = Vector::<u32>::new();
        let sc = unsafe &mut *self.ps.get();
        sc.tw_begin_one(self.tm.ts.len(), e);
        let mut left = (LIN_MAX * 16) as usize;
        for _w in 0..(LIN_MAX * 16) as usize {
            let t = sc.tw_step(&mut left);
            if t == NONE {
                break;
            }
            if let Some(d) = self.def_of.get(&t) {
                if self.qof.contains_key(&t) {
                    sc.tw_stack.push(self.defs[(*d) as usize]);
                }
            }
            let x = self.tm.at(t);
            let formula = x.op >= T_LT && x.op <= T_OR;
            if !formula && t != k && out.len() < TRIGGERS_MAX && self.mentions(t, k) {
                out.push(t);
            }
            self.tm.push_ops(t, &mut sc.tw_stack);
        }
        return out;
    }

    pub(module) const fn quant_at(cb: &ir::CoreBody, blk: u32) u32 {
        for j in 0..cb.quants.len() {
            if cb.quants[j].entry == blk {
                return j as u32;
            }
        }
        return NONE;
    }

    pub(module) fn add_defs(self: &mut Self, goal: u32, hyps: &mut Vector<u32>) {
        self.add_defs_of(goal, hyps, DEFS_ALL);
    }

    const fn fac_has(self: &Self, s: usize, l: usize, x: u32) bool {
        return simd_contains_u32(self.fac_pool[s..s + l], x);
    }

    fn conjuncts_pool(self: &mut Self, f: u32, start: usize, depth: u32) {
        let x = self.tm.ref_at(f);
        if x.op == T_AND && depth < 16 {
            let xa = x.a;
            let xb = x.b;
            self.conjuncts_pool(xa, start, depth + 1);
            self.conjuncts_pool(xb, start, depth + 1);
        } else if !(x.op == T_BOOL && x.k_ix != 0) {
            let fp = self.fac_pool.as_slice();
            let fl = fp.len();
            if likely(start <= fl) && !simd_contains_u32(fp[start..fl], f) {
                self.fac_pool.push(f);
            }
        }
    }

    pub(module) fn factor_or(self: &mut Self, alts: &Vector<u32>) u32 {
        let p0 = self.fac_pool.len();
        let s0 = self.fac_spans.len();
        for j in 0..alts.len() {
            let st = self.fac_pool.len();
            self.conjuncts_pool(alts[j], st, 0);
            let ln = self.fac_pool.len() - st;
            self.fac_spans.push(st as u64 << 32 | ln as u64);
        }
        let s1 = self.fac_spans.len();
        let res = self.factor_parts(s0, s1, 0, false);
        self.fac_pool.truncate_copy(p0);
        self.fac_spans.truncate_copy(s0);
        return res;
    }

    // Recursively factors a disjunction of conjunction spans (`fac_spans[span_lo..span_hi]`) into a
    // compact Shannon-like DAG (`common && ((c && yes) || (!c && no))`), bounded by `FACTOR_DEPTH`,
    // to prevent exponential DNF blowup when folding multi-path spec definitions.
    fn factor_parts(self: &mut Self, span_lo: usize, span_hi: usize, depth: u32, sorted: bool) u32 {
        // Phase 1: sort each conjunction span (once at root) and intersect common conjuncts across all branches.
        let n = span_hi - span_lo;
        if n == 0 {
            return self.tm.boolean(false);
        }
        if !sorted {
            for j in span_lo..span_hi {
                let sp = self.fac_spans[j];
                let s = (sp >> 32) as usize;
                let l = (sp & 0xFFFFFFFFu64) as usize;
                if l > 1 {
                    self.fac_pool.index_range_mut(s..s + l).sort();
                }
            }
        }
        let p_mark = self.fac_pool.len();
        let s_mark = self.fac_spans.len();
        let sp0 = self.fac_spans[span_lo];
        let s0 = (sp0 >> 32) as usize;
        let l0 = (sp0 & 0xFFFFFFFFu64) as usize;
        for q in 0..l0 {
            let x = self.fac_pool[s0 + q];
            let mut keep = true;
            for j in span_lo + 1..span_hi {
                let sp = self.fac_spans[j];
                if !self.fac_has((sp >> 32) as usize, (sp & 0xFFFFFFFFu64) as usize, x) {
                    keep = false;
                    break;
                }
            }
            if keep {
                self.fac_pool.push(x);
            }
        }
        let c_len = self.fac_pool.len() - p_mark;
        let mut g = self.tm.boolean(true);
        for q in 0..c_len {
            g = self.tm.and(self.fac_pool[p_mark + q], g);
        }
        // Phase 2: strip factored common literals from every branch; short-circuit if any branch becomes true.
        let mut any_true = false;
        if c_len != 0 {
            let fp = self.fac_pool.as_mut_slice();
            let fplen = fp.len();
            let fs = self.fac_spans.as_mut_slice();
            let fslen = fs.len();
            if likely(span_hi <= fslen && p_mark + c_len <= fplen) {
                for j in span_lo..span_hi {
                    let sp = fs[j];
                    let s = (sp >> 32) as usize;
                    let l = (sp & 0xFFFFFFFFu64) as usize;
                    if unlikely(s + l > fplen) {
                        continue;
                    }
                    let mut w: usize = 0;
                    for q in 0..l {
                        let v = fp[s + q];
                        if !simd_contains_u32(fp[p_mark..p_mark + c_len], v) {
                            fp[s + w] = v;
                            w += 1;
                        }
                    }
                    fs[j] = s as u64 << 32 | w as u64;
                    any_true = any_true || w == 0;
                }
            }
        } else {
            let fs = self.fac_spans.as_slice();
            if likely(span_hi <= fs.len()) {
                for j in span_lo..span_hi {
                    if (fs[j] & 0xFFFFFFFFu64) == 0 {
                        any_true = true;
                        break;
                    }
                }
            }
        }
        self.fac_pool.truncate_copy(p_mark);
        if any_true {
            return g;
        }
        // Phase 3: pick a complementary pivot literal (`x` / `!x`) and partition branches into `yes`/`no` sub-trees.
        let mut c = NONE;
        if n > 1 && depth < FACTOR_DEPTH {
            let spf = self.fac_spans[span_lo];
            let sf = (spf >> 32) as usize;
            let lf = (spf & 0xFFFFFFFFu64) as usize;
            for q in 0..lf {
                let x = self.fac_pool[sf + q];
                let nx = self.tm.find_not(x);
                if nx == NONE {
                    continue;
                }
                let mut all = true;
                let fp = self.fac_pool.as_slice();
                let fplen = fp.len();
                let fs = self.fac_spans.as_slice();
                if likely(span_hi <= fs.len()) {
                    for j in span_lo + 1..span_hi {
                        let sp = fs[j];
                        let sj = (sp >> 32) as usize;
                        let lj = (sp & 0xFFFFFFFFu64) as usize;
                        if unlikely(sj + lj > fplen) || !simd_contains_u32(fp[sj..sj + lj], x) && !simd_contains_u32(
                            fp[sj..sj + lj],
                            nx,
                        ) {
                            all = false;
                            break;
                        }
                    }
                }
                if all {
                    c = x;
                    break;
                }
            }
        }
        if c == NONE {
            let mut rest = self.tm.boolean(false);
            for j in span_lo..span_hi {
                let sp = self.fac_spans[j];
                let s = (sp >> 32) as usize;
                let l = (sp & 0xFFFFFFFFu64) as usize;
                let mut a = self.tm.boolean(true);
                for q in 0..l {
                    a = self.tm.and(a, self.fac_pool[s + q]);
                }
                rest = self.tm.or(rest, a);
            }
            return self.tm.and(g, rest);
        }
        let nc = self.tm.not(c);
        let yes_lo = self.fac_spans.len();
        for j in span_lo..span_hi {
            let sp = self.fac_spans[j];
            let s = (sp >> 32) as usize;
            let l = (sp & 0xFFFFFFFFu64) as usize;
            if self.fac_has(s, l, c) {
                let dst = self.fac_pool.len();
                let mut dropped = false;
                for q in 0..l {
                    let v = self.fac_pool[s + q];
                    if !dropped && v == c {
                        dropped = true;
                    } else {
                        self.fac_pool.push(v);
                    }
                }
                let dl = self.fac_pool.len() - dst;
                self.fac_spans.push(dst as u64 << 32 | dl as u64);
            }
        }
        let yes_hi = self.fac_spans.len();
        let no_lo = yes_hi;
        for j in span_lo..span_hi {
            let sp = self.fac_spans[j];
            let s = (sp >> 32) as usize;
            let l = (sp & 0xFFFFFFFFu64) as usize;
            if !self.fac_has(s, l, c) {
                let dst = self.fac_pool.len();
                let mut dropped = false;
                for q in 0..l {
                    let v = self.fac_pool[s + q];
                    if !dropped && v == nc {
                        dropped = true;
                    } else {
                        self.fac_pool.push(v);
                    }
                }
                let dl = self.fac_pool.len() - dst;
                self.fac_spans.push(dst as u64 << 32 | dl as u64);
            }
        }
        let no_hi = self.fac_spans.len();
        let ry = self.factor_parts(yes_lo, yes_hi, depth + 1, true);
        let rn = self.factor_parts(no_lo, no_hi, depth + 1, true);
        self.fac_pool.truncate_copy(p_mark);
        self.fac_spans.truncate_copy(s_mark);
        if self.soft_check_k != 0 {
            if ry == rn {
                return self.tm.and(g, ry);
            }
            if self.tm.is_true(ry) {
                return self.tm.and(g, self.tm.or(c, rn));
            }
            if self.tm.is_true(rn) {
                return self.tm.and(g, self.tm.or(nc, ry));
            }
        }
        let ay = self.tm.and(c, ry);
        let an = self.tm.and(nc, rn);
        let two_lo = self.fac_spans.len();
        for a in [ay, an] {
            let st = self.fac_pool.len();
            self.conjuncts_pool(a, st, 0);
            let ln = self.fac_pool.len() - st;
            self.fac_spans.push(st as u64 << 32 | ln as u64);
        }
        let two_hi = self.fac_spans.len();
        let h = self.factor_parts(two_lo, two_hi, FACTOR_DEPTH, false);
        self.fac_pool.truncate_copy(p_mark);
        self.fac_spans.truncate_copy(s_mark);
        return self.tm.and(g, h);
    }

    pub(module) fn conjuncts(self: &Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        let x = self.tm.ref_at(f);
        if x.op == T_AND && depth < 16 {
            let xa = x.a;
            let xb = x.b;
            self.conjuncts(xa, out, depth + 1);
            self.conjuncts(xb, out, depth + 1);
        } else if !self.tm.is_true(f) && (out.len() == 0 || !out.contains(&f)) {
            out.push(f);
        }
    }

    pub(module) fn small(self: &Self, t: u32) bool {
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(self.tm.ts.len(), t);
        let mut left: usize = 0xFFFFFFFFusize;
        for _k in 0..EXACT_TERMS + 2 {
            let cur = w.step(&mut left);
            if cur == NONE {
                break;
            }
            if w.seen_n > EXACT_TERMS || self.tflag(cur, TF_RECD) || self.qof.contains_key(&cur) {
                return false;
            }
            w.push_ops(&self.tm, cur);
        }
        return true;
    }

    pub(module) fn prune_def(self: &mut Self, base: &StatedIx, f: u32, depth: u32) u32 {
        let x = self.tm.at(f);
        if depth >= PRUNE_DEPTH || x.op != T_OR && x.op != T_AND {
            return f;
        }
        let a = self.prune_def(base, x.a, depth + 1);
        let b = self.prune_def(base, x.b, depth + 1);
        if x.op == T_AND {
            if a == x.a && b == x.b {
                return f;
            }
            return self.tm.and(a, b);
        }
        if self.refuted(base, a, 0) {
            return b;
        }
        if self.refuted(base, b, 0) {
            return a;
        }
        if a == x.a && b == x.b {
            return f;
        }
        return self.tm.or(a, b);
    }

    fn refuted(self: &mut Self, base: &StatedIx, c: u32, depth: u32) bool {
        let x = self.tm.at(c);
        if x.op == T_AND && depth < PRUNE_DEPTH {
            return self.refuted(base, x.a, depth + 1) || self.refuted(base, x.b, depth + 1);
        }
        if self.tm.is_false(c) {
            return true;
        }
        let nc = self.tm.find_not(c);
        if nc != NONE {
            return self.bool_stated_in(base, nc, 0);
        }
        if base.eq_val.len() != 0 && base.eq_of(c) != NONE {
            let nc2 = self.tm.not(c);
            return self.bool_stated_in(base, nc2, 0);
        }
        return false;
    }

    pub(module) fn within_terms(self: &Self, a: &Vector<u32>, b: &Vector<u32>) bool {
        if a.len() == 0 {
            return true;
        }
        if b.len() == 0 {
            return false;
        }
        let ps = unsafe &mut *self.ps.get();
        let now = ps.hyps_begin(self.tm.ts.len());
        for j in 0..b.len() {
            ps.hyps_add(b[j], now);
        }
        for j in 0..a.len() {
            if !ps.hyps_has(a[j], now) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn add_defs_of(self: &mut Self, goal: u32, hyps: &mut Vector<u32>, mode: u8) {
        if self.defs.len() == 0 {
            return;
        }
        let mut base = replace(&mut self.six, StatedIx::new());
        let mut hyps_ready = false;
        let mut base_ready = false;
        let mut hnow: u16 = 0;
        let hyps_n0 = hyps.len();
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(self.tm.ts.len(), goal);
        w.stack.extend_copy(hyps);
        let mut left = (LIN_MAX * 16) as usize;
        for _k in 0..LIN_MAX * 16 {
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            if self.ueq_k.len() != 0 && !self.tflag(t, TF_HAS_DEF) {
                self.ueq_of(t);
            }
            if self.tflag(t, TF_HAS_DEF) && (mode != DEFS_QUANTS || !self.tflag(t, TF_SPECD)) {
                if let Some(d) = self.def_of.get(&t) {
                    let di = *d;
                    if !hyps_ready {
                        let ps = unsafe &mut *self.ps.get();
                        hnow = ps.hyps_begin(self.tm.ts.len());
                        for j in 0..hyps.len() {
                            ps.hyps_add(hyps[j], hnow);
                        }
                        hyps_ready = true;
                    }
                    let open = mode != DEFS_OPEN || self.has_any_var(t);
                    let raw_def = self.defs[di as usize];
                    let dop = self.tm.ref_at(raw_def).op;
                    let f = if dop == T_OR || dop == T_AND {
                        if !base_ready {
                            self.fill_stated_ix(hyps, hyps_n0, &mut base);
                            base_ready = true;
                        }
                        self.prune_def(&base, raw_def, 0)
                    } else {
                        raw_def
                    };
                    let ps = unsafe &mut *self.ps.get();
                    if open && !ps.hyps_has(f, hnow) && (mode != DEFS_REC || self.tflag(t, TF_RECD)) {
                        ps.hyps_add(f, hnow);
                        hyps.push(f);
                        if self.fc_ok.len() != 0 && self.fcond.contains_key(&t) {
                            let cs = self.fcond.get(&t).unwrap();
                            for j in 0..cs.len() {
                                let (c, e) = ((cs[j] >> 32) as u32, cs[j] as u32);
                                if self.fc_ok.contains_key(&c) && !ps.hyps_has(e, hnow) {
                                    ps.hyps_add(e, hnow);
                                    hyps.push(e);
                                }
                            }
                        }
                    }
                    if mode != DEFS_NEAR && mode != DEFS_REC && mode != DEFS_OPEN {
                        if w.stamp.len() < self.tm.ts.len() {
                            w.stamp.resize_default(self.tm.ts.len());
                        }
                        w.stack.push(f);
                    }
                }
            }
            w.push_ops(&self.tm, t);
        }
        self.six = base;
    }

    pub(module) fn names_inv(self: &Self, g: u32) bool {
        return self.names_inv_rec(g, 0);
    }

    fn names_inv_rec(self: &Self, g: u32, depth: u32) bool {
        let x = self.tm.ref_at(g);
        if x.op == T_AND && depth < 16 {
            return self.names_inv_rec(x.a, depth + 1) || self.names_inv_rec(x.b, depth + 1);
        }
        return self.tflag(g, TF_INV_TERM);
    }

    pub(module) fn names_seq_eq(self: &Self, f: u32, depth: u32) bool {
        let x = self.tm.at(f);
        if (x.op == T_AND || x.op == T_OR) && depth < 16 {
            return self.names_seq_eq(x.a, depth + 1) || self.names_seq_eq(x.b, depth + 1);
        }
        if x.op == T_NOT && depth < 16 {
            return self.names_seq_eq(x.a, depth + 1);
        }
        let mut j: usize = 0;
        while j < self.seqeqs.len() {
            if self.seqeqs[j] == f {
                return true;
            }
            j += 3;
        }
        return false;
    }

    pub(module) const fn excused(self: &Self) bool {
        return self.pan_cond != NONE && !self.in_ghost && self.chain_depth == 0;
    }

    pub(module) fn frame_inst(self: &mut Self, pc: &Vector<u32>, goal: u32, pc2: &mut Vector<u32>) u32 {
        pc2.extend_copy(pc);
        let mut e = goal;
        if let Some(c) = self.qof.get(&goal) {
            let ci = *c;
            let qc = &self.qclo[ci as usize];
            if (qc.quant().flags & ir::QF_EXISTS) != 0 {
                return NONE;
            }
            let lx = self.tm.at(qc.lo);
            let t = self.tm.var(lx.w, lx.sg);
            let f = self.instance(goal, ci, t);
            e = *self.qinst_e.get(&(goal as u64 << 32 | t as u64)).unwrap();
            pc2.push(self.quant_range(ci, t));
            pc2.push(f);
        }
        let mut ds = Vector::<u32>::new();
        if self.tm.at(e).op != T_OR || !self.held_ors(e, &mut ds) || ds.len() < 2 {
            return pick(e != goal, e, NONE);
        }
        for j in 0..ds.len() - 1 {
            pc2.push(self.tm.not(ds[j]));
        }
        return ds[ds.len() - 1];
    }

    pub(module) fn frame_conds(self: &mut Self, goal: u32) Vector<u32> {
        let mut conds = Vector::<u32>::new();
        if self.fcond.len() == 0 {
            return conds;
        }
        let w = self.tw1.get_mut();
        w.begin_one(self.tm.ts.len(), goal);
        let mut left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            if conds.len() >= FRAME_CONDS {
                break;
            }
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            if let Some(cs) = self.fcond.get(&t) {
                for j in 0..cs.len() {
                    let c = (cs[j] >> 32) as u32;
                    if !conds.contains(&c) {
                        conds.push(c);
                    }
                }
            }
            if let Some(d) = self.def_of.get(&t) {
                w.stack.push(self.defs[(*d) as usize]);
            }
            w.push_ops(&self.tm, t);
        }
        return conds;
    }

    pub(module) fn frame_first(self: &mut Self, pc: &Vector<u32>, sorted: &Vector<u32>, conds: &Vector<u32>) {
        let mut vars = Map::<u32, bool>::new();
        let w = self.tw1.get_mut();
        w.reset_epoch(self.tm.ts.len());
        w.stack.extend_copy(pc);
        let mut left = (LIN_MAX * 64) as usize;
        for _s in 0..LIN_MAX * 64 {
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            if self.tm.at(t).op == T_VAR {
                vars.insert(t, true);
                continue;
            }
            w.push_ops(&self.tm, t);
        }
        let limit = self.sv.limit;
        self.sv.limit = limit.min(self.sv.steps.saturating_add(FRAME_TOTAL));
        let mut parts = self.take_u32();
        for i in 0..conds.len() {
            parts.clear_copy();
            self.conjuncts(conds[i], &mut parts, 0);
            let mut ok = true;
            for j in 0..parts.len() {
                if ok && !self.frame_part(pc, sorted, &vars, parts[j], 0) {
                    ok = false;
                }
            }
            if ok {
                self.fc_ok.insert(conds[i], true);
            }
        }
        self.put_u32(parts);
        self.sv.limit = limit;
    }

    fn names_other(self: &Self, t: u32, vs: &Map<u32, bool>) bool {
        let w = unsafe &mut *self.tw2.get();
        w.begin_one(self.tm.ts.len(), t);
        let mut left = (LIN_MAX * 16) as usize;
        for _k in 0..LIN_MAX * 16 {
            let cur = w.step(&mut left);
            if cur == NONE {
                break;
            }
            if self.tm.ref_at(cur).op == T_VAR {
                if !vs.contains_key(&cur) {
                    return true;
                }
            } else {
                w.push_ops(&self.tm, cur);
            }
        }
        return false;
    }

    fn frame_part(self: &mut Self, pc: &Vector<u32>, sorted: &Vector<u32>, vars: &Map<u32, bool>, c: u32, depth: u32) bool {
        if self.tm.is_true(c) || self.bool_stated(pc, c, 0) {
            return true;
        }
        if self.proved.has_subset(c, sorted) {
            return true;
        }
        if self.fc_fail.has_superset(c, sorted) {
            return false;
        }
        if self.fc_false.has_subset(c, sorted) {
            return false;
        }
        let mut hyps = self.take_u32();
        self.add_defs_of(c, &mut hyps, DEFS_ALL);
        let mut ok = self.capped_at(&hyps, c, FRAME_STEPS);
        let nc = self.tm.not(c);
        let no = !ok && (self.bool_stated(pc, nc, 0) || self.capped_at(&hyps, nc, FRAME_STEPS));
        let limit = self.sv.limit;
        if !ok && !no && self.tm.at(c).op == T_OR && depth < 2 {
            let mut ds = self.take_u32();
            let mut stack: [u32; 65] = [0; 65];
            let mut sp: usize = 1;
            stack[0] = c;
            for _k in 0..64 {
                if sp == 0 {
                    break;
                }
                sp -= 1;
                let t = stack[sp];
                let x = self.tm.at(t);
                if x.op == T_OR {
                    stack[sp] = x.b;
                    stack[sp + 1] = x.a;
                    sp += 2;
                } else {
                    ds.push(t);
                }
            }
            let mut parts = self.take_u32();
            let mut pcj = self.take_u32();
            let mut sj = self.take_u32();
            for j in 0..ds.len() {
                if !ok {
                    pcj.clear_copy();
                    pcj.extend_copy(pc);
                    for k in 0..ds.len() {
                        if k != j {
                            pcj.push(self.tm.not(ds[k]));
                        }
                    }
                    sj.clear_copy();
                    sj.extend_copy(&pcj);
                    sj.sort();
                    parts.clear_copy();
                    self.conjuncts(ds[j], &mut parts, 0);
                    ok = true;
                    for q in 0..parts.len() {
                        ok = ok && self.frame_part(&pcj, &sj, vars, parts[q], depth + 1);
                    }
                }
            }
            self.put_u32(sj);
            self.put_u32(pcj);
            self.put_u32(parts);
            self.put_u32(ds);
        } else if !ok && !no && self.tm.at(c).op != T_NOT && !self.names_other(c, vars) {
            let x = self.tm.at(c);
            if x.op == T_NE && (self.held_by_ptr.contains_key(&x.a) || self.held_by_ptr.contains_key(&x.b)) {
                let mut ps = self.take_u32();
                ps.push(x.a);
                ps.push(x.b);
                hyps.clear_copy();
                let mut parts = self.take_u32();
                for j in 0..pc.len() {
                    parts.clear_copy();
                    self.conjuncts(pc[j], &mut parts, 0);
                    for q in 0..parts.len() {
                        let e = self.tm.at(parts[q]);
                        if e.op == T_EQ && (e.a == x.a || e.a == x.b || e.b == x.a || e.b == x.b) {
                            let o = pick(e.a == x.a || e.a == x.b, e.b, e.a);
                            if !ps.contains(&o) && ps.len() < 8 {
                                ps.push(o);
                                hyps.push(parts[q]);
                            }
                        }
                    }
                }
                self.put_u32(parts);
                self.ptr_facts(pc, &ps, &mut hyps);
                self.put_u32(ps);
                ok = self.capped_at(&hyps, c, FRAME_HOLD_STEPS);
            }
            if !ok && self.held_of(c) != NONE {
                ok = self.held_goal(pc, c);
            }
            if !ok {
                self.sv.limit = limit.min(self.sv.steps.saturating_add(FRAME_HOLD_STEPS));
                ok = self.holds(pc, c);
                self.sv.limit = limit;
            }
        }
        self.put_u32(hyps);
        if ok {
            self.proved.record(c, sorted, PROVED_SETS);
        } else if no {
            self.fc_false.record(c, sorted, PROVED_SETS);
        } else {
            self.fc_fail.record(c, sorted, PROVED_SETS);
        }
        return ok;
    }
}
