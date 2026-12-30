// Verification condition discharge and SMT dispatch (`decide`, `holds_at`, `oblige_core`,
// `check_fact`), stated-fact indexing, call congruence, and vacuity/enumeration checks.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import std::simd;
import std::collections::heap as hp;
import ir::capture as cap;
import ir::inline as inl;
import utils::diag_codes as dc;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;

// Iterative `T_AND` tree flattener with a 32-entry inline stack (`inl`) to avoid heap traffic
// when scanning typical path-condition conjunction trees.
struct AndWalk {
    inl: [u32; 32],
    inl_len: u32,
    stack: Vector<u32>, // overflow stack beyond 32 nested `T_AND`s
    left: u32, // remaining traversal fuel
    cur: u32,
}

extend AndWalk {
    pub(module) fn new(root: u32, limit: u32) AndWalk {
        let mut inl: [u32; 32] = [0; 32];
        inl[0] = root;
        return AndWalk { inl: inl, inl_len: 1, stack: Vector::<u32>::new(), left: limit, cur: NONE };
    }

    @inline
    fn push_one(self: &mut Self, t: u32) {
        if self.inl_len < 32 && self.stack.len() == 0 {
            self.inl[self.inl_len as usize] = t;
            self.inl_len += 1;
        } else {
            self.stack.push(t);
        }
    }

    pub(module) fn step(self: &mut Self, tm: &Terms) bool {
        while self.left != 0 && (self.stack.len() != 0 || self.inl_len != 0) {
            self.left -= 1;
            let t = if self.stack.len() != 0 {
                self.stack.pop().unwrap()
            } else {
                self.inl_len -= 1;
                self.inl[self.inl_len as usize]
            };
            let x = tm.ref_at(t);
            if x.op == T_AND {
                self.push_one(x.b);
                self.push_one(x.a);
                continue;
            }
            self.cur = t;
            return true;
        }
        return false;
    }
}
extend Prover {
    fn enumerate(self: &mut Self, pc: &Vector<u32>, goal: u32, example: &mut String) bool {
        let mut roots = self.take_u32();
        roots.extend_copy(pc);
        roots.push(goal);
        let ok_col = self.ev.collect(&self.tm, &roots);
        self.put_u32(roots);
        if !ok_col {
            return false;
        }
        let n = self.ev.nleaves();
        let mut domain: u64 = 1;
        for j in 0..n {
            let span = self.ev.hi_at(j) - self.ev.lo_at(j);
            if span.is_negative() || wide(ENUM_MAX as i64) <= span {
                domain = ENUM_MAX + 1;
                break;
            }
            domain *= span.to_i64() as u64 + 1;
            if domain > ENUM_MAX {
                break;
            }
        }
        let no_cands = Vector::<Num>::new();
        let no_starts = Vector::<u32>::new();
        if domain <= ENUM_MAX {
            let mut complete = true;
            for k in 0..domain {
                self.sv.steps += 1;
                if self.sv.steps > self.sv.limit {
                    return false;
                }
                let _ = self.ev.assign(k, &no_cands, &no_starts);
                let r = self.ev.check(&self.tm, pc, goal);
                if r == 1 {
                    self.describe(example);
                    return false;
                }
                complete = complete && r == 0;
            }
            return complete;
        }
        let mut cands = Vector::<Num>::new();
        let mut starts = Vector::<u32>::new();
        let mut combos: u64 = 1;
        for j in 0..n {
            starts.push(cands.len() as u32);
            let lo = self.ev.lo_at(j);
            let hi = self.ev.hi_at(j);
            let mut mv = lo;
            let lf = self.ev.leaf_at(j);
            for q in 0..self.sv.model.len() {
                if self.sv.model[q] == lf {
                    mv = self.sv.mval[q];
                }
            }
            let picks: [Num; 8] = [
                mv,
                lo,
                hi,
                Num::zero(),
                Num::one(),
                Num::zero() - Num::one(),
                lo + Num::one(),
                hi - Num::one(),
            ];
            let c0 = cands.len();
            for q in 0..8 {
                let v = picks[q];
                if v < lo || hi < v || cands.len() - c0 >= CANDIDATES_MAX {
                    continue;
                }
                let mut dup = false;
                for r in c0..cands.len() {
                    dup = dup || cands[r] == v;
                }
                if !dup {
                    cands.push(v);
                }
            }
            combos = combos.saturating_mul((cands.len() - c0) as u64);
        }
        starts.push(cands.len() as u32);
        let tries = pick(combos < SEARCH_MAX, combos, SEARCH_MAX);
        for k in 0..tries {
            self.sv.steps += 1;
            if self.sv.steps > self.sv.limit {
                return false;
            }
            let _ = self.ev.assign(k, &cands, &starts);
            if self.ev.check(&self.tm, pc, goal) == 1 {
                self.describe(example);
                return false;
            }
        }
        return false;
    }

    fn describe(self: &Self, out: &mut String) {
        let b = self.body_ref();
        let mut named = Vector::<u64>::new();
        let mut other: u32 = 0;
        for j in 0..self.ev.nleaves() {
            let t = self.ev.leaf_at(j);
            switch self.vname.get(&t) {
                Some(l) => named.push((*l) as u64 << 32 | t as u64),
                None => {
                    other += 1;
                },
            }
        }
        if named.len() == 0 {
            return;
        }
        for j in 1..named.len() {
            let x = named[j];
            let mut q = j;
            while q > 0 && named[q - 1] > x {
                named.set(q, named[q - 1]);
                q -= 1;
            }
            named.set(q, x);
        }
        out.push_str("for example: ");
        for j in 0..named.len() {
            let l = (named[j] >> 32) as u32;
            let t = (named[j] & 0xFFFFFFFFu64) as u32;
            if j != 0 {
                out.push_str(", ");
            }
            out.push_str(self.text(self.m, b.local(l).name()));
            out.push_str(" = ");
            let v = self.ev.val_at(t);
            let fw = self.float_w(self.m, b.local(l).ty);
            let (sw, sfd) = self.soft_fmt(self.m, b.local(l).ty);
            if fw != 0 {
                let bits = v.limb(0);
                if fw == 32 {
                    out.format_into("{}", f32::from_bits(bits as u32));
                } else {
                    out.format_into("{}", f64::from_bits(bits));
                }
            } else if sw != 0 && sw <= 64 && (sfd & 0xFFFF) <= 52 {
                out.format_into("{}", soft_value(v.limb(0), sw, sfd));
            } else if self.tm.at(t).w == W_BOOL {
                out.push_str(
                    if v.is_zero() {
                        "false"
                    } else {
                        "true"
                    },
                );
            } else {
                out.push_str(v.to_string().as_str());
            }
        }
        if other != 0 {
            out.push_str(", with other values the proof cannot name");
        }
    }

    fn vacuous(self: &Self, q: u32, ex: bool) bool {
        let ci = switch self.qof.get(&q) {
            Some(c) => *c,
            None => {
                return false;
            },
        };
        let c = &self.qclo[ci as usize];
        let flags = c.quant().flags;
        let (lo, hi) = (self.tm.at(c.lo), self.tm.at(c.hi));
        if (flags & ir::QF_EXISTS) != 0 != ex || lo.op != T_INT || hi.op != T_INT {
            return false;
        }
        return if (flags & ir::QF_INCLUSIVE) != 0 {
            self.tm.num(&hi) < self.tm.num(&lo)
        } else {
            !(self.tm.num(&lo) < self.tm.num(&hi))
        };
    }

    fn disjuncts(self: &Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        let x = self.tm.at(f);
        if x.op == T_OR && depth < 8 {
            self.disjuncts(x.a, out, depth + 1);
            self.disjuncts(x.b, out, depth + 1);
            return;
        }
        out.push(f);
    }

    pub(module) const fn def_body(self: &Self, t: u32) u32 {
        let d = switch self.def_of.get(&t) {
            Some(d) => self.defs[(*d) as usize],
            None => {
                return NONE;
            },
        };
        return self.def_body_of(d, t);
    }

    fn frame_rest(self: &Self, pc: &Vector<u32>, goal: u32, rest: &mut Vector<u32>, olds: &mut Vector<u32>) bool {
        let g = self.tm.at(goal);
        let gb = self.def_body(goal);
        if gb == NONE {
            return false;
        }
        let mut have = Vector::<u32>::new();
        for j in 0..pc.len() {
            let mut w = AndWalk::new(pc[j], STATED_PARTS);
            while w.step(&self.tm) {
                let x = self.tm.at(w.cur);
                if x.op == T_CALL && w.cur != goal && self.tm.num(&x) == self.tm.num(&g) && x.b == g.b {
                    let hb = self.def_body(w.cur);
                    if hb != NONE {
                        self.conjuncts(hb, &mut have, 0);
                    }
                }
            }
        }
        if have.len() == 0 {
            return false;
        }
        let mut parts = Vector::<u32>::new();
        self.conjuncts(gb, &mut parts, 0);
        rest.clear_copy();
        for q in 0..parts.len() {
            if !have.contains(&parts[q]) {
                rest.push(parts[q]);
            }
        }
        olds.clear_copy();
        for q in 0..have.len() {
            if !parts.contains(&have[q]) {
                olds.push(have[q]);
            }
        }
        return rest.len() < parts.len();
    }

    fn stated_preds(self: &Self, pc: &Vector<u32>, goal: u32, out: &mut Vector<u32>) {
        let g = self.tm.at(goal);
        if g.op != T_CALL {
            return;
        }
        for j in 0..pc.len() {
            let mut w = AndWalk::new(pc[j], STATED_PARTS);
            while w.step(&self.tm) {
                let x = self.tm.at(w.cur);
                if x.op != T_CALL || w.cur == goal {
                    continue;
                }
                if let Some(di) = self.def_of.get(&w.cur) {
                    let d = self.defs[(*di) as usize];
                    let mut shared = false;
                    for a in x.a..x.a + x.b {
                        for b in g.a..g.a + g.b {
                            shared = shared || self.tm.args[a as usize] == self.tm.args[b as usize];
                        }
                    }
                    if shared && !out.contains(&d) {
                        out.push(w.cur);
                        out.push(d);
                    }
                }
            }
        }
    }

    pub(module) fn conjunct(self: &Self, f: u32, c: u32) bool {
        if f == c {
            return true;
        }
        let mut w = AndWalk::new(f, STATED_PARTS);
        while w.step(&self.tm) {
            if w.cur == c {
                return true;
            }
        }
        return false;
    }

    pub(module) fn capped(self: &mut Self, hyps: &Vector<u32>, goal: u32) bool {
        return self.capped_at(hyps, goal, STAGE_STEPS);
    }

    pub(module) fn capped_at(self: &mut Self, hyps: &Vector<u32>, goal: u32, steps: u32) bool {
        return self.capped_bits(hyps, goal, steps, false);
    }

    fn capped_bits(self: &mut Self, hyps: &Vector<u32>, goal: u32, steps: u32, bits: bool) bool {
        let limit = self.sv.limit;
        self.sv.limit = limit.min(self.sv.steps.saturating_add(steps));
        let ok = self.sv.implies(&self.tm, hyps, goal, bits);
        self.sv.limit = limit;
        return ok;
    }

    fn has_conj(self: &Self, t: u32, target: u32) bool {
        if t == target {
            return true;
        }
        let mut qlo = NONE;
        let mut qhi = NONE;
        if let Some(ci) = self.qof.get(&target) {
            let c = &self.qclo[(*ci) as usize];
            let flags = c.quant().flags;
            if (flags & (ir::QF_EXISTS | ir::QF_INCLUSIVE)) == 0 {
                qlo = c.lo;
                qhi = c.hi;
            }
        }
        let mut w = AndWalk::new(t, STATED_PARTS);
        while w.step(&self.tm) {
            if w.cur == target {
                return true;
            }
            if qlo != NONE {
                let x = self.tm.ref_at(w.cur);
                if x.op == T_EQ && (x.a == qlo && x.b == qhi || x.a == qhi && x.b == qlo) {
                    return true;
                }
            }
        }
        return false;
    }

    fn or_subsumed(self: &Self, t: u32, gs: []u32) bool {
        let mut stack: [u32; 16] = [0; 16];
        stack[0] = t;
        let mut sp: usize = 1;
        let mut leaves: u32 = 0;
        for _k in 0..16 {
            if sp == 0 {
                return leaves > 0;
            }
            sp -= 1;
            let cur = stack[sp];
            let x = self.tm.ref_at(cur);
            if x.op == T_OR {
                if sp + 2 > 16 || leaves >= 8 {
                    return false;
                }
                stack[sp] = x.b;
                stack[sp + 1] = x.a;
                sp += 2;
                continue;
            }
            leaves += 1;
            let mut hit = false;
            for j in 0..gs.len() {
                if self.has_conj(cur, gs[j]) {
                    hit = true;
                    break;
                }
            }
            if !hit {
                return false;
            }
        }
        return false;
    }

    pub(module) fn stated(self: &Self, pc: &Vector<u32>, goal: u32) bool {
        let n = pc.len();
        if simd_contains_u32(pc[0..n], goal) {
            return true;
        }
        let mut gs: [u32; 16] = [0; 16];
        let mut gn: usize = 0;
        if self.tm.ref_at(goal).op == T_OR {
            let mut st: [u32; 16] = [0; 16];
            st[0] = goal;
            let mut gsp: usize = 1;
            for _k in 0..16 {
                if gsp == 0 {
                    break;
                }
                gsp -= 1;
                let cur = st[gsp];
                let gx = self.tm.ref_at(cur);
                if gx.op == T_OR && gsp + 2 <= 16 {
                    st[gsp] = gx.b;
                    st[gsp + 1] = gx.a;
                    gsp += 2;
                } else if gn < 16 {
                    gs[gn] = cur;
                    gn += 1;
                }
            }
        }
        let has_defs = self.defs.len() != 0;
        let mut stack: [u64; 258] = [0; 258];
        for j in 0..n {
            let mut sp: usize = 1;
            stack[0] = NONE as u64 << 32 | pc[j] as u64;
            for _s in 0..STATED_PARTS {
                if sp == 0 {
                    break;
                }
                sp -= 1;
                let e = stack[sp];
                let (call, t) = ((e >> 32) as u32, e as u32);
                if t == goal {
                    return true;
                }
                let x = self.tm.ref_at(t);
                if x.op == T_AND {
                    if sp + 2 <= 258 {
                        stack[sp] = call as u64 << 32 | x.b as u64;
                        stack[sp + 1] = call as u64 << 32 | x.a as u64;
                        sp += 2;
                    }
                } else if x.op == T_OR && gn != 0 && self.or_subsumed(t, gs[0..gn]) {
                    return true;
                } else if x.op == T_EQ && call != NONE && (x.a == call || x.b == call) {
                    stack[sp] = NONE as u64 << 32 | pick(x.a == call, x.b, x.a) as u64;
                    sp += 1;
                } else if call == NONE && has_defs {
                    if let Some(d) = self.def_of.get(&t) {
                        stack[sp] = t as u64 << 32 | self.defs[(*d) as usize] as u64;
                        sp += 1;
                    }
                }
            }
        }
        return false;
    }

    fn has_product(self: &Self, goal: u32, pc: &Vector<u32>) bool {
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(self.tm.ts.len(), goal);
        w.stack.extend_copy(pc);
        let mut left = PRODUCT_SCAN as usize;
        for _k in 0..PRODUCT_SCAN {
            let cur = w.step(&mut left);
            if cur == NONE {
                break;
            }
            let x = self.tm.ref_at(cur);
            if x.op == T_MUL && self.tm.ref_at(x.a).op != T_INT && self.tm.ref_at(x.b).op != T_INT || (x.op == T_DIV || x.op == T_REM) && self.tm.ref_at(
                x.b,
            ).op != T_INT {
                return true;
            }
            w.push_ops(&self.tm, cur);
        }
        return false;
    }

    pub(module) fn holds(self: &mut Self, pc0: &Vector<u32>, goal: u32) bool {
        if self.quant_stated(pc0, goal) {
            return true;
        }
        if self.tm.at(goal).op == T_AND {
            let mut parts = self.take_u32();
            self.conjuncts(goal, &mut parts, 0);
            let mut rest = self.tm.boolean(true);
            let mut cut = false;
            for j in 0..parts.len() {
                if self.qof.contains_key(&parts[j]) && self.quant_stated(pc0, parts[j]) {
                    cut = true;
                } else {
                    rest = self.tm.and(rest, parts[j]);
                }
            }
            self.put_u32(parts);
            if cut {
                return self.tm.is_true(rest) || self.holds(pc0, rest);
            }
        }
        if self.lazy_eager_n != 0 {
            self.materialize_eager_lazy();
        }
        if self.ov_fr.contains_key(&goal) && self.frame_holds(pc0, goal) {
            return true;
        }
        if self.inv_split != 0 && self.fr_depth <= 8 && self.tm.at(goal).op == T_OR {
            let mut ctx = self.take_u32();
            let mut visits: u32 = 0;
            let g2 = self.frame_back(pc0, &mut ctx, goal, &mut visits);
            self.put_u32(ctx);
            if g2 != goal {
                self.fr_depth += 1;
                let ok = self.holds_staged(pc0, g2);
                self.fr_depth -= 1;
                if ok {
                    return true;
                }
            }
        }
        if self.spec_leaves.len() != 0 && !self.deciding && self.names_spec_seq(goal) {
            self.deciding = true;
            let mut memo = replace(&mut self.s_decide_memo, Map::<u32, u32>::new());
            memo.clear();
            let g2 = self.decide(pc0, goal, &mut memo, 0);
            let mut pc2 = self.take_u32();
            pc2.reserve(pc0.len());
            let mut changed = g2 != goal;
            for j in 0..pc0.len() {
                let f = self.decide(pc0, pc0[j], &mut memo, 0);
                changed = changed || f != pc0[j];
                pc2.push(f);
            }
            memo.clear();
            self.s_decide_memo = memo;
            self.deciding = false;
            let ok = changed && self.holds_at(&pc2, g2);
            self.put_u32(pc2);
            if ok {
                return true;
            }
        }
        if self.held_goal(pc0, goal) {
            return true;
        }
        if self.tm.ref_at(goal).op == T_OR {
            let mut ors = self.take_u32();
            let mut stack: [u32; 65] = [0; 65];
            let mut sp: usize = 1;
            stack[0] = goal;
            for _k in 0..64 {
                if sp == 0 {
                    break;
                }
                sp -= 1;
                let t = stack[sp];
                let x = self.tm.ref_at(t);
                if x.op == T_OR {
                    stack[sp] = x.a;
                    stack[sp + 1] = x.b;
                    sp += 2;
                } else {
                    ors.push(t);
                }
            }
            if sp == 0 {
                let mut pc2 = self.take_u32();
                let mut r = self.tm.boolean(false);
                for j in 0..ors.len() {
                    let x = self.tm.ref_at(ors[j]);
                    let kc = x.op == T_EQ && (self.tm.ref_at(x.a).op == T_INT || self.tm.ref_at(x.b).op == T_INT);
                    if x.op == T_NE || kc {
                        if pc2.len() == 0 {
                            pc2.extend_copy(pc0);
                        }
                        pc2.push(self.tm.not(ors[j]));
                    } else {
                        r = self.tm.or(r, ors[j]);
                    }
                }
                self.put_u32(ors);
                if pc2.len() != 0 && self.tm.ref_at(r).op != T_BOOL {
                    let ok = self.holds_at(pc0, goal) || self.holds_fixed(&pc2, r, false) || self.holds_fixed(
                        &pc2,
                        r,
                        true,
                    ) || r != goal && self.holds_at(&pc2, r);
                    self.put_u32(pc2);
                    return ok;
                }
                self.put_u32(pc2);
            } else {
                self.put_u32(ors);
            }
        }
        // Try constant-folded fallback only after `holds_at`: rewriting loses heap/footprint terms.
        return self.holds_at(pc0, goal) || self.holds_fixed(pc0, goal, false) || self.holds_fixed(pc0, goal, true);
    }

    // Sound constant specialization: substituting `v == k` into facts and goal preserves entailment.
    fn holds_fixed(self: &mut Self, pc: &Vector<u32>, goal: u32, cases: bool) bool {
        if self.fixing || !self.ghost_fn {
            return false;
        }
        self.fixing = true;
        let lim = self.sv.limit;
        if cases {
            self.sv.limit = lim.min(self.sv.steps.saturating_add(FIX_CAP));
        }
        let ok = self.fixed_in(pc, goal, cases);
        self.sv.limit = lim;
        self.fixing = false;
        return ok;
    }

    fn fixed_in(self: &mut Self, pc: &Vector<u32>, goal: u32, cases: bool) bool {
        let mut args = Map::<u32, bool>::new();
        let mut gargs = Vector::<u32>::new();
        let mut direct = Map::<u32, bool>::new();
        direct.insert(goal, true);
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(self.tm.ts.len(), goal);
        for side in 0..2 {
            let mut left = FIX_TERMS as usize;
            for _k in 0..FIX_TERMS {
                let t = w.step(&mut left);
                if t == NONE {
                    break;
                }
                self.tm.operands(t, &mut w.ops);
                if self.tm.at(t).op == T_CALL && self.def_of.contains_key(&t) && self.sq_of(t) == 0 {
                    for j in 0..w.ops.len() {
                        args.insert(w.ops[j], true);
                        if side == 0 && !gargs.contains(&w.ops[j]) {
                            gargs.push(w.ops[j]);
                        }
                    }
                } else if side == 0 {
                    for j in 0..w.ops.len() {
                        direct.insert(w.ops[j], true);
                    }
                }
                w.stack.extend_copy(&w.ops);
            }
            if side == 0 {
                w.stack.clear_copy();
                w.stack.extend_copy(pc);
            }
        }
        let mut fix = Map::<u32, u32>::new();
        let mut parts = Vector::<u32>::new();
        for j in 0..pc.len() {
            parts.clear_copy();
            self.conjuncts(pc[j], &mut parts, 0);
            for q in 0..parts.len() {
                let e = self.tm.at(parts[q]);
                if e.op != T_EQ {
                    continue;
                }
                let (v, k) = if self.tm.at(e.b).op == T_INT {
                    (e.a, e.b)
                } else {
                    (e.b, e.a)
                };
                if self.tm.at(k).op == T_INT && self.tm.at(v).op != T_INT && args.contains_key(&v) {
                    fix.insert(v, k);
                }
            }
        }
        if !cases && fix.len() == 0 {
            return false;
        }
        let mut hyps = pc.clone();
        self.call_defs(goal, &mut hyps);
        if !cases {
            return self.with_fixed(&hyps, goal, &fix);
        }
        let mut tried: u32 = 0;
        for i in 0..gargs.len() {
            let v = gargs[i];
            let vx = self.tm.at(v);
            if tried >= FIX_VALUES || fix.contains_key(&v) || direct.contains_key(&v) || vx.op != T_VAR || vx.w <= W_BOOL || vx.w > 64 {
                continue;
            }
            let mut ks = Vector::<Num>::new();
            let w = self.tw1.get_mut();
            w.reset_epoch(self.tm.ts.len());
            w.stack.extend_copy(&hyps);
            let mut head: usize = 0;
            for _k in 0..FIX_TERMS {
                if head == w.stack.len() || ks.len() >= FIX_BOUNDS {
                    break;
                }
                let t = w.stack[head];
                head += 1;
                if w.has(t) {
                    continue;
                }
                w.mark(t);
                let x = self.tm.at(t);
                if x.op >= T_LT && x.op <= T_NE && (x.a == v || x.b == v) {
                    let c = self.tm.at(pick(x.a == v, x.b, x.a));
                    if c.op == T_INT && !ks.contains(self.tm.num_ref(&c)) {
                        let mut q = ks.len();
                        ks.push(self.tm.num(&c));
                        while q > 0 && ks[q] < ks[q - 1] {
                            ks.swap(q, q - 1);
                            q -= 1;
                        }
                    }
                }
                w.push_ops(&self.tm, t);
            }
            if ks.len() == 0 {
                continue;
            }
            tried += 1;
            let mut li = NONE;
            for q in 0..ks.len() {
                let kt = self.tm.int(ks[ks.len() - 1 - q], vx.w, vx.sg);
                let e = self.tm.cmp(T_LE, kt, v);
                if self.holds_within(&hyps, e, FIX_STEPS) {
                    li = (ks.len() - 1 - q) as u32;
                    break;
                }
            }
            let mut hj = NONE;
            for q in 0..ks.len() {
                if li == NONE || q < li as usize {
                    continue;
                }
                let kt = self.tm.int(ks[q], vx.w, vx.sg);
                let e = self.tm.cmp(T_LE, v, kt);
                if self.holds_within(&hyps, e, FIX_STEPS) {
                    hj = q as u32;
                    break;
                }
            }
            if hj == NONE || !(ks[hj as usize] - ks[li as usize] < wide(FIX_CASES)) {
                continue;
            }
            let lo = ks[li as usize];
            let hi = ks[hj as usize];
            let mut all = true;
            let mut c = lo;
            for _k in 0..FIX_CASES {
                if hi < c || !all {
                    break;
                }
                let ct = self.tm.int(c, vx.w, vx.sg);
                fix.insert(v, ct);
                all = self.with_fixed(&hyps, goal, &fix);
                c = c + Num::one();
            }
            let _ = fix.remove(&v);
            if all {
                return true;
            }
        }
        return false;
    }

    fn call_defs(self: &mut Self, goal: u32, hyps: &mut Vector<u32>) {
        let sc = self.ps.get_mut();
        sc.tw_begin_from(self.tm.ts.len(), hyps);
        sc.tw_stack.push(goal);
        let mut left = FIX_TERMS as usize;
        for _w in 0..FIX_TERMS as usize {
            let cur = sc.tw_step(&mut left);
            if cur == NONE {
                break;
            }
            if self.tm.at(cur).op == T_CALL {
                if let Some(d) = self.def_of.get(&cur) {
                    let f = self.defs[(*d) as usize];
                    push_uniq(hyps, f);
                    sc.tw_stack.push(f);
                }
            }
            self.tm.push_ops(cur, &mut sc.tw_stack);
        }
    }

    fn with_fixed(self: &mut Self, hyps: &Vector<u32>, goal: u32, fix0: &Map<u32, u32>) bool {
        let mut fix = fix0.clone();
        let mut g2 = goal;
        let mut pc2 = self.take_u32();
        pc2.reserve(hyps.len());
        let mut parts = self.take_u32();
        let mut memo = replace(&mut self.s_decide_memo, Map::<u32, u32>::new());
        for _r in 0..FIX_ROUNDS {
            memo.clear();
            g2 = self.subst_fixed(goal, &fix, &mut memo, 0);
            pc2.clear_copy();
            for j in 0..hyps.len() {
                let f = self.subst_fixed(hyps[j], &fix, &mut memo, 0);
                if self.tm.is_false(f) {
                    memo.clear();
                    self.s_decide_memo = memo;
                    self.put_u32(parts);
                    self.put_u32(pc2);
                    return true;
                }
                if !self.tm.is_true(f) {
                    pc2.push(f);
                }
            }
            let n = fix.len();
            for j in 0..pc2.len() {
                parts.clear_copy();
                self.conjuncts(pc2[j], &mut parts, 0);
                for q in 0..parts.len() {
                    let x = self.tm.at(parts[q]);
                    if x.op == T_EQ {
                        let (v, k) = pick(
                            self.tm.at(x.b).op == T_INT || self.tm.at(x.b).op == T_BOOL,
                            (x.a, x.b),
                            (x.b, x.a),
                        );
                        let kx = self.tm.at(k);
                        let vx = self.tm.at(v);
                        if (kx.op == T_INT && vx.op != T_INT || kx.op == T_BOOL && vx.op == T_CALL) && vx.op != T_BOOL {
                            fix.insert(v, k);
                        }
                    } else if x.op == T_CALL || x.op == T_NOT && self.tm.at(x.a).op == T_CALL {
                        let t = pick(x.op == T_CALL, parts[q], x.a);
                        fix.insert(t, self.tm.boolean(x.op == T_CALL));
                    }
                }
            }
            if fix.len() == n {
                break;
            }
        }
        memo.clear();
        self.s_decide_memo = memo;
        self.put_u32(parts);
        let ok = self.holds_at(&pc2, g2);
        self.put_u32(pc2);
        return ok;
    }

    fn subst_fixed(self: &mut Self, t: u32, fix: &Map<u32, u32>, memo: &mut Map<u32, u32>, depth: u32) u32 {
        if let Some(k) = fix.get(&t) {
            return *k;
        }
        if let Some(r) = memo.get(&t) {
            return *r;
        }
        let x = self.tm.at(t);
        if depth >= FIX_DEPTH || x.op == T_INT || x.op == T_BOOL || x.op == T_VAR {
            return t;
        }
        let mut r = t;
        if let Some(ch) = self.tm.choice_of(t) {
            let (c, a, b) = ch;
            let c2 = self.subst_fixed(c, fix, memo, depth + 1);
            let a2 = self.subst_fixed(a, fix, memo, depth + 1);
            let b2 = self.subst_fixed(b, fix, memo, depth + 1);
            if c2 != c || a2 != a || b2 != b {
                r = self.tm.choose(c2, a2, b2, x.w);
            }
        } else {
            if x.op >= T_ADD && x.op <= T_SHR && x.op != T_NEG || x.op >= T_LT && x.op <= T_NE && self.tm.at(x.a).w != W_OTHER || x.op == T_AND || x.op == T_OR || x.op == T_ORD {
                let a = self.subst_fixed(x.a, fix, memo, depth + 1);
                let b = self.subst_fixed(x.b, fix, memo, depth + 1);
                if a != x.a || b != x.b {
                    r = if x.op == T_AND {
                        self.tm.and(a, b)
                    } else if x.op == T_OR {
                        self.tm.or(a, b)
                    } else if x.op == T_ORD {
                        self.tm.ord(a, b, x.w, x.sg)
                    } else if x.op >= T_LT {
                        self.tm.cmp(x.op, a, b)
                    } else {
                        self.tm.arith(x.op, a, b, x.w, x.sg)
                    };
                }
            } else if x.op == T_NEG || x.op == T_BNOT || x.op == T_CAST || x.op == T_NOT || x.op == T_CLZ {
                let a = self.subst_fixed(x.a, fix, memo, depth + 1);
                if a != x.a {
                    r = if x.op == T_NOT {
                        self.tm.not(a)
                    } else if x.op == T_NEG {
                        self.tm.neg(a, x.w, x.sg)
                    } else if x.op == T_CLZ {
                        self.tm.clz(a, self.tm.num(&x).to_i64(), x.w, x.sg)
                    } else {
                        self.tm.unary(x.op, a, x.w, x.sg)
                    };
                }
            } else if x.op == T_CALL {
                let mut xs = Vector::<u32>::with_capacity(x.b as usize);
                let mut changed = false;
                for j in x.a..x.a + x.b {
                    let a0 = self.tm.args[j as usize];
                    let a = self.subst_fixed(a0, fix, memo, depth + 1);
                    changed = changed || a != a0;
                    xs.push(a);
                }
                if changed {
                    r = self.tm.call_k(self.tm.num(&x), &xs, x.w, x.sg);
                }
            }
        }
        if r != t {
            if let Some(k) = fix.get(&r) {
                r = *k;
            }
        }
        memo.insert(t, r);
        return r;
    }

    pub(module) fn held_goal(self: &mut Self, pc: &Vector<u32>, goal: u32) bool {
        let none = Vector::<u32>::new();
        return self.held_goal_in(pc, goal, &none);
    }

    fn held_goal_in(self: &mut Self, pc: &Vector<u32>, goal: u32, known: &Vector<u32>) bool {
        if self.held_depth > 0 {
            return false;
        }
        if let Some(c) = self.qof.get(&goal) {
            let ci = *c;
            let qc = &self.qclo[ci as usize];
            if (qc.quant().flags & ir::QF_EXISTS) != 0 || !self.al_free.contains(&true) {
                return false;
            }
            let lx = self.tm.at(qc.lo);
            let t = self.tm.var(lx.w, lx.sg);
            let f = self.instance(goal, ci, t);
            let e = *self.qinst_e.get(&(goal as u64 << 32 | t as u64)).unwrap();
            let mut k2 = self.take_u32();
            k2.extend_copy(known);
            k2.push(self.quant_range(ci, t));
            k2.push(f);
            let ok = self.held_goal_in(pc, e, &k2);
            self.put_u32(k2);
            return ok;
        }
        let mut extra = self.take_u32();
        extra.extend_copy(known);
        let mut g = goal;
        let mut parts = self.take_u32();
        if self.tm.at(goal).op == T_OR {
            let mut ors = self.take_u32();
            if !self.held_ors(goal, &mut ors) {
                self.put_u32(ors);
                self.put_u32(parts);
                self.put_u32(extra);
                return false;
            }
            g = NONE;
            for j in 0..ors.len() {
                parts.clear_copy();
                self.held_parts(ors[j], &mut parts, 0);
                if self.any_held(&parts) {
                    if g != NONE {
                        self.put_u32(ors);
                        self.put_u32(parts);
                        self.put_u32(extra);
                        return false;
                    }
                    g = ors[j];
                } else {
                    extra.push(self.tm.not(ors[j]));
                }
            }
            self.put_u32(ors);
            if g == NONE {
                self.put_u32(parts);
                self.put_u32(extra);
                return false;
            }
        }
        parts.clear_copy();
        self.held_parts(g, &mut parts, 0);
        let mut atoms = self.take_u32();
        for j in 0..parts.len() {
            atoms.push(self.held_of(parts[j]));
        }
        let mut any = false;
        for j in 0..atoms.len() {
            any = any || atoms[j] != NONE;
        }
        if !any {
            self.put_u32(atoms);
            self.put_u32(parts);
            self.put_u32(extra);
            return false;
        }
        let mut pc2 = self.take_u32();
        pc2.extend_copy(pc);
        pc2.extend_copy(&extra);
        self.held_depth += 1;
        let mut ok = true;
        for pass in 0..2u32 {
            for j in 0..parts.len() {
                if ok && atoms[j] != NONE == (pass == 0) {
                    ok = if pass == 0 {
                        self.held_kept(pc, parts[j], &extra)
                    } else {
                        self.holds(&pc2, parts[j])
                    };
                }
            }
        }
        self.held_depth -= 1;
        self.put_u32(pc2);
        self.put_u32(atoms);
        self.put_u32(parts);
        self.put_u32(extra);
        return ok;
    }

    pub(module) fn held_ors(self: &mut Self, goal: u32, ors: &mut Vector<u32>) bool {
        let mut stack: [u32; 65] = [0; 65];
        let mut sp: usize = 1;
        stack[0] = goal;
        for _k in 0..64 {
            if sp == 0 {
                return true;
            }
            sp -= 1;
            let t = stack[sp];
            let x = self.tm.at(t);
            if x.op == T_OR {
                stack[sp] = x.b;
                stack[sp + 1] = x.a;
                sp += 2;
            } else if x.op == T_AND && ors.contains(&self.tm.not(x.a)) {
                stack[sp] = x.b;
                sp += 1;
            } else {
                ors.push(t);
            }
        }
        return false;
    }

    fn held_parts(self: &mut Self, f: u32, out: &mut Vector<u32>, depth: u32) {
        let mut cs = Vector::<u32>::new();
        self.conjuncts(f, &mut cs, 0);
        let mut sub = Vector::<u32>::new();
        for j in 0..cs.len() {
            let c = cs[j];
            if depth < 4 && self.tm.at(c).op == T_CALL && self.held_of(c) == NONE {
                let b = self.def_body(c);
                if b != NONE && b != c && self.tm.at(b).op == T_AND {
                    sub.clear_copy();
                    self.held_parts(b, &mut sub, depth + 1);
                    if self.any_held(&sub) {
                        for q in 0..sub.len() {
                            if !out.contains(&sub[q]) {
                                out.push(sub[q]);
                            }
                        }
                        continue;
                    }
                }
            }
            if !out.contains(&c) {
                out.push(c);
            }
        }
    }

    fn any_held(self: &mut Self, fs: &Vector<u32>) bool {
        for j in 0..fs.len() {
            if self.held_of(fs[j]) != NONE {
                return true;
            }
        }
        return false;
    }

    pub(module) fn held_of(self: &mut Self, f: u32) u32 {
        let mut g = f;
        for _k in 0..4 {
            if self.held_p.contains_key(&g) {
                return g;
            }
            if self.tm.at(g).op != T_CALL {
                return NONE;
            }
            let b = self.def_body(g);
            if b == NONE || b == g {
                return NONE;
            }
            g = b;
        }
        return pick(self.held_p.contains_key(&g), g, NONE);
    }

    fn held_kept(self: &mut Self, pc: &Vector<u32>, goal: u32, extra: &Vector<u32>) bool {
        let mut hyps = extra.clone();
        let mut g = goal;
        for _k in 0..4 {
            if self.held_p.contains_key(&g) {
                break;
            }
            if self.tm.at(g).op != T_CALL {
                return false;
            }
            let d = match_def(&self.def_of, &self.defs, g);
            let b = self.def_body(g);
            if d == NONE || b == NONE || b == g {
                return false;
            }
            hyps.push(d);
            g = b;
        }
        if !self.held_p.contains_key(&g) {
            return false;
        }
        let mut ptrs = Vector::<u32>::new();
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(self.tm.ts.len(), g);
        let mut left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            if let Some(hp) = self.held_p.get(&t) {
                let p = (*hp >> 32) as u32;
                if !ptrs.contains(&p) {
                    ptrs.push(p);
                }
                let f = match_def(&self.def_of, &self.defs, t);
                if f != NONE && !hyps.contains(&f) {
                    hyps.push(f);
                    w.stack.push(f);
                }
                continue;
            }
            let x = self.tm.at(t);
            if x.op == T_AND || x.op == T_OR || x.op == T_NOT {
                w.push_ops(&self.tm, t);
            } else if (x.op == T_EQ || x.op == T_NE) && (self.held_by_ptr.contains_key(&x.a) || self.held_by_ptr.contains_key(
                &x.b,
            )) {
                if !ptrs.contains(&x.a) {
                    ptrs.push(x.a);
                }
                if !ptrs.contains(&x.b) {
                    ptrs.push(x.b);
                }
            }
        }
        self.kept_sizes(pc, g, &mut ptrs, &mut hyps);
        self.ptr_facts(pc, &ptrs, &mut hyps);
        w.reset_epoch(self.tm.ts.len());
        w.stack.extend_copy(&hyps);
        left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            let x = self.tm.at(t);
            if self.held_p.contains_key(&t) {
                self.tm.operands(t, &mut w.ops);
                for j in 1..w.ops.len() {
                    if let Some(d) = self.def_of.get(&w.ops[j]) {
                        let fd = self.defs[(*d) as usize];
                        if !hyps.contains(&fd) {
                            hyps.push(fd);
                        }
                    }
                }
            } else if x.op == T_AND || x.op == T_OR || x.op == T_NOT {
                w.push_ops(&self.tm, t);
            }
        }
        return self.capped(&hyps, goal);
    }

    fn kept_sizes(self: &mut Self, pc: &Vector<u32>, g: u32, ptrs: &mut Vector<u32>, hyps: &mut Vector<u32>) {
        let gp = (*self.held_p.get(&g).unwrap() >> 32) as u32;
        let gx = self.tm.at(g);
        let mut el = Vector::<u32>::new();
        self.elems_in(self.tm.args[(gx.a + 1) as usize], &mut el, 3);
        let mut parts = Vector::<u32>::new();
        for j in 0..pc.len() {
            self.conjuncts(pc[j], &mut parts, 0);
        }
        let mut got = Vector::<bool>::with_capacity(parts.len());
        for q in 0..parts.len() {
            let x = self.tm.at(parts[q]);
            let alias = x.op == T_EQ && (x.a == gp || x.b == gp);
            got.push(alias);
            if alias {
                let o = pick(x.a == gp, x.b, x.a);
                if !ptrs.contains(&o) {
                    ptrs.push(o);
                }
                if !hyps.contains(&parts[q]) {
                    hyps.push(parts[q]);
                }
            }
        }
        let mut near = Vector::<u32>::new();
        for _r in 0..2 {
            if el.len() == 0 {
                return;
            }
            let mut next = Vector::<u32>::new();
            for q in 0..parts.len() {
                let x = self.tm.at(parts[q]);
                if got[q] || x.op != T_EQ && x.op != T_NE && x.op != T_LT && x.op != T_LE {
                    continue;
                }
                near.clear();
                self.elems_in(parts[q], &mut near, 2);
                let mut hit = false;
                for i in 0..near.len() {
                    hit = hit || el.contains(&near[i]);
                }
                if hit {
                    got.set(q, true);
                    if !hyps.contains(&parts[q]) {
                        hyps.push(parts[q]);
                    }
                    for i in 0..near.len() {
                        if !el.contains(&near[i]) && !next.contains(&near[i]) {
                            next.push(near[i]);
                        }
                    }
                }
            }
            el = next;
        }
    }

    fn elems_in(self: &Self, t: u32, out: &mut Vector<u32>, depth: u32) {
        if self.sq_of(t) == SQ_AT {
            if !out.contains(&t) {
                out.push(t);
            }
            return;
        }
        if depth == 0 {
            return;
        }
        let mut ops = Vector::<u32>::new();
        self.tm.operands(t, &mut ops);
        for j in 0..ops.len() {
            self.elems_in(ops[j], out, depth - 1);
        }
    }

    pub(module) fn ptr_facts(self: &mut Self, pc: &Vector<u32>, ptrs: &Vector<u32>, hyps: &mut Vector<u32>) {
        for j in 0..pc.len() {
            let span = self.ensure_claims(pc[j]);
            let off = (span >> 32) as usize;
            let end = off + (span & 0xFFFFFFFFu64) as usize;
            let mut q = off;
            while q < end {
                let c0 = self.claims_pool[q];
                let c1 = self.claims_pool[q + 1];
                if ptrs.contains(&c1) && !hyps.contains(&c0) {
                    hyps.push(c0);
                }
                q += 2;
            }
            if self.on_ptrs(pc[j], ptrs) && !hyps.contains(&pc[j]) {
                hyps.push(pc[j]);
            }
        }
        for j in 0..ptrs.len() {
            if let Some(ds) = self.ptr_apart.get(&ptrs[j]) {
                for i in 0..ds.len() {
                    if !hyps.contains(&ds[i]) {
                        hyps.push(ds[i]);
                    }
                }
            }
        }
        let freed = self.al_free.contains(&true);
        self.elem_facts(pc, ptrs, hyps, freed);
    }

    fn pf_formula_equiv(self: &mut Self, h: u32, g: u32, depth: u32) bool {
        if h == g || self.pf.entails_eq(&self.tm, h, g, 0) {
            return true;
        }
        if depth >= 8 {
            return false;
        }
        let hx = self.tm.ref_at(h);
        let gx = self.tm.ref_at(g);
        let op = hx.op;
        if op != gx.op {
            return false;
        }
        let (ha, hb, ga, gb) = (hx.a, hx.b, gx.a, gx.b);
        if op == T_NOT {
            return self.pf_formula_equiv(ha, ga, depth + 1);
        }
        if op == T_LT || op == T_LE {
            return self.pf.entails_eq(&self.tm, ha, ga, 0) && self.pf.entails_eq(&self.tm, hb, gb, 0);
        }
        if op == T_EQ || op == T_NE {
            if self.tm.is_bool(ha) && self.tm.is_bool(ga) {
                return self.pf_formula_equiv(ha, ga, depth + 1) && self.pf_formula_equiv(hb, gb, depth + 1) || self.pf_formula_equiv(
                    ha,
                    gb,
                    depth + 1,
                ) && self.pf_formula_equiv(hb, ga, depth + 1);
            }
            return self.pf.entails_eq(&self.tm, ha, ga, 0) && self.pf.entails_eq(&self.tm, hb, gb, 0) || self.pf.entails_eq(
                &self.tm,
                ha,
                gb,
                0,
            ) && self.pf.entails_eq(&self.tm, hb, ga, 0);
        }
        if op == T_OR || op == T_AND {
            return self.pf_formula_equiv(ha, ga, depth + 1) && self.pf_formula_equiv(hb, gb, depth + 1) || self.pf_formula_equiv(
                ha,
                gb,
                depth + 1,
            ) && self.pf_formula_equiv(hb, ga, depth + 1);
        }
        return false;
    }

    pub(module) fn pf_body_implies(self: &mut Self, eh: u32, eg: u32) bool {
        if eh == eg || self.pf_formula_equiv(eh, eg, 0) {
            return true;
        }
        let mut h_parts = self.take_u32();
        let mut g_parts = self.take_u32();
        self.conjuncts(eh, &mut h_parts, 0);
        self.conjuncts(eg, &mut g_parts, 0);
        let mut ok = true;
        for gi in 0..g_parts.len() {
            let g = g_parts[gi];
            if self.pf.entails(&self.tm, g) {
                continue;
            }
            let mut matched = false;
            for hi in 0..h_parts.len() {
                if self.pf_formula_equiv(h_parts[hi], g, 0) {
                    matched = true;
                    break;
                }
            }
            if !matched {
                ok = false;
                break;
            }
        }
        self.put_u32(g_parts);
        self.put_u32(h_parts);
        return ok;
    }

    pub(module) const fn body_shares_call(self: &Self, eh: u32, eg: u32) bool {
        let gx = self.tm.ref_at(eg);
        if gx.op != T_CALL {
            return false;
        }
        let gk = gx.k_ix;
        let mut cur = eh;
        for _d in 0..8 {
            let hx = self.tm.ref_at(cur);
            if hx.op == T_CALL {
                return hx.k_ix == gk;
            }
            if hx.op == T_AND {
                if self.tm.ref_at(hx.a).op == T_CALL && self.tm.ref_at(hx.a).k_ix == gk {
                    return true;
                }
                cur = hx.b;
            } else {
                return false;
            }
        }
        return false;
    }

    pub(module) fn fill_stated_ix(self: &Self, pc: &Vector<u32>, n: usize, ix: &mut StatedIx) {
        ix.clear_for(self.tm.ts.len());
        for j in 0..n {
            ix.stack.push(NONE as u64 << 32 | pc[j] as u64);
            for _s in 0..STATED_PARTS {
                if ix.stack.len() == 0 {
                    break;
                }
                let e = ix.stack.pop().unwrap();
                let (call, t) = ((e >> 32) as u32, e as u32);
                ix.add_part(t);
                let x = self.tm.at(t);
                if x.op == T_AND {
                    ix.stack.push(call as u64 << 32 | x.b as u64);
                    ix.stack.push(call as u64 << 32 | x.a as u64);
                } else if x.op == T_EQ && call != NONE && (x.a == call || x.b == call) {
                    ix.stack.push(NONE as u64 << 32 | pick(x.a == call, x.b, x.a) as u64);
                } else if call == NONE && self.tflag(t, TF_HAS_DEF) {
                    if let Some(d) = self.def_of.get(&t) {
                        ix.stack.push(t as u64 << 32 | self.defs[(*d) as usize] as u64);
                    }
                }
            }
            ix.cs.clear_copy();
            self.conjuncts(pc[j], &mut ix.cs, 0);
            for q in 0..ix.cs.len() {
                let e = self.tm.at(ix.cs[q]);
                if e.op != T_EQ || !self.tm.is_bool(e.a) {
                    continue;
                }
                for w in 0usize..2 {
                    let (side, other) = pick(w == 0, (e.a, e.b), (e.b, e.a));
                    let prev = ix.eq_of(side);
                    let idx = ix.eq_val.len() as u32;
                    ix.eq_val.push(other);
                    ix.eq_next.push(prev);
                    ix.set_eq(side, idx);
                }
            }
        }
    }

    pub(module) fn bool_stated_in(self: &mut Self, ix: &StatedIx, c: u32, depth: u32) bool {
        if ix.has_part(c) {
            return true;
        }
        if depth >= BOOL_STATED {
            return false;
        }
        let cx = self.tm.at(c);
        if cx.op == T_AND {
            return self.bool_stated_in(ix, cx.a, depth) && self.bool_stated_in(ix, cx.b, depth);
        }
        if ix.eq_val.len() == 0 {
            return false;
        }
        let h0 = ix.eq_of(c);
        if h0 != NONE {
            let mut p = h0;
            for _ in 0..ix.eq_val.len() {
                if p == NONE {
                    break;
                }
                let o = ix.eq_val[p as usize];
                if o != c && self.bool_stated_in(ix, o, depth + 1) {
                    return true;
                }
                p = ix.eq_next[p as usize];
            }
        }
        let nc = self.tm.find_not(c);
        if nc != NONE {
            let h1 = ix.eq_of(nc);
            if h1 != NONE {
                let mut p = h1;
                for _ in 0..ix.eq_val.len() {
                    if p == NONE {
                        break;
                    }
                    let ov = ix.eq_val[p as usize];
                    let no = self.tm.find_not(ov);
                    let no2 = if no != NONE {
                        no
                    } else if ix.eq_of(ov) != NONE {
                        self.tm.not(ov)
                    } else {
                        NONE
                    };
                    if no2 != NONE && no2 != c && self.bool_stated_in(ix, no2, depth + 1) {
                        return true;
                    }
                    p = ix.eq_next[p as usize];
                }
            }
        }
        return false;
    }

    pub(module) fn bool_stated(self: &mut Self, pc: &Vector<u32>, c: u32, depth: u32) bool {
        if self.stated(pc, c) {
            return true;
        }
        if depth >= BOOL_STATED {
            return false;
        }
        let cx = self.tm.at(c);
        if cx.op == T_AND {
            return self.bool_stated(pc, cx.a, depth) && self.bool_stated(pc, cx.b, depth);
        }
        let nc = self.tm.not(c);
        let mut parts = Vector::<u32>::new();
        let mut alts = Vector::<u32>::new();
        for j in 0..pc.len() {
            parts.clear_copy();
            self.conjuncts(pc[j], &mut parts, 0);
            for q in 0..parts.len() {
                let e = self.tm.at(parts[q]);
                if e.op != T_EQ || !self.tm.is_bool(e.a) {
                    continue;
                }
                if e.a == c || e.b == c {
                    alts.push(pick(e.a == c, e.b, e.a));
                }
                if e.a == nc || e.b == nc {
                    let o = pick(e.a == nc, e.b, e.a);
                    alts.push(self.tm.not(o));
                }
            }
        }
        for j in 0..alts.len() {
            if alts[j] != c && self.bool_stated(pc, alts[j], depth + 1) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn names_in_term(self: &Self, t: u32, spec_only: bool) bool {
        let nt = self.tm.ts.len();
        let ps = unsafe &mut *self.ps.get();
        let mut nt_now: u16 = 0;
        let has_seqeqs = !spec_only && self.seqeqs.len() != 0;
        if has_seqeqs {
            if ps.nt_stamp.len() < nt {
                ps.nt_stamp.resize_default(nt);
                ps.nt_bits.resize_default(nt);
            }
            ps.nt_now = ps.nt_now.wrapping_add(1);
            if ps.nt_now == 0 {
                zero_vec(&mut ps.nt_stamp);
                ps.nt_now = 1;
            }
            nt_now = ps.nt_now;
            for q in 0..self.seqeqs.len() / 3 {
                let e = self.seqeqs[3 * q] as usize;
                if e < nt {
                    if ps.nt_stamp[e] == nt_now {
                        ps.nt_bits.set(e, ps.nt_bits[e] | 1u8);
                    } else {
                        ps.nt_stamp.set(e, nt_now);
                        ps.nt_bits.set(e, 1u8);
                    }
                }
                for j in 1usize..3 {
                    let a = self.view_arr(self.seqeqs[3 * q + j]);
                    if a != NONE && a as usize < nt {
                        let ai = a as usize;
                        if ps.nt_stamp[ai] == nt_now {
                            ps.nt_bits.set(ai, ps.nt_bits[ai] | 2u8);
                        } else {
                            ps.nt_stamp.set(ai, nt_now);
                            ps.nt_bits.set(ai, 2u8);
                        }
                    }
                }
            }
        }
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(nt, t);
        let mut left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            let x = w.step(&mut left);
            if x == NONE {
                return false;
            }
            if spec_only && self.tm.ref_at(x).w == W_OTHER && self.spec_leaves.contains_key(&x) {
                return true;
            }
            if !spec_only {
                let xk = self.sq_of(x);
                if has_seqeqs && x as usize < nt && ps.nt_stamp[x as usize] == nt_now && (ps.nt_bits[x as usize] & 1u8) != 0 || xk == SQ_AT || xk == SQ_DHAS || xk == SQ_DGET {
                    return true;
                }
                let xt = self.tm.ref_at(x);
                if has_seqeqs && xt.op == T_SEL && xt.a as usize < nt && ps.nt_stamp[xt.a as usize] == nt_now && (ps.nt_bits[xt.a as usize] & 2u8) != 0 {
                    return true;
                }
            }
            w.push_ops(&self.tm, x);
        }
        return false;
    }

    fn names_spec_seq(self: &Self, t: u32) bool {
        return self.names_in_term(t, true);
    }

    fn decide(self: &mut Self, pc: &Vector<u32>, t: u32, memo: &mut Map<u32, u32>, depth: u32) u32 {
        if depth >= DECIDE_DEPTH {
            return t;
        }
        if let Some(d) = memo.get(&t) {
            return *d;
        }
        let mut r = t;
        if let Some(e) = self.spec_leaves.get(&t) {
            let (st, n) = (*e >> 32, *e & 0xFFFFFFFFu64);
            for j in st..st + n {
                let l = self.spec_pool[j as usize];
                let (path, v) = ((l >> 32) as u32, (l & 0xFFFFFFFFu64) as u32);
                if self.tm.is_true(path) && n == 1 {
                    let dv = self.decide(pc, v, memo, depth + 1);
                    if dv != v {
                        r = dv;
                    }
                    break;
                }
                if self.bool_stated(pc, path, 0) {
                    r = self.decide(pc, v, memo, depth + 1);
                    break;
                }
            }
            memo.insert(t, r);
            return r;
        }
        let x = self.tm.at(t);
        if x.op == T_EQ && self.tm.at(x.a).w == W_OTHER {
            let a = self.decide(pc, x.a, memo, depth + 1);
            let b = self.decide(pc, x.b, memo, depth + 1);
            if a != x.a || b != x.b {
                r = self.tm.cmp(T_EQ, a, b);
                if let Some(ws) = self.seqw.get(&t) {
                    let ws0 = *ws;
                    let et = switch self.seqt.get(&t) {
                        Some(v) => *v,
                        None => TYPE_NONE as u64,
                    };
                    self.seq_ext(
                        r,
                        a,
                        b,
                        (ws0 >> 1) as u16,
                        (ws0 & 1) != 0,
                        (et >> 32) as ModuleId,
                        (et & 0xFFFFFFFFu64) as TypeId,
                    );
                }
                if let Some(ws) = self.dictw.get(&t) {
                    let d = *ws;
                    let kk = *self.dictk.get(&t).unwrap();
                    self.dict_ext(
                        (kk >> 32) as ModuleId,
                        (kk & 0xFFFFFFFFu64) as TypeId,
                        r,
                        a,
                        b,
                        (d >> 18) as u16,
                        (d & 0x20000) != 0,
                        (d >> 1 & 0xFFFF) as u16,
                        (d & 1) != 0,
                    );
                }
            }
        } else if x.op == T_AND || x.op == T_OR {
            let a = self.decide(pc, x.a, memo, depth + 1);
            let b = self.decide(pc, x.b, memo, depth + 1);
            if a != x.a || b != x.b {
                r = if x.op == T_AND {
                    self.tm.and(a, b)
                } else {
                    self.tm.or(a, b)
                };
            }
        } else if x.op == T_NOT {
            let a = self.decide(pc, x.a, memo, depth + 1);
            if a != x.a {
                r = self.tm.not(a);
            }
        } else if x.op == T_EQ || x.op == T_NE || x.op == T_LE || x.op == T_LT || x.op == T_ADD || x.op == T_SUB {
            let a = self.decide(pc, x.a, memo, depth + 1);
            let b = self.decide(pc, x.b, memo, depth + 1);
            if a != x.a || b != x.b {
                r = if x.op == T_ADD || x.op == T_SUB {
                    self.tm.arith(x.op, a, b, x.w, x.sg)
                } else {
                    self.tm.cmp(x.op, a, b)
                };
            }
        } else {
            let op = self.sq_of(t);
            if op == SQ_LEN || op == SQ_AT {
                let s0 = self.tm.args[x.a as usize];
                let sv = self.decide(pc, s0, memo, depth + 1);
                if sv != s0 {
                    r = if op == SQ_LEN {
                        self.seq_len(sv)
                    } else {
                        self.seq_at(sv, self.tm.args[(x.a + 1) as usize], x.w, x.sg)
                    };
                }
            } else if op == SQ_CAT || op == SQ_PUSH || op == SQ_SUB || op == SQ_UPD {
                let mut xs = Vector::<u32>::new();
                let mut changed = false;
                for j in x.a..x.a + x.b {
                    let a0 = self.tm.args[j as usize];
                    let a = self.decide(pc, a0, memo, depth + 1);
                    changed = changed || a != a0;
                    xs.push(a);
                }
                if changed {
                    r = self.seq_make(op, &xs);
                }
            }
        }
        memo.insert(t, r);
        return r;
    }

    fn holds_at(self: &mut Self, pc_in: &Vector<u32>, goal: u32) bool {
        self.parts = 0;
        self.sv.want.clear();
        self.sv.want_via.clear();
        let mut all_parts = self.take_u32();
        let ok = if !self.inv_goal && self.has_seq_term && pc_in.len() != 0 {
            let mut pc_ext = self.take_u32();
            self.goal_seq_facts(pc_in, goal, &mut pc_ext);
            let r = if pc_ext.len() != 0 {
                let mut full = self.take_u32();
                full.extend_copy(pc_in);
                full.extend_copy(&pc_ext);
                let r2 = self.holds_at_body(&full, goal, &mut all_parts);
                self.put_u32(full);
                r2
            } else {
                self.holds_at_body(pc_in, goal, &mut all_parts)
            };
            self.put_u32(pc_ext);
            r
        } else {
            self.holds_at_body(pc_in, goal, &mut all_parts)
        };
        self.put_u32(all_parts);
        return ok;
    }

    // Top-level VC discharge driver for `pc0 |- goal`: stages fast structural shortcuts (invariant
    // filtering, sequence extensionality, AND/OR splitting) around `holds_in`, then runs demand-driven
    // unfolding (`sv.want`), pointer-disjointness injection, and congruence lemmas on solver misses.
    fn holds_at_body(self: &mut Self, pc0: &Vector<u32>, goal: u32, all_parts: &mut Vector<u32>) bool {
        // Phase 1: pre-filtering (goal witnesses, invariant/seq-extensionality fast paths, boolean goal splits).
        if self.seqwit.len() != 0 {
            self.goal_witnesses(goal);
        }
        let mut have_parts = false;
        if !self.facts_only && !self.inv_goal && !self.noinv && self.has_inv_term && !self.names_inv(goal) {
            self.pc_conjuncts(pc0, all_parts, &mut have_parts);
            let mut few = self.take_u32();
            for q in 0..all_parts.len() {
                if !self.names_inv(all_parts[q]) {
                    few.push(all_parts[q]);
                }
            }
            if few.len() < all_parts.len() {
                self.noinv = true;
                let ok = self.holds_in_at(&few, goal, NOINV_STEPS);
                self.noinv = false;
                self.parts = 0;
                self.put_u32(few);
                if ok {
                    return true;
                }
            } else {
                self.put_u32(few);
            }
        }
        if self.inv_goal && self.inv_split < 2 && self.tm.at(goal).op == T_CALL {
            let d = match_def(&self.def_of, &self.defs, goal);
            let body = if d == NONE {
                NONE
            } else {
                self.def_body_of(d, goal)
            };
            if body != NONE {
                let mut parts = self.take_u32();
                self.conjuncts(body, &mut parts, 0);
                if parts.len() > 1 {
                    self.inv_split += 1;
                    let mut all = true;
                    for q in 0..parts.len() {
                        if all && !self.holds(pc0, parts[q]) {
                            all = false;
                        }
                    }
                    self.inv_split -= 1;
                    self.parts = 0;
                    self.put_u32(parts);
                    if all {
                        return true;
                    }
                } else {
                    self.put_u32(parts);
                }
            }
        }
        if (self.inv_goal || self.names_inv(goal)) && self.seqeqs.len() != 0 && !self.names_seq_eq(goal, 0) {
            self.pc_conjuncts(pc0, all_parts, &mut have_parts);
            let mut few = self.take_u32();
            for q in 0..all_parts.len() {
                if !self.names_seq_eq(all_parts[q], 0) {
                    few.push(all_parts[q]);
                }
            }
            let ok = few.len() < all_parts.len() && self.holds_in_at(&few, goal, NOSEQ_STEPS);
            self.put_u32(few);
            if ok {
                return true;
            }
            self.parts = 0;
        }
        // Phase 2: sequence-equality rewriting when `goal` mentions `seq_eq`.
        if self.names_seq_eq(goal, 0) && pc0.len() != 0 {
            self.pc_conjuncts(pc0, all_parts, &mut have_parts);
            let mut eqs = self.take_u32();
            for q in 0..all_parts.len() {
                let p = all_parts[q];
                if self.tm.at(p).op == T_EQ && self.names_seq_eq(p, 0) && !eqs.contains(&p) {
                    eqs.push(p);
                }
            }
            let ok = eqs.len() != 0 && self.capped_at(&eqs, goal, SEQ_CONG_STEPS);
            self.put_u32(eqs);
            if ok {
                return true;
            }
        }
        if self.names_seq_eq(goal, 0) && pc0.len() != 0 {
            let none = Vector::<u32>::new();
            let lim = self.sv.limit;
            self.sv.limit = lim.min(self.sv.steps.saturating_add(SEQ_DEFS_STEPS));
            let mut ok = self.holds_in(&none, goal);
            if !ok {
                self.parts = 0;
                let mut near = self.take_u32();
                self.near_atoms_into(goal, pc0, false, &mut near);
                if near.len() != 0 && !self.within_terms(pc0, &near) {
                    self.sv.limit = lim.min(self.sv.steps.saturating_add(SEQ_NEAR_STEPS));
                    ok = self.holds_in(&near, goal);
                }
                self.put_u32(near);
            }
            self.sv.limit = lim;
            self.parts = 0;
            if ok {
                return true;
            }
        }
        let g0 = self.tm.at(goal).op;
        if !self.facts_only && (g0 == T_OR || g0 == T_AND) && !self.in_cong && self.sv.steps < self.sv.limit && self.steps + self.sv.steps <= self.budget {
            self.in_cong = true;
            let eqs = self.stated_congruence(pc0, goal);
            self.in_cong = false;
            if eqs.len() != 0 {
                let mut pc1 = self.take_u32();
                pc1.extend_copy(pc0);
                pc1.extend_copy(&eqs);
                self.parts = 0;
                let ok = self.holds_in(&pc1, goal);
                self.put_u32(pc1);
                if ok {
                    return true;
                }
                self.parts = 0;
            }
        }
        let seq_first = self.seqeqs.len() != 0 && self.sv.steps < self.sv.limit && self.steps + self.sv.steps <= self.budget && self.reads_seq_side(
            goal,
        );
        if seq_first {
            if self.seq_stage(pc0, goal) {
                return true;
            }
            self.parts = 0;
        }
        self.sv.want.clear();
        // Phase 3: primary `holds_in` discharge, followed by pointer-pair separation injection on miss.
        self.sv.want_via.clear();
        if self.holds_in(pc0, goal) {
            return true;
        }
        if self.sv.steps >= self.sv.limit {
            return false;
        }
        if !self.facts_only {
            let mut inj = self.take_u32();
            self.ptr_pairs_into(pc0, goal, &mut inj);
            if inj.len() != 0 {
                let mut pc2 = self.take_u32();
                pc2.extend_copy(pc0);
                for j in 0..inj.len() / 2 {
                    if self.sv.steps >= self.sv.limit || self.steps + self.sv.steps > self.budget {
                        break;
                    }
                    if self.holds_in(pc0, inj[2 * j]) {
                        pc2.push(inj[2 * j + 1]);
                    }
                }
                let ok = pc2.len() != pc0.len() && self.holds_in(&pc2, goal);
                self.put_u32(pc2);
                self.put_u32(inj);
                if ok {
                    return true;
                }
            } else {
                self.put_u32(inj);
            }
        }
        // Phase 4: demand-driven spec unfolding (`sv.want`), `owns`-version bridging, and stated congruence fallback.
        if self.sv.want.len() != 0 && self.sv.steps < self.sv.limit && self.steps + self.sv.steps <= self.budget {
            let mut pc1 = self.take_u32();
            pc1.extend_copy(pc0);
            for _r in 0..WANT_ROUNDS {
                if self.sv.want.len() == 0 || self.sv.steps >= self.sv.limit || self.steps + self.sv.steps > self.budget {
                    break;
                }
                let w = replace(&mut self.sv.want, Vector::<u64>::new());
                let via = replace(&mut self.sv.want_via, Vector::<u32>::new());
                let n0 = pc1.len();
                self.expand_want(&w, &via, &mut pc1);
                self.parts = 0;
                if pc1.len() == n0 {
                    break;
                }
                if self.holds_staged(&pc1, goal) {
                    self.put_u32(pc1);
                    return true;
                }
            }
            self.put_u32(pc1);
        }
        if !self.facts_only && self.ov_had.len() != 0 && self.sv.steps < self.sv.limit && self.steps + self.sv.steps <= self.budget && self.names_held(
            goal,
        ) {
            let mut pc1 = self.take_u32();
            pc1.extend_copy(pc0);
            pc1.extend_copy(&self.ov_had);
            self.parts = 0;
            let ok = self.holds_staged(&pc1, goal);
            self.put_u32(pc1);
            if ok {
                return true;
            }
        }
        if !self.facts_only && self.sv.steps < self.sv.limit && self.steps + self.sv.steps <= self.budget && !self.in_cong {
            self.in_cong = true;
            let eqs = self.call_congruence(pc0, goal);
            self.in_cong = false;
            if eqs.len() != 0 {
                let mut pc1 = self.take_u32();
                pc1.extend_copy(pc0);
                pc1.extend_copy(&eqs);
                self.parts = 0;
                let ok = self.holds_in(&pc1, goal);
                self.put_u32(pc1);
                if ok {
                    return true;
                }
            }
        }
        if !seq_first && self.seqeqs.len() != 0 && self.sv.steps < self.sv.limit && self.steps + self.sv.steps <= self.budget && self.names_seq(
            goal,
        ) && self.seq_stage(pc0, goal) {
            return true;
        }
        if !self.facts_only && !self.inv_goal && self.inv_split == 0 && !self.in_cong && !self.qvalue_big.is_empty() && self.sv.steps < self.sv.limit && self.steps + self.sv.steps <= self.budget {
            self.pc_conjuncts(pc0, all_parts, &mut have_parts);
            let mut extra = self.take_u32();
            for q in 0..all_parts.len() {
                if let Some(qv) = self.qvalue_big.get(&all_parts[q]) {
                    if !pc0.contains(qv) && !extra.contains(qv) {
                        extra.push(*qv);
                    }
                }
            }
            if extra.len() != 0 {
                let mut pc1 = self.take_u32();
                pc1.extend_copy(pc0);
                pc1.extend_copy(&extra);
                self.parts = 0;
                let ok = self.holds_in(&pc1, goal);
                self.put_u32(pc1);
                self.put_u32(extra);
                if ok {
                    return true;
                }
            } else {
                self.put_u32(extra);
            }
        }
        return false;
    }

    fn pc_conjuncts(self: &Self, pc: &Vector<u32>, out: &mut Vector<u32>, done: &mut bool) {
        if *done {
            return;
        }
        *done = true;
        for j in 0..pc.len() {
            self.conjuncts(pc[j], out, 0);
        }
    }

    fn expand_want(self: &mut Self, w: &Vector<u64>, via: &Vector<u32>, out: &mut Vector<u32>) {
        for j in 0..w.len() {
            let (t, s2) = ((w[j] >> 32) as u32, (w[j] & 0xFFFFFFFFu64) as u32);
            let x = self.tm.at(t);
            if x.op == T_SEL && via[j] != NONE {
                let vx = self.tm.at(via[j]);
                let n = self.tm.args[(vx.a + 1) as usize];
                let k = self.key_int(x.b);
                if k == NONE {
                    continue;
                }
                let e = self.seq_at(s2, k, x.w, x.sg);
                let z = self.tm.int(Num::zero(), W_INT, true);
                let inr = self.tm.and(self.tm.cmp(T_LE, z, k), self.tm.cmp(T_LT, k, n));
                let g = self.tm.and(self.tm.cmp(T_EQ, via[j], s2), inr);
                out.push(self.imp(g, self.tm.cmp(T_EQ, t, e)));
                if let Some(d) = self.def_of.get(&e) {
                    out.push(self.defs[(*d) as usize]);
                }
                continue;
            }
            if x.op == T_SEL {
                let raw = self.tm.make0(T_SEL, s2, x.b, x.w, x.sg);
                let v = self.sel(s2, x.b, x.w, x.sg);
                if v != raw {
                    out.push(self.tm.cmp(T_EQ, raw, v));
                }
                if let Some(d) = self.def_of.get(&v) {
                    out.push(self.defs[(*d) as usize]);
                }
                continue;
            }
            let op = self.sq_of(s2);
            if op != SQ_PUSH && op != SQ_UPD && op != SQ_SUB && op != SQ_CAT && op != SQ_VIEWA && op != SQ_FILL && op != SQ_EMPTY {
                continue;
            }
            if self.sq_of(t) == SQ_LEN {
                let raw = self.sq1(SQ_LEN, s2, W_NAT, false);
                let v = self.seq_len(s2);
                if v != raw {
                    out.push(self.tm.cmp(T_EQ, raw, v));
                }
                if let Some(d) = self.def_of.get(&v) {
                    out.push(self.defs[(*d) as usize]);
                }
                continue;
            }
            let i = self.tm.args[(x.a + 1) as usize];
            let raw = self.sq2(SQ_AT, s2, i, x.w, x.sg);
            let v = self.seq_at(s2, i, x.w, x.sg);
            if v != raw {
                out.push(self.tm.cmp(T_EQ, raw, v));
            }
            if let Some(d) = self.def_of.get(&v) {
                out.push(self.defs[(*d) as usize]);
            }
        }
    }

    fn seq_stage(self: &mut Self, pc0: &Vector<u32>, goal: u32) bool {
        let mut seqf = self.take_u32();
        for j in 0..pc0.len() {
            if self.names_seq(pc0[j]) {
                seqf.push(pc0[j]);
            }
        }
        let mut few = self.take_u32();
        self.near_atoms_into(goal, pc0, false, &mut few);
        let mut near = self.take_u32();
        self.cone_into(goal, &seqf, &mut near);
        self.put_u32(seqf);
        for j in 0..near.len() {
            if !few.contains(&near[j]) {
                few.push(near[j]);
            }
        }
        self.put_u32(near);
        self.add_defs(goal, &mut few);
        self.seq_inst = true;
        let _ = self.instantiate(goal, &mut few, QI_TRIG);
        self.seq_inst = false;
        let ok = self.capped_at(&few, goal, SEQ_STEPS);
        self.put_u32(few);
        return ok;
    }

    fn reads_seq_side(self: &Self, t: u32) bool {
        let nt = self.tm.ts.len();
        let ps = unsafe &mut *self.ps.get();
        if ps.na_lits_stamp.len() < nt {
            vec_grow_zero_u16(&mut ps.na_lits_stamp, nt);
            vec_grow_zero_u32(&mut ps.na_lits_val, nt);
        }
        ps.na_lits_now = ps.na_lits_now.wrapping_add(1);
        if unlikely(ps.na_lits_now == 0) {
            zero_vec(&mut ps.na_lits_stamp);
            ps.na_lits_now = 1;
        }
        let now = ps.na_lits_now;
        for q in 0..self.seqeqs.len() / 3 {
            ps.na_lits_stamp.set(self.seqeqs[3 * q + 1] as usize, now);
            ps.na_lits_stamp.set(self.seqeqs[3 * q + 2] as usize, now);
        }
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(nt, t);
        let mut left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            let x = w.step(&mut left);
            if x == NONE {
                return false;
            }
            let xk = self.sq_of(x);
            if xk == SQ_AT {
                let s = self.tm.args[self.tm.at(x).a as usize] as usize;
                if s < ps.na_lits_stamp.len() && ps.na_lits_stamp[s] == now {
                    return true;
                }
            }
            w.push_ops(&self.tm, x);
        }
        return false;
    }

    fn call_congruence(self: &mut Self, pc: &Vector<u32>, goal: u32) Vector<u32> {
        let mut out = Vector::<u32>::new();
        let mut roots = self.take_u32();
        roots.extend_copy(pc);
        self.add_defs(goal, &mut roots);
        roots.push(goal);
        let mut calls = self.take_u32();
        {
            let sc = self.ps.get_mut();
            sc.tw_begin_from(self.tm.ts.len(), &roots);
            let mut left = CONG_NODES as usize;
            for _w in 0..CONG_NODES as usize {
                let cur = sc.tw_step(&mut left);
                if cur == NONE {
                    break;
                }
                let x = self.tm.at(cur);
                if x.op == T_CALL && x.w == W_BOOL && !self.def_of.contains_key(&cur) {
                    calls.push(cur);
                }
                self.tm.push_ops(cur, &mut sc.tw_stack);
            }
        }
        let mut xa = self.take_u32();
        let mut xb = self.take_u32();
        let mut tried: u32 = 0;
        for i in 0..calls.len() {
            for j in i + 1..calls.len() {
                let (a, b) = (self.tm.at(calls[i]), self.tm.at(calls[j]));
                if self.tm.num(&a) != self.tm.num(&b) || tried >= CONG_PAIRS {
                    continue;
                }
                xa.clear_copy();
                xb.clear_copy();
                self.tm.operands(calls[i], &mut xa);
                self.tm.operands(calls[j], &mut xb);
                if xa.len() != xb.len() {
                    continue;
                }
                tried += 1;
                let mut all = true;
                for q in 0..xa.len() {
                    if all && xa[q] != xb[q] {
                        let e = self.tm.cmp(T_EQ, xa[q], xb[q]);
                        all = self.holds_within(&roots, e, STAGE_STEPS);
                    }
                }
                if all {
                    out.push(self.tm.cmp(T_EQ, calls[i], calls[j]));
                }
            }
        }
        self.put_u32(xb);
        self.put_u32(xa);
        self.put_u32(calls);
        self.put_u32(roots);
        return out;
    }

    // Synthesizes congruence equalities (`f(a...) == f(b...)`) between opaque `T_CALL` terms appearing
    // in `goal` and stated calls in `pc` whose arguments are provably equal under `pc` (bounded by `CONG_PAIRS`).
    fn stated_congruence(self: &mut Self, pc: &Vector<u32>, goal: u32) Vector<u32> {
        // Phase 1: extract stated positive/equality call terms from `pc`.
        let mut out = Vector::<u32>::new();
        let mut stated = self.take_u32();
        let mut all_parts = self.take_u32();
        let mut parts = self.take_u32();
        let mut stated_in = Vector::<bool>::new();
        self.sc_fseen.clear();
        let mut fstack = self.take_u64();
        let mut fops = self.take_u32();
        for j in 0..pc.len() {
            parts.clear_copy();
            self.conjuncts(pc[j], &mut parts, 0);
            for q in 0..parts.len() {
                fstack.clear_copy();
                fstack.push(parts[q] as u64 << 1);
                for _k in 0..OP_TERMS * 4 {
                    if fstack.len() == 0 {
                        break;
                    }
                    let e = fstack.pop().unwrap();
                    if !self.sc_fseen.insert_if_new(e, 1) {
                        continue;
                    }
                    let t = (e >> 1) as u32;
                    let x = self.tm.at(t);
                    if x.op == T_CALL && x.w == W_BOOL {
                        if !stated.contains(&t) {
                            stated.push(t);
                            stated_in.push((e & 1) != 0);
                        }
                    } else if x.op == T_AND || x.op == T_OR || x.op == T_NOT {
                        let inner = e & 1 | pick(x.op == T_AND, 0u64, 1u64);
                        self.tm.operands(t, &mut fops);
                        for o in 0..fops.len() {
                            fstack.push(fops[o] as u64 << 1 | inner);
                        }
                    }
                }
            }
            all_parts.extend_copy(&parts);
        }
        if stated.len() == 0 {
            self.put_u32(stated);
            self.put_u32(all_parts);
            self.put_u32(parts);
            self.put_u64(fstack);
            self.put_u32(fops);
            return out;
        }
        let mut calls = self.take_u32();
        let mut calls_in = Vector::<bool>::new();
        self.sc_seen.clear();
        fstack.clear_copy();
        // Phase 2: walk `goal` subterms (bounded by `OP_TERMS * 4`) to gather target `T_CALL` applications.
        fstack.push(goal as u64 << 1);
        for _k in 0..OP_TERMS * 4 {
            if fstack.len() == 0 {
                break;
            }
            let e = fstack.pop().unwrap();
            if !self.sc_seen.insert_if_new(e, 1) {
                continue;
            }
            let t = (e >> 1) as u32;
            let x = self.tm.at(t);
            if x.op == T_CALL && x.w == W_BOOL {
                calls.push(t);
                calls_in.push((e & 1) != 0);
            } else {
                let inner = e & 1 | pick(x.op == T_OR || x.op == T_NOT, 1u64, 0u64);
                self.tm.operands(t, &mut fops);
                for o in 0..fops.len() {
                    fstack.push(fops[o] as u64 << 1 | inner);
                }
            }
        }
        self.sc_proved.clear();
        let mut tried: u32 = 0;
        let mut xa = self.take_u32();
        let mut xb = self.take_u32();
        let mut keys = self.take_u32();
        // Phase 3: pair matching-key calls (`calls[i]` vs `stated[j]`), prove argument equality, and emit congruences.
        let mut sel = self.take_u32();
        for i in 0..calls.len() {
            if simd_contains_u32(&stated, calls[i]) {
                continue;
            }
            for j in 0..stated.len() {
                let (a, b) = (self.tm.at(calls[i]), self.tm.at(stated[j]));
                if self.tm.num(&a) != self.tm.num(&b) || tried >= CONG_PAIRS || stated_in[j] && !calls_in[i] {
                    continue;
                }
                self.tm.operands(calls[i], &mut xa);
                self.tm.operands(stated[j], &mut xb);
                let xlen = xa.len();
                if xlen != xb.len() {
                    continue;
                }
                let mut diff = NONE;
                let mut ndiff: u32 = 0;
                let mut q: usize = 0;
                if xlen >= 4 {
                    let xas = xa.as_slice();
                    let xbs = xb.as_slice();
                    let zero4 = Simd::<u32, 4>::splat(0);
                    while q + 4 <= xlen {
                        let va = simd::load::<u32, 4>(xas, q);
                        let vb = simd::load::<u32, 4>(xbs, q);
                        let mut m = (va ^ vb).not_equal(zero4).to_bits();
                        while m != 0 {
                            let lane = m.trailing_zeros();
                            diff = (q + lane) as u32;
                            ndiff += 1;
                            m &= m - 1;
                        }
                        if ndiff > 1 {
                            break;
                        }
                        q += 4;
                    }
                }
                if ndiff <= 1 {
                    while q < xlen {
                        if xa[q] != xb[q] {
                            diff = q as u32;
                            ndiff += 1;
                        }
                        q += 1;
                    }
                }
                if ndiff != 1 {
                    continue;
                }
                tried += 1;
                let e = self.tm.cmp(T_EQ, xa[diff as usize], xb[diff as usize]);
                let ek = e as u64;
                let ok_eq = switch self.sc_proved.get(&ek) {
                    Some(v) => *v != 0,
                    None => {
                        keys.clear_copy();
                        for side in 0..2 {
                            let o = pick(side == 0, xa[diff as usize], xb[diff as usize]);
                            keys.push(o);
                            self.tm.operands(o, &mut fops);
                            for q in 0..fops.len() {
                                let op = self.tm.at(fops[q]).op;
                                if op != T_INT && op != T_BOOL {
                                    keys.push(fops[q]);
                                }
                            }
                        }
                        sel.clear_copy();
                        for q in 0..all_parts.len() {
                            let mut named = false;
                            for k in 0..keys.len() {
                                if self.mentions(all_parts[q], keys[k]) {
                                    named = true;
                                    break;
                                }
                            }
                            if named {
                                sel.push(all_parts[q]);
                            }
                        }
                        let bits = self.names_bit_op(e);
                        let ok = sel.len() != 0 && sel.len() < all_parts.len() && self.capped_bits(
                            &sel,
                            e,
                            OWN_STEPS,
                            bits,
                        ) || self.capped_bits(pc, e, STATED_CONG_STEPS, bits);
                        self.sc_proved.insert(ek, ok as u32);
                        ok
                    },
                };
                if ok_eq {
                    out.push(self.tm.cmp(T_EQ, calls[i], stated[j]));
                }
            }
        }
        self.put_u32(stated);
        self.put_u32(all_parts);
        self.put_u32(parts);
        self.put_u64(fstack);
        self.put_u32(fops);
        self.put_u32(calls);
        self.put_u32(xa);
        self.put_u32(xb);
        self.put_u32(keys);
        self.put_u32(sel);
        return out;
    }

    fn goal_witnesses(self: &mut Self, goal: u32) {
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(self.tm.ts.len(), goal);
        let mut left = (LIN_MAX * 16) as usize;
        for _s in 0..LIN_MAX * 16 {
            let x = w.step(&mut left);
            if x == NONE {
                return;
            }
            if let Some(f) = self.seqwit.get(&x) {
                let wf = *f;
                let _ = self.seqwit.remove(&x);
                self.anchor(x, wf);
            }
            w.push_ops(&self.tm, x);
        }
    }

    fn holds_staged(self: &mut Self, pc0: &Vector<u32>, goal: u32) bool {
        return self.holds_in_at(pc0, goal, STAGE_STEPS);
    }

    fn holds_in_at(self: &mut Self, pc0: &Vector<u32>, goal: u32, steps: u32) bool {
        let lim = self.sv.limit;
        self.sv.limit = lim.min(self.sv.steps.saturating_add(steps));
        let ok = self.holds_in(pc0, goal);
        self.sv.limit = lim;
        return ok;
    }

    const fn eqv_pair(self: &Self, a: u32, b: u32) bool {
        if !self.tflag(a, TF_EQV) || !self.tflag(b, TF_EQV) {
            return false;
        }
        let (x, y) = (self.tm.at(a), self.tm.at(b));
        return x.op == T_CALL && y.op == T_CALL && self.tm.num(&x) == self.tm.num(&y) && x.b == 2 && y.b == 2 && self.tm.args[x.a as usize] == self.tm.args[(y.a + 1) as usize] && self.tm.args[(x.a + 1) as usize] == self.tm.args[y.a as usize];
    }

    fn holds_in(self: &mut Self, pc0: &Vector<u32>, goal: u32) bool {
        if self.stated(pc0, goal) || self.vacuous(goal, false) || self.tm.at(goal).op == T_NOT && self.vacuous(
            self.tm.at(goal).a,
            true,
        ) {
            return true;
        }
        if self.lazy_eager_n != 0 {
            self.materialize_eager_lazy();
        }
        if self.sv.steps >= self.sv.limit {
            return false;
        }
        let g = self.tm.at(goal);
        if g.op == T_AND {
            if self.eqv_pair(g.a, g.b) {
                return self.holds_in(pc0, g.a) || self.holds_in(pc0, g.b);
            }
            return self.holds_in(pc0, g.a) && self.holds_in(pc0, g.b);
        }
        if g.op == T_OR && self.parts < SPLIT_PARTS {
            let (x, y) = if self.tm.at(g.b).op == T_AND {
                (g.a, g.b)
            } else {
                (g.b, g.a)
            };
            let yt = self.tm.at(y);
            if yt.op == T_AND {
                self.parts += 1;
                let l = self.tm.or(x, yt.a);
                let r = self.tm.or(x, yt.b);
                return self.holds_in(pc0, l) && self.holds_in(pc0, r);
            }
        }
        if self.tm.is_true(goal) {
            return true;
        }
        let mut own = self.take_u32();
        let mut core = self.take_u32();
        let mut withdefs = self.take_u32();
        let ok = self.holds_in_body(pc0, goal, g.op, g.a, g.b, &mut own, &mut core, &mut withdefs);
        self.put_u32(withdefs);
        self.put_u32(core);
        self.put_u32(own);
        return ok;
    }

    fn eq_needs_unfold(self: &mut Self, pc0: &Vector<u32>, g_a: u32, g_b: u32) bool {
        if self.defs.len() == 0 || self.qclo.len() != 0 || self.soft_check_k != 0 || self.noinv {
            return false;
        }
        let da = self.tm.ref_at(g_a).op == T_CALL && self.def_of.contains_key(&g_a);
        let db = self.tm.ref_at(g_b).op == T_CALL && self.def_of.contains_key(&g_b);
        if !da && !db {
            return false;
        }
        let w = self.tw1.get_mut();
        w.reset_epoch(self.tm.ts.len());
        w.stack.extend_copy(pc0);
        let mut left = (LIN_MAX * 4) as usize;
        for _k in 0..LIN_MAX * 4 {
            let t = w.step(&mut left);
            if t == NONE {
                break;
            }
            w.push_ops(&self.tm, t);
        }
        if left == 0 && w.stack.len() != 0 {
            return false;
        }
        return da && !w.has(g_a) || db && !w.has(g_b);
    }

    fn prune_def_pf(self: &mut Self, f: u32, depth: u32) u32 {
        let x = self.tm.at(f);
        if depth >= PRUNE_DEPTH || x.op != T_OR && x.op != T_AND {
            return f;
        }
        let a = self.prune_def_pf(x.a, depth + 1);
        let b = self.prune_def_pf(x.b, depth + 1);
        if x.op == T_AND {
            if self.pf.entails(&self.tm, a) {
                return b;
            }
            if self.pf.entails(&self.tm, b) {
                return a;
            }
            if a == x.a && b == x.b {
                return f;
            }
            return self.tm.and(a, b);
        }
        if self.pf.refutes(&self.tm, a) {
            return b;
        }
        if self.pf.refutes(&self.tm, b) {
            return a;
        }
        if a == x.a && b == x.b {
            return f;
        }
        return self.tm.or(a, b);
    }

    fn try_eq_sides(self: &mut Self, pc0: &Vector<u32>, goal: u32, g_a: u32, g_b: u32) bool {
        let mut base = replace(&mut self.six, StatedIx::new());
        let mut base_ready = false;
        let mut ok = false;
        self.pf.sync(&self.tm, pc0);
        for side in [g_a, g_b] {
            if let Some(d) = self.def_of.get(&side) {
                let di = *d;
                if !base_ready {
                    self.fill_stated_ix(pc0, pc0.len(), &mut base);
                    base_ready = true;
                }
                let df0 = self.prune_def(&base, self.defs[di as usize], 0);
                let df = self.prune_def_pf(df0, 0);
                let mut one = self.take_u32();
                one.extend_copy(pc0);
                one.push(df);
                ok = self.capped(&one, goal);
                self.put_u32(one);
                if ok {
                    break;
                }
            }
        }
        self.six = base;
        return ok;
    }

    // Core multi-stage SMT dispatch ladder for `pc0 |- goal` (untrusted VC orchestrator; every
    // `true` returned from `self.sv` is TCB-certified by `kernel.spc`): escalates from cheap cone/core
    // slices to spec definitions, quantifier instantiation (`QI_TRIG`/`QI_WIDE`/`QI_MODEL`), op-bounds,
    // and finally bit-blasting only when earlier linear/EUF stages fail.
    fn holds_in_body(
        self: &mut Self,
        pc0: &Vector<u32>,
        goal: u32,
        g_op: u8,
        g_a: u32,
        g_b: u32,
        own: &mut Vector<u32>,
        core: &mut Vector<u32>,
        withdefs: &mut Vector<u32>,
    ) bool {
        // Phase 1: fast `facts_only` cone-of-influence path (no definitions, quantifiers, or bit-blasting).
        if self.facts_only {
            let mut cone = self.take_u32();
            let use_cone0 = if pc0.len() > 4 {
                self.cone_into(goal, pc0, &mut cone);
                (unsafe &*self.ps.get()).cone_end[0] != 0
            } else {
                false
            };
            let seed = if use_cone0 {
                &cone
            } else {
                pc0
            };
            if !self.inv_goal && !self.noinv && self.has_inv_term && !self.names_inv(goal) {
                let mut has_inv_seed = false;
                for sj in 0..seed.len() {
                    if self.names_inv(seed[sj]) {
                        has_inv_seed = true;
                        break;
                    }
                }
                if has_inv_seed {
                    let mut few = self.take_u32();
                    for sj in 0..seed.len() {
                        let p = seed[sj];
                        if !self.names_inv(p) {
                            few.push(p);
                        }
                    }
                    self.noinv = true;
                    let ok_ni = self.holds_in_at(&few, goal, NOINV_STEPS);
                    self.noinv = false;
                    self.put_u32(few);
                    if ok_ni {
                        self.put_u32(cone);
                        return true;
                    }
                }
            }
            if self.defs.len() != 0 {
                withdefs.extend_copy(seed);
                self.add_defs(goal, withdefs);
            }
            let more = withdefs.len() > seed.len();
            let pc = if more {
                &*withdefs
            } else {
                seed
            };
            let bitty = self.names_bit_op(goal);
            let mut base = self.take_u32();
            let mut mid = self.take_u32();
            for j in 0..pc.len() {
                if !self.tflag(pc[j], TF_DERIVED) {
                    base.push(pc[j]);
                }
                if !self.tflag(pc[j], TF_LATE) {
                    mid.push(pc[j]);
                }
            }
            let mut bcone = self.take_u32();
            let use_cone = if (more || base.len() < pc.len()) && base.len() > 4 {
                self.cone_into(goal, &base, &mut bcone);
                (unsafe &*self.ps.get()).cone_end[0] != 0
            } else {
                false
            };
            let hyps_c = if use_cone {
                &bcone
            } else {
                &base
            };
            if g_op != T_EQ && hyps_c.len() > 8 {
                let mut near = self.take_u32();
                self.near_atoms_into(goal, hyps_c, false, &mut near);
                if near.len() != 0 && near.len() < hyps_c.len() {
                    if self.defs.len() != 0 {
                        let t = self.tm.boolean(true);
                        self.add_defs_of(t, &mut near, DEFS_OPEN);
                    }
                    let ok_n = self.capped(&near, goal);
                    self.put_u32(near);
                    if ok_n {
                        self.put_u32(bcone);
                        self.put_u32(mid);
                        self.put_u32(base);
                        self.put_u32(cone);
                        return true;
                    }
                } else {
                    self.put_u32(near);
                }
            }
            let mut ok = self.sv.implies(&self.tm, hyps_c, goal, bitty) || self.ops_imply(hyps_c, hyps_c, goal);
            if !ok && self.sv.steps < self.sv.limit && mid.len() > base.len() {
                let mut mcone = self.take_u32();
                let use_mc = if (more || mid.len() < pc.len()) && mid.len() > 4 {
                    self.cone_into(goal, &mid, &mut mcone);
                    (unsafe &*self.ps.get()).cone_end[0] != 0
                } else {
                    false
                };
                let mhyps = if use_mc {
                    &mcone
                } else {
                    &mid
                };
                if mhyps.len() > hyps_c.len() {
                    ok = self.sv.implies(&self.tm, mhyps, goal, bitty) || self.ops_imply_all(mhyps, goal);
                }
                self.put_u32(mcone);
            }
            self.put_u32(bcone);
            self.put_u32(mid);
            self.put_u32(base);
            self.put_u32(cone);
            return ok;
        }
        let mut tried_sides = false;
        let skip_def_free = g_op == T_EQ && self.eq_needs_unfold(pc0, g_a, g_b);
        if skip_def_free {
            if self.try_eq_sides(pc0, goal, g_a, g_b) {
                return true;
            }
            tried_sides = true;
        }
        // Phase 2: def-free fast attempts on tight `core` and `own` hypothesis slices (`OWN_STEPS` cap).
        if !skip_def_free {
            self.late_facts(goal, pc0, own, core);
            if core.len() != 0 && core.len() < own.len() && self.capped_at(core, goal, OWN_STEPS) {
                return true;
            }
            if own.len() != 0 && self.capped_at(own, goal, OWN_STEPS) {
                return true;
            }
            if own.len() != 0 {
                let mut near = self.take_u32();
                self.sharing_into(goal, pc0, &mut near);
                let n0 = near.len();
                if n0 != 0 && n0 < pc0.len() {
                    if self.capped_at(&near, goal, OWN_STEPS) {
                        self.put_u32(near);
                        return true;
                    }
                    for j in 0..own.len() {
                        if !near.contains(&own[j]) {
                            near.push(own[j]);
                        }
                    }
                    let ok = self.capped_at(&near, goal, OWN_STEPS);
                    self.put_u32(near);
                    if ok {
                        return true;
                    }
                } else {
                    self.put_u32(near);
                }
            }
        }
        if g_op == T_CALL && self.def_of.contains_key(&goal) {
            let mut own_c = self.take_u32();
            self.add_defs_of(goal, &mut own_c, DEFS_ALL);
            let n = own_c.len();
            self.stated_preds(pc0, goal, &mut own_c);
            let ok_c = own_c.len() > n && self.sv.implies(&self.tm, &own_c, goal, false);
            self.put_u32(own_c);
            if ok_c {
                return true;
            }
            let mut rest = self.take_u32();
            let mut olds = self.take_u32();
            if self.frame_rest(pc0, goal, &mut rest, &mut olds) {
                let mut pc1 = self.take_u32();
                pc1.extend_copy(pc0);
                pc1.extend_copy(&olds);
                let mut all = true;
                for j in 0..rest.len() {
                    all = all && (self.quant_stated_fast(&pc1, rest[j]) || self.holds_in(&pc1, rest[j]));
                }
                self.put_u32(pc1);
                self.put_u32(olds);
                self.put_u32(rest);
                if all {
                    return true;
                }
            } else {
                self.put_u32(olds);
                self.put_u32(rest);
                if self.tflag(goal, TF_INV_TERM) && self.def_body(goal) != NONE {
                    let mut parts = self.take_u32();
                    self.conjuncts(self.def_body(goal), &mut parts, 0);
                    let mut all = parts.len() > 1;
                    for j in 0..parts.len() {
                        all = all && (self.quant_stated_fast(pc0, parts[j]) || self.holds_in(pc0, parts[j]));
                    }
                    if all {
                        self.put_u32(parts);
                        return true;
                    }
                    if parts.len() == 1 && self.tm.at(parts[0]).op == T_OR {
                        let mut cases = self.take_u32();
                        self.disjuncts(parts[0], &mut cases, 0);
                        let mut hy = self.take_u32();
                        let mut cps = self.take_u32();
                        let mut left = cases.len();
                        let mut found = false;
                        for j in 0..cases.len() {
                            hy.clear_copy();
                            hy.extend_copy(pc0);
                            self.add_defs_of(cases[j], &mut hy, DEFS_ALL);
                            if left > 1 {
                                let nc = self.tm.not(cases[j]);
                                if self.capped_at(&hy, nc, CASE_STEPS) {
                                    left -= 1;
                                    continue;
                                }
                            }
                            cps.clear_copy();
                            self.conjuncts(cases[j], &mut cps, 0);
                            let mut ok = true;
                            for q in 0..cps.len() {
                                ok = ok && self.capped(&hy, cps[q]);
                            }
                            if ok {
                                found = true;
                                break;
                            }
                        }
                        self.put_u32(cps);
                        self.put_u32(hy);
                        self.put_u32(cases);
                        if found {
                            self.put_u32(parts);
                            return true;
                        }
                    }
                    self.put_u32(parts);
                }
            }
        }
        if !skip_def_free {
            let none = Vector::<u32>::new();
            if pc0.len() > 2 && self.sv.implies(&self.tm, &none, goal, false) {
                return true;
            }
        }
        let mut n_near: usize = 0;
        if g_op != T_EQ && pc0.len() > 2 {
            let mut near = self.take_u32();
            self.near_atoms_into(goal, pc0, false, &mut near);
            n_near = near.len();
            if near.len() != 0 && !self.within_terms(pc0, &near) {
                if self.defs.len() != 0 {
                    let t = self.tm.boolean(true);
                    self.add_defs_of(t, &mut near, DEFS_OPEN);
                }
                let ok = self.capped(&near, goal);
                self.put_u32(near);
                if ok {
                    return true;
                }
            } else {
                self.put_u32(near);
            }
        }
        if g_op != T_EQ && pc0.len() > 2 {
            let mut cases = self.take_u32();
            self.near_atoms_into(goal, pc0, true, &mut cases);
            if cases.len() > n_near && !self.within_terms(pc0, &cases) {
                if self.defs.len() != 0 {
                    let t = self.tm.boolean(true);
                    self.add_defs_of(t, &mut cases, DEFS_OPEN);
                }
                let ok = self.capped_at(&cases, goal, OWN_STEPS);
                self.put_u32(cases);
                if ok {
                    return true;
                }
            } else {
                self.put_u32(cases);
            }
        }
        // Phase 3: attach unfolded spec definitions (`self.defs`) unless deferred behind quantifier triggers.
        let defer_defs = !self.facts_only && self.qclo.len() != 0 && self.soft_check_k == 0;
        if self.defs.len() != 0 && !defer_defs {
            withdefs.extend_copy(pc0);
            self.add_defs(goal, withdefs);
        }
        let mut more = withdefs.len() > pc0.len();
        if self.soft_check_k != 0 && self.qclo.len() == 0 {
            let pc_s = if more {
                &*withdefs
            } else {
                pc0
            };
            let mut base = self.take_u32();
            for j in 0..pc_s.len() {
                if !self.tflag(pc_s[j], TF_DERIVED) {
                    base.push(pc_s[j]);
                }
            }
            let ib = self.sv.implies_bits(&self.tm, &base, goal, &self.soft_splits);
            let ok = if ib == 1 {
                true
            } else if ib != 0 {
                false
            } else {
                self.sv.implies(&self.tm, &base, goal, true)
            };
            self.put_u32(base);
            return ok;
        }
        if more || defer_defs && self.defs.len() != 0 {
            if !skip_def_free && self.capped(pc0, goal) {
                return true;
            }
            if self.noinv && self.sv.want.len() != 0 {
                let mut pc1 = self.take_u32();
                pc1.extend_copy(pc0);
                for _r in 0..WANT_ROUNDS {
                    if self.sv.want.len() == 0 || self.steps + self.sv.steps > self.budget {
                        break;
                    }
                    let w = replace(&mut self.sv.want, Vector::<u64>::new());
                    let via = replace(&mut self.sv.want_via, Vector::<u32>::new());
                    let n0 = pc1.len();
                    self.expand_want(&w, &via, &mut pc1);
                    if pc1.len() == n0 {
                        break;
                    }
                    if self.capped(&pc1, goal) {
                        self.put_u32(pc1);
                        return true;
                    }
                }
                self.put_u32(pc1);
            }
            if g_op == T_EQ && !tried_sides {
                if self.try_eq_sides(pc0, goal, g_a, g_b) {
                    return true;
                }
            }
            if self.qclo.len() == 0 {
                let mut own_d = self.take_u32();
                self.add_defs_of(goal, &mut own_d, DEFS_ALL);
                if own_d.len() != 0 && pc0.len() + own_d.len() < withdefs.len() {
                    own_d.extend_copy(pc0);
                    if self.capped(&own_d, goal) {
                        self.put_u32(own_d);
                        return true;
                    }
                }
                own_d.clear_copy();
                own_d.extend_copy(pc0);
                self.add_defs_of(goal, &mut own_d, DEFS_REC);
                if own_d.len() > pc0.len() && own_d.len() < withdefs.len() && self.capped(&own_d, goal) {
                    self.put_u32(own_d);
                    return true;
                }
                own_d.clear_copy();
                own_d.extend_copy(pc0);
                self.add_defs_of(goal, &mut own_d, DEFS_NEAR);
                let ok_n = own_d.len() > pc0.len() && own_d.len() < withdefs.len() && self.capped(&own_d, goal);
                self.put_u32(own_d);
                if ok_n {
                    return true;
                }
            } else if self.tflag(goal, TF_HAS_DEF) {
                let mut own_d = self.take_u32();
                self.add_defs_of(goal, &mut own_d, DEFS_ALL);
                if own_d.len() != 0 {
                    own_d.extend_copy(pc0);
                    let ok_o = self.capped_at(&own_d, goal, OWN_STEPS / 4);
                    self.put_u32(own_d);
                    if ok_o {
                        return true;
                    }
                } else {
                    self.put_u32(own_d);
                }
            }
        }
        // Phase 4: bounded quantifier instantiation ladder (`QI_TRIG` -> `QI_WIDE` -> `QI_MODEL`).
        if !self.facts_only && self.qclo.len() != 0 {
            if self.defs.len() != 0 {
                let mut first = self.take_u32();
                first.extend_copy(pc0);
                let trig0 = self.instantiate(goal, &mut first, QI_TRIG);
                if trig0 && self.capped_at(&first, goal, STAGE_STEPS / 4) {
                    self.put_u32(first);
                    return true;
                }
                if !self.qvalue_big.is_empty() {
                    let mut qb_v = self.take_u32();
                    qb_v.extend_copy(pc0);
                    let mut parts_b = self.take_u32();
                    let mut have_b = false;
                    self.pc_conjuncts(pc0, &mut parts_b, &mut have_b);
                    let n_b0 = qb_v.len();
                    for qb in 0..parts_b.len() {
                        let pt = parts_b[qb];
                        if self.tflag(pt, TF_INV_TERM) {
                            if let Some(qv) = self.qvalue_big.get(&pt) {
                                if !qb_v.contains(qv) {
                                    qb_v.push(*qv);
                                }
                            }
                        }
                    }
                    self.put_u32(parts_b);
                    if qb_v.len() > n_b0 && self.instantiate(goal, &mut qb_v, QI_TRIG) {
                        if self.capped_at(&qb_v, goal, OWN_STEPS) {
                            self.put_u32(qb_v);
                            self.put_u32(first);
                            return true;
                        }
                        self.add_defs_of(goal, &mut qb_v, DEFS_NEAR);
                        if self.capped_at(&qb_v, goal, OWN_STEPS) {
                            self.put_u32(qb_v);
                            self.put_u32(first);
                            return true;
                        }
                    }
                    self.put_u32(qb_v);
                }
                if trig0 {
                    self.add_defs_of(goal, &mut first, DEFS_NEAR);
                    if self.sv.implies(&self.tm, &first, goal, false) {
                        self.put_u32(first);
                        return true;
                    }
                }
                first.clear_copy();
                first.extend_copy(pc0);
                self.add_defs_of(goal, &mut first, DEFS_QUANTS);
                let ok_q = self.instantiate(goal, &mut first, QI_TRIG) && self.sv.implies(&self.tm, &first, goal, false);
                self.put_u32(first);
                if ok_q {
                    return true;
                }
            }
            if defer_defs && self.defs.len() != 0 {
                withdefs.extend_copy(pc0);
                self.add_defs(goal, withdefs);
                more = withdefs.len() > pc0.len();
            }
            let pc = if more {
                &*withdefs
            } else {
                pc0
            };
            let mut inst0 = self.take_u32();
            inst0.extend_copy(pc);
            let more0 = self.instantiate(goal, &mut inst0, QI_TRIG);
            let mut c0 = self.take_u32();
            self.cone_into(goal, &inst0, &mut c0);
            if c0.len() < inst0.len() && self.sv.implies(&self.tm, &c0, goal, false) {
                self.put_u32(c0);
                self.put_u32(inst0);
                return true;
            }
            if self.sv.implies(&self.tm, pc, goal, false) {
                self.put_u32(c0);
                self.put_u32(inst0);
                return true;
            }
            let mut inst0_done = false;
            if more0 {
                let mut sm = replace(&mut self.s_sm, Vector::<u32>::new());
                let mut sv = replace(&mut self.s_sv, Vector::<Num>::new());
                sm.clear_copy();
                sm.extend_copy(&self.sv.model);
                sv.clear_copy();
                sv.extend_copy(&self.sv.mval);
                let s0 = self.sv.steps;
                if self.capped_at(&inst0, goal, STAGE_STEPS * 2) {
                    self.s_sm = sm;
                    self.s_sv = sv;
                    self.put_u32(c0);
                    self.put_u32(inst0);
                    return true;
                }
                inst0_done = self.sv.steps - s0 < STAGE_STEPS * 2;
                self.s_sm = replace(&mut self.sv.model, sm);
                self.s_sv = replace(&mut self.sv.mval, sv);
            }
            if self.model_instances(goal, pc0) {
                self.put_u32(c0);
                self.put_u32(inst0);
                return true;
            }
            let mut inst1 = self.take_u32();
            let mut more1 = false;
            let mut has1 = false;
            for bits in 0..2 {
                for wide in 0..2 {
                    if bits == 0 && wide == 0 && inst0_done {
                        continue;
                    }
                    let (inst, more_w) = if wide == 0 {
                        (&inst0, more0)
                    } else {
                        if !has1 {
                            inst1.clear_copy();
                            inst1.extend_copy(pc);
                            more1 = self.instantiate(goal, &mut inst1, QI_WIDE);
                            has1 = true;
                        }
                        (&inst1, more1)
                    };
                    if (more_w || wide == 0) && (bits == 1 || wide == 1) {
                        c0.clear_copy();
                        self.cone_into(goal, inst, &mut c0);
                        if c0.len() < inst.len() && self.sv.implies(&self.tm, &c0, goal, bits == 1) {
                            self.put_u32(inst1);
                            self.put_u32(c0);
                            self.put_u32(inst0);
                            return true;
                        }
                    }
                    if more_w && self.sv.implies(&self.tm, inst, goal, bits == 1) {
                        self.put_u32(inst1);
                        self.put_u32(c0);
                        self.put_u32(inst0);
                        return true;
                    }
                }
                if bits == 0 && self.sv.implies(&self.tm, pc, goal, true) {
                    self.put_u32(inst1);
                    self.put_u32(c0);
                    self.put_u32(inst0);
                    return true;
                }
            }
            self.put_u32(inst1);
            self.put_u32(c0);
            self.put_u32(inst0);
            return false;
        }
        let pc = if more {
            &*withdefs
        } else {
            pc0
        };
        let mut n: usize = 0;
        for j in 0..pc.len() {
            n += self.tflag(pc[j], TF_DERIVED) as usize;
        }
        if skip_def_free {
            self.late_facts(goal, pc0, own, core);
        }
        // Phase 5: bit-op linear-bounds probe (`op_facts`) before committing to full bit-blasting.
        let bitty = self.soft_check_k != 0 || self.names_bit_op(goal);
        if bitty && self.soft_check_k == 0 {
            let mut lin = self.take_u32();
            for j in 0..pc.len() {
                if !self.tflag(pc[j], TF_DERIVED) {
                    lin.push(pc[j]);
                }
            }
            lin.extend_copy(own);
            self.op_facts(goal, &mut lin, true, false);
            let ok = self.capped_at(&lin, goal, OWN_STEPS);
            self.put_u32(lin);
            if ok {
                return true;
            }
        }
        if n == 0 {
            let try_bits0 = bitty && !self.sv.nla_allowed;
            let probe = try_bits0 && self.soft_check_k == 0 && self.sv.limit.saturating_sub(self.sv.steps) > 400000;
            if probe {
                self.sv.bits_cap = BITS_PROBE_STEPS;
            }
            let ok0 = self.sv.implies(&self.tm, pc, goal, try_bits0);
            let probe_aborted = probe && self.sv.bits_aborted;
            self.sv.bits_cap = 0;
            if ok0 {
                return true;
            }
            let mut full = self.take_u32();
            if let Some(r) = self.late_first(goal, own, pc, pc, &mut full) {
                if r || !probe_aborted {
                    self.put_u32(full);
                    return r;
                }
                self.refuted_goal = false;
            }
            let late0 = full.len() > pc.len();
            let ok = if probe_aborted {
                self.ops_imply_at(pc, pc, goal, OWN_STEPS) || late0 && self.capped_at(&full, goal, OWN_STEPS) || self.try_nla_before_bits(
                    pc,
                    pc,
                    &full,
                    goal,
                    late0,
                ) || self.sv.implies(&self.tm, pc, goal, true) || self.ops_imply(pc, pc, goal) || late0 && self.sv.implies(
                    &self.tm,
                    &full,
                    goal,
                    false,
                )
            } else if self.sv.nla_allowed {
                self.ops_imply(pc, pc, goal) || late0 && self.sv.implies(&self.tm, &full, goal, false) || (bitty || !self.facts_only) && self.sv.implies(
                    &self.tm,
                    pc,
                    goal,
                    true,
                )
            } else {
                self.ops_imply(pc, pc, goal) || late0 && self.capped_at(&full, goal, LATE_STEPS) || self.try_nla_before_bits(
                    pc,
                    pc,
                    &full,
                    goal,
                    late0,
                ) || !bitty && !self.facts_only && self.sv.implies(&self.tm, pc, goal, true) || late0 && self.sv.implies(
                    &self.tm,
                    &full,
                    goal,
                    false,
                )
            };
            self.put_u32(full);
            return ok;
        }
        let mut base = self.take_u32();
        let mut mid = self.take_u32();
        for j in 0..pc.len() {
            if !self.tflag(pc[j], TF_DERIVED) {
                base.push(pc[j]);
            }
            if !self.tflag(pc[j], TF_LATE) {
                mid.push(pc[j]);
            }
        }
        let try_bits0 = bitty && !self.sv.nla_allowed;
        let probe = try_bits0 && self.soft_check_k == 0 && self.sv.limit.saturating_sub(self.sv.steps) > 400000;
        if probe {
            self.sv.bits_cap = BITS_PROBE_STEPS;
        }
        let ok0 = self.sv.implies(&self.tm, &base, goal, try_bits0);
        let probe_aborted = probe && self.sv.bits_aborted;
        // Phase 6: full-budget bit-blasting (`late_first`) if the capped probe missed or aborted.
        self.sv.bits_cap = 0;
        if ok0 {
            self.put_u32(mid);
            self.put_u32(base);
            return true;
        }
        let mut full = self.take_u32();
        if let Some(r) = self.late_first(goal, own, &base, pc, &mut full) {
            if r || !probe_aborted {
                self.put_u32(full);
                self.put_u32(mid);
                self.put_u32(base);
                return r;
            }
            self.refuted_goal = false;
        }
        let late = full.len() > mid.len();
        let ok = if probe_aborted {
            self.capped_at(&mid, goal, OWN_STEPS) || self.ops_imply_at(&base, &mid, goal, OWN_STEPS) || late && self.capped_at(
                &full,
                goal,
                OWN_STEPS,
            ) || self.try_nla_before_bits(&base, &mid, &full, goal, late) || self.sv.implies(
                &self.tm,
                &base,
                goal,
                true,
            ) || self.sv.implies(&self.tm, &mid, goal, false) || self.ops_imply(&base, &mid, goal) || (!self.facts_only || bitty) && self.sv.implies(
                &self.tm,
                &mid,
                goal,
                true,
            ) || late && self.sv.implies(&self.tm, &full, goal, false)
        } else if self.sv.nla_allowed {
            self.sv.implies(&self.tm, &mid, goal, false) || self.ops_imply(&base, &mid, goal) || late && self.sv.implies(
                &self.tm,
                &full,
                goal,
                false,
            ) || bitty && self.sv.implies(&self.tm, &base, goal, true) || (!self.facts_only || bitty) && self.sv.implies(
                &self.tm,
                &mid,
                goal,
                true,
            )
        } else {
            self.sv.implies(&self.tm, &mid, goal, false) || self.ops_imply(&base, &mid, goal) || late && self.capped_at(
                &full,
                goal,
                LATE_STEPS,
            ) || self.try_nla_before_bits(&base, &mid, &full, goal, late) || (!self.facts_only || bitty) && self.sv.implies(
                &self.tm,
                &mid,
                goal,
                true,
            ) || late && self.sv.implies(&self.tm, &full, goal, false)
        };
        self.put_u32(full);
        self.put_u32(mid);
        self.put_u32(base);
        return ok;
    }

    fn try_nla_before_bits(
        self: &mut Self,
        base: &Vector<u32>,
        hyps: &Vector<u32>,
        full: &Vector<u32>,
        goal: u32,
        late: bool,
    ) bool {
        if self.sv.nla_allowed || self.facts_only || !self.has_product(goal, full) {
            return false;
        }
        self.sv.nla_allowed = true;
        let ok = self.capped_at(hyps, goal, LATE_STEPS * 2) || self.ops_imply_at(base, hyps, goal, LATE_STEPS * 2) || late && self.capped_at(
            full,
            goal,
            LATE_STEPS * 2,
        );
        self.sv.nla_allowed = false;
        return ok;
    }

    fn late_first(
        self: &mut Self,
        goal: u32,
        own: &Vector<u32>,
        base: &Vector<u32>,
        pc: &Vector<u32>,
        full: &mut Vector<u32>,
    ) Option<bool> {
        full.extend_copy(pc);
        if own.len() == 0 {
            return None;
        }
        let mut early = self.take_u32();
        early.extend_copy(base);
        for j in 0..own.len() {
            if !full.contains(&own[j]) {
                full.push(own[j]);
            }
            if !early.contains(&own[j]) {
                early.push(own[j]);
            }
        }
        let e0 = self.sv.steps;
        let ok_e = self.capped_at(&early, goal, LATE_STEPS);
        self.put_u32(early);
        if ok_e {
            return Some(true);
        }
        if self.sv.steps - e0 >= LATE_STEPS {
            let ng = self.tm.not(goal);
            if self.capped_at(full, ng, REFUTE_STEPS) {
                self.refuted_goal = true;
                return Some(self.capped_at(full, self.tm.boolean(false), REFUTE_STEPS));
            }
        }
        return None;
    }

    fn sharing_into(self: &Self, goal: u32, pc: &Vector<u32>, out: &mut Vector<u32>) {
        let nt = self.tm.ts.len();
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(nt, goal);
        let mut left = OP_TERMS * 4;
        let mut has_mul = false;
        for _k in 0..OP_TERMS * 4 {
            let cur = w.step(&mut left);
            if cur == NONE {
                break;
            }
            let x = self.tm.ref_at(cur);
            if x.op == T_MUL && self.tm.ref_at(x.a).op != T_INT && self.tm.ref_at(x.b).op != T_INT {
                has_mul = true;
            }
            w.push_ops(&self.tm, cur);
        }
        if !has_mul {
            return;
        }
        let w2 = unsafe &mut *self.tw2.get();
        for j in 0..pc.len() {
            w2.begin_one(nt, pc[j]);
            let mut l2 = OP_TERMS * 4;
            for _k in 0..OP_TERMS * 4 {
                let cur = w2.step(&mut l2);
                if cur == NONE {
                    break;
                }
                if w.has(cur) {
                    let x = self.tm.ref_at(cur);
                    if x.op == T_MUL && self.tm.ref_at(x.a).op != T_INT && self.tm.ref_at(x.b).op != T_INT {
                        out.push(pc[j]);
                        break;
                    }
                }
                w2.push_ops(&self.tm, cur);
            }
        }
    }

    fn late_facts(self: &mut Self, goal: u32, pc: &Vector<u32>, full: &mut Vector<u32>, core: &mut Vector<u32>) {
        let nt = self.tm.ts.len();
        self.lf_gterms.clear_copy();
        let w = unsafe &mut *self.tw1.get();
        w.begin_one(nt, goal);
        let mut left = OP_TERMS * 4;
        let mut has_late = false;
        let mut has_mul = false;
        for _k in 0..OP_TERMS * 4 {
            let u = w.step(&mut left);
            if u == NONE {
                break;
            }
            self.lf_gterms.push(u);
            let x = self.tm.ref_at(u);
            let op = x.op;
            if op == T_MUL {
                has_late = true;
                if self.tm.ref_at(x.a).op != T_INT && self.tm.ref_at(x.b).op != T_INT {
                    has_mul = true;
                }
            } else if op == T_CAST || op == T_DIV || op == T_REM || op == T_SHL || op == T_SHR || op == T_BAND || op == T_BOR || op == T_BXOR {
                has_late = true;
            }
            w.push_ops(&self.tm, u);
        }
        if has_mul {
            for gi in 0..self.lf_gterms.len() {
                let x = self.tm.ref_at(self.lf_gterms[gi]);
                if x.op == T_MUL && self.tm.ref_at(x.a).op != T_INT && self.tm.ref_at(x.b).op != T_INT {
                    w.mark(x.a);
                    w.mark(x.b);
                }
            }
        }
        self.lf_eqs.clear();
        self.lf_eq_fact.clear();
        let mut cs = replace(&mut self.lf_cs, Vector::<u32>::new());
        for j in 0..pc.len() {
            if self.lf_eqs.len() >= OP_TERMS {
                break;
            }
            if self.tflag(pc[j], TF_DERIVED) {
                continue;
            }
            cs.clear();
            self.conjuncts(pc[j], &mut cs, 0);
            for i in 0..cs.len() {
                let x = self.tm.ref_at(cs[i]);
                if x.op == T_EQ && self.tm.is_int(x.a) && self.tm.is_int(x.b) && self.lf_eqs.len() < OP_TERMS {
                    let xa = x.a;
                    let xb = x.b;
                    for side in 0..2u32 {
                        let (u, e) = pick(side == 0, (xa, xb), (xb, xa));
                        if w.has(u) {
                            let ut = self.tm.ref_at(u).op;
                            if ut != T_INT && ut != T_ADD && ut != T_SUB && ut != T_MUL && !self.lf_eqs.contains_key(&u) {
                                self.lf_eqs.insert(u, e);
                                self.lf_eq_fact.insert(u, cs[i]);
                            }
                        }
                    }
                }
            }
        }
        self.lf_cs = cs;
        if !has_late && self.lf_eq_fact.len() == 0 {
            return;
        }
        let cd = replace(&mut self.chain_depth, 0);
        let lo = replace(&mut self.late_on, true);
        let gterms = replace(&mut self.lf_gterms, Vector::<u32>::new());
        let eqs = replace(&mut self.lf_eqs, HashU32U32::new());
        let eq_fact = replace(&mut self.lf_eq_fact, HashU32U32::new());
        for gi in 0..gterms.len() {
            let u = gterms[gi];
            let op = self.tm.ref_at(u).op;
            if let Some(f) = eq_fact.get(&u) {
                if !full.contains(f) {
                    full.push(*f);
                }
                if !core.contains(f) {
                    core.push(*f);
                }
            }
            if op == T_MUL {
                self.product_facts(full, u);
                if has_mul && eqs.len() != 0 {
                    let xa = self.tm.ref_at(u).a;
                    let xb = self.tm.ref_at(u).b;
                    if self.tm.ref_at(xa).op != T_INT && self.tm.ref_at(xb).op != T_INT {
                        for side in 0..2u32 {
                            let (f, g) = pick(side == 0, (xa, xb), (xb, xa));
                            if let Some(e) = eqs.get(&f) {
                                let p = self.tm.arith(T_MUL, *e, g, W_INT, true);
                                let eq = self.tm.cmp(T_EQ, u, p);
                                self.derive(full, eq, u);
                                push_uniq(core, eq);
                            }
                        }
                    }
                }
            } else if op == T_CAST {
                let _ = self.wrap_facts(full, u);
            } else if op == T_DIV || op == T_REM {
                let x = *self.tm.ref_at(u);
                let _ = self.divided(full, op == T_DIV, x.a, x.b, x.w, x.sg);
                if op == T_REM {
                    self.multiple_facts(full, u);
                }
            } else if op == T_SHL || op == T_SHR {
                self.shifted(full, u);
            } else if op == T_BAND || op == T_BOR || op == T_BXOR {
                self.bit_facts(full, u);
            }
        }
        self.lf_gterms = gterms;
        self.lf_eqs = eqs;
        self.lf_eq_fact = eq_fact;
        self.late_on = lo;
        self.chain_depth = cd;
    }

    @inline
    const fn names_bit_op(self: &Self, t: u32) bool {
        return (self.tm.bitty[t as usize] & 8) != 0;
    }

    fn ops_imply(self: &mut Self, near: &Vector<u32>, all: &Vector<u32>, goal: u32) bool {
        return self.ops_imply_at(near, all, goal, OPS_STEPS);
    }

    fn ops_imply_at(self: &mut Self, near: &Vector<u32>, all: &Vector<u32>, goal: u32, step_cap: u32) bool {
        if self.sv.steps >= self.sv.limit {
            return false;
        }
        let bs = self.tm.bitty.as_slice();
        let g_op = (bs[goal as usize] & 4) != 0;
        let mut a_op = g_op;
        if !a_op {
            let als = all.as_slice();
            for j in 0..als.len() {
                if (bs[als[j] as usize] & 4) != 0 {
                    a_op = true;
                    break;
                }
            }
        }
        if !a_op {
            return false;
        }
        let mut last = self.take_u32();
        let mut hs = self.take_u32();
        let k0: u32 = pick(g_op, 0u32, 2u32);
        for k in k0..4u32 {
            let goal_only = k < 2;
            let base = pick(goal_only, near, all);
            hs.clear_copy();
            hs.extend_copy(base);
            self.op_facts(goal, &mut hs, goal_only, (k & 1) != 0);
            if hs.len() > base.len() && hs != last && self.capped_at(&hs, goal, step_cap) {
                self.put_u32(hs);
                self.put_u32(last);
                return true;
            }
            let tmp = last;
            last = hs;
            hs = tmp;
        }
        self.put_u32(hs);
        self.put_u32(last);
        return false;
    }

    fn ops_imply_all(self: &mut Self, all: &Vector<u32>, goal: u32) bool {
        if self.sv.steps >= self.sv.limit {
            return false;
        }
        let bs = self.tm.bitty.as_slice();
        let mut a_op = (bs[goal as usize] & 4) != 0;
        if !a_op {
            let als = all.as_slice();
            for j in 0..als.len() {
                if (bs[als[j] as usize] & 4) != 0 {
                    a_op = true;
                    break;
                }
            }
        }
        if !a_op {
            return false;
        }
        let mut last = self.take_u32();
        let mut hs = self.take_u32();
        for k in 2..4u32 {
            hs.clear_copy();
            hs.extend_copy(all);
            self.op_facts(goal, &mut hs, false, (k & 1) != 0);
            if hs.len() > all.len() && hs != last && self.capped_at(&hs, goal, OPS_STEPS) {
                self.put_u32(hs);
                self.put_u32(last);
                return true;
            }
            let tmp = last;
            last = hs;
            hs = tmp;
        }
        self.put_u32(hs);
        self.put_u32(last);
        return false;
    }
    pub(module) const fn member_of(self: &Self, t: u32) bool {
        let mut u = t;
        for _k in 0..64 {
            let x = self.tm.at(u);
            if x.op == T_VAR {
                return true;
            }
            if x.op != T_SEL {
                return false;
            }
            u = x.a;
        }
        return false;
    }

    pub(module) fn oblige_core(self: &mut Self, pc: &Vector<u32>, goal0: u32, key: u64, sp: tok::Span, msg: str) Option<
        String
    > {
        self.ob_count = self.ob_count.wrapping_add(1);
        self.ob_proved = false;
        if self.in_static && self.chain_depth == 0 || self.over || self.quiet || self.failed.contains_key(&key) || self.refining && !self.refine_all && key >> 56 != OB_REFINE {
            return None;
        }
        let kind = key >> 56;
        let goal = if self.excused() && (kind == OB_PANIC || kind == OB_OVERFLOW) {
            self.tm.or(self.pan_cond, goal0)
        } else {
            goal0
        };
        if self.tm.is_true(goal) || self.tm.sums_equal(goal) {
            self.ob_proved = true;
            return None;
        }
        let mut have_sorted = false;
        if self.proved.head.contains_key(&goal) {
            self.sorted_pc.clear_copy();
            self.sorted_pc.extend_copy(pc);
            self.sorted_pc.sort();
            have_sorted = true;
            if self.proved.has_subset(goal, &self.sorted_pc) {
                self.ob_proved = true;
                return None;
            }
        }
        // Run e-graph/WHNF fast path before SMT only below 2048 steps so heavy SMT/bitvector
        // bodies still populate cross-obligation lemmas in `self.sv.kn`.
        let tried_pf = self.sv.steps < 2048;
        if tried_pf && self.pf_proves(pc, goal) {
            if self.seqwit.len() != 0 {
                self.goal_witnesses(goal);
            }
            self.ob_proved = true;
            return None;
        }
        self.pure_body = false;
        self.sv.gave_up = false;
        self.refuted_goal = false;
        let s0 = self.sv.steps;
        self.ob_sp = sp;
        self.ob_msg_ptr = msg.ptr();
        self.ob_msg_len = msg.len();
        let mut ok = false;
        let conds = self.frame_conds(goal);
        if conds.len() != 0 {
            let limit = self.sv.limit;
            let cap = limit.min(self.sv.steps.saturating_add(FRAME_TRY_STEPS));
            self.sv.limit = cap;
            ok = self.apart_goal(pc, goal, 0) || self.holds(pc, goal);
            self.sv.limit = limit;
            let spent = self.sv.steps >= cap;
            if !ok && !self.sv.halted {
                let mut pc2 = Vector::<u32>::new();
                let g2 = self.frame_inst(pc, goal, &mut pc2);
                if g2 != NONE {
                    let c2 = self.frame_conds(g2);
                    if c2.len() != 0 {
                        let mut s2 = pc2.clone();
                        s2.sort();
                        self.frame_first(&pc2, &s2, &c2);
                        if self.fc_ok.len() != 0 {
                            self.sv.gave_up = false;
                            ok = self.holds(&pc2, g2);
                        }
                        self.fc_ok.clear();
                    }
                }
            }
            if !ok && !self.sv.halted {
                if !have_sorted {
                    self.sorted_pc.clear_copy();
                    self.sorted_pc.extend_copy(pc);
                    self.sorted_pc.sort();
                    have_sorted = true;
                }
                let sorted = replace(&mut self.sorted_pc, Vector::<u32>::new());
                self.frame_first(pc, &sorted, &conds);
                self.sorted_pc = sorted;
                if self.fc_ok.len() != 0 || spent {
                    self.sv.gave_up = false;
                    self.refuted_goal = false;
                    ok = self.apart_goal(pc, goal, 0) || self.holds(pc, goal);
                }
            }
        } else {
            ok = self.apart_goal(pc, goal, 0) || self.holds(pc, goal);
        }
        if !ok && !self.sv.gave_up && !self.refuted_goal && self.steps + self.sv.steps <= self.budget && self.has_product(
            goal,
            pc,
        ) {
            self.sv.nla_allowed = true;
            ok = self.holds(pc, goal);
            self.sv.nla_allowed = false;
        }
        self.fc_ok.clear();
        self.ob_sp = tok::Span { start: 0, end: 0 };
        self.ob_msg_ptr = null;
        self.ob_msg_len = 0;
        if self.cost_on {
            self.costs.push(sp.start);
            self.costs.push(sp.end);
            self.costs.push(self.sv.steps - s0);
            self.live += self.sv.steps - s0;
            if self.cap != 0 && self.live > self.cap {
                self.budget_spent();
            }
        }
        self.sv.gave_up = false;
        if self.sv.halted {
            if self.steps + self.sv.steps > self.budget {
                self.note_over(sp, msg);
            }
            return None;
        }
        if !ok && !tried_pf && self.pf_proves(pc, goal) {
            if self.seqwit.len() != 0 {
                self.goal_witnesses(goal);
            }
            ok = true;
        }
        if ok {
            if !have_sorted {
                self.sorted_pc.clear_copy();
                self.sorted_pc.extend_copy(pc);
                self.sorted_pc.sort();
            }
            self.proved.record(goal, &self.sorted_pc, PROVED_SETS);
            self.ob_proved = true;
            return None;
        }
        if self.steps + self.sv.steps > self.budget {
            self.note_over(sp, msg);
            self.budget_spent();
            return None;
        }
        let mut example = String::new();
        if self.enumerate(pc, goal, &mut example) {
            self.ob_proved = true;
            return None;
        }
        return Some(example);
    }

    pub(module) fn oblige(
        self: &mut Self,
        pc: &Vector<u32>,
        goal0: u32,
        key: u64,
        sp: tok::Span,
        msg: String,
        note: String,
    ) {
        if let Some(example) = self.oblige_core(pc, goal0, key, sp, &msg) {
            self.report2(key, dc::CANNOT_PROVE_CONTRACT, sp, msg, note, example);
        }
    }

    pub(module) fn oblige_str(
        self: &mut Self,
        pc: &Vector<u32>,
        goal0: u32,
        key: u64,
        sp: tok::Span,
        msg: str,
        note: str,
    ) {
        if let Some(example) = self.oblige_core(pc, goal0, key, sp, msg) {
            self.report2(key, dc::CANNOT_PROVE_CONTRACT, sp, String::from_str(msg), String::from_str(note), example);
        }
    }

    pub(module) fn holds_within(self: &mut Self, pc: &Vector<u32>, goal: u32, steps: u32) bool {
        if self.sv.steps >= self.sv.limit {
            return false;
        }
        let limit = self.sv.limit;
        self.sv.limit = limit.min(self.sv.steps.saturating_add(steps));
        let ok = self.holds(pc, goal);
        self.sv.limit = limit;
        return ok;
    }

    // Isolate optional optimization-fact checks from the body's contract proof budget; cap
    // non-priority checks at 1/3 of `FACT_BODY_CAP` so they cannot starve bounds checks.
    pub(module) fn fact_holds(self: &mut Self, pc: &Vector<u32>, goal: u32, lim: u32, priority: bool) bool {
        if self.tm.is_true(goal) || self.tm.sums_equal(goal) || self.stated(pc, goal) {
            return true;
        }
        if self.tm.is_false(goal) {
            return false;
        }
        let mut have_sorted = false;
        if self.proved.head.contains_key(&goal) {
            self.sorted_pc.clear_copy();
            self.sorted_pc.extend_copy(pc);
            self.sorted_pc.sort();
            have_sorted = true;
            if self.proved.has_subset(goal, &self.sorted_pc) {
                return true;
            }
        }
        let base_cap = pick(self.facts_only, FACT_ONLY_BODY_CAP, FACT_BODY_CAP);
        let cap = pick(priority, base_cap, base_cap / 3);
        if self.fact_steps >= cap {
            return false;
        }
        let s0 = self.sv.steps;
        let w0 = self.steps;
        let ws0 = self.walk_steps;
        let wc0 = self.walk_cap;
        let fo0 = self.facts_only;
        let h0 = self.sv.halted;
        let gu0 = self.sv.gave_up;
        let ov0 = self.over;
        let p0 = self.parts;
        let rem = cap - self.fact_steps;
        let step_lim = lim.min(rem);
        let limit = self.sv.limit;
        self.sv.limit = s0.saturating_add(step_lim);
        self.walk_cap = w0.saturating_add(step_lim);
        let fm0 = self.sv.facts_mode;
        self.facts_only = true;
        self.sv.facts_mode = true;
        let ok = self.pf_proves(pc, goal) || self.holds(pc, goal);
        let failed_over = !ov0 && self.over;
        let used = self.sv.steps.saturating_sub(s0).saturating_add(self.steps.saturating_sub(w0));
        self.sv.steps = s0;
        self.steps = w0;
        self.walk_steps = ws0;
        self.walk_cap = wc0;
        self.facts_only = fo0;
        self.sv.facts_mode = fm0;
        self.sv.halted = h0;
        self.sv.gave_up = gu0;
        self.sv.limit = limit;
        self.parts = p0;
        if failed_over && !(self.sv.polling && self.sv.halted) {
            self.over = false;
            self.over_at.clear();
        }
        self.fact_steps = self.fact_steps.saturating_add(used);
        if ok && !failed_over {
            if !have_sorted {
                self.sorted_pc.clear_copy();
                self.sorted_pc.extend_copy(pc);
                self.sorted_pc.sort();
            }
            self.proved.record(goal, &self.sorted_pc, PROVED_SETS);
            return true;
        }
        return false;
    }

    pub(module) fn note_proved(self: &mut Self, own: bool, rid: u32, ok: bool) {
        if !own || !self.facts_on || self.cost_on || self.in_ghost || self.chain_depth != 0 || self.chk_dead.contains_key(
            &rid,
        ) {
            return;
        }
        if ok {
            self.chk_ok.insert(rid, true);
            return;
        }
        let _ = self.chk_ok.remove(&rid);
        self.chk_dead.insert(rid, true);
    }

    pub(module) fn note_check(self: &mut Self, own: bool, rid: u32, pc: &Vector<u32>, f: u32) {
        if !own || !self.facts_on || self.cost_on || self.in_ghost || self.chain_depth != 0 || self.chk_dead.contains_key(
            &rid,
        ) {
            return;
        }
        let tag = rid & ir::FACT_TAG_MASK;
        if (tag == ir::FACT_ARITH_NUW || tag == ir::FACT_ARITH_NSW || tag == ir::FACT_DIV_EXACT || tag == ir::FACT_SW_DEAD || tag == ir::FACT_CALL_NOPANIC || tag == ir::FACT_FLOAT_LOCAL || tag == ir::FACT_FLOAT_RV) && self.body_ref().quants.len() != 0 {
            return;
        }
        let is_bounds = (rid & ir::FACT_CALL_BOUNDS) != 0 || tag == 0;
        let lim = if is_bounds {
            pick(self.facts_only, FACT_STEPS_BOUNDS, FACT_STEPS)
        } else {
            FACT_STEPS_ONLY
        };
        if self.fact_holds(pc, f, lim, is_bounds) {
            self.chk_ok.insert(rid, true);
            return;
        }
        let _ = self.chk_ok.remove(&rid);
        self.chk_dead.insert(rid, true);
    }

    pub(module) fn check_fact_id(
        self: &mut Self,
        own: bool,
        fid: u32,
        pc: &mut Vector<u32>,
        f: u32,
        key: u64,
        sp: tok::Span,
    ) {
        if self.in_ghost {
            self.oblige_str(
                pc,
                f,
                OB_GHOST << 56 | 1 << 55 | key & 0x7FFFFFFFFFFFFFu64,
                sp,
                "cannot prove that this check of ghost code holds",
                "ghost code never runs: each of its checks is an obligation",
            );
        } else if self.no_panic && self.chain_depth == 0 {
            let mut ex = self.excused();
            if ex && !self.tm.is_true(self.pan_cond) && self.holds_within(pc, self.tm.not(self.pan_cond), SPLIT_STEPS) {
                ex = false;
            }
            self.oblige_str(
                pc,
                f,
                OB_PANIC << 56 | key & 0xFFFFFFFFFFFFFFu64,
                sp,
                "cannot prove that this check holds",
                NO_PANIC_NOTE,
            );
            if own && fid != NONE {
                if !ex {
                    self.note_proved(true, fid, self.ob_proved);
                } else {
                    self.note_check(true, fid, pc, f);
                }
            }
        } else if own && fid != NONE {
            self.note_check(true, fid, pc, f);
        }
        if self.def_walk && !self.tm.is_true(f) {
            self.def_guard = true;
        }
        pc.push(f);
    }

    pub(module) fn check_fact(self: &mut Self, pc: &mut Vector<u32>, f: u32, key: u64, sp: tok::Span) {
        self.check_fact_id(false, NONE, pc, f, key, sp);
    }
}
