// LIR loop closed-form polynomial/recurrence final-value evaluation and memory-run analysis.
import lir::loops::core as *;
import lir::loops::driver as *;
import lir::loops::vec_plan as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::eval as le;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;

extend LoopOpt {
    // Collapse pure side-effect-free counted loops with 1 or 2 linear-IV exits (such as default
    // `Iterator::advance_by` / `DoubleEndedIterator::advance_back_by` over pure counted iterators)
    // into closed-form `trips = min(rem1, rem2)` and final IV values before vectorization runs.
    pub(module) fn collapse_empty_counted(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        size: u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        if size > CF_SIZE || self.lblocks.len() == 0 || self.lblocks.len() > 3 {
            return false;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        // Trace the linear spine `h -> ... -> latch -> h` collecting at most 2 exit branches.
        let mut spine: [u32; 3] = [NONE, NONE, NONE];
        let mut nsp: usize = 0;
        let mut eb: [u32; 2] = [NONE, NONE];
        let mut ex_ed: [u32; 2] = [NONE, NONE];
        let mut stay_p: [u16; 2] = [0, 0];
        let mut neb: usize = 0;
        let mut be = NONE;
        let mut cur = h;
        for _ in 0..4 {
            if nsp >= 3 || cur != h && b.blocks[cur as usize].param_len != 0 {
                return false;
            }
            spine[nsp] = cur;
            nsp += 1;
            let bk = b.blocks[cur as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if !cf_pure(b, b.insts[i as usize]) {
                    return false;
                }
            }
            let t = term(b, cur);
            if t.op == O_JMP {
                let nx = b.edge_target(t.a);
                if nx == h {
                    be = t.a;
                    break;
                }
                if !self.inl[nx as usize] || b.edge_nargs(t.a) != 0 {
                    return false;
                }
                cur = nx;
            } else if t.op == O_BR {
                if neb >= 2 || (t.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(t.a) || b.insts[t.a as usize].op != O_ICMP {
                    return false;
                }
                let tb = b.edge_target(t.b);
                let fb = b.edge_target(t.c);
                let tin = self.inl[tb as usize];
                let fin = self.inl[fb as usize];
                if tin == fin {
                    return false;
                }
                let in_ed = ast::pick(tin, t.b, t.c);
                let out_ed = ast::pick(tin, t.c, t.b);
                let in_blk = b.edge_target(in_ed);
                let ci = b.insts[t.a as usize];
                eb[neb] = cur;
                ex_ed[neb] = out_ed;
                stay_p[neb] = ast::pick(tin, ci.aux, opposite(ci.aux));
                neb += 1;
                if in_blk == h {
                    be = in_ed;
                    break;
                }
                if b.edge_nargs(in_ed) != 0 {
                    return false;
                }
                cur = in_blk;
            } else {
                return false;
            }
        }
        if be == NONE || nsp != self.lblocks.len() || neb != 2 {
            return false;
        }
        let hb = b.blocks[h as usize];
        let np = hb.param_len as usize;
        if np == 0 || np > 8 {
            return false;
        }
        let pe = tp.a;
        let mut init_v: [Value; 8] = [VNONE; 8];
        let mut next_v: [Value; 8] = [VNONE; 8];
        let mut iv_ty: [u8; 8] = [T_NONE; 8];
        let mut iv_step: [i64; 8] = [0; 8];
        for q in 0..np {
            let pj = VPARAM | hb.param_start + q as u32;
            let ty = b.params[(hb.param_start + q as u32) as usize];
            let iv = b.edge_arg(pe, q as u32);
            let nv = b.edge_arg(be, q as u32);
            init_v[q] = iv;
            next_v[q] = nv;
            iv_ty[q] = ty;
            if nv == pj {
                iv_step[q] = 0;
                continue;
            }
            if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE || !self.defined_in(nv) {
                return false;
            }
            let si = b.insts[nv as usize];
            if is_int(ty) && ty != T_I128 {
                let w = type_bits(ty, ptr);
                let mut raw_s: u64 = 0;
                if si.op == O_ADD && si.a == pj && is_const(b, si.b) {
                    raw_s = raw_const(b, si.b);
                } else if si.op == O_ADD && si.b == pj && is_const(b, si.a) {
                    raw_s = raw_const(b, si.a);
                } else if si.op == O_SUB && si.a == pj && is_const(b, si.b) {
                    raw_s = 0u64.wrapping_sub(raw_const(b, si.b));
                } else {
                    return false;
                }
                let s = sign_extend(raw_s, w);
                if s == 0 || s == smin(w) {
                    return false;
                }
                iv_step[q] = s;
            } else if ty == T_PTR {
                if si.op == O_PTRADD && si.a == pj && si.b == VNONE {
                    let s = (si.c as i32) as i64;
                    if s == 0 {
                        return false;
                    }
                    iv_step[q] = s;
                } else {
                    return false;
                }
            } else {
                return false;
            }
        }
        // Match both exit conditions: each must compare a unit-step integer IV against an invariant bound.
        let mut ex_q: [usize; 2] = [0, 0];
        let mut ex_bnd: [Value; 2] = [VNONE, VNONE];
        let mut ex_stay: [u16; 2] = [0, 0];
        for r in 0..2 {
            let t = term(b, eb[r]);
            let ci = b.insts[t.a as usize];
            let (xv, bv, pr) = if self.defined_in(ci.a) && !self.defined_in(ci.b) {
                (ci.a, ci.b, stay_p[r])
            } else if self.defined_in(ci.b) && !self.defined_in(ci.a) {
                (ci.b, ci.a, mirror(stay_p[r]))
            } else {
                return false;
            };
            if !self.header_param(xv) {
                return false;
            }
            let qi = ((xv & ~VPARAM) - hb.param_start) as usize;
            if !is_int(iv_ty[qi]) || iv_ty[qi] == T_I128 {
                return false;
            }
            let s = iv_step[qi];
            let ok_up = s == 1 && (pr == C_ULT || pr == C_SLT);
            let ok_dn = s == -1 && (pr == C_UGT || pr == C_SGT || pr == C_NE && is_const(b, bv) && raw_const(b, bv) == 0);
            if !ok_up && !ok_dn {
                return false;
            }
            ex_q[r] = qi;
            ex_bnd[r] = bv;
            ex_stay[r] = if ok_dn && pr == C_NE {
                C_UGT
            } else {
                pr
            };
        }
        // Check that no instruction inside the loop (other than header params and pure constants on exit edges)
        // is used outside the loop.
        let mut ext_uses = Vector::<(u32, u32)>::new();
        for k in 0..b.blocks.len() {
            if self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[i as usize], &mut self.uses);
                for u in 0..self.uses.len() {
                    let v = self.uses[u];
                    if v == VNONE || !self.defined_in(v) {
                        continue;
                    }
                    if !self.header_param(v) {
                        return false;
                    }
                    if dpre[h as usize] > dpre[k] || dpost[k] > dpost[h as usize] {
                        return false;
                    }
                    ext_uses.push((i, v));
                }
            }
        }
        for r in 0..2 {
            let n = b.edge_nargs(ex_ed[r]);
            for j in 0..n {
                let a = b.edge_arg(ex_ed[r], j);
                if a != VNONE && self.defined_in(a) && !self.header_param(a) {
                    if (a & (VPARAM | VFLAG)) != 0 {
                        return false;
                    }
                    let op = b.insts[a as usize].op;
                    if op != O_ICONST && op != O_FCONST && op != O_SYMADDR && op != O_SLOTADDR {
                        return false;
                    }
                }
            }
        }
        // Emit closed-form trip counts and final IVs in a new block `xb` and retarget preheader `p -> xb`.
        let at = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
        let xb = b.blocks.len() as u32;
        let start = b.insts.len() as u32;
        let mut rem: [Value; 2] = [VNONE, VNONE];
        let z64 = b.push_at(iconst_of(T_I64, 0), at);
        for r in 0..2 {
            let qi = ex_q[r];
            let ty = iv_ty[qi];
            let iv = init_v[qi];
            let bv = ex_bnd[r];
            let cond = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: ex_stay[r], a: iv, b: bv, c: VNONE }, at);
            let diff = if iv_step[qi] > 0 {
                b.push_at(bin(O_SUB, ty, bv, iv), at)
            } else {
                b.push_at(bin(O_SUB, ty, iv, bv), at)
            };
            let diff64 = if ty == T_I64 {
                diff
            } else {
                b.push_at(Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: diff, b: VNONE, c: VNONE }, at)
            };
            rem[r] = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: cond, b: diff64, c: z64 }, at);
        }
        let take0 = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: rem[0], b: rem[1], c: VNONE }, at);
        let trips = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: take0, b: rem[0], c: rem[1] }, at);
        let mut fin_v: [Value; 8] = [VNONE; 8];
        for q in 0..np {
            let s = iv_step[q];
            if s == 0 {
                fin_v[q] = init_v[q];
                continue;
            }
            let ty = iv_ty[q];
            if is_int(ty) {
                let tr = if ty == T_I64 {
                    trips
                } else {
                    b.push_at(Inst { op: O_TRUNC, ty: ty, aux: 0, a: trips, b: VNONE, c: VNONE }, at)
                };
                if s == 1 {
                    fin_v[q] = b.push_at(bin(O_ADD, ty, init_v[q], tr), at);
                } else if s == -1 {
                    fin_v[q] = b.push_at(bin(O_SUB, ty, init_v[q], tr), at);
                } else {
                    let sv = b.push_at(iconst_of(ty, s as u64), at);
                    let delta = b.push_at(bin(O_MUL, ty, tr, sv), at);
                    fin_v[q] = b.push_at(bin(O_ADD, ty, init_v[q], delta), at);
                }
            } else {
                let pi = int_type(ptr);
                let tr = if pi == T_I64 {
                    trips
                } else {
                    b.push_at(Inst { op: O_TRUNC, ty: pi, aux: 0, a: trips, b: VNONE, c: VNONE }, at)
                };
                let sv = b.push_at(iconst_of(pi, s as u64), at);
                let delta = b.push_at(bin(O_MUL, pi, tr, sv), at);
                fin_v[q] = b.push_at(Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: init_v[q], b: delta, c: 0 }, at);
            }
        }
        let map_exit_val = |b2: &mut Body, v: Value| {
            if v == VNONE || !self.defined_in(v) {
                return v;
            }
            if self.header_param(v) {
                return fin_v[((v & ~VPARAM) - hb.param_start) as usize];
            }
            return b2.push_at(b2.insts[v as usize], at);
        };
        let t0 = b.edge_target(ex_ed[0]);
        let t1 = b.edge_target(ex_ed[1]);
        let n0 = b.edge_nargs(ex_ed[0]);
        let n1 = b.edge_nargs(ex_ed[1]);
        let mut a0 = Vector::<Value>::with_capacity(n0 as usize);
        let mut a1 = Vector::<Value>::with_capacity(n1 as usize);
        for j in 0..n0 {
            a0.push(map_exit_val(b, b.edge_arg(ex_ed[0], j)));
        }
        for j in 0..n1 {
            a1.push(map_exit_val(b, b.edge_arg(ex_ed[1], j)));
        }
        if t0 == t1 {
            let mut merged = Vector::<Value>::with_capacity(n0 as usize);
            for j in 0..n0 {
                if a0[j as usize] == a1[j as usize] {
                    merged.push(a0[j as usize]);
                } else {
                    let ty = b.type_of(a0[j as usize]);
                    merged.push(
                        b.push_at(
                            Inst { op: O_SELECT, ty: ty, aux: 0, a: take0, b: a0[j as usize], c: a1[j as usize] },
                            at,
                        ),
                    );
                }
            }
            let e = b.edge(t0, merged[0..merged.len()]);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }, at);
        } else {
            let e0 = b.edge(t0, a0[0..a0.len()]);
            let e1 = b.edge(t1, a1[0..a1.len()]);
            let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: take0, b: e0, c: e1 }, at);
        }
        let pb = b.blocks[p as usize];
        b.blocks.push(
            Block {
                start: start,
                len: b.insts.len() as u32 - start,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: pb.flags,
            },
        );
        if b.counts.len() + 1 == b.blocks.len() {
            b.counts.push(b.counts[p as usize]);
        }
        self.inl.push(false);
        while self.owner.len() < b.insts.len() {
            self.owner.push(xb);
        }
        // Replace any direct non-phi outside uses of header params with their closed-form final values.
        for u in 0..ext_uses.len() {
            let (inst_i, old_v) = ext_uses[u];
            let nv = fin_v[((old_v & ~VPARAM) - hb.param_start) as usize];
            let mut ti = b.insts[inst_i as usize];
            let f = op_form(ti.op);
            if lv::operand_a(f) && ti.a == old_v {
                ti.a = nv;
            }
            if lv::operand_b(f) && ti.b == old_v {
                ti.b = nv;
            }
            if lv::operand_c(f) && ti.c == old_v {
                ti.c = nv;
            }
            b.insts[inst_i as usize] = ti;
            if f == F_CALL || f == F_CALLIND {
                for q in ti.c..ti.c + ti.aux as u32 {
                    if b.pool[q as usize] == old_v {
                        b.pool[q as usize] = nv;
                    }
                }
            } else if f == F_VOP {
                for q in ti.a..ti.a + ti.b {
                    if b.pool[q as usize] == old_v {
                        b.pool[q as usize] = nv;
                    }
                }
            }
            b.succ_edges(ti, &mut self.edges);
            for ei in 0..self.edges.len() {
                let ed = self.edges[ei];
                for q in 0..b.edge_nargs(ed) {
                    if b.edge_arg(ed, q) == old_v {
                        b.pool[(ed + 2 + q) as usize] = nv;
                    }
                }
            }
        }
        let pe_new = b.edge(xb, []);
        b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: pe_new, b: 0, c: 0 };
        return true;
    }

    // Replaces loop-exit values with closed-form polynomials in the trip count (via Newton forward
    // differences over `Poly` recurrences) and lowers contiguous store/copy loops into `O_MEMSET`/`O_MEMCPY`.
    // Soundness: checks overflow/modular precision bounds, single non-panic exit, and alias safety for `MemRun`.
    pub(module) fn final_values(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        size: u32,
        budget: u32,
        dpre: []u32,
        dpost: []u32,
        cl: Classes,
    ) bool {
        if size > CF_SIZE || term(b, p).op != O_JMP || b.edge_target(term(b, p).a) != h {
            return false;
        }
        let mut eb = NONE;
        let mut pure = true;
        let mut other_impure = false;
        let mut panic_blk = NONE;
        let mut sts = StaticVector::<u32, MR_PAIRS>::new();
        let mut lds = StaticVector::<u32, MR_PAIRS>::new();
        let mut ck_ops = StaticVector::<u32, 8>::new();
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let u = b.insts[i as usize];
                if cf_pure(b, u) {
                    continue;
                }
                if (u.op == O_STORE || u.op == O_MEMSET) && sts.len() < MR_PAIRS {
                    sts.push(i);
                } else if u.op == O_LOAD && lds.len() < MR_PAIRS {
                    lds.push(i);
                } else if (u.op == O_ADDO || u.op == O_SUBO) && !is_vec(u.ty) && ck_ops.len() < 8 {
                    pure = false;
                    ck_ops.push(i);
                } else {
                    pure = false;
                    other_impure = true;
                }
            }
            let t = term(b, k);
            if t.op != O_JMP && t.op != O_BR && t.op != O_SWITCH {
                if t.op != O_PANIC && t.op != O_UNREACHABLE && t.op != O_RET {
                    return false;
                }
                pure = false;
                other_impure = true;
            }
            b.succ_edges(t, &mut self.edges);
            for e in 0..self.edges.len() {
                let x = b.edge_target(self.edges[e]);
                if self.inl[x as usize] {
                    continue;
                }
                let op = term(b, x).op;
                if op == O_PANIC || op == O_UNREACHABLE {
                    pure = false;
                    if op == O_PANIC && b.blocks[x as usize].param_len == 0 && b.edge_nargs(self.edges[e]) == 0 {
                        if panic_blk == NONE {
                            panic_blk = x;
                        } else if panic_blk != x {
                            other_impure = true;
                        }
                    } else {
                        other_impure = true;
                    }
                    continue;
                }
                if eb != NONE {
                    return false;
                }
                eb = k;
            }
        }
        if eb == NONE || !self.pure_latch_suffix(b, h, eb, dpre, dpost) || !self.cf_test(b, ptr, h, p, eb) {
            return false;
        }
        let mut ck_guards = StaticVector::<CkGuard, 8>::new();
        let mut ck_mode = false;
        if !pure && !other_impure && sts.len() == 0 && lds.len() == 0 && ck_ops.len() > 0 && panic_blk != NONE {
            if self.analyze_ck_ops(b, ptr, h, eb, panic_blk, &ck_ops, &mut ck_guards) {
                ck_mode = true;
            }
        }
        let mut run = Option::<MemRun>::None;
        let st = if sts.len() == 1 {
            sts[0]
        } else {
            NONE
        };
        let ld = if lds.len() == 1 {
            lds[0]
        } else {
            NONE
        };
        let rest = (b.blocks[h as usize].flags & (BLOCK_NOVEC | BLOCK_EPI)) != 0;
        if st != NONE && lds.len() <= 1 && pure && !rest {
            run = self.mem_run(b, ptr, cl, h, eb, st, ld);
        } else if sts.len() > 1 && lds.len() == sts.len() && pure && !rest {
            let mut all_st = true;
            for q in 0..sts.len() {
                if b.insts[sts[q] as usize].op != O_STORE {
                    all_st = false;
                    break;
                }
            }
            if all_st {
                run = self.mem_pairs(b, ptr, cl, h, eb, &sts, &lds);
            }
        }
        if (sts.len() != 0 || lds.len() != 0) && run.is_none() {
            pure = false;
        }
        let eff_pure = pure || ck_mode;
        if !eff_pure && self.cf_guard || !self.close_plan(b, h, dpre, dpost) {
            return false;
        }
        let t0 = term(b, eb);
        let out0 = ast::pick(self.inl[b.edge_target(t0.b) as usize], t0.c, t0.b);
        self.cf_leave.truncate(0);
        for q in 0..b.edge_nargs(out0) {
            self.cf_leave.push(b.edge_arg(out0, q));
        }
        let otg = b.edge_target(out0);
        if self.lout.len() != 0 && self.tused[otg as usize] {
            let mut mask: u32 = 0;
            for ti in 0..self.tgts.len() {
                if self.tgts[ti] == otg {
                    mask = self.tmask[ti];
                    break;
                }
            }
            for q in 0..self.lout.len() {
                if (mask & 1u32 << q as u32) != 0 {
                    self.cf_leave.push(self.lout[q]);
                }
            }
        }
        // Analyze loop-carried polynomial facts for exit values and verify closed-form cost fits `budget`.
        self.cf_allow_ov = ck_mode;
        self.cf_resolve(b, ptr);
        let na = self.cf_leave.len() as u32;
        fill(&mut self.cf_poly, na as usize, false);
        let mut d: u32 = 0;
        let mut any = false;
        let qi = ((self.cf_q & ~VPARAM) - b.blocks[h as usize].param_start) as usize;
        let qn = self.cf_next[qi];
        let known = is_const(b, self.cf_init[qi]) && (self.cf_bound == VNONE || is_const(b, self.cf_bound));
        for q in 0..na {
            let v = self.cf_leave[q as usize];
            if !eff_pure && !known && (v == self.cf_q || v == self.cf_x || v == qn) {
                continue;
            }
            if self.defined_in(v) {
                let f = self.fact(b, ptr, v);
                let w = type_bits(b.type_of(v), ptr);
                if f.st != PS_YES || !f.rng && f.m < w || f.deg >= 2 && w.max(self.cf_w) + factorial_twos(f.deg) > 128 {
                    if eff_pure {
                        self.cf_allow_ov = false;
                        return false;
                    }
                    continue;
                }
                self.cf_poly[q as usize] = true;
                any = true;
                d = d.max(f.deg);
            }
        }
        if !eff_pure && !any {
            self.cf_allow_ov = false;
            return false;
        }
        fill(&mut self.cf_idx, b.insts.len(), NONE);
        fill(&mut self.cf_need, self.cf_init.len(), false);
        self.cf_order.truncate(0);
        if !self.cf_visit(b, self.cf_x) {
            self.cf_allow_ov = false;
            return false;
        }
        for q in 0..na {
            if self.cf_poly[q as usize] && !self.cf_visit(b, self.cf_leave[q as usize]) {
                self.cf_allow_ov = false;
                return false;
            }
        }
        if self.cf_order.len() as u32 * (d + 1) > budget {
            self.cf_allow_ov = false;
            return false;
        }
        self.close_apply(b);
        let t = term(b, eb);
        let out = ast::pick(self.inl[b.edge_target(t.b) as usize], t.c, t.b);
        let xb = b.blocks.len() as u32;
        let start = b.insts.len() as u32;
        let ps = b.params.len() as u32;
        let mut np2: u16 = 0;
        for q in 0..na {
            let v = b.edge_arg(out, q);
            if self.defined_in(v) && !self.cf_poly[q as usize] {
                b.params.push(b.type_of(v));
                np2 += 1;
            }
        }
        let at = b.blocks[eb as usize].start + b.blocks[eb as usize].len - 1;
        self.cf_at = at;
        let n = self.cf_order.len();
        let np = self.cf_init.len();
        fill(&mut self.cf_val, n * (d as usize + 1), VNONE);
        fill(&mut self.cf_pv, np * (d as usize + 1), VNONE);
        for k in 0..d + 1 {
            for j in 0..np {
                if self.cf_need[j] {
                    self.cf_pv[k as usize * np + j] = if k == 0 {
                        self.cf_init[j]
                    } else {
                        self.cf_of(b, self.cf_next[j], k - 1)
                    };
                }
            }
            for o in 0..n {
                let i = self.cf_order[o];
                let mut c = b.insts[i as usize];
                if ck_mode && (c.op == O_ADDO || c.op == O_SUBO) {
                    c.op = ast::pick(c.op == O_ADDO, O_ADD, O_SUB);
                    c.aux = 0;
                }
                let f = op_form(c.op);
                if lv::operand_a(f) {
                    c.a = self.cf_of(b, c.a, k);
                }
                if lv::operand_b(f) && c.b != VNONE {
                    c.b = self.cf_of(b, c.b, k);
                }
                if lv::operand_c(f) {
                    c.c = self.cf_of(b, c.c, k);
                }
                self.cf_val[k as usize * n + o] = b.push_at(c, i);
            }
        }
        let x0 = self.cf_of(b, self.cf_x, 0);
        let count = self.cf_count(b, x0);
        let mut did_ck_split = false;
        let mut ok_blk: u32 = NONE;
        let mut ok_start: u32 = 0;
        let pb = b.blocks[p as usize];
        let target = b.edge_target(out);
        if ck_mode {
            let ovf = self.emit_ck_guards(b, ptr, count, &ck_guards, at);
            if ovf != VNONE {
                ok_blk = xb + 1;
                let e_panic = b.edge(panic_blk, []);
                let e_ok = b.edge(ok_blk, []);
                let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: ovf, b: e_panic, c: e_ok }, at);
                b.blocks.push(
                    Block {
                        start: start,
                        len: b.insts.len() as u32 - start,
                        param_start: ps,
                        param_len: np2,
                        flags: pb.flags,
                    },
                );
                if b.counts.len() + 1 == b.blocks.len() {
                    b.counts.push(b.counts[p as usize]);
                }
                self.inl.push(false);
                while self.powner.len() < b.params.len() {
                    self.powner.push(xb);
                }
                while self.owner.len() < b.insts.len() {
                    self.owner.push(xb);
                }
                ok_start = b.insts.len() as u32;
                did_ck_split = true;
            }
        }
        self.args.truncate(0);
        let mut kept: u32 = 0;
        for q in 0..na {
            let v = b.edge_arg(out, q);
            let r = if self.cf_poly[q as usize] {
                self.cf_value(b, ptr, p, x0, v, count)
            } else if self.defined_in(v) {
                kept += 1;
                VPARAM | ps + kept - 1
            } else {
                v
            };
            self.args.push(r);
        }
        self.cf_allow_ov = false;
        let mut did_mb = false;
        let mut mstart: u32 = 0;
        let mut mb: u32 = NONE;
        if let Some(m) = run {
            if m.dst_load != NONE && m.extra == 0 {
                let z = b.push_at(iconst_of(b.type_of(count), 0), at);
                let nz = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: count, b: z, c: VNONE }, at);
                mb = xb + 1;
                let e_run = b.edge(mb, []);
                let e_skip = b.edge(b.edge_target(out), &self.args);
                let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: nz, b: e_run, c: e_skip }, at);
                did_mb = true;
            } else if m.dst_load != NONE {
                let mut mm = m;
                mm.dst = b.push_at(b.insts[m.dst_load as usize], at);
                self.mem_put(b, ptr, mm, count);
            } else {
                self.mem_put(b, ptr, m, count);
            }
        }
        if !did_mb {
            let e = b.edge(target, &self.args);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }, at);
        }
        if did_ck_split {
            b.blocks.push(
                Block {
                    start: ok_start,
                    len: b.insts.len() as u32 - ok_start,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            while self.owner.len() < b.insts.len() {
                self.owner.push(ok_blk);
            }
        } else {
            b.blocks.push(
                Block {
                    start: start,
                    len: b.insts.len() as u32 - start,
                    param_start: ps,
                    param_len: np2,
                    flags: pb.flags,
                },
            );
            if b.counts.len() + 1 == b.blocks.len() {
                let xc = if eff_pure {
                    b.counts[p as usize]
                } else {
                    b.counts[eb as usize].min(b.counts[target as usize])
                };
                b.counts.push(xc);
            }
            self.inl.push(false);
            while self.powner.len() < b.params.len() {
                self.powner.push(xb);
            }
        }
        if did_mb {
            while self.owner.len() < b.insts.len() {
                self.owner.push(xb);
            }
            mstart = b.insts.len() as u32;
            let mut mm = run.unwrap();
            mm.dst = b.push_at(b.insts[mm.dst_load as usize], at);
            self.mem_put(b, ptr, mm, count);
            let e_done = b.edge(target, &self.args);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_done, b: 0, c: 0 }, at);
            b.blocks.push(
                Block {
                    start: mstart,
                    len: b.insts.len() as u32 - mstart,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            while self.owner.len() < b.insts.len() {
                self.owner.push(mb);
            }
        }
        if !eff_pure {
            self.proxy.push(target);
            self.args.truncate(0);
            for q in 0..na {
                let v = b.edge_arg(out, q);
                if self.defined_in(v) && !self.cf_poly[q as usize] {
                    self.args.push(v);
                }
            }
            let ex = b.edge(xb, &self.args);
            let ti = (b.blocks[eb as usize].start + b.blocks[eb as usize].len - 1) as usize;
            let mut tt = b.insts[ti];
            if tt.b == out {
                tt.b = ex;
            } else {
                tt.c = ex;
            }
            b.insts[ti] = tt;
            while self.owner.len() < b.insts.len() {
                self.owner.push(xb);
            }
            return true;
        }
        self.proxy.push(p);
        if did_mb || did_ck_split {
            self.proxy.push(p);
        }
        if !did_ck_split {
            while self.owner.len() < b.insts.len() {
                self.owner.push(xb);
            }
        }
        let mut to = xb;
        if self.cf_guard {
            to = b.blocks.len() as u32;
            let gs = b.insts.len() as u32;
            let ty = b.type_of(self.cf_bound);
            let lim = b.push_at(iconst_of(ty, self.cf_limit), at);
            let cond = if self.cf_up {
                ast::pick(self.cf_signed, C_SLE, C_ULE)
            } else {
                ast::pick(self.cf_signed, C_SGE, C_UGE)
            };
            let g = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: cond, a: self.cf_bound, b: lim, c: VNONE }, at);
            let ex = b.edge(xb, []);
            let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: g, b: ex, c: term(b, p).a }, at);
            b.blocks.push(
                Block {
                    start: gs,
                    len: b.insts.len() as u32 - gs,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            self.proxy.push(p);
        }
        let pe = b.edge(to, []);
        b.insts[(pb.start + pb.len - 1) as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: pe, b: 0, c: 0 };
        while self.owner.len() < b.insts.len() {
            self.owner.push(to);
        }
        return true;
    }

    const fn pure_latch_suffix(self: &Self, b: &Body, h: u32, eb: u32, dpre: []u32, dpost: []u32) bool {
        if eb == h || eb == self.latch {
            return true;
        }
        let t = term(b, eb);
        if t.op != O_BR {
            return false;
        }
        let stay_e = if self.inl[b.edge_target(t.b) as usize] {
            t.b
        } else if self.inl[b.edge_target(t.c) as usize] {
            t.c
        } else {
            return false;
        };
        if b.edge_nargs(stay_e) != 0 {
            return false;
        }
        let mut cur = b.edge_target(stay_e);
        let mut steps: usize = 0;
        while steps < self.lblocks.len() {
            steps += 1;
            if !self.inl[cur as usize] || cur == h || b.blocks[cur as usize].param_len != 0 || dpre[eb as usize] > dpre[cur as usize] || dpost[cur as usize] > dpost[eb as usize] {
                return false;
            }
            let bk = b.blocks[cur as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if !cf_pure(b, b.insts[i as usize]) {
                    return false;
                }
            }
            let tc = term(b, cur);
            if tc.op != O_JMP {
                return false;
            }
            if cur == self.latch {
                return b.edge_target(tc.a) == h;
            }
            if b.edge_nargs(tc.a) != 0 {
                return false;
            }
            cur = b.edge_target(tc.a);
        }
        return false;
    }

    fn analyze_ck_ops(
        self: &mut Self,
        b: &Body,
        ptr: u32,
        h: u32,
        eb: u32,
        panic_blk: u32,
        ck_ops: &StaticVector<u32, 8>,
        out: &mut StaticVector<CkGuard, 8>,
    ) bool {
        if self.cf_ne || self.cf_bits != CB_NONE {
            return false;
        }
        // Verify linear body chain `h -> ... -> eb` (with only checked-op overflow branches to `panic_blk`)
        // and no checked ops in the post-`eb` latch suffix.
        self.uchain.truncate(0);
        let mut cur = h;
        let mut reached_eb = false;
        for _ in 0..self.lblocks.len() {
            if !self.inl[cur as usize] || cur != h && b.blocks[cur as usize].param_len != 0 || self.uchain.contains(
                &cur,
            ) {
                return false;
            }
            self.uchain.push(cur);
            if cur == eb {
                reached_eb = true;
                break;
            }
            let tc = term(b, cur);
            if tc.op == O_JMP {
                let nxt = b.edge_target(tc.a);
                if b.edge_nargs(tc.a) != 0 || !self.inl[nxt as usize] || nxt == h {
                    return false;
                }
                cur = nxt;
            } else if tc.op == O_BR && (tc.a & VFLAG) != 0 {
                let fop = tc.a & ~VFLAG;
                let mut in_ck = false;
                for ci in 0..ck_ops.len() {
                    if ck_ops[ci] == fop {
                        in_ck = true;
                        break;
                    }
                }
                if !in_ck || b.edge_target(tc.b) != panic_blk || b.edge_nargs(tc.b) != 0 || b.edge_nargs(tc.c) != 0 {
                    return false;
                }
                let nxt = b.edge_target(tc.c);
                if !self.inl[nxt as usize] || nxt == h {
                    return false;
                }
                cur = nxt;
            } else {
                return false;
            }
        }
        if !reached_eb {
            return false;
        }
        // If `eb == h` (top-tested), also walk the body chain after `h` down to `self.latch` so all
        // checked ops execute unconditionally `count` times; if `eb != h`, checked ops before `eb` execute `count + 1` times.
        let has_plus1 = eb != h;
        if eb == h {
            let th = term(b, h);
            let body_e = ast::pick(self.inl[b.edge_target(th.b) as usize], th.b, th.c);
            if b.edge_nargs(body_e) != 0 {
                return false;
            }
            let mut bcur = b.edge_target(body_e);
            for _ in 1..self.lblocks.len() {
                if !self.inl[bcur as usize] || b.blocks[bcur as usize].param_len != 0 || self.uchain.contains(&bcur) {
                    return false;
                }
                self.uchain.push(bcur);
                let tc = term(b, bcur);
                if bcur == self.latch {
                    if tc.op != O_JMP || b.edge_target(tc.a) != h {
                        return false;
                    }
                    break;
                }
                if tc.op == O_JMP {
                    if b.edge_nargs(tc.a) != 0 {
                        return false;
                    }
                    bcur = b.edge_target(tc.a);
                } else if tc.op == O_BR && (tc.a & VFLAG) != 0 {
                    let fop = tc.a & ~VFLAG;
                    let mut in_ck = false;
                    for ci in 0..ck_ops.len() {
                        if ck_ops[ci] == fop {
                            in_ck = true;
                            break;
                        }
                    }
                    if !in_ck || b.edge_target(tc.b) != panic_blk || b.edge_nargs(tc.b) != 0 || b.edge_nargs(tc.c) != 0 {
                        return false;
                    }
                    bcur = b.edge_target(tc.c);
                } else {
                    return false;
                }
            }
            if self.uchain.len() != self.lblocks.len() {
                return false;
            }
        }
        let hb = b.blocks[h as usize];
        let qi = ((self.cf_q & ~VPARAM) - hb.param_start) as usize;
        let iv_init = self.cf_init[qi];
        let iv_has_const = is_const(b, iv_init);
        let iv0_s: i128 = if iv_has_const {
            if self.cf_signed {
                sign_extend(raw_const(b, iv_init), self.cf_w)
            } else {
                u64_to_i128(raw_const(b, iv_init) & mask_of(self.cf_w))
            }
        } else {
            0
        };
        let iv_d_s: i128 = if self.cf_up {
            u64_to_i128(self.cf_c)
        } else {
            0i128 - u64_to_i128(self.cf_c)
        };
        for ci in 0..ck_ops.len() {
            let op_i = ck_ops[ci];
            let ob = self.owner[op_i as usize];
            if !self.uchain.contains(&ob) {
                return false;
            }
            // Verify `VFLAG | op_i` is only used by `O_BR` targeting `panic_blk`.
            let flag = VFLAG | op_i;
            let mut saw_br = false;
            for bk_i in 0..b.blocks.len() {
                let bk = b.blocks[bk_i];
                for ii in bk.start..bk.start + bk.len {
                    let ti = b.insts[ii as usize];
                    let fm = op_form(ti.op);
                    if ti.op == O_BR && ti.a == flag {
                        if !self.inl[bk_i] || b.edge_target(ti.b) != panic_blk || !self.inl[b.edge_target(ti.c) as usize] {
                            return false;
                        }
                        saw_br = true;
                        continue;
                    }
                    if lv::operand_a(fm) && ti.a == flag || lv::operand_b(fm) && ti.b == flag || lv::operand_c(fm) && ti.c == flag {
                        return false;
                    }
                    if fm == F_CALL || fm == F_CALLIND {
                        for ai in 0..ti.aux as u32 {
                            if b.pool[(ti.c + ai) as usize] == flag {
                                return false;
                            }
                        }
                    } else if fm == F_VOP || fm == F_ASM {
                        for ai in 0..ti.b {
                            if b.pool[(ti.a + ai) as usize] == flag {
                                return false;
                            }
                        }
                    }
                    if fm == F_JMP || fm == F_BR || fm == F_SWITCH {
                        self.edges.truncate(0);
                        b.succ_edges(ti, &mut self.edges);
                        for ei in 0..self.edges.len() {
                            for ai in 0..b.edge_nargs(self.edges[ei]) {
                                if b.edge_arg(self.edges[ei], ai) == flag {
                                    return false;
                                }
                            }
                        }
                    }
                }
            }
            if !saw_br {
                return false;
            }
            let u = b.insts[op_i as usize];
            let acc_ty = u.ty;
            if !is_int(acc_ty) || acc_ty == T_I128 || is_vec(acc_ty) {
                return false;
            }
            let acc_bits = type_bits(acc_ty, ptr);
            let mut qa: usize = self.cf_next.len();
            for j in 0..self.cf_next.len() {
                if self.cf_next[j] == op_i {
                    qa = j;
                    break;
                }
            }
            if qa >= self.cf_next.len() {
                return false;
            }
            let acc = VPARAM | hb.param_start + qa as u32;
            let is_sub = u.op == O_SUBO;
            let step = if !is_sub {
                if u.a == acc {
                    u.b
                } else if u.b == acc {
                    u.a
                } else {
                    VNONE
                }
            } else if u.a == acc {
                u.b
            } else {
                VNONE
            };
            if step == VNONE {
                return false;
            }
            let is_signed = (u.aux & OV_SIGNED) != 0;
            let lo_lim: i128 = if is_signed {
                smin(acc_bits)
            } else {
                0i128
            };
            let hi_lim: i128 = if is_signed {
                smax(acc_bits)
            } else {
                u64_to_i128(mask_of(acc_bits))
            };
            let span_room: u128 = (hi_lim - lo_lim) as u128;
            let mut eff_t0: i128 = 0;
            let mut eff_td: i128 = 0;
            let mut need_iv_sign_cap = false;
            if is_const(b, step) {
                let c_raw: i128 = if is_signed {
                    sign_extend(raw_const(b, step), acc_bits)
                } else {
                    u64_to_i128(raw_const(b, step) & mask_of(acc_bits))
                };
                eff_t0 = if is_sub {
                    0i128 - c_raw
                } else {
                    c_raw
                };
            } else if iv_has_const {
                let mut ok_iv = false;
                if step == self.cf_q {
                    if self.cf_signed == is_signed || self.cf_signed && iv0_s >= 0 && self.cf_up {
                        ok_iv = true;
                    } else if !self.cf_signed && is_signed && self.cf_up {
                        ok_iv = true;
                        need_iv_sign_cap = true;
                    }
                } else if (step & (VPARAM | VFLAG)) == 0 {
                    let st = b.insts[step as usize];
                    if st.op == O_SEXT && st.a == self.cf_q && self.cf_signed {
                        ok_iv = true;
                    } else if st.op == O_ZEXT && st.a == self.cf_q && (!self.cf_signed || iv0_s >= 0 && self.cf_up) {
                        ok_iv = true;
                    }
                }
                if !ok_iv {
                    return false;
                }
                eff_t0 = if is_sub {
                    0i128 - iv0_s
                } else {
                    iv0_s
                };
                eff_td = if is_sub {
                    0i128 - iv_d_s
                } else {
                    iv_d_s
                };
            } else {
                return false;
            }
            let pos = eff_t0 >= 0 && eff_td >= 0;
            let neg_m = eff_t0 <= 0 && eff_td <= 0;
            if !pos && !neg_m {
                return false;
            }
            let a_t0: u128 = if eff_t0 < 0 {
                (0i128 - eff_t0) as u128
            } else {
                eff_t0 as u128
            };
            let a_td: u128 = if eff_td < 0 {
                (0i128 - eff_td) as u128
            } else {
                eff_td as u128
            };
            let acc0 = self.cf_init[qa];
            let const_acc0 = is_const(b, acc0);
            let k_max = if const_acc0 {
                let a0_s: i128 = if is_signed {
                    sign_extend(raw_const(b, acc0), acc_bits)
                } else {
                    u64_to_i128(raw_const(b, acc0) & mask_of(acc_bits))
                };
                let room: u128 = if pos {
                    (hi_lim - a0_s) as u128
                } else {
                    (a0_s - lo_lim) as u128
                };
                mono_poly_kmax(room, a_t0, a_td)
            } else {
                mono_poly_kmax(span_room, a_t0, a_td)
            };
            if need_iv_sign_cap {
                if k_max > i128_max_u() {
                    return false;
                }
                let ok_cap = if let Some(sp) = (k_max as i128).checked_mul(&iv_d_s) {
                    if let Some(end_v) = iv0_s.checked_add(&sp) {
                        end_v <= smax(self.cf_w)
                    } else {
                        false
                    }
                } else {
                    false
                };
                if !ok_cap {
                    return false;
                }
            }
            out.push(
                CkGuard {
                    acc_ty: acc_ty,
                    acc_bits: acc_bits,
                    acc0: acc0,
                    is_signed: is_signed,
                    pos: pos,
                    const_acc0: const_acc0,
                    deg2: a_td > 0,
                    k_max: k_max,
                    a_t0: a_t0,
                    a_td: a_td,
                    has_plus1: has_plus1,
                },
            );
        }
        return out.len() > 0;
    }

    fn emit_ck_guards(self: &Self, b: &mut Body, ptr: u32, count: Value, guards: &StaticVector<CkGuard, 8>, at: u32) Value {
        let cty = b.type_of(count);
        let cw = type_bits(cty, ptr);
        let c_max = mask_of(cw) as u128;
        let mut ovf = VNONE;
        for gi in 0..guards.len() {
            let g = guards[gi];
            let mut g_ovf = VNONE;
            if g.k_max > u64::MAX {
                continue;
            }
            let too_big: Value = if g.has_plus1 && g.k_max == 0 {
                b.push_at(iconst(T_I8, 1), at)
            } else {
                let lim_cnt: u128 = if g.has_plus1 {
                    g.k_max - 1
                } else {
                    g.k_max
                };
                if lim_cnt >= c_max {
                    VNONE
                } else {
                    let lc = b.push_at(iconst_of(cty, lim_cnt as u64), at);
                    b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: count, b: lc, c: VNONE }, at)
                }
            };
            if g.const_acc0 {
                g_ovf = too_big;
            } else if g.has_plus1 && g.k_max == 0 {
                g_ovf = too_big;
            } else {
                let ew_ty = ast::pick(cw >= g.acc_bits, cty, g.acc_ty);
                let ew_bits = type_bits(ew_ty, ptr);
                let mut e_w = cf_conv(b, count, cw, ew_ty, ptr, at);
                if g.has_plus1 {
                    let one = b.push_at(iconst_of(ew_ty, 1), at);
                    e_w = b.push_at(bin(O_ADD, ew_ty, e_w, one), at);
                }
                let e_acc = cf_conv(b, e_w, ew_bits, g.acc_ty, ptr, at);
                let mut delta = if g.a_t0 == 0 {
                    b.push_at(iconst_of(g.acc_ty, 0), at)
                } else if g.a_t0 == 1 {
                    e_acc
                } else {
                    let c0 = b.push_at(iconst_of(g.acc_ty, g.a_t0 as u64), at);
                    b.push_at(bin(O_MUL, g.acc_ty, e_acc, c0), at)
                };
                if g.deg2 {
                    let one = b.push_at(iconst_of(g.acc_ty, 1), at);
                    let zero = b.push_at(iconst_of(g.acc_ty, 0), at);
                    let em1 = b.push_at(bin(O_SUB, g.acc_ty, e_acc, one), at);
                    let lsb = b.push_at(bin(O_AND, g.acc_ty, e_acc, one), at);
                    let even = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: lsb, b: zero, c: VNONE }, at);
                    let half_e = b.push_at(bin(O_LSHR, g.acc_ty, e_acc, one), at);
                    let half_m = b.push_at(bin(O_LSHR, g.acc_ty, em1, one), at);
                    let fe = b.push_at(Inst { op: O_SELECT, ty: g.acc_ty, aux: 0, a: even, b: half_e, c: e_acc }, at);
                    let fm = b.push_at(Inst { op: O_SELECT, ty: g.acc_ty, aux: 0, a: even, b: em1, c: half_m }, at);
                    let tri = b.push_at(bin(O_MUL, g.acc_ty, fe, fm), at);
                    let t2 = if g.a_td == 1 {
                        tri
                    } else {
                        let cd = b.push_at(iconst_of(g.acc_ty, g.a_td as u64), at);
                        b.push_at(bin(O_MUL, g.acc_ty, tri, cd), at)
                    };
                    delta = if g.a_t0 == 0 {
                        t2
                    } else {
                        b.push_at(bin(O_ADD, g.acc_ty, delta, t2), at)
                    };
                }
                let lim_u: u64 = if g.pos {
                    type_max(g.acc_bits, g.is_signed)
                } else {
                    type_min(g.acc_bits, g.is_signed)
                };
                let lim_v = b.push_at(iconst_of(g.acc_ty, lim_u), at);
                let room = if g.pos {
                    b.push_at(bin(O_SUB, g.acc_ty, lim_v, g.acc0), at)
                } else {
                    b.push_at(bin(O_SUB, g.acc_ty, g.acc0, lim_v), at)
                };
                let over_room = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: delta, b: room, c: VNONE }, at);
                g_ovf = if too_big == VNONE {
                    over_room
                } else {
                    b.push_at(bin(O_OR, T_I8, too_big, over_room), at)
                };
            }
            if g_ovf != VNONE {
                ovf = if ovf == VNONE {
                    g_ovf
                } else {
                    b.push_at(bin(O_OR, T_I8, ovf, g_ovf), at)
                };
            }
        }
        return ovf;
    }

    fn mem_run(self: &mut Self, b: &Body, ptr: u32, cl: Classes, h: u32, eb: u32, st: u32, ld: u32) Option<MemRun> {
        let none = Option::<MemRun>::None;
        if self.lblocks.len() > 2 {
            return none;
        }
        let sb = self.owner[st as usize];
        let extra: u32 = if sb == h {
            1
        } else if eb == h && sb == self.latch {
            0
        } else {
            return none;
        };
        let t = b.insts[st as usize];
        let is_mset = t.op == O_MEMSET;
        let ty = b.type_of(t.b);
        let n = if is_mset {
            if !is_const(b, t.c) {
                return none;
            }
            let nc = raw_const(b, t.c);
            if nc == 0 || nc > PTR_SCALE as u64 {
                return none;
            }
            nc as u32
        } else {
            if !is_int(ty) || ty == T_I128 || (t.aux & MEM_VOLATILE) != 0 {
                return none;
            }
            type_bytes(ty, ptr)
        };
        let mut dst_load = NONE;
        let mut copy_ld = ld;
        if ld != NONE && (is_mset || t.b != ld) {
            let l = b.insts[ld as usize];
            let ltag = tbaa(l);
            let stag = if is_mset {
                0
            } else {
                tbaa(t)
            };
            let apart_ld = self.apart(cl, st, ld) || ltag != 0 && stag != 0 && ltag != stag;
            if l.op == O_LOAD && l.ty == T_PTR && (l.aux & MEM_VOLATILE) == 0 && !self.defined_in(l.a) && self.owner[ld as usize] == sb && apart_ld && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.read_only_by(
                b,
                ld,
                t.a,
            ) {
                dst_load = ld;
                copy_ld = NONE;
            } else {
                return none;
            }
        }
        if is_mset && copy_ld != NONE {
            return none;
        }
        let (dst, idx, doff) = self.run_addr(b, h, t.a, ast::pick(is_mset, 0u32, t.c), n, dst_load);
        if dst == VNONE {
            return none;
        }
        let mut m = MemRun {
            copy: copy_ld != NONE,
            dst: ast::pick(dst_load == NONE, dst, VNONE),
            dst_load: dst_load,
            src: VNONE,
            idx: idx,
            scale: n,
            doff: doff,
            soff: 0,
            byte: VNONE,
            k: 0,
            extra: extra,
        };
        if copy_ld == NONE {
            if self.defined_in(t.b) {
                return none;
            }
            if is_mset || n == 1 {
                m.byte = t.b;
                return Some(m);
            }
            if !is_const(b, t.b) {
                return none;
            }
            let k = raw_const(b, t.b) & mask_of(8 * n);
            let c = k & 0xFF;
            for q in 1..n {
                if (k >> (8 * q) as u64 & 0xFF) != c {
                    return none;
                }
            }
            m.k = c;
            return Some(m);
        }
        let l = b.insts[copy_ld as usize];
        if t.b != copy_ld || l.ty != ty || (l.aux & MEM_VOLATILE) != 0 || !self.apart(cl, st, copy_ld) {
            return none;
        }
        if !self.read_only_by(b, copy_ld, st) {
            return none;
        }
        let (src, sidx, soff) = self.run_addr(b, h, l.a, l.c, n, VNONE);
        if src == VNONE || sidx != idx {
            return none;
        }
        m.src = src;
        m.soff = soff;
        return Some(m);
    }

    fn read_only_by(self: &mut Self, b: &Body, v: Value, by: u32) bool {
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            for i in bk.start..bk.start + bk.len {
                if i == by {
                    continue;
                }
                let u = b.insts[i as usize];
                lv::uses(b, u, &mut self.uses);
                for q in 0..self.uses.len() {
                    if self.uses[q] == v {
                        return false;
                    }
                }
                b.succ_edges(u, &mut self.edges);
                for e in 0..self.edges.len() {
                    for q in 0..b.edge_nargs(self.edges[e]) {
                        if b.edge_arg(self.edges[e], q) == v {
                            return false;
                        }
                    }
                }
            }
        }
        return true;
    }

    fn mem_pairs(self: &mut Self, b: &Body, ptr: u32, cl: Classes, h: u32, eb: u32, sts: []u32, lds: []u32) Option<
        MemRun
    > {
        let none = Option::<MemRun>::None;
        if self.lblocks.len() > 2 {
            return none;
        }
        let sb = self.owner[sts[0] as usize];
        let extra: u32 = if sb == h {
            1
        } else if eb == h && sb == self.latch {
            0
        } else {
            return none;
        };
        let a0 = b.insts[sts[0] as usize].a;
        if (a0 & (VPARAM | VFLAG)) != 0 || a0 == VNONE || b.insts[a0 as usize].op != O_PTRADD {
            return none;
        }
        let e = scale_of(b.insts[a0 as usize]);
        let mut m = MemRun {
            copy: true,
            dst: VNONE,
            dst_load: NONE,
            src: VNONE,
            idx: NONE,
            scale: e,
            byte: VNONE,
            extra: extra,
        };
        let mut offs = StaticVector::<(i64, i64, u32), MR_PAIRS>::new();
        for x in 0..sts.len() {
            let t = b.insts[sts[x] as usize];
            let ty = b.type_of(t.b);
            if self.owner[sts[x] as usize] != sb || (t.aux & MEM_VOLATILE) != 0 || !(is_int(ty) && ty != T_I128 || is_float(
                ty,
            )) || !lds.contains(&t.b) {
                return none;
            }
            let l = b.insts[t.b as usize];
            if l.ty != ty || (l.aux & MEM_VOLATILE) != 0 || !self.read_only_by(b, t.b, sts[x]) {
                return none;
            }
            let (dst, idx, doff) = self.run_addr(b, h, t.a, t.c, e, VNONE);
            let (src, sidx, soff) = self.run_addr(b, h, l.a, l.c, e, VNONE);
            if dst == VNONE || src == VNONE || sidx != idx || m.dst != VNONE && (dst != m.dst || src != m.src || idx != m.idx) {
                return none;
            }
            m.dst = dst;
            m.src = src;
            m.idx = idx;
            offs.push(((doff as i32) as i64, (soff as i32) as i64, type_bytes(ty, ptr)));
        }
        for y in 0..lds.len() {
            for z in 0..sts.len() {
                if !self.apart(cl, sts[z], lds[y]) {
                    return none;
                }
            }
        }
        let mut lo: i64 = 0x7FFFFFFF;
        for x in 0..offs.len() {
            lo = lo.min(offs[x].0);
        }
        let mut at = lo;
        let mut slo: i64 = 0;
        for _ in 0..offs.len() {
            let mut f = NONE;
            for x in 0..offs.len() {
                f = ast::pick(offs[x].0 == at, x as u32, f);
            }
            if f == NONE {
                return none;
            }
            let o = offs[f as usize];
            if at == lo {
                slo = o.1;
            } else if o.1 - slo != at - lo {
                return none;
            }
            at += o.2;
        }
        if at - lo != e as i64 {
            return none;
        }
        m.doff = (lo as i32) as u32;
        m.soff = (slo as i32) as u32;
        return Some(m);
    }

    const fn run_addr(self: &Self, b: &Body, h: u32, a: Value, c: u32, n: u32, allow_base: Value) (Value, u32, u32) {
        let no = (VNONE, 0u32, 0u32);
        if (a & (VPARAM | VFLAG)) != 0 || a == VNONE || !self.defined_in(a) {
            return no;
        }
        let x = b.insts[a as usize];
        if x.op != O_PTRADD || scale_of(x) != n || self.defined_in(x.a) && x.a != allow_base || !self.header_param(x.b) {
            return no;
        }
        let j = (x.b & ~VPARAM) - b.blocks[h as usize].param_start;
        let nx = self.cf_next[j as usize];
        if (nx & (VPARAM | VFLAG)) != 0 || nx == VNONE {
            return no;
        }
        let s = b.insts[nx as usize];
        let one = s.op == O_ADD && (s.a == x.b && is_const(b, s.b) && raw_const(b, s.b) == 1 || s.b == x.b && is_const(
            b,
            s.a,
        ) && raw_const(b, s.a) == 1);
        if !one {
            return no;
        }
        return (x.a, j, x.c.wrapping_add(c));
    }

    fn mem_put(self: &Self, b: &mut Body, ptr: u32, m: MemRun, count: Value) {
        let at = self.cf_at;
        let it = ast::pick(ptr == 8, T_I64, T_I32);
        let ct = b.type_of(count);
        let mut c = count;
        if type_bits(ct, ptr) < type_bits(it, ptr) {
            c = b.push_at(Inst { op: O_ZEXT, ty: it, aux: 0, a: count, b: VNONE, c: VNONE }, at);
        } else if type_bits(ct, ptr) > type_bits(it, ptr) {
            c = b.push_at(Inst { op: O_TRUNC, ty: it, aux: 0, a: count, b: VNONE, c: VNONE }, at);
        }
        let mut len = c;
        if m.extra != 0 {
            let one = b.push_at(iconst_of(it, m.extra), at);
            len = b.push_at(bin(O_ADD, it, c, one), at);
        }
        if m.scale != 1 {
            let s = b.push_at(iconst_of(it, m.scale), at);
            len = b.push_at(bin(O_MUL, it, len, s), at);
        }
        let r0 = self.cf_init[m.idx as usize];
        let d = b.push_at(Inst { op: O_PTRADD, ty: T_PTR, aux: m.scale as u16, a: m.dst, b: r0, c: m.doff }, at);
        if m.copy {
            let s = b.push_at(Inst { op: O_PTRADD, ty: T_PTR, aux: m.scale as u16, a: m.src, b: r0, c: m.soff }, at);
            let _ = b.push_at(Inst { op: O_MEMCPY, ty: T_NONE, aux: 0, a: d, b: s, c: len }, at);
            return;
        }
        let v = if m.byte != VNONE {
            m.byte
        } else {
            b.push_at(iconst_of(T_I8, m.k), at)
        };
        let _ = b.push_at(Inst { op: O_MEMSET, ty: T_NONE, aux: 0, a: d, b: v, c: len }, at);
    }

    pub(module) fn cf_test(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, eb: u32) bool {
        let hb = b.blocks[h as usize];
        let pe = term(b, p).a;
        b.succ_edges(term(b, self.latch), &mut self.edges);
        let mut be = NONE;
        for j in 0..self.edges.len() {
            if b.edge_target(self.edges[j]) == h {
                be = self.edges[j];
            }
        }
        self.cf_h = h;
        self.cf_init.truncate(0);
        self.cf_next.truncate(0);
        for j in 0..hb.param_len as u32 {
            self.cf_init.push(b.edge_arg(pe, j));
            self.cf_next.push(b.edge_arg(be, j));
        }
        let t = term(b, eb);
        if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(t.a) || b.insts[t.a as usize].op != O_ICMP {
            return false;
        }
        let ci = b.insts[t.a as usize];
        let (x, bound, pred) = if self.defined_in(ci.a) && !self.defined_in(ci.b) {
            (ci.a, ci.b, ci.aux)
        } else if self.defined_in(ci.b) && !self.defined_in(ci.a) {
            (ci.b, ci.a, mirror(ci.aux))
        } else {
            return false;
        };
        let stay = if self.inl[b.edge_target(t.b) as usize] {
            pred
        } else {
            opposite(pred)
        };
        self.cf_bits = CB_NONE;
        if stay == C_NE && is_const(b, bound) && raw_const(b, bound) == 0 && self.bit_count(b, ptr, x) {
            return true;
        }
        let mut q = x;
        if (x & VPARAM) == 0 {
            let xi = b.insts[x as usize];
            q = if xi.op == O_ADD && self.header_param(xi.a) && !self.defined_in(xi.b) || xi.op == O_SUB && self.header_param(
                xi.a,
            ) && !self.defined_in(xi.b) {
                xi.a
            } else if xi.op == O_ADD && self.header_param(xi.b) && !self.defined_in(xi.a) {
                xi.b
            } else {
                VNONE
            };
        }
        if !self.header_param(q) {
            return false;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        let ty = b.params[(q & ~VPARAM) as usize];
        if !is_int(ty) || ty == T_I128 {
            return false;
        }
        let nv = self.cf_next[qi as usize];
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
            return false;
        }
        let si = b.insts[nv as usize];
        let w = type_bits(ty, ptr);
        let mut step: u64 = 0;
        if si.op == O_ADD && si.a == q && is_const(b, si.b) {
            step = raw_const(b, si.b);
        } else if si.op == O_ADD && si.b == q && is_const(b, si.a) {
            step = raw_const(b, si.a);
        } else if si.op == O_SUB && si.a == q && is_const(b, si.b) {
            step = 0u64.wrapping_sub(raw_const(b, si.b));
        } else {
            return false;
        }
        let s = sign_extend(step, w);
        if s == 0 || s == smin(w) {
            return false;
        }
        let up = s > 0;
        let c = if up {
            s
        } else {
            -s
        };
        let signed = stay == C_SLT || stay == C_SLE || stay == C_SGT || stay == C_SGE;
        let ns = stay == C_SLE || stay == C_ULE || stay == C_SGE || stay == C_UGE;
        let ne = stay == C_NE;
        if ne && c != 1 || !ne && up != (stay == C_SLT || stay == C_SLE || stay == C_ULT || stay == C_ULE) || stay == C_EQ {
            return false;
        }
        self.cf_x = x;
        self.cf_q = q;
        self.cf_bound = bound;
        self.cf_c = c as u64;
        self.cf_up = up;
        self.cf_ns = ns;
        self.cf_ne = ne;
        self.cf_signed = signed;
        self.cf_w = w;
        self.cf_guard = false;
        if ne {
            return true;
        }
        let ns1: u64 = ast::pick(ns, 1, 0);
        let lim = if up {
            type_max(w, signed).wrapping_sub(c as u64).wrapping_add(1).wrapping_sub(ns1)
        } else {
            type_min(w, signed).wrapping_add(c as u64).wrapping_sub(1).wrapping_add(ns1)
        };
        self.cf_limit = lim & mask_of(w);
        let cond = if up {
            ast::pick(signed, C_SLE, C_ULE)
        } else {
            ast::pick(signed, C_SGE, C_UGE)
        };
        if is_const(b, bound) {
            return le::icmp(cond, ty, ptr, raw_const(b, bound), self.cf_limit);
        }
        if signed && (si.aux & ARITH_NSW) != 0 || !signed && (si.aux & ARITH_NUW) != 0 {
            return true;
        }
        if up && top_of(b, bound, w, 4) <= self.cf_limit && (!signed || self.cf_limit <= type_max(w, true)) {
            return true;
        }
        self.cf_guard = self.cf_limit != (if up {
            type_max(w, signed)
        } else {
            type_min(w, signed)
        } & mask_of(w));
        return true;
    }

    const fn bit_count(self: &mut Self, b: &Body, ptr: u32, x: Value) bool {
        let hb = b.blocks[self.cf_h as usize];
        let mut q = VNONE;
        for j in 0..hb.param_len as u32 {
            let pj = VPARAM | hb.param_start + j;
            if pj == x || self.cf_next[j as usize] == x {
                q = pj;
            }
        }
        if q == VNONE {
            return false;
        }
        let ty = b.params[(q & ~VPARAM) as usize];
        let nv = self.cf_next[((q & ~VPARAM) - hb.param_start) as usize];
        if !is_int(ty) || ty == T_I128 || (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE || !self.defined_in(nv) {
            return false;
        }
        let s = b.insts[nv as usize];
        let mut kind = CB_NONE;
        if s.op == O_LSHR && s.a == q && is_const(b, s.b) && raw_const(b, s.b) == 1 {
            kind = CB_LEN;
        } else if s.op == O_AND && (s.a == q || s.b == q) {
            let d = ast::pick(s.a == q, s.b, s.a);
            if (d & (VPARAM | VFLAG)) == 0 && d != VNONE && self.defined_in(d) {
                let m = b.insts[d as usize];
                let one = m.op == O_SUB && m.a == q && is_const(b, m.b) && raw_const(b, m.b) == 1;
                let all = mask_of(type_bits(ty, ptr));
                let minus = m.op == O_ADD && (m.a == q && is_const(b, m.b) && (raw_const(b, m.b) & all) == all || m.b == q && is_const(
                    b,
                    m.a,
                ) && (raw_const(b, m.a) & all) == all);
                if one || minus {
                    kind = CB_POP;
                }
            }
        }
        if kind == CB_NONE {
            return false;
        }
        self.cf_bits = kind;
        self.cf_x = x;
        self.cf_q = q;
        self.cf_bound = VNONE;
        self.cf_c = 1;
        self.cf_up = false;
        self.cf_ns = false;
        self.cf_ne = true;
        self.cf_signed = false;
        self.cf_w = type_bits(ty, ptr);
        self.cf_guard = false;
        return true;
    }

    pub(module) const fn header_param(self: &Self, v: Value) bool {
        return v != VNONE && (v & VPARAM) != 0 && self.powner[(v & ~VPARAM) as usize] == self.cf_h;
    }

    fn cf_resolve(self: &mut Self, b: &Body, ptr: u32) {
        let np = self.cf_init.len();
        self.cf_hp.truncate(0);
        for _ in 0..np {
            self.cf_hp.push(p_of(PS_UNKNOWN));
        }
        let mut lo = b.insts.len() as u32;
        let mut hi: u32 = 0;
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            lo = lo.min(bk.start);
            hi = hi.max(bk.start + bk.len);
        }
        self.cf_base = lo;
        let n = (hi - lo) as usize;
        while self.cf_st.len() < n {
            self.cf_st.push(0);
        }
        grow_poly(&mut self.cf_fv, n);
        while self.cf_lst.len() < n {
            self.cf_lst.push(0);
        }
        if self.cf_lco.len() < n {
            self.cf_lco.resize_default(n);
        }
        grow_poly(&mut self.cf_lre, n);
        self.cf_clear(b, true);
        let hs = b.blocks[self.cf_h as usize].param_start;
        for _ in 0..np + 1 {
            let mut any = false;
            for j in 0..np {
                if self.cf_hp[j].st != PS_UNKNOWN {
                    continue;
                }
                self.cf_clear(b, true);
                let q = VPARAM | hs + j as u32;
                let w = type_bits(b.params[(hs + j as u32) as usize], ptr);
                let k = self.toggle_by(b, q, self.cf_next[j]);
                if k != VNONE {
                    let fk = self.fact(b, ptr, k);
                    if fk.st == PS_UNKNOWN {
                        continue;
                    }
                    any = true;
                    self.cf_hp[j] = if fk.st == PS_YES && fk.deg == 0 {
                        p_tog(w)
                    } else {
                        p_of(PS_NO)
                    };
                    self.cf_clear(b, false);
                    continue;
                }
                let l = self.lin(b, ptr, self.cf_next[j], q);
                if l.rest.st == PS_UNKNOWN {
                    continue;
                }
                any = true;
                let mut f = p_of(PS_NO);
                if l.rest.st == PS_YES && l.coef == 1 && !l.rest.tog {
                    let zero = l.rest.rng && l.rest.lo == 0 && l.rest.hi == 0;
                    let deg = if zero {
                        0
                    } else {
                        l.rest.deg as u32 + 1
                    };
                    if deg <= CF_DEG {
                        f = Poly { st: PS_YES, deg: deg as u8, m: (l.rest.m as u32).min(w) as u8 };
                        if deg == 0 {
                            f.m = w as u8;
                        }
                        if q == self.cf_q && (q == self.cf_x || self.cf_x == self.cf_next[j]) {
                            self.counter_range(b, &mut f, w);
                        }
                    }
                }
                self.cf_hp[j] = f;
                self.cf_clear(b, false);
            }
            if !any {
                break;
            }
        }
        self.cf_clear(b, false);
    }

    const fn toggle_by(self: &Self, b: &Body, q: Value, v: Value) Value {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.defined_in(v) || b.insts[v as usize].op != O_XOR {
            return VNONE;
        }
        let t = b.insts[v as usize];
        return if t.a == q && t.b != q {
            t.b
        } else if t.b == q && t.a != q {
            t.a
        } else {
            VNONE
        };
    }

    const fn cf_clear(self: &mut Self, b: &Body, lin: bool) {
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            for i in bk.start..bk.start + bk.len {
                self.cf_st[(i - self.cf_base) as usize] = 0;
                if lin {
                    self.cf_lst[(i - self.cf_base) as usize] = 0;
                }
            }
        }
    }

    const fn counter_range(self: &Self, b: &Body, f: &mut Poly, w: u32) {
        let x0 = self.cf_init[((self.cf_q & ~VPARAM) - b.blocks[self.cf_h as usize].param_start) as usize];
        if self.cf_ne || !self.cf_signed && w >= 64 {
            return;
        }
        let c = self.cf_c as i64;
        let ns: i64 = ast::pick(self.cf_ns, 1, 0);
        let (tmin, tmax) = if self.cf_signed {
            (smin(w), smax(w))
        } else {
            (0i64, umax(w))
        };
        let start = if is_const(b, x0) {
            int_value(raw_const(b, x0), w, self.cf_signed)
        } else if self.cf_q != self.cf_x {
            return;
        } else if self.cf_up {
            tmin
        } else {
            tmax
        };
        if self.cf_q != self.cf_x {
            let start_128: i128 = start;
            let ok_step = if self.cf_up {
                start_128 + c <= tmax
            } else {
                start_128 - c >= tmin
            };
            if !ok_step {
                return;
            }
        }
        let mut far = ast::pick(self.cf_up, tmax, tmin);
        if is_const(b, self.cf_bound) {
            let bv = int_value(raw_const(b, self.cf_bound), w, self.cf_signed);
            let d = c - 1 + ns;
            far = if self.cf_up {
                bv + d
            } else {
                bv - d
            };
        }
        f.rng = true;
        f.lo = if self.cf_up {
            start
        } else {
            far.min(start)
        };
        f.hi = if self.cf_up {
            far.max(start)
        } else {
            start
        };
        f.m = w as u8;
    }

    fn fact(self: &mut Self, b: &Body, ptr: u32, v: Value) Poly {
        if v == VNONE || !self.defined_in(v) {
            return const_fact(b, ptr, v);
        }
        if (v & VPARAM) != 0 {
            if !self.header_param(v) {
                return p_of(PS_NO);
            }
            return self.cf_hp[((v & ~VPARAM) - b.blocks[self.cf_h as usize].param_start) as usize];
        }
        if (v & VFLAG) != 0 {
            return p_of(PS_NO);
        }
        let ix = (v - self.cf_base) as usize;
        if self.cf_st[ix] != 0 {
            return self.cf_fv[ix];
        }
        let t = b.insts[v as usize];
        if !cf_pure(b, t) && !(self.cf_allow_ov && (t.op == O_ADDO || t.op == O_SUBO)) {
            return p_of(PS_NO);
        }
        let w = type_bits(t.ty, ptr);
        let f = op_form(t.op);
        let fa = if lv::operand_a(f) {
            self.fact(b, ptr, t.a)
        } else {
            p_inv(w)
        };
        let fb = if lv::operand_b(f) && t.b != VNONE {
            self.fact(b, ptr, t.b)
        } else {
            p_inv(w)
        };
        let fc = if lv::operand_c(f) {
            self.fact(b, ptr, t.c)
        } else {
            p_inv(w)
        };
        let mut r = p_of(PS_NO);
        if fa.tog || fb.tog || fc.tog {
            let st = p_st(p_st(fa.st, fb.st), fc.st);
            r = if st != PS_YES {
                p_of(st)
            } else {
                tog_of(tog_of(fa, fb, w), fc, w)
            };
        } else if t.op == O_SELECT && (fa.st != PS_YES || fa.deg != 0) {
            let d = self.decide(b, ptr, t.a);
            r = if d == 1 {
                fb
            } else if d == 0 {
                fc
            } else if fa.st == PS_UNKNOWN {
                p_of(PS_UNKNOWN)
            } else {
                p_of(PS_NO)
            };
        } else {
            let st = p_st(p_st(fa.st, fb.st), fc.st);
            if st != PS_YES {
                r = p_of(st);
            } else if fa.deg == 0 && fb.deg == 0 && fc.deg == 0 {
                r = p_inv(w);
            } else if t.op == O_SELECT {
                r = either(fb, fc, w);
            } else {
                r = op_fact(b, ptr, t, fa, fb, w);
            }
        }
        self.cf_st[ix] = 1;
        self.cf_fv[ix] = r;
        return r;
    }

    fn decide(self: &mut Self, b: &Body, ptr: u32, v: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICMP {
            return 2;
        }
        let t = b.insts[v as usize];
        let x = self.fact(b, ptr, t.a);
        let y = self.fact(b, ptr, t.b);
        if x.st != PS_YES || y.st != PS_YES || !x.rng || !y.rng {
            return 2;
        }
        let w = type_bits(b.type_of(t.a), ptr);
        let sg = t.aux == C_SLT || t.aux == C_SLE || t.aux == C_SGT || t.aux == C_SGE;
        let in_s = x.lo >= smin(w) && x.hi <= smax(w) && y.lo >= smin(w) && y.hi <= smax(w);
        let in_u = x.lo >= 0 && x.hi <= umax(w) && y.lo >= 0 && y.hi <= umax(w);
        if sg && !in_s || !sg && t.aux != C_EQ && t.aux != C_NE && !in_u || !in_s && !in_u {
            return 2;
        }
        let c = t.aux;
        let lt_all = x.hi < y.lo;
        let ge_all = x.lo >= y.hi;
        let le_all = x.hi <= y.lo;
        let gt_all = x.lo > y.hi;
        let yes = c == C_SLT && lt_all || c == C_ULT && lt_all || c == C_SLE && le_all || c == C_ULE && le_all || c == C_SGT && gt_all || c == C_UGT && gt_all || c == C_SGE && ge_all || c == C_UGE && ge_all || c == C_NE && (lt_all || gt_all) || c == C_EQ && x.lo == x.hi && y.lo == y.hi && x.lo == y.lo;
        let no = (c == C_SLT || c == C_ULT) && ge_all || (c == C_SLE || c == C_ULE) && gt_all || (c == C_SGT || c == C_UGT) && le_all || (c == C_SGE || c == C_UGE) && lt_all || c == C_EQ && (lt_all || gt_all) || c == C_NE && x.lo == x.hi && y.lo == y.hi && x.lo == y.lo;
        return if yes {
            1
        } else if no {
            0
        } else {
            2
        };
    }

    fn lin(self: &mut Self, b: &Body, ptr: u32, v: Value, q: Value) Lin {
        if v == q {
            return Lin { coef: 1, rest: p_zero(type_bits(b.type_of(v), ptr)) };
        }
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.defined_in(v) {
            return Lin { coef: 0, rest: self.fact(b, ptr, v) };
        }
        let ix = (v - self.cf_base) as usize;
        if self.cf_lst[ix] != 0 {
            return Lin { coef: self.cf_lco[ix], rest: self.cf_lre[ix] };
        }
        let t = b.insts[v as usize];
        let w = type_bits(t.ty, ptr);
        let mut r = Lin { coef: 0, rest: p_of(PS_NO) };
        let eff_op = if self.cf_allow_ov && t.op == O_ADDO {
            O_ADD
        } else if self.cf_allow_ov && t.op == O_SUBO {
            O_SUB
        } else {
            t.op
        };
        if eff_op == O_ADD || eff_op == O_SUB || eff_op == O_MUL {
            let x = self.lin(b, ptr, t.a, q);
            let y = self.lin(b, ptr, t.b, q);
            let mut ok = true;
            let coef = if eff_op == O_ADD {
                ck(x.coef.checked_add(y.coef), &mut ok)
            } else if eff_op == O_SUB {
                ck(x.coef.checked_sub(y.coef), &mut ok)
            } else if x.coef == 0 && y.coef == 0 {
                0i64
            } else if x.coef == 0 && is_const(b, t.a) {
                ck(sign_extend(raw_const(b, t.a), w).checked_mul(y.coef), &mut ok)
            } else if y.coef == 0 && is_const(b, t.b) {
                ck(sign_extend(raw_const(b, t.b), w).checked_mul(x.coef), &mut ok)
            } else {
                ck(Option::<i64>::None, &mut ok)
            };
            if ok {
                r = Lin { coef: coef, rest: arith_fact(eff_op, x.rest, y.rest, w) };
            }
        } else if t.op == O_NEG {
            let x = self.lin(b, ptr, t.a, q);
            if let Some(c) = 0i64.checked_sub(x.coef) {
                r = Lin { coef: c, rest: arith_fact(O_SUB, p_zero(w), x.rest, w) };
            }
        } else if t.op == O_SHL && shift_amount(b, t.b) < 62 && shift_amount(b, t.b) < w as u64 {
            let x = self.lin(b, ptr, t.a, q);
            let m = 1i64 << shift_amount(b, t.b) as i64;
            if let Some(c) = x.coef.checked_mul(m) {
                r = Lin { coef: c, rest: arith_fact(O_MUL, x.rest, p_const(w, m), w) };
            }
        } else if t.op == O_SEXT || t.op == O_ZEXT || t.op == O_TRUNC {
            let x = self.lin(b, ptr, t.a, q);
            if x.coef == 0 {
                r = Lin { coef: 0, rest: self.fact(b, ptr, v) };
            } else if x.rest.st != PS_YES {
                r = x;
            } else {
                let fw = type_bits(b.type_of(t.a), ptr);
                r = Lin {
                    coef: x.coef,
                    rest: Poly {
                        st: PS_YES,
                        deg: x.rest.deg,
                        m: (x.rest.m as u32).min(fw).min(w) as u8,
                        tog: x.rest.tog,
                    },
                };
            }
        } else if t.op == O_SELECT && self.fact(b, ptr, t.a).st == PS_YES && self.fact(b, ptr, t.a).deg == 0 {
            let x = self.lin(b, ptr, t.b, q);
            let y = self.lin(b, ptr, t.c, q);
            if x.coef == y.coef {
                r = Lin { coef: x.coef, rest: either(x.rest, y.rest, w) };
            }
        } else if t.op == O_PTRADD {
            let x = self.lin(b, ptr, t.a, q);
            let y = if t.b == VNONE {
                Lin { coef: 0, rest: p_zero(w) }
            } else {
                self.lin(b, ptr, t.b, q)
            };
            if y.coef == 0 {
                r = Lin { coef: x.coef, rest: arith_fact(O_ADD, x.rest, scaled(y.rest, w), w) };
            }
        } else {
            r = Lin { coef: 0, rest: self.fact(b, ptr, v) };
        }
        self.cf_lst[ix] = 1;
        self.cf_lco[ix] = r.coef;
        self.cf_lre[ix] = r.rest;
        return r;
    }

    fn cf_visit(self: &mut Self, b: &Body, v: Value) bool {
        if v == VNONE || !self.defined_in(v) {
            return true;
        }
        if (v & VPARAM) != 0 {
            if !self.header_param(v) {
                return false;
            }
            let j = ((v & ~VPARAM) - b.blocks[self.cf_h as usize].param_start) as usize;
            if self.cf_need[j] {
                return true;
            }
            self.cf_need[j] = true;
            return self.cf_visit(b, self.cf_next[j]);
        }
        if self.cf_idx[v as usize] != NONE {
            return true;
        }
        self.cf_idx[v as usize] = NONE - 1;
        let t = b.insts[v as usize];
        if !cf_pure(b, t) && !(self.cf_allow_ov && (t.op == O_ADDO || t.op == O_SUBO)) {
            return false;
        }
        let f = op_form(t.op);
        if lv::operand_a(f) && !self.cf_visit(b, t.a) || lv::operand_b(f) && !self.cf_visit(b, t.b) || lv::operand_c(f) && !self.cf_visit(
            b,
            t.c,
        ) {
            return false;
        }
        self.cf_idx[v as usize] = self.cf_order.len() as u32;
        self.cf_order.push(v);
        return true;
    }

    const fn cf_of(self: &Self, b: &Body, v: Value, k: u32) Value {
        if v == VNONE || !self.defined_in(v) {
            return v;
        }
        if (v & VPARAM) != 0 {
            let j = (v & ~VPARAM) - b.blocks[self.cf_h as usize].param_start;
            return self.cf_pv[(k * self.cf_init.len() as u32 + j) as usize];
        }
        return self.cf_val[(k * self.cf_order.len() as u32 + self.cf_idx[v as usize]) as usize];
    }

    fn cf_count(self: &Self, b: &mut Body, x0: Value) Value {
        let at = self.cf_at;
        let ty = b.type_of(x0);
        if self.cf_bits == CB_POP {
            return b.push_at(Inst { op: O_POPCNT, ty: ty, aux: 0, a: x0, b: VNONE, c: VNONE }, at);
        }
        if self.cf_bits == CB_LEN {
            let z = b.push_at(Inst { op: O_CLZ, ty: ty, aux: 0, a: x0, b: VNONE, c: VNONE }, at);
            return b.push_at(bin(O_SUB, ty, b.push_at(iconst_of(ty, self.cf_w), at), z), at);
        }
        let bound = self.cf_bound;
        if self.cf_ne {
            return if self.cf_up {
                b.push_at(bin(O_SUB, ty, bound, x0), at)
            } else {
                b.push_at(bin(O_SUB, ty, x0, bound), at)
            };
        }
        let mut far = bound;
        if self.cf_ns {
            let one = b.push_at(iconst_of(ty, 1), at);
            far = b.push_at(bin(ast::pick(self.cf_up, O_ADD, O_SUB), ty, bound, one), at);
        }
        let past = if self.cf_up {
            ast::pick(self.cf_signed, ast::pick(self.cf_c == 1, C_SGT, C_SGE), ast::pick(self.cf_c == 1, C_UGT, C_UGE))
        } else {
            ast::pick(self.cf_signed, ast::pick(self.cf_c == 1, C_SLT, C_SLE), ast::pick(self.cf_c == 1, C_ULT, C_ULE))
        };
        let cond = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: past, a: x0, b: far, c: VNONE }, at);
        let mut diff = if self.cf_up {
            b.push_at(bin(O_SUB, ty, far, x0), at)
        } else {
            b.push_at(bin(O_SUB, ty, x0, far), at)
        };
        if self.cf_c != 1 {
            let one = b.push_at(iconst_of(ty, 1), at);
            let c = b.push_at(iconst_of(ty, self.cf_c), at);
            let less = b.push_at(bin(O_SUB, ty, diff, one), at);
            let q = b.push_at(bin(O_UDIV, ty, less, c), at);
            diff = b.push_at(bin(O_ADD, ty, q, one), at);
        }
        if !self.cf_ns && self.cf_up && assumed_trip_bounds(b, 0, x0, bound, self.cf_signed, self.cf_w).0 >= 1 {
            return diff;
        }
        let zero = b.push_at(iconst_of(ty, 0), at);
        return b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: cond, b: zero, c: diff }, at);
    }

    const fn cf_const_eval(b: &Body, ptr: u32, v: Value, m: u64, depth: u32) Option<u64> {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return None;
        }
        if is_const(b, v) {
            return Some(raw_const(b, v) & m);
        }
        if depth == 0 {
            return None;
        }
        let t = b.insts[v as usize];
        if t.op == O_ADD || t.op == O_ADDO {
            let a = LoopOpt::cf_const_eval(b, ptr, t.a, m, depth - 1);
            let c = LoopOpt::cf_const_eval(b, ptr, t.b, m, depth - 1);
            if a.is_some() && c.is_some() {
                return Some(a.unwrap().wrapping_add(c.unwrap()) & m);
            }
        } else if t.op == O_SUB || t.op == O_SUBO {
            let a = LoopOpt::cf_const_eval(b, ptr, t.a, m, depth - 1);
            let c = LoopOpt::cf_const_eval(b, ptr, t.b, m, depth - 1);
            if a.is_some() && c.is_some() {
                return Some(a.unwrap().wrapping_sub(c.unwrap()) & m);
            }
        } else if t.op == O_MUL || t.op == O_MULO {
            let a = LoopOpt::cf_const_eval(b, ptr, t.a, m, depth - 1);
            let c = LoopOpt::cf_const_eval(b, ptr, t.b, m, depth - 1);
            if a.is_some() && c.is_some() {
                return Some(a.unwrap().wrapping_mul(c.unwrap()) & m);
            }
        } else if t.op == O_ZEXT || t.op == O_TRUNC {
            let sm = mask_of(type_bits(b.type_of(t.a), ptr));
            if let Some(a) = LoopOpt::cf_const_eval(b, ptr, t.a, sm, depth - 1) {
                return Some(a & m);
            }
        } else if t.op == O_SEXT {
            let sw = type_bits(b.type_of(t.a), ptr);
            let sm = mask_of(sw);
            if let Some(a) = LoopOpt::cf_const_eval(b, ptr, t.a, sm, depth - 1) {
                return Some(sign_extend(a, sw) as u64 & m);
            }
        }
        return None;
    }

    const fn cf_prod_fits_u64(k_max: u64, d: u32) bool {
        if k_max < d as u64 {
            return true;
        }
        let mut prod: u64 = 1;
        for j in 0..d as u64 {
            let f = k_max - j;
            if f != 0 && prod > u64::MAX / f {
                return false;
            }
            prod *= f;
        }
        return true;
    }

    const fn cf_sole_pred(b: &Body, blk: u32) u32 {
        let mut found = NONE;
        for k in 0..b.blocks.len() as u32 {
            let t = term(b, k);
            let nec = edge_count(t);
            for ei in 0..nec {
                if b.edge_target(edge_of(b, t, ei)) == blk {
                    if found != NONE && found != k {
                        return NONE;
                    }
                    found = k;
                }
            }
        }
        return found;
    }

    const fn cf_val_ub(b: &Body, ptr: u32, p: u32, v: Value, depth: u32) (u64, i64, bool) {
        let w = type_bits(b.type_of(v), ptr);
        if w == 0 || w > 64 {
            return (u64::MAX, i64::MAX, false);
        }
        let m = mask_of(w);
        let tmax = if w == 64 {
            i64::MAX
        } else {
            ((1u64 << w - 1) - 1) as i64
        };
        let mut u_hi = m;
        let mut s_hi = tmax;
        let mut has_s = false;
        if is_const(b, v) {
            let cv = raw_const(b, v) & m;
            return (cv, sign_extend(cv, w), true);
        }
        if depth > 0 && v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[v as usize];
            if t.op == O_ZEXT {
                let sw = type_bits(b.type_of(t.a), ptr);
                if sw > 0 && sw < w {
                    let (su, _, _) = LoopOpt::cf_val_ub(b, ptr, p, t.a, depth - 1);
                    u_hi = u_hi.min(su.min(mask_of(sw)));
                }
            } else if t.op == O_AND {
                let (au, _, _) = LoopOpt::cf_val_ub(b, ptr, p, t.a, depth - 1);
                let (bu, _, _) = LoopOpt::cf_val_ub(b, ptr, p, t.b, depth - 1);
                u_hi = u_hi.min(au).min(bu);
            } else if t.op == O_LSHR && is_const(b, t.b) {
                let sh = raw_const(b, t.b) & m;
                if sh < w as u64 {
                    let (au, _, _) = LoopOpt::cf_val_ub(b, ptr, p, t.a, depth - 1);
                    u_hi = u_hi.min(au >> sh);
                }
            } else if t.op == O_UDIV && is_const(b, t.b) {
                let d = raw_const(b, t.b) & m;
                if d != 0 {
                    let (au, _, _) = LoopOpt::cf_val_ub(b, ptr, p, t.a, depth - 1);
                    u_hi = u_hi.min(au / d);
                }
            } else if t.op == O_UREM && is_const(b, t.b) {
                let d = raw_const(b, t.b) & m;
                if d != 0 {
                    u_hi = u_hi.min(d - 1);
                }
            } else if t.op == O_SELECT {
                let (au, as_hi, as_ok) = LoopOpt::cf_val_ub(b, ptr, p, t.b, depth - 1);
                let (bu, bs_hi, bs_ok) = LoopOpt::cf_val_ub(b, ptr, p, t.c, depth - 1);
                u_hi = u_hi.min(au.max(bu));
                if as_ok && bs_ok {
                    s_hi = s_hi.min(as_hi.max(bs_hi));
                    has_s = true;
                }
            }
        }
        // Check dominating single-predecessor branch guards above preheader `p`.
        let mut cur = p;
        for _ in 0..8 {
            let pr = LoopOpt::cf_sole_pred(b, cur);
            if pr == NONE || pr == cur {
                break;
            }
            let tp = term(b, pr);
            if tp.op == O_BR && tp.a != VNONE && (tp.a & (VPARAM | VFLAG)) == 0 && b.insts[tp.a as usize].op == O_ICMP {
                let t_tgt = b.edge_target(tp.b);
                let f_tgt = b.edge_target(tp.c);
                if t_tgt != f_tgt && (t_tgt == cur || f_tgt == cur) {
                    let cm = b.insts[tp.a as usize];
                    let cc0 = ast::pick(t_tgt == cur, cm.aux, opposite(cm.aux));
                    let (cc, rhs) = if cm.a == v && is_const(b, cm.b) {
                        (cc0, cm.b)
                    } else if cm.b == v && is_const(b, cm.a) {
                        let sw = if cc0 == C_SLT {
                            C_SGT
                        } else if cc0 == C_SLE {
                            C_SGE
                        } else if cc0 == C_SGT {
                            C_SLT
                        } else if cc0 == C_SGE {
                            C_SLE
                        } else if cc0 == C_ULT {
                            C_UGT
                        } else if cc0 == C_ULE {
                            C_UGE
                        } else if cc0 == C_UGT {
                            C_ULT
                        } else if cc0 == C_UGE {
                            C_ULE
                        } else {
                            cc0
                        };
                        (sw, cm.a)
                    } else {
                        (255u16, VNONE)
                    };
                    if rhs != VNONE {
                        let cv = raw_const(b, rhs) & m;
                        if cc == C_ULT && cv > 0 {
                            u_hi = u_hi.min(cv - 1);
                        } else if cc == C_ULE || cc == C_EQ {
                            u_hi = u_hi.min(cv);
                        } else if cc == C_SLT {
                            let sv = sign_extend(cv, w);
                            if sv > i64::MIN {
                                s_hi = s_hi.min(sv - 1);
                                has_s = true;
                            }
                        } else if cc == C_SLE {
                            s_hi = s_hi.min(sign_extend(cv, w));
                            has_s = true;
                        }
                    }
                }
            }
            cur = pr;
        }
        if u_hi <= tmax as u64 {
            s_hi = s_hi.min(u_hi as i64);
            has_s = true;
        }
        return (u_hi, s_hi, has_s);
    }

    const fn cf_count_max(self: &Self, b: &Body, ptr: u32, p: u32, x0: Value, count: Value) u64 {
        if self.cf_bits == CB_POP || self.cf_bits == CB_LEN {
            return self.cf_w;
        }
        let cw = type_bits(b.type_of(count), ptr);
        let mut k_max = mask_of(cw);
        let (cu, _, _) = LoopOpt::cf_val_ub(b, ptr, p, count, 4);
        k_max = k_max.min(cu);
        let bound = self.cf_bound;
        if bound != VNONE && self.cf_w > 0 && self.cf_w <= 64 {
            let bm = mask_of(self.cf_w);
            if !self.cf_ns && self.cf_up && !self.cf_ne {
                let (_, ahi) = assumed_trip_bounds(b, p, x0, bound, self.cf_signed, self.cf_w);
                if ahi != u64::MAX {
                    let t = if ahi == 0 {
                        0u64
                    } else {
                        (ahi - 1) / self.cf_c + 1
                    };
                    k_max = k_max.min(t);
                }
            }
            let (bu, bs, has_bs) = LoopOpt::cf_val_ub(b, ptr, p, bound, 4);
            if is_const(b, x0) && self.cf_up {
                let x0v = raw_const(b, x0) & bm;
                if self.cf_ne {
                    if x0v == 0 && bu < u64::MAX {
                        k_max = k_max.min(bu);
                    }
                } else if self.cf_signed {
                    if has_bs {
                        let x0s = sign_extend(x0v, self.cf_w) as i128;
                        let bss = bs as i128;
                        let ns_add: i128 = if self.cf_ns {
                            1
                        } else {
                            0
                        };
                        let diff = bss - x0s + ns_add;
                        if diff <= 0 {
                            k_max = 0;
                        } else {
                            let t = ((diff - 1) as u128 / self.cf_c + 1) as u64;
                            k_max = k_max.min(t);
                        }
                    }
                } else if bu < u64::MAX || !self.cf_ns {
                    if bu < x0v && !self.cf_ns {
                        k_max = 0;
                    } else if bu >= x0v {
                        let ns_add: u128 = if self.cf_ns {
                            1
                        } else {
                            0
                        };
                        let diff = (bu - x0v) as u128 + ns_add;
                        if diff == 0 {
                            k_max = 0;
                        } else {
                            let t = ((diff - 1) / self.cf_c + 1) as u64;
                            k_max = k_max.min(t);
                        }
                    }
                }
            }
        }
        return k_max;
    }

    fn cf_value(self: &mut Self, b: &mut Body, ptr: u32, p: u32, x0: Value, v: Value, count: Value) Value {
        let at = self.cf_at;
        let f = self.fact(b, ptr, v);
        let d = f.deg as u32;
        let s0 = self.cf_of(b, v, 0);
        if d == 0 {
            return s0;
        }
        if f.tog {
            let s1 = self.cf_of(b, v, 1);
            let ct = b.type_of(count);
            let odd = b.push_at(bin(O_AND, ct, count, b.push_at(iconst_of(ct, 1), at)), at);
            let c = b.push_at(
                Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: odd, b: b.push_at(iconst_of(ct, 0), at), c: VNONE },
                at,
            );
            return b.push_at(Inst { op: O_SELECT, ty: b.type_of(v), aux: 0, a: c, b: s1, c: s0 }, at);
        }
        let vt = b.type_of(v);
        let ty = if vt == T_PTR {
            ast::pick(ptr == 8, T_I64, T_I32)
        } else {
            vt
        };
        let w = type_bits(ty, ptr);
        let mut s = Vector::<Value>::new();
        for k in 0..d + 1 {
            let x = self.cf_of(b, v, k);
            s.push(
                if vt == T_PTR {
                    b.push_at(Inst { op: O_PTRTOINT, ty: ty, aux: 0, a: x, b: VNONE, c: VNONE }, at)
                } else {
                    x
                },
            );
        }
        for r in 1..d + 1 {
            let mut k = d;
            while k >= r {
                s[k as usize] = b.push_at(bin(O_SUB, ty, s[k as usize], s[k as usize - 1]), at);
                k -= 1;
            }
        }
        let cw = type_bits(b.type_of(count), ptr);
        let k_max = if d >= 2 && w + factorial_twos(d) > 64 {
            self.cf_count_max(b, ptr, p, x0, count)
        } else {
            u64::MAX
        };
        // Simplify degree-2 triangular sums directly into `k*(k+1)/2` or `(k+1)*(k+2)/2`
        // when forward differences are constant and match.
        if d == 2 && vt != T_PTR {
            let m = mask_of(w);
            let c0 = LoopOpt::cf_const_eval(b, ptr, s[0], m, 8);
            let c1 = LoopOpt::cf_const_eval(b, ptr, s[1], m, 8);
            let c2 = LoopOpt::cf_const_eval(b, ptr, s[2], m, 8);
            if c0.is_some() && c1.is_some() && c2.is_some() && c2.unwrap() != 0 {
                let v0 = c0.unwrap();
                let v1 = c1.unwrap();
                let v2 = c2.unwrap();
                let tri_k1 = v0 == 0 && v1 == v2;
                let tri_k12 = v0 == v2 && v1 == (v2 << 1 & m);
                if tri_k1 || tri_k12 {
                    let fits64 = cw <= 64 && (w + 1 <= 64 || ast::pick(
                        tri_k1,
                        k_max <= u32::MAX as u64,
                        k_max <= (u32::MAX - 1) as u64,
                    ));
                    let wide = ast::pick(fits64, T_I64, T_I128);
                    let kw = cf_conv(b, count, cw, wide, ptr, at);
                    let one_w = cf_wide_const(b, wide, 1, at);
                    let kp1 = b.push_at(bin(O_ADD, wide, kw, one_w), at);
                    let prod = if tri_k1 {
                        b.push_at(bin(O_MUL, wide, kw, kp1), at)
                    } else {
                        let two_w = cf_wide_const(b, wide, 2, at);
                        let kp2 = b.push_at(bin(O_ADD, wide, kw, two_w), at);
                        b.push_at(bin(O_MUL, wide, kp1, kp2), at)
                    };
                    let sh = b.push_at(Inst { op: O_LSHR, ty: wide, aux: SH_EXACT, a: prod, b: one_w, c: VNONE }, at);
                    let mut res = cf_conv(b, sh, type_bits(wide, ptr), ty, ptr, at);
                    if v2 != 1 {
                        let scale = b.push_at(iconst_of(ty, v2), at);
                        res = b.push_at(bin(O_MUL, ty, res, scale), at);
                    }
                    return res;
                }
            }
        }
        let mut total = if vt == T_PTR {
            b.push_at(iconst_of(ty, 0), at)
        } else {
            s[0]
        };
        let shift = factorial_twos(d);
        let wide = ast::pick(cw <= 64 && (w + shift <= 64 || LoopOpt::cf_prod_fits_u64(k_max, d)), T_I64, T_I128);
        let kw = if d >= 2 {
            cf_conv(b, count, cw, wide, ptr, at)
        } else {
            VNONE
        };
        let mut prod = kw;
        for j in 1..d + 1 {
            let mut bj = cf_conv(b, count, cw, ty, ptr, at);
            if j >= 2 {
                let less = b.push_at(bin(O_SUB, wide, kw, cf_wide_const(b, wide, j - 1, at)), at);
                prod = b.push_at(bin(O_MUL, wide, prod, less), at);
                let sh = b.push_at(
                    Inst {
                        op: O_LSHR,
                        ty: wide,
                        aux: SH_EXACT,
                        a: prod,
                        b: cf_wide_const(b, wide, factorial_twos(j), at),
                        c: VNONE,
                    },
                    at,
                );
                bj = cf_conv(b, sh, type_bits(wide, ptr), ty, ptr, at);
                let odd = factorial_odd(j);
                if odd != 1 {
                    let inv = b.push_at(iconst_of(ty, inverse_of(odd)), at);
                    bj = b.push_at(bin(O_MUL, ty, bj, inv), at);
                }
            }
            let term = b.push_at(bin(O_MUL, ty, s[j as usize], bj), at);
            total = b.push_at(bin(O_ADD, ty, total, term), at);
        }
        if vt == T_PTR {
            return b.push_at(Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: s0, b: total, c: 0 }, at);
        }
        return total;
    }

    pub(module) const fn first_order(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32, ty: u8) bool {
        if !(is_int(ty) && ty != T_I128 && ty != T_PTR || is_float(ty)) || !self.lane_size(ty, ptr) || b.insts[a as usize].ty != ty {
            return false;
        }
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            let f = op_form(t.op);
            let reads = lv::operand_a(f) && t.a == pv || lv::operand_b(f) && t.b == pv || lv::operand_c(f) && t.c == pv;
            if reads && (i <= a || t.op == O_CALL || t.op == O_CALLIND || t.op == O_VOP) {
                return false;
            }
        }
        let tu = term(b, u);
        for q in 0..b.edge_nargs(tu.a) {
            if b.edge_arg(tu.a, q) == pv {
                return false;
            }
        }
        return true;
    }

    pub(module) fn vslides(self: &mut Self, b: &mut Body, ub: Block, nv: u32, c: u32, fp: Value, l: u32) {
        for r in 0..self.vfop.len() as u32 {
            let at = (r * nv + c) as usize;
            let x = self.vfox[r as usize] - ub.start;
            let cur = self.vmap[(c * ub.len + x) as usize];
            if self.vfov[at] != VNONE || cur == VNONE {
                continue;
            }
            let prev = if c == 0 {
                fp + r
            } else {
                self.vmap[((c - 1) * ub.len + x) as usize]
            };
            if prev == VNONE {
                continue;
            }
            let ty = b.type_of(cur);
            let n = lanes(ty);
            let ix = b.pool.len() as u32;
            b.pool.push(n);
            for k in 0..n {
                b.pool.push(n - 1 + k);
            }
            let vs = [prev, cur];
            let ops = b.pool_list(vs[0..2]);
            let code = (core::OP_SIMD + core::SIMD_SHUFFLE as u32) as u16;
            self.vfov[at] = self.vi(b, Inst { op: O_VOP, ty: ty, aux: code, a: ops, b: 2, c: ix }, l);
        }
    }
}
