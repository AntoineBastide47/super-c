// Bounds-check elimination body walk and package pass driver.
import ir::bce::core as *;
import ir::bce::analysis as *;
import ast::ast as *;
import lexer::token_type as tt;
import ir::capture as cap;
import ir::core as ir;
import ir::facts as fx;
import ir::layout as lay;
import module::loader as loader;
import std::spec::arith as arith;
import utils::opt_report as optr;

extend Bce {
    const fn flows(self: &Self, blk: u32, s: u32) bool {
        return !self.in_set[s as usize] && self.fx.fwd[s as usize] == 1 && self.fx.rpo_of[blk as usize] < self.fx.rpo_of[s as usize];
    }

    fn begin_body(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package, scan_doom: bool) {
        let nl = b.locals_len();
        let nb = b.blocks_len();
        self.fx.begin(b, pkg);
        self.chunks.clear();
        self.lreads.clear();
        while self.lenof.len() < nl {
            self.lenof.push(lenbind_none());
            self.viewof.push(viewbind_none());
            self.cmpof.push(
                CmpBind {
                    a: fx::vkey_none(),
                    b: fx::vkey_none(),
                    a_lp: lenbind_none(),
                    b_lp: lenbind_none(),
                    le: false,
                    my_v: 0,
                    ok: false,
                    w: 0,
                    ao: ir::IR_NONE,
                    bo: ir::IR_NONE,
                },
            );
            self.remof.push(RemBind { x: fx::vkey_none(), x_lp: lenbind_none(), c: 0, my_v: 0, ok: false });
            self.diffof.push(DiffBind { a: fx::vkey_none(), b: fx::vkey_none(), my_v: 0, ok: false });
            self.eqof.push(
                EqBind {
                    a: fx::vkey_none(),
                    b: fx::vkey_none(),
                    a_lp: lenbind_none(),
                    b_lp: lenbind_none(),
                    my_v: 0,
                    ne: false,
                    uns: false,
                    ok: false,
                },
            );
            self.alof.push(AlBind { st: 0, my_v: 0 });
            self.ivw_s.push(0);
            self.ivw_n.push(0);
            self.ivw_b.push(0);
            self.ivw_i.push(0);
            self.ivm_s.push(0);
            self.ivm_k.push(fx::vkey_none());
            self.ivm_n.push(0);
            self.ivm_bad.push(false);
            self.ivm_strict.push(false);
            self.cp1.push(fx::vkey_none());
            self.cp2.push(fx::vkey_none());
            self.cp1b.push(ir::IR_NONE);
            self.cp2b.push(ir::IR_NONE);
        }
        self.facts.clear();
        self.in_facts.clear();
        self.in_start.clear();
        self.in_start.resize_default(nb);
        self.in_len.clear();
        self.in_len.resize_default(nb);
        self.in_set.clear();
        self.in_set.resize_default(nb);
        self.out_start.clear();
        self.out_start.resize_default(nb);
        self.out_len.clear();
        self.out_len.resize_default(nb);
        self.out_set.clear();
        self.out_set.resize_default(nb);
        self.jdom.clear();
        self.jdom.resize_default(nb);
        self.pvals.clear();
        self.doom.clear();
        self.doom.resize_default(nb);
        if scan_doom {
            for x in 0..nb {
                let t = &b.block_ref(x as u32).term;
                if t.kind == ir::TM_SWITCH && t.sw_len == 1 && t.a != ir::IR_NONE {
                    let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
                    let d1 = self.doom_scan(b, tt9);
                    let d0 = self.doom_scan(b, t.t0);
                    self.doom.set(tt9 as usize, d1);
                    self.doom.set(t.t0 as usize, d0);
                }
            }
        }
        while self.ivin.len() < nb {
            self.ivin.push(0);
        }
        for l in 0..nl {
            self.cp1b.set(l, ir::IR_NONE);
            self.cp2b.set(l, ir::IR_NONE);
        }
        if !self.no_join {
            for i in 1..self.fx.rpo.len() {
                let x = self.fx.rpo[i] as usize;
                if self.fx.fwd[x] >= 2 && self.fx.idom[x] != ir::IR_NONE {
                    self.jdom.set(self.fx.idom[x] as usize, true);
                }
            }
        }
        self.total_facts = 0;
        self.limited = false;
        self.cwritten.clear();
        self.cwritten.resize_default(nl);
        self.cstamp = 0;
    }

    fn note_read(self: &mut Self, l: u32) {
        if !self.iwant {
            return;
        }
        if self.lreads.len() >= LREADS_MAX {
            let _ = self.lreads.remove(0);
        }
        self.lreads.push(LRead { lb: *self.lenof.at(l as usize), l: l, v: self.fx.ver(l) });
    }

    pub(module) fn ints_for(self: &mut Self, b: &ir::CoreBody, lop: u32) bool {
        if self.fx.ion {
            return true;
        }
        if !self.iwant || self.itried {
            return false;
        }
        let mut go = self.ialign || self.fx.fixed_len(b, lop) || self.fx.const_ge2(b, lop);
        if !go {
            let lp = self.lop_place(b, lop);
            for i in 0..self.clens.len() {
                if lp.ok && self.lp_same(b, &self.clens[i], &lp) {
                    go = true;
                    break;
                }
            }
        }
        if !go {
            return false;
        }
        self.itried = true;
        self.fx.solve(b);
        if self.fx.ion {
            self.fx.ireplay(b, self.cur_blk, self.cur_sid);
        }
        return self.fx.ion;
    }

    pub(module) const fn lop_place(self: &Self, b: &ir::CoreBody, lop: u32) LenBind {
        let lk = self.vkey(b, lop);
        if lk.is_local && lk.off == 0 {
            return self.len_place_of(lk.l);
        }
        if !lk.is_local && !lk.is_const {
            return self.glp;
        }
        return lenbind_none();
    }

    pub(module) fn int_len_bound(self: &Self, b: &ir::CoreBody, xop: u32, lop: u32, strict: bool) bool {
        let mut xw: u32 = 0;
        let mut xs = false;
        let x = self.fx.ival(b, xop, &mut xw, &mut xs);
        if xw == 0 || xs || x.hn {
            return false;
        }
        let lp = self.lop_place(b, lop);
        if !lp.ok {
            return false;
        }
        for i in 0..self.lreads.len() {
            let r = self.lreads[i];
            if self.fx.ver(r.l) != r.v || !self.lp_same(b, &r.lb, &lp) {
                continue;
            }
            let f = self.fx.ilocal(r.l);
            if !f.ln && (x.hi < f.lo || !strict && x.hi == f.lo) {
                return true;
            }
        }
        return false;
    }

    fn same_value(self: &Self, b: &ir::CoreBody, x: &fx::VKey, xlp: &LenBind, a: &fx::VKey, alp: &LenBind) bool {
        if x.is_local && a.is_local && x.l == a.l && x.v == a.v && x.off == a.off {
            return true;
        }
        return xlp.ok && alp.ok && self.lp_same(b, xlp, alp);
    }

    // Process one Core IR statement during the dominator/RPO walk: discharge or coalesce bounds checks,
    // snapshot pre-write operand keys, advance `Facts` state, and derive post-write inequalities and bindings.
    // Soundness: every check intrinsics' postcondition fact is pushed only after attempting proof, and
    // pre-write operand keys are captured before `fx.apply_stmt` bumps the destination local's version.
    fn statement(
        self: &mut Self,
        b: &mut ir::CoreBody,
        bb: &ir::BasicBlock,
        si: u32,
        st: &mut BceStats,
        check_only: bool,
        err: &mut str<'static>,
    ) {
        // Phase 1: prove, coalesce, or re-verify `IN_BOUNDS_GROUP`, `IN_BOUNDS`, and `IN_RANGE_BOUNDS` intrinsics.
        let sid = (bb.stmt_start + si) as usize;
        let stm = b.stmt(sid as u32);
        if stm.kind != ir::ST_ASSIGN {
            self.fx.apply_stmt(b, &stm);
            self.fx.istep(b, sid);
            return;
        }
        let rid = stm.rvalue as usize;
        let rv = b.rvalue(rid as u32);
        let dest = self.fx.whole_local(b, stm.place);
        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN) {
            let iop = b.oper_arg(rv.a as usize);
            let lop = b.oper_arg((rv.a + 1) as usize);
            let wo = b.operand(b.oper_arg((rv.a + 2) as usize));
            let ik = self.vkey(b, iop);
            if rv.item.node == ir::CHECK_VEC {
                let mut reason: u8 = BR_UNKNOWN_INDEX;
                let prover_ok = rv.c == ir::IN_BOUNDS_GROUP_PROVEN && rv.item.module == ir::CHECK_PROVER;
                let mut proven = prover_ok;
                if !prover_ok && wo.kind == ir::OP_CONST {
                    let wc = b.constant(wo.data);
                    proven = wc.kind == ir::CK_INT && wc.val > 0 && self.prove_group(b, iop, lop, wc.val, &mut reason);
                }
                if check_only {
                    if rv.c == ir::IN_BOUNDS_GROUP_PROVEN && !proven {
                        *err = "bce: unprovable IN_BOUNDS_GROUP_PROVEN";
                    }
                } else {
                    st.total += 1;
                    if proven {
                        st.removed += 1;
                        if !prover_ok {
                            b.set_rv_c(rid as u32, ir::IN_BOUNDS_GROUP_PROVEN);
                        }
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_ELIMINATED, "group", "");
                        }
                    } else {
                        st.reasons[reason as usize] = st.reasons[reason as usize] + 1;
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_KEPT, "group", optr::bce_reason(reason));
                        }
                    }
                }
            }
            if ik.is_local && wo.kind == ir::OP_CONST {
                let wc = b.constant(wo.data);
                let mut k0 = wc.val;
                if wc.val <= 8 {
                    k0 = 0;
                } else if rv.item.node == ir::CHECK_VEC {
                    k0 = wc.val - 1;
                }
                if wc.kind == ir::CK_INT && wc.val > 0 {
                    for k in k0..wc.val {
                        let mut ikk = ik;
                        ikk.off = ik.off + k;
                        self.fact_from_check(b, 0, ikk, lop);
                    }
                }
            }
        } else if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN) {
            let iop = b.oper_arg(rv.a as usize);
            let lop = b.oper_arg((rv.a + 1) as usize);
            let mut reason: u8 = BR_UNKNOWN_INDEX;
            let prover_ok = rv.c == ir::IN_BOUNDS_PROVEN && rv.item.module == ir::CHECK_PROVER;
            let proven = prover_ok || self.prove_elem(b, iop, lop, &mut reason);
            if check_only {
                if rv.c == ir::IN_BOUNDS_PROVEN && !proven {
                    *err = "bce: unprovable IN_BOUNDS_PROVEN";
                }
            } else {
                st.total += 1;
                if proven {
                    st.removed += 1;
                    if !prover_ok {
                        b.set_rv_c(rid as u32, ir::IN_BOUNDS_PROVEN);
                    }
                    if self.rep != null {
                        self.report_check(b, stm.span, optr::ST_ELIMINATED, "element", "");
                    }
                } else {
                    let mut grouped: u32 = 0;
                    if rv.c == ir::IN_BOUNDS && rv.item.node != ir::CHECK_LANES {
                        grouped = self.try_coalesce(b, bb, si, rid, iop, lop);
                    }
                    if grouped != 0 {
                        st.coalesced += grouped;
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_COALESCED, "element", "");
                        }
                    } else {
                        st.reasons[reason as usize] = st.reasons[reason as usize] + 1;
                        if self.rep != null {
                            self.report_check(b, stm.span, optr::ST_KEPT, "element", optr::bce_reason(reason));
                        }
                    }
                }
            }
            let ik = self.vkey(b, iop);
            self.fact_from_check(b, 0, ik, lop);
        } else if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS_PROVEN) {
            let sop = b.oper_arg(rv.a as usize);
            let eop = b.oper_arg((rv.a + 1) as usize);
            let lop = b.oper_arg((rv.a + 2) as usize);
            let mut reason: u8 = BR_UNKNOWN_INDEX;
            let prover_ok = rv.c == ir::IN_RANGE_BOUNDS_PROVEN && rv.item.module == ir::CHECK_PROVER;
            let proven = prover_ok || self.prove_range(b, sop, eop, lop, &mut reason);
            if check_only {
                if rv.c == ir::IN_RANGE_BOUNDS_PROVEN && !proven {
                    *err = "bce: unprovable IN_RANGE_BOUNDS_PROVEN";
                }
            } else {
                st.ranges_total += 1;
                if proven {
                    st.ranges_removed += 1;
                    if !prover_ok {
                        b.set_rv_c(rid as u32, ir::IN_RANGE_BOUNDS_PROVEN);
                    }
                    if self.rep != null {
                        self.report_check(b, stm.span, optr::ST_ELIMINATED, "range", "");
                    }
                } else {
                    st.reasons[reason as usize] = st.reasons[reason as usize] + 1;
                    if self.rep != null {
                        self.report_check(b, stm.span, optr::ST_KEPT, "range", optr::bce_reason(reason));
                    }
                }
            }
            let ek = self.vkey(b, eop);
            self.fact_from_check(b, 1, ek, lop);
        }
        // Phase 2: snapshot pre-write comparison, midpoint, window, modulo/div/shift/sub, and view-length operand keys.
        let usz = rv.target == Ast::builtin(BuiltinType::BT_USIZE);
        let op9 = tt::TokenType::Percent as u8;
        let mut ck = fx::vkey_none();
        let mut ck2 = fx::vkey_none();
        let mut lp1 = lenbind_none();
        let mut lp2 = lenbind_none();
        let mut le = false;
        let mut gw: i64 = 0;
        let mut cao = ir::IR_NONE;
        let mut cbo = ir::IR_NONE;
        let is_cmp = rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::LessThan as u8 || rv.c == tt::TokenType::LessThanEqual as u8 || rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8);
        let is_eq = !self.no_eq && rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::EqualEqual as u8 || rv.c == tt::TokenType::BangEqual as u8) && self.int_ty(
            b,
            b.operand(rv.a).ty,
        );
        let is_rem = self.fx.grem && rv.kind == ir::RV_BINARY && (rv.c == op9 || rv.c == tt::TokenType::PercentEqual as u8) && usz;
        let is_sub = self.fx.grem && rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Minus as u8 || rv.c == tt::TokenType::MinusEqual as u8) && usz;
        let mut flp = lenbind_none();
        let mut vlp = lenbind_none();
        let rop = fx::norm_op(rv.c);
        let is_bnd = !self.no_bnd && dest != ir::IR_NONE && rv.kind == ir::RV_BINARY && (rop == op9 || rop == tt::TokenType::Slash as u8 || rop == tt::TokenType::RightShift as u8 || rop == tt::TokenType::Ampersand as u8 || rop == tt::TokenType::Minus as u8 && b.operand(
            rv.b,
        ).kind != ir::OP_CONST) && self.uns_ty(b, rv.target);
        let mut bk1 = fx::vkey_none();
        let mut bk2 = fx::vkey_none();
        let mut blp1 = lenbind_none();
        let mut blp2 = lenbind_none();
        let mut mid_k: u8 = 2;
        let mut mid_x = fx::vkey_none();
        let mut mlo = ir::IR_NONE;
        let mut mx = ir::IR_NONE;
        let mut msym = false;
        if !self.no_bnd && dest != ir::IR_NONE && self.mid_shape(
            b,
            bb.stmt_start,
            sid as u32,
            &rv,
            &mut mlo,
            &mut mx,
            &mut msym,
        ) {
            for side in 0..2u32 {
                let lk9 = self.fx.local_key(
                    if side == 0 {
                        mlo
                    } else {
                        mx
                    },
                );
                let xk9 = self.fx.local_key(
                    if side == 0 {
                        mx
                    } else {
                        mlo
                    },
                );
                let xlp9 = if xk9.is_local && xk9.off == 0 {
                    self.len_place_of(xk9.l)
                } else {
                    lenbind_none()
                };
                if lk9.is_const || lk9.is_local {
                    if self.fold_proved(b, &lk9, &xk9, &xlp9, false) {
                        mid_k = 0;
                    } else if self.fold_proved(b, &lk9, &xk9, &xlp9, true) {
                        mid_k = 1;
                    }
                }
                if mid_k != 2 {
                    mid_x = xk9;
                    break;
                }
                if !msym {
                    break;
                }
            }
        }
        let mut win_strict = false;
        let mut win_lp = lenbind_none();
        let win_a = if !self.no_bnd && dest != ir::IR_NONE && rv.kind == ir::RV_BINARY && rop == tt::TokenType::Plus as u8 && self.uns_ty(
            b,
            rv.target,
        ) {
            self.window_fact(b, rv.a, rv.b, &mut win_strict, &mut win_lp)
        } else {
            fx::vkey_none()
        };
        if is_bnd {
            bk1 = self.vkey(b, rv.a);
            bk2 = self.vkey(b, rv.b);
            blp1 = self.oper_len_lp(b, rv.a);
            blp2 = self.oper_len_lp(b, rv.b);
        }
        if dest != ir::IR_NONE {
            if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_CHUNK {
                let eop = b.oper_arg((rv.a + 1) as usize);
                ck = self.vkey(b, eop);
                lp1 = self.oper_len_lp(b, eop);
            } else if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_GROUP_FITS {
                let lop = b.oper_arg((rv.a + 1) as usize);
                let wo = b.operand(b.oper_arg((rv.a + 2) as usize));
                if wo.kind == ir::OP_CONST && b.constant(wo.data).kind == ir::CK_INT {
                    ck = self.vkey(b, b.oper_arg(rv.a as usize));
                    ck2 = self.vkey(b, lop);
                    lp2 = self.oper_len_lp(b, lop);
                    gw = b.constant(wo.data).val;
                }
            } else if is_cmp {
                let swap = rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
                let aop = pick(swap, rv.b, rv.a);
                let bop = pick(swap, rv.a, rv.b);
                ck = self.vkey(b, aop);
                ck2 = self.vkey(b, bop);
                cao = aop;
                cbo = bop;
                lp1 = self.oper_len_lp(b, aop);
                lp2 = self.oper_len_lp(b, bop);
                if self.iwant && self.clens.len() < LREADS_MAX {
                    if lp1.ok && self.fx.const_ge2(b, bop) {
                        self.clens.push(lp1);
                    } else if lp2.ok && self.fx.const_ge2(b, aop) {
                        self.clens.push(lp2);
                    }
                }
                le = rv.c == tt::TokenType::LessThanEqual as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
            } else if is_eq {
                ck = self.vkey(b, rv.a);
                ck2 = self.vkey(b, rv.b);
                lp1 = self.oper_len_lp(b, rv.a);
                lp2 = self.oper_len_lp(b, rv.b);
            } else if is_rem || is_sub {
                ck = self.vkey(b, rv.a);
                ck2 = self.vkey(b, rv.b);
                lp1 = self.oper_len_lp(b, rv.a);
            } else if rv.kind == ir::RV_USE {
                let op = b.operand(rv.a);
                if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.fx.whole_local(b, op.data) == ir::IR_NONE {
                    flp = self.oper_len_lp(b, rv.a);
                }
            } else if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT {
                let lop = cap::view_len_operand(unsafe &*self.fx.pkg, b, &rv);
                if lop != ir::IR_NONE {
                    vlp = self.oper_len_lp(b, lop);
                }
            }
        }
        let cpk = if dest != ir::IR_NONE && (rv.kind == ir::RV_USE || self.fx.widen_cast(b, &rv)) {
            self.vkey(b, rv.a)
        } else {
            fx::vkey_none()
        };
        // Phase 3: commit statement write effects to `fx`, then materialize post-write inequalities and bindings for `dest`.
        self.fx.apply_stmt(b, &stm);
        self.fx.istep(b, sid);
        if dest == ir::IR_NONE {
            return;
        }
        let dv = self.fx.ver(dest);
        if flp.ok {
            self.place_read(b, &flp, dest, dv);
        }
        let mut cpk2 = cpk;
        if !cpk2.is_local && !cpk2.is_const && rv.kind == ir::RV_BINARY {
            let rk = self.fx.local_key(dest);
            if rk.is_local && rk.l != dest {
                cpk2 = rk;
            }
        }
        self.note_copy(dest, &cpk2);
        if self.fx.cast_prev != ir::IR_NONE {
            self.rename_facts(self.fx.cast_prev, self.fx.cast_prev_v, dest, dv);
        }
        if win_a.is_local || win_lp.ok {
            let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
            let alp = if win_lp.ok {
                win_lp
            } else if win_a.is_local && win_a.off == 0 {
                self.len_place_of(win_a.l)
            } else {
                lenbind_none()
            };
            self.stmt_fact(pick(win_strict, 0u8, 1u8), &dk, &win_a, &alp);
        }
        if mid_k != 2 && (mid_x.is_local || mid_x.is_const) {
            let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
            let xlp = if mid_x.is_local && mid_x.off == 0 {
                self.len_place_of(mid_x.l)
            } else {
                lenbind_none()
            };
            self.stmt_fact(mid_k, &dk, &mid_x, &xlp);
        }
        if is_bnd {
            let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
            if rop == op9 {
                self.stmt_fact(0, &dk, &bk2, &blp2);
            } else if rop == tt::TokenType::Minus as u8 {
                if self.traps || self.fold_proved(b, &bk2, &bk1, &blp1, true) {
                    self.stmt_fact(1, &dk, &bk1, &blp1);
                }
                if bk1.is_local && bk2.is_local {
                    self.diffof.set(dest as usize, DiffBind { a: bk1, b: bk2, my_v: dv, ok: true });
                }
            } else {
                let shrink = (rop == tt::TokenType::Slash as u8 && bk2.is_const && bk2.c >= 2 || rop == tt::TokenType::RightShift as u8 && bk2.is_const && bk2.c >= 1) && (bk1.is_const && bk1.c >= 1 || bk1.is_local && bk1.off == 0 && self.lower_of(
                    b,
                    bk1.l,
                    bk1.v,
                ) >= 1);
                let kind: u8 = pick(shrink, 0, 1);
                self.stmt_fact(kind, &dk, &bk1, &blp1);
                if rop == tt::TokenType::Ampersand as u8 {
                    self.stmt_fact(1, &dk, &bk2, &blp2);
                }
            }
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_CHUNK {
            self.chunks.push(ChunkBind { e: ck, e_lp: lp1, l: dest, my_v: dv });
        } else if rv.kind == ir::RV_LEN {
            self.lenof.set(dest as usize, self.view_len_capture(b, rv.a, dv));
            self.note_read(dest);
        } else if is_cmp || gw > 0 {
            self.cmpof.set(
                dest as usize,
                CmpBind { a: ck, b: ck2, a_lp: lp1, b_lp: lp2, le: le, my_v: dv, ok: true, w: gw, ao: cao, bo: cbo },
            );
        } else if is_eq {
            let uns = self.uns_ty(b, b.operand(rv.a).ty);
            self.eqof.set(
                dest as usize,
                EqBind {
                    a: ck,
                    b: ck2,
                    a_lp: lp1,
                    b_lp: lp2,
                    my_v: dv,
                    ne: rv.c == tt::TokenType::BangEqual as u8,
                    uns: uns,
                    ok: true,
                },
            );
        } else if is_rem {
            if ck2.is_const && ck2.c > 0 {
                self.remof.set(dest as usize, RemBind { x: ck, x_lp: lp1, c: ck2.c, my_v: dv, ok: true });
            }
        } else if is_sub {
            if ck2.is_local && ck2.off == 0 && ck.is_local {
                let rb = *self.remof.at(ck2.l as usize);
                if rb.ok && rb.my_v == ck2.v && self.same_value(b, &rb.x, &rb.x_lp, &ck, &lp1) {
                    self.alof.set(dest as usize, AlBind { st: rb.c as u64, my_v: dv });
                    self.ialign = true;
                    let mut lp = lenbind_none();
                    if ck.off == 0 {
                        lp = lp1;
                    }
                    let dk = fx::VKey { is_const: false, c: 0, is_local: true, l: dest, v: dv, off: 0 };
                    self.push_fact(key_fact_lp(1, &dk, &ck, &lp));
                }
            }
        } else if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT {
            if vlp.ok {
                self.viewof.set(
                    dest as usize,
                    ViewBind { lb: vlp, my_v: dv, my_pg: self.fx.pgen[dest as usize], ok: true },
                );
            }
        } else if rv.kind == ir::RV_USE {
            if flp.ok {
                self.lenof.set(dest as usize, lenbind_at(flp, dv));
                self.note_read(dest);
                return;
            }
            let op = b.operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                let srcl = self.fx.whole_local(b, op.data);
                if srcl != ir::IR_NONE {
                    let slb = self.len_place_of(srcl);
                    if slb.ok {
                        self.lenof.set(dest as usize, lenbind_at(slb, dv));
                        self.note_read(dest);
                    }
                    if srcl != dest {
                        let sdb = *self.diffof.at(srcl as usize);
                        if sdb.ok && sdb.my_v == self.fx.ver(srcl) {
                            self.diffof.set(dest as usize, DiffBind { a: sdb.a, b: sdb.b, my_v: dv, ok: true });
                        }
                    }
                }
            }
        }
    }
}

pub(package) fn stats_line(st: &BceStats, out: &mut String) {
    out.push_str("bce total ");
    out.push_u64(st.total);
    out.push_str(" removed ");
    out.push_u64(st.removed);
    out.push_str(" ranges ");
    out.push_u64(st.ranges_total);
    out.push_str(" ranges_removed ");
    out.push_u64(st.ranges_removed);
    out.push_str(" coalesced ");
    out.push_u64(st.coalesced);
    out.push_str(" folded ");
    out.push_u64(st.folded);
    out.push_str(" sig_kept ");
    out.push_u64(st.sig_kept);
    out.push_str(" reasons");
    for i in 0..BR_COUNT {
        out.push_str(" ");
        out.push_u64(st.reasons[i]);
    }
}

/// Prove and eliminate or coalesce bounds checks in elaborated body `b` using pooled state `z`.
/// When `check_only` is true (`SC_CORE_IR` re-verification), re-proves existing `*_PROVEN` checks
/// without mutating `b` and returns a non-empty failure reason if any proven check cannot be re-proved.
///
/// Runs a single forward RPO pass combining dominator-scoped inequality facts, loop induction bounds,
/// optional demand-sliced integer intervals, panic-branch folding, and std bounds-checked call elision.
pub(package) fn run(b: &mut ir::CoreBody, pkg: &loader::Package, z: &mut Bce, st: &mut BceStats, check_only: bool) str<
    'static
> {
    let mut doms_ready = false;
    return run_track(b, pkg, z, st, check_only, &mut doms_ready);
}

/// Variant of `run` that reports via `doms_ready` whether `z.fx` holds valid CFG/dominator state
/// for the unmodified CFG topology of `b` so downstream `ir_h2s` can reuse it without rebuilding.
pub(package) fn run_track(
    b: &mut ir::CoreBody,
    pkg: &loader::Package,
    z: &mut Bce,
    st: &mut BceStats,
    check_only: bool,
    doms_ready: &mut bool,
) str<'static> {
    // Phase 1: fast pre-scan skipping bodies with no bounds intrinsics, panicking branches, or std indexing calls.
    *doms_ready = false;
    if z.off {
        return "";
    }
    let nb = b.blocks_len();
    if nb == 0 {
        return "";
    }
    z.fx.pkg = pkg;
    z.lay.pkg = pkg;
    z.lay_used = false;
    z.init_sbk(pkg);
    z.traps = pkg.bc_value(BC_OVERFLOW_CHECKS) != 0;
    let mut checks = false;
    let mut unproven_checks = false;
    let mut has_len = b.entry_ranges.len() != 0 || b.entry_rels.len() != 0;
    for i in 0..b.rvalues_len() {
        let k = b.rvalue_ref(i as u32);
        if k.kind == ir::RV_INTRINSIC && ir::is_check(k.c) {
            checks = true;
            if !((k.c == ir::IN_BOUNDS_PROVEN || k.c == ir::IN_BOUNDS_GROUP_PROVEN || k.c == ir::IN_RANGE_BOUNDS_PROVEN) && k.item.module == ir::CHECK_PROVER) {
                unproven_checks = true;
                break;
            }
        } else if k.kind == ir::RV_LEN {
            has_len = true;
        }
    }
    let mut any_panic = false;
    let mut has_arr_sbk = false;
    let mut has_branch = false;
    let mut has_bool_sw = false;
    let mut sbk_cnt: u32 = 0;
    let has_entry_facts = has_len;
    for i in 0..nb {
        let t = &b.block_ref(i as u32).term;
        if t.kind == ir::TM_SWITCH {
            has_branch = true;
            if !has_bool_sw && t.sw_len == 1 && t.a != ir::IR_NONE && b.switch_pair(t.sw_start as usize) >> 32 == 1 {
                has_bool_sw = true;
            }
            continue;
        }
        if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
            continue;
        }
        if !unproven_checks && !any_panic && t.proved != ir::CP_NO_PANIC && z.callee_noreturn(t.callee) {
            any_panic = true;
        }
        if t.intr == ir::CI_NONE && t.args_len >= 1 && t.args_len <= 3 && (t.args_len != 1 || !has_len) && (t.callee.node & NODE_BODY) == 0 && t.callee.module as usize < z.sbk_mod_off.len() && z.sbk_mod_off[t.callee.module as usize] != u32::MAX {
            let sk = z.sbk_of(t.callee, t.args_len);
            if sk == 255 {
                has_len = true;
            } else if t.args_len >= 2 && t.proved != ir::CP_BOUNDS {
                if sk == ir::SBK_ARR_ELEM_PTR || sk == ir::SBK_ARR_SET {
                    has_arr_sbk = true;
                } else if sk == ir::SBK_ELEM_PTR || sk == ir::SBK_STR_BYTE_AT || sk == ir::SBK_ELEM_SET || sk == ir::SBK_SLICE_SET || sk == ir::SBK_STR_SLICE {
                    sbk_cnt += 1;
                }
            }
        }
    }
    if !checks && !any_panic && !has_arr_sbk && sbk_cnt == 1 && !has_len && has_branch {
        for i in 0..b.rvalues_len() {
            let k = b.rvalue_ref(i as u32);
            if k.kind == ir::RV_USE {
                let op = b.operand(k.a);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    let p = b.place(op.data);
                    if p.proj_len != 0 {
                        let last = b.proj(p.proj_start + p.proj_len - 1);
                        if last.kind == ir::PJ_FIELD && last.data != ir::PJ_UNION_FIELD {
                            let vt = if p.proj_len == 1 {
                                b.local(p.base).ty
                            } else {
                                b.proj(p.proj_start + p.proj_len - 2).ty
                            };
                            if z.fx.is_prelude_field(b, vt, last.sub, "len") {
                                has_len = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    let has_sbk = has_arr_sbk || sbk_cnt >= 2 || sbk_cnt == 1 && has_len && (has_branch || has_entry_facts);
    if !checks && !any_panic && !has_sbk {
        return "";
    }
    if !check_only && !checks && !has_sbk && sbk_cnt == 0 {
        if !has_bool_sw {
            return "";
        }
        let mut any_fold = false;
        for x in 0..nb {
            let t = &b.block_ref(x as u32).term;
            if t.kind == ir::TM_SWITCH && t.sw_len == 1 && t.a != ir::IR_NONE && b.switch_pair(t.sw_start as usize) >> 32 == 1 {
                let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
                if z.doom_scan(b, tt9) || z.doom_scan(b, t.t0) {
                    any_fold = true;
                    break;
                }
            }
        }
        if !any_fold {
            return "";
        }
    }

    // Phase 2: initialize per-body CFG/dominator/escape state, seed guard marks for interval slicing, and trim trailing dead RPO blocks.
    z.begin_body(b, pkg, unproven_checks || any_panic);
    let mut cfg_changed = false;
    z.rep_fn.clear();
    z.rep_batch.truncate(0);
    if unproven_checks || any_panic {
        for i in 0..nb {
            if z.fold_site(b, i as u32) {
                let ck = z.fx.vkey(b, b.block(i as u32).term.a);
                if ck.is_local && ck.off == 0 && ck.l as usize < z.fx.def1.len() && z.fx.def1[ck.l as usize] != ir::IR_NONE {
                    let rv = b.rvalue(b.stmt(z.fx.def1[ck.l as usize]).rvalue);
                    if rv.kind == ir::RV_BINARY && (z.fx.const_ge2(b, rv.a) || z.fx.const_ge2(b, rv.b)) {
                        z.fx.gmark.set(ck.l as usize, z.fx.gstamp);
                        z.fx.gcount += 1;
                    }
                }
            }
        }
        z.iwant = !z.no_int && z.fx.want_ints(b);
    } else {
        z.iwant = false;
    }
    z.itried = false;
    z.ialign = false;
    z.clens.clear();
    z.reads.clear();
    let mut err: str<'static> = "";
    let mut end = z.fx.rpo.len();
    while !check_only && end > 0 && end - 1 != z.fx.clast as usize && !z.fold_site(b, z.fx.rpo[end - 1]) && !z.sbk_site(
        b,
        z.fx.rpo[end - 1],
    ) {
        end -= 1;
    }
    // Phase 3: RPO walk — load inherited/join facts, scan loop headers/IVs, step statements, fold doomed branches, and propagate edge facts.
    for bi in 0..end {
        let blk = z.fx.rpo[bi] as usize;
        z.facts.clear();
        let mut jphi = ir::IR_NONE;
        let mut cur_start: u32 = 0;
        let mut cur_len: u32 = 0;
        let mut has_slice = true;
        if z.in_set[blk] {
            cur_start = z.in_start[blk];
            cur_len = z.in_len[blk];
            let s0 = cur_start as usize;
            z.facts.extend_from_slice(z.in_facts.as_slice()[s0..s0 + cur_len as usize]);
        } else if z.fx.fwd[blk] >= 2 && z.fx.idom[blk] != ir::IR_NONE && z.out_set[z.fx.idom[blk] as usize] {
            let d = z.fx.idom[blk] as usize;
            cur_start = z.out_start[d];
            cur_len = z.out_len[d];
            let s0 = cur_start as usize;
            z.facts.extend_from_slice(z.in_facts.as_slice()[s0..s0 + cur_len as usize]);
            jphi = d as u32;
        }
        z.fx.enter_block(blk as u32);
        if jphi != ir::IR_NONE && !z.no_phi {
            z.phi_facts(b, blk as u32, jphi);
        }
        if z.fx.is_header(blk as u32) {
            z.fx.loop_scan(blk as u32);
            z.iv_scan(b, blk as u32);
            z.fx.loop_bump(b);
            z.iv_facts(b);
        }
        z.fx.ienter(b, blk as u32);
        let bb = b.block(blk as u32);
        z.cur_blk = blk as u32;
        for si in 0..bb.stmt_len {
            z.cur_sid = bb.stmt_start + si;
            z.statement(b, &bb, si, st, check_only, &mut err);
        }
        // Attempt to fold or widen single-arm boolean switches whose failing arm reaches a doomed panic block.
        let mut t = bb.term;
        if t.kind == ir::TM_SWITCH && t.sw_len == 1 && b.switch_pair(t.sw_start as usize) >> 32 == 1 && t.a != ir::IR_NONE {
            let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let ft9 = t.t0;
            let ck = z.vkey(b, t.a);
            if ck.is_local && ck.off == 0 {
                let cb = *z.cmpof.at(ck.l as usize);
                if cb.ok && cb.my_v == ck.v && cb.w == 0 {
                    let mut dir: u32 = 0;
                    if check_only || z.no_fold || !z.doomed_panic(ft9) && !z.doomed_panic(tt9) {} else if z.fold_proved(
                        b,
                        &cb.a,
                        &cb.b,
                        &cb.b_lp,
                        cb.le,
                    ) {
                        dir = 1;
                    } else if z.fold_proved(b, &cb.b, &cb.a, &cb.a_lp, !cb.le) {
                        dir = 2;
                    } else if cb.ao != ir::IR_NONE {
                        let mut why: u8 = 0;
                        z.glp = pick(cb.le, cb.a_lp, cb.b_lp);
                        if !cb.le && z.prove_elem(b, cb.ao, cb.bo, &mut why) {
                            dir = 1;
                        } else if cb.le && z.prove_elem(b, cb.bo, cb.ao, &mut why) {
                            dir = 2;
                        }
                        z.glp = lenbind_none();
                    }
                    if dir != 0 {
                        let folded_before = st.folded;
                        z.fold_to(b, blk as u32, &mut t, dir, st);
                        if st.folded != folded_before {
                            cfg_changed = true;
                        }
                    } else if !check_only && !z.no_fold && !z.no_widen {
                        let n9 = z.try_widen(b, blk as u32, ck.l, &cb);
                        if n9 != 0 {
                            cfg_changed = true;
                            st.coalesced += n9;
                            t = b.block(blk as u32).term;
                        }
                    }
                } else if !check_only && !z.no_fold && !z.no_eq {
                    let eb = *z.eqof.at(ck.l as usize);
                    if eb.ok && eb.my_v == ck.v {
                        let dir = if z.doomed_panic(ft9) && z.eq_always(b, &eb, true) {
                            1u32
                        } else if z.doomed_panic(tt9) && z.eq_always(b, &eb, false) {
                            2u32
                        } else {
                            0u32
                        };
                        if dir != 0 {
                            let folded_before = st.folded;
                            z.fold_to(b, blk as u32, &mut t, dir, st);
                            if st.folded != folded_before {
                                cfg_changed = true;
                            }
                        }
                    }
                }
            }
        } else if check_only && t.kind == ir::TM_GOTO && (t.args_len == 1 || t.args_len == 2) && t.a != ir::IR_NONE {
            let ck = z.vkey(b, t.a);
            let mut ok9 = false;
            if ck.is_local && ck.off == 0 {
                let cb = *z.cmpof.at(ck.l as usize);
                let eb = *z.eqof.at(ck.l as usize);
                if eb.ok && eb.my_v == ck.v {
                    ok9 = z.eq_always(b, &eb, t.args_len == 1);
                } else if cb.ok && cb.my_v == ck.v {
                    ok9 = if t.args_len == 1 {
                        z.fold_proved(b, &cb.a, &cb.b, &cb.b_lp, cb.le)
                    } else {
                        z.fold_proved(b, &cb.b, &cb.a, &cb.a_lp, !cb.le)
                    };
                    let mut why: u8 = 0;
                    if !ok9 && cb.ao != ir::IR_NONE {
                        z.glp = pick(cb.le, cb.a_lp, cb.b_lp);
                        ok9 = if t.args_len == 1 {
                            !cb.le && z.prove_elem(b, cb.ao, cb.bo, &mut why)
                        } else {
                            cb.le && z.prove_elem(b, cb.bo, cb.ao, &mut why)
                        };
                        z.glp = lenbind_none();
                    }
                }
            }
            if !ok9 {
                err = "bce: unprovable fold";
            }
        }
        // Apply call/terminator effects, capture prelude `len()`/`view` return bindings, and close block scope.
        if has_sbk || sbk_cnt != 0 {
            z.check_sbk_call(b, blk as u32, &mut t, check_only);
        }
        let mut recv = ir::IR_NONE;
        let is_len = t.kind == ir::TM_CALL && t.intr == ir::CI_NONE && fx::is_prelude_len_call(pkg, b, &t);
        let view_kind = if !is_len && t.kind == ir::TM_CALL && t.intr == ir::CI_NONE {
            fx::is_prelude_view_call(pkg, b, &t)
        } else {
            fx::VIEW_NONE
        };
        let pure = is_len || view_kind == fx::VIEW_SHARED;
        if is_len {
            recv = z.len_call_receiver(b, &t);
        }
        let mut v_lb = lenbind_none();
        if view_kind != fx::VIEW_NONE {
            let vrecv = z.len_call_receiver(b, &t);
            if vrecv != ir::IR_NONE {
                v_lb = z.view_len_capture(b, vrecv, 0);
            }
        }
        if z.fx.apply_term(b, &t, pure) && !check_only {
            st.sig_kept += 1;
        }
        if t.kind == ir::TM_CALL {
            let none = fx::vkey_none();
            for k in 0..t.dests_len {
                let dl = z.fx.whole_local(b, b.dest_arg((t.dests_start + k) as usize));
                if dl != ir::IR_NONE {
                    z.note_copy(dl, &none);
                }
            }
        }
        if recv != ir::IR_NONE {
            let dl = z.fx.whole_local(b, b.dest_arg(t.dests_start as usize));
            if dl != ir::IR_NONE {
                z.lenof.set(dl as usize, z.view_len_capture(b, recv, z.fx.ver(dl)));
                z.note_read(dl);
            }
        } else if v_lb.ok {
            let dl = z.fx.whole_local(b, b.dest_arg(t.dests_start as usize));
            if dl != ir::IR_NONE {
                z.viewof.set(
                    dl as usize,
                    ViewBind { lb: v_lb, my_v: z.fx.ver(dl), my_pg: z.fx.pgen[dl as usize], ok: true },
                );
            }
        }
        z.fx.leave_block(blk as u32);
        if z.facts.len() as u32 != cur_len {
            has_slice = false;
        }
        if z.jdom[blk] {
            if !has_slice {
                cur_start = z.in_facts.len() as u32;
                z.in_facts.extend_copy(&z.facts);
                cur_len = z.facts.len() as u32;
                has_slice = true;
            }
            z.out_start.set(blk, cur_start);
            z.out_len.set(blk, cur_len);
            z.out_set.set(blk, true);
        }
        // Propagate outgoing facts (plus branch/assert/short-circuit conditions) to dominated successor blocks.
        let mut succ0 = ir::IR_NONE;
        let mut succ_true = ir::IR_NONE;
        let mut ce = ir::IR_NONE;
        if t.kind == ir::TM_SWITCH {
            let k = ir::const_switch_edge(b, blk as u32);
            if k != ir::IR_NONE {
                ce = if k < t.sw_len {
                    (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32
                } else {
                    t.t0
                };
            }
        }
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT {
            succ0 = t.t0;
        } else if t.kind == ir::TM_SWITCH {
            succ0 = t.t0;
            succ_true = bool_target(b, &t, true);
            if succ_true == t.t0 {
                succ0 = bool_target(b, &t, false);
            }
        }
        if succ0 != ir::IR_NONE && (ce == ir::IR_NONE || ce == succ0) && z.flows(blk as u32, succ0) {
            if succ_true != ir::IR_NONE || t.kind == ir::TM_ASSERT && !z.no_eq {
                let st0 = z.in_facts.len();
                z.in_facts.extend_copy(&z.facts);
                if succ_true != ir::IR_NONE {
                    z.cond_facts(b, t.a, false, st0, 0);
                } else {
                    z.cond_facts(b, t.a, true, st0, 0);
                }
                if z.in_facts.len() == st0 + z.facts.len() {
                    if has_slice {
                        z.in_facts.truncate_copy(st0);
                    } else {
                        cur_start = st0 as u32;
                        cur_len = z.facts.len() as u32;
                        has_slice = true;
                    }
                    z.in_start.set(succ0 as usize, cur_start);
                    z.in_len.set(succ0 as usize, cur_len);
                } else {
                    z.in_start.set(succ0 as usize, st0 as u32);
                    z.in_len.set(succ0 as usize, (z.in_facts.len() - st0) as u32);
                }
            } else {
                if !has_slice {
                    cur_start = z.in_facts.len() as u32;
                    z.in_facts.extend_copy(&z.facts);
                    cur_len = z.facts.len() as u32;
                    has_slice = true;
                }
                z.in_start.set(succ0 as usize, cur_start);
                z.in_len.set(succ0 as usize, cur_len);
            }
            z.in_set.set(succ0 as usize, true);
        }
        if succ_true != ir::IR_NONE && (ce == ir::IR_NONE || ce == succ_true) && z.flows(blk as u32, succ_true) {
            let st0 = z.in_facts.len();
            z.in_facts.extend_copy(&z.facts);
            let st_i = succ_true as usize;
            z.cond_facts(b, t.a, true, st0, 0);
            if z.in_facts.len() == st0 + z.facts.len() {
                if has_slice {
                    z.in_facts.truncate_copy(st0);
                } else {
                    cur_start = st0 as u32;
                    cur_len = z.facts.len() as u32;
                    has_slice = true;
                }
                z.in_start.set(st_i, cur_start);
                z.in_len.set(st_i, cur_len);
            } else {
                z.in_start.set(st_i, st0 as u32);
                z.in_len.set(st_i, (z.in_facts.len() - st0) as u32);
            }
            z.in_set.set(st_i, true);
        }
        let mut tl = ir::IR_NONE;
        let mut pol = true;
        let mut tj = if t.kind == ir::TM_GOTO {
            z.and_join(b, blk as u32, t.t0, &mut tl, true)
        } else {
            ir::IR_NONE
        };
        if tj == ir::IR_NONE && t.kind == ir::TM_GOTO && !z.no_eq {
            pol = false;
            tj = z.and_join(b, blk as u32, t.t0, &mut tl, false);
        }
        if tj != ir::IR_NONE {
            let st0 = z.in_facts.len();
            z.in_facts.extend_copy(&z.facts);
            let tr = z.fx.copy_root(tl);
            let ck = fx::VKey { is_const: false, c: 0, is_local: true, l: tr, v: z.fx.ver(tr), off: 0 };
            z.cond_key_facts(b, &ck, pol, st0, 0);
            if z.in_facts.len() == st0 + z.facts.len() {
                if has_slice {
                    z.in_facts.truncate_copy(st0);
                } else {
                    cur_start = st0 as u32;
                    cur_len = z.facts.len() as u32;
                    has_slice = true;
                }
                z.in_start.set(tj as usize, cur_start);
                z.in_len.set(tj as usize, cur_len);
            } else {
                z.in_start.set(tj as usize, st0 as u32);
                z.in_len.set(tj as usize, (z.in_facts.len() - st0) as u32);
            }
            z.in_set.set(tj as usize, true);
        }
    }
    if !check_only && z.rep != null && z.rep_batch.len() != 0 {
        unsafe (*z.rep).push_batch(&mut z.rep_batch);
    }
    *doms_ready = !cfg_changed;
    return err;
}

lemma bc_chain(x: int, y: int, z: int, a: int, b: int)
    requires x + a <= y && y + b <= z
    ensures x + a + b <= z
{}

lemma bc_offset(x: int, y: int, fo: int, fneed: int, flo: int, io: int, need: int, lo: int)
    requires x + fo + fneed <= y + flo && io - fo + need - fneed <= lo - flo
    ensures x + io + need <= y + lo
{}

lemma bc_const(x: int, ioff: int, c: int, off: int, need: int, lo: int, y: int)
    requires x + ioff <= c
    ensures x + off <= c - ioff + off
    ensures !(c - ioff + off + need <= lo && lo <= y) || x + off + need <= y
{}

lemma bc_stride(x: int, q: int, st: int, ph: int, hx: int)
    requires st >= 1 && 0 <= ph && ph < st && q >= 0 && x == q * st + ph && x <= hx
    ensures x <= hx - (hx - ph) % st
{
    let d = hx - ph;
    arith::div_mod(d, st);
    let qq = d / st;
    if q > qq {
        arith::mul_le(qq + 1, q, st);
    }
    arith::mul_le(q, qq, st);
}

lemma bc_nowrap(x: int, lo: int, hi: int, d: int, m: int)
    requires lo <= x && x <= hi && 0 <= lo && hi <= m
    ensures !(0 <= d && d <= lo) || 0 <= x - d
    ensures !(0 <= d && hi <= m - d) || x + d <= m
{}

lemma bc_nowrap_len(x: int, n: int, d: int, m: int)
    requires x <= n && n <= m / 2 && 0 <= d && d <= 64 && m >= 255
    ensures x + d <= m
{}

lemma bc_nowrap_strict(x: int, y: int, off: int, m: int)
    requires off >= 1 && x + off - 1 < y && y <= m
    ensures x + off <= m
{}

lemma bc_narrow(x: int, w0: nat, len: int)
    requires 0 <= x && x < arith::pow2(w0) && arith::pow2(w0) <= len
    ensures x < len
{}

lemma bc_group(s: int, w: int, len: int, sh: int, ll: int)
    requires 0 <= s && w >= 1
    ensures !(s + w - 1 < len) || s <= len && w <= len - s
    ensures !(s <= sh && ll <= len && w <= ll && sh <= ll - w) || s <= len && w <= len - s
{}

lemma bc_ints(x: int, xh: int, y: int, yl: int)
    requires x <= xh && yl <= y
    ensures !(xh < yl) || x < y
    ensures !(xh <= yl) || x <= y
{}

lemma bc_aligned(l: int, y: int, q1: int, q2: int, a: int, ph: int, c: int)
    requires a >= 1 && l == q1 * a + ph && y == q2 * a + ph && l < y && 0 <= c && c < a
    ensures l + c < y
{
    if q1 >= q2 {
        arith::mul_le(q2, q1, a);
    }
    arith::mul_le(q1 + 1, q2, a);
}

lemma bc_phase(l: int, i: int, a: int, s: int, p: int)
    requires a >= 1 && p >= 0 && l == i * (a * s) + p
    ensures l == (i * s + p / a) * a + p % a
{
    arith::div_mod(p, a);
}

lemma bc_reach(x: int, o: int, n: int, d: int, m: int)
    requires x + o < n && n <= m && 0 <= d && (d <= 1 || n <= m / 2 && d < 8) && m >= 255
    ensures x + o + d <= m
{}

lemma bc_window(x: int, y: int, a: int)
    requires 0 <= y && y <= a && x <= a - y
    ensures x + y <= a
{}

lemma bc_mid_div(lo: int, x: int, c: int)
    requires 0 <= lo && lo <= x && c >= 2
    ensures lo + (x - lo) / c <= x
    ensures !(lo < x) || lo + (x - lo) / c < x
{
    arith::div_mod(x - lo, c);
    arith::mul_le(2, c, (x - lo) / c);
}

lemma bc_mid_shr(lo: u64, x: u64, c: u64)
    requires lo <= x && c >= 1 && c < 64
    ensures lo + (x - lo >> c) <= x
    ensures !(lo < x) || lo + (x - lo >> c) < x
{}

lemma bc_mid_sum(lo: int, x: int, c: int, m: int)
    requires 0 <= lo && lo <= x && x <= m && c >= 2
    ensures (lo + x) % (m + 1) / c <= x
    ensures !(lo < x) || (lo + x) % (m + 1) / c < x
{
    let s = lo + x;
    let mm = m + 1;
    if s <= m {
        arith::mod_unique(s, 0, s, mm);
    } else {
        arith::mod_unique(s, 1, s - mm, mm);
    }
    let r = s % mm;
    arith::div_mod(r, c);
    arith::mul_le(2, c, r / c);
}

lemma bc_iv_up(l: int, d: int, k: int, y: int, e: int)
    requires e <= l && k >= 1 && (l + d < y && d >= k - 1 || l + d <= y && d >= k)
    ensures e <= l + k && l + k <= y
{}

lemma bc_iv_down(l: int, lo: int, e: int)
    requires 0 <= lo && l <= e && (l > lo || l != 0 && l >= 0)
    ensures 0 <= l - 1 && l - 1 <= e
{}

lemma bc_iv_bound(x: u64, n: u64, m: u64)
    requires n >= 1
    ensures x % n < n && (x & m) <= m
{}

lemma bc_cond(a: int, b: int)
    ensures a < b || b <= a
    ensures !(a == b) || a <= b && b <= a
    ensures !(a != b && a <= b) || a < b
    ensures !(0 <= a && a != 0) || 0 < a
{}

lemma bc_rem_align(x: int, c: int, i: int, e: int)
    requires x >= 0 && c >= 1
    ensures x - x % c <= x && x - x % c == x / c * c
    ensures !(i < x % c && x % c <= e) || i < e
{
    arith::div_mod(x, c);
}

lemma bc_group_fits(a: int, b: int, w: int, k: int)
    requires a + w <= b && 0 <= k && k < w
    ensures a + k < b
{}

lemma bc_mul_div(i: int, a: int, d: int, num: int, r: int)
    requires 0 <= i && 1 <= a && a <= d && 0 <= num && i < num / d && 0 <= r && r < a
    ensures 0 <= a * i + r && a * i + r < num
{
    arith::div_mod(num, d);
    arith::mul_le(i + 1, num / d, d);
    arith::mul_le(a, d, i + 1);
}

lemma bc_mul_div_off(i: int, a: int, d: int, len: int, b: int, r: int)
    requires 0 <= i && 1 <= a && a <= d && 0 <= b && b <= len && i < (len - b) / d && 0 <= r && r < a + b
    ensures 0 <= a * i + r && a * i + r < len
{
    let num = len - b;
    arith::div_mod(num, d);
    arith::mul_le(i + 1, num / d, d);
    arith::mul_le(a, d, i + 1);
}

lemma bc_mul_bound(i: int, n: int, a: int, len: int, r: int)
    requires 0 <= i && i < n && 1 <= a && a * n <= len && 0 <= r && r < a
    ensures 0 <= a * i + r && a * i + r < len
{
    arith::mul_le(i + 1, n, a);
}

lemma bc_div_mul_le(n: int, a: int)
    requires 0 <= n && 1 <= a
    ensures 0 <= n / a * a && n / a * a <= n
{
    arith::div_mod(n, a);
}

lemma bc_shr_shl_le(n: u64, k: u64)
    requires k < 64
    ensures n >> k << k <= n
{}

lemma bc_shr_mul(i: u64, n: u64, k: u64, r: u64)
    requires k >= 1 && k < 64 && i < n >> k && r < 1u64 << k
    ensures i << k <= ~0u64 - r && (i << k) + r < n
{
    let q = n >> k;
    bc_shr_shl_le(n, k);
    assert(i + 1 <= q);
    assert(i + 1 << k <= q << k);
}

lemma bc_sub_strict(a: int, b: int)
    requires 1 <= b && b <= a
    ensures 0 <= a - b && a - b < a
{}

lemma bc_sub_diff(i: int, lo: int, hi: int)
    requires 0 <= lo && lo <= i
    ensures !(i < hi) || 0 <= i - lo && i - lo < hi - lo
    ensures !(i <= hi) || 0 <= i - lo && i - lo <= hi - lo
{}

lemma bc_same_base_sub(x: int, oa: int, ob: int)
    requires oa >= ob
    ensures x + oa - (x + ob) == oa - ob && x + oa - (x + ob) >= 0
{}

lemma bc_window_strict(x: int, y: int, a: int)
    requires 0 <= y && y <= a && x < a - y
    ensures x + y < a
{}

lemma bc_iv_down_k(l: int, k: int, lo: int, e: int)
    requires k >= 1 && l <= e && (l >= lo && lo >= k || l > lo && lo >= k - 1)
    ensures 0 <= l - k && l - k < l && l - k <= e
{}

lemma bc_iv_up_nowrap(l: int, k: int, y: int, e: int, m: int)
    requires 0 <= e && e <= l && l < y && k >= 1 && y <= m - k + 1
    ensures e <= l + k && l + k <= m
{}

lemma bc_shr_hi(x: u64, hi: u64, c: u64)
    requires x <= hi && c < 64
    ensures x >> c <= hi >> c
{}

lemma bc_div_hi(x: int, hi: int, c: int)
    requires 0 <= x && x <= hi && c >= 1
    ensures 0 <= x / c && x / c <= hi / c
{
    arith::div_mod(x, c);
    arith::div_mod(hi, c);
    if x / c > hi / c {
        arith::mul_le(hi / c + 1, x / c, c);
    }
}

lemma bc_narrow_uns(x: int, w: nat)
    requires 0 <= x
    ensures 0 <= x % arith::pow2(w) && x % arith::pow2(w) <= x
{
    let p = arith::pow2(w);
    arith::pow2_pos(w);
    arith::div_mod(x, p);
}

lemma bc_signed_cast_bound(l: int, i: int, w: nat)
    requires 0 <= l && w >= 1 && 0 <= i
    ensures !(i < if l % arith::pow2(w) < arith::pow2(w - 1) {
        l % arith::pow2(w)
    } else {
        l % arith::pow2(w) - arith::pow2(w)
    }) || i < l
    ensures !(i <= if l % arith::pow2(w) < arith::pow2(w - 1) {
        l % arith::pow2(w)
    } else {
        l % arith::pow2(w) - arith::pow2(w)
    }) || i <= l
{
    let p = arith::pow2(w);
    arith::pow2_pos(w);
    arith::div_mod(l, p);
}

lemma bc_signed_iv_up(l: int, y: int, e: int, smax: int)
    requires 0 <= e && e <= l && l < y && y <= smax
    ensures 0 <= l + 1 && e <= l + 1 && l + 1 <= y && l + 1 <= smax
{}

lemma bc_phi_minmax(a: int, b: int, r: int)
    ensures !(a < b && r == a || !(a < b) && r == b) || r <= a && r <= b
    ensures !(a <= b && r == a || !(a <= b) && r == b) || r <= a && r <= b
    ensures !(a < b && r == b || !(a < b) && r == a) || a <= r && b <= r
    ensures !(a <= b && r == b || !(a <= b) && r == a) || a <= r && b <= r
{}

lemma bc_phi_clamp(x: int, w: int, b: int, r: int)
    ensures !(x < b && r == x || !(x < b) && r == w && w < b) || r < b
    ensures !(x <= b && r == x || !(x <= b) && r == w && w <= b) || r <= b
    ensures !(b <= x && r == x || !(b <= x) && r == w && b <= w) || b <= r
{}

lemma bc_cond_bool(a: bool, b: bool)
    ensures !(a && b) || a && b
    ensures !!(a || b) || !a && !b
{}

lemma bc_switch_default(x: int, k: int)
    requires 0 <= x && k >= 1 && forall v in 0..k { x != v }
    ensures k <= x
{}

lemma bc_dominance_prior(lo: int, i: int, hi: int, len: int)
    ensures !(i <= hi && hi < len) || i < len
    ensures !(lo <= i && i < hi && hi <= len) || i < len && lo <= len
{}

lemma bc_div_uns(b: int)
    requires b >= 1
    ensures b != 0
{}

lemma bc_div_signed(a: int, b: int, smin: int)
    requires smin < 0
    ensures !(b >= 1) || b != 0 && !(a == smin && b == -1)
    ensures !(b <= -2) || b != 0 && !(a == smin && b == -1)
    ensures !(b != 0 && a > smin) || b != 0 && !(a == smin && b == -1)
{}

lemma bc_shift_safe(c: int, hi: int, bits: int)
    requires 0 <= c && c <= hi && hi < bits
    ensures 0 <= c && c < bits
{}

lemma bc_add_uns_safe(a: int, b: int, ah: int, bh: int, m: int)
    requires 0 <= a && a <= ah && 0 <= b && b <= bh && ah <= m - bh
    ensures 0 <= a + b && a + b <= m
{}

lemma bc_step_safe(a: int, y: int, lo: int, hi: int)
    ensures !(lo <= a && a < y && y <= hi) || lo <= a + 1 && a + 1 <= hi
    ensures !(lo <= y && y < a && a <= hi) || lo <= a - 1 && a - 1 <= hi
{}

lemma bc_sub_uns_safe(a: int, b: int, m: int)
    requires 0 <= b && b <= a && a <= m
    ensures 0 <= a - b && a - b <= m
{}

lemma bc_mul_uns_safe(a: int, b: int, ah: int, bh: int, m: int)
    requires 0 <= a && a <= ah && 0 <= b && b <= bh && m >= 0 && (bh == 0 || ah <= m / bh)
    ensures 0 <= a * b && a * b <= m
{
    if bh > 0 {
        arith::div_mod(m, bh);
        arith::mul_le(a, ah, b);
        arith::mul_le(b, bh, ah);
        arith::mul_le(ah, m / bh, bh);
    }
}

lemma bc_signed_arith_safe(a: int, b: int, al: int, ah: int, bl: int, bh: int, smin: int, smax: int)
    requires al <= a && a <= ah && bl <= b && b <= bh
    ensures !(smin <= al + bl && ah + bh <= smax) || smin <= a + b && a + b <= smax
    ensures !(smin <= al - bh && ah - bl <= smax) || smin <= a - b && a - b <= smax
    ensures !(smin <= al * bl && al * bl <= smax && smin <= al * bh && al * bh <= smax && smin <= ah * bl && ah * bl <= smax && smin <= ah * bh && ah * bh <= smax) || smin <= a * b && a * b <= smax
{
    if b >= 0 {
        arith::mul_le(al, a, b);
        arith::mul_le(a, ah, b);
        if al >= 0 {
            arith::mul_le(bl, b, al);
        } else {
            arith::mul_le(b, bh, 0 - al);
        }
        if ah >= 0 {
            arith::mul_le(b, bh, ah);
        } else {
            arith::mul_le(bl, b, 0 - ah);
        }
    } else {
        arith::mul_le(al, a, 0 - b);
        arith::mul_le(a, ah, 0 - b);
        if ah >= 0 {
            arith::mul_le(bl, b, ah);
        } else {
            arith::mul_le(b, bh, 0 - ah);
        }
        if al >= 0 {
            arith::mul_le(b, bh, al);
        } else {
            arith::mul_le(bl, b, 0 - al);
        }
    }
}

lemma bc_const_item(x: int, c: int, off: int)
    requires x == c
    ensures x + off == c + off
{}

lemma bc_iv_stride(init: int, q: int, stride: int, n: int)
    requires stride >= 2 && init >= 0 && init % stride == 0 && q == init / stride && n >= 0
    ensures init == q * stride && init + n * stride == (q + n) * stride
{
    arith::div_mod(init, stride);
}

lemma bc_iv_aligned_nowrap(i: u64, y: u64, k: u64)
    requires k >= 2 && i % k == 0 && y % k == 0 && i < y
    ensures i <= u64::MAX - k && i + k <= y
{
    let qi = i / k;
    let qy = y / k;
    assert(qi * k == i);
    assert(qy * k == y);
    assert(qi < qy);
    assert(qi + 1 <= qy);
    assert((qi + 1) * k <= qy * k);
}

lemma bc_join_intersect(c: bool, x: int, y: int)
    requires (c ==> x < y) && (!c ==> x <= y)
    ensures x <= y
{}

lemma bc_join_merged_local(c: bool, x1: int, x2: int, y: int)
    requires x1 < y && x2 < y
    ensures if c {
        x1
    } else {
        x2
    } < y
{}

lemma bc_join_const_max(c: bool, x1: int, x2: int, c1: int, c2: int)
    requires x1 <= c1 && x2 <= c2
    ensures if c {
        x1
    } else {
        x2
    } <= if c1 >= c2 {
        c1
    } else {
        c2
    }
{}

lemma bc_shift_dom_bound(s: int, w: int, len: int)
    requires 0 <= s && s < w && w <= len
    ensures 0 <= s && s < len
{}

lemma bc_trunc_exact_bound(x: int, mod_w: int)
    requires 0 <= x && x < mod_w
    ensures x % mod_w == x
{}

lemma bc_entry_range(x: int, lo: int, hi: int, len: int)
    requires lo <= x && x <= hi && hi < len
    ensures lo <= x && x < len
{}

lemma bc_iv_cond_up(entry: int, l: int, y: int, inc: bool)
    requires entry <= l && l <= y && (inc ==> l < y)
    ensures entry <= if inc {
        l + 1
    } else {
        l
    } && if inc {
        l + 1
    } else {
        l
    } <= y
{}

lemma bc_slow_iv_le(w: int, m: int, y: int, inc: bool)
    requires 0 <= w && w <= m && m < y
    ensures if inc {
        w + 1
    } else {
        w
    } <= m + 1 && if inc {
        w + 1
    } else {
        w
    } <= y
{}

lemma bc_window_off(x: int, y: int, a: int, m: int, k: int)
    requires 0 <= x && 0 <= y
    ensures !(x <= m && (k > m && y + k <= a || k >= m && y + k < a)) || x + y < a
{}
