// LIR loop-nest memory optimization, bounded-overflow proving, sum widening, and prefetching.
import lir::loops::core as *;
import lir::loops::vec_plan as *;
import lir::loops::vec_emit as *;
import lir::loops::linearize as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::loops::scalar_opt as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::verify as lv;
import ast::ast as ast;

extend LoopOpt {
    // Proves signed or unsigned `O_ADDO`/`O_SUBO` accumulators in a bounded counted loop cannot
    // overflow using 128-bit interval arithmetic over the worst-case trip-count prefix sum (constant
    // step, linear IV/extension sum, `iv % m`, or bounded step), replacing `O_ADDO`/`O_SUBO` with
    // `O_ADD`/`O_SUB` (`ARITH_NUW`/`ARITH_NSW`) and folding overflow trap branches away.
    pub(module) fn prove_bounded_addo(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32) bool {
        let (mut ok, mut is_top, mut entry_ed, mut back_ed, mut back_is_b, _) = self.linear_trap_chain(
            b,
            h,
            p,
            u,
            false,
        );
        let mut cmp_blk = ast::pick(is_top, h, u);
        if !ok && p != NONE && self.lblocks.len() > 0 && self.lblocks.len() <= 16 && u != h {
            let tp = term(b, p);
            let tu = term(b, u);
            if tp.op == O_JMP && b.edge_target(tp.a) == h && tu.op == O_JMP && b.edge_target(tu.a) == h && LoopOpt::header_in_two(
                b,
                h,
            ) {
                self.uchain.truncate(0);
                let mut cur = h;
                let mut eb = NONE;
                let mut stay_b = false;
                let mut valid = true;
                for _ in 0..self.lblocks.len() {
                    if !self.inl[cur as usize] || cur != h && b.blocks[cur as usize].param_len != 0 || self.uchain.contains(
                        &cur,
                    ) {
                        valid = false;
                        break;
                    }
                    self.uchain.push(cur);
                    if cur == u {
                        break;
                    }
                    let tc = term(b, cur);
                    if tc.op == O_JMP {
                        let nxt = b.edge_target(tc.a);
                        if b.edge_nargs(tc.a) != 0 || !self.inl[nxt as usize] || nxt == h {
                            valid = false;
                            break;
                        }
                        cur = nxt;
                    } else if tc.op == O_BR && tc.a != VNONE {
                        let tb = b.edge_target(tc.b);
                        let tc2 = b.edge_target(tc.c);
                        if self.inl[tb as usize] && tb != h && b.edge_nargs(tc.b) == 0 && self.cold_trap_ok(b, tc2) {
                            cur = tb;
                        } else if self.inl[tc2 as usize] && tc2 != h && b.edge_nargs(tc.c) == 0 && self.cold_trap_ok(
                            b,
                            tb,
                        ) {
                            cur = tc2;
                        } else if eb == NONE && self.inl[tb as usize] && tb != h && b.edge_nargs(tc.b) == 0 && !self.inl[tc2 as usize] {
                            eb = cur;
                            stay_b = true;
                            cur = tb;
                        } else if eb == NONE && self.inl[tc2 as usize] && tc2 != h && b.edge_nargs(tc.c) == 0 && !self.inl[tb as usize] {
                            eb = cur;
                            stay_b = false;
                            cur = tc2;
                        } else {
                            valid = false;
                            break;
                        }
                    } else {
                        valid = false;
                        break;
                    }
                }
                if valid && eb != NONE && self.uchain.len() == self.lblocks.len() && self.uchain[self.uchain.len() - 1] == u {
                    ok = true;
                    is_top = false;
                    entry_ed = tp.a;
                    back_ed = tu.a;
                    back_is_b = stay_b;
                    cmp_blk = eb;
                }
            }
        }
        if !ok {
            return false;
        }
        let hb = b.blocks[h as usize];
        let old_ps = hb.param_start;
        let old_np = hb.param_len as u32;
        let tcmp = term(b, cmp_blk);
        if (tcmp.a & (VPARAM | VFLAG)) != 0 || b.insts[tcmp.a as usize].op != O_ICMP {
            return false;
        }
        let cmp = b.insts[tcmp.a as usize];
        let mut iv = VNONE;
        let mut iv_bits: u32 = 0;
        let mut iv_signed = false;
        let mut iv_step: u64 = 1;
        let mut j0_s: i128 = 0;
        let mut trips: u128 = 0;
        let cc = if back_is_b {
            cmp.aux
        } else {
            opposite(cmp.aux)
        };
        for q in 0..old_np {
            let pv = VPARAM | old_ps + q;
            let ty = b.params[(old_ps + q) as usize];
            if !is_int(ty) || ty == T_I128 || is_vec(ty) {
                continue;
            }
            let nx = b.edge_arg(back_ed, q);
            if nx == VNONE || (nx & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let nt = b.insts[nx as usize];
            let bits = type_bits(ty, 8);
            let max_v = mask_of(bits);
            let smax_v = smax(bits);
            let mut step_c: u64 = 0;
            if nt.op == O_ADD || nt.op == O_ADDO {
                if nt.a == pv && is_const(b, nt.b) {
                    step_c = raw_const(b, nt.b) & max_v;
                } else if nt.b == pv && is_const(b, nt.a) {
                    step_c = raw_const(b, nt.a) & max_v;
                }
            }
            let ji = b.edge_arg(entry_ed, q);
            if step_c == 0 || step_c > max_v >> 1 || ji == VNONE || !is_const(b, ji) {
                continue;
            }
            let mut cmp_lhs = VNONE;
            let mut bound_v = VNONE;
            let mut stay_cc: u16 = 0;
            let cands: [Value; 2] = if is_top {
                [pv, VNONE]
            } else {
                [nx, pv]
            };
            for ci in 0..2usize {
                let cand = cands[ci];
                if cand == VNONE {
                    continue;
                }
                if cmp.a == cand {
                    cmp_lhs = cand;
                    bound_v = cmp.b;
                    stay_cc = cc;
                    break;
                }
                if cmp.b == cand {
                    cmp_lhs = cand;
                    bound_v = cmp.a;
                    stay_cc = mirror(cc);
                    break;
                }
            }
            if bound_v == VNONE {
                continue;
            }
            let pre_inc_bottom = !is_top && cmp_lhs == pv;
            let is_s = stay_cc == C_SLT || stay_cc == C_SLE;
            let is_u = stay_cc == C_ULT || stay_cc == C_ULE || stay_cc == C_NE;
            if !is_s && !is_u {
                continue;
            }
            let is_ne = stay_cc == C_NE;
            if is_ne && step_c != 1 {
                continue;
            }
            let strict = stay_cc == C_SLT || stay_cc == C_ULT || is_ne;
            if is_u {
                let start_u = raw_const(b, ji) & max_v;
                let nb_u = if is_const(b, bound_v) {
                    raw_const(b, bound_v) & max_v
                } else if !is_ne || is_top && start_u == 0 {
                    let ub = Self::value_ubound(b, p, bound_v, 4);
                    if ub < max_v {
                        ub
                    } else if !is_ne {
                        max_v
                    } else {
                        continue;
                    }
                } else {
                    continue;
                };
                let nb_u128: u128 = nb_u;
                let step_u128: u128 = step_c;
                if !strict {
                    if nb_u128 + step_u128 > max_v {
                        continue;
                    }
                } else if step_c > 1 && nb_u128 + step_u128 - 1 > max_v {
                    continue;
                }
                let tr: u128 = if pre_inc_bottom {
                    if nb_u < start_u {
                        continue;
                    }
                    let diff: u128 = nb_u - start_u;
                    let span = if strict {
                        diff
                    } else {
                        diff + 1
                    };
                    (span + step_u128 - 1) / step_u128 + 1
                } else {
                    if nb_u < start_u || strict && nb_u == start_u {
                        continue;
                    }
                    let diff: u128 = nb_u - start_u;
                    let span = if strict {
                        diff
                    } else {
                        diff + 1
                    };
                    (span + step_u128 - 1) / step_u128
                };
                if tr > 0 {
                    iv = pv;
                    iv_bits = bits;
                    iv_signed = false;
                    iv_step = step_c;
                    j0_s = u64_to_i128(start_u);
                    trips = tr;
                    break;
                }
            } else {
                let start_s = sign_extend(raw_const(b, ji), bits);
                let nb_s = if is_const(b, bound_v) {
                    sign_extend(raw_const(b, bound_v), bits)
                } else {
                    let ub = Self::value_ubound(b, p, bound_v, 4);
                    if ub <= smax_v as u64 {
                        ub as i64
                    } else {
                        smax_v
                    }
                };
                let nb_s128: i128 = nb_s;
                let start_s128: i128 = start_s;
                let step_s128: i128 = u64_to_i128(step_c);
                let step_u128: u128 = step_c;
                if !strict {
                    if nb_s128 + step_s128 > smax_v {
                        continue;
                    }
                } else if step_c > 1 && nb_s128 + step_s128 - 1 > smax_v {
                    continue;
                }
                let tr: u128 = if pre_inc_bottom {
                    if nb_s < start_s {
                        continue;
                    }
                    let diff = (nb_s128 - start_s128) as u128;
                    let span = if strict {
                        diff
                    } else {
                        diff + 1
                    };
                    (span + step_u128 - 1) / step_u128 + 1
                } else {
                    if nb_s < start_s || strict && nb_s == start_s {
                        continue;
                    }
                    let diff = (nb_s128 - start_s128) as u128;
                    let span = if strict {
                        diff
                    } else {
                        diff + 1
                    };
                    (span + step_u128 - 1) / step_u128
                };
                if tr > 0 {
                    iv = pv;
                    iv_bits = bits;
                    iv_signed = true;
                    iv_step = step_c;
                    j0_s = start_s;
                    trips = tr;
                    break;
                }
            }
        }
        if iv == VNONE || trips == 0 {
            return false;
        }
        let mut changed = false;
        let t128 = trips;
        let tri_opt = tri_u128(t128);
        let iv_step_128: u128 = iv_step;
        let iv_last_s: i128 = if let Some(dspan) = (t128 - 1).checked_mul(&iv_step_128) {
            if dspan <= i128_max_u() {
                let dspan_s = dspan as i128;
                if let Some(lv) = j0_s.checked_add(&dspan_s) {
                    lv
                } else {
                    return false;
                }
            } else {
                return false;
            }
        } else {
            return false;
        };
        for q in 0..old_np {
            let acc = VPARAM | old_ps + q;
            let ty = b.params[(old_ps + q) as usize];
            if !is_int(ty) || ty == T_I128 || is_vec(ty) {
                continue;
            }
            let init_v = b.edge_arg(entry_ed, q);
            let nx = b.edge_arg(back_ed, q);
            if nx == VNONE || (nx & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let nt = b.insts[nx as usize];
            if nt.op != O_ADDO && nt.op != O_SUBO || nt.ty != ty {
                continue;
            }
            let step = if nt.op == O_ADDO {
                if nt.a == acc {
                    nt.b
                } else if nt.b == acc {
                    nt.a
                } else {
                    VNONE
                }
            } else if nt.a == acc {
                nt.b
            } else {
                VNONE
            };
            if step == VNONE {
                continue;
            }
            let acc_bits = type_bits(ty, 8);
            let max_v = mask_of(acc_bits);
            let max_u128: u128 = max_v;
            let is_signed = (nt.aux & OV_SIGNED) != 0;
            let mut safe = false;
            let mut new_flags: u16 = 0;
            if !is_signed {
                let acc0_u64 = if is_const(b, init_v) {
                    raw_const(b, init_v) & max_v
                } else if nt.op == O_ADDO {
                    Self::value_ubound(b, p, init_v, 4)
                } else {
                    u64::MAX
                };
                if acc0_u64 > max_v {
                    continue;
                }
                let acc0: u128 = acc0_u64;
                let room = if nt.op == O_ADDO {
                    max_u128 - acc0
                } else {
                    acc0
                };
                let mut bound_ok = false;
                let mut max_sum: u128 = 0;
                let iv_nonneg = j0_s >= 0;
                let iv_smax: i128 = smax(iv_bits);
                let is_iv_u = step == iv && iv_nonneg || (step & (VPARAM | VFLAG)) == 0 && (b.insts[step as usize].op == O_ZEXT && b.insts[step as usize].a == iv && (!iv_signed || iv_nonneg) || b.insts[step as usize].op == O_SEXT && b.insts[step as usize].a == iv && iv_nonneg && iv_last_s <= iv_smax || b.insts[step as usize].op == O_UREM && b.insts[step as usize].a == iv && (!iv_signed || iv_nonneg));
                if is_const(b, step) {
                    let c: u128 = raw_const(b, step) & max_v;
                    if c == 0 || t128 <= room / c {
                        max_sum = t128 * c;
                        bound_ok = true;
                    }
                } else if is_iv_u {
                    let j0_u = j0_s as u128;
                    if let Some(tr) = tri_opt {
                        if let Some(dt) = tr.checked_mul(&iv_step_128) {
                            if let Some(s0) = t128.checked_mul(&j0_u) {
                                if let Some(tot) = s0.checked_add(&dt) {
                                    if tot <= room {
                                        max_sum = tot;
                                        bound_ok = true;
                                    }
                                }
                            }
                        }
                    }
                } else if (step & VPARAM) != 0 && (step & VFLAG) == 0 {
                    let rq = param_in_block(hb, step);
                    if rq != NONE && b.params[(old_ps + rq) as usize] == ty {
                        let ri = b.edge_arg(entry_ed, rq);
                        let rnx = b.edge_arg(back_ed, rq);
                        let mut have_r0 = false;
                        let mut r0_max: u128 = 0;
                        if is_const(b, ri) {
                            have_r0 = true;
                            r0_max = raw_const(b, ri) & max_v;
                        } else if ri != VNONE && (ri & (VPARAM | VFLAG)) == 0 && b.insts[ri as usize].op == O_UREM && is_const(
                            b,
                            b.insts[ri as usize].a,
                        ) {
                            have_r0 = true;
                            r0_max = raw_const(b, b.insts[ri as usize].a) & max_v;
                        }
                        if have_r0 && rnx != VNONE && (rnx & (VPARAM | VFLAG)) == 0 && b.insts[rnx as usize].op == O_SELECT {
                            let rs = b.insts[rnx as usize];
                            let (z_arm, inc_arm) = if is_const(b, rs.b) && raw_const(b, rs.b) == 0 {
                                (rs.b, rs.c)
                            } else if is_const(b, rs.c) && raw_const(b, rs.c) == 0 {
                                (rs.c, rs.b)
                            } else {
                                (VNONE, VNONE)
                            };
                            if z_arm != VNONE && inc_arm != VNONE && (inc_arm & (VPARAM | VFLAG)) == 0 {
                                let rt = b.insts[inc_arm as usize];
                                let r_inc = (rt.op == O_ADD || rt.op == O_ADDO) && (rt.a == step && is_const(b, rt.b) && raw_const(
                                    b,
                                    rt.b,
                                ) == 1 || rt.b == step && is_const(b, rt.a) && raw_const(b, rt.a) == 1);
                                if r_inc && t128 - 1 <= max_u128 && r0_max <= max_u128 - (t128 - 1) {
                                    if let Some(tr) = tri_opt {
                                        if let Some(s0) = t128.checked_mul(&r0_max) {
                                            if let Some(tot) = s0.checked_add(&tr) {
                                                if tot <= room {
                                                    max_sum = tot;
                                                    bound_ok = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if !bound_ok {
                    let s_ub = Self::value_ubound(b, p, step, 4);
                    if s_ub < max_v {
                        let c: u128 = s_ub;
                        if c == 0 || t128 <= room / c {
                            max_sum = t128 * c;
                            bound_ok = true;
                        }
                    }
                }
                if bound_ok && max_sum <= room {
                    safe = true;
                    new_flags = ARITH_NUW;
                }
            } else {
                let acc_min: i128 = smin(acc_bits);
                let acc_max: i128 = smax(acc_bits);
                let (a0_lo, a0_hi): (i128, i128) = if is_const(b, init_v) {
                    let v: i128 = sign_extend(raw_const(b, init_v), acc_bits);
                    (v, v)
                } else {
                    let ub = Self::value_ubound(b, p, init_v, 4);
                    if ub <= smax(acc_bits) as u64 {
                        (0i128, u64_to_i128(ub))
                    } else {
                        continue;
                    }
                };
                let mut bound_ok = false;
                let mut min_delta: i128 = 0;
                let mut max_delta: i128 = 0;
                let mut iv_as_signed = false;
                if step == iv {
                    iv_as_signed = iv_signed || iv_last_s <= acc_max;
                } else if (step & (VPARAM | VFLAG)) == 0 {
                    let st = b.insts[step as usize];
                    if st.op == O_SEXT && st.a == iv {
                        let iv_smax: i128 = smax(iv_bits);
                        iv_as_signed = iv_signed || iv_last_s <= iv_smax;
                    } else if st.op == O_ZEXT && st.a == iv {
                        iv_as_signed = (!iv_signed || j0_s >= 0) && iv_last_s <= acc_max;
                    }
                }
                if is_const(b, step) {
                    let c: i128 = sign_extend(raw_const(b, step), acc_bits);
                    if t128 <= i128_max_u() {
                        if let Some(tot) = (t128 as i128).checked_mul(&c) {
                            min_delta = if tot < 0 {
                                tot
                            } else {
                                0
                            };
                            max_delta = if tot > 0 {
                                tot
                            } else {
                                0
                            };
                            bound_ok = true;
                        }
                    }
                } else if iv_as_signed {
                    let d = u64_to_i128(iv_step);
                    if let Some(tot) = lin_sum_i128(t128, j0_s, d) {
                        if j0_s >= 0 {
                            min_delta = 0;
                            max_delta = tot;
                            bound_ok = true;
                        } else if iv_last_s <= 0 {
                            min_delta = tot;
                            max_delta = 0;
                            bound_ok = true;
                        } else {
                            let m_neg = ((0i128 - j0_s) / d + 1) as u128;
                            if m_neg <= t128 {
                                if let Some(neg_sum) = lin_sum_i128(m_neg, j0_s, d) {
                                    min_delta = neg_sum;
                                    max_delta = if tot > 0 {
                                        tot
                                    } else {
                                        0
                                    };
                                    bound_ok = true;
                                }
                            }
                        }
                    }
                } else if (step & (VPARAM | VFLAG)) == 0 && b.insts[step as usize].op == O_UREM && b.insts[step as usize].a == iv && (!iv_signed || j0_s >= 0) && iv_last_s <= acc_max {
                    if let Some(tot) = lin_sum_i128(t128, j0_s, u64_to_i128(iv_step)) {
                        min_delta = 0;
                        max_delta = tot;
                        bound_ok = true;
                    }
                }
                if !bound_ok {
                    let s_ub = Self::value_ubound(b, p, step, 4);
                    if s_ub <= smax(acc_bits) as u64 && t128 <= i128_max_u() {
                        let c_s = u64_to_i128(s_ub);
                        if let Some(tot) = (t128 as i128).checked_mul(&c_s) {
                            min_delta = 0;
                            max_delta = tot;
                            bound_ok = true;
                        }
                    }
                }
                if bound_ok {
                    if nt.op == O_SUBO {
                        if let Some(nlo) = max_delta.checked_neg() {
                            if let Some(nhi) = min_delta.checked_neg() {
                                min_delta = nlo;
                                max_delta = nhi;
                            } else {
                                bound_ok = false;
                            }
                        } else {
                            bound_ok = false;
                        }
                    }
                }
                if bound_ok {
                    if let Some(lo_sum) = a0_lo.checked_add(&min_delta) {
                        if let Some(hi_sum) = a0_hi.checked_add(&max_delta) {
                            if lo_sum >= acc_min && hi_sum <= acc_max {
                                safe = true;
                                new_flags = ARITH_NSW;
                                if nt.op == O_ADDO && a0_lo >= 0 && min_delta >= 0 {
                                    new_flags |= ARITH_NUW;
                                }
                            }
                        }
                    }
                }
            }
            if !safe {
                continue;
            }
            let flag = VFLAG | nx;
            let mut flag_ok = true;
            let mut br_insts = Vector::<u32>::new();
            for bk_i in 0..b.blocks.len() {
                let bk = b.blocks[bk_i];
                for ii in bk.start..bk.start + bk.len {
                    let t = b.insts[ii as usize];
                    let f = op_form(t.op);
                    if t.op == O_BR && t.a == flag {
                        br_insts.push(ii);
                        continue;
                    }
                    if lv::operand_a(f) && t.a == flag || lv::operand_b(f) && t.b == flag || lv::operand_c(f) && t.c == flag {
                        flag_ok = false;
                        break;
                    }
                    if f == F_CALL || f == F_CALLIND {
                        for ai in 0..t.aux as u32 {
                            if b.pool[(t.c + ai) as usize] == flag {
                                flag_ok = false;
                                break;
                            }
                        }
                    } else if f == F_VOP || f == F_ASM {
                        for ai in 0..t.b {
                            if b.pool[(t.a + ai) as usize] == flag {
                                flag_ok = false;
                                break;
                            }
                        }
                    }
                    if !flag_ok {
                        break;
                    }
                    if f == F_JMP || f == F_BR || f == F_SWITCH {
                        self.edges.truncate(0);
                        b.succ_edges(t, &mut self.edges);
                        for ei in 0..self.edges.len() {
                            for ai in 0..b.edge_nargs(self.edges[ei]) {
                                if b.edge_arg(self.edges[ei], ai) == flag {
                                    flag_ok = false;
                                    break;
                                }
                            }
                            if !flag_ok {
                                break;
                            }
                        }
                    }
                    if !flag_ok {
                        break;
                    }
                }
                if !flag_ok {
                    break;
                }
            }
            if !flag_ok {
                continue;
            }
            let new_op = ast::pick(nt.op == O_ADDO, O_ADD, O_SUB);
            b.insts[nx as usize] = Inst { op: new_op, ty: ty, aux: new_flags, a: nt.a, b: nt.b, c: 0 };
            for bi in 0..br_insts.len() {
                let ii = br_insts[bi];
                let false_e = b.insts[ii as usize].c;
                b.insts[ii as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: false_e, b: VNONE, c: VNONE };
            }
            changed = true;
        }
        return changed;
    }

    // Derives a sound unsigned upper bound for scalar integer `v` in loop preheader `p` up to
    // recursion `depth`. Combines entry param/view/field ranges, `O_ASSUME` guards in block 0 and
    // `p`, and recursive bitwise/division/shift/extension bounds; returns `u64::MAX` if unbounded.
    pub(module) const fn value_ubound(b: &Body, p: u32, v: Value, depth: u32) u64 {
        if depth == 0 || v == VNONE || (v & VFLAG) != 0 {
            return u64::MAX;
        }
        let ty = b.type_of(v);
        if !is_int(ty) || ty == T_I128 || is_vec(ty) {
            return u64::MAX;
        }
        let bits = type_bits(ty, 8);
        let max_v = mask_of(bits);
        let mut best = u64::MAX;
        let pk = entry_param_idx(b, v);
        if pk != NONE {
            if pk < 64 && (b.bools >> pk as u64 & 1) != 0 {
                best = best.min(1);
            }
            let mut k: usize = 0;
            while k + 2 < b.ranges.len() {
                let hdr = b.ranges[k];
                if hdr >> 1 == pk as u64 {
                    if (hdr & 1) == 0 {
                        best = best.min(b.ranges[k + 2] & max_v);
                    } else if b.ranges[k + 1] as i64 >= 0 {
                        best = best.min(b.ranges[k + 2] & max_v);
                    }
                }
                k += 3;
            }
        }
        if pk == NONE {
            if b.refs.len() != 0 {
                let vu = view_len_ubound(b, v);
                if vu != u64::MAX {
                    best = best.min(vu & max_v);
                }
            }
            if b.field_ranges.len() != 0 {
                let (ef, fk, foff, fmty) = entry_field_of(b, v);
                if ef && fmty == ty {
                    let mut k: usize = 0;
                    while k + 2 < b.field_ranges.len() {
                        let head = b.field_ranges[k];
                        if (head >> 40) as u32 == fk && (head >> 8 & 0xFFFFFFFF) as u32 == foff && (head >> 1 & 0x7F) as u8 == fmty {
                            if (head & 1) == 0 {
                                best = best.min(b.field_ranges[k + 2] & max_v);
                            } else if b.field_ranges[k + 1] as i64 >= 0 {
                                best = best.min(b.field_ranges[k + 2] & max_v);
                            }
                        }
                        k += 3;
                    }
                }
            }
        }
        for pass in 0..2u32 {
            let blk = if pass == 0 {
                0u32
            } else if p != NONE && p != 0 && p as usize < b.blocks.len() {
                p
            } else {
                continue;
            };
            if blk as usize >= b.blocks.len() {
                continue;
            }
            let bk = b.blocks[blk as usize];
            for ii in bk.start..bk.start + bk.len {
                let at = b.insts[ii as usize];
                if at.op != O_ASSUME || at.aux != AK_COND || at.a == VNONE || (at.a & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let cmp = b.insts[at.a as usize];
                if cmp.op != O_ICMP {
                    continue;
                }
                if cmp.a == v && is_const(b, cmp.b) {
                    let c = raw_const(b, cmp.b) & max_v;
                    if cmp.aux == C_ULE || cmp.aux == C_EQ {
                        best = best.min(c);
                    } else if cmp.aux == C_ULT && c > 0 {
                        best = best.min(c - 1);
                    } else if (cmp.aux == C_SLE || cmp.aux == C_SLT) && sign_extend(c, bits) >= 0 && assumed_ge_zero(
                        b,
                        p,
                        v,
                    ) {
                        let sc = sign_extend(c, bits) as u64;
                        if cmp.aux == C_SLE {
                            best = best.min(sc);
                        } else if sc > 0 {
                            best = best.min(sc - 1);
                        }
                    }
                } else if cmp.b == v && is_const(b, cmp.a) {
                    let c = raw_const(b, cmp.a) & max_v;
                    if cmp.aux == C_UGE || cmp.aux == C_EQ {
                        best = best.min(c);
                    } else if cmp.aux == C_UGT && c > 0 {
                        best = best.min(c - 1);
                    } else if (cmp.aux == C_SGE || cmp.aux == C_SGT) && sign_extend(c, bits) >= 0 && assumed_ge_zero(
                        b,
                        p,
                        v,
                    ) {
                        let sc = sign_extend(c, bits) as u64;
                        if cmp.aux == C_SGE {
                            best = best.min(sc);
                        } else if sc > 0 {
                            best = best.min(sc - 1);
                        }
                    }
                }
            }
        }
        if (v & VPARAM) != 0 {
            return best;
        }
        let t = b.insts[v as usize];
        if t.op == O_ICONST {
            return best.min(raw_const(b, v) & max_v);
        }
        if t.op == O_ZEXT {
            let st = b.type_of(t.a);
            if is_int(st) && !is_vec(st) {
                let zm = mask_of(type_bits(st, 8));
                let inner = Self::value_ubound(b, p, t.a, depth - 1);
                return best.min(zm.min(inner));
            }
            return best;
        }
        if t.op == O_AND {
            if is_const(b, t.a) {
                return best.min(raw_const(b, t.a) & max_v);
            }
            if is_const(b, t.b) {
                return best.min(raw_const(b, t.b) & max_v);
            }
            return best;
        }
        if t.op == O_UREM && is_const(b, t.b) {
            let c = raw_const(b, t.b) & max_v;
            if c > 0 {
                return best.min(c - 1);
            }
            return best;
        }
        if t.op == O_LSHR && is_const(b, t.b) {
            let sh = raw_const(b, t.b);
            if sh < bits as u64 {
                return best.min(max_v >> sh);
            }
            return best;
        }
        if t.op == O_SELECT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 {
            let c = b.insts[t.a as usize];
            if c.op == O_ICMP && bits >= 2 {
                let half = 1u64 << (bits - 1) as u64;
                let (d_val, neg_true) = if is_const(b, c.b) && raw_const(b, c.b) == 0 && (c.aux == C_SLT || c.aux == C_SLE) {
                    (c.a, true)
                } else if is_const(b, c.b) && raw_const(b, c.b) == 0 && (c.aux == C_SGT || c.aux == C_SGE) {
                    (c.a, false)
                } else if is_const(b, c.a) && raw_const(b, c.a) == 0 && (c.aux == C_SGT || c.aux == C_SGE) {
                    (c.b, true)
                } else if is_const(b, c.a) && raw_const(b, c.a) == 0 && (c.aux == C_SLT || c.aux == C_SLE) {
                    (c.b, false)
                } else {
                    (VNONE, false)
                };
                if d_val != VNONE && (d_val & (VPARAM | VFLAG)) == 0 && b.insts[d_val as usize].op == O_SUB {
                    let pos_arm = ast::pick(neg_true, t.c, t.b);
                    let neg_arm = ast::pick(neg_true, t.b, t.c);
                    if pos_arm == d_val && neg_arm != VNONE && (neg_arm & (VPARAM | VFLAG)) == 0 {
                        let nt = b.insts[neg_arm as usize];
                        let is_neg = nt.op == O_NEG && nt.a == d_val || nt.op == O_SUB && nt.b == d_val && is_const(
                            b,
                            nt.a,
                        ) && raw_const(b, nt.a) == 0;
                        if is_neg {
                            let dt = b.insts[d_val as usize];
                            let ma = Self::value_ubound(b, p, dt.a, depth - 1);
                            let mb = Self::value_ubound(b, p, dt.b, depth - 1);
                            if ma < half && mb < half {
                                return best.min(ma.max(mb));
                            }
                        }
                    }
                }
                if (c.aux == C_UGT || c.aux == C_UGE || c.aux == C_ULT || c.aux == C_ULE) && t.b != VNONE && t.c != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && (t.c & (VPARAM | VFLAG)) == 0 {
                    let gt = c.aux == C_UGT || c.aux == C_UGE;
                    let ab = b.insts[ast::pick(gt, t.b, t.c) as usize];
                    let ba = b.insts[ast::pick(gt, t.c, t.b) as usize];
                    if ab.op == O_SUB && ba.op == O_SUB && ab.a == c.a && ab.b == c.b && ba.a == c.b && ba.b == c.a {
                        let ma = Self::value_ubound(b, p, c.a, depth - 1);
                        let mb = Self::value_ubound(b, p, c.b, depth - 1);
                        if ma != u64::MAX && mb != u64::MAX {
                            return best.min(ma.max(mb));
                        }
                    }
                }
            }
            let ub_b = Self::value_ubound(b, p, t.b, depth - 1);
            let ub_c = Self::value_ubound(b, p, t.c, depth - 1);
            if ub_b != u64::MAX && ub_c != u64::MAX {
                return best.min(ub_b.max(ub_c));
            }
        }
        return best;
    }

    pub(module) const fn value_lbound(b: &Body, p: u32, v: Value) u64 {
        if v == VNONE || (v & VFLAG) != 0 {
            return 0;
        }
        let ty = b.type_of(v);
        if !is_int(ty) || ty == T_I128 || is_vec(ty) {
            return 0;
        }
        let max_v = mask_of(type_bits(ty, 8));
        if is_const(b, v) {
            return raw_const(b, v) & max_v;
        }
        let mut best: u64 = 0;
        let pk = entry_param_idx(b, v);
        if pk != NONE {
            let mut k: usize = 0;
            while k + 2 < b.ranges.len() {
                let hdr = b.ranges[k];
                if hdr >> 1 == pk as u64 {
                    if (hdr & 1) == 0 {
                        best = best.max(b.ranges[k + 1] & max_v);
                    } else if b.ranges[k + 1] as i64 >= 0 {
                        best = best.max(b.ranges[k + 1] & max_v);
                    }
                }
                k += 3;
            }
        } else if b.field_ranges.len() != 0 {
            let (ef, fk, foff, fmty) = entry_field_of(b, v);
            if ef && fmty == ty {
                let mut k: usize = 0;
                while k + 2 < b.field_ranges.len() {
                    let head = b.field_ranges[k];
                    if (head >> 40) as u32 == fk && (head >> 8 & 0xFFFFFFFF) as u32 == foff && (head >> 1 & 0x7F) as u8 == fmty {
                        if (head & 1) == 0 {
                            best = best.max(b.field_ranges[k + 1] & max_v);
                        } else if b.field_ranges[k + 1] as i64 >= 0 {
                            best = best.max(b.field_ranges[k + 1] & max_v);
                        }
                    }
                    k += 3;
                }
            }
        }
        for pass in 0..2u32 {
            let blk = if pass == 0 {
                0u32
            } else if p != NONE && p != 0 && p as usize < b.blocks.len() {
                p
            } else {
                continue;
            };
            if blk as usize >= b.blocks.len() {
                continue;
            }
            let bk = b.blocks[blk as usize];
            for ii in bk.start..bk.start + bk.len {
                let at = b.insts[ii as usize];
                if at.op != O_ASSUME || at.aux != AK_COND || at.a == VNONE || (at.a & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let cmp = b.insts[at.a as usize];
                if cmp.op != O_ICMP {
                    continue;
                }
                if cmp.a == v && is_const(b, cmp.b) {
                    let c = raw_const(b, cmp.b) & max_v;
                    if cmp.aux == C_UGE || cmp.aux == C_EQ {
                        best = best.max(c);
                    } else if cmp.aux == C_UGT && c < max_v {
                        best = best.max(c + 1);
                    }
                } else if cmp.b == v && is_const(b, cmp.a) {
                    let c = raw_const(b, cmp.a) & max_v;
                    if cmp.aux == C_ULE || cmp.aux == C_EQ {
                        best = best.max(c);
                    } else if cmp.aux == C_ULT && c < max_v {
                        best = best.max(c + 1);
                    }
                }
            }
        }
        return best;
    }

    const fn find_counted_iv(
        self: &Self,
        b: &Body,
        h: u32,
        u: u32,
        is_top: bool,
        entry_ed: u32,
        back_ed: u32,
        back_is_b: bool,
    ) (Value, u8, u64, Value) {
        let none = (VNONE, T_NONE, 0u64, VNONE);
        let hb = b.blocks[h as usize];
        let cmp_blk = ast::pick(is_top, h, u);
        let tcmp = term(b, cmp_blk);
        if (tcmp.a & (VPARAM | VFLAG)) != 0 || tcmp.a == VNONE || b.insts[tcmp.a as usize].op != O_ICMP {
            return none;
        }
        let cmp = b.insts[tcmp.a as usize];
        let cc = if back_is_b {
            cmp.aux
        } else {
            opposite(cmp.aux)
        };
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            let ty = b.params[(hb.param_start + q) as usize];
            if ty != T_I32 && ty != T_I64 {
                continue;
            }
            let nx = b.edge_arg(back_ed, q);
            if nx == VNONE || (nx & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let nt = b.insts[nx as usize];
            let is_inc = (nt.op == O_ADD || nt.op == O_ADDO) && (nt.a == pv && is_const(b, nt.b) && raw_const(b, nt.b) == 1 || nt.b == pv && is_const(
                b,
                nt.a,
            ) && raw_const(b, nt.a) == 1);
            let ji = b.edge_arg(entry_ed, q);
            if !is_inc || ji == VNONE || !is_const(b, ji) {
                continue;
            }
            let start = raw_const(b, ji) & mask_of(type_bits(ty, 8));
            let cmp_lhs = ast::pick(is_top, pv, nx);
            let ne_ok = is_top && start == 0;
            let mut bound = VNONE;
            if cmp.a == cmp_lhs && (cc == C_ULT || ne_ok && cc == C_NE) {
                bound = cmp.b;
            } else if cmp.b == cmp_lhs && (cc == C_UGT || ne_ok && cc == C_NE) {
                bound = cmp.a;
            }
            if bound != VNONE && !self.defined_in(bound) && b.type_of(bound) == ty {
                return (pv, ty, start, bound);
            }
        }
        return none;
    }

    fn addo_flag_brs(self: &mut Self, b: &Body, nx: u32, out_blks: &mut Vector<u32>) bool {
        let flag = VFLAG | nx;
        let before = out_blks.len();
        for bk_i in 0..b.blocks.len() {
            let bk = b.blocks[bk_i];
            for ii in bk.start..bk.start + bk.len {
                let t = b.insts[ii as usize];
                let f = op_form(t.op);
                if t.op == O_BR && t.a == flag {
                    let tb = b.edge_target(t.b);
                    let tc = b.edge_target(t.c);
                    if !self.inl[bk_i] || !self.cold_trap_ok(b, tb) || !self.inl[tc as usize] {
                        return false;
                    }
                    out_blks.push(bk_i as u32);
                    continue;
                }
                if lv::operand_a(f) && t.a == flag || lv::operand_b(f) && t.b == flag || lv::operand_c(f) && t.c == flag {
                    return false;
                }
                if f == F_CALL || f == F_CALLIND {
                    for ai in 0..t.aux as u32 {
                        if b.pool[(t.c + ai) as usize] == flag {
                            return false;
                        }
                    }
                } else if f == F_VOP || f == F_ASM {
                    for ai in 0..t.b {
                        if b.pool[(t.a + ai) as usize] == flag {
                            return false;
                        }
                    }
                }
                if f == F_JMP || f == F_BR || f == F_SWITCH {
                    self.edges.truncate(0);
                    b.succ_edges(t, &mut self.edges);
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
        return out_blks.len() > before;
    }

    pub(module) fn version_bounded_addo(
        self: &mut Self,
        b: &mut Body,
        h: u32,
        p: u32,
        u: u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        let (ok, is_top, entry_ed, back_ed, back_is_b, _) = self.linear_trap_chain(b, h, p, u, false);
        if !ok {
            return false;
        }
        let (iv, iv_ty, j0, bound) = self.find_counted_iv(b, h, u, is_top, entry_ed, back_ed, back_is_b);
        if iv == VNONE {
            return false;
        }
        let hb = b.blocks[h as usize];
        let iv_max = mask_of(type_bits(iv_ty, 8));
        let mut limit = iv_max;
        let mut br_blks = Vector::<u32>::new();
        let mut addo_nxs = Vector::<u32>::new();
        for q in 0..hb.param_len as u32 {
            let acc = VPARAM | hb.param_start + q;
            let ty = b.params[(hb.param_start + q) as usize];
            if ty != T_I32 && ty != T_I64 {
                continue;
            }
            let init_v = b.edge_arg(entry_ed, q);
            let nx = b.edge_arg(back_ed, q);
            if !is_const(b, init_v) || nx == VNONE || (nx & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let nt = b.insts[nx as usize];
            if nt.op != O_ADDO || nt.ty != ty || (nt.aux & OV_SIGNED) != 0 || nt.a != acc && nt.b != acc {
                continue;
            }
            let step = ast::pick(nt.a == acc, nt.b, nt.a);
            let m = Self::value_ubound(b, NONE, step, 4);
            if m == 0 || m > 65535 {
                continue;
            }
            let max_v = mask_of(type_bits(ty, 8));
            let acc0 = raw_const(b, init_v) & max_v;
            let max_trips = (max_v - acc0) / m;
            if max_trips < 64 {
                continue;
            }
            let prev_len = br_blks.len();
            if !self.addo_flag_brs(b, nx, &mut br_blks) {
                br_blks.truncate(prev_len);
                continue;
            }
            let safe_n = if max_trips >= iv_max - j0 {
                iv_max
            } else {
                j0 + max_trips
            };
            limit = limit.min(safe_n);
            addo_nxs.push(nx);
        }
        if addo_nxs.len() == 0 || !self.close(b, h, dpre, dpost) {
            return false;
        }
        self.fixes.truncate(0);
        self.fside.truncate(0);
        for k in 0..br_blks.len() {
            self.fixes.push(br_blks[k]);
            self.fside.push(1u8);
        }
        self.hn.truncate(0);
        self.hn.push(bound);
        self.gx.truncate(0);
        self.gy.truncate(0);
        self.gsh.truncate(0);
        self.goff.truncate(0);
        self.gred.truncate(0);
        self.gbase.truncate(0);
        self.gsub.truncate(0);
        self.gsubv.truncate(0);
        self.gmul.truncate(0);
        self.ginv.truncate(0);
        self.ginh.truncate(0);
        self.cap_len.truncate(0);
        self.cap_v.truncate(0);
        self.cap_k.truncate(0);
        self.cap_x.truncate(0);
        self.gx.push(bound);
        self.gy.push(VNONE);
        self.gsh.push(0);
        self.goff.push(~limit);
        self.gred.push(0);
        self.gbase.push(VNONE);
        self.gsub.push(0);
        self.gsubv.push(VNONE);
        self.gmul.push(VNONE);
        self.grot = NONE;
        self.gq = NONE;
        self.grev = false;
        self.gclip = false;
        self.asink = false;
        self.wq = NONE;
        self.gcond = C_ULE;
        self.version(b, h, p, VNONE);
        for k in 0..addo_nxs.len() {
            let nc = self.imap[addo_nxs[k] as usize];
            let tc = b.insts[nc as usize];
            b.insts[nc as usize] = Inst { op: O_ADD, ty: tc.ty, aux: ARITH_NUW, a: tc.a, b: tc.b, c: 0 };
        }
        return true;
    }

    // Versions a square-bounded loop (`d*d < n` or `d*d <= n`, stepping `d' = d + 1`, `sq' = d' * d'`)
    // on `n <= half_max^2` (or `half_max^2 - 1` for `<=`) so the fast loop drops both `addo.u` and
    // `mulo.u` overflow checks while the slow fallback preserves exact trap semantics near `uN::MAX`.
    pub(module) fn version_square_bound(
        self: &mut Self,
        b: &mut Body,
        h: u32,
        p: u32,
        u: u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        if p == NONE || self.lblocks.len() == 0 || self.lblocks.len() > 16 {
            return false;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let entry_ed = tp.a;
        let tu = term(b, u);
        let back_ed = if tu.op == O_JMP && b.edge_target(tu.a) == h {
            tu.a
        } else if tu.op == O_BR && b.edge_target(tu.b) == h && b.edge_target(tu.c) != h {
            tu.b
        } else if tu.op == O_BR && b.edge_target(tu.c) == h && b.edge_target(tu.b) != h {
            tu.c
        } else {
            NONE
        };
        if back_ed == NONE {
            return false;
        }
        let th = term(b, h);
        if th.op != O_BR || th.a == VNONE {
            return false;
        }
        let hb = b.blocks[h as usize];
        // Shape A (pre-rotation): `h` checks `sq, ov = mulo.u(d, d); br ov, panic, cmp_blk` and
        // `cmp_blk` branches on `sq < n` / `sq <= n`.
        // Shape B (rotated): `h` branches directly on `sq_param < n` / `<= n` with `sq_next = mulo.u(d', d')`.
        let mut cmp_v = VNONE;
        let mut stay_is_b = false;
        let mut sq_nx: u32 = NONE;
        let mut d_nx: u32 = NONE;
        let mut d_v = VNONE;
        let mut sq_v = VNONE;
        let mut q_sq = NONE;
        let mut pre_rot = false;
        if (th.a & VFLAG) != 0 {
            let mi = th.a & ~VFLAG;
            let tb = b.edge_target(th.b);
            let tc = b.edge_target(th.c);
            if !self.cold_trap_ok(b, tb) || !self.inl[tc as usize] || tc == h || b.blocks[tc as usize].param_len != 0 {
                return false;
            }
            let mt = b.insts[mi as usize];
            if mt.op != O_MULO || (mt.aux & OV_SIGNED) != 0 || mt.a != mt.b || (mt.a & VPARAM) == 0 {
                return false;
            }
            let tcmp = term(b, tc);
            if tcmp.op != O_BR || tcmp.a == VNONE || (tcmp.a & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let cb_t = b.edge_target(tcmp.b);
            let cc_t = b.edge_target(tcmp.c);
            let in_b = self.inl[cb_t as usize] && !self.inl[cc_t as usize];
            let in_c = self.inl[cc_t as usize] && !self.inl[cb_t as usize];
            if !in_b && !in_c {
                return false;
            }
            pre_rot = true;
            sq_nx = mi;
            sq_v = mi;
            d_v = mt.a;
            cmp_v = tcmp.a;
            stay_is_b = in_b;
        } else if (th.a & VPARAM) == 0 {
            let tb = b.edge_target(th.b);
            let tc = b.edge_target(th.c);
            let in_b = self.inl[tb as usize] && !self.inl[tc as usize];
            let in_c = self.inl[tc as usize] && !self.inl[tb as usize];
            if !in_b && !in_c {
                return false;
            }
            cmp_v = th.a;
            stay_is_b = in_b;
        } else {
            return false;
        }
        let cmp = b.insts[cmp_v as usize];
        if cmp.op != O_ICMP {
            return false;
        }
        let cc = if stay_is_b {
            cmp.aux
        } else {
            opposite(cmp.aux)
        };
        let (cmp_sq, bound_v, is_ule) = if cc == C_ULT {
            (cmp.a, cmp.b, false)
        } else if cc == C_ULE {
            (cmp.a, cmp.b, true)
        } else if cc == C_UGT {
            (cmp.b, cmp.a, false)
        } else if cc == C_UGE {
            (cmp.b, cmp.a, true)
        } else {
            (VNONE, VNONE, false)
        };
        if cmp_sq == VNONE || self.defined_in(bound_v) {
            return false;
        }
        let mut ty: u8 = T_NONE;
        if pre_rot {
            if cmp_sq != sq_v {
                return false;
            }
            let q_d = param_in_block(hb, d_v);
            if q_d == NONE {
                return false;
            }
            ty = b.params[(hb.param_start + q_d) as usize];
            if ty != T_I32 && ty != T_I64 || b.type_of(bound_v) != ty || b.insts[sq_nx as usize].ty != ty {
                return false;
            }
            let dn = b.edge_arg(back_ed, q_d);
            if dn == VNONE || (dn & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            d_nx = dn;
        } else {
            if (cmp_sq & VPARAM) == 0 {
                return false;
            }
            sq_v = cmp_sq;
            q_sq = param_in_block(hb, sq_v);
            if q_sq == NONE {
                return false;
            }
            ty = b.params[(hb.param_start + q_sq) as usize];
            if ty != T_I32 && ty != T_I64 || b.type_of(bound_v) != ty {
                return false;
            }
            let sn = b.edge_arg(back_ed, q_sq);
            if sn == VNONE || (sn & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let sq_t = b.insts[sn as usize];
            if sq_t.op != O_MULO || sq_t.ty != ty || (sq_t.aux & OV_SIGNED) != 0 || sq_t.a != sq_t.b {
                return false;
            }
            sq_nx = sn;
            if sq_t.a == VNONE || (sq_t.a & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            d_nx = sq_t.a;
        }
        let dt = b.insts[d_nx as usize];
        let d_is_addo = dt.op == O_ADDO && (dt.aux & OV_SIGNED) == 0;
        if !d_is_addo && dt.op != O_ADD || dt.ty != ty {
            return false;
        }
        let d_step_base = if is_const(b, dt.b) && (raw_const(b, dt.b) & mask_of(type_bits(ty, 8))) == 1 {
            dt.a
        } else if is_const(b, dt.a) && (raw_const(b, dt.a) & mask_of(type_bits(ty, 8))) == 1 {
            dt.b
        } else {
            VNONE
        };
        if pre_rot {
            if d_step_base != d_v {
                return false;
            }
        } else {
            d_v = d_step_base;
        }
        if d_v == VNONE || (d_v & VPARAM) == 0 {
            return false;
        }
        let q_d = param_in_block(hb, d_v);
        if q_d == NONE || b.params[(hb.param_start + q_d) as usize] != ty || b.edge_arg(back_ed, q_d) != d_nx {
            return false;
        }
        let d_init_v = b.edge_arg(entry_ed, q_d);
        if !is_const(b, d_init_v) {
            return false;
        }
        let half_max: u64 = if ty == T_I64 {
            0xFFFFFFFFu64
        } else {
            0xFFFFu64
        };
        let d0 = raw_const(b, d_init_v) & mask_of(type_bits(ty, 8));
        if d0 == 0 || d0 > half_max {
            return false;
        }
        if !pre_rot {
            let sq_init_v = b.edge_arg(entry_ed, q_sq);
            if !is_const(b, sq_init_v) {
                return false;
            }
            let sq0 = raw_const(b, sq_init_v) & mask_of(type_bits(ty, 8));
            if d0 * d0 != sq0 {
                return false;
            }
        }
        let mut br_blks = Vector::<u32>::new();
        if !self.addo_flag_brs(b, sq_nx, &mut br_blks) {
            return false;
        }
        if d_is_addo && !self.addo_flag_brs(b, d_nx, &mut br_blks) {
            return false;
        }
        if !self.close(b, h, dpre, dpost) {
            return false;
        }
        let limit = half_max * half_max - is_ule as u64;
        self.fixes.truncate(0);
        self.fside.truncate(0);
        for k in 0..br_blks.len() {
            self.fixes.push(br_blks[k]);
            self.fside.push(1u8);
        }
        self.hn.truncate(0);
        self.hn.push(bound_v);
        self.gx.truncate(0);
        self.gy.truncate(0);
        self.gsh.truncate(0);
        self.goff.truncate(0);
        self.gred.truncate(0);
        self.gbase.truncate(0);
        self.gsub.truncate(0);
        self.gsubv.truncate(0);
        self.gmul.truncate(0);
        self.ginv.truncate(0);
        self.ginh.truncate(0);
        self.cap_len.truncate(0);
        self.cap_v.truncate(0);
        self.cap_k.truncate(0);
        self.cap_x.truncate(0);
        self.gx.push(bound_v);
        self.gy.push(VNONE);
        self.gsh.push(0);
        self.goff.push(~limit);
        self.gred.push(0);
        self.gbase.push(VNONE);
        self.gsub.push(0);
        self.gsubv.push(VNONE);
        self.gmul.push(VNONE);
        self.grot = NONE;
        self.gq = NONE;
        self.grev = false;
        self.gclip = false;
        self.asink = false;
        self.wq = NONE;
        self.gcond = C_ULE;
        self.version(b, h, p, VNONE);
        let sq_c = self.imap[sq_nx as usize];
        let sq_ct = b.insts[sq_c as usize];
        b.insts[sq_c as usize] = Inst { op: O_MUL, ty: sq_ct.ty, aux: ARITH_NUW, a: sq_ct.a, b: sq_ct.b, c: 0 };
        if d_is_addo {
            let d_c = self.imap[d_nx as usize];
            let d_ct = b.insts[d_c as usize];
            b.insts[d_c as usize] = Inst { op: O_ADD, ty: d_ct.ty, aux: ARITH_NUW, a: d_ct.a, b: d_ct.b, c: 0 };
        }
        return true;
    }

    // Versions a pure loop with a single checked `u32` `O_ADDO` accumulator into a fast `u64`
    // unchecked-sum clone (guarded by `trips <= u32::MAX`) that checks `sum <= u32::MAX` once at
    // exit and falls back to the original checked loop on overflow so exact trap semantics are preserved.
    pub(module) fn widen_checked_sum(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, dpre: []u32, dpost: []u32) bool {
        let (ok, is_top, entry_ed, back_ed, back_is_b, _) = self.linear_trap_chain(b, h, p, u, false);
        if !ok {
            return false;
        }
        let (iv, iv_ty, j0, bound) = self.find_counted_iv(b, h, u, is_top, entry_ed, back_ed, back_is_b);
        if iv == VNONE || iv_ty == T_I64 && j0 > 0xFFFF_FFFF_0000_0000u64 {
            return false;
        }
        let hb = b.blocks[h as usize];
        let mut acc_q = NONE;
        let mut acc_v = VNONE;
        let mut acc_nx = VNONE;
        let mut step_v = VNONE;
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            if b.params[(hb.param_start + q) as usize] != T_I32 {
                continue;
            }
            let nx = b.edge_arg(back_ed, q);
            if nx == VNONE || (nx & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let nt = b.insts[nx as usize];
            if nt.op != O_ADDO || nt.ty != T_I32 || (nt.aux & OV_SIGNED) != 0 || nt.a != pv && nt.b != pv {
                continue;
            }
            let st = ast::pick(nt.a == pv, nt.b, nt.a);
            if st == pv || acc_q != NONE {
                return false;
            }
            acc_q = q;
            acc_v = pv;
            acc_nx = nx;
            step_v = st;
        }
        if acc_q == NONE {
            return false;
        }
        let mut br_blks = Vector::<u32>::new();
        if !self.addo_flag_brs(b, acc_nx, &mut br_blks) || br_blks.len() != 1 {
            return false;
        }
        let trap_blk = br_blks[0];
        let cmp_blk = ast::pick(is_top, h, u);
        for x in 0..self.lblocks.len() {
            let k = self.lblocks[x];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if i != acc_nx && !(cf_pure(b, t) || t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0) {
                    return false;
                }
                if i != acc_nx {
                    self.outside_uses(b, t);
                    for ui in 0..self.uses.len() {
                        if self.uses[ui] == acc_v || self.uses[ui] == acc_nx {
                            return false;
                        }
                    }
                }
            }
            let tk = term(b, k);
            if k != cmp_blk && k != trap_blk && tk.op != O_JMP {
                return false;
            }
            if k != cmp_blk && k != u {
                self.outside_uses(b, tk);
                for ui in 0..self.uses.len() {
                    if self.uses[ui] == acc_v || self.uses[ui] == acc_nx {
                        return false;
                    }
                }
            }
        }
        if !self.close(b, h, dpre, dpost) {
            return false;
        }
        let tcmp = term(b, cmp_blk);
        let exit_ed = ast::pick(back_is_b, tcmp.c, tcmp.b);
        let orig_ex_blk = b.edge_target(exit_ed);
        let ex_nargs = b.edge_nargs(exit_ed);
        let acc_exit_v = ast::pick(is_top, acc_v, acc_nx);
        let other_acc_v = ast::pick(is_top, acc_nx, acc_v);
        let mut acc_slot = NONE;
        for s in 0..ex_nargs {
            let a = b.edge_arg(exit_ed, s);
            if a == other_acc_v {
                return false;
            }
            if a == acc_exit_v {
                acc_slot = s;
            }
        }
        if acc_slot == NONE {
            return false;
        }
        // Clone loop blocks with the accumulator widened to `T_I64`, plus guard and exit-overflow check blocks.
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        fill(&mut self.bmap, b.blocks.len(), NONE);
        for x in 0..nl {
            self.bmap[self.lblocks[x as usize] as usize] = first + x;
        }
        let hc = first + self.lpos(h);
        let gb = first + nl;
        let pre_fast = gb + 1;
        let pre_slow = gb + 2;
        let ex_chk = gb + 3;
        let ok_exit = gb + 4;
        let fallback = gb + 5;
        while self.imap.len() < b.insts.len() {
            self.imap.push(NONE);
        }
        while self.pmap.len() < b.params.len() {
            self.pmap.push(NONE);
        }
        let mut ni = b.insts.len() as u32;
        let mut np = b.params.len() as u32;
        for x in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[x] as usize];
            for i in bk.start..bk.start + bk.len {
                if i == acc_nx {
                    ni += 1;
                }
                self.imap[i as usize] = ni;
                ni += 1;
            }
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                self.pmap[q as usize] = np;
                np += 1;
            }
        }
        for x in 0..self.lblocks.len() {
            let k = self.lblocks[x];
            let bk = b.blocks[k as usize];
            let start = b.insts.len() as u32;
            let ps = b.params.len() as u32;
            for q in 0..bk.param_len as u32 {
                let mut pt = b.params[(bk.param_start + q) as usize];
                if k == h && q == acc_q {
                    pt = T_I64;
                }
                b.params.push(pt);
            }
            for i in bk.start..bk.start + bk.len {
                let l = b.locs[i as usize];
                let inl_s = if b.inl.len() != 0 {
                    b.inl[i as usize]
                } else {
                    0u32
                };
                if i == acc_nx {
                    let z_idx = b.insts.len() as u32;
                    b.insts.push(Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: self.cv(step_v), b: VNONE, c: VNONE });
                    b.locs.push(l);
                    if b.inl.len() != 0 {
                        b.inl.push(inl_s);
                    }
                    b.insts.push(Inst { op: O_ADD, ty: T_I64, aux: 0, a: self.cv(acc_v), b: z_idx, c: 0 });
                    b.locs.push(l);
                    if b.inl.len() != 0 {
                        b.inl.push(inl_s);
                    }
                    continue;
                }
                let t0 = b.insts[i as usize];
                let t = if i == bk.start + bk.len - 1 && k == trap_blk {
                    let cont = self.bmap[b.edge_target(t0.c) as usize];
                    self.args.truncate(0);
                    let e = b.edge(cont, &self.args);
                    Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }
                } else if i == bk.start + bk.len - 1 && k == cmp_blk {
                    let mut nt = self.copy_inst(b, t0, h, hc);
                    self.args.truncate(0);
                    for s in 0..ex_nargs {
                        self.args.push(self.cv(b.edge_arg(exit_ed, s)));
                    }
                    let new_ex = b.edge(ex_chk, &self.args);
                    if back_is_b {
                        nt.c = new_ex;
                    } else {
                        nt.b = new_ex;
                    }
                    nt
                } else {
                    self.copy_inst(b, t0, h, hc)
                };
                b.insts.push(t);
                b.locs.push(l);
                if b.inl.len() != 0 {
                    b.inl.push(inl_s);
                }
            }
            let nlen = b.insts.len() as u32 - start;
            b.blocks.push(Block { start: start, len: nlen, param_start: ps, param_len: bk.param_len, flags: bk.flags });
            push_count(b, k);
            let nb_id = b.blocks.len() as u32 - 1;
            self.proxy.push(self.proxy[k as usize]);
            for _ in 0..nlen {
                self.owner.push(nb_id);
            }
            for _ in 0..bk.param_len {
                self.powner.push(nb_id);
            }
            self.inl.push(false);
        }
        let l0 = b.locs[hb.start as usize];
        let gb_ps = b.params.len() as u32;
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
            self.args.push(VPARAM | gb_ps + q);
        }
        let gb_start = b.insts.len() as u32;
        let gv = if iv_ty == T_I64 {
            let lim = vpush(b, iconst_of(T_I64, j0 + 0xFFFF_FFFFu64), l0);
            vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: bound, b: lim, c: 0 }, l0)
        } else {
            vpush(b, iconst_of(T_I8, 1), l0)
        };
        let e_fast = b.edge(pre_fast, &self.args);
        let e_slow = b.edge(pre_slow, &self.args);
        b.insts.push(Inst { op: O_BR, ty: T_NONE, aux: 0, a: gv, b: e_fast, c: e_slow });
        b.locs.push(l0);
        let gb_len = b.insts.len() as u32 - gb_start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + gb_len as usize);
        }
        b.blocks.push(
            Block { start: gb_start, len: gb_len, param_start: gb_ps, param_len: hb.param_len, flags: hb.flags },
        );
        push_count(b, p);
        for _ in 0..gb_len {
            self.owner.push(gb);
        }
        for _ in 0..hb.param_len {
            self.powner.push(gb);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        let pf_ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let pf_start = b.insts.len() as u32;
        let z0 = vpush(b, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: VPARAM | pf_ps + acc_q, b: VNONE, c: VNONE }, l0);
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(ast::pick(q == acc_q, z0, VPARAM | pf_ps + q));
        }
        let e_hc = b.edge(hc, &self.args);
        b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_hc, b: 0, c: 0 });
        b.locs.push(l0);
        let pf_len = b.insts.len() as u32 - pf_start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + pf_len as usize);
        }
        b.blocks.push(
            Block { start: pf_start, len: pf_len, param_start: pf_ps, param_len: hb.param_len, flags: hb.flags },
        );
        push_count(b, p);
        for _ in 0..pf_len {
            self.owner.push(pre_fast);
        }
        for _ in 0..hb.param_len {
            self.powner.push(pre_fast);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        self.jump_block(b, h, h, p);
        b.blocks.index_mut(pre_slow as usize).flags |= BLOCK_UNLIKELY | BLOCK_COLD;
        if b.counts.len() == b.blocks.len() {
            b.counts[pre_slow as usize] = 0;
        }
        let ec_ps = b.params.len() as u32;
        for s in 0..ex_nargs {
            let a = b.edge_arg(exit_ed, s);
            let pt = ast::pick(a == acc_exit_v, T_I64, b.type_of(a));
            b.params.push(pt);
        }
        let ec_start = b.insts.len() as u32;
        let max32 = vpush(b, iconst_of(T_I64, 0xFFFF_FFFFu64), l0);
        let ov = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: VPARAM | ec_ps + acc_slot, b: max32, c: 0 }, l0);
        self.args.truncate(0);
        let e_fb = b.edge(fallback, &self.args);
        let e_ok = b.edge(ok_exit, &self.args);
        b.insts.push(Inst { op: O_BR, ty: T_NONE, aux: 0, a: ov, b: e_fb, c: e_ok });
        b.locs.push(l0);
        let ec_len = b.insts.len() as u32 - ec_start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + ec_len as usize);
        }
        b.blocks.push(
            Block { start: ec_start, len: ec_len, param_start: ec_ps, param_len: ex_nargs as u16, flags: hb.flags },
        );
        push_count(b, p);
        for _ in 0..ec_len {
            self.owner.push(ex_chk);
        }
        for _ in 0..ex_nargs {
            self.powner.push(ex_chk);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        let ok_start = b.insts.len() as u32;
        let acc32 = vpush(
            b,
            Inst { op: O_TRUNC, ty: T_I32, aux: 0, a: VPARAM | ec_ps + acc_slot, b: VNONE, c: VNONE },
            l0,
        );
        self.args.truncate(0);
        for s in 0..ex_nargs {
            let a = b.edge_arg(exit_ed, s);
            self.args.push(ast::pick(a == acc_exit_v, acc32, VPARAM | ec_ps + s));
        }
        let e_orig = b.edge(orig_ex_blk, &self.args);
        b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_orig, b: 0, c: 0 });
        b.locs.push(l0);
        let ok_len = b.insts.len() as u32 - ok_start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + ok_len as usize);
        }
        b.blocks.push(
            Block { start: ok_start, len: ok_len, param_start: b.params.len() as u32, param_len: 0, flags: hb.flags },
        );
        push_count(b, p);
        for _ in 0..ok_len {
            self.owner.push(ok_exit);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        let fb_start = b.insts.len() as u32;
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | gb_ps + q);
        }
        let e_re = b.edge(pre_slow, &self.args);
        b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_re, b: 0, c: 0 });
        b.locs.push(l0);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        b.blocks.push(
            Block {
                start: fb_start,
                len: 1,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: hb.flags | BLOCK_UNLIKELY | BLOCK_COLD,
            },
        );
        push_count(b, p);
        if b.counts.len() == b.blocks.len() {
            b.counts[fallback as usize] = 0;
        }
        self.owner.push(fallback);
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        let pe = term(b, p).a;
        b.pool[pe as usize] = gb;
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
        for x in 0..nl {
            b.blocks.index_mut(self.lblocks[x as usize] as usize).flags |= BLOCK_COLD;
        }
        return true;
    }

    const fn owned_slot_load(self: &Self, b: &Body, cl: Classes, ptr: u32, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || ptr == 0 {
            return NONE;
        }
        let t = b.insts[v as usize];
        if t.op != O_LOAD || t.ty != T_PTR {
            return NONE;
        }
        let mut base = t.a;
        let mut off = (t.c as i32) as i64;
        if (base & (VPARAM | VFLAG)) == 0 && base != VNONE && b.insts[base as usize].op == O_PTRADD && b.insts[base as usize].b == VNONE {
            off += b.insts[base as usize].c as i32;
            base = b.insts[base as usize].a;
        }
        if base == VNONE || (base & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        let st = b.insts[base as usize];
        if st.op != O_SLOTADDR || st.a as usize >= b.slots.len() {
            return NONE;
        }
        if off < 0 || off % ptr as i64 != 0 || off / ptr as i64 >= 16 {
            return NONE;
        }
        let sl = st.a;
        if (b.slots[sl as usize].owned_mask & 1u16 << (off / ptr as i64) as u16) == 0 {
            return NONE;
        }
        if sl as usize >= cl.pleak.len() || cl.pleak[sl as usize] {
            return NONE;
        }
        return sl;
    }

    fn slot_unmodified_to(self: &mut Self, b: &Body, sl: u32, def_inst: Value, stop_blk: u32, oh: u32) bool {
        if def_inst == VNONE || (def_inst & (VPARAM | VFLAG)) != 0 || def_inst as usize >= self.owner.len() {
            return false;
        }
        let def_blk = self.owner[def_inst as usize];
        let nb = b.blocks.len();
        if def_blk as usize >= nb || stop_blk as usize >= nb {
            return false;
        }
        let db = b.blocks[def_blk as usize];
        if slot_touched_range(b, sl, def_inst + 1, db.start + db.len) {
            return false;
        }
        let mut preds = Vector::<Vector<u32>>::new();
        for _ in 0..nb {
            preds.push(Vector::<u32>::new());
        }
        for k in 0..nb {
            let kt = term(b, k as u32);
            self.edges.truncate(0);
            b.succ_edges(kt, &mut self.edges);
            for ei in 0..self.edges.len() {
                let tgt = b.edge_target(self.edges[ei]) as usize;
                if tgt < nb {
                    preds.index_mut(tgt).push(k as u32);
                }
            }
        }
        let mut vis = Vector::<bool>::new();
        fill(&mut vis, nb, false);
        let mut q = Vector::<u32>::new();
        for i in 0..self.lblocks.len() {
            let lb = self.lblocks[i];
            if lb as usize < nb && !vis[lb as usize] {
                vis[lb as usize] = true;
                q.push(lb);
            }
        }
        if !vis[stop_blk as usize] {
            vis[stop_blk as usize] = true;
            q.push(stop_blk);
        }
        if oh != NONE && oh as usize < nb {
            if !vis[oh as usize] {
                vis[oh as usize] = true;
                q.push(oh);
            }
            for pi in 0..preds[oh as usize].len() {
                let pr = preds[oh as usize][pi];
                if !vis[pr as usize] {
                    vis[pr as usize] = true;
                    q.push(pr);
                }
            }
        }
        let mut qi: usize = 0;
        while qi < q.len() {
            let cur = q[qi];
            qi += 1;
            if cur == def_blk {
                continue;
            }
            if cur == 0 {
                return false;
            }
            let cb = b.blocks[cur as usize];
            if slot_touched_range(b, sl, cb.start, cb.start + cb.len) {
                return false;
            }
            for pi in 0..preds[cur as usize].len() {
                let pr = preds[cur as usize][pi];
                if !vis[pr as usize] {
                    vis[pr as usize] = true;
                    q.push(pr);
                }
            }
        }
        return true;
    }

    fn roots_disjoint(self: &mut Self, b: &Body, ptr: u32, cl: Classes, ra: Value, rb: Value, oh: u32) bool {
        if ra == rb || ra == VNONE || rb == VNONE {
            return false;
        }
        let sa = slot_of_addr(b, ra);
        let sb = slot_of_addr(b, rb);
        if sa != NONE && sb != NONE && sa != sb {
            return true;
        }
        let oa = self.owned_slot_load(b, cl, ptr, ra);
        let ob = self.owned_slot_load(b, cl, ptr, rb);
        let stop = self.latch;
        if oa != NONE && ob != NONE && oa != ob {
            return self.slot_unmodified_to(b, oa, ra, stop, oh) && self.slot_unmodified_to(b, ob, rb, stop, oh);
        }
        if oa != NONE && is_preexisting_base(b, rb) {
            return self.slot_unmodified_to(b, oa, ra, stop, oh);
        }
        if ob != NONE && is_preexisting_base(b, ra) {
            return self.slot_unmodified_to(b, ob, rb, stop, oh);
        }
        return false;
    }

    // Proves two loop-invariant pointer bases are disjoint even when swapped across outer-loop
    // ping-pong buffer parameters (2-coloring outer header parameters across all incoming edges
    // to verify every iteration preserves the disjoint root pair).
    pub(module) fn swapped_apart_bases(self: &mut Self, b: &Body, ptr: u32, cl: Classes, base_a: Value, base_b: Value) bool {
        let va = strip_ptr_cast(b, base_a);
        let vb = strip_ptr_cast(b, base_b);
        if va == vb || va == VNONE || vb == VNONE {
            return false;
        }
        if self.roots_disjoint(b, ptr, cl, va, vb, NONE) {
            return true;
        }
        let pa_blk = if (va & VPARAM) != 0 && (va & VFLAG) == 0 && (va & ~VPARAM) as usize < self.powner.len() {
            let bl = self.powner[(va & ~VPARAM) as usize];
            if !self.inl[bl as usize] {
                bl
            } else {
                NONE
            }
        } else {
            NONE
        };
        let pb_blk = if (vb & VPARAM) != 0 && (vb & VFLAG) == 0 && (vb & ~VPARAM) as usize < self.powner.len() {
            let bl = self.powner[(vb & ~VPARAM) as usize];
            if !self.inl[bl as usize] {
                bl
            } else {
                NONE
            }
        } else {
            NONE
        };
        let oh = if pa_blk != NONE {
            pa_blk
        } else {
            pb_blk
        };
        if oh == NONE || oh == 0 {
            return false;
        }
        let ob = b.blocks[oh as usize];
        let np = ob.param_len as u32;
        if np == 0 || np > 32 {
            return false;
        }
        let mut inc = Vector::<u32>::new();
        for k in 0..b.blocks.len() {
            let kt = term(b, k as u32);
            self.edges.truncate(0);
            b.succ_edges(kt, &mut self.edges);
            for ei in 0..self.edges.len() {
                if b.edge_target(self.edges[ei]) == oh {
                    inc.push(self.edges[ei]);
                }
            }
        }
        if inc.len() < 2 {
            return false;
        }
        if pa_blk == oh && pb_blk == oh {
            let ia = (va & ~VPARAM) - ob.param_start;
            let ib = (vb & ~VPARAM) - ob.param_start;
            if ia == ib || ia >= np || ib >= np {
                return false;
            }
            let mut e0 = NONE;
            let mut root_a = VNONE;
            let mut root_b = VNONE;
            for ei in 0..inc.len() {
                let ra = strip_ptr_cast(b, b.edge_arg(inc[ei], ia));
                let rb = strip_ptr_cast(b, b.edge_arg(inc[ei], ib));
                if param_in_block(ob, ra) == NONE && param_in_block(ob, rb) == NONE {
                    e0 = inc[ei];
                    root_a = ra;
                    root_b = rb;
                    break;
                }
            }
            if e0 == NONE || !self.roots_disjoint(b, ptr, cl, root_a, root_b, oh) {
                return false;
            }
            let mut color: [u8; 32] = [0; 32];
            for k in 0..np {
                let rv = strip_ptr_cast(b, b.edge_arg(e0, k));
                if rv == root_a {
                    color[k as usize] = 1;
                } else if rv == root_b {
                    color[k as usize] = 2;
                }
            }
            if color[ia as usize] != 1 || color[ib as usize] != 2 {
                return false;
            }
            for ei in 0..inc.len() {
                let ed = inc[ei];
                let a0 = strip_ptr_cast(b, b.edge_arg(ed, ia));
                let p0 = param_in_block(ob, a0);
                if p0 != NONE {
                    let c0 = color[p0 as usize];
                    if c0 == 0 {
                        return false;
                    }
                    let flip = c0 == 2;
                    for k in 0..np {
                        if color[k as usize] == 0 {
                            continue;
                        }
                        let ak = strip_ptr_cast(b, b.edge_arg(ed, k));
                        let pk = param_in_block(ob, ak);
                        if pk == NONE {
                            return false;
                        }
                        let want = if flip {
                            3u8 - color[k as usize]
                        } else {
                            color[k as usize]
                        };
                        if color[pk as usize] != want {
                            return false;
                        }
                    }
                } else {
                    if a0 != root_a && a0 != root_b {
                        return false;
                    }
                    let flip = a0 == root_b;
                    for k in 0..np {
                        if color[k as usize] == 0 {
                            continue;
                        }
                        let ak = strip_ptr_cast(b, b.edge_arg(ed, k));
                        let want = if color[k as usize] == 1 != flip {
                            root_a
                        } else {
                            root_b
                        };
                        if ak != want {
                            return false;
                        }
                    }
                }
            }
            return true;
        }
        let (vp, other) = if pa_blk == oh && pb_blk == NONE {
            (va, vb)
        } else if pb_blk == oh && pa_blk == NONE {
            (vb, va)
        } else {
            return false;
        };
        if self.defined_in(other) {
            return false;
        }
        let ip = (vp & ~VPARAM) - ob.param_start;
        if ip >= np {
            return false;
        }
        let mut pmask: u32 = 1u32 << ip;
        let mut roots = Vector::<Value>::new();
        let mut changed = true;
        while changed {
            changed = false;
            for k in 0..np {
                if (pmask >> k & 1) == 0 {
                    continue;
                }
                for ei in 0..inc.len() {
                    let av = strip_ptr_cast(b, b.edge_arg(inc[ei], k));
                    let pk = param_in_block(ob, av);
                    if pk != NONE {
                        if (pmask >> pk & 1) == 0 {
                            pmask |= 1u32 << pk;
                            changed = true;
                        }
                    } else if !roots.contains(&av) {
                        if roots.len() >= 8 {
                            return false;
                        }
                        roots.push(av);
                    }
                }
            }
        }
        if roots.len() == 0 {
            return false;
        }
        for r in 0..roots.len() {
            if !self.roots_disjoint(b, ptr, cl, roots[r], other, oh) {
                return false;
            }
        }
        return true;
    }

    // Eliminates a dominating `O_MEMSET` immediately preceding a counted loop that unconditionally
    // overwrites the exact same `[base, base + n * eb)` buffer range without reading it first.
    // Soundness: verifies full coverage (`0..n`, zero-trip guard consistency), pure body, and no aliasing read.
    pub(module) fn dead_memset_before_loop(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, u: u32, cl: Classes) bool {
        let mut is_top = false;
        let mut body_blk = h;
        let mut entry_ed = NONE;
        let mut back_ed = NONE;
        let mut cmp_v = VNONE;
        let mut back_on_true = true;
        let mut p_guarded_zero = false;
        let p_term = term(b, p);
        if self.lblocks.len() == 1 && h == u {
            let ht = term(b, h);
            if ht.op != O_BR {
                return false;
            }
            if b.edge_target(ht.b) == h && b.edge_target(ht.c) != h {
                back_ed = ht.b;
                back_on_true = true;
            } else if b.edge_target(ht.c) == h && b.edge_target(ht.b) != h {
                back_ed = ht.c;
                back_on_true = false;
            } else {
                return false;
            }
            cmp_v = ht.a;
            if p_term.op == O_JMP && b.edge_target(p_term.a) == h {
                entry_ed = p_term.a;
            } else if p_term.op == O_BR && b.edge_target(p_term.b) == h && b.edge_target(p_term.c) != h {
                entry_ed = p_term.b;
                p_guarded_zero = true;
            } else if p_term.op == O_BR && b.edge_target(p_term.c) == h && b.edge_target(p_term.b) != h {
                entry_ed = p_term.c;
                p_guarded_zero = true;
            } else {
                return false;
            }
        } else if self.lblocks.len() == 2 && h != u {
            if p_term.op != O_JMP || b.edge_target(p_term.a) != h {
                return false;
            }
            entry_ed = p_term.a;
            let ht = term(b, h);
            let ut = term(b, u);
            if ht.op != O_BR || ut.op != O_JMP || b.edge_target(ut.a) != h {
                return false;
            }
            if b.edge_target(ht.b) == u && b.edge_target(ht.c) != u && b.blocks[u as usize].param_len == 0 {
                back_on_true = true;
            } else if b.edge_target(ht.c) == u && b.edge_target(ht.b) != u && b.blocks[u as usize].param_len == 0 {
                back_on_true = false;
            } else {
                return false;
            }
            let hb = b.blocks[h as usize];
            for i in hb.start..hb.start + hb.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_LOAD || t.op == O_STORE || t.op == O_CALL || t.op == O_CALLIND || t.op == O_PANIC || t.op == O_MEMCPY || t.op == O_MEMSET || t.op == O_ASM || t.op == O_SYS || t.op >= O_ALOAD && t.op <= O_FENCE || t.op >= O_VASTART && t.op <= O_VAEND || t.op == O_VOP && !vop_pure(
                    t,
                ) {
                    return false;
                }
            }
            cmp_v = ht.a;
            back_ed = ut.a;
            body_blk = u;
            is_top = true;
        } else {
            return false;
        }
        if cmp_v == VNONE || (cmp_v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let ct = b.insts[cmp_v as usize];
        if ct.op != O_ICMP {
            return false;
        }
        let hb = b.blocks[h as usize];
        let mut iv = VNONE;
        let mut n_val = VNONE;
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            let init = b.edge_arg(entry_ed, q);
            if !is_const(b, init) || raw_const(b, init) != 0 {
                continue;
            }
            let next = b.edge_arg(back_ed, q);
            if next == VNONE || (next & (VPARAM | VFLAG)) != 0 || self.owner[next as usize] != body_blk {
                continue;
            }
            let nt = b.insts[next as usize];
            if nt.op != O_ADD {
                continue;
            }
            let step_ok = nt.a == pv && is_const(b, nt.b) && raw_const(b, nt.b) == 1 || nt.b == pv && is_const(b, nt.a) && raw_const(
                b,
                nt.a,
            ) == 1;
            if !step_ok {
                continue;
            }
            let lhs = if is_top {
                pv
            } else {
                next
            };
            let cc = if back_on_true {
                ct.aux
            } else {
                opposite(ct.aux)
            };
            if ct.a == lhs && (cc == C_ULT || cc == C_NE) && !self.defined_in(ct.b) {
                iv = pv;
                n_val = ct.b;
                break;
            }
            if ct.b == lhs && (cc == C_UGT || cc == C_NE) && !self.defined_in(ct.a) {
                iv = pv;
                n_val = ct.a;
                break;
            }
        }
        if iv == VNONE || n_val == VNONE {
            return false;
        }
        if p_guarded_zero {
            let enter_true = b.edge_target(p_term.b) == h;
            if !branch_skips_only_zero(b, p_term.a, enter_true, n_val) {
                return false;
            }
        }
        let bb = b.blocks[body_blk as usize];
        let mut store_i = NONE;
        let mut base = VNONE;
        let mut eb: u32 = 0;
        for i in bb.start..bb.start + bb.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_CALL || t.op == O_CALLIND || t.op == O_PANIC || t.op == O_MEMCPY || t.op == O_MEMSET || t.op == O_ASM || t.op == O_SYS || t.op >= O_ALOAD && t.op <= O_FENCE || t.op >= O_VASTART && t.op <= O_VAEND || t.op == O_UDIV || t.op == O_SDIV || t.op == O_UREM || t.op == O_SREM || t.op == O_ADDO || t.op == O_SUBO || t.op == O_MULO || t.op == O_VOP && !vop_pure(
                t,
            ) {
                return false;
            }
            if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && t.c == 0 && store_i == NONE {
                if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                    let pa = b.insts[t.a as usize];
                    let sz = type_bytes(b.type_of(t.b), ptr);
                    if pa.op == O_PTRADD && pa.c == 0 && (sz == 1 || sz == 2 || sz == 4 || sz == 8) && scale_of(pa) == sz && !self.defined_in(
                        pa.a,
                    ) {
                        let idx_ok = pa.b == iv || (pa.b & (VPARAM | VFLAG)) == 0 && pa.b != VNONE && (b.insts[pa.b as usize].op == O_ZEXT || b.insts[pa.b as usize].op == O_SEXT) && b.insts[pa.b as usize].a == iv;
                        if idx_ok {
                            store_i = i;
                            base = pa.a;
                            eb = sz;
                        }
                    }
                }
            }
        }
        if store_i == NONE {
            return false;
        }
        for i in bb.start..bb.start + bb.len - 1 {
            if b.insts[i as usize].op == O_LOAD && !self.apart(cl, i, store_i) {
                return false;
            }
        }
        let base_owned_slot = self.owned_slot_load(b, cl, ptr, base);
        let base_owned_off = if base_owned_slot != NONE {
            let bt = b.insts[base as usize];
            let mut bo = (bt.c as i32) as i64;
            if (bt.a & (VPARAM | VFLAG)) == 0 && bt.a != VNONE && b.insts[bt.a as usize].op == O_PTRADD {
                bo += b.insts[bt.a as usize].c as i32;
            }
            bo
        } else {
            -1i64
        };
        let base_slot = slot_of_addr(b, base);
        let nb = b.blocks.len();
        let mut reach = Vector::<bool>::new();
        fill(&mut reach, nb, false);
        let mut rq = Vector::<u32>::new();
        if nb != 0 {
            reach[0] = true;
            rq.push(0);
        }
        let mut rqi: usize = 0;
        while rqi < rq.len() {
            let rk = rq[rqi];
            rqi += 1;
            self.edges.truncate(0);
            b.succ_edges(term(b, rk), &mut self.edges);
            for ei in 0..self.edges.len() {
                let s = b.edge_target(self.edges[ei]) as usize;
                if s < nb && !reach[s] {
                    reach[s] = true;
                    rq.push(s as u32);
                }
            }
        }
        let mut cur_blk = p;
        for step in 0..12 {
            let cb = b.blocks[cur_blk as usize];
            let mut idx = cb.start + cb.len - 1;
            while idx > cb.start {
                idx -= 1;
                let t = b.insts[idx as usize];
                if t.op == O_MEMSET {
                    let mb = unwrap_zero_ptradd(b, t.a);
                    let same_base = mb == base || base_owned_slot != NONE && self.owned_slot_load(b, cl, ptr, mb) == base_owned_slot;
                    if same_base && memset_matches_count(b, t.c, n_val, eb) {
                        b.insts[idx as usize] = iconst_of(T_I8, 0);
                        return true;
                    }
                    continue;
                }
                if t.op == O_STORE {
                    if t.b == base {
                        return false;
                    }
                    if base_owned_slot != NONE && slot_of_addr(b, t.a) == base_owned_slot {
                        let mut so = (t.c as i32) as i64;
                        let mut a_ok = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE;
                        if a_ok && b.insts[t.a as usize].op == O_PTRADD {
                            if b.insts[t.a as usize].b != VNONE {
                                a_ok = false;
                            } else {
                                so += b.insts[t.a as usize].c as i32;
                            }
                        }
                        let ssz = type_bytes(b.type_of(t.b), ptr) as i64;
                        if !a_ok || so < base_owned_off + ptr as i64 && base_owned_off < so + ssz {
                            return false;
                        }
                    }
                    continue;
                }
                if t.op == O_LOAD {
                    let ls = slot_of_addr(b, t.a);
                    if ls != NONE && (base_owned_slot != NONE || base_slot != NONE && ls != base_slot) {
                        continue;
                    }
                    return false;
                }
                if t.op == O_CALL {
                    if base_owned_slot == NONE {
                        return false;
                    }
                    let np_c = b.pool[t.b as usize];
                    let mut bad = false;
                    for q in 0..np_c {
                        let av = b.pool[(t.c + q) as usize];
                        if av == base || slot_of_addr(b, av) == base_owned_slot || derived_from_val(b, av, base) {
                            bad = true;
                            break;
                        }
                    }
                    if bad {
                        return false;
                    }
                    continue;
                }
                if t.op == O_MEMCPY || t.op == O_CALLIND || t.op == O_ASM || t.op == O_SYS || t.op >= O_ALOAD && t.op <= O_FENCE || t.op >= O_VASTART && t.op <= O_VAEND || t.op == O_PANIC || t.op == O_VOP && !vop_pure(
                    t,
                ) {
                    return false;
                }
            }
            if step == 11 {
                break;
            }
            let mut pred0 = NONE;
            let mut pred1 = NONE;
            let mut n_preds: u32 = 0;
            for k in 0..nb {
                if !reach[k] {
                    continue;
                }
                let kt = term(b, k as u32);
                self.edges.truncate(0);
                b.succ_edges(kt, &mut self.edges);
                for ei in 0..self.edges.len() {
                    if b.edge_target(self.edges[ei]) == cur_blk {
                        if n_preds == 0 {
                            pred0 = k as u32;
                        } else if n_preds == 1 {
                            pred1 = k as u32;
                        }
                        n_preds += 1;
                    }
                }
            }
            if n_preds == 1 && pred0 != NONE && pred0 != cur_blk {
                let prt = term(b, pred0);
                if prt.op == O_JMP && b.edge_target(prt.a) == cur_blk {
                    cur_blk = pred0;
                    continue;
                }
                if prt.op == O_BR && (b.edge_target(prt.b) == cur_blk || b.edge_target(prt.c) == cur_blk) {
                    let enter_true = b.edge_target(prt.b) == cur_blk;
                    if branch_skips_only_zero(b, prt.a, enter_true, n_val) {
                        cur_blk = pred0;
                        continue;
                    }
                }
                break;
            }
            if n_preds == 2 && pred0 != pred1 && pred0 != cur_blk && pred1 != cur_blk {
                let mut pa = NONE;
                let mut pb = NONE;
                let t0 = term(b, pred0);
                let t1 = term(b, pred1);
                if t0.op == O_BR && t1.op == O_JMP && b.edge_target(t1.a) == cur_blk && (b.edge_target(t0.b) == pred1 && b.edge_target(
                    t0.c,
                ) == cur_blk || b.edge_target(t0.c) == pred1 && b.edge_target(t0.b) == cur_blk) {
                    pa = pred0;
                    pb = pred1;
                } else if t1.op == O_BR && t0.op == O_JMP && b.edge_target(t0.a) == cur_blk && (b.edge_target(t1.b) == pred0 && b.edge_target(
                    t1.c,
                ) == cur_blk || b.edge_target(t1.c) == pred0 && b.edge_target(t1.b) == cur_blk) {
                    pa = pred1;
                    pb = pred0;
                }
                if pa == NONE || pb == NONE {
                    break;
                }
                let mut pb_preds: u32 = 0;
                for k in 0..nb {
                    if !reach[k] {
                        continue;
                    }
                    let kt = term(b, k as u32);
                    self.edges.truncate(0);
                    b.succ_edges(kt, &mut self.edges);
                    for ei in 0..self.edges.len() {
                        if b.edge_target(self.edges[ei]) == pb {
                            pb_preds += 1;
                        }
                    }
                }
                if pb_preds != 1 {
                    break;
                }
                let pbb = b.blocks[pb as usize];
                let mut p_ok = true;
                let mut pidx = pbb.start + pbb.len - 1;
                while pidx > pbb.start {
                    pidx -= 1;
                    let pt = b.insts[pidx as usize];
                    if pt.op == O_MEMSET {
                        let mb = unwrap_zero_ptradd(b, pt.a);
                        let same_base = mb == base || base_owned_slot != NONE && self.owned_slot_load(b, cl, ptr, mb) == base_owned_slot;
                        if same_base && memset_matches_count(b, pt.c, n_val, eb) {
                            b.insts[pidx as usize] = iconst_of(T_I8, 0);
                            return true;
                        }
                        continue;
                    }
                    if pt.op == O_STORE {
                        if pt.b == base {
                            p_ok = false;
                            break;
                        }
                        if base_owned_slot != NONE && slot_of_addr(b, pt.a) == base_owned_slot {
                            let mut so = (pt.c as i32) as i64;
                            let mut a_ok = (pt.a & (VPARAM | VFLAG)) == 0 && pt.a != VNONE;
                            if a_ok && b.insts[pt.a as usize].op == O_PTRADD {
                                if b.insts[pt.a as usize].b != VNONE {
                                    a_ok = false;
                                } else {
                                    so += b.insts[pt.a as usize].c as i32;
                                }
                            }
                            let ssz = type_bytes(b.type_of(pt.b), ptr) as i64;
                            if !a_ok || so < base_owned_off + ptr as i64 && base_owned_off < so + ssz {
                                p_ok = false;
                                break;
                            }
                        }
                        continue;
                    }
                    if pt.op == O_LOAD {
                        let ls = slot_of_addr(b, pt.a);
                        if ls != NONE && (base_owned_slot != NONE || base_slot != NONE && ls != base_slot) {
                            continue;
                        }
                        p_ok = false;
                        break;
                    }
                    if pt.op == O_CALL || pt.op == O_MEMCPY || pt.op == O_CALLIND || pt.op == O_ASM || pt.op == O_SYS || pt.op >= O_ALOAD && pt.op <= O_FENCE || pt.op >= O_VASTART && pt.op <= O_VAEND || pt.op == O_PANIC || pt.op == O_VOP && !vop_pure(
                        pt,
                    ) {
                        p_ok = false;
                        break;
                    }
                }
                if p_ok {
                    cur_blk = pa;
                    continue;
                }
            }
            break;
        }
        return false;
    }

    // Classifies memory address `addr0` in a 2D loop nest `(io, ji)` by walking up to 8 `O_PTRADD`
    // steps to a loop-invariant base and decomposing index expressions into affine terms in `io`
    // and `ji` (`0` = absent, `1` = unit stride `elem`, `2` = strided). Returns `(ok, i_kind,
    // j_kind, disjoint)` for loop-interchange legality and locality scoring.
    const fn nest_addr_classify(
        self: &Self,
        b: &Body,
        addr0: Value,
        elem: u32,
        io: Value,
        ji: Value,
        in_: Value,
        jn: Value,
        i0: Value,
        j0: Value,
    ) (bool, u8, u8, bool) {
        if elem == 0 || addr0 == VNONE || (addr0 & (VPARAM | VFLAG)) != 0 {
            return (false, 0u8, 0u8, false);
        }
        let mut i_kind: u8 = 0;
        let mut j_kind: u8 = 0;
        let mut si_val: Value = VNONE;
        let mut si_const: u64 = 0;
        let mut sj_val: Value = VNONE;
        let mut sj_const: u64 = 0;
        let mut cur = addr0;
        let mut found_base = false;
        for _ in 0..8 {
            if !self.defined_in(cur) {
                found_base = true;
                break;
            }
            if (cur & (VPARAM | VFLAG)) != 0 {
                return (false, 0u8, 0u8, false);
            }
            let t = b.insts[cur as usize];
            if t.op != O_PTRADD {
                return (false, 0u8, 0u8, false);
            }
            let sc = scale_of(t);
            if t.b != VNONE && sc != 0 {
                let mut stack: [Value; 4] = [t.b, VNONE, VNONE, VNONE];
                let mut sp: usize = 1;
                let mut steps: u32 = 0;
                while sp > 0 && steps < 12 {
                    steps += 1;
                    sp -= 1;
                    let mut v = stack[sp];
                    for _ in 0..3 {
                        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                            break;
                        }
                        let vt = b.insts[v as usize];
                        if vt.op == O_ZEXT || vt.op == O_SEXT {
                            v = vt.a;
                        } else {
                            break;
                        }
                    }
                    if v == VNONE || !self.defined_in(v) {
                        continue;
                    }
                    if v == io {
                        if sc == elem && i_kind == 0 {
                            i_kind = 1;
                        } else if sc > elem && sc % elem == 0 && i_kind == 0 {
                            i_kind = 2;
                            si_const = sc / elem;
                        } else {
                            return (false, 0u8, 0u8, false);
                        }
                        continue;
                    }
                    if v == ji {
                        if sc == elem && j_kind == 0 {
                            j_kind = 1;
                        } else if sc > elem && sc % elem == 0 && j_kind == 0 {
                            j_kind = 2;
                            sj_const = sc / elem;
                        } else {
                            return (false, 0u8, 0u8, false);
                        }
                        continue;
                    }
                    if (v & (VPARAM | VFLAG)) != 0 {
                        return (false, 0u8, 0u8, false);
                    }
                    let vt = b.insts[v as usize];
                    if vt.op == O_ADD && sp + 2 <= 4 {
                        stack[sp] = vt.a;
                        stack[sp + 1] = vt.b;
                        sp += 2;
                        continue;
                    }
                    if vt.op == O_MUL && sc == elem {
                        let a = vt.a;
                        let c = vt.b;
                        let mut a0 = a;
                        if (a0 & (VPARAM | VFLAG)) == 0 && a0 != VNONE && (b.insts[a0 as usize].op == O_ZEXT || b.insts[a0 as usize].op == O_SEXT) {
                            a0 = b.insts[a0 as usize].a;
                        }
                        let mut c0 = c;
                        if (c0 & (VPARAM | VFLAG)) == 0 && c0 != VNONE && (b.insts[c0 as usize].op == O_ZEXT || b.insts[c0 as usize].op == O_SEXT) {
                            c0 = b.insts[c0 as usize].a;
                        }
                        if a0 == io && !self.defined_in(c) && i_kind == 0 {
                            i_kind = 2;
                            si_val = c;
                            if is_const(b, c) {
                                si_const = raw_const(b, c);
                            }
                            continue;
                        }
                        if c0 == io && !self.defined_in(a) && i_kind == 0 {
                            i_kind = 2;
                            si_val = a;
                            if is_const(b, a) {
                                si_const = raw_const(b, a);
                            }
                            continue;
                        }
                        if a0 == ji && !self.defined_in(c) && j_kind == 0 {
                            j_kind = 2;
                            sj_val = c;
                            if is_const(b, c) {
                                sj_const = raw_const(b, c);
                            }
                            continue;
                        }
                        if c0 == ji && !self.defined_in(a) && j_kind == 0 {
                            j_kind = 2;
                            sj_val = a;
                            if is_const(b, a) {
                                sj_const = raw_const(b, a);
                            }
                            continue;
                        }
                        return (false, 0u8, 0u8, false);
                    }
                    if vt.op == O_SHL && sc == elem && is_const(b, vt.b) {
                        let sh = raw_const(b, vt.b);
                        if sh >= 1 && sh <= 30 {
                            let mut a0 = vt.a;
                            if (a0 & (VPARAM | VFLAG)) == 0 && a0 != VNONE && (b.insts[a0 as usize].op == O_ZEXT || b.insts[a0 as usize].op == O_SEXT) {
                                a0 = b.insts[a0 as usize].a;
                            }
                            let factor = 1u64 << sh;
                            if a0 == io && i_kind == 0 {
                                i_kind = 2;
                                si_const = factor;
                                continue;
                            }
                            if a0 == ji && j_kind == 0 {
                                j_kind = 2;
                                sj_const = factor;
                                continue;
                            }
                        }
                        return (false, 0u8, 0u8, false);
                    }
                    return (false, 0u8, 0u8, false);
                }
                if sp != 0 {
                    return (false, 0u8, 0u8, false);
                }
            }
            cur = t.a;
        }
        if !found_base {
            return (false, 0u8, 0u8, false);
        }
        let mut inj = false;
        if i_kind == 1 && j_kind == 0 || i_kind == 0 && j_kind == 1 {
            inj = true;
        } else if i_kind == 2 && j_kind == 1 {
            if is_const(b, j0) && raw_const(b, j0) == 0 {
                if si_val != VNONE && si_val == jn {
                    inj = true;
                } else if si_const != 0 && is_const(b, jn) && si_const >= raw_const(b, jn) {
                    inj = true;
                }
            }
        } else if i_kind == 1 && j_kind == 2 {
            if is_const(b, i0) && raw_const(b, i0) == 0 {
                if sj_val != VNONE && sj_val == in_ {
                    inj = true;
                } else if sj_const != 0 && is_const(b, in_) && sj_const >= raw_const(b, in_) {
                    inj = true;
                }
            }
        }
        return (true, i_kind, j_kind, inj);
    }

    fn nest_remap_inst(self: &Self, b: &mut Body, t0: Inst) Inst {
        let mut t = t0;
        let f = op_form(t.op);
        if lv::operand_a(f) {
            t.a = self.lin_map(t.a);
        }
        if lv::operand_b(f) {
            t.b = self.lin_map(t.b);
        }
        if lv::operand_c(f) {
            t.c = self.lin_map(t.c);
        }
        if f == F_VOP {
            let at = b.pool.len() as u32;
            for q in 0..t.b {
                let v = self.lin_map(b.pool[(t.a + q) as usize]);
                b.pool.push(v);
            }
            t.a = at;
        }
        return t;
    }

    fn nest_val_mono(
        self: &Self,
        b: &Body,
        v: Value,
        io: Value,
        dir: i8,
        wraps: &mut [u32; 8],
        nwrap: &mut usize,
        depth: u32,
    ) bool {
        if depth > 12 || v == VNONE {
            return false;
        }
        if !self.defined_in(v) {
            return true;
        }
        if v == io {
            return dir == 1;
        }
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        if dir == 1 {
            if t.op == O_ADD {
                if !self.nest_val_mono(b, t.a, io, 1, wraps, nwrap, depth + 1) || !self.nest_val_mono(
                    b,
                    t.b,
                    io,
                    1,
                    wraps,
                    nwrap,
                    depth + 1,
                ) {
                    return false;
                }
                return nest_add_wrap(v, wraps, nwrap);
            }
            if t.op == O_SHL && is_const(b, t.b) {
                let sh = raw_const(b, t.b);
                let bits = ast::pick(t.ty == T_I64, 64u64, 32u64);
                if sh >= 1 && sh < bits && self.nest_val_mono(b, t.a, io, 1, wraps, nwrap, depth + 1) {
                    return nest_add_wrap(v, wraps, nwrap);
                }
                return false;
            }
            if t.op == O_MUL && (t.ty == T_I32 || t.ty == T_I64) {
                if self.nest_val_mono(b, t.a, io, 1, wraps, nwrap, depth + 1) && self.nest_val_mono(
                    b,
                    t.b,
                    io,
                    1,
                    wraps,
                    nwrap,
                    depth + 1,
                ) {
                    return nest_add_wrap(v, wraps, nwrap);
                }
                return false;
            }
            return false;
        }
        if t.op == O_SELECT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 {
            let ct = b.insts[t.a as usize];
            if ct.op == O_ICMP {
                let is_min_ab = (ct.aux == C_ULT || ct.aux == C_ULE) && t.b == ct.a && t.c == ct.b;
                let is_min_ba = (ct.aux == C_UGT || ct.aux == C_UGE) && t.b == ct.b && t.c == ct.a;
                if is_min_ab || is_min_ba {
                    return self.nest_val_mono(b, ct.a, io, -1, wraps, nwrap, depth + 1) && self.nest_val_mono(
                        b,
                        ct.b,
                        io,
                        -1,
                        wraps,
                        nwrap,
                        depth + 1,
                    );
                }
                let mut lim = VNONE;
                let mut x = VNONE;
                if ct.aux == C_UGT {
                    lim = ct.a;
                    x = ct.b;
                } else if ct.aux == C_ULT {
                    lim = ct.b;
                    x = ct.a;
                }
                if lim != VNONE && is_const(b, t.c) && raw_const(b, t.c) == 0 && !self.defined_in(lim) && self.nest_val_mono(
                    b,
                    x,
                    io,
                    1,
                    wraps,
                    nwrap,
                    depth + 1,
                ) {
                    if t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 {
                        let tv = b.insts[t.b as usize];
                        if tv.op == O_SUB && tv.a == lim && tv.b == x {
                            return true;
                        }
                        if tv.op == O_ADD && is_const(b, tv.b) && raw_const(b, tv.b) == 1 && tv.a != VNONE && (tv.a & (VPARAM | VFLAG)) == 0 {
                            let q = b.insts[tv.a as usize];
                            let bits = ast::pick(tv.ty == T_I64, 64u64, 32u64);
                            let div_ok = q.op == O_LSHR && is_const(b, q.b) && raw_const(b, q.b) >= 1 && raw_const(
                                b,
                                q.b,
                            ) < bits || q.op == O_UDIV && is_const(b, q.b) && raw_const(b, q.b) >= 2;
                            if div_ok && q.a != VNONE && (q.a & (VPARAM | VFLAG)) == 0 {
                                let d = b.insts[q.a as usize];
                                if d.op == O_SUB && is_const(b, d.b) && raw_const(b, d.b) == 1 && d.a != VNONE && (d.a & (VPARAM | VFLAG)) == 0 {
                                    let s1 = b.insts[d.a as usize];
                                    if s1.op == O_SUB && s1.a == lim && s1.b == x {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    fn nest_bool_mono(
        self: &Self,
        b: &Body,
        v: Value,
        want: bool,
        io: Value,
        wraps: &mut [u32; 8],
        nwrap: &mut usize,
        depth: u32,
    ) bool {
        if depth > 12 || v == VNONE {
            return false;
        }
        if !self.defined_in(v) {
            return true;
        }
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        if want {
            if t.op == O_AND {
                return self.nest_bool_mono(b, t.a, true, io, wraps, nwrap, depth + 1) && self.nest_bool_mono(
                    b,
                    t.b,
                    true,
                    io,
                    wraps,
                    nwrap,
                    depth + 1,
                );
            }
            if t.op == O_ICMP {
                if t.aux == C_ULT || t.aux == C_ULE {
                    return self.nest_val_mono(b, t.a, io, 1, wraps, nwrap, depth + 1) && self.nest_val_mono(
                        b,
                        t.b,
                        io,
                        -1,
                        wraps,
                        nwrap,
                        depth + 1,
                    );
                }
                if t.aux == C_UGT || t.aux == C_UGE {
                    return self.nest_val_mono(b, t.a, io, -1, wraps, nwrap, depth + 1) && self.nest_val_mono(
                        b,
                        t.b,
                        io,
                        1,
                        wraps,
                        nwrap,
                        depth + 1,
                    );
                }
            }
        } else {
            if t.op == O_OR {
                return self.nest_bool_mono(b, t.a, false, io, wraps, nwrap, depth + 1) && self.nest_bool_mono(
                    b,
                    t.b,
                    false,
                    io,
                    wraps,
                    nwrap,
                    depth + 1,
                );
            }
            if t.op == O_ICMP {
                if t.aux == C_UGT || t.aux == C_UGE {
                    return self.nest_val_mono(b, t.a, io, 1, wraps, nwrap, depth + 1) && self.nest_val_mono(
                        b,
                        t.b,
                        io,
                        -1,
                        wraps,
                        nwrap,
                        depth + 1,
                    );
                }
                if t.aux == C_ULT || t.aux == C_ULE {
                    return self.nest_val_mono(b, t.a, io, -1, wraps, nwrap, depth + 1) && self.nest_val_mono(
                        b,
                        t.b,
                        io,
                        1,
                        wraps,
                        nwrap,
                        depth + 1,
                    );
                }
            }
        }
        return false;
    }

    // Validates the 2-level rectangular loop nest shape around innermost loop `(h, u)` (single-IV
    // outer/inner headers, pure pre/post chains, optional monotonic cold guard) and delegates
    // memory-access cost analysis and interchange/tiling emission to `nest_memory_opt_ho`.
    pub(module) fn nest_memory_opt(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        h: u32,
        u: u32,
        lb_at: []u64,
        lbs: []u32,
        cl: Classes,
    ) bool {
        let ho = lparent[h as usize];
        if ho == NONE || preh[ho as usize] == NONE {
            return false;
        }
        let ib = b.blocks[h as usize];
        let hb = b.blocks[ho as usize];
        if (ib.flags & (BLOCK_TILED | BLOCK_NOVEC | BLOCK_EPI)) != 0 || ib.param_len != 1 {
            return false;
        }
        if (hb.flags & (BLOCK_TILED | BLOCK_NOVEC | BLOCK_EPI)) != 0 || hb.param_len != 1 {
            return false;
        }
        let po = preh[ho as usize];
        let tpo = term(b, po);
        if tpo.op != O_JMP || b.edge_target(tpo.a) != ho || b.edge_nargs(tpo.a) != 1 {
            return false;
        }
        let to = term(b, ho);
        let th = term(b, h);
        if to.op != O_BR || th.op != O_BR {
            return false;
        }
        let tb_tgt = b.edge_target(to.b);
        let tc_tgt = b.edge_target(to.c);
        let (to_in, to_out) = if tb_tgt == h || tb_tgt as usize < inner.len() && inner[tb_tgt as usize] == ho {
            (to.b, to.c)
        } else if tc_tgt == h || tc_tgt as usize < inner.len() && inner[tc_tgt as usize] == ho {
            (to.c, to.b)
        } else {
            return false;
        };
        if b.edge_nargs(to_out) != 0 {
            return false;
        }
        let ex = ast::pick(b.edge_target(th.b) == u, th.c, th.b);
        if b.edge_nargs(ex) != 0 {
            return false;
        }
        if !self.counted(b, h, u) || self.vne || self.vrev || self.vexit {
            return false;
        }
        let ji = self.viv;
        let jn = self.vn;
        let jsigned = self.vsigned;
        let jt = b.params[(ji & ~VPARAM) as usize];
        if jt != T_I32 && jt != T_I64 || !self.steps_by_one(b, h, u, ji, 0) {
            return false;
        }
        let ho_exit_target = b.edge_target(to_out);
        let a = b.edge_target(to_in);
        self.jblk.truncate(0);
        let mut guard_blk = NONE;
        let mut guard_idx: usize = 0;
        let mut guard_val = VNONE;
        let mut guard_want = true;
        let mut guard_fast_edge = NONE;
        if a != h {
            let mut k = a;
            let mut reached = false;
            for _ in 0..JAM_CHAIN {
                if k == h || self.preds(b, k) != 1 {
                    return false;
                }
                let tk = term(b, k);
                if tk.op == O_JMP {
                    self.jblk.push(k);
                    let nxt = b.edge_target(tk.a);
                    if nxt == h {
                        reached = true;
                        break;
                    }
                    k = nxt;
                } else if tk.op == O_BR && guard_blk == NONE {
                    let tb = b.edge_target(tk.b);
                    let tc = b.edge_target(tk.c);
                    let cb = (b.blocks[tb as usize].flags & BLOCK_COLD) != 0;
                    let cc = (b.blocks[tc as usize].flags & BLOCK_COLD) != 0;
                    if cb == cc {
                        return false;
                    }
                    let fast_edge = ast::pick(cc, tk.b, tk.c);
                    let fast_tgt = b.edge_target(fast_edge);
                    guard_blk = k;
                    guard_idx = self.jblk.len();
                    guard_val = tk.a;
                    guard_want = cc;
                    guard_fast_edge = fast_edge;
                    self.jblk.push(k);
                    if fast_tgt == h {
                        reached = true;
                        break;
                    }
                    if b.edge_nargs(fast_edge) != 0 {
                        return false;
                    }
                    k = fast_tgt;
                } else {
                    return false;
                }
            }
            if !reached {
                return false;
            }
        }
        let na = self.jblk.len();
        if guard_blk == NONE {
            if !self.jam_chain(b, b.edge_target(ex), ho) {
                return false;
            }
        } else {
            let mut k = b.edge_target(ex);
            let mut reached = false;
            for _ in 0..JAM_CHAIN {
                if k == ho || k as usize >= inner.len() || inner[k as usize] != ho {
                    return false;
                }
                let tk = term(b, k);
                if tk.op != O_JMP || b.blocks[k as usize].param_len != 0 {
                    return false;
                }
                self.jblk.push(k);
                let nxt = b.edge_target(tk.a);
                if nxt == ho {
                    reached = true;
                    break;
                }
                k = nxt;
            }
            if !reached {
                return false;
            }
        }
        let nj = self.jblk.len();
        if nj <= na || self.preds(b, h) != 2 || self.preds(b, ho) != 2 {
            return false;
        }
        let r_ho = lb_at[ho as usize];
        let ho_lo = (r_ho >> 32) as u32;
        let ho_hi = r_ho as u32;
        for q in ho_lo..ho_hi {
            let k = lbs[q as usize];
            if k == ho || k == h || k == u {
                continue;
            }
            let mut in_jblk = false;
            for x in 0..nj {
                if self.jblk[x] == k {
                    in_jblk = true;
                    break;
                }
            }
            if in_jblk {
                continue;
            }
            if guard_blk == NONE || (b.blocks[k as usize].flags & BLOCK_COLD) == 0 {
                return false;
            }
        }
        let ok = self.nest_memory_opt_ho(
            b,
            ptr,
            ho,
            po,
            tpo.a,
            to_in,
            ho_exit_target,
            a,
            h,
            u,
            ji,
            jn,
            jsigned,
            jt,
            na,
            nj,
            guard_blk,
            guard_idx,
            guard_val,
            guard_want,
            guard_fast_edge,
            ho_lo,
            ho_hi,
            lbs,
            cl,
        );
        if !ok {
            let _ = self.shape(b, lb_at, lbs, h);
        }
        return ok;
    }

    // Analyzes affine 2D memory accesses in a validated rectangular loop nest `(ho, h)` for dependence
    // legality (injective stores, no cross-iteration alias hazard via `cl`) and cache-stride locality,
    // then emits either loop interchange (when all accesses favor swapped order) or 32x32 cache tiling
    // (when mixed row-major and column-major streams exist, e.g., matrix transpose).
    fn nest_memory_opt_ho(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        ho: u32,
        po: u32,
        tpo_a: u32,
        to_in: u32,
        ho_exit_target: u32,
        a: u32,
        h: u32,
        u: u32,
        ji: Value,
        jn: Value,
        jsigned: bool,
        jt: u8,
        na: usize,
        nj: usize,
        guard_blk: u32,
        guard_idx: usize,
        guard_val: Value,
        guard_want: bool,
        guard_fast_edge: u32,
        ho_lo: u32,
        ho_hi: u32,
        lbs: []u32,
        cl: Classes,
    ) bool {
        let nb = b.blocks.len();
        for k in 0..nb {
            self.inl[k] = false;
        }
        self.lblocks.truncate(0);
        for q in ho_lo..ho_hi {
            let k = lbs[q as usize];
            self.lblocks.push(k);
            self.inl[k as usize] = true;
        }
        let lc = self.jblk[nj - 1];
        if !self.counted_by(b, ho, a, lc) || self.vne || self.vrev || self.vexit || !self.steps_by_one(
            b,
            ho,
            lc,
            self.viv,
            0,
        ) {
            return false;
        }
        let io = self.viv;
        let in_ = self.vn;
        let isigned = self.vsigned;
        let it = b.params[(io & ~VPARAM) as usize];
        if it != T_I32 && it != T_I64 {
            return false;
        }
        let i0 = b.edge_arg(tpo_a, 0);
        let j_entry_edge = if na == 0 {
            to_in
        } else if self.jblk[na - 1] == guard_blk {
            guard_fast_edge
        } else {
            term(b, self.jblk[na - 1]).a
        };
        if b.edge_nargs(j_entry_edge) != 1 {
            return false;
        }
        let j0_raw = b.edge_arg(j_entry_edge, 0);
        let j0_const_in = self.defined_in(j0_raw) && is_const(b, j0_raw);
        let jn_const_in = self.defined_in(jn) && is_const(b, jn);
        if self.defined_in(i0) || self.defined_in(in_) || self.defined_in(j0_raw) && !j0_const_in || self.defined_in(jn) && !jn_const_in {
            return false;
        }
        let j0 = j0_raw;
        let mut wraps: [u32; 8] = [0; 8];
        let mut nwrap: usize = 0;
        if guard_blk != NONE {
            if isigned || !is_const(b, i0) || raw_const(b, i0) != 0 {
                return false;
            }
            if !self.nest_bool_mono(b, guard_val, guard_want, io, &mut wraps, &mut nwrap, 0) {
                return false;
            }
        }
        let mut body_size: u32 = 0;
        for x in 0..na {
            let bk = b.blocks[self.jblk[x] as usize];
            body_size += bk.len - 1;
            for i in bk.start..bk.start + bk.len - 1 {
                if !cf_pure(b, b.insts[i as usize]) {
                    return false;
                }
            }
        }
        for x in na..nj {
            let bk = b.blocks[self.jblk[x] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if !cf_pure(b, b.insts[i as usize]) {
                    return false;
                }
            }
        }
        let ib = b.blocks[h as usize];
        let hb = b.blocks[ho as usize];
        let ub = b.blocks[u as usize];
        let tu = term(b, u);
        let j_step = b.edge_arg(tu.a, 0);
        body_size += ub.len - 1;
        if body_size > 64 {
            return false;
        }
        let mut mems: [u32; 16] = [0; 16];
        let mut nmem: usize = 0;
        let mut nstore: usize = 0;
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) == 0 {
                if nmem >= 16 {
                    return false;
                }
                mems[nmem] = i;
                nmem += 1;
                if t.op == O_STORE {
                    nstore += 1;
                }
            } else if !cf_pure(b, t) {
                return false;
            }
        }
        if nstore == 0 {
            return false;
        }
        for k in 0..nb {
            if self.inl[k] || guard_blk != NONE && (b.blocks[k].flags & BLOCK_COLD) != 0 {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                self.outside_uses(b, b.insts[i as usize]);
                for q in 0..self.uses.len() {
                    if self.defined_in(self.uses[q]) {
                        return false;
                    }
                }
            }
        }
        // Classify every inner-body load/store as row-major vs column-major and verify interchange/tiling safety.
        let mut cur_cost: u32 = 0;
        let mut swap_cost: u32 = 0;
        let mut has_row_major = false;
        let mut has_col_major = false;
        for m in 0..nmem {
            let mi = mems[m];
            let mt = b.insts[mi as usize];
            let mty = if mt.op == O_LOAD {
                mt.ty
            } else {
                b.type_of(mt.b)
            };
            let elem = type_bytes(mty, ptr);
            let (ok, ik, jk, inj) = self.nest_addr_classify(b, mt.a, elem, io, ji, in_, jn, i0, j0);
            if mt.op == O_STORE {
                if !ok || !inj {
                    return false;
                }
                for m2 in 0..nmem {
                    if m2 == m {
                        continue;
                    }
                    let mi2 = mems[m2];
                    let mt2 = b.insts[mi2 as usize];
                    let mty2 = if mt2.op == O_LOAD {
                        mt2.ty
                    } else {
                        b.type_of(mt2.b)
                    };
                    if !self.apart(cl, mi, mi2) {
                        if !same_address(b, mt.a, mt2.a) || mt.c != mt2.c || type_bytes(mty2, ptr) != elem {
                            return false;
                        }
                    }
                }
            } else if !ok {
                return false;
            }
            cur_cost += if jk == 0 {
                0u32
            } else if jk == 1 {
                1u32
            } else {
                4u32
            };
            swap_cost += if ik == 0 {
                0u32
            } else if ik == 1 {
                1u32
            } else {
                4u32
            };
            if jk == 1 && ik == 2 {
                has_row_major = true;
            }
            if ik == 1 && jk == 2 {
                has_col_major = true;
            }
        }
        let do_interchange = swap_cost < cur_cost;
        let mut do_tile = !do_interchange && cur_cost == swap_cost && has_row_major && has_col_major;
        if do_tile {
            if is_const(b, in_) && raw_const(b, in_) < 64 || is_const(b, jn) && raw_const(b, jn) < 64 {
                do_tile = false;
            }
        }
        if !do_interchange && !do_tile {
            return false;
        }
        let l0 = b.locs[hb.start as usize];
        let icond = ast::pick(isigned, C_SLT, C_ULT);
        let jcond = ast::pick(jsigned, C_SLT, C_ULT);
        let mut entry_dom = po;
        let mut j0_use = j0;
        let mut jn_use = jn;
        let mut init_blk = NONE;
        let mut init_start: u32 = 0;
        if guard_blk != NONE {
            let g_nz = b.blocks.len() as u32;
            let g_chk = g_nz + 1;
            let fast_entry = g_nz + 2;
            let s_gnz = b.insts.len() as u32;
            let is_nz = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: i0, b: in_, c: 0 }, l0);
            self.args.truncate(0);
            let e_gchk = b.edge(g_chk, &self.args);
            let e_gexit = b.edge(ho_exit_target, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: is_nz, b: e_gchk, c: e_gexit }, l0);
            self.vblock(b, g_nz, s_gnz, b.params.len() as u32, 0, 0, po);

            fill(&mut self.imap, b.insts.len(), NONE);
            fill(&mut self.pmap, b.params.len(), NONE);
            let s_gchk = b.insts.len() as u32;
            if j0_const_in {
                j0_use = self.vconst(b, jt, raw_const(b, j0), l0);
            }
            if jn_const_in {
                jn_use = self.vconst(b, jt, raw_const(b, jn), l0);
            }
            let one_g = self.vconst(b, it, 1, l0);
            let last_i = self.vi(b, Inst { op: O_SUB, ty: it, aux: 0, a: in_, b: one_g, c: 0 }, l0);
            self.pmap[(io & ~VPARAM) as usize] = last_i;
            for x in 0..=guard_idx {
                let bk = b.blocks[self.jblk[x] as usize];
                for i in bk.start..bk.start + bk.len - 1 {
                    let nt = self.nest_remap_inst(b, b.insts[i as usize]);
                    let nv = self.vi(b, nt, b.locs[i as usize]);
                    self.imap[i as usize] = nv;
                }
            }
            let mut all_ok = self.lin_map(guard_val);
            if !guard_want {
                let one_b = self.vconst(b, T_I8, 1, l0);
                all_ok = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: all_ok, b: one_b, c: 0 }, l0);
            }
            for w in 0..nwrap {
                let wi = wraps[w];
                let wt = b.insts[wi as usize];
                let nv = self.imap[wi as usize];
                let ra = self.lin_map(wt.a);
                let rb = self.lin_map(wt.b);
                let ok_w = if wt.op == O_ADD {
                    self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: nv, b: ra, c: 0 }, l0)
                } else if wt.op == O_SHL {
                    let back = self.vi(b, Inst { op: O_LSHR, ty: wt.ty, aux: 0, a: nv, b: rb, c: 0 }, l0);
                    self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: back, b: ra, c: 0 }, l0)
                } else {
                    let hi = self.vi(b, Inst { op: O_OR, ty: wt.ty, aux: 0, a: ra, b: rb, c: 0 }, l0);
                    let lim = self.vconst(b, wt.ty, ast::pick(wt.ty == T_I64, 0xFFFF_FFFFu64, 0xFFFFu64), l0);
                    self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: hi, b: lim, c: 0 }, l0)
                };
                all_ok = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: all_ok, b: ok_w, c: 0 }, l0);
            }
            self.args.truncate(0);
            self.args.push(ast::pick(do_interchange, j0_use, i0));
            let e_fast = b.edge(fast_entry, &self.args);
            self.args.truncate(0);
            self.args.push(i0);
            let e_slow = b.edge(ho, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: all_ok, b: e_fast, c: e_slow }, l0);
            self.vblock(b, g_chk, s_gchk, b.params.len() as u32, 0, 0, g_nz);
            self.args.truncate(0);
            let e_po = b.edge(g_nz, &self.args);
            let pob = b.blocks[po as usize];
            b.insts[(pob.start + pob.len - 1) as usize].a = e_po;
            b.blocks.index_mut(ho as usize).flags |= BLOCK_TILED;
            entry_dom = g_chk;
        } else if j0_const_in || jn_const_in {
            init_blk = b.blocks.len() as u32;
            init_start = b.insts.len() as u32;
            if j0_const_in {
                j0_use = self.vconst(b, jt, raw_const(b, j0), l0);
            }
            if jn_const_in {
                jn_use = self.vconst(b, jt, raw_const(b, jn), l0);
            }
            entry_dom = init_blk;
        }
        fill(&mut self.imap, b.insts.len(), NONE);
        fill(&mut self.pmap, b.params.len(), NONE);
        if do_interchange {
            let new_ho = b.blocks.len() as u32 + (init_blk != NONE) as u32;
            let new_h = new_ho + 1;
            let new_u = new_ho + 2;
            let new_lo = new_ho + 3;
            if init_blk != NONE {
                self.args.truncate(0);
                self.args.push(j0_use);
                let e_init = b.edge(new_ho, &self.args);
                let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_init, b: 0, c: 0 }, l0);
                self.vblock(b, init_blk, init_start, b.params.len() as u32, 0, 0, po);
            }
            let j_ps = b.params.len() as u32;
            b.params.push(jt);
            let new_j = VPARAM | j_ps;
            let ho_start = b.insts.len() as u32;
            let jc = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: jcond, a: new_j, b: jn_use, c: 0 }, l0);
            self.args.truncate(0);
            self.args.push(i0);
            let e_to_h = b.edge(new_h, &self.args);
            self.args.truncate(0);
            let e_exit = b.edge(ho_exit_target, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: jc, b: e_to_h, c: e_exit }, l0);
            self.vblock(b, new_ho, ho_start, j_ps, 1, hb.flags & ~BLOCK_EPI | BLOCK_TILED, entry_dom);
            let i_ps = b.params.len() as u32;
            b.params.push(it);
            let new_i = VPARAM | i_ps;
            let h_start = b.insts.len() as u32;
            let ic = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: icond, a: new_i, b: in_, c: 0 }, l0);
            self.args.truncate(0);
            let e_to_u = b.edge(new_u, &self.args);
            let e_to_lo = b.edge(new_lo, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ic, b: e_to_u, c: e_to_lo }, l0);
            self.vblock(b, new_h, h_start, i_ps, 1, ib.flags & ~BLOCK_EPI, new_ho);
            self.pmap[(io & ~VPARAM) as usize] = new_i;
            self.pmap[(ji & ~VPARAM) as usize] = new_j;
            let u_start = b.insts.len() as u32;
            for x in 0..na {
                let bk = b.blocks[self.jblk[x] as usize];
                for i in bk.start..bk.start + bk.len - 1 {
                    let nt = self.nest_remap_inst(b, b.insts[i as usize]);
                    let nv = self.vi(b, nt, b.locs[i as usize]);
                    self.imap[i as usize] = nv;
                }
            }
            for i in ub.start..ub.start + ub.len - 1 {
                if i == j_step {
                    continue;
                }
                let nt = self.nest_remap_inst(b, b.insts[i as usize]);
                let nv = self.vi(b, nt, b.locs[i as usize]);
                self.imap[i as usize] = nv;
            }
            let one_i = self.vconst(b, it, 1, l0);
            let next_i = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: new_i, b: one_i, c: 0 }, l0);
            self.args.truncate(0);
            self.args.push(next_i);
            let e_back_h = b.edge(new_h, &self.args);
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_back_h, b: 0, c: 0 }, l0);
            self.vblock(b, new_u, u_start, b.params.len() as u32, 0, ub.flags & ~BLOCK_EPI, new_h);
            let lo_start = b.insts.len() as u32;
            let one_j = self.vconst(b, jt, 1, l0);
            let next_j = self.vi(b, Inst { op: O_ADD, ty: jt, aux: 0, a: new_j, b: one_j, c: 0 }, l0);
            self.args.truncate(0);
            self.args.push(next_j);
            let e_back_ho = b.edge(new_ho, &self.args);
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_back_ho, b: 0, c: 0 }, l0);
            self.vblock(b, new_lo, lo_start, b.params.len() as u32, 0, 0, new_ho);
            if guard_blk == NONE {
                self.args.truncate(0);
                let e_po = if init_blk != NONE {
                    b.edge(init_blk, &self.args)
                } else {
                    self.args.push(j0_use);
                    b.edge(new_ho, &self.args)
                };
                let pob = b.blocks[po as usize];
                b.insts[(pob.start + pob.len - 1) as usize].a = e_po;
            }
            return true;
        }
        // Emit 32x32 tiled 4-level nest when both row-major and column-major streams are present.
        let tile: u64 = 32;
        let t_io = b.blocks.len() as u32 + (init_blk != NONE) as u32;
        let t_ib = t_io + 1;
        let t_jo = t_io + 2;
        let t_jb = t_io + 3;
        let in_ho = t_io + 4;
        let in_pre = t_io + 5;
        let in_h = t_io + 6;
        let in_u = t_io + 7;
        let in_lo = t_io + 8;
        let t_j_latch = t_io + 9;
        let t_i_latch = t_io + 10;
        if init_blk != NONE {
            self.args.truncate(0);
            self.args.push(i0);
            let e_init = b.edge(t_io, &self.args);
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_init, b: 0, c: 0 }, l0);
            self.vblock(b, init_blk, init_start, b.params.len() as u32, 0, 0, po);
        }
        let ii_ps = b.params.len() as u32;
        b.params.push(it);
        let ii = VPARAM | ii_ps;
        let s_tio = b.insts.len() as u32;
        let c_ii = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: icond, a: ii, b: in_, c: 0 }, l0);
        self.args.truncate(0);
        let e_tib = b.edge(t_ib, &self.args);
        let e_exit = b.edge(ho_exit_target, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c_ii, b: e_tib, c: e_exit }, l0);
        self.vblock(b, t_io, s_tio, ii_ps, 1, hb.flags & ~BLOCK_EPI | BLOCK_TILED, entry_dom);
        let s_tib = b.insts.len() as u32;
        let rem_i = self.vi(b, Inst { op: O_SUB, ty: it, aux: 0, a: in_, b: ii, c: 0 }, l0);
        let c32_i = self.vconst(b, it, tile, l0);
        let full_i = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: rem_i, b: c32_i, c: 0 }, l0);
        let step_i = self.vi(b, Inst { op: O_SELECT, ty: it, aux: 0, a: full_i, b: c32_i, c: rem_i }, l0);
        let i_hi = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: ii, b: step_i, c: 0 }, l0);
        self.args.truncate(0);
        self.args.push(j0_use);
        let e_tjo = b.edge(t_jo, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_tjo, b: 0, c: 0 }, l0);
        self.vblock(b, t_ib, s_tib, b.params.len() as u32, 0, 0, t_io);
        let jj_ps = b.params.len() as u32;
        b.params.push(jt);
        let jj = VPARAM | jj_ps;
        let s_tjo = b.insts.len() as u32;
        let c_jj = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: jcond, a: jj, b: jn_use, c: 0 }, l0);
        self.args.truncate(0);
        let e_tjb = b.edge(t_jb, &self.args);
        let e_til = b.edge(t_i_latch, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c_jj, b: e_tjb, c: e_til }, l0);
        self.vblock(b, t_jo, s_tjo, jj_ps, 1, hb.flags & ~BLOCK_EPI | BLOCK_TILED, t_ib);
        let s_tjb = b.insts.len() as u32;
        let rem_j = self.vi(b, Inst { op: O_SUB, ty: jt, aux: 0, a: jn_use, b: jj, c: 0 }, l0);
        let c32_j = self.vconst(b, jt, tile, l0);
        let full_j = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: rem_j, b: c32_j, c: 0 }, l0);
        let step_j = self.vi(b, Inst { op: O_SELECT, ty: jt, aux: 0, a: full_j, b: c32_j, c: rem_j }, l0);
        let j_hi = self.vi(b, Inst { op: O_ADD, ty: jt, aux: 0, a: jj, b: step_j, c: 0 }, l0);
        self.args.truncate(0);
        self.args.push(ii);
        let e_inho = b.edge(in_ho, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_inho, b: 0, c: 0 }, l0);
        self.vblock(b, t_jb, s_tjb, b.params.len() as u32, 0, 0, t_jo);
        let ni_ps = b.params.len() as u32;
        b.params.push(it);
        let new_i = VPARAM | ni_ps;
        let s_inho = b.insts.len() as u32;
        let c_ni = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: icond, a: new_i, b: i_hi, c: 0 }, l0);
        self.args.truncate(0);
        let e_inpre = b.edge(in_pre, &self.args);
        let e_tjl = b.edge(t_j_latch, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c_ni, b: e_inpre, c: e_tjl }, l0);
        self.vblock(b, in_ho, s_inho, ni_ps, 1, hb.flags & ~BLOCK_EPI | BLOCK_TILED, t_jb);
        self.pmap[(io & ~VPARAM) as usize] = new_i;
        let s_inpre = b.insts.len() as u32;
        for x in 0..na {
            let bk = b.blocks[self.jblk[x] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let nt = self.nest_remap_inst(b, b.insts[i as usize]);
                let nv = self.vi(b, nt, b.locs[i as usize]);
                self.imap[i as usize] = nv;
            }
        }
        self.args.truncate(0);
        self.args.push(jj);
        let e_inh = b.edge(in_h, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_inh, b: 0, c: 0 }, l0);
        self.vblock(b, in_pre, s_inpre, b.params.len() as u32, 0, 0, in_ho);
        let nj_ps = b.params.len() as u32;
        b.params.push(jt);
        let new_j = VPARAM | nj_ps;
        let s_inh = b.insts.len() as u32;
        let c_nj = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: jcond, a: new_j, b: j_hi, c: 0 }, l0);
        self.args.truncate(0);
        let e_inu = b.edge(in_u, &self.args);
        let e_inlo = b.edge(in_lo, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c_nj, b: e_inu, c: e_inlo }, l0);
        self.vblock(b, in_h, s_inh, nj_ps, 1, ib.flags & ~BLOCK_EPI | BLOCK_TILED, in_pre);
        self.pmap[(ji & ~VPARAM) as usize] = new_j;
        let s_inu = b.insts.len() as u32;
        for i in ub.start..ub.start + ub.len - 1 {
            if i == j_step {
                continue;
            }
            let nt = self.nest_remap_inst(b, b.insts[i as usize]);
            let nv = self.vi(b, nt, b.locs[i as usize]);
            self.imap[i as usize] = nv;
        }
        let one_j = self.vconst(b, jt, 1, l0);
        let next_j = self.vi(b, Inst { op: O_ADD, ty: jt, aux: 0, a: new_j, b: one_j, c: 0 }, l0);
        self.args.truncate(0);
        self.args.push(next_j);
        let e_back_inh = b.edge(in_h, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_back_inh, b: 0, c: 0 }, l0);
        self.vblock(b, in_u, s_inu, b.params.len() as u32, 0, ub.flags & ~BLOCK_EPI, in_h);
        let s_inlo = b.insts.len() as u32;
        let one_i = self.vconst(b, it, 1, l0);
        let next_i = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: new_i, b: one_i, c: 0 }, l0);
        self.args.truncate(0);
        self.args.push(next_i);
        let e_back_inho = b.edge(in_ho, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_back_inho, b: 0, c: 0 }, l0);
        self.vblock(b, in_lo, s_inlo, b.params.len() as u32, 0, 0, in_ho);
        let s_tjl = b.insts.len() as u32;
        self.args.truncate(0);
        self.args.push(j_hi);
        let e_back_tjo = b.edge(t_jo, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_back_tjo, b: 0, c: 0 }, l0);
        self.vblock(b, t_j_latch, s_tjl, b.params.len() as u32, 0, 0, t_jb);
        let s_til = b.insts.len() as u32;
        self.args.truncate(0);
        self.args.push(i_hi);
        let e_back_tio = b.edge(t_io, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_back_tio, b: 0, c: 0 }, l0);
        self.vblock(b, t_i_latch, s_til, b.params.len() as u32, 0, 0, t_ib);
        if guard_blk == NONE {
            self.args.truncate(0);
            let e_po = if init_blk != NONE {
                b.edge(init_blk, &self.args)
            } else {
                self.args.push(i0);
                b.edge(t_io, &self.args)
            };
            let pob = b.blocks[po as usize];
            b.insts[(pob.start + pob.len - 1) as usize].a = e_po;
        }
        return true;
    }

    // Inserts guarded software prefetches (`O_SYS` prefetch at lookahead `dist = 24`) for indirect
    // gather/scatter loops (`a2[idx[i]]`) by splitting the loop into a prefetched main loop (`i < n - dist`)
    // and a non-prefetched scalar tail so speculative index loads stay strictly in bounds.
    pub(module) fn prefetch_indirect(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, cl: Classes) bool {
        let hb = b.blocks[h as usize];
        if (hb.flags & (BLOCK_PREFETCHED | BLOCK_EPI)) != 0 || p == NONE || hb.len != 2 || hb.param_len == 0 || hb.param_len > 8 {
            return false;
        }
        let ub = b.blocks[u as usize];
        if ub.len <= 2 || ub.len > 48 {
            return false;
        }
        let tp = term(b, p);
        let np = hb.param_len as u32;
        if tp.op != O_JMP || b.edge_target(tp.a) != h || b.edge_nargs(tp.a) != np {
            return false;
        }
        let tu = term(b, u);
        if tu.op != O_JMP || b.edge_target(tu.a) != h || b.edge_nargs(tu.a) != np {
            return false;
        }
        let mut has_ind = false;
        for i in ub.start..ub.start + ub.len - 1 {
            let m2 = b.insts[i as usize];
            if m2.op != O_LOAD && m2.op != O_STORE {
                continue;
            }
            if m2.a == VNONE || (m2.a & (VPARAM | VFLAG)) != 0 || !self.in_body(b, u, m2.a) {
                continue;
            }
            let a2 = b.insts[m2.a as usize];
            if a2.op != O_PTRADD || a2.b == VNONE || scale_of(a2) == 0 {
                continue;
            }
            let mut idx2 = a2.b;
            if (idx2 & (VPARAM | VFLAG)) == 0 && self.in_body(b, u, idx2) {
                let et = b.insts[idx2 as usize];
                if et.op == O_ZEXT || et.op == O_SEXT {
                    idx2 = et.a;
                }
            }
            if idx2 != VNONE && (idx2 & (VPARAM | VFLAG)) == 0 && self.in_body(b, u, idx2) && b.insts[idx2 as usize].op == O_LOAD {
                has_ind = true;
                break;
            }
        }
        if !has_ind {
            return false;
        }
        if !self.counted(b, h, u) || self.vne || self.vrev || self.vexit || self.vsigned {
            return false;
        }
        let iv = self.viv;
        let vn = self.vn;
        let qt = b.params[(iv & ~VPARAM) as usize];
        if qt != T_I32 && qt != T_I64 {
            return false;
        }
        let ivx = (iv & ~VPARAM) - hb.param_start;
        if !self.steps_by_one(b, h, u, iv, ivx) {
            return false;
        }
        if is_const(b, vn) && raw_const(b, vn) < 48 {
            return false;
        }
        let th = term(b, h);
        if th.op != O_BR {
            return false;
        }
        let in_edge = ast::pick(b.edge_target(th.b) == u, th.b, th.c);
        if b.edge_target(in_edge) != u || b.edge_nargs(in_edge) != 0 {
            return false;
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) == 0 {
                continue;
            }
            if t.op == O_SYS && sys_is_prefetch(t.aux) {
                return false;
            }
            if !cf_pure(b, t) {
                return false;
            }
        }
        let dist: u64 = 24;
        let mut cand_m2: [u32; 2] = [0; 2];
        let mut cand_ld1: [u32; 2] = [0; 2];
        let mut cand_write: [bool; 2] = [false; 2];
        let mut cand_ext2_op: [u8; 2] = [0; 2];
        let mut cand_ext2_ty: [u8; 2] = [0; 2];
        let mut nc: usize = 0;
        for i in ub.start..ub.start + ub.len - 1 {
            if nc >= 2 {
                break;
            }
            let m2 = b.insts[i as usize];
            if m2.op != O_LOAD && m2.op != O_STORE {
                continue;
            }
            if m2.a == VNONE || (m2.a & (VPARAM | VFLAG)) != 0 || !self.in_body(b, u, m2.a) {
                continue;
            }
            let a2 = b.insts[m2.a as usize];
            if a2.op != O_PTRADD || a2.b == VNONE || scale_of(a2) == 0 || self.defined_in(a2.a) {
                continue;
            }
            let mut idx2 = a2.b;
            let mut ext2_op: u8 = 0;
            let mut ext2_ty: u8 = 0;
            if idx2 != VNONE && (idx2 & (VPARAM | VFLAG)) == 0 && self.in_body(b, u, idx2) {
                let et = b.insts[idx2 as usize];
                if et.op == O_ZEXT || et.op == O_SEXT {
                    ext2_op = et.op;
                    ext2_ty = et.ty;
                    idx2 = et.a;
                }
            }
            if idx2 == VNONE || (idx2 & (VPARAM | VFLAG)) != 0 || !self.in_body(b, u, idx2) {
                continue;
            }
            let ld1 = b.insts[idx2 as usize];
            if ld1.op != O_LOAD || !is_int(ld1.ty) || ld1.ty == T_I128 || ld1.a == VNONE || (ld1.a & (VPARAM | VFLAG)) != 0 || !self.in_body(
                b,
                u,
                ld1.a,
            ) {
                continue;
            }
            let a1 = b.insts[ld1.a as usize];
            let sc1 = scale_of(a1);
            if a1.op != O_PTRADD || a1.b == VNONE || sc1 == 0 || self.defined_in(a1.a) {
                continue;
            }
            if ld1.c as u64 + dist * sc1 as u64 > 4095 {
                continue;
            }
            let mut idx1 = a1.b;
            if idx1 != VNONE && (idx1 & (VPARAM | VFLAG)) == 0 && self.in_body(b, u, idx1) {
                let et = b.insts[idx1 as usize];
                if et.op == O_ZEXT {
                    idx1 = et.a;
                }
            }
            if idx1 != iv {
                continue;
            }
            let mut alias_ok = true;
            for j in ub.start..ub.start + ub.len - 1 {
                if b.insts[j as usize].op == O_STORE && !self.apart(cl, j, idx2) {
                    alias_ok = false;
                    break;
                }
            }
            if !alias_ok {
                continue;
            }
            let mut dup = false;
            for k in 0..nc {
                let prev = b.insts[cand_m2[k] as usize];
                if prev.a == m2.a && prev.c == m2.c {
                    if m2.op == O_STORE {
                        cand_write[k] = true;
                    }
                    dup = true;
                    break;
                }
            }
            if dup {
                continue;
            }
            cand_m2[nc] = i;
            cand_ld1[nc] = idx2;
            cand_write[nc] = m2.op == O_STORE;
            cand_ext2_op[nc] = ext2_op;
            cand_ext2_ty[nc] = ext2_ty;
            nc += 1;
        }
        if nc == 0 {
            return false;
        }
        let l0 = b.locs[ub.start as usize];
        let pf_chk = b.blocks.len() as u32;
        let pf_h = pf_chk + 1;
        let pf_u = pf_chk + 2;
        let s_chk = b.insts.len() as u32;
        let cdist = self.vconst(b, qt, dist, l0);
        let has_main = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: vn, b: cdist, c: 0 }, l0);
        let pf_end = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: vn, b: cdist, c: 0 }, l0);
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(b.edge_arg(tp.a, q));
        }
        let e_to_pfh = b.edge(pf_h, &self.args);
        let e_to_h0 = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: has_main, b: e_to_pfh, c: e_to_h0 }, l0);
        self.vblock(b, pf_chk, s_chk, b.params.len() as u32, 0, 0, p);
        fill(&mut self.imap, b.insts.len(), NONE);
        fill(&mut self.pmap, b.params.len(), NONE);
        let pf_ps = b.params.len() as u32;
        for q in 0..np {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
            self.pmap[(hb.param_start + q) as usize] = VPARAM | pf_ps + q;
        }
        let pf_iv = VPARAM | pf_ps + ivx;
        let s_pfh = b.insts.len() as u32;
        let c_main = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: pf_iv, b: pf_end, c: 0 }, l0);
        self.args.truncate(0);
        let e_to_pfu = b.edge(pf_u, &self.args);
        for q in 0..np {
            self.args.push(VPARAM | pf_ps + q);
        }
        let e_to_tail = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c_main, b: e_to_pfu, c: e_to_tail }, l0);
        self.vblock(b, pf_h, s_pfh, pf_ps, np as u16, hb.flags | BLOCK_PREFETCHED, pf_chk);
        let s_pfu = b.insts.len() as u32;
        for i in ub.start..ub.start + ub.len - 1 {
            let nt = self.nest_remap_inst(b, b.insts[i as usize]);
            let nv = self.vi(b, nt, b.locs[i as usize]);
            self.imap[i as usize] = nv;
        }
        for c in 0..nc {
            let m2 = b.insts[cand_m2[c] as usize];
            let a2 = b.insts[m2.a as usize];
            let ld1 = b.insts[cand_ld1[c] as usize];
            let a1 = b.insts[ld1.a as usize];
            let pf_a1 = self.imap[ld1.a as usize];
            let pf_off = ld1.c + dist as u32 * scale_of(a1);
            let ld1_aux = ld1.aux & ~(MEM_VOLATILE | MEM_RANGE | MEM_NONTEMPORAL);
            let pf_val1 = self.vi(b, Inst { op: O_LOAD, ty: ld1.ty, aux: ld1_aux, a: pf_a1, b: VNONE, c: pf_off }, l0);
            let pf_idx2 = if cand_ext2_op[c] != 0 {
                self.vi(b, Inst { op: cand_ext2_op[c], ty: cand_ext2_ty[c], aux: 0, a: pf_val1, b: VNONE, c: 0 }, l0)
            } else {
                pf_val1
            };
            let mut pf_a2 = self.vi(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: a2.aux & PTR_SCALE, a: a2.a, b: pf_idx2, c: a2.c },
                l0,
            );
            if m2.c != 0 {
                pf_a2 = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: pf_a2, b: VNONE, c: m2.c }, l0);
            }
            let pf_op = ast::pick(cand_write[c], SYS_PREFETCH_W0, SYS_PREFETCH_R0);
            let _ = self.vi(b, Inst { op: O_SYS, ty: T_NONE, aux: pf_op, a: pf_a2, b: VNONE, c: VNONE }, l0);
        }
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(self.lin_map(b.edge_arg(tu.a, q)));
        }
        let e_back = b.edge(pf_h, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_back, b: 0, c: 0 }, l0);
        self.vblock(b, pf_u, s_pfu, b.params.len() as u32, 0, ub.flags, pf_h);
        self.args.truncate(0);
        let e_p = b.edge(pf_chk, &self.args);
        let pb = b.blocks[p as usize];
        b.insts[(pb.start + pb.len - 1) as usize].a = e_p;
        b.blocks.index_mut(h as usize).flags |= BLOCK_PREFETCHED;
        return true;
    }

    // Incrementalize an overlapping-prefix reduction nest (`O(n^3) -> O(n^2)`):
    // when middle loop `ho` steps `j` by `+1` from `start` or `start + 1`, and inner loop `h`
    // computes a pure additive reduction (`O_ADD` or checked `O_ADDO`, init `0`) over an immutable
    // `base[k]` for `k in start..j` whose only live-out is the final sum (and optional overflow trap),
    // carry `acc` in `ho` and replace the inner loop with a single `acc += base[j - 1]` step.
    pub(module) fn incrementalize_prefix_sum(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        h: u32,
        u: u32,
        lb_at: []u64,
        lbs: []u32,
        cl: Classes,
    ) bool {
        let ho = lparent[h as usize];
        if ho == NONE || ho == h {
            return false;
        }
        let po = preh[ho as usize];
        let pi = preh[h as usize];
        if po == NONE || pi == NONE || inner[pi as usize] != ho {
            return false;
        }
        if self.lblocks.len() != 2 && self.lblocks.len() != 3 {
            return false;
        }
        let tpi = term(b, pi);
        let tpo = term(b, po);
        if tpi.op != O_JMP || b.edge_target(tpi.a) != h || tpo.op != O_JMP || b.edge_target(tpo.a) != ho {
            return false;
        }
        let hb = b.blocks[h as usize];
        if hb.param_len != 2 {
            return false;
        }
        let th = term(b, h);
        if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(th.a) || b.insts[th.a as usize].op != O_ICMP {
            return false;
        }
        let th_tin = self.inl[b.edge_target(th.b) as usize];
        let th_fin = self.inl[b.edge_target(th.c) as usize];
        if th_tin == th_fin {
            return false;
        }
        let in_ed = ast::pick(th_tin, th.b, th.c);
        let ex_ed = ast::pick(th_tin, th.c, th.b);
        let in_blk = b.edge_target(in_ed);
        let ex_blk = b.edge_target(ex_ed);
        if in_blk == h || b.edge_nargs(in_ed) != 0 || b.blocks[in_blk as usize].param_len != 0 || inner[ex_blk as usize] != ho {
            return false;
        }
        if b.edge_nargs(ex_ed) > 1 {
            return false;
        }
        // Trace the inner body (`in_blk` alone or `in_blk -> u`), allowing at most one `O_ADDO` panic exit.
        let mut body_blks: [u32; 2] = [in_blk, NONE];
        let mut nbb: usize = 1;
        let mut panic_blk = NONE;
        let mut ov_addo = VNONE;
        let mut be_i = NONE;
        if in_blk == u {
            let tu = term(b, u);
            if tu.op == O_JMP && b.edge_target(tu.a) == h {
                be_i = tu.a;
            } else if tu.op == O_BR && (tu.a & VFLAG) != 0 {
                let tb = b.edge_target(tu.b);
                let tc = b.edge_target(tu.c);
                let pt = term(b, tb).op;
                if tc == h && (pt == O_PANIC || pt == O_UNREACHABLE) && b.blocks[tb as usize].param_len == 0 && b.edge_nargs(
                    tu.b,
                ) == 0 {
                    panic_blk = tb;
                    ov_addo = tu.a & ~VFLAG;
                    be_i = tu.c;
                } else {
                    return false;
                }
            } else {
                return false;
            }
        } else {
            if self.lblocks.len() != 3 || b.blocks[u as usize].param_len != 0 {
                return false;
            }
            let t1 = term(b, in_blk);
            if t1.op != O_BR || (t1.a & VFLAG) == 0 {
                return false;
            }
            let tb = b.edge_target(t1.b);
            let tc = b.edge_target(t1.c);
            let pt = term(b, tb).op;
            if tc != u || pt != O_PANIC && pt != O_UNREACHABLE || b.blocks[tb as usize].param_len != 0 || b.edge_nargs(
                t1.b,
            ) != 0 || b.edge_nargs(t1.c) != 0 {
                return false;
            }
            let tu = term(b, u);
            if tu.op != O_JMP || b.edge_target(tu.a) != h {
                return false;
            }
            panic_blk = tb;
            ov_addo = t1.a & ~VFLAG;
            be_i = tu.a;
            body_blks[1] = u;
            nbb = 2;
        }
        if nbb + 1 != self.lblocks.len() {
            return false;
        }
        // Header must be pure and test `k_iv < j_iv` (`C_SLT` or `C_ULT`).
        for i in hb.start..hb.start + hb.len - 1 {
            if !cf_pure(b, b.insts[i as usize]) {
                return false;
            }
        }
        let ci = b.insts[th.a as usize];
        let p_stay = ast::pick(th_tin, ci.aux, opposite(ci.aux));
        let (kv, jv, stay_k) = if self.defined_in(ci.a) && !self.defined_in(ci.b) {
            (ci.a, ci.b, p_stay)
        } else if self.defined_in(ci.b) && !self.defined_in(ci.a) {
            (ci.b, ci.a, mirror(p_stay))
        } else {
            return false;
        };
        if stay_k != C_SLT && stay_k != C_ULT || !self.header_param(kv) {
            return false;
        }
        let hob = b.blocks[ho as usize];
        if (jv & VPARAM) == 0 || (jv & VFLAG) != 0 || (jv & ~VPARAM) < hob.param_start || (jv & ~VPARAM) >= hob.param_start + hob.param_len as u32 {
            return false;
        }
        let q_k = (kv & ~VPARAM) - hb.param_start;
        let q_acc: u32 = 1 - q_k;
        let acc_iv = VPARAM | hb.param_start + q_acc;
        let k_ty = b.params[(hb.param_start + q_k) as usize];
        let acc_ty = b.params[(hb.param_start + q_acc) as usize];
        if k_ty != T_I32 && k_ty != T_I64 || !is_int(acc_ty) || acc_ty == T_I128 {
            return false;
        }
        let start_v = b.edge_arg(tpi.a, q_k);
        let acc0 = b.edge_arg(tpi.a, q_acc);
        if !is_const(b, acc0) || raw_const(b, acc0) != 0 {
            return false;
        }
        // Check `k_next = k + 1` and `acc_next = acc + elem` (with optional `O_ADDO` matching `ov_addo`).
        let k_next = b.edge_arg(be_i, q_k);
        let acc_next = b.edge_arg(be_i, q_acc);
        if k_next == VNONE || (k_next & (VPARAM | VFLAG)) != 0 || !self.defined_in(k_next) || acc_next == VNONE || (acc_next & (VPARAM | VFLAG)) != 0 || !self.defined_in(
            acc_next,
        ) {
            return false;
        }
        let kt = b.insts[k_next as usize];
        if kt.op != O_ADD && kt.op != O_ADDO || !(kt.a == kv && is_const(b, kt.b) && raw_const(b, kt.b) == 1 || kt.b == kv && is_const(
            b,
            kt.a,
        ) && raw_const(b, kt.a) == 1) {
            return false;
        }
        if kt.op == O_ADDO && ov_addo == k_next {
            return false;
        }
        let at_i = b.insts[acc_next as usize];
        let is_checked = at_i.op == O_ADDO;
        if at_i.op != O_ADD && !is_checked {
            return false;
        }
        if is_checked && ov_addo != acc_next || !is_checked && ov_addo != VNONE {
            return false;
        }
        let elem_v = if at_i.a == acc_iv {
            at_i.b
        } else if at_i.b == acc_iv {
            at_i.a
        } else {
            return false;
        };
        if elem_v == VNONE || (elem_v & (VPARAM | VFLAG)) != 0 || !self.defined_in(elem_v) {
            return false;
        }
        // Inspect every instruction in the inner body: require pure ops + exactly one non-volatile `O_LOAD`.
        let mut ld_idx = NONE;
        for bi in 0..nbb {
            let bk = b.blocks[body_blks[bi] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 {
                    if ld_idx != NONE {
                        return false;
                    }
                    ld_idx = i;
                } else if t.op == O_ADDO && i == acc_next {
                    continue;
                } else if !cf_pure(b, t) {
                    return false;
                }
            }
        }
        if ld_idx == NONE {
            return false;
        }
        // Verify `elem_v` is `ld_idx` (or `O_ZEXT`/`O_SEXT` of `ld_idx`), and `ld_idx` loads `ptradd(base, k_iv, scale, off)`.
        let mut elem_ext_op: u8 = 0;
        let ld_check = if elem_v == ld_idx {
            ld_idx
        } else {
            let et = b.insts[elem_v as usize];
            if (et.op == O_ZEXT || et.op == O_SEXT) && et.a == ld_idx {
                elem_ext_op = et.op;
                ld_idx
            } else {
                return false;
            }
        };
        let ld_inst = b.insts[ld_check as usize];
        if ld_inst.a == VNONE || (ld_inst.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(ld_inst.a) {
            return false;
        }
        let pa_inst = b.insts[ld_inst.a as usize];
        if pa_inst.op != O_PTRADD || pa_inst.a == VNONE || pa_inst.b == VNONE {
            return false;
        }
        let base_v = pa_inst.a;
        let mut idx_ext_op: u8 = 0;
        let mut idx_ext_ty: u8 = T_NONE;
        if pa_inst.b != kv {
            if (pa_inst.b & (VPARAM | VFLAG)) != 0 || !self.defined_in(pa_inst.b) {
                return false;
            }
            let ie = b.insts[pa_inst.b as usize];
            if (ie.op == O_ZEXT || ie.op == O_SEXT) && ie.a == kv {
                idx_ext_op = ie.op;
                idx_ext_ty = ie.ty;
            } else {
                return false;
            }
        }
        // Check that `acc_iv` is the ONLY live-out of inner loop `h`.
        if b.edge_nargs(ex_ed) == 1 && b.edge_arg(ex_ed, 0) != acc_iv {
            return false;
        }
        let mut acc_direct_uses = Vector::<u32>::new();
        for k in 0..b.blocks.len() {
            if self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[i as usize], &mut self.uses);
                for qi in 0..self.uses.len() {
                    let v = self.uses[qi];
                    if v == VNONE || !self.defined_in(v) {
                        continue;
                    }
                    if v != acc_iv {
                        return false;
                    }
                    acc_direct_uses.push(i);
                }
            }
        }
        // Build outer loop `ho` block membership set and find unique outer latch `uo`.
        let nb = b.blocks.len();
        let mut in_ho = Vector::<bool>::new();
        in_ho.resize_default(nb);
        let ro = lb_at[ho as usize];
        for q in (ro >> 32) as u32..ro as u32 {
            in_ho[lbs[q as usize] as usize] = true;
        }
        for q in 0..self.lblocks.len() {
            in_ho[self.lblocks[q] as usize] = true;
        }
        let mut uo = NONE;
        let mut be_o = NONE;
        let mut ho_preds: u32 = 0;
        for k in 0..nb as u32 {
            b.succ_edges(term(b, k), &mut self.edges);
            for ei in 0..self.edges.len() {
                let ed = self.edges[ei];
                if b.edge_target(ed) != ho {
                    continue;
                }
                ho_preds += 1;
                if k == po {
                    continue;
                }
                if !in_ho[k as usize] || uo != NONE {
                    return false;
                }
                uo = k;
                be_o = ed;
            }
        }
        if ho_preds != 2 || uo == NONE || be_o == NONE {
            return false;
        }
        // Verify `base_v` and `start_v` are invariant in outer loop `ho`.
        let in_outer_v = |v: Value, ih: &Vector<bool>| {
            if v == VNONE || (v & VFLAG) != 0 {
                return false;
            }
            if (v & VPARAM) != 0 {
                let p_i = (v & ~VPARAM) as usize;
                return p_i < self.powner.len() && self.powner[p_i] != NONE && ih[self.powner[p_i] as usize];
            }
            return v as usize < self.owner.len() && self.owner[v as usize] != NONE && ih[self.owner[v as usize] as usize];
        };
        if in_outer_v(base_v, &in_ho) || in_outer_v(start_v, &in_ho) {
            return false;
        }
        // Verify outer IV `jv` starts at `start_v` (case 0) or `start_v + 1` (case 1) and steps by `+1`.
        let q_j = (jv & ~VPARAM) - hob.param_start;
        if b.params[(hob.param_start + q_j) as usize] != k_ty {
            return false;
        }
        let j_init = b.edge_arg(tpo.a, q_j);
        let j_next = b.edge_arg(be_o, q_j);
        if j_next == VNONE || (j_next & (VPARAM | VFLAG)) != 0 || !in_outer_v(j_next, &in_ho) {
            return false;
        }
        let jnt = b.insts[j_next as usize];
        if jnt.op != O_ADD && jnt.op != O_ADDO || !(jnt.a == jv && is_const(b, jnt.b) && raw_const(b, jnt.b) == 1 || jnt.b == jv && is_const(
            b,
            jnt.a,
        ) && raw_const(b, jnt.a) == 1) {
            return false;
        }
        let mut is_start_plus_one = false;
        let same_start = j_init == start_v || is_const(b, j_init) && is_const(b, start_v) && raw_const(b, j_init) == raw_const(
            b,
            start_v,
        );
        if !same_start {
            if is_const(b, j_init) && is_const(b, start_v) {
                let s0 = raw_const(b, start_v);
                let j0 = raw_const(b, j_init);
                let w = type_bits(k_ty, ptr);
                let max_u = mask_of(w);
                if (s0 & max_u) != max_u && (s0 + 1 & max_u) == (j0 & max_u) {
                    is_start_plus_one = true;
                }
            } else if j_init != VNONE && (j_init & (VPARAM | VFLAG)) == 0 {
                let ji = b.insts[j_init as usize];
                if (ji.op == O_ADD || ji.op == O_ADDO) && (ji.a == start_v && is_const(b, ji.b) && raw_const(b, ji.b) == 1 || ji.b == start_v && is_const(
                    b,
                    ji.a,
                ) && raw_const(b, ji.a) == 1) {
                    is_start_plus_one = true;
                }
            }
            if !is_start_plus_one {
                return false;
            }
        }
        // Verify no store/call in outer loop `ho` (outside inner loop `h`) aliases `ld_idx`.
        for k in 0..nb {
            if !in_ho[k] || self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            let tk = b.insts[(bk.start + bk.len - 1) as usize].op;
            let is_trap_blk = (bk.flags & BLOCK_COLD) != 0 && (tk == O_UNREACHABLE || tk == O_PANIC);
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if !writes_memory(t) {
                    continue;
                }
                if is_trap_blk {
                    continue;
                }
                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && self.apart(cl, ld_idx, i) {
                    continue;
                }
                return false;
            }
        }
        // Verify EVERY path from `ho` to outer latch `uo` passes through `pi` (no `continue` skipping `h`),
        // and `ex_blk` cannot loop back to `pi` without returning to `ho`.
        let mut vis = Vector::<bool>::new();
        vis.resize_default(nb);
        let mut stk = Vector::<u32>::new();
        b.succ_edges(term(b, ho), &mut self.edges);
        for ei in 0..self.edges.len() {
            let s = b.edge_target(self.edges[ei]);
            if in_ho[s as usize] && s != ho && s != pi {
                vis[s as usize] = true;
                stk.push(s);
            }
        }
        while stk.len() != 0 {
            let cur = stk.pop().unwrap();
            if cur == uo {
                return false;
            }
            b.succ_edges(term(b, cur), &mut self.edges);
            for ei in 0..self.edges.len() {
                let s = b.edge_target(self.edges[ei]);
                if !in_ho[s as usize] || s == pi || s == ho || self.inl[s as usize] {
                    continue;
                }
                if !vis[s as usize] {
                    vis[s as usize] = true;
                    stk.push(s);
                }
            }
        }
        // Check `ex_blk` cannot reach `pi` inside `ho` without going through `ho`.
        fill(&mut vis, nb, false);
        stk.truncate(0);
        vis[ex_blk as usize] = true;
        stk.push(ex_blk);
        while stk.len() != 0 {
            let cur = stk.pop().unwrap();
            b.succ_edges(term(b, cur), &mut self.edges);
            for ei in 0..self.edges.len() {
                let s = b.edge_target(self.edges[ei]);
                if s == pi {
                    return false;
                }
                if !in_ho[s as usize] || s == ho || self.inl[s as usize] {
                    continue;
                }
                if !vis[s as usize] {
                    vis[s as usize] = true;
                    stk.push(s);
                }
            }
        }
        // All checks passed: transform outer loop `ho` to carry `acc_outer` and replace inner loop `h`!
        let ni_old = b.insts.len();
        let npar_old = b.params.len();
        let old_p0 = hob.param_start;
        let old_np = hob.param_len as u32;
        let new_p0 = b.params.len() as u32;
        for q in 0..old_np {
            let pt = b.params[(old_p0 + q) as usize];
            b.params.push(pt);
        }
        b.params.push(acc_ty);
        let acc_outer = VPARAM | new_p0 + old_np;
        let jv_new = VPARAM | new_p0 + q_j;
        b.blocks.index_mut(ho as usize).param_start = new_p0;
        b.blocks.index_mut(ho as usize).param_len = (old_np + 1) as u16;
        // Remap old `ho` params to `new_p0 + q` across the body.
        let mut pmap = Vector::<Value>::new();
        fill(&mut pmap, ni_old + npar_old, NONE);
        for q in 0..old_np {
            pmap[ni_old + (old_p0 + q) as usize] = VPARAM | new_p0 + q;
        }
        let mut es2 = Vector::<u32>::new();
        for k in 0..nb {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = piv_mapped(b, b.insts[i as usize], &pmap, ni_old, npar_old, &mut es2);
                b.insts[i as usize] = t;
            }
        }
        // Create pre-entry block `po_new` to pass `acc_init = 0` into `ho`.
        let none_tys: []u8 = [];
        let po_loc = b.blocks[po as usize].start + b.blocks[po as usize].len - 1;
        let po_new = b.add_block(none_tys);
        push_count(b, po);
        b.begin(po_new);
        let acc_init = b.push_at(iconst_of(acc_ty, 0), po_loc);
        b.blocks.index_mut(po_new as usize).len += 1;
        let mut po_args = Vector::<Value>::with_capacity(old_np as usize + 1);
        for q in 0..old_np {
            po_args.push(b.edge_arg(tpo.a, q));
        }
        po_args.push(acc_init);
        let e_po_ho = b.edge(ho, &po_args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_po_ho, b: 0, c: 0 }, po_loc);
        b.blocks.index_mut(po_new as usize).len += 1;
        let e_po_new = b.edge(po_new, []);
        b.insts[po_loc as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_po_new, b: 0, c: 0 };
        // Build `step_blk` (replacing inner loop `h`) computing `acc_res`.
        let pi_loc = b.blocks[pi as usize].start + b.blocks[pi as usize].len - 1;
        let step_blk = b.add_block(none_tys);
        push_count(b, pi);
        let acc_res = if is_start_plus_one {
            // Case S1 (`j_init == start + 1`): unconditionally compute `acc_outer + base[j - 1]`.
            b.begin(step_blk);
            let one = b.push_at(iconst_of(k_ty, 1), pi_loc);
            b.blocks.index_mut(step_blk as usize).len += 1;
            let jm1 = b.push_at(bin(O_SUB, k_ty, jv_new, one), pi_loc);
            b.blocks.index_mut(step_blk as usize).len += 1;
            let idx_v = if idx_ext_op != 0 {
                let ev = b.push_at(Inst { op: idx_ext_op, ty: idx_ext_ty, aux: 0, a: jm1, b: VNONE, c: VNONE }, pi_loc);
                b.blocks.index_mut(step_blk as usize).len += 1;
                ev
            } else {
                jm1
            };
            let addr = b.push_at(
                Inst { op: O_PTRADD, ty: T_PTR, aux: pa_inst.aux, a: base_v, b: idx_v, c: pa_inst.c },
                pi_loc,
            );
            b.blocks.index_mut(step_blk as usize).len += 1;
            let ld = b.push_at(
                Inst { op: O_LOAD, ty: ld_inst.ty, aux: ld_inst.aux, a: addr, b: VNONE, c: ld_inst.c },
                pi_loc,
            );
            b.blocks.index_mut(step_blk as usize).len += 1;
            let ev2 = if elem_ext_op != 0 {
                let w = b.push_at(Inst { op: elem_ext_op, ty: acc_ty, aux: 0, a: ld, b: VNONE, c: VNONE }, pi_loc);
                b.blocks.index_mut(step_blk as usize).len += 1;
                w
            } else {
                ld
            };
            let sum = b.push_at(Inst { op: at_i.op, ty: acc_ty, aux: at_i.aux, a: acc_outer, b: ev2, c: 0 }, pi_loc);
            b.blocks.index_mut(step_blk as usize).len += 1;
            let ex_new = if b.edge_nargs(ex_ed) == 1 {
                let one_a: [Value; 1] = [sum];
                b.edge(ex_blk, one_a[0..1])
            } else {
                b.edge(ex_blk, [])
            };
            if is_checked {
                let e_pan = b.edge(panic_blk, []);
                let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: VFLAG | sum, b: e_pan, c: ex_new }, pi_loc);
            } else {
                let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: ex_new, b: 0, c: 0 }, pi_loc);
            }
            b.blocks.index_mut(step_blk as usize).len += 1;
            sum
        } else {
            // Case S0 (`j_init == start`): skip load/add when `j == start`, else compute `acc_outer + base[j - 1]`.
            let do_blk = b.add_block(none_tys);
            push_count(b, pi);
            let jtys: [u8; 1] = [acc_ty];
            let join_blk = b.add_block(jtys[0..1]);
            push_count(b, pi);
            let jp = VPARAM | b.blocks[join_blk as usize].param_start;
            b.begin(step_blk);
            let is_first = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: jv_new, b: start_v, c: VNONE }, pi_loc);
            b.blocks.index_mut(step_blk as usize).len += 1;
            let j_skip_a: [Value; 1] = [acc_outer];
            let e_skip = b.edge(join_blk, j_skip_a[0..1]);
            let e_do = b.edge(do_blk, []);
            let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: is_first, b: e_skip, c: e_do }, pi_loc);
            b.blocks.index_mut(step_blk as usize).len += 1;
            b.begin(do_blk);
            let one = b.push_at(iconst_of(k_ty, 1), pi_loc);
            b.blocks.index_mut(do_blk as usize).len += 1;
            let jm1 = b.push_at(bin(O_SUB, k_ty, jv_new, one), pi_loc);
            b.blocks.index_mut(do_blk as usize).len += 1;
            let idx_v = if idx_ext_op != 0 {
                let ev = b.push_at(Inst { op: idx_ext_op, ty: idx_ext_ty, aux: 0, a: jm1, b: VNONE, c: VNONE }, pi_loc);
                b.blocks.index_mut(do_blk as usize).len += 1;
                ev
            } else {
                jm1
            };
            let addr = b.push_at(
                Inst { op: O_PTRADD, ty: T_PTR, aux: pa_inst.aux, a: base_v, b: idx_v, c: pa_inst.c },
                pi_loc,
            );
            b.blocks.index_mut(do_blk as usize).len += 1;
            let ld = b.push_at(
                Inst { op: O_LOAD, ty: ld_inst.ty, aux: ld_inst.aux, a: addr, b: VNONE, c: ld_inst.c },
                pi_loc,
            );
            b.blocks.index_mut(do_blk as usize).len += 1;
            let ev2 = if elem_ext_op != 0 {
                let w = b.push_at(Inst { op: elem_ext_op, ty: acc_ty, aux: 0, a: ld, b: VNONE, c: VNONE }, pi_loc);
                b.blocks.index_mut(do_blk as usize).len += 1;
                w
            } else {
                ld
            };
            let sum = b.push_at(Inst { op: at_i.op, ty: acc_ty, aux: at_i.aux, a: acc_outer, b: ev2, c: 0 }, pi_loc);
            b.blocks.index_mut(do_blk as usize).len += 1;
            let j_do_a: [Value; 1] = [sum];
            let e_jdo = b.edge(join_blk, j_do_a[0..1]);
            if is_checked {
                let e_pan = b.edge(panic_blk, []);
                let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: VFLAG | sum, b: e_pan, c: e_jdo }, pi_loc);
            } else {
                let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_jdo, b: 0, c: 0 }, pi_loc);
            }
            b.blocks.index_mut(do_blk as usize).len += 1;
            b.begin(join_blk);
            let ex_new = if b.edge_nargs(ex_ed) == 1 {
                let one_a: [Value; 1] = [jp];
                b.edge(ex_blk, one_a[0..1])
            } else {
                b.edge(ex_blk, [])
            };
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: ex_new, b: 0, c: 0 }, pi_loc);
            b.blocks.index_mut(join_blk as usize).len += 1;
            jp
        };
        // Retarget `pi -> step_blk`.
        let e_pi_step = b.edge(step_blk, []);
        b.insts[pi_loc as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_pi_step, b: 0, c: 0 };
        // Update outer backedge `be_o` in `uo` to pass `acc_res` as the new `acc_outer` param.
        let mut beo_args = Vector::<Value>::with_capacity(old_np as usize + 1);
        for q in 0..old_np {
            beo_args.push(b.edge_arg(be_o, q));
        }
        beo_args.push(acc_res);
        let be_o_new = b.edge(ho, &beo_args);
        let uob = b.blocks[uo as usize];
        let uo_ti = (uob.start + uob.len - 1) as usize;
        let tuo = b.insts[uo_ti];
        if tuo.op == O_JMP {
            b.insts.index_mut(uo_ti).a = be_o_new;
        } else if tuo.op == O_BR && tuo.b == be_o {
            b.insts.index_mut(uo_ti).b = be_o_new;
        } else if tuo.op == O_BR && tuo.c == be_o {
            b.insts.index_mut(uo_ti).c = be_o_new;
        }
        // Replace any direct outside-`h` uses of `acc_iv` with `acc_res`.
        for qi in 0..acc_direct_uses.len() {
            let inst_i = acc_direct_uses[qi];
            let mut ti = b.insts[inst_i as usize];
            let f = op_form(ti.op);
            if lv::operand_a(f) && ti.a == acc_iv {
                ti.a = acc_res;
            }
            if lv::operand_b(f) && ti.b == acc_iv {
                ti.b = acc_res;
            }
            if lv::operand_c(f) && ti.c == acc_iv {
                ti.c = acc_res;
            }
            b.insts[inst_i as usize] = ti;
            if f == F_CALL || f == F_CALLIND {
                for q in ti.c..ti.c + ti.aux as u32 {
                    if b.pool[q as usize] == acc_iv {
                        b.pool[q as usize] = acc_res;
                    }
                }
            } else if f == F_VOP {
                for q in ti.a..ti.a + ti.b {
                    if b.pool[q as usize] == acc_iv {
                        b.pool[q as usize] = acc_res;
                    }
                }
            }
            b.succ_edges(ti, &mut es2);
            for ei in 0..es2.len() {
                let ed = es2[ei];
                for q in 0..b.edge_nargs(ed) {
                    if b.edge_arg(ed, q) == acc_iv {
                        b.pool[(ed + 2 + q) as usize] = acc_res;
                    }
                }
            }
        }
        while self.inl.len() < b.blocks.len() {
            self.inl.push(false);
        }
        while self.owner.len() < b.insts.len() {
            self.owner.push(NONE);
        }
        while self.powner.len() < b.params.len() {
            self.powner.push(NONE);
        }
        return true;
    }
}
