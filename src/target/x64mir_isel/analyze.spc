// x86-64 MIR isel pre-lowering analysis, comparisons, entry ABI, and overflow lowering.
import lir::ir as *;
import lir::ir as ir;
import codegen::live as lv;
import codegen::abi as ab;
import codegen::place as place;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import target::sysv as cc;
import target::win64 as w64;
import ast::ast as ast;
import ir::core as core;
import target::x64mir_isel::core as *;

extend Isel {
    pub(module) fn analyze(self: &mut Self, cr: &place::Core, cfg: &m::MirCfg) {
        // Phase 1: map definitions to blocks, count uses, and detect return/call SROA slots.
        let b = cr.b();
        let ni = b.insts.len();
        let mut def_blk = Vector::<u32>::new();
        fill(&mut def_blk, ni, NONE);
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                def_blk[i as usize] = k;
            }
        }
        let has_carry = cr.lv.carry.len() == ni;
        if has_carry {
            for i in 0..ni {
                let cy = cr.lv.carry[i];
                if cy == lv::CARRY_PART || cy == lv::CARRY_JOIN && cr.lv.pfold[i] {
                    self.skip_inst[i] = true;
                }
            }
        }
        let mut br_sel_uses = Vector::<u32>::new();
        fill(&mut br_sel_uses, ni, 0);
        let mut param_def_blk = Vector::<u32>::new();
        fill(&mut param_def_blk, b.params.len(), NONE);
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for pi in bk.param_start..bk.param_start + bk.param_len as u32 {
                param_def_blk[pi as usize] = k;
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_BR && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && !edge_uses_val(b, t, t.a) {
                    br_sel_uses[t.a as usize] += 1;
                } else if t.op == O_SELECT && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && t.b != t.a && t.c != t.a {
                    br_sel_uses[t.a as usize] += 1;
                }
                self.tmp_uses.truncate(0);
                lv::each_use(b, t, &mut self.tmp_uses);
                for u in 0..self.tmp_uses.len() {
                    let v = self.tmp_uses[u];
                    if v == VNONE {
                        continue;
                    }
                    if (v & VPARAM) != 0 {
                        let pi = (v & ~VPARAM) as usize;
                        if pi < self.param_last_use.len() && param_def_blk[pi] != 0 {
                            if param_def_blk[pi] == k && !is_terminator(t.op) {
                                if self.param_last_use[pi] != NONE {
                                    self.param_last_use[pi] = i;
                                }
                            } else if param_def_blk[pi] == k && (t.op == O_BR && t.a == v && !edge_uses_val(b, t, v) || t.op == O_RET || t.op == O_SWITCH && t.a == v && !edge_uses_val(
                                b,
                                t,
                                v,
                            )) {
                                if self.param_last_use[pi] != NONE {
                                    self.param_last_use[pi] = i;
                                }
                            } else {
                                self.param_last_use[pi] = NONE;
                            }
                        }
                        continue;
                    }
                    if (v & VFLAG) != 0 {
                        self.flag_uses[(v & ~VFLAG) as usize] += 1;
                        continue;
                    }
                    self.use_cnt[v as usize] += 1;
                    if def_blk[v as usize] == k && !is_terminator(t.op) {
                        if self.last_use[v as usize] != NONE {
                            self.last_use[v as usize] = i;
                        }
                    } else if def_blk[v as usize] == k && (t.op == O_BR && t.a == v && !edge_uses_val(b, t, v) || t.op == O_RET || t.op == O_SWITCH && t.a == v && !edge_uses_val(
                        b,
                        t,
                        v,
                    )) {
                        if self.last_use[v as usize] != NONE {
                            self.last_use[v as usize] = i;
                        }
                    } else {
                        self.last_use[v as usize] = NONE;
                    }
                }
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_OR && t.op != O_ADD && t.op != O_XOR {
                    continue;
                }
                let rot = lv::rotate_of(b, i);
                if rot.x == VNONE || rot.y != rot.x {
                    continue;
                }
                if (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && def_blk[t.a as usize] == k && def_blk[t.b as usize] == k && self.use_cnt[t.a as usize] == 1 && self.use_cnt[t.b as usize] == 1 {
                    self.skip_inst[t.a as usize] = true;
                    self.skip_inst[t.b as usize] = true;
                    if rot.amt != VNONE && rot.src != VNONE && rot.src != rot.amt && (rot.src & (VPARAM | VFLAG)) == 0 && def_blk[rot.src as usize] == k && self.use_cnt[rot.src as usize] == 1 {
                        self.skip_inst[rot.src as usize] = true;
                    }
                }
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_ICMP || t.aux != C_EQ && t.aux != C_NE {
                    continue;
                }
                let ty = b.type_of(t.a);
                let bits = type_bits(ty, 8);
                let mut imm: i32 = 0;
                let mut and_v = VNONE;
                if imm32_of(b, t.b, bits, &mut imm) && imm == 0 {
                    and_v = t.a;
                } else if imm32_of(b, t.a, bits, &mut imm) && imm == 0 {
                    and_v = t.b;
                }
                if and_v != VNONE && (and_v & (VPARAM | VFLAG)) == 0 && def_blk[and_v as usize] == k && self.use_cnt[and_v as usize] == 1 && !self.skip_inst[and_v as usize] {
                    let at = b.insts[and_v as usize];
                    if cfg.cpu.sse41 && at.op == O_VOP && (at.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_REDUCE_OR as u32 && at.b == 1 {
                        let vx = b.pool[at.a as usize];
                        let vty = b.type_of(vx);
                        if is_vec(vty) && xsimd::in_reg_of(cfg.cpu, vty) && (type_bytes(vty, 8) == 16 || type_bytes(
                            vty,
                            8,
                        ) == 32) {
                            self.ptest_src[i as usize] = vx;
                            self.skip_inst[and_v as usize] = true;
                            continue;
                        }
                    }
                    if at.op == O_AND && at.ty == ty {
                        self.skip_inst[and_v as usize] = true;
                        if bits == 32 || bits == 64 {
                            let mut sv = VNONE;
                            let mut is_shl = false;
                            let mut c1: u64 = 0;
                            if lv::const_of(b, at.b, &mut c1) && c1 == 1u64 {
                                sv = at.a;
                            } else if lv::const_of(b, at.a, &mut c1) && c1 == 1u64 {
                                sv = at.b;
                            } else {
                                if (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && def_blk[at.b as usize] == k && self.use_cnt[at.b as usize] == 1 && !self.skip_inst[at.b as usize] && b.insts[at.b as usize].op == O_SHL && b.insts[at.b as usize].ty == ty && lv::const_of(
                                    b,
                                    b.insts[at.b as usize].a,
                                    &mut c1,
                                ) && c1 == 1u64 {
                                    sv = at.b;
                                    is_shl = true;
                                } else if (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && def_blk[at.a as usize] == k && self.use_cnt[at.a as usize] == 1 && !self.skip_inst[at.a as usize] && b.insts[at.a as usize].op == O_SHL && b.insts[at.a as usize].ty == ty && lv::const_of(
                                    b,
                                    b.insts[at.a as usize].a,
                                    &mut c1,
                                ) && c1 == 1u64 {
                                    sv = at.a;
                                    is_shl = true;
                                }
                            }
                            if sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && def_blk[sv as usize] == k && self.use_cnt[sv as usize] == 1 && !self.skip_inst[sv as usize] {
                                let st = b.insts[sv as usize];
                                let ok_op = if is_shl {
                                    st.op == O_SHL
                                } else {
                                    st.op == O_LSHR || st.op == O_ASHR
                                };
                                if ok_op && st.ty == ty {
                                    let mut sh_c: u64 = 0;
                                    if lv::const_of(b, st.b, &mut sh_c) {
                                        if sh_c < bits as u64 {
                                            self.skip_inst[sv as usize] = true;
                                        }
                                    } else {
                                        self.skip_inst[sv as usize] = true;
                                        let mask_k = (bits - 1) as u64;
                                        let mut cur = st.b;
                                        for _step in 0..3 {
                                            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 || def_blk[cur as usize] != k || self.use_cnt[cur as usize] != 1 || self.skip_inst[cur as usize] {
                                                break;
                                            }
                                            let ct2 = b.insts[cur as usize];
                                            let mut mk: u64 = 0;
                                            if ct2.op == O_AND && lv::const_of(b, ct2.b, &mut mk) && mk == mask_k {
                                                self.skip_inst[cur as usize] = true;
                                                cur = ct2.a;
                                            } else if ct2.op == O_AND && lv::const_of(b, ct2.a, &mut mk) && mk == mask_k {
                                                self.skip_inst[cur as usize] = true;
                                                cur = ct2.b;
                                            } else if ct2.op == O_ZEXT && type_bits(b.type_of(ct2.a), 8) >= 32 {
                                                self.skip_inst[cur as usize] = true;
                                                cur = ct2.a;
                                            } else {
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Phase 2: match arithmetic/bitfield/SIMD idioms (`lea`, `bt`, `bsr`, `ptest`,
        // `addsub`, EVEX broadcast, AVX-512 `k1` compares, and paired widening muls).
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || self.skip_inst[i as usize] || t.ty == T_I128 || is_vec(
                    t.ty,
                ) {
                    continue;
                }
                let bits = type_bits(t.ty, 8);
                if bits != 32 && bits != 64 {
                    continue;
                }
                let mut kk: u64 = 0;
                if lv::const_of(b, t.b, &mut kk) {
                    continue;
                }
                let mask: u64 = bits as u64 - 1;
                let mut cur = t.b;
                let mut cast_i: u32 = NONE;
                if cur != VNONE && (cur & (VPARAM | VFLAG)) == 0 && def_blk[cur as usize] == k && self.use_cnt[cur as usize] == 1 && !self.skip_inst[cur as usize] {
                    let ct = b.insts[cur as usize];
                    if ct.op == O_ZEXT || ct.op == O_TRUNC {
                        cast_i = cur;
                        cur = ct.a;
                    }
                }
                if cur != VNONE && (cur & (VPARAM | VFLAG)) == 0 && def_blk[cur as usize] == k && self.use_cnt[cur as usize] == 1 && !self.skip_inst[cur as usize] {
                    let at = b.insts[cur as usize];
                    if at.op == O_AND {
                        let mut mc: u64 = 0;
                        let mb = lv::const_of(b, at.b, &mut mc) && (mc & mask) == mask;
                        let ma = !mb && lv::const_of(b, at.a, &mut mc) && (mc & mask) == mask;
                        if mb || ma {
                            let base_v = if mb {
                                at.a
                            } else {
                                at.b
                            };
                            let base_live = (base_v & (VPARAM | VFLAG)) != 0 || !self.skip_inst[base_v as usize];
                            if base_v != VNONE && (base_v & VFLAG) == 0 && base_live && type_bits(b.type_of(base_v), 8) >= 8 {
                                self.skip_inst[cur as usize] = true;
                                if cast_i != NONE {
                                    self.skip_inst[cast_i as usize] = true;
                                }
                                if (base_v & (VPARAM | VFLAG)) == 0 && def_blk[base_v as usize] == k && self.use_cnt[base_v as usize] == 1 && !self.skip_inst[base_v as usize] && b.insts[base_v as usize].op == O_ZEXT {
                                    let inner = b.insts[base_v as usize].a;
                                    let inner_live = inner != VNONE && (inner & VFLAG) == 0 && ((inner & VPARAM) != 0 || !self.skip_inst[inner as usize]);
                                    if inner_live && type_bits(b.type_of(inner), 8) >= 8 {
                                        self.skip_inst[base_v as usize] = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if cfg.cpu.bmi1 {
            for q in 0..cr.lv.order.len() {
                let k = cr.lv.order[q];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op != O_AND && t.op != O_XOR || self.skip_inst[i as usize] || type_bits(t.ty, 8) < 32 || t.ty == T_I128 || is_vec(
                        t.ty,
                    ) {
                        continue;
                    }
                    let (bkind, bs, _) = lv::bls_parts(b, t);
                    if bkind != 0 && (bs & (VPARAM | VFLAG)) == 0 && self.use_cnt[bs as usize] == 1 && def_blk[bs as usize] == k && !self.skip_inst[bs as usize] {
                        self.skip_inst[bs as usize] = true;
                        continue;
                    }
                    if t.op == O_AND {
                        let na = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_NOT && self.use_cnt[t.a as usize] == 1 && def_blk[t.a as usize] == k && !self.skip_inst[t.a as usize];
                        let nb = !na && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_NOT && self.use_cnt[t.b as usize] == 1 && def_blk[t.b as usize] == k && !self.skip_inst[t.b as usize];
                        if na {
                            self.skip_inst[t.a as usize] = true;
                        } else if nb {
                            self.skip_inst[t.b as usize] = true;
                        }
                    }
                }
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_BR && t.op != O_SELECT {
                    continue;
                }
                let cond = t.a;
                if cond == VNONE {
                    continue;
                }
                if (cond & VFLAG) != 0 {
                    let ov = cond & ~VFLAG;
                    if ov + 1 == i && def_blk[ov as usize] == k && self.flag_uses[ov as usize] == 1 {
                        let ok = if t.op == O_BR {
                            !edge_uses_val(b, t, cond)
                        } else {
                            !is_xmm_ty(t.ty) && t.b != cond && t.c != cond
                        };
                        if ok {
                            self.fold_ovf[ov as usize] = i;
                        }
                    }
                    continue;
                }
                if (cond & VPARAM) != 0 || self.use_cnt[cond as usize] != 1 {
                    continue;
                }
                if t.op == O_BR && edge_uses_val(b, t, cond) {
                    continue;
                }
                if t.op == O_SELECT && (t.b == cond || t.c == cond) {
                    continue;
                }
                let ct = b.insts[cond as usize];
                if def_blk[cond as usize] != k {
                    if ct.op == O_ICMP && b.type_of(ct.a) != T_I128 {
                        let bits = type_bits(b.type_of(ct.a), 8);
                        let mut imm: i32 = 0;
                        let has_imm = imm32_of(b, ct.b, bits, &mut imm) || imm32_of(b, ct.a, bits, &mut imm);
                        let and_ok = self.cross_cmp_and_ok(b, ct, bits);
                        let reg_ok = has_imm || (ct.a & VPARAM) != 0 || (ct.b & VPARAM) != 0 || (ct.a & VFLAG) == 0 && ct.a != VNONE && self.use_cnt[ct.a as usize] >= 2 || (ct.b & VFLAG) == 0 && ct.b != VNONE && self.use_cnt[ct.b as usize] >= 2;
                        if and_ok && reg_ok {
                            self.fold_cmp[cond as usize] = i;
                        }
                    }
                    continue;
                }
                if ct.op == O_ICMP {
                    self.fold_cmp[cond as usize] = i;
                } else if ct.op == O_FCMP && ct.aux != C_OEQ && ct.aux != C_UNE {
                    self.fold_cmp[cond as usize] = i;
                } else if t.op == O_BR && (ct.op == O_OR || ct.op == O_AND) {
                    let op_k = ct.op;
                    let mut cmps: [Value; 4] = [VNONE; 4];
                    let mut n_cmps: usize = 0;
                    let mut nodes: [Value; 4] = [VNONE; 4];
                    let mut n_nodes: usize = 0;
                    let mut stk: [Value; 8] = [VNONE; 8];
                    let mut sp: usize = 0;
                    stk[sp] = cond;
                    sp += 1;
                    let mut chain_ok = true;
                    while sp > 0 && chain_ok {
                        sp -= 1;
                        let cur = stk[sp];
                        if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 || def_blk[cur as usize] != k || self.use_cnt[cur as usize] != 1 || self.skip_inst[cur as usize] || self.fold_cmp[cur as usize] != NONE || edge_uses_val(
                            b,
                            t,
                            cur,
                        ) {
                            chain_ok = false;
                            break;
                        }
                        let st = b.insts[cur as usize];
                        if st.op == op_k && n_nodes < 4 && sp + 2 <= 8 {
                            nodes[n_nodes] = cur;
                            n_nodes += 1;
                            stk[sp] = st.b;
                            sp += 1;
                            stk[sp] = st.a;
                            sp += 1;
                        } else if st.op == O_ICMP && n_cmps < 4 {
                            let mut dup = false;
                            for c_i in 0..n_cmps {
                                if cmps[c_i] == cur {
                                    dup = true;
                                    break;
                                }
                            }
                            if dup {
                                chain_ok = false;
                                break;
                            }
                            cmps[n_cmps] = cur;
                            n_cmps += 1;
                        } else {
                            chain_ok = false;
                            break;
                        }
                    }
                    if chain_ok && n_cmps >= 2 {
                        for ni_k in 0..n_nodes {
                            self.skip_inst[nodes[ni_k] as usize] = true;
                        }
                        for ci_k in 0..n_cmps {
                            self.fold_cmp[cmps[ci_k] as usize] = i;
                        }
                    } else if ct.op == O_AND && ct.ty == T_I8 && !self.skip_inst[cond as usize] {
                        let mut matched_bt = false;
                        for side in 0..2u32 {
                            let c_v = ast::pick(side == 0, ct.a, ct.b);
                            let b_v = ast::pick(side == 0, ct.b, ct.a);
                            if c_v == VNONE || (c_v & (VPARAM | VFLAG)) != 0 || def_blk[c_v as usize] != k || self.use_cnt[c_v as usize] != 1 || self.skip_inst[c_v as usize] || self.fold_cmp[c_v as usize] != NONE || edge_uses_val(
                                b,
                                t,
                                c_v,
                            ) || b.insts[c_v as usize].op != O_ICMP {
                                continue;
                            }
                            let bl = match_bt_leaf(
                                b,
                                &def_blk,
                                &self.use_cnt,
                                &self.skip_inst,
                                &self.fold_cmp,
                                k,
                                t,
                                b_v,
                                true,
                            );
                            if !bl.ok {
                                continue;
                            }
                            self.skip_inst[cond as usize] = true;
                            self.fold_cmp[c_v as usize] = i;
                            self.skip_inst[b_v as usize] = true;
                            self.mark_bt_leaf_skip(bl);
                            matched_bt = true;
                            break;
                        }
                        if !matched_bt {
                            let bl = match_bt_leaf(
                                b,
                                &def_blk,
                                &self.use_cnt,
                                &self.skip_inst,
                                &self.fold_cmp,
                                k,
                                t,
                                cond,
                                false,
                            );
                            if bl.ok {
                                self.skip_inst[cond as usize] = true;
                                self.mark_bt_leaf_skip(bl);
                            }
                        }
                    }
                } else if (t.op == O_BR || t.op == O_SELECT) && (ct.op == O_AND || ct.op == O_TRUNC) && ct.ty == T_I8 && !self.skip_inst[cond as usize] {
                    let bl = match_bt_leaf(
                        b,
                        &def_blk,
                        &self.use_cnt,
                        &self.skip_inst,
                        &self.fold_cmp,
                        k,
                        t,
                        cond,
                        false,
                    );
                    if bl.ok && (t.op == O_BR || bl.word != t.b && bl.word != t.c) {
                        self.skip_inst[cond as usize] = true;
                        self.mark_bt_leaf_skip(bl);
                    }
                }
            }
        }
        let ret_v_rmw = if self.ret_direct {
            VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize]
        } else {
            VNONE
        };
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for s in bk.start..bk.start + bk.len {
                let st = b.insts[s as usize];
                if st.op != O_STORE || (st.aux & MEM_VOLATILE) != 0 || self.skip_inst[s as usize] {
                    continue;
                }
                if has_carry && cr.lv.carry[s as usize] == lv::CARRY_GAP {
                    continue;
                }
                if s as usize < cr.lv.relay.len() && cr.lv.relay[s as usize] != NONE {
                    continue;
                }
                if self.ret_direct && st.a == ret_v_rmw {
                    continue;
                }
                let av = st.b;
                if av == VNONE || (av & (VPARAM | VFLAG)) != 0 || def_blk[av as usize] != k || self.use_cnt[av as usize] != 1 || self.skip_inst[av as usize] {
                    continue;
                }
                let at = b.insts[av as usize];
                if !(at.op == O_ADD || at.op == O_SUB || at.op == O_AND || at.op == O_OR || at.op == O_XOR) || is_vec(
                    at.ty,
                ) || is_float(at.ty) || at.ty == T_I128 {
                    continue;
                }
                let asz = type_bytes(at.ty, 8);
                if asz != 1 && asz != 2 && asz != 4 && asz != 8 {
                    continue;
                }
                let cand_a = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && def_blk[at.a as usize] == k && b.insts[at.a as usize].op == O_LOAD && b.insts[at.a as usize].a == st.a && b.insts[at.a as usize].c == st.c;
                let cand_b = !cand_a && at.op != O_SUB && (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && def_blk[at.b as usize] == k && b.insts[at.b as usize].op == O_LOAD && b.insts[at.b as usize].a == st.a && b.insts[at.b as usize].c == st.c;
                if !cand_a && !cand_b {
                    continue;
                }
                let lv_i = if cand_a {
                    at.a
                } else {
                    at.b
                };
                let other_v = if cand_a {
                    at.b
                } else {
                    at.a
                };
                if other_v == VNONE || (other_v & (VPARAM | VFLAG)) == 0 && (self.skip_inst[other_v as usize] || self.fold_load[other_v as usize] != NONE || self.fold_cmp[other_v as usize] != NONE || self.fold_cmp_multi[other_v as usize]) {
                    continue;
                }
                let lt = b.insts[lv_i as usize];
                if (lt.aux & MEM_VOLATILE) != 0 || lt.ty != at.ty || self.use_cnt[lv_i as usize] != 1 || self.skip_inst[lv_i as usize] || self.res_relayed_load[lv_i as usize] || self.res_sroa_load_slot[lv_i as usize] != NONE {
                    continue;
                }
                let mut tsym: u32 = 0;
                let mut toff: i32 = 0;
                if Isel::is_local_tls_addr(b, cr.p(), cfg, lt.a, lt.c as i32, &mut tsym, &mut toff) {
                    continue;
                }
                let mut blocked = false;
                for m_i in lv_i + 1..s {
                    if writes_memory(b.insts[m_i as usize]) {
                        blocked = true;
                        break;
                    }
                }
                if blocked {
                    continue;
                }
                self.rmw_alu[s as usize] = av;
                self.skip_inst[lv_i as usize] = true;
                self.skip_inst[av as usize] = true;
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for c in bk.start..bk.start + bk.len {
                let ct = b.insts[c as usize];
                let min_uses: u32 = if ct.op == O_ACAS {
                    1u32
                } else {
                    2u32
                };
                if ct.op != O_ICMP && ct.op != O_ACAS || self.fold_cmp[c as usize] != NONE || self.use_cnt[c as usize] < min_uses || self.use_cnt[c as usize] > 4 {
                    continue;
                }
                let need = self.use_cnt[c as usize];
                let mut seen: u32 = 0;
                let mut ok = true;
                for u in c + 1..bk.start + bk.len {
                    let ut = b.insts[u as usize];
                    let uop = ut.op;
                    let uses_c = if uop == O_SELECT {
                        ut.a == c || ut.b == c || ut.c == c
                    } else if uop == O_BR {
                        ut.a == c || edge_uses_val(b, ut, c)
                    } else {
                        ut.a == c || ut.b == c || ut.c == c
                    };
                    if uses_c {
                        if uop == O_SELECT && !is_xmm_ty(ut.ty) && ut.ty != T_I128 && ut.a == c && ut.b != c && ut.c != c {
                            seen += 1;
                            if seen == need {
                                break;
                            }
                            continue;
                        }
                        if uop == O_BR && ut.a == c && !edge_uses_val(b, ut, c) {
                            seen += 1;
                            if seen == need {
                                break;
                            }
                            continue;
                        }
                        ok = false;
                        break;
                    }
                    let is_ret_store = self.ret_direct && uop == O_STORE && ut.a == (VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize]);
                    let is_sroa_shift = uop == O_LOAD && self.res_sroa_load_slot[u as usize] != NONE && self.res_sroa_load_sh[u as usize] > 0;
                    let safe_flags = !is_ret_store && !is_sroa_shift && self.rmw_alu[u as usize] == NONE && (uop == O_ICONST || uop == O_FCONST || uop == O_SLOTADDR || uop == O_SYMADDR || uop == O_LOAD || uop == O_STORE || uop == O_TRUNC || uop == O_ZEXT || uop == O_SEXT && ut.ty != T_I128 || uop == O_PTRTOINT || uop == O_INTTOPTR || uop == O_ASSUME || uop == O_PTRADD && (ut.b == VNONE || {
                        let sc = scale_of(ut);
                        sc == 0 || sc == 1 || sc == 2 || sc == 4 || sc == 8
                    }));
                    if !safe_flags {
                        ok = false;
                        break;
                    }
                }
                if ok && seen == need {
                    self.fold_cmp_multi[c as usize] = true;
                }
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for c in bk.start..bk.start + bk.len {
                let ct = b.insts[c as usize];
                if ct.op != O_ICMP || self.fold_cmp[c as usize] != NONE || self.fold_cmp_multi[c as usize] || self.skip_inst[c as usize] || self.use_cnt[c as usize] < 2 || self.use_cnt[c as usize] > 12 || br_sel_uses[c as usize] != self.use_cnt[c as usize] || b.type_of(
                    ct.a,
                ) == T_I128 {
                    continue;
                }
                let bits = type_bits(b.type_of(ct.a), 8);
                let mut imm: i32 = 0;
                if !(imm32_of(b, ct.b, bits, &mut imm) || imm32_of(b, ct.a, bits, &mut imm)) {
                    continue;
                }
                let and_ok = !((ct.a & (VPARAM | VFLAG)) == 0 && ct.a != VNONE && self.skip_inst[ct.a as usize] && {
                    let at = b.insts[ct.a as usize];
                    let mut mk: i32 = 0;
                    let sub_sk = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] || (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize];
                    sub_sk || !(at.op == O_AND && (imm32_of(b, at.b, bits, &mut mk) || imm32_of(b, at.a, bits, &mut mk)))
                }) && !((ct.b & (VPARAM | VFLAG)) == 0 && ct.b != VNONE && self.skip_inst[ct.b as usize] && {
                    let at = b.insts[ct.b as usize];
                    let mut mk: i32 = 0;
                    let sub_sk = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] || (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize];
                    sub_sk || !(at.op == O_AND && (imm32_of(b, at.b, bits, &mut mk) || imm32_of(b, at.a, bits, &mut mk)))
                });
                if and_ok {
                    self.fold_cmp[c as usize] = FOLD_CMP_CROSS;
                }
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SELECT || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let av = t.a;
                if def_blk[av as usize] == k && self.use_cnt[av as usize] == 1 && !self.skip_inst[av as usize] && self.fold_cmp[av as usize] == NONE && t.b != av && t.c != av {
                    let at = b.insts[av as usize];
                    if at.op == O_AND && at.ty == T_I8 {
                        self.skip_inst[av as usize] = true;
                    }
                }
            }
        }
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            for i in bk.start..bk.start + bk.len {
                if self.skip_inst[i as usize] || self.twin_second[i as usize] || self.twin_mul[i as usize] != NONE {
                    continue;
                }
                let ti = b.insts[i as usize];
                if !(ti.op == O_MUL || ti.op == O_MULHU || ti.op == O_MULHS) || ti.ty != T_I64 {
                    continue;
                }
                let want_hi = ti.op == O_MUL;
                let lim = (i + 1 + 16).min(bk.start + bk.len);
                for j in i + 1..lim {
                    if self.skip_inst[j as usize] || self.twin_second[j as usize] || self.twin_mul[j as usize] != NONE {
                        continue;
                    }
                    let tj = b.insts[j as usize];
                    if tj.ty != T_I64 {
                        continue;
                    }
                    let op_ok = if want_hi {
                        tj.op == O_MULHU || tj.op == O_MULHS
                    } else {
                        tj.op == O_MUL
                    };
                    if !op_ok {
                        continue;
                    }
                    if ti.a == tj.a && ti.b == tj.b || ti.a == tj.b && ti.b == tj.a {
                        self.twin_mul[i as usize] = j;
                        self.twin_mul[j as usize] = i;
                        self.twin_second[j as usize] = true;
                        break;
                    }
                }
            }
        }
        // Pair `urem`/`srem` with dominated matching `udiv`/`sdiv` to reuse `%rax` from one `div`/`idiv`.
        let mut rems = Vector::<u32>::new();
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                if self.skip_inst[i as usize] {
                    continue;
                }
                let t = b.insts[i as usize];
                if is_vec(t.ty) || t.ty == T_I128 {
                    continue;
                }
                if t.op == O_UREM || t.op == O_SREM {
                    if rems.len() < 16 {
                        rems.push(i);
                    }
                } else if (t.op == O_UDIV || t.op == O_SDIV) && rems.len() > 0 {
                    let want_rem = ast::pick(t.op == O_UDIV, O_UREM, O_SREM);
                    for ri in 0..rems.len() {
                        let r = rems[ri];
                        let rt = b.insts[r as usize];
                        if rt.op == want_rem && rt.ty == t.ty && rt.a == t.a && rt.b == t.b {
                            let rb = def_blk[r as usize];
                            if cr.lv.dominates_small(rb, k) {
                                self.div_from_rem[i as usize] = r;
                                self.rem_save_q[r as usize] = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
        // Phase 3: detect compare/overflow flag folding into immediately consuming
        // branches, selects, and conditional increments without intervening flag clobbers.
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                if self.skip_inst[i as usize] {
                    continue;
                }
                let t = b.insts[i as usize];
                if t.op == O_XOR && !is_vec(t.ty) && t.ty != T_I128 {
                    let bits = type_bits(t.ty, 8);
                    if bits >= 32 {
                        let mut kv: u64 = 0;
                        let kb = lv::const_of(b, t.b, &mut kv) && kv == (bits - 1) as u64;
                        let ka = !kb && lv::const_of(b, t.a, &mut kv) && kv == (bits - 1) as u64;
                        if kb || ka {
                            let cv = if kb {
                                t.a
                            } else {
                                t.b
                            };
                            if cv != VNONE && (cv & (VPARAM | VFLAG)) == 0 && def_blk[cv as usize] == k && self.use_cnt[cv as usize] == 1 && !self.skip_inst[cv as usize] {
                                let ct = b.insts[cv as usize];
                                if ct.op == O_CLZ && (ct.aux & CNT_NONZERO) != 0 && ct.ty == t.ty && ct.a != VNONE && ((ct.a & (VPARAM | VFLAG)) != 0 || !self.skip_inst[ct.a as usize] && self.fold_cmp[ct.a as usize] == NONE && !self.fold_cmp_multi[ct.a as usize]) {
                                    self.bsr_src[i as usize] = ct.a;
                                    self.skip_inst[cv as usize] = true;
                                }
                            }
                        }
                    }
                } else if t.op == O_AND && (t.ty == T_I32 || t.ty == T_I64) {
                    let mut kv: u64 = 0;
                    let kb = lv::const_of(b, t.b, &mut kv) && kv == 255;
                    let ka = !kb && lv::const_of(b, t.a, &mut kv) && kv == 255;
                    if kb || ka {
                        let sv = if kb {
                            t.a
                        } else {
                            t.b
                        };
                        if sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && def_blk[sv as usize] == k && self.use_cnt[sv as usize] == 1 && !self.skip_inst[sv as usize] {
                            let st = b.insts[sv as usize];
                            let mut sh_k: u64 = 0;
                            if (st.op == O_LSHR || st.op == O_ASHR) && lv::const_of(b, st.b, &mut sh_k) && sh_k == 8 && st.a != VNONE && ((st.a & (VPARAM | VFLAG)) != 0 || !self.skip_inst[st.a as usize] && self.fold_cmp[st.a as usize] == NONE && !self.fold_cmp_multi[st.a as usize]) {
                                self.bit_hi8_src[i as usize] = st.a;
                                self.skip_inst[sv as usize] = true;
                            }
                        }
                    }
                } else if t.op == O_ASHR && (t.ty == T_I32 || t.ty == T_I64) && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && def_blk[t.a as usize] == k && self.use_cnt[t.a as usize] == 1 && !self.skip_inst[t.a as usize] {
                    let st = b.insts[t.a as usize];
                    let bits = type_bits(t.ty, 8);
                    let mut k1: u64 = 0;
                    let mut k2: u64 = 0;
                    if st.op == O_SHL && st.ty == t.ty && lv::const_of(b, st.b, &mut k1) && lv::const_of(
                        b,
                        t.b,
                        &mut k2,
                    ) {
                        let a1 = k1 & bits as u64 - 1;
                        let a2 = k2 & bits as u64 - 1;
                        let w = bits as u64 - a2;
                        if a1 <= a2 && (w == 8 || w == 16 || bits == 64 && w == 32) {
                            self.skip_inst[t.a as usize] = true;
                        }
                    }
                } else if t.op == O_ADD && (t.ty == T_I32 || t.ty == T_I64) {
                    let abits = type_bits(t.ty, 8);
                    let pair: [Value; 2] = [t.b, t.a];
                    for side in 0..2usize {
                        let sv = pair[side];
                        let ov = pair[1 - side];
                        if sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && def_blk[sv as usize] == k && self.use_cnt[sv as usize] == 1 && !self.skip_inst[sv as usize] && self.fold_cmp[sv as usize] == NONE && !self.fold_cmp_multi[sv as usize] {
                            let st = b.insts[sv as usize];
                            if self.lea_scaled_ok(b, &def_blk, k, sv, t.ty) {
                                let mut imm: i32 = 0;
                                if ov != VNONE && (ov & (VPARAM | VFLAG)) == 0 && def_blk[ov as usize] == k && self.use_cnt[ov as usize] == 1 && !self.skip_inst[ov as usize] && self.fold_cmp[ov as usize] == NONE && !self.fold_cmp_multi[ov as usize] && self.add_lea_shl[ov as usize] == NONE {
                                    let ot = b.insts[ov as usize];
                                    let mut rv = VNONE;
                                    if ot.op == O_ADD && ot.ty == t.ty {
                                        let ib = imm32_of(b, ot.b, abits, &mut imm);
                                        let ia = !ib && imm32_of(b, ot.a, abits, &mut imm);
                                        if ib || ia {
                                            rv = ast::pick(ib, ot.a, ot.b);
                                        }
                                    } else if ot.op == O_SUB && ot.ty == t.ty && imm32_of(b, ot.b, abits, &mut imm) && imm != -2147483648 {
                                        rv = ot.a;
                                    }
                                    if rv != VNONE && self.lea_reg_ok(b, rv) {
                                        self.add_lea_shl[i as usize] = sv;
                                        self.add_lea_extra[i as usize] = ov;
                                        self.skip_inst[sv as usize] = true;
                                        self.skip_inst[ov as usize] = true;
                                        break;
                                    }
                                }
                                if self.lea_reg_ok(b, ov) {
                                    self.add_lea_shl[i as usize] = sv;
                                    self.skip_inst[sv as usize] = true;
                                    break;
                                }
                            }
                            if (st.op == O_ADD || st.op == O_SUB) && st.ty == t.ty {
                                let mut imm: i32 = 0;
                                if st.op == O_ADD && imm32_of(b, ov, abits, &mut imm) {
                                    let sh_v = self.add_lea_shl[sv as usize];
                                    if sh_v != NONE && self.add_lea_extra[sv as usize] == NONE && (b.insts[sh_v as usize].op == O_SHL || b.insts[sh_v as usize].op == O_MUL) {
                                        self.add_lea_shl[i as usize] = sv;
                                        self.skip_inst[sv as usize] = true;
                                        break;
                                    }
                                    if sh_v == NONE && self.lea_reg_ok(b, st.a) && self.lea_reg_ok(b, st.b) {
                                        self.add_lea_shl[i as usize] = sv;
                                        self.skip_inst[sv as usize] = true;
                                        break;
                                    }
                                } else if self.add_lea_shl[sv as usize] == NONE {
                                    let ib = imm32_of(b, st.b, abits, &mut imm) && (st.op == O_ADD || imm != -2147483648);
                                    let ia = !ib && st.op == O_ADD && imm32_of(b, st.a, abits, &mut imm);
                                    if ib || ia {
                                        let rv = ast::pick(ib, st.a, st.b);
                                        if self.lea_reg_ok(b, ov) {
                                            if self.lea_scaled_ok(b, &def_blk, k, rv, t.ty) {
                                                self.add_lea_shl[i as usize] = sv;
                                                self.add_lea_extra[i as usize] = rv;
                                                self.skip_inst[sv as usize] = true;
                                                self.skip_inst[rv as usize] = true;
                                                break;
                                            }
                                            if self.lea_reg_ok(b, rv) {
                                                self.add_lea_shl[i as usize] = sv;
                                                self.skip_inst[sv as usize] = true;
                                                break;
                                            }
                                        } else if self.lea_scaled_ok(b, &def_blk, k, ov, t.ty) && self.lea_reg_ok(b, rv) {
                                            self.add_lea_shl[i as usize] = ov;
                                            self.add_lea_extra[i as usize] = sv;
                                            self.skip_inst[ov as usize] = true;
                                            self.skip_inst[sv as usize] = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if t.op == O_SUB && (t.ty == T_I32 || t.ty == T_I64) {
                    let abits = type_bits(t.ty, 8);
                    let sv = t.a;
                    let mut imm: i32 = 0;
                    if sv != VNONE && (sv & (VPARAM | VFLAG)) == 0 && def_blk[sv as usize] == k && self.use_cnt[sv as usize] == 1 && !self.skip_inst[sv as usize] && self.fold_cmp[sv as usize] == NONE && !self.fold_cmp_multi[sv as usize] && imm32_of(
                        b,
                        t.b,
                        abits,
                        &mut imm,
                    ) && imm != -2147483648 {
                        let st = b.insts[sv as usize];
                        let sh_v = self.add_lea_shl[sv as usize];
                        let is_scaled = st.op == O_ADD && st.ty == t.ty && sh_v != NONE && self.add_lea_extra[sv as usize] == NONE && (b.insts[sh_v as usize].op == O_SHL || b.insts[sh_v as usize].op == O_MUL);
                        let is_sum = st.op == O_ADD && st.ty == t.ty && sh_v == NONE && self.lea_reg_ok(b, st.a) && self.lea_reg_ok(
                            b,
                            st.b,
                        );
                        if is_scaled || is_sum {
                            self.add_lea_shl[i as usize] = sv;
                            self.skip_inst[sv as usize] = true;
                        }
                    }
                } else if t.op == O_VSEL && (cfg.cpu.addsub || cfg.avx) && is_vec(t.ty) && is_float(lane_type(t.ty)) && (type_bytes(
                    t.ty,
                    8,
                ) == 16 || type_bytes(t.ty, 8) == 32) && xsimd::in_reg_of(cfg.cpu, t.ty) {
                    let mv = t.a;
                    let bv = t.b;
                    let cv = t.c;
                    if mv != VNONE && (mv & (VPARAM | VFLAG)) == 0 && b.insts[mv as usize].op == O_WCONST && bv != VNONE && (bv & (VPARAM | VFLAG)) == 0 && cv != VNONE && (cv & (VPARAM | VFLAG)) == 0 && def_blk[bv as usize] == k && def_blk[cv as usize] == k && !self.skip_inst[bv as usize] && !self.skip_inst[cv as usize] {
                        let mt = b.insts[mv as usize];
                        let nw = mt.b as usize;
                        let is_f64 = lane_type(t.ty) == T_F64;
                        let mut alt = nw >= 2;
                        if alt {
                            if is_f64 {
                                for wi in 0..nw {
                                    let want = ast::pick((wi & 1) == 0, ~0u64, 0u64);
                                    if b.words[mt.a as usize + wi] != want {
                                        alt = false;
                                        break;
                                    }
                                }
                            } else {
                                for wi in 0..nw {
                                    if b.words[mt.a as usize + wi] != 0x00000000FFFFFFFFu64 {
                                        alt = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if alt {
                            let bt = b.insts[bv as usize];
                            let ct = b.insts[cv as usize];
                            if bt.op == O_FSUB && ct.op == O_FADD && bt.ty == t.ty && ct.ty == t.ty && (bt.a == ct.a && bt.b == ct.b || bt.a == ct.b && bt.b == ct.a) {
                                self.addsub_fsub[i as usize] = bv;
                                if self.use_cnt[bv as usize] == 1 {
                                    self.skip_inst[bv as usize] = true;
                                }
                                if self.use_cnt[cv as usize] == 1 {
                                    self.skip_inst[cv as usize] = true;
                                }
                            }
                        }
                    }
                } else if t.op == O_VSEL && cfg.cpu.vector == 64 && type_bytes(t.ty, 8) == 64 {
                    let mv = t.a;
                    if mv != VNONE && (mv & (VPARAM | VFLAG)) == 0 && def_blk[mv as usize] == k && self.use_cnt[mv as usize] == 1 && !self.skip_inst[mv as usize] && b.insts[mv as usize].op == O_VCMP && b.type_of(
                        b.insts[mv as usize].a,
                    ) == t.ty {
                        self.vsel_kcmp[i as usize] = mv;
                        self.skip_inst[mv as usize] = true;
                    }
                } else if t.op == O_TRUNC && cfg.avx && t.ty == vec_type(T_I8, 16) && b.type_of(t.a) == vec_type(
                    T_I16,
                    16,
                ) {
                    let uv = t.a;
                    if uv != VNONE && (uv & (VPARAM | VFLAG)) == 0 && def_blk[uv as usize] == k && self.use_cnt[uv as usize] == 1 && !self.skip_inst[uv as usize] {
                        let ut = b.insts[uv as usize];
                        if ut.op == O_VUNZIP && ut.aux == 0 && lane_mask(b, ut.a, lv::MASK_DEPTH) && lane_mask(
                            b,
                            ut.b,
                            lv::MASK_DEPTH,
                        ) {
                            let ma = if (ut.a & (VPARAM | VFLAG)) == 0 && b.insts[ut.a as usize].op == O_BITCAST {
                                b.insts[ut.a as usize].a
                            } else {
                                ut.a
                            };
                            let mb = if (ut.b & (VPARAM | VFLAG)) == 0 && b.insts[ut.b as usize].op == O_BITCAST {
                                b.insts[ut.b as usize].a
                            } else {
                                ut.b
                            };
                            if b.type_of(ma) == vec_type(T_I32, 8) && b.type_of(mb) == vec_type(T_I32, 8) {
                                self.mask_narrow_a[i as usize] = ma;
                                self.mask_narrow_b[i as usize] = mb;
                                self.skip_inst[uv as usize] = true;
                            }
                        }
                    }
                } else if t.op == O_VOP && cfg.cpu.vector == 64 && t.b == 2 && (t.aux & VOP_CODE) as u32 >= core::OP_SIMD + core::SIMD_CMP_EQ as u32 && (t.aux & VOP_CODE) as u32 <= core::OP_SIMD + core::SIMD_CMP_GE as u32 && self.use_cnt[i as usize] > 0 {
                    let vt0 = b.type_of(b.pool[t.a as usize]);
                    if is_vec(vt0) && (type_bytes(vt0, 8) == 64 || type_bytes(vt0, 8) == 32) {
                        let mut m_uses: u32 = 0;
                        let mut ok = true;
                        for j in i + 1..bk.start + bk.len {
                            let jt = b.insts[j as usize];
                            if jt.op == O_CALL || jt.op == O_CALLIND || jt.op == O_ASM {
                                ok = false;
                                break;
                            }
                            let jcode = (jt.aux & VOP_CODE) as u32;
                            if jt.op == O_VOP && (jcode == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 || jcode == core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32) && jt.b >= 3 && b.pool[jt.a as usize + 1] == i {
                                m_uses += 1;
                            }
                        }
                        if ok && m_uses == self.use_cnt[i as usize] {
                            self.k1_pred[i as usize] = true;
                            self.skip_inst[i as usize] = true;
                        }
                    }
                }
            }
        }
        // Phase 4: fold single-use non-volatile loads into memory operands of
        // ALU, compare, test, and RMW consumers when no aliasing store intervenes.
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            for l in bk.start..bk.start + bk.len {
                let lt = b.insts[l as usize];
                if lt.op != O_LOAD || (lt.aux & MEM_VOLATILE) != 0 || self.skip_inst[l as usize] || self.res_relayed_load[l as usize] || self.res_sroa_load_slot[l as usize] != NONE || lt.ty == T_I128 {
                    continue;
                }
                let ucnt = self.use_cnt[l as usize];
                if is_vec(lt.ty) {
                    let vnb = type_bytes(lt.ty, 8);
                    if ucnt != 1 || vnb < 16 || !xsimd::in_reg_of(cfg.cpu, lt.ty) || !cfg.avx && (lt.aux & 15) < 4 {
                        continue;
                    }
                    let lim = (l + 1 + LDOP_WIN).min(bk.start + bk.len);
                    for u in l + 1..lim {
                        let ut = b.insts[u as usize];
                        if !self.skip_inst[u as usize] {
                            let vop = ut.op;
                            let is_vbin = ut.ty == lt.ty && (vop == O_ADD || vop == O_SUB || vop == O_AND || vop == O_OR || vop == O_XOR || vop == O_FADD || vop == O_FSUB || vop == O_FMUL || vop == O_FDIV || vop == O_MUL && (type_bytes(
                                lane_type(lt.ty),
                                8,
                            ) == 2 || type_bytes(lane_type(lt.ty), 8) == 4 && (cfg.avx || cfg.cpu.sse41))) && xsimd::vec_bin_reg_of(
                                cfg.cpu,
                                b,
                                ut,
                            );
                            let comm = vop == O_ADD || vop == O_MUL || vop == O_AND || vop == O_OR || vop == O_XOR || vop == O_FADD || vop == O_FMUL;
                            let vbin_ok = is_vbin && (ut.b == l && ut.a != l || comm && ut.a == l && ut.b != l);
                            let vcmp_ok = vop == O_VCMP && b.type_of(ut.a) == lt.ty && is_float(lane_type(lt.ty)) && vnb <= 32 && (ut.b == l && ut.a != l && (ut.aux == C_OEQ || ut.aux == C_UNE || ut.aux == C_OLT || ut.aux == C_OLE || cfg.avx && (ut.aux == C_OGT || ut.aux == C_OGE)) || ut.a == l && ut.b != l && (ut.aux == C_OEQ || ut.aux == C_UNE || ut.aux == C_OGT || ut.aux == C_OGE || cfg.avx && (ut.aux == C_OLT || ut.aux == C_OLE)));
                            if vbin_ok || vcmp_ok {
                                let other = if ut.b == l {
                                    ut.a
                                } else {
                                    ut.b
                                };
                                if (other & (VPARAM | VFLAG)) != 0 || other == VNONE || self.fold_load[other as usize] == NONE {
                                    self.fold_load[l as usize] = u;
                                }
                                break;
                            }
                        }
                        if writes_memory(ut) {
                            break;
                        }
                    }
                    continue;
                }
                if ucnt != 1 && !(ucnt == 2 && lt.ty == T_I64) {
                    continue;
                }
                let mut tls_s: u32 = 0;
                let mut tls_o: i32 = 0;
                if !is_float(lt.ty) && Isel::is_local_tls_addr(
                    b,
                    cr.p(),
                    cfg,
                    lt.a,
                    lt.c as i32,
                    &mut tls_s,
                    &mut tls_o,
                ) {
                    continue;
                }
                let lsz = type_bytes(lt.ty, 8);
                let lfp = is_float(lt.ty);
                let lim = (l + 1 + LDOP_WIN).min(bk.start + bk.len);
                let mut found: u32 = NONE;
                for u in l + 1..lim {
                    let ut = b.insts[u as usize];
                    if !lfp && lsz == 8 && (ut.op == O_MUL || ut.op == O_MULHU || ut.op == O_MULHS) && ut.ty == T_I64 && !self.skip_inst[u as usize] && !self.twin_second[u as usize] && (ut.a == l && ut.b != l || ut.b == l && ut.a != l) {
                        let is_twin = self.twin_mul[u as usize] != NONE;
                        if ucnt == 2 && is_twin || ucnt == 1 && !is_twin && (ut.op == O_MULHU || ut.op == O_MULHS) {
                            let other = if ut.a == l {
                                ut.b
                            } else {
                                ut.a
                            };
                            if (other & (VPARAM | VFLAG)) != 0 || other == VNONE || self.fold_load[other as usize] == NONE {
                                found = u;
                                break;
                            }
                        }
                    }
                    if ucnt == 2 {
                        if writes_memory(ut) {
                            break;
                        }
                        continue;
                    }
                    if !lfp && has_carry && cr.lv.carry[u as usize] == lv::CARRY_PART && (ut.op == O_ADD || ut.op == O_ADDO || ut.op == O_SUB || ut.op == O_SUBO) && inst_can_fold_load(
                        b,
                        ut,
                        l,
                        lsz,
                        false,
                        &self.fold_load,
                    ) {
                        let mut c_u = NONE;
                        let clim = (u + 1 + LDOP_WIN).min(bk.start + bk.len);
                        for cu in u + 1..clim {
                            if cr.lv.carry[cu as usize] == lv::CARRY_ADC || cr.lv.carry[cu as usize] == lv::CARRY_ADCS {
                                let ct2 = b.insts[cu as usize];
                                if ct2.a == u || ct2.b == u {
                                    c_u = cu;
                                    break;
                                }
                            }
                        }
                        if c_u != NONE {
                            let mut safe = true;
                            for w in u + 1..c_u {
                                if writes_memory(b.insts[w as usize]) {
                                    safe = false;
                                    break;
                                }
                            }
                            if safe {
                                found = u;
                            }
                        }
                        break;
                    }
                    if (lsz == 4 || lsz == 8) && !self.skip_inst[u as usize] && ut.op == O_VINSERT && ut.aux == 0 && ut.b == l && type_bytes(
                        ut.ty,
                        8,
                    ) <= 16 && xsimd::in_reg_of(cfg.cpu, ut.ty) && zero_vec(b, ut.a) {
                        found = u;
                        break;
                    }
                    if lfp && (lsz == 4 || lsz == 8) && !self.skip_inst[u as usize] && ut.op == O_SPLAT && ut.a == l && xsimd::in_reg_of(
                        cfg.cpu,
                        ut.ty,
                    ) && (type_bytes(ut.ty, 8) == 32 || type_bytes(ut.ty, 8) == 64) {
                        if type_bytes(ut.ty, 8) == 64 && self.use_cnt[u as usize] == 1 {
                            let blim = (u + 1 + LDOP_WIN).min(bk.start + bk.len);
                            let mut bf = NONE;
                            for bu in u + 1..blim {
                                let bt = b.insts[bu as usize];
                                if !self.skip_inst[bu as usize] && bt.ty == ut.ty && (bt.op == O_FADD || bt.op == O_FSUB || bt.op == O_FMUL || bt.op == O_FDIV) {
                                    let comm = bt.op == O_FADD || bt.op == O_FMUL;
                                    if bt.b == u && bt.a != u || comm && bt.a == u && bt.b != u {
                                        let other = if bt.b == u {
                                            bt.a
                                        } else {
                                            bt.b
                                        };
                                        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && self.fold_load[other as usize] == bu {
                                            self.fold_load[other as usize] = NONE;
                                        }
                                        if (other & (VPARAM | VFLAG)) != 0 || other == VNONE || self.fold_load[other as usize] == NONE {
                                            bf = bu;
                                        }
                                    }
                                    break;
                                }
                                if writes_memory(bt) {
                                    break;
                                }
                            }
                            if bf != NONE {
                                self.bcst_load[bf as usize] = l;
                                self.bcst_splat[bf as usize] = u;
                                self.skip_inst[u as usize] = true;
                                found = bf;
                                break;
                            }
                        }
                        found = u;
                        break;
                    }
                    let sel_ovf = ut.op == O_SELECT && (ut.a & VFLAG) != 0 && self.fold_ovf[(ut.a & ~VFLAG) as usize] == u;
                    let carry_adc = has_carry && (cr.lv.carry[u as usize] == lv::CARRY_ADC || cr.lv.carry[u as usize] == lv::CARRY_ADCS);
                    let has_skipped_op = (ut.op == O_AND || ut.op == O_XOR) && ((ut.a & (VPARAM | VFLAG)) == 0 && ut.a != VNONE && self.skip_inst[ut.a as usize] || (ut.b & (VPARAM | VFLAG)) == 0 && ut.b != VNONE && self.skip_inst[ut.b as usize]);
                    if !self.skip_inst[u as usize] && !sel_ovf && !carry_adc && !has_skipped_op && self.add_lea_shl[u as usize] == NONE && self.twin_mul[u as usize] == NONE && !self.twin_second[u as usize] && self.bsr_src[u as usize] == VNONE && self.bit_hi8_src[u as usize] == VNONE && inst_can_fold_load(
                        b,
                        ut,
                        l,
                        lsz,
                        lfp,
                        &self.fold_load,
                    ) && !(ut.op == O_BR && edge_uses_val(b, ut, l)) {
                        let eff_u = if self.fold_cmp[u as usize] != NONE {
                            self.fold_cmp[u as usize]
                        } else {
                            u
                        };
                        let mut safe = eff_u != FOLD_CMP_CROSS && (eff_u == u || def_blk[eff_u as usize] == cr.lv.order[q]);
                        if safe {
                            for w in u + 1..eff_u {
                                if writes_memory(b.insts[w as usize]) {
                                    safe = false;
                                    break;
                                }
                            }
                        }
                        if safe {
                            found = u;
                        }
                        break;
                    }
                    if writes_memory(ut) {
                        break;
                    }
                }
                if found != NONE {
                    self.fold_load[l as usize] = found;
                }
            }
        }
        for q in 0..cr.lv.order.len() {
            let k = cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SELECT || is_xmm_ty(t.ty) || t.ty == T_I128 || type_bits(t.ty, 8) < 32 {
                    continue;
                }
                let cv = t.a;
                if cv == VNONE || (cv & (VPARAM | VFLAG)) != 0 || self.fold_cmp[cv as usize] != i {
                    continue;
                }
                let ct = b.insts[cv as usize];
                if ct.op != O_ICMP || ct.aux != C_NE && ct.aux != C_EQ {
                    continue;
                }
                let cty = b.type_of(ct.a);
                if cty == T_I128 || is_vec(cty) {
                    continue;
                }
                let mut zc: u64 = 0;
                let zb = lv::const_of(b, ct.b, &mut zc) && zc == 0;
                let za = !zb && lv::const_of(b, ct.a, &mut zc) && zc == 0;
                if !zb && !za {
                    continue;
                }
                let xv = if zb {
                    ct.a
                } else {
                    ct.b
                };
                if (xv & (VPARAM | VFLAG)) == 0 && xv != VNONE && self.skip_inst[xv as usize] {
                    continue;
                }
                let mut add_i = NONE;
                for side in 0..2usize {
                    let cand = if side == 0 {
                        t.b
                    } else {
                        t.c
                    };
                    let base = if side == 0 {
                        t.c
                    } else {
                        t.b
                    };
                    if cand != VNONE && (cand & (VPARAM | VFLAG)) == 0 && def_blk[cand as usize] == k && self.use_cnt[cand as usize] == 1 && !self.skip_inst[cand as usize] && self.fold_load[cand as usize] == NONE {
                        let at = b.insts[cand as usize];
                        let mut k1: u64 = 0;
                        let ok = at.op == O_ADD && at.ty == t.ty && (at.a == base && lv::const_of(b, at.b, &mut k1) && k1 == 1 || at.b == base && lv::const_of(
                            b,
                            at.a,
                            &mut k1,
                        ) && k1 == 1);
                        if ok && ((at.a & (VPARAM | VFLAG)) != 0 || self.fold_load[at.a as usize] != cand) && ((at.b & (VPARAM | VFLAG)) != 0 || self.fold_load[at.b as usize] != cand) {
                            add_i = cand;
                            break;
                        }
                    }
                }
                if add_i != NONE {
                    self.sel_cinc_add[i as usize] = add_i;
                    self.skip_inst[add_i as usize] = true;
                }
            }
        }
    }

    // Emit EFLAGS-setting comparison MIR for integer `O_ICMP` instruction `ci`
    // and return the x86 condition code to branch/set/cmov on. Recognizes
    // carry-chain joins, `ptest`, `bt` bit tests, `test` masks, `i128` compares,
    // folded memory operands, and redundant compares matching `last_sub_*`.
    pub(module) fn emit_icmp(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, ci: u32) u32 {
        let b = cr.b();
        let t = b.insts[ci as usize];
        if cr.lv.carry.len() == b.insts.len() && cr.lv.carry[ci as usize] == lv::CARRY_JOIN {
            let (_, eq) = lv::join_link(b, ci);
            return ast::pick(eq, x::CC_AE, x::CC_B);
        }
        if self.ptest_src[ci as usize] != VNONE {
            let vx = self.ptest_src[ci as usize];
            let vty = b.type_of(vx);
            let ms = m::MirSimd {
                kind: m::MS_PTEST,
                ty: T_NONE,
                src_ty: vty,
                src_ty2: T_NONE,
                aux: 0,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(vty, 8) as u8,
                m::NO_REG,
                self.use_vreg(vx),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_WFLAGS,
            );
            return ast::pick(t.aux == C_EQ, x::CC_E, x::CC_NE);
        }
        if b.type_of(t.a) == T_I128 {
            let c = t.aux;
            if c == C_EQ || c == C_NE {
                let mut klo: u64 = 0;
                let mut khi: u64 = 0;
                if i128_wconst_words(b, t.b, &mut klo, &mut khi) && klo == 0 && khi == 0 {
                    let t0 = mf.new_vreg(false);
                    let mut o0 = m::minit(m::MI_ALU_RR, 8);
                    o0.sub = x::OR as u8;
                    o0.dst = t0;
                    o0.src0 = self.use_vreg(t.a);
                    o0.src1 = self.use_vreg_hi(t.a);
                    o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(o0);
                    return ast::pick(c == C_EQ, x::CC_E, x::CC_NE);
                }
                if i128_wconst_words(b, t.a, &mut klo, &mut khi) && klo == 0 && khi == 0 {
                    let t0 = mf.new_vreg(false);
                    let mut o0 = m::minit(m::MI_ALU_RR, 8);
                    o0.sub = x::OR as u8;
                    o0.dst = t0;
                    o0.src0 = self.use_vreg(t.b);
                    o0.src1 = self.use_vreg_hi(t.b);
                    o0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(o0);
                    return ast::pick(c == C_EQ, x::CC_E, x::CC_NE);
                }
                let t0 = mf.new_vreg(false);
                let mut x0 = m::minit(m::MI_ALU_RR, 8);
                x0.sub = x::XOR as u8;
                x0.dst = t0;
                x0.src0 = self.use_vreg(t.a);
                x0.src1 = self.use_vreg(t.b);
                x0.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(x0);
                let t1 = mf.new_vreg(false);
                let mut x1 = m::minit(m::MI_ALU_RR, 8);
                x1.sub = x::XOR as u8;
                x1.dst = t1;
                x1.src0 = self.use_vreg_hi(t.a);
                x1.src1 = self.use_vreg_hi(t.b);
                x1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(x1);
                let t2 = mf.new_vreg(false);
                let mut o1 = m::minit(m::MI_ALU_RR, 8);
                o1.sub = x::OR as u8;
                o1.dst = t2;
                o1.src0 = t0;
                o1.src1 = t1;
                o1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(o1);
                return ast::pick(c == C_EQ, x::CC_E, x::CC_NE);
            }
            let swap = c == C_SGT || c == C_SLE || c == C_UGT || c == C_ULE;
            let (va, vb) = if swap {
                (t.b, t.a)
            } else {
                (t.a, t.b)
            };
            let lo0 = self.use_vreg(va);
            let hi0 = self.use_vreg_hi(va);
            let mut klo: u64 = 0;
            let mut khi: u64 = 0;
            let tmp = mf.new_vreg(false);
            if i128_wconst_words(b, vb, &mut klo, &mut khi) && klo == ((klo as i32) as i64) as u64 && khi == ((khi as i32) as i64) as u64 {
                let mut cmp = m::minit(m::MI_CMP_RI, 8);
                cmp.src0 = lo0;
                cmp.imm_idx = mf.push_imm(klo as i32);
                cmp.disp = klo as i32;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                let mut sbb = m::minit(m::MI_ALU_RI, 8);
                sbb.sub = x::SBB as u8;
                sbb.dst = tmp;
                sbb.src0 = hi0;
                sbb.imm_idx = mf.push_imm(khi as i32);
                sbb.disp = khi as i32;
                sbb.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                self.emit(sbb);
            } else {
                let lo1 = self.use_vreg(vb);
                let hi1 = self.use_vreg_hi(vb);
                let mut cmp = m::minit(m::MI_CMP_RR, 8);
                cmp.src0 = lo0;
                cmp.src1 = lo1;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                let mut sbb = m::minit(m::MI_ALU_RR, 8);
                sbb.sub = x::SBB as u8;
                sbb.dst = tmp;
                sbb.src0 = hi0;
                sbb.src1 = hi1;
                sbb.fl |= m::MIF_TIED | m::MIF_WFLAGS | m::MIF_RFLAGS;
                self.emit(sbb);
            }
            return if c == C_SLT || c == C_SGT {
                x::CC_L
            } else if c == C_SGE || c == C_SLE {
                x::CC_GE
            } else if c == C_ULT || c == C_UGT {
                x::CC_B
            } else {
                x::CC_AE
            };
        }
        let bits = type_bits(b.type_of(t.a), 8);
        let sz = (bits / 8) as u8;
        if self.last_sub_a != VNONE && b.type_of(t.a) == self.last_sub_ty && ((t.b & (VPARAM | VFLAG)) != 0 || t.b == VNONE || self.fold_load[t.b as usize] != ci) && ((t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || self.fold_load[t.a as usize] != ci) {
            if t.a == self.last_sub_a && t.b == self.last_sub_b {
                return icond(t.aux);
            }
            if t.a == self.last_sub_b && t.b == self.last_sub_a {
                return icond(mirror(t.aux));
            }
        }
        if self.last_sub_res != VNONE && b.type_of(t.a) == self.last_sub_ty && ((t.b & (VPARAM | VFLAG)) != 0 || t.b == VNONE || self.fold_load[t.b as usize] != ci) && ((t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || self.fold_load[t.a as usize] != ci) {
            let mut zc: u64 = 0;
            if t.a == self.last_sub_res && lv::const_of(b, t.b, &mut zc) && zc == 0 {
                if t.aux == C_EQ || t.aux == C_ULE {
                    return x::CC_E;
                }
                if t.aux == C_NE || t.aux == C_UGT {
                    return x::CC_NE;
                }
            }
            if t.b == self.last_sub_res && lv::const_of(b, t.a, &mut zc) && zc == 0 {
                if t.aux == C_EQ || t.aux == C_UGE {
                    return x::CC_E;
                }
                if t.aux == C_NE || t.aux == C_ULT {
                    return x::CC_NE;
                }
            }
        }
        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == ci {
            let lt = b.insts[t.b as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut imm: i32 = 0;
            if imm32_of(b, t.a, bits, &mut imm) {
                let mut cmp = m::minit(m::MI_CMP_RM, sz);
                cmp.src0 = m::NO_REG;
                cmp.imm_idx = mf.push_imm(imm);
                cmp.base = mem.base;
                cmp.idx = mem.idx;
                cmp.scale = mem.scale;
                cmp.disp = mem.disp;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                return icond(mirror(t.aux));
            }
            let mut cmp = m::minit(m::MI_CMP_RM, sz);
            cmp.src0 = self.use_vreg(t.a);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return icond(t.aux);
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == ci {
            let lt = b.insts[t.a as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut imm: i32 = 0;
            if imm32_of(b, t.b, bits, &mut imm) {
                let mut cmp = m::minit(m::MI_CMP_RM, sz);
                cmp.src0 = m::NO_REG;
                cmp.imm_idx = mf.push_imm(imm);
                cmp.base = mem.base;
                cmp.idx = mem.idx;
                cmp.scale = mem.scale;
                cmp.disp = mem.disp;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                return icond(t.aux);
            }
            let mut cmp = m::minit(m::MI_CMP_RM, sz);
            cmp.src0 = self.use_vreg(t.b);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return icond(mirror(t.aux));
        }
        let mut imm: i32 = 0;
        let ib = imm32_of(b, t.b, bits, &mut imm);
        let ia = !ib && imm32_of(b, t.a, bits, &mut imm);
        if ib || ia {
            let reg_v = if ib {
                t.a
            } else {
                t.b
            };
            let cond = if ib {
                t.aux
            } else {
                mirror(t.aux)
            };
            if imm == 0 && (cond == C_EQ || cond == C_NE) && (reg_v & (VPARAM | VFLAG)) == 0 && reg_v != VNONE && self.skip_inst[reg_v as usize] && b.insts[reg_v as usize].op == O_AND {
                let at = b.insts[reg_v as usize];
                if bits == 32 || bits == 64 {
                    let mut bt_word = VNONE;
                    let mut bt_sv = VNONE;
                    let mut c1: u64 = 0;
                    if lv::const_of(b, at.b, &mut c1) && c1 == 1u64 && (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] {
                        let st = b.insts[at.a as usize];
                        if st.op == O_LSHR || st.op == O_ASHR {
                            bt_word = st.a;
                            bt_sv = at.a;
                        }
                    } else if lv::const_of(b, at.a, &mut c1) && c1 == 1u64 && (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize] {
                        let st = b.insts[at.b as usize];
                        if st.op == O_LSHR || st.op == O_ASHR {
                            bt_word = st.a;
                            bt_sv = at.b;
                        }
                    } else if (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize] && b.insts[at.b as usize].op == O_SHL {
                        bt_word = at.a;
                        bt_sv = at.b;
                    } else if (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] && b.insts[at.a as usize].op == O_SHL {
                        bt_word = at.b;
                        bt_sv = at.a;
                    }
                    if bt_sv != VNONE {
                        let st = b.insts[bt_sv as usize];
                        let mut sh_c: u64 = 0;
                        if lv::const_of(b, st.b, &mut sh_c) {
                            if sh_c < 8 {
                                let msk = (1u32 << sh_c as u32) as i32;
                                let mut tst = m::minit(m::MI_TEST_RI, sz);
                                tst.src0 = self.use_vreg(bt_word);
                                tst.imm_idx = mf.push_imm(msk);
                                tst.disp = msk;
                                tst.fl |= m::MIF_WFLAGS;
                                self.emit(tst);
                                return icond(cond);
                            }
                            let mut bt = m::minit(m::MI_BT_RI, sz);
                            bt.src0 = self.use_vreg(bt_word);
                            bt.imm_idx = mf.push_imm(sh_c as i32);
                            bt.disp = sh_c as i32;
                            bt.fl |= m::MIF_WFLAGS;
                            self.emit(bt);
                            return ast::pick(cond == C_EQ, x::CC_AE, x::CC_B);
                        }
                        let mask_k = (bits - 1) as u64;
                        let mut cur = st.b;
                        for _step in 0..3 {
                            if cur == VNONE || (cur & (VPARAM | VFLAG)) != 0 || !self.skip_inst[cur as usize] {
                                break;
                            }
                            let ct2 = b.insts[cur as usize];
                            let mut mk: u64 = 0;
                            if ct2.op == O_AND && lv::const_of(b, ct2.b, &mut mk) && mk == mask_k {
                                cur = ct2.a;
                            } else if ct2.op == O_AND && lv::const_of(b, ct2.a, &mut mk) && mk == mask_k {
                                cur = ct2.b;
                            } else if ct2.op == O_ZEXT && type_bits(b.type_of(ct2.a), 8) >= 32 {
                                cur = ct2.a;
                            } else {
                                break;
                            }
                        }
                        let mut bt = m::minit(m::MI_BT_RR, sz);
                        bt.src0 = self.use_vreg(bt_word);
                        bt.src1 = self.use_vreg(cur);
                        bt.fl |= m::MIF_WFLAGS;
                        self.emit(bt);
                        return ast::pick(cond == C_EQ, x::CC_AE, x::CC_B);
                    }
                }
                let mut mask: i32 = 0;
                let mb = imm32_of(b, at.b, bits, &mut mask);
                let ma = !mb && imm32_of(b, at.a, bits, &mut mask);
                if mb || ma {
                    let av = if mb {
                        at.a
                    } else {
                        at.b
                    };
                    let mut tst = m::minit(m::MI_TEST_RI, sz);
                    tst.src0 = self.use_vreg(av);
                    tst.imm_idx = mf.push_imm(mask);
                    tst.disp = mask;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    return icond(cond);
                }
                let mut tst = m::minit(m::MI_TEST_RR, sz);
                tst.src0 = self.use_vreg(at.a);
                tst.src1 = self.use_vreg(at.b);
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return icond(cond);
            }
            let rv = self.use_vreg(reg_v);
            if imm == 0 && (cond == C_EQ || cond == C_NE || cond == C_SLT || cond == C_SGE) {
                let mut tst = m::minit(m::MI_TEST_RR, sz);
                tst.src0 = rv;
                tst.src1 = rv;
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return icond(cond);
            }
            let mut cmp = m::minit(m::MI_CMP_RI, sz);
            cmp.src0 = rv;
            cmp.imm_idx = mf.push_imm(imm);
            cmp.disp = imm;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return icond(cond);
        }
        let mut cmp = m::minit(m::MI_CMP_RR, sz);
        cmp.src0 = self.use_vreg(t.a);
        cmp.src1 = self.use_vreg(t.b);
        cmp.fl |= m::MIF_WFLAGS;
        self.emit(cmp);
        return icond(t.aux);
    }

    pub(module) fn emit_fcmp(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, ci: u32) (u32, u32, bool) {
        let b = cr.b();
        let t = b.insts[ci as usize];
        let sz = type_bytes(b.type_of(t.a), 8) as u8;
        let c = t.aux;
        let swap = c == C_OLT || c == C_OLE;
        let (pa, pb) = if swap {
            (t.b, t.a)
        } else {
            (t.a, t.b)
        };
        if (pb & (VPARAM | VFLAG)) == 0 && pb != VNONE && self.fold_load[pb as usize] == ci {
            let lt = b.insts[pb as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut cmp = m::minit(m::MI_FP_CMP_RM, sz);
            cmp.src0 = self.use_vreg(pa);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
            self.emit(cmp);
        } else {
            let mut cmp = m::minit(m::MI_FP_CMP_RR, sz);
            cmp.src0 = self.use_vreg(pa);
            cmp.src1 = self.use_vreg(pb);
            cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
            self.emit(cmp);
        }
        return switch c {
            ir::C_OEQ => (x::CC_E, x::CC_NP, true),
            ir::C_UNE => (x::CC_NE, x::CC_P, false),
            ir::C_OGT | ir::C_OLT => (x::CC_A, NONE, false),
            ir::C_OGE | ir::C_OLE => (x::CC_AE, NONE, false),
            ir::C_UNO => (x::CC_P, NONE, false),
            ir::C_ONE => (x::CC_NE, NONE, false),
            _ => (x::CC_E, NONE, false),
        };
    }

    pub(module) fn emit_bt_leaf(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, leaf_v: Value, cmp_v: Value) u32 {
        let b = cr.b();
        let (_, _, sh_v) = unpack_bt_nodes(b, leaf_v, cmp_v != VNONE);
        let st = b.insts[sh_v as usize];
        let bits = type_bits(st.ty, 8);
        let mut sz: u8 = ast::pick(bits == 64, 8u8, 4u8);
        let mut word_c: u64 = 0;
        let word_is_const = lv::const_of(b, st.a, &mut word_c);
        let mut bit_v = st.b;
        for _step in 0..4 {
            if bit_v == VNONE || (bit_v & (VPARAM | VFLAG)) != 0 || !self.skip_inst[bit_v as usize] {
                break;
            }
            let ct = b.insts[bit_v as usize];
            if ct.op == O_ZEXT || ct.op == O_TRUNC {
                bit_v = ct.a;
            } else if ct.op == O_AND {
                let mut mk: u64 = 0;
                if lv::const_of(b, ct.b, &mut mk) {
                    bit_v = ct.a;
                } else if lv::const_of(b, ct.a, &mut mk) {
                    bit_v = ct.b;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        if sz == 8 && word_is_const && word_c >> 32 == 0 && cmp_v != VNONE {
            let ct = b.insts[cmp_v as usize];
            if ct.op == O_ICMP && (ct.aux == C_ULE || ct.aux == C_ULT) {
                let mut kc: u64 = 0;
                if lv::const_of(b, ct.b, &mut kc) {
                    let lim_ok = if ct.aux == C_ULE {
                        kc < 32
                    } else {
                        kc <= 32
                    };
                    if lim_ok {
                        let mut same_x = ct.a == bit_v;
                        if !same_x && bit_v != VNONE && (bit_v & (VPARAM | VFLAG)) == 0 && b.insts[bit_v as usize].op == O_ZEXT {
                            same_x = ct.a == b.insts[bit_v as usize].a;
                        }
                        if same_x {
                            sz = 4;
                        }
                    }
                }
            }
        }
        let word_r = if (st.a & (VPARAM | VFLAG)) == 0 && st.a != VNONE && self.skip_inst[st.a as usize] && word_is_const {
            let vr = mf.new_vreg(false);
            self.emit_movi(mf, vr, word_c as i64, sz, true);
            vr
        } else {
            self.use_vreg(st.a)
        };
        let mut sh_c: u64 = 0;
        if lv::const_of(b, st.b, &mut sh_c) {
            if sh_c < 8 {
                let msk = (1u32 << sh_c as u32) as i32;
                let mut tst = m::minit(m::MI_TEST_RI, sz);
                tst.src0 = word_r;
                tst.imm_idx = mf.push_imm(msk);
                tst.disp = msk;
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return x::CC_NE;
            }
            let mut bt = m::minit(m::MI_BT_RI, sz);
            bt.src0 = word_r;
            bt.imm_idx = mf.push_imm(sh_c as i32);
            bt.disp = sh_c as i32;
            bt.fl |= m::MIF_WFLAGS;
            self.emit(bt);
            return x::CC_B;
        }
        let mut bt = m::minit(m::MI_BT_RR, sz);
        bt.src0 = word_r;
        bt.src1 = self.use_vreg(bit_v);
        bt.fl |= m::MIF_WFLAGS;
        self.emit(bt);
        return x::CC_B;
    }

    pub(module) fn emit_cond(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, u: u32, cond: Value) u32 {
        if (cond & VFLAG) != 0 {
            let ov = cond & ~VFLAG;
            if self.pend_ovf_inst == ov && self.fold_ovf[ov as usize] == u {
                let cc = self.pend_ovf_cc;
                self.pend_ovf_inst = NONE;
                return cc;
            }
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && self.live_cmp == cond {
            return self.live_cmp_cc;
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && (self.fold_cmp[cond as usize] == u || self.fold_cmp[cond as usize] == FOLD_CMP_CROSS) {
            let ct = cr.b().insts[cond as usize];
            if ct.op == O_ICMP {
                return self.emit_icmp(cr, mf, cond);
            }
            let (cc1, _, _) = self.emit_fcmp(cr, mf, cond);
            return cc1;
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && self.fold_load[cond as usize] == u {
            let lt = cr.b().insts[cond as usize];
            let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
            let mut cmp = m::minit(m::MI_CMP_RM, 1);
            cmp.src0 = m::NO_REG;
            cmp.imm_idx = mf.push_imm(0);
            cmp.base = mem.base;
            cmp.idx = mem.idx;
            cmp.scale = mem.scale;
            cmp.disp = mem.disp;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            return x::CC_NE;
        }
        if (cond & (VPARAM | VFLAG)) == 0 && cond != VNONE && self.skip_inst[cond as usize] {
            let b = cr.b();
            let cop = b.insts[cond as usize].op;
            if cop == O_AND || cop == O_TRUNC {
                let (_, _, bt_sh) = unpack_bt_nodes(b, cond, false);
                if bt_sh != VNONE && self.skip_inst[bt_sh as usize] {
                    return self.emit_bt_leaf(cr, mf, cond, VNONE);
                }
            }
            if cop == O_AND {
                let at = b.insts[cond as usize];
                let mut mask: i32 = 0;
                let mb = imm32_of(b, at.b, 8, &mut mask);
                let ma = !mb && imm32_of(b, at.a, 8, &mut mask);
                if mb || ma {
                    let av = if mb {
                        at.a
                    } else {
                        at.b
                    };
                    let mut tst = m::minit(m::MI_TEST_RI, 1);
                    tst.src0 = self.use_vreg(av);
                    tst.imm_idx = mf.push_imm(mask);
                    tst.disp = mask;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    return x::CC_NE;
                }
                let mut tst = m::minit(m::MI_TEST_RR, 1);
                tst.src0 = self.use_vreg(at.a);
                tst.src1 = self.use_vreg(at.b);
                tst.fl |= m::MIF_WFLAGS;
                self.emit(tst);
                return x::CC_NE;
            }
        }
        let cv = self.use_vreg(cond);
        let mut tst = m::minit(m::MI_TEST_RR, 1);
        tst.src0 = cv;
        tst.src1 = cv;
        tst.fl |= m::MIF_WFLAGS;
        self.emit(tst);
        return x::CC_NE;
    }

    // Lower function-entry ABI marshaling into block 0: store stack canary if
    // protected, spill variadic register save area (SysV/Win64), copy incoming
    // GP/XMM/stack/by-ref parameters into vregs or frame slots, and capture
    // hidden `sret` pointers.
    pub(module) fn lower_entry(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) {
        let b = cr.b();
        if cr.canary >= 0 {
            let mut cs = m::minit(m::MI_CANARY_ST, 8);
            cs.disp = cr.canary as i32;
            cs.fl |= m::MIF_VOLATILE;
            self.emit(cs);
        }
        if (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            if cfg.win {
                for k in 0..4u32 {
                    let mut st = m::minit(m::MI_STORE, 8);
                    st.src0 = w64::gp_arg(k);
                    st.base = m::MEM_FB;
                    st.disp = 16 + 8 * k as i32;
                    self.emit(st);
                }
            } else {
                let off = alloc_slot(cr, mf, 176, 16) as i32;
                mf.va_save_off = off;
                for k in 0..6u32 {
                    let mut st = m::minit(m::MI_STORE, 8);
                    st.src0 = cc::gp_arg(k);
                    st.base = m::MEM_RSP;
                    st.disp = off + 8 * k as i32;
                    self.emit(st);
                }
                for k in 0..8u32 {
                    let mut st = m::minit(m::MI_FP_STORE, 16);
                    st.src0 = m::FP_BASE + k;
                    st.base = m::MEM_RSP;
                    st.disp = off + 48 + 16 * k as i32;
                    st.fl |= m::MIF_FP;
                    self.emit(st);
                }
            }
        }
        let np = b.pool[b.sig as usize];
        let rt = b.pool[b.sig as usize + 2];
        let e0 = b.blocks[0].param_start;
        if cr.self_lay.ret.kind == ab::L_SRET {
            if (rt & AGG) != 0 {
                let sret_v = self.param_vreg[(e0 + np) as usize];
                self.emit_copy(sret_v, arg_gp(cfg.win, 0), 8, false);
            } else {
                let sret_v = mf.new_vreg(false);
                self.sret_vec_vreg = sret_v;
                self.emit_copy(sret_v, arg_gp(cfg.win, 0), 8, false);
            }
        }
        let mut agg_reg_offs = Vector::<u32>::new();
        let mut i128_ref_ptrs = Vector::<u32>::new();
        fill(&mut agg_reg_offs, np as usize, NONE);
        fill(&mut i128_ref_ptrs, np as usize, m::NO_REG);
        for k in 0..np {
            let p_idx = (e0 + k) as usize;
            let dst = self.param_vreg[p_idx];
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let loc = cr.self_lay.locs[k as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_REG && !agg {
                let ty = b.params[p_idx];
                if ty == T_I128 && loc.n == 2 {
                    let pa0 = cr.self_lay.parts[loc.p0 as usize];
                    let pa1 = cr.self_lay.parts[(loc.p0 + 1) as usize];
                    self.emit_copy(dst, pa0.reg, 8, false);
                    self.emit_copy(self.param_vreg_hi[p_idx], pa1.reg, 8, false);
                } else if is_vec(ty) {
                    let nb = type_bytes(ty, 8);
                    let pa0 = cr.self_lay.parts[loc.p0 as usize];
                    if loc.n == 1 && pa0.v && xsimd::in_reg_of(cfg.cpu, ty) && pa0.size as u32 == nb {
                        self.emit_copy(dst, m::FP_BASE + pa0.reg as u32, nb as u8, true);
                    } else if loc.n == 1 && !pa0.v && nb == 8 && pa0.size == 8 && xsimd::in_reg_of(cfg.cpu, ty) {
                        let mut cvt = m::minit(m::MI_FP_CVT, 8);
                        cvt.sub = m::CVT_GP_XMM;
                        cvt.scale = 8;
                        cvt.dst = dst;
                        cvt.src0 = pa0.reg;
                        cvt.fl |= m::MIF_FP;
                        self.emit(cvt);
                    } else {
                        let off = if vec_in_mem(cfg.cpu, ty) {
                            self.param_vec_slot[p_idx]
                        } else {
                            alloc_slot(cr, mf, nb, nb.min(64))
                        };
                        agg_reg_offs[k as usize] = off;
                        for q in 0..loc.n as u32 {
                            let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                            if pa.v {
                                let mut st = m::minit(m::MI_FP_STORE, pa.size);
                                st.src0 = m::FP_BASE + pa.reg as u32;
                                st.base = m::MEM_RSP;
                                st.disp = (off + pa.off) as i32;
                                st.fl |= m::MIF_FP;
                                self.emit(st);
                            } else {
                                self.store_part_gp(mf, pa.reg, m::MEM_RSP, (off + pa.off) as i32, pa.size);
                            }
                        }
                    }
                } else {
                    let pa = cr.self_lay.parts[loc.p0 as usize];
                    let phys = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let sz = if pa.v {
                        type_bytes(ty, 8) as u8
                    } else {
                        wsz(type_bits(ty, 8))
                    };
                    self.emit_copy(dst, phys, sz, pa.v);
                }
            } else if loc.kind == ab::L_REF_REG {
                let pa = cr.self_lay.parts[loc.p0 as usize];
                if !agg && (b.params[p_idx] == T_I128 || is_vec(b.params[p_idx])) {
                    let pv = mf.new_vreg(false);
                    self.emit_copy(pv, pa.reg, 8, false);
                    i128_ref_ptrs[k as usize] = pv;
                } else {
                    self.emit_copy(dst, pa.reg, 8, false);
                }
            } else if loc.kind == ab::L_REG && agg {
                if k as usize < self.param_taken.len() && self.param_taken[k as usize] {
                    for ti in 0..self.taken_loads.len() {
                        let (tk_k, part, li) = self.taken_loads[ti];
                        if tk_k != k {
                            continue;
                        }
                        if (part & place::SPAN) != 0 {
                            let p0 = part & ~place::SPAN;
                            let pa0 = cr.self_lay.parts[(loc.p0 + p0) as usize];
                            let pa1 = cr.self_lay.parts[(loc.p0 + p0 + 1) as usize];
                            let t0 = mf.new_vreg(true);
                            let t1 = mf.new_vreg(true);
                            self.emit_copy(t0, m::FP_BASE + pa0.reg as u32, 8, true);
                            self.emit_copy(t1, m::FP_BASE + pa1.reg as u32, 8, true);
                            let mut pu = m::minit(m::MI_FP_ALU_RR, 16);
                            pu.sub = m::FP_PUNPCKLQDQ;
                            pu.dst = self.inst_vreg[li as usize];
                            pu.src0 = t0;
                            pu.src1 = t1;
                            pu.fl |= m::MIF_FP | m::MIF_TIED;
                            self.emit(pu);
                            continue;
                        }
                        let pa = cr.self_lay.parts[(loc.p0 + part) as usize];
                        let phys = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let lt = b.insts[li as usize];
                        let lfp = is_float(lt.ty);
                        if lfp != pa.v {
                            let lsz = type_bytes(lt.ty, 8) as u8;
                            let mut cvt = m::minit(m::MI_FP_CVT, lsz);
                            cvt.sub = ast::pick(lfp, m::CVT_GP_XMM, m::CVT_XMM_GP);
                            cvt.scale = lsz;
                            cvt.dst = self.inst_vreg[li as usize];
                            cvt.src0 = phys;
                            cvt.fl |= m::MIF_FP;
                            self.emit(cvt);
                        } else {
                            let lsz = if pa.v {
                                type_bytes(lt.ty, 8) as u8
                            } else {
                                wsz(type_bits(lt.ty, 8))
                            };
                            self.emit_copy(self.inst_vreg[li as usize], phys, lsz, pa.v);
                        }
                    }
                    continue;
                }
                let (size, al) = ab::size_align(b, pt, 8);
                let off = alloc_slot(cr, mf, ab::align_up(size.max(8), 8), al.max(16));
                agg_reg_offs[k as usize] = off;
                for q in 0..loc.n as u32 {
                    let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                    if pa.v {
                        let mut st = m::minit(m::MI_FP_STORE, pa.size);
                        st.src0 = m::FP_BASE + pa.reg as u32;
                        st.base = m::MEM_RSP;
                        st.disp = (off + pa.off) as i32;
                        st.fl |= m::MIF_FP;
                        self.emit(st);
                    } else {
                        self.store_part_gp(mf, pa.reg, m::MEM_RSP, (off + pa.off) as i32, pa.size);
                    }
                }
            }
        }
        for k in 0..np {
            let p_idx = (e0 + k) as usize;
            let dst = self.param_vreg[p_idx];
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let loc = cr.self_lay.locs[k as usize];
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_REG && !agg && is_vec(b.params[p_idx]) && agg_reg_offs[k as usize] != NONE {
                let off = agg_reg_offs[k as usize];
                self.load_vec_from_mem_into(
                    cfg,
                    mf,
                    b.params[p_idx],
                    dst,
                    self.param_vreg_hi[p_idx],
                    self.param_vec_slot[p_idx],
                    MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off as i32 },
                    0,
                );
            } else if loc.kind == ab::L_REG && agg {
                if k as usize < self.param_taken.len() && self.param_taken[k as usize] {
                    continue;
                }
                let off = agg_reg_offs[k as usize];
                self.param_mem_base[p_idx] = m::MEM_RSP;
                self.param_mem_disp[p_idx] = off as i32;
                self.emit_lea(mf, dst, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off as i32 }, true);
            } else if loc.kind == ab::L_REF_REG && !agg && b.params[p_idx] == T_I128 {
                let pv = i128_ref_ptrs[k as usize];
                let mut ld0 = m::minit(m::MI_LOAD, 8);
                ld0.dst = dst;
                ld0.base = pv;
                ld0.disp = 0;
                self.emit(ld0);
                let mut ld1 = m::minit(m::MI_LOAD, 8);
                ld1.dst = self.param_vreg_hi[p_idx];
                ld1.base = pv;
                ld1.disp = 8;
                self.emit(ld1);
            } else if loc.kind == ab::L_REF_REG && !agg && is_vec(b.params[p_idx]) {
                let pv = i128_ref_ptrs[k as usize];
                self.load_vec_from_mem_into(
                    cfg,
                    mf,
                    b.params[p_idx],
                    dst,
                    self.param_vreg_hi[p_idx],
                    self.param_vec_slot[p_idx],
                    MemOp { base: pv, idx: m::NO_REG, scale: 0, disp: 0 },
                    0,
                );
            } else if loc.kind == ab::L_STACK {
                let disp = (16 + loc.off) as i32;
                if agg {
                    self.param_mem_base[p_idx] = m::MEM_FB;
                    self.param_mem_disp[p_idx] = disp;
                    self.emit_lea(mf, dst, MemOp { base: m::MEM_FB, idx: m::NO_REG, scale: 0, disp: disp }, true);
                } else {
                    let ty = b.params[p_idx];
                    if ty == T_I128 {
                        let mut ld0 = m::minit(m::MI_LOAD, 8);
                        ld0.dst = dst;
                        ld0.base = m::MEM_FB;
                        ld0.disp = disp;
                        ld0.fl |= m::MIF_REMAT;
                        if is_vreg(dst) {
                            mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                        }
                        self.emit(ld0);
                        let dh = self.param_vreg_hi[p_idx];
                        let mut ld1 = m::minit(m::MI_LOAD, 8);
                        ld1.dst = dh;
                        ld1.base = m::MEM_FB;
                        ld1.disp = disp + 8;
                        ld1.fl |= m::MIF_REMAT;
                        if is_vreg(dh) {
                            mf.vreg_remat[(dh - m::VREG_BASE) as usize] = true;
                        }
                        self.emit(ld1);
                    } else if is_vec(ty) {
                        self.load_vec_from_mem_into(
                            cfg,
                            mf,
                            ty,
                            dst,
                            self.param_vreg_hi[p_idx],
                            self.param_vec_slot[p_idx],
                            MemOp { base: m::MEM_FB, idx: m::NO_REG, scale: 0, disp: disp },
                            0,
                        );
                    } else {
                        let sz = type_bytes(ty, 8) as u8;
                        if is_float(ty) {
                            let mut ld = m::minit(m::MI_FP_LOAD, sz);
                            ld.dst = dst;
                            ld.base = m::MEM_FB;
                            ld.disp = disp;
                            ld.fl |= m::MIF_FP | m::MIF_REMAT;
                            if is_vreg(dst) {
                                mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                            }
                            self.emit(ld);
                        } else {
                            let mut ld = m::minit(m::MI_LOAD, sz);
                            ld.dst = dst;
                            ld.base = m::MEM_FB;
                            ld.disp = disp;
                            ld.fl |= m::MIF_REMAT;
                            if is_vreg(dst) {
                                mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                            }
                            self.emit(ld);
                        }
                    }
                }
            } else if loc.kind == ab::L_REF_STACK {
                if !agg && b.params[p_idx] == T_I128 {
                    let pv = mf.new_vreg(false);
                    let mut pld = m::minit(m::MI_LOAD, 8);
                    pld.dst = pv;
                    pld.base = m::MEM_FB;
                    pld.disp = (16 + loc.off) as i32;
                    pld.fl |= m::MIF_REMAT;
                    mf.vreg_remat[(pv - m::VREG_BASE) as usize] = true;
                    self.emit(pld);
                    let mut ld0 = m::minit(m::MI_LOAD, 8);
                    ld0.dst = dst;
                    ld0.base = pv;
                    ld0.disp = 0;
                    self.emit(ld0);
                    let mut ld1 = m::minit(m::MI_LOAD, 8);
                    ld1.dst = self.param_vreg_hi[p_idx];
                    ld1.base = pv;
                    ld1.disp = 8;
                    self.emit(ld1);
                } else if !agg && is_vec(b.params[p_idx]) {
                    let pv = mf.new_vreg(false);
                    let mut pld = m::minit(m::MI_LOAD, 8);
                    pld.dst = pv;
                    pld.base = m::MEM_FB;
                    pld.disp = (16 + loc.off) as i32;
                    pld.fl |= m::MIF_REMAT;
                    mf.vreg_remat[(pv - m::VREG_BASE) as usize] = true;
                    self.emit(pld);
                    self.load_vec_from_mem_into(
                        cfg,
                        mf,
                        b.params[p_idx],
                        dst,
                        self.param_vreg_hi[p_idx],
                        self.param_vec_slot[p_idx],
                        MemOp { base: pv, idx: m::NO_REG, scale: 0, disp: 0 },
                        0,
                    );
                } else {
                    let mut ld = m::minit(m::MI_LOAD, 8);
                    ld.dst = dst;
                    ld.base = m::MEM_FB;
                    ld.disp = (16 + loc.off) as i32;
                    ld.fl |= m::MIF_REMAT;
                    if is_vreg(dst) {
                        mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
                    }
                    self.emit(ld);
                }
            }
        }
        if (rt & AGG) != 0 && cr.self_lay.ret.kind == ab::L_REG && !self.ret_direct {
            let (size, al) = ab::size_align(b, rt, 8);
            let off = alloc_slot(cr, mf, ab::align_up(size.max(8), 8), al.max(16));
            self.ret_agg_buf_off = off;
            let p_idx = (e0 + np) as usize;
            let ret_v = self.param_vreg[p_idx];
            self.param_mem_base[p_idx] = m::MEM_RSP;
            self.param_mem_disp[p_idx] = off as i32;
            self.emit_lea(mf, ret_v, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: off as i32 }, true);
        }
    }

    // Lower checked arithmetic (`O_ADDO`, `O_SUBO`, `O_MULO`) across 8/16/32/64/128-bit
    // signed and unsigned widths. Sets `pend_ovf_inst`/`pend_ovf_cc` when the
    // overflow flag is directly folded into a branch or select, otherwise
    // materializes the boolean overflow result via `setcc`.
    pub(module) fn lower_ovf(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let op = t.op;
        let signed = t.aux == OV_SIGNED;
        let bits = type_bits(t.ty, 8);
        let sz = wsz(bits);
        let dst = self.inst_vreg[i as usize];
        let mut cc = x::CC_NE;
        if op == O_MULO && bits < 32 {
            let eb = (bits / 8) as u8;
            let ea = mf.new_vreg(false);
            let eb_v = mf.new_vreg(false);
            if signed {
                self.emit_movsx(ea, self.use_vreg(t.a), eb, 4);
                self.emit_movsx(eb_v, self.use_vreg(t.b), eb, 4);
            } else {
                self.emit_movzx(ea, self.use_vreg(t.a), eb, 4);
                self.emit_movzx(eb_v, self.use_vreg(t.b), eb, 4);
            }
            if op == O_MULO {
                let mut mul = m::minit(m::MI_IMUL_RR, 4);
                mul.dst = dst;
                mul.src0 = ea;
                mul.src1 = eb_v;
                mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mul);
            } else {
                let mut alu = m::minit(m::MI_ALU_RR, 4);
                alu.sub = alu_of(op);
                alu.dst = dst;
                alu.src0 = ea;
                alu.src1 = eb_v;
                alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(alu);
            }
            let rext = mf.new_vreg(false);
            if signed {
                self.emit_movsx(rext, dst, eb, 4);
            } else {
                self.emit_movzx(rext, dst, eb, 4);
            }
            let mut cmp = m::minit(m::MI_CMP_RR, 4);
            cmp.src0 = rext;
            cmp.src1 = dst;
            cmp.fl |= m::MIF_WFLAGS;
            self.emit(cmp);
            cc = x::CC_NE;
        } else if op == O_MULO && !signed && bits == 32 {
            let mut ck: u64 = 0;
            let kb = lv::const_of(b, t.b, &mut ck);
            let ka = !kb && lv::const_of(b, t.a, &mut ck);
            if kb || ka {
                let va = if kb {
                    t.a
                } else {
                    t.b
                };
                let rv = self.use_vreg(va);
                let c32 = ck & 0xFFFFFFFFu64;
                if c32 == 0 {
                    self.emit_movi(mf, dst, 0, 4, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if c32 == 1 {
                    self.emit_copy(dst, rv, 4, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if c32 == 2 {
                    let mut add = m::minit(m::MI_ALU_RR, 4);
                    add.sub = x::ADD as u8;
                    add.dst = dst;
                    add.src0 = rv;
                    add.src1 = rv;
                    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(add);
                    cc = x::CC_B;
                } else {
                    if (c32 & c32 - 1) == 0 {
                        let s = c32.trailing_zeros() as u32;
                        if s <= 3 {
                            let mut lea = m::minit(m::MI_LEA, 4);
                            lea.dst = dst;
                            lea.base = m::NO_REG;
                            lea.idx = rv;
                            lea.scale = s as u8;
                            self.emit(lea);
                        } else {
                            let mut shl = m::minit(m::MI_SHIFT_RI, 4);
                            shl.sub = x::SHL as u8;
                            shl.dst = dst;
                            shl.src0 = rv;
                            shl.imm_idx = mf.push_imm(s);
                            shl.disp = s as i32;
                            shl.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                            self.emit(shl);
                        }
                    } else {
                        let mut mul = m::minit(m::MI_IMUL_RRI, 4);
                        mul.dst = dst;
                        mul.src0 = rv;
                        mul.imm_idx = mf.push_imm(c32 as i32);
                        mul.disp = c32 as i32;
                        mul.fl |= m::MIF_WFLAGS;
                        self.emit(mul);
                    }
                    let limit = (0xFFFFFFFFu32 / c32 as u32) as i32;
                    let mut cmp = m::minit(m::MI_CMP_RI, 4);
                    cmp.src0 = rv;
                    cmp.imm_idx = mf.push_imm(limit);
                    cmp.disp = limit;
                    cmp.fl |= m::MIF_WFLAGS;
                    self.emit(cmp);
                    cc = x::CC_A;
                }
            } else {
                let a64 = mf.new_vreg(false);
                let b64 = mf.new_vreg(false);
                self.emit_movzx(a64, self.use_vreg(t.a), 4, 8);
                self.emit_movzx(b64, self.use_vreg(t.b), 4, 8);
                let prod = mf.new_vreg(false);
                let mut mul = m::minit(m::MI_IMUL_RR, 8);
                mul.dst = prod;
                mul.src0 = a64;
                mul.src1 = b64;
                mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mul);
                self.emit_copy(dst, prod, 4, false);
                let hi = mf.new_vreg(false);
                let mut sh = m::minit(m::MI_SHIFT_RI, 8);
                sh.sub = x::SHR as u8;
                sh.dst = hi;
                sh.src0 = prod;
                sh.imm_idx = mf.push_imm(32);
                sh.disp = 32;
                sh.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(sh);
                cc = x::CC_NE;
            }
        } else if op == O_MULO && !signed && bits == 64 {
            let mut ck: u64 = 0;
            let kb = lv::const_of(b, t.b, &mut ck);
            let ka = !kb && lv::const_of(b, t.a, &mut ck);
            if !kb && !ka {
                let ra = self.use_vreg(t.a);
                let rb = self.use_vreg(t.b);
                self.emit_copy(x::RAX, ra, 8, false);
                let mut mul = m::minit(m::MI_IDIV, 8);
                mul.sub = m::DIV_UMUL;
                mul.src0 = rb;
                mul.fl |= m::MIF_WFLAGS;
                self.emit(mul);
                self.emit_copy(dst, x::RAX, 8, false);
                cc = x::CC_O;
            } else {
                let va = if kb {
                    t.a
                } else {
                    t.b
                };
                let rv = self.use_vreg(va);
                if ck == 0 {
                    self.emit_movi(mf, dst, 0, 8, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if ck == 1 {
                    self.emit_copy(dst, rv, 8, false);
                    let z = mf.new_vreg(false);
                    self.emit_movi(mf, z, 0, 4, false);
                    let mut tst = m::minit(m::MI_TEST_RR, 4);
                    tst.src0 = z;
                    tst.src1 = z;
                    tst.fl |= m::MIF_WFLAGS;
                    self.emit(tst);
                    cc = x::CC_NE;
                } else if ck == 2 {
                    let mut add = m::minit(m::MI_ALU_RR, 8);
                    add.sub = x::ADD as u8;
                    add.dst = dst;
                    add.src0 = rv;
                    add.src1 = rv;
                    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(add);
                    cc = x::CC_B;
                } else if (ck & ck - 1) == 0 {
                    let s = ck.trailing_zeros() as u32;
                    let mut shl = m::minit(m::MI_SHIFT_RI, 8);
                    shl.sub = x::SHL as u8;
                    shl.dst = dst;
                    shl.src0 = rv;
                    shl.imm_idx = mf.push_imm(s);
                    shl.disp = s as i32;
                    shl.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(shl);
                    let hi = mf.new_vreg(false);
                    let mut shr = m::minit(m::MI_SHIFT_RI, 8);
                    shr.sub = x::SHR as u8;
                    shr.dst = hi;
                    shr.src0 = rv;
                    shr.imm_idx = mf.push_imm(64 - s);
                    shr.disp = (64 - s) as i32;
                    shr.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(shr);
                    cc = x::CC_NE;
                } else {
                    let limit = ~0u64 / ck;
                    if ck <= 0x7FFFFFFFu64 {
                        let mut mul = m::minit(m::MI_IMUL_RRI, 8);
                        mul.dst = dst;
                        mul.src0 = rv;
                        mul.imm_idx = mf.push_imm(ck as i64);
                        mul.disp = ck as i32;
                        mul.fl |= m::MIF_WFLAGS;
                        self.emit(mul);
                    } else {
                        let kv = mf.new_vreg(false);
                        self.emit_movi(mf, kv, ck as i64, 8, true);
                        let mut mul = m::minit(m::MI_IMUL_RR, 8);
                        mul.dst = dst;
                        mul.src0 = rv;
                        mul.src1 = kv;
                        mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(mul);
                    }
                    if limit <= 0x7FFFFFFFu64 {
                        let mut cmp = m::minit(m::MI_CMP_RI, 8);
                        cmp.src0 = rv;
                        cmp.imm_idx = mf.push_imm(limit as i64);
                        cmp.disp = limit as i32;
                        cmp.fl |= m::MIF_WFLAGS;
                        self.emit(cmp);
                    } else {
                        let lv_r = mf.new_vreg(false);
                        self.emit_movi(mf, lv_r, limit as i64, 8, true);
                        let mut cmp = m::minit(m::MI_CMP_RR, 8);
                        cmp.src0 = rv;
                        cmp.src1 = lv_r;
                        cmp.fl |= m::MIF_WFLAGS;
                        self.emit(cmp);
                    }
                    cc = x::CC_A;
                }
            }
        } else if op == O_MULO {
            let mut imm: i32 = 0;
            let ib = imm32_of(b, t.b, bits, &mut imm);
            let ia = !ib && imm32_of(b, t.a, bits, &mut imm);
            if ib || ia {
                let va = if ib {
                    t.a
                } else {
                    t.b
                };
                let mut mul = m::minit(m::MI_IMUL_RRI, sz);
                mul.dst = dst;
                mul.src0 = self.use_vreg(va);
                mul.imm_idx = mf.push_imm(imm);
                mul.disp = imm;
                mul.fl |= m::MIF_WFLAGS;
                self.emit(mul);
            } else {
                let (s0, s1) = if self.dies_at(t.b, i) && !self.dies_at(t.a, i) {
                    (self.use_vreg(t.b), self.use_vreg(t.a))
                } else {
                    (self.use_vreg(t.a), self.use_vreg(t.b))
                };
                let mut mul = m::minit(m::MI_IMUL_RR, sz);
                mul.dst = dst;
                mul.src0 = s0;
                mul.src1 = s1;
                mul.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mul);
            }
            cc = x::CC_O;
        } else {
            let op_sz = (bits / 8) as u8;
            let aop = alu_of(op);
            let lb = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == i;
            let la = !lb && op == O_ADDO && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == i;
            let mut z0: u64 = 0;
            if lb || la {
                let (ld_v, reg_v) = if lb {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                let lt = b.insts[ld_v as usize];
                let mem = self.resolve_addr(cr, mf, lt.a, lt.c as i32);
                let mut alu = m::minit(m::MI_ALU_RM, op_sz);
                alu.sub = aop;
                alu.dst = dst;
                alu.src0 = self.use_vreg(reg_v);
                alu.base = mem.base;
                alu.idx = mem.idx;
                alu.scale = mem.scale;
                alu.disp = mem.disp;
                alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                if !signed {
                    alu.fl |= m::MIF_UNSIGNED;
                }
                self.emit(alu);
            } else if op == O_SUBO && !signed && lv::const_of(b, t.a, &mut z0) && z0 == 0 {
                let mut ng = m::minit(m::MI_UNARY, op_sz);
                ng.sub = x::NEG as u8;
                ng.dst = dst;
                ng.src0 = self.use_vreg(t.b);
                ng.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ng);
            } else {
                let mut imm: i32 = 0;
                let ib = imm32_of(b, t.b, bits, &mut imm);
                let ia = !ib && op == O_ADDO && imm32_of(b, t.a, bits, &mut imm);
                if ib || ia {
                    let va = if ib {
                        t.a
                    } else {
                        t.b
                    };
                    let mut alu = m::minit(m::MI_ALU_RI, op_sz);
                    alu.sub = aop;
                    alu.dst = dst;
                    alu.src0 = self.use_vreg(va);
                    alu.imm_idx = mf.push_imm(imm);
                    alu.disp = imm;
                    alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    if !signed {
                        alu.fl |= m::MIF_UNSIGNED;
                    }
                    self.emit(alu);
                } else {
                    let (s0, s1) = if op == O_ADDO && self.dies_at(t.b, i) && !self.dies_at(t.a, i) {
                        (self.use_vreg(t.b), self.use_vreg(t.a))
                    } else {
                        (self.use_vreg(t.a), self.use_vreg(t.b))
                    };
                    let mut alu = m::minit(m::MI_ALU_RR, op_sz);
                    alu.sub = aop;
                    alu.dst = dst;
                    alu.src0 = s0;
                    alu.src1 = s1;
                    alu.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    if !signed {
                        alu.fl |= m::MIF_UNSIGNED;
                    }
                    self.emit(alu);
                }
            }
            if bits >= 32 {
                self.last_sub_res = i;
                self.last_sub_ty = t.ty;
                if op == O_SUBO {
                    self.last_sub_a = t.a;
                    self.last_sub_b = t.b;
                }
            }
            cc = ast::pick(signed, x::CC_O, x::CC_B);
        }
        if cr.lv.carry.len() == b.insts.len() && cr.lv.carry[i as usize] == lv::CARRY_LO {
            return;
        }
        if self.fold_ovf[i as usize] != NONE {
            self.pend_ovf_inst = i;
            self.pend_ovf_cc = cc;
        } else if self.flag_uses[i as usize] != 0 {
            let fv = self.flag_vreg[i as usize];
            let mut set = m::minit(m::MI_SETCC, 1);
            set.sub = cc as u8;
            set.dst = fv;
            set.fl |= m::MIF_RFLAGS;
            self.emit(set);
        }
    }
}

const fn inst_can_fold_load(b: &Body, ut: Inst, l: u32, lsz: u32, lfp: bool, fold_load: &Vector<u32>) bool {
    let op = ut.op;
    if lfp {
        if op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_FDIV {
            let rhs_ok = ut.b == l && ut.a != l;
            let lhs_ok = (op == O_FADD || op == O_FMUL) && ut.a == l && ut.b != l;
            if !rhs_ok && !lhs_ok {
                return false;
            }
            let other = if ut.b == l {
                ut.a
            } else {
                ut.b
            };
            if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
                return false;
            }
            return true;
        }
        if op == O_FCMP {
            let swap = ut.aux == C_OLT || ut.aux == C_OLE;
            let mem_side = if swap {
                ut.a
            } else {
                ut.b
            };
            let reg_side = if swap {
                ut.b
            } else {
                ut.a
            };
            return mem_side == l && reg_side != l;
        }
        return false;
    }
    if op == O_SEXT || op == O_ZEXT {
        return ut.a == l && ut.ty != T_I128 && (lsz == 1 || lsz == 2 || lsz == 4);
    }
    if op == O_ICMP {
        let ok = ut.a == l && ut.b != l || ut.b == l && ut.a != l;
        if !ok {
            return false;
        }
        let other = if ut.a == l {
            ut.b
        } else {
            ut.a
        };
        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
            return false;
        }
        return true;
    }
    if (op == O_ADD || op == O_ADDO || op == O_AND || op == O_OR || op == O_XOR || op == O_MUL) && (lsz == 4 || lsz == 8) {
        if !(ut.a == l && ut.b != l || ut.b == l && ut.a != l) {
            return false;
        }
        let other = if ut.a == l {
            ut.b
        } else {
            ut.a
        };
        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
            return false;
        }
        let mut imm: i32 = 0;
        if imm32_of(b, other, lsz * 8, &mut imm) {
            return false;
        }
        return true;
    }
    if (op == O_SUB || op == O_SUBO) && (lsz == 4 || lsz == 8) {
        return ut.b == l && ut.a != l;
    }
    if op == O_BR && lsz == 1 {
        return ut.a == l;
    }
    if op == O_SELECT && !is_xmm_ty(ut.ty) && ut.ty != T_I128 && (lsz == 4 || lsz == 8) {
        if ut.a == l {
            return false;
        }
        let ok = ut.b == l && ut.c != l || ut.c == l && ut.b != l;
        if !ok {
            return false;
        }
        let other = if ut.b == l {
            ut.c
        } else {
            ut.b
        };
        if (other & (VPARAM | VFLAG)) == 0 && other != VNONE && fold_load[other as usize] != NONE {
            return false;
        }
        return true;
    }
    return false;
}
extend Isel {
    const fn lea_reg_ok(self: &Self, b: &Body, v: Value) bool {
        return v != VNONE && ((v & (VPARAM | VFLAG)) != 0 || !self.skip_inst[v as usize] && self.fold_cmp[v as usize] == NONE && !self.fold_cmp_multi[v as usize] && b.insts[v as usize].op != O_ICONST);
    }

    const fn lea_scaled_ok(self: &Self, b: &Body, def_blk: &Vector<u32>, k: u32, v: Value, ty: u8) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || def_blk[v as usize] != k || self.use_cnt[v as usize] != 1 || self.skip_inst[v as usize] || self.fold_cmp[v as usize] != NONE || self.fold_cmp_multi[v as usize] {
            return false;
        }
        let st = b.insts[v as usize];
        if st.ty != ty {
            return false;
        }
        if st.op == O_SHL {
            let mut sh_k: u64 = 0;
            return lv::const_of(b, st.b, &mut sh_k) && sh_k >= 1 && sh_k <= 3 && st.a != VNONE && ((st.a & (VPARAM | VFLAG)) != 0 || !self.skip_inst[st.a as usize] && self.fold_cmp[st.a as usize] == NONE && !self.fold_cmp_multi[st.a as usize]);
        }
        if st.op == O_MUL && self.twin_mul[v as usize] == NONE && !self.twin_second[v as usize] {
            let mut mk: u64 = 0;
            let mb = lv::const_of(b, st.b, &mut mk) && (mk == 2 || mk == 4 || mk == 8);
            let ma = !mb && lv::const_of(b, st.a, &mut mk) && (mk == 2 || mk == 4 || mk == 8);
            if mb || ma {
                return self.lea_reg_ok(b, ast::pick(mb, st.a, st.b));
            }
        }
        return false;
    }

    const fn cross_cmp_and_ok(self: &Self, b: &Body, ct: Inst, bits: u32) bool {
        for v in [ct.a, ct.b] {
            if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.skip_inst[v as usize] {
                let at = b.insts[v as usize];
                let mut mk: i32 = 0;
                let sub_sk = (at.a & (VPARAM | VFLAG)) == 0 && at.a != VNONE && self.skip_inst[at.a as usize] || (at.b & (VPARAM | VFLAG)) == 0 && at.b != VNONE && self.skip_inst[at.b as usize];
                if sub_sk || !(at.op == O_AND && (imm32_of(b, at.b, bits, &mut mk) || imm32_of(b, at.a, bits, &mut mk))) {
                    return false;
                }
            }
        }
        return true;
    }

    const fn mark_bt_leaf_skip(self: &mut Self, bl: BtLeaf) {
        if bl.tr != VNONE {
            self.skip_inst[bl.tr as usize] = true;
        }
        if bl.and1 != VNONE {
            self.skip_inst[bl.and1 as usize] = true;
        }
        self.skip_inst[bl.sh as usize] = true;
        if bl.mask_and != VNONE {
            self.skip_inst[bl.mask_and as usize] = true;
        }
        if bl.zext_skip != VNONE {
            self.skip_inst[bl.zext_skip as usize] = true;
        }
        if bl.word_skip {
            self.skip_inst[bl.word as usize] = true;
        }
    }
}
