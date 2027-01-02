// LIR return-slot forwarding, heap-to-stack/dead-alloc elimination, division, and fast-math.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::ranges as *;
import lir::opt::thread as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::opt::proofs as *;
import lir::ir as *;
import ir::core as core;
import lir::eval as le;
import lir::verify as lv;
import target::intrin as intrin;
import ast::ast as ast;

extend Opt {
    pub(package) fn return_slot(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.slots.len() == 0 || b.sig == NONE || (b.pool[b.sig as usize + 2] & AGG) == 0 || (self.kept & KB_INSTS) != 0 && ((self.body_ops & OF_MEMBLOCK) == 0 || (self.body_ops & OF_SLOTADDR) == 0) {
            return false;
        }
        let np = b.pool[b.sig as usize];
        let e = b.blocks[0];
        if e.param_len as u32 <= np {
            return false;
        }
        let rp = VPARAM | e.param_start + np;
        let l = (b.pool[b.sig as usize + 2] & ~AGG) as usize;
        let size = b.pool[l];
        let mut s = NONE;
        let mut ncopy: u32 = 0;
        let mut nret: u32 = 0;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PANIC || t.op == O_CALLIND || t.op == O_CALL && (self.call_fx(pk, b, t) & FX_STALL) != 0 {
                    return false;
                }
                if t.op == O_RET {
                    nret += 1;
                }
                self.fuses_all_uses(b, t);
                for u in 0..self.fuses.len() {
                    if self.fuses[u] != rp {
                        continue;
                    }
                    let last = i + 2 == bk.start + bk.len && b.insts[i as usize + 1].op == O_RET;
                    if t.op != O_MEMCPY || t.a != rp || t.b == rp || (t.aux & MEM_VOLATILE) != 0 || int_bits(b, t.c) != Option::<
                        u64
                    >::Some(size) || !last || !is_op(b, t.b, O_SLOTADDR) {
                        return false;
                    }
                    let cs = b.insts[t.b as usize].a;
                    if s == NONE {
                        s = cs;
                    } else if s != cs {
                        return false;
                    }
                    ncopy += 1;
                }
            }
        }
        if s == NONE || ncopy != nret {
            return false;
        }
        if b.slots[s as usize].size != size || b.slots[s as usize].align_log2 as u32 > b.pool[l + 1] {
            return false;
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                self.fuses_all_uses(b, t);
                for u in 0..self.fuses.len() {
                    let v = self.fuses[u];
                    if slot_of(b, v) != s {
                        continue;
                    }
                    let addr = (t.op == O_LOAD || t.op == O_STORE || t.op == O_PTRADD || t.op == O_MEMSET) && v == t.a && (t.op == O_LOAD || t.b != v) || t.op == O_MEMCPY && v == t.a != (v == t.b);
                    if !addr || is_terminator(t.op) {
                        return false;
                    }
                }
            }
        }
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_MEMCPY && t.a == rp {
                b.insts[i] = iconst(T_I8, 0);
                continue;
            }
            if (t.op == O_LOAD || t.op == O_STORE || t.op == O_PTRADD || t.op == O_MEMSET || t.op == O_MEMCPY) && is_op(
                b,
                t.a,
                O_SLOTADDR,
            ) && b.insts[t.a as usize].a == s {
                b.insts.index_mut(i).a = rp;
            }
            if t.op == O_MEMCPY && is_op(b, t.b, O_SLOTADDR) && b.insts[t.b as usize].a == s {
                b.insts.index_mut(i).b = rp;
            }
        }
        self.forget_insts();
        return true;
    }

    pub(module) const fn same_layout(b: &Body, l1: u32, l2: u32) bool {
        if l1 == l2 {
            return true;
        }
        let a = l1 as usize;
        let c = l2 as usize;
        if b.pool[a] != b.pool[c] || b.pool[a + 1] != b.pool[c + 1] || b.pool[a + 2] != b.pool[c + 2] {
            return false;
        }
        let n = b.pool[a + 2] as usize;
        for i in 0..n {
            if b.pool[a + 3 + 2 * i] != b.pool[c + 3 + 2 * i] || b.pool[a + 4 + 2 * i] != b.pool[c + 4 + 2 * i] {
                return false;
            }
        }
        return true;
    }

    const fn ft_base_off(b: &Body, v0: Value, s: u32, rp: Value) (u8, i64) {
        let mut v = v0;
        let mut off: i64 = 0;
        for _ in 0..4u32 {
            if v == rp {
                return (2, off);
            }
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                return (0, 0);
            }
            let t = b.insts[v as usize];
            if t.op == O_SLOTADDR && t.a == s {
                return (1, off);
            }
            if t.op == O_PTRADD && t.b == VNONE {
                off += t.c as i32;
                v = t.a;
                continue;
            }
            return (0, 0);
        }
        return (0, 0);
    }

    const fn ft_arm_ok(
        b: &Body,
        arm: u32,
        call_blk: u32,
        call_i: u32,
        s: u32,
        rp: Value,
        tag_v: Value,
        tag_off: i64,
        tag_ty: u8,
        arm_tag: u64,
        allow_unreach: bool,
    ) bool {
        let ba = b.blocks[arm as usize];
        if ba.len == 0 {
            return false;
        }
        let term = b.insts[(ba.start + ba.len - 1) as usize];
        if allow_unreach && term.op == O_UNREACHABLE && ba.len == 1 {
            return true;
        }
        if term.op != O_RET || term.a != VNONE {
            return false;
        }
        let mut wrote_tag = false;
        let mut tmp_slot: u32 = NONE;
        let mut tmp_src_off: i64 = 0;
        let mut tmp_len: u64 = 0;
        let mut tmp_active = false;
        for i in ba.start..ba.start + ba.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_ICONST || t.op == O_PTRADD || t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC || t.op == O_SLOTADDR {
                continue;
            }
            if t.op == O_LOAD {
                if (t.aux & MEM_VOLATILE) != 0 {
                    return false;
                }
                let (kd, _) = Opt::ft_base_off(b, t.a, s, rp);
                let from_tmp = tmp_slot != NONE && is_op(b, t.a, O_SLOTADDR) && b.insts[t.a as usize].a == tmp_slot;
                if kd != 1 && !from_tmp {
                    return false;
                }
                continue;
            }
            if t.op == O_STORE {
                if (t.aux & MEM_VOLATILE) != 0 {
                    return false;
                }
                let (dk, doff0) = Opt::ft_base_off(b, t.a, s, rp);
                if dk != 2 {
                    return false;
                }
                let doff = doff0 + (t.c as i32) as i64;
                let sv = t.b;
                if doff == tag_off && b.type_of(sv) == tag_ty {
                    if sv == tag_v || int_bits(b, sv) == Option::<u64>::Some(arm_tag) {
                        wrote_tag = true;
                        continue;
                    }
                    return false;
                }
                if sv == VNONE || (sv & (VPARAM | VFLAG)) != 0 {
                    return false;
                }
                let in_arm = sv >= ba.start && sv < i;
                let in_call_blk = sv > call_i && sv < b.blocks[call_blk as usize].start + b.blocks[call_blk as usize].len;
                if !in_arm && !in_call_blk {
                    return false;
                }
                let lt = b.insts[sv as usize];
                if lt.op != O_LOAD || (lt.aux & MEM_VOLATILE) != 0 || lt.ty != b.type_of(sv) {
                    return false;
                }
                let (sk, soff0) = Opt::ft_base_off(b, lt.a, s, rp);
                if sk != 1 || soff0 + (lt.c as i32) as i64 != doff {
                    return false;
                }
                continue;
            }
            if t.op == O_MEMCPY {
                if (t.aux & MEM_VOLATILE) != 0 {
                    return false;
                }
                let len_opt = int_bits(b, t.c);
                if len_opt.is_none() {
                    return false;
                }
                let len = len_opt.unwrap();
                let (dk, doff) = Opt::ft_base_off(b, t.a, s, rp);
                let (sk, soff) = Opt::ft_base_off(b, t.b, s, rp);
                if dk == 2 && sk == 1 && doff == soff {
                    continue;
                }
                if !tmp_active && is_op(b, t.a, O_SLOTADDR) && b.insts[t.a as usize].a != s && sk == 1 {
                    tmp_slot = b.insts[t.a as usize].a;
                    tmp_src_off = soff;
                    tmp_len = len;
                    tmp_active = true;
                    continue;
                }
                if tmp_active && dk == 2 && is_op(b, t.b, O_SLOTADDR) && b.insts[t.b as usize].a == tmp_slot && doff == tmp_src_off && len == tmp_len {
                    tmp_active = false;
                    continue;
                }
                return false;
            }
            return false;
        }
        return wrote_tag && !tmp_active;
    }

    fn ft_rp_safe(self: &mut Self, b: &Body, rp: Value) bool {
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let k_ret = bk.len != 0 && b.insts[(bk.start + bk.len - 1) as usize].op == O_RET;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_ICONST || t.op == O_FCONST || t.op == O_WCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR || t.op == O_PTRADD && t.b == VNONE {
                    continue;
                }
                self.fuses_all_uses(b, t);
                for u in 0..self.fuses.len() {
                    let v = self.fuses[u];
                    if v == VNONE || (v & VFLAG) != 0 || b.type_of(v) != T_PTR {
                        continue;
                    }
                    let (kd, _) = Opt::ft_base_off(b, v, NONE, rp);
                    if kd != 2 {
                        continue;
                    }
                    let is_write = t.op == O_STORE && t.a == v && t.b != v || t.op == O_MEMCPY && t.a == v && t.b != v && t.c != v || t.op == O_MEMSET && t.a == v && t.b != v && t.c != v;
                    if !is_write || !k_ret {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    /// Eliminates redundant enum-tag dispatch and slot copies on tail calls returning the caller's
    /// own return value or aggregate sret layout. For scalar returns, collapses trivial compare-
    /// and-return diamonds into a direct `O_RET`; for aggregate sret returns, redirects the callee's
    /// sret argument from a temporary local slot to the caller's `rp` once every tag arm is proved
    /// to forward the temporary unchanged and `ft_rp_safe` confirms no aliasing with `rp`.
    pub(package) fn forward_tail_enum(self: &mut Self, pk: &Package, b: &mut Body) bool {
        let _ = pk;
        if b.naked || b.sig == NONE || b.blocks.len() < 3 || (self.kept & KB_INSTS) != 0 && ((self.body_ops & OF_CALL) == 0 || (self.body_ops & (OF_BR | OF_SWITCH)) == 0) {
            return false;
        }
        let ret_word = b.pool[b.sig as usize + 2];
        let is_agg = (ret_word & AGG) != 0;
        let mut changed = false;
        if !is_agg {
            if ret_word == T_NONE as u32 {
                return false;
            }
            let ret_ty = ret_word as u8;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                if bk.len < 3 {
                    continue;
                }
                let br_i = bk.start + bk.len - 1;
                let term = b.insts[br_i as usize];
                if term.op != O_BR || term.a == VNONE || (term.a & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                if b.edge_nargs(term.b) != 0 || b.edge_nargs(term.c) != 0 {
                    continue;
                }
                let cmp = b.insts[term.a as usize];
                if cmp.op != O_ICMP || cmp.aux != C_EQ && cmp.aux != C_NE {
                    continue;
                }
                let (cv, cval) = if let Some(c) = int_bits(b, cmp.b) {
                    (cmp.a, c)
                } else if let Some(c) = int_bits(b, cmp.a) {
                    (cmp.b, c)
                } else {
                    continue;
                };
                if cv == VNONE || (cv & (VPARAM | VFLAG)) != 0 || cv < bk.start || cv >= br_i {
                    continue;
                }
                let tc = b.insts[cv as usize];
                if tc.op != O_CALL && tc.op != O_CALLIND || tc.ty != ret_ty {
                    continue;
                }
                let mut pure_after = true;
                for i in cv + 1..br_i {
                    let ti = b.insts[i as usize];
                    if ti.op != O_ICMP && ti.op != O_ICONST {
                        pure_after = false;
                        break;
                    }
                }
                if !pure_after {
                    continue;
                }
                let eq_blk = ast::pick(cmp.aux == C_EQ, b.edge_target(term.b), b.edge_target(term.c));
                let ne_blk = ast::pick(cmp.aux == C_EQ, b.edge_target(term.c), b.edge_target(term.b));
                let be = b.blocks[eq_blk as usize];
                let bn = b.blocks[ne_blk as usize];
                if be.len == 0 || bn.len == 0 {
                    continue;
                }
                let te = b.insts[(be.start + be.len - 1) as usize];
                let tn = b.insts[(bn.start + bn.len - 1) as usize];
                if te.op != O_RET || tn.op != O_RET || tn.a != cv {
                    continue;
                }
                if te.a != cv && int_bits(b, te.a) != Option::<u64>::Some(cval) {
                    continue;
                }
                let mut arms_pure = true;
                for i in be.start..be.start + be.len - 1 {
                    if b.insts[i as usize].op != O_ICONST {
                        arms_pure = false;
                        break;
                    }
                }
                for i in bn.start..bn.start + bn.len - 1 {
                    if b.insts[i as usize].op != O_ICONST {
                        arms_pure = false;
                        break;
                    }
                }
                if !arms_pure {
                    continue;
                }
                for di in cv + 1..br_i {
                    b.insts[di as usize] = iconst(T_I8, 0);
                }
                b.insts[br_i as usize] = Inst { op: O_RET, ty: T_NONE, aux: 0, a: cv, b: VNONE, c: VNONE };
                changed = true;
            }
            if changed {
                self.forget();
            }
            return changed;
        }
        // Aggregate sret path: verify callee writes a matching local slot forwarded across all tag arms.
        let np = b.pool[b.sig as usize];
        let e0 = b.blocks[0];
        if e0.param_len as u32 <= np {
            return false;
        }
        let rp = VPARAM | e0.param_start + np;
        let ret_layout = ret_word & ~AGG;
        let ret_size = b.pool[ret_layout as usize];
        let ret_align = b.pool[ret_layout as usize + 1];
        let mut rp_checked: u8 = 0;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if bk.len < 3 {
                continue;
            }
            let term_i = bk.start + bk.len - 1;
            let term = b.insts[term_i as usize];
            if term.op != O_BR && term.op != O_SWITCH {
                continue;
            }
            let mut ci = NONE;
            let mut s = NONE;
            for i in bk.start..term_i {
                let t = b.insts[i as usize];
                if t.op == O_CALL || t.op == O_CALLIND {
                    ci = i;
                }
            }
            if ci == NONE {
                continue;
            }
            let tc = b.insts[ci as usize];
            let c_np = b.pool[tc.b as usize];
            let c_ret = b.pool[tc.b as usize + 2];
            if (c_ret & AGG) == 0 || tc.aux as u32 != c_np + 1 {
                continue;
            }
            if !Opt::same_layout(b, ret_layout, c_ret & ~AGG) {
                continue;
            }
            let sret_arg = b.pool[(tc.c + c_np) as usize];
            if !is_op(b, sret_arg, O_SLOTADDR) {
                continue;
            }
            s = b.insts[sret_arg as usize].a;
            if b.slots[s as usize].size != ret_size || b.slots[s as usize].align_log2 as u32 > ret_align {
                continue;
            }
            let mut s_in_args = false;
            for q in 0..c_np {
                let a = b.pool[(tc.c + q) as usize];
                let (ak, _) = Opt::ft_base_off(b, a, s, rp);
                if ak == 1 {
                    s_in_args = true;
                    break;
                }
            }
            if s_in_args {
                continue;
            }
            let mut after_ok = true;
            for i in ci + 1..term_i {
                let t = b.insts[i as usize];
                if t.op == O_ICONST || t.op == O_PTRADD || t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC || t.op == O_ICMP {
                    continue;
                }
                if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 {
                    let (lk, _) = Opt::ft_base_off(b, t.a, s, rp);
                    if lk == 1 {
                        continue;
                    }
                }
                after_ok = false;
                break;
            }
            if !after_ok {
                continue;
            }
            let mut cond_val = VNONE;
            let mut br_c0: u64 = 0;
            let mut br_eq = true;
            if term.op == O_BR {
                if term.a == VNONE || (term.a & (VPARAM | VFLAG)) != 0 || b.edge_nargs(term.b) != 0 || b.edge_nargs(
                    term.c,
                ) != 0 {
                    continue;
                }
                let cmp = b.insts[term.a as usize];
                if cmp.op != O_ICMP || cmp.aux != C_EQ && cmp.aux != C_NE {
                    continue;
                }
                br_eq = cmp.aux == C_EQ;
                if let Some(c) = int_bits(b, cmp.b) {
                    cond_val = cmp.a;
                    br_c0 = c;
                } else if let Some(c) = int_bits(b, cmp.a) {
                    cond_val = cmp.b;
                    br_c0 = c;
                } else {
                    continue;
                }
            } else {
                cond_val = term.a;
            }
            let mut tag_v = cond_val;
            if tag_v != VNONE && (tag_v & (VPARAM | VFLAG)) == 0 && tag_v > ci && tag_v < term_i {
                let tt = b.insts[tag_v as usize];
                if tt.op == O_ZEXT || tt.op == O_SEXT || tt.op == O_TRUNC {
                    tag_v = tt.a;
                }
            }
            if tag_v == VNONE || (tag_v & (VPARAM | VFLAG)) != 0 || tag_v <= ci || tag_v >= term_i {
                continue;
            }
            let tag_ld = b.insts[tag_v as usize];
            if tag_ld.op != O_LOAD || (tag_ld.aux & MEM_RANGE) == 0 || (tag_ld.aux & MEM_VOLATILE) != 0 {
                continue;
            }
            let (tk, toff0) = Opt::ft_base_off(b, tag_ld.a, s, rp);
            if tk != 1 {
                continue;
            }
            let tag_off = toff0 + (tag_ld.c as i32) as i64;
            let tag_ty = tag_ld.ty;
            let max_tag = tag_ld.b as u64;
            let mut all_ok = true;
            if term.op == O_BR {
                if max_tag != 1 || br_c0 > 1 {
                    continue;
                }
                let eq_blk = ast::pick(br_eq, b.edge_target(term.b), b.edge_target(term.c));
                let ne_blk = ast::pick(br_eq, b.edge_target(term.c), b.edge_target(term.b));
                if !Opt::ft_arm_ok(b, eq_blk, k as u32, ci, s, rp, tag_v, tag_off, tag_ty, br_c0, false) || !Opt::ft_arm_ok(
                    b,
                    ne_blk,
                    k as u32,
                    ci,
                    s,
                    rp,
                    tag_v,
                    tag_off,
                    tag_ty,
                    1 - br_c0,
                    false,
                ) {
                    all_ok = false;
                }
            } else {
                let nc = term.aux as u32;
                let mut seen_mask: u64 = 0;
                if max_tag >= 63 {
                    continue;
                }
                for si in 0..nc {
                    let ed = b.switch_edge(term, si);
                    if b.edge_nargs(ed) != 0 {
                        all_ok = false;
                        break;
                    }
                    let cv = b.pool[(term.b + si) as usize] as u64;
                    if cv > max_tag {
                        all_ok = false;
                        break;
                    }
                    seen_mask |= 1u64 << cv;
                    if !Opt::ft_arm_ok(b, b.edge_target(ed), k as u32, ci, s, rp, tag_v, tag_off, tag_ty, cv, false) {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    let def_ed = b.switch_edge(term, nc);
                    if b.edge_nargs(def_ed) != 0 {
                        all_ok = false;
                    } else {
                        let def_blk = b.edge_target(def_ed);
                        let full_mask = (1u64 << max_tag + 1) - 1;
                        let rem = full_mask & ~seen_mask;
                        if rem == 0 {
                            let bd = b.blocks[def_blk as usize];
                            if bd.len != 1 || b.insts[bd.start as usize].op != O_UNREACHABLE {
                                all_ok = false;
                            }
                        } else if (rem & rem - 1) == 0 {
                            let mut rem_tag: u64 = 0;
                            let mut tmp = rem;
                            while (tmp & 1) == 0 {
                                tmp >>= 1;
                                rem_tag += 1;
                            }
                            if !Opt::ft_arm_ok(b, def_blk, k as u32, ci, s, rp, tag_v, tag_off, tag_ty, rem_tag, true) {
                                all_ok = false;
                            }
                        } else {
                            all_ok = false;
                        }
                    }
                }
            }
            // Redirect the callee's sret argument to `rp`, neutralize dead tag loads, and emit `O_RET`.
            if !all_ok {
                continue;
            }
            if rp_checked == 0 {
                rp_checked = ast::pick(self.ft_rp_safe(b, rp), 1u8, 2u8);
            }
            if rp_checked == 2 {
                break;
            }
            let new_at = b.pool.len() as u32;
            for q in 0..c_np {
                let a = b.pool[(tc.c + q) as usize];
                b.pool.push(a);
            }
            b.pool.push(rp);
            let mut new_tc = tc;
            new_tc.c = new_at;
            b.insts[ci as usize] = new_tc;
            for di in ci + 1..term_i {
                b.insts[di as usize] = iconst(T_I8, 0);
            }
            b.insts[term_i as usize] = Inst { op: O_RET, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE };
            changed = true;
        }
        if changed {
            self.forget();
        }
        return changed;
    }

    const fn h2s_icmp_ub(b: &Body, cmp: Inst, v: Value, want_true: bool, bits: u32, max_v: u64, nonneg: bool) u64 {
        if cmp.op != O_ICMP || cmp.aux > C_UGE {
            return u64::MAX;
        }
        let mut c = cmp.aux;
        let mut kv: u64 = 0;
        if cmp.a == v {
            if let Some(k) = int_bits(b, cmp.b) {
                kv = k & max_v;
            } else {
                return u64::MAX;
            }
        } else if cmp.b == v {
            if let Some(k) = int_bits(b, cmp.a) {
                kv = k & max_v;
                if c == C_SLT {
                    c = C_SGT;
                } else if c == C_SLE {
                    c = C_SGE;
                } else if c == C_SGT {
                    c = C_SLT;
                } else if c == C_SGE {
                    c = C_SLE;
                } else if c == C_ULT {
                    c = C_UGT;
                } else if c == C_ULE {
                    c = C_UGE;
                } else if c == C_UGT {
                    c = C_ULT;
                } else if c == C_UGE {
                    c = C_ULE;
                }
            } else {
                return u64::MAX;
            }
        } else {
            return u64::MAX;
        }
        if !want_true {
            if c == C_EQ {
                c = C_NE;
            } else if c == C_NE {
                c = C_EQ;
            } else if c == C_SLT {
                c = C_SGE;
            } else if c == C_SLE {
                c = C_SGT;
            } else if c == C_SGT {
                c = C_SLE;
            } else if c == C_SGE {
                c = C_SLT;
            } else if c == C_ULT {
                c = C_UGE;
            } else if c == C_ULE {
                c = C_UGT;
            } else if c == C_UGT {
                c = C_ULE;
            } else if c == C_UGE {
                c = C_ULT;
            }
        }
        if c == C_EQ || c == C_ULE {
            return kv;
        }
        if c == C_ULT && kv > 0 {
            return kv - 1;
        }
        if (c == C_SLE || c == C_SLT) && nonneg {
            let sk = sign_extend(kv, bits);
            if sk >= 0 {
                let u = sk as u64;
                if c == C_SLE {
                    return u;
                }
                if u > 0 {
                    return u - 1;
                }
            }
        }
        return u64::MAX;
    }

    fn h2s_is_nonneg(self: &Self, pk: &Package, b: &Body, blk: u32, at_inst: u32, v: Value) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        let ty = b.type_of(v);
        let bits = type_bits(ty, pk.ptr_bytes);
        if !is_int(ty) || bits == 0 || bits > 64 {
            return false;
        }
        let smin_hi = (1u64 << (bits - 1) as u64) - 1;
        if let Some(k) = int_bits(b, v) {
            return (k & width_mask(ty, pk.ptr_bytes)) <= smin_hi;
        }
        if (v & VPARAM) != 0 {
            let ep = entry_param(b, v);
            if ep != NONE && ep < 64 && (b.bools >> ep as u64 & 1) != 0 {
                return true;
            }
            if let Some((sg, lo, hi)) = param_range(b, v) {
                if !sg && hi <= smin_hi || sg && lo as i64 >= 0 {
                    return true;
                }
            }
        } else {
            let (_, hi) = int_bounds(b, v, pk.ptr_bytes, 3);
            if hi <= smin_hi {
                return true;
            }
        }
        let mut cur = blk;
        for _ in 0..32u32 {
            if cur == NONE || cur as usize >= b.blocks.len() {
                break;
            }
            let bk = b.blocks[cur as usize];
            let hi = ast::pick(cur == blk && at_inst != NONE, at_inst, bk.start + bk.len);
            for i in bk.start..hi {
                let at = b.insts[i as usize];
                if at.op == O_ASSUME && (at.aux & AK_MASK) == AK_COND && at.a != VNONE && (at.a & (VPARAM | VFLAG)) == 0 {
                    let cmp = b.insts[at.a as usize];
                    if cmp.op == O_ICMP {
                        let ok = cmp.a == v && int_bits(b, cmp.b) == Some(0u64) && (cmp.aux == C_SGE || cmp.aux == C_SGT) || cmp.b == v && int_bits(
                            b,
                            cmp.a,
                        ) == Some(0u64) && (cmp.aux == C_SLE || cmp.aux == C_SLT);
                        if ok {
                            return true;
                        }
                    }
                }
            }
            if cur == 0 || cur as usize >= self.idom.len() {
                break;
            }
            let id = self.idom[cur as usize];
            if id == NONE || id == cur {
                break;
            }
            cur = id;
        }
        return false;
    }

    // Computes a standalone unsigned upper bound on allocation size `v` at `(blk, at_inst)` for
    // heap-to-stack promotion (`dead_allocs`). Combines parameter/field/call-summary ranges,
    // recursive overflow-checked arithmetic bounds up to `depth`, and dominating branch guards.
    // Returns `u64::MAX` when no finite bound can be proved.
    fn h2s_ubound(self: &Self, pk: &Package, b: &Body, blk: u32, at_inst: u32, v: Value, depth: u32) u64 {
        if v == VNONE || (v & VFLAG) != 0 {
            return u64::MAX;
        }
        let ty = b.type_of(v);
        let bits = type_bits(ty, pk.ptr_bytes);
        if !is_int(ty) || bits == 0 || bits > 64 {
            return u64::MAX;
        }
        let mask = width_mask(ty, pk.ptr_bytes);
        if let Some(k) = int_bits(b, v) {
            return k & mask;
        }
        let mut best = u64::MAX;
        if (v & VPARAM) != 0 {
            let ep = entry_param(b, v);
            if ep != NONE {
                if ep < 64 && (b.bools >> ep as u64 & 1) != 0 {
                    best = 1;
                }
                if let Some((sg, lo, hi)) = param_range(b, v) {
                    if !sg || lo as i64 >= 0 && hi as i64 >= 0 {
                        best = best.min(hi & mask);
                    }
                }
            } else if depth != 0 {
                let pidx = v & ~VPARAM;
                let mut pb: u32 = NONE;
                for q in 0..self.order.len() {
                    let bk_id = self.order[q];
                    let bk = b.blocks[bk_id as usize];
                    if pidx >= bk.param_start && pidx < bk.param_start + bk.param_len as u32 {
                        pb = bk_id;
                        break;
                    }
                }
                if pb != NONE && pb != 0 {
                    let pi = pidx - b.blocks[pb as usize].param_start;
                    let mut pmax: u64 = 0;
                    let mut any_in = false;
                    let mut ok_in = true;
                    for pe in self.pred_at[pb as usize]..self.pred_at[pb as usize + 1] {
                        let pr = self.preds[pe as usize];
                        if self.rpo[pr as usize] == NONE {
                            continue;
                        }
                        let pt = term(b, pr);
                        let mut te = Vector::<u32>::new();
                        b.succ_edges(pt, &mut te);
                        for ei in 0..te.len() {
                            if b.edge_target(te[ei]) != pb {
                                continue;
                            }
                            let arg = b.edge_arg(te[ei], pi);
                            if arg == v {
                                continue;
                            }
                            any_in = true;
                            let au = self.h2s_ubound(pk, b, pr, NONE, arg, depth - 1);
                            if au == u64::MAX {
                                ok_in = false;
                                break;
                            }
                            if au > pmax {
                                pmax = au;
                            }
                        }
                        if !ok_in {
                            break;
                        }
                    }
                    if any_in && ok_in && pmax < best {
                        best = pmax;
                    }
                }
            }
        } else {
            let (_, ib_hi) = int_bounds(b, v, pk.ptr_bytes, 3);
            if ib_hi < best {
                best = ib_hi;
            }
            let t = b.insts[v as usize];
            if t.op == O_LOAD && b.field_ranges.len() != 0 && (t.aux & MEM_VOLATILE) == 0 {
                if self.blk_of[v as usize] == 0 {
                    let mut clean = true;
                    let e0 = b.blocks[0];
                    for ii in e0.start..v {
                        if writes_memory(b.insts[ii as usize]) {
                            clean = false;
                            break;
                        }
                    }
                    if clean {
                        if let Some((sg, lo, hi)) = field_range_of(b, t) {
                            if !sg || lo as i64 >= 0 && hi as i64 >= 0 {
                                best = best.min(hi & mask);
                            }
                        }
                    }
                }
            } else if t.op == O_CALL && t.a as usize < self.has_csum.len() && self.has_csum[t.a as usize] {
                let cs = self.csums[t.a as usize];
                if (cs.ret_flags & RET_BOOL) != 0 {
                    best = best.min(1);
                } else if (cs.ret_flags & RET_RANGE) != 0 && cs.ret_lo >= 0 && cs.ret_hi >= 0 {
                    best = best.min(cs.ret_hi as u64 & mask);
                }
            } else if depth != 0 {
                let d1 = depth - 1;
                let vb = self.blk_of[v as usize];
                if t.op == O_MUL {
                    let ua = self.h2s_ubound(pk, b, vb, v, t.a, d1);
                    let ub = self.h2s_ubound(pk, b, vb, v, t.b, d1);
                    if ua != u64::MAX && ub != u64::MAX {
                        if ua == 0 || ub == 0 {
                            best = 0;
                        } else if ua <= mask / ub {
                            best = best.min(ua * ub);
                        }
                    }
                } else if t.op == O_SHL {
                    if let Some(sh) = int_bits(b, t.b) {
                        if sh < 16 {
                            let ua = self.h2s_ubound(pk, b, vb, v, t.a, d1);
                            if ua != u64::MAX && ua <= mask >> sh {
                                best = best.min(ua << sh);
                            }
                        }
                    }
                } else if t.op == O_ADD {
                    let ua = self.h2s_ubound(pk, b, vb, v, t.a, d1);
                    let ub = self.h2s_ubound(pk, b, vb, v, t.b, d1);
                    if ua != u64::MAX && ub != u64::MAX && ua <= mask - ub {
                        best = best.min(ua + ub);
                    }
                } else if t.op == O_UREM {
                    let ua = self.h2s_ubound(pk, b, vb, v, t.a, d1);
                    if ua < best {
                        best = ua;
                    }
                    let ub = self.h2s_ubound(pk, b, vb, v, t.b, d1);
                    if ub != u64::MAX && ub > 0 && ub - 1 < best {
                        best = ub - 1;
                    }
                } else if t.op == O_UDIV {
                    if let Some(dv) = int_bits(b, t.b) {
                        if dv > 0 {
                            let ua = self.h2s_ubound(pk, b, vb, v, t.a, d1);
                            if ua != u64::MAX {
                                best = best.min(ua / dv);
                            }
                        }
                    }
                } else if t.op == O_ZEXT {
                    let st = b.type_of(t.a);
                    let sm = width_mask(st, pk.ptr_bytes);
                    best = best.min(sm);
                    let ua = self.h2s_ubound(pk, b, vb, v, t.a, d1);
                    if ua < best {
                        best = ua;
                    }
                } else if t.op == O_TRUNC {
                    let ua = self.h2s_ubound(pk, b, vb, v, t.a, d1);
                    if ua <= mask && ua < best {
                        best = ua;
                    }
                } else if t.op == O_SELECT {
                    let ua = self.h2s_ubound(pk, b, vb, v, t.b, d1);
                    let ub = self.h2s_ubound(pk, b, vb, v, t.c, d1);
                    if ua != u64::MAX && ub != u64::MAX {
                        best = best.min(ua.max(ub));
                    }
                    if t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 {
                        let cmp = b.insts[t.a as usize];
                        if cmp.op == O_ICMP {
                            let nn_b = self.h2s_is_nonneg(pk, b, vb, v, t.b);
                            let nn_c = self.h2s_is_nonneg(pk, b, vb, v, t.c);
                            let tb_u = Opt::h2s_icmp_ub(b, cmp, t.b, true, bits, mask, nn_b);
                            let tc_u = Opt::h2s_icmp_ub(b, cmp, t.c, false, bits, mask, nn_c);
                            let u1 = ua.min(tb_u);
                            let u2 = ub.min(tc_u);
                            if u1 != u64::MAX && u2 != u64::MAX {
                                best = best.min(u1.max(u2));
                            }
                        }
                    }
                }
            }
        }
        let nn = self.h2s_is_nonneg(pk, b, blk, at_inst, v);
        let mut cur = blk;
        for _ in 0..32u32 {
            if cur == NONE || cur as usize >= b.blocks.len() {
                break;
            }
            let bk = b.blocks[cur as usize];
            let hi = ast::pick(cur == blk && at_inst != NONE, at_inst, bk.start + bk.len);
            for i in bk.start..hi {
                let at = b.insts[i as usize];
                if at.op == O_ASSUME && (at.aux & AK_MASK) == AK_COND && at.a != VNONE && (at.a & (VPARAM | VFLAG)) == 0 {
                    let u = Opt::h2s_icmp_ub(b, b.insts[at.a as usize], v, true, bits, mask, nn);
                    if u < best {
                        best = u;
                    }
                }
            }
            if cur == 0 || cur as usize >= self.idom.len() {
                break;
            }
            let id = self.idom[cur as usize];
            if id == NONE || id == cur {
                break;
            }
            let it = term(b, id);
            if it.op == O_BR && it.a != VNONE && (it.a & (VPARAM | VFLAG)) == 0 {
                let tt = b.edge_target(it.b);
                let ft = b.edge_target(it.c);
                let mut tt_preds: u32 = 0;
                for pe in self.pred_at[tt as usize]..self.pred_at[tt as usize + 1] {
                    if self.rpo[self.preds[pe as usize] as usize] != NONE {
                        tt_preds += 1;
                    }
                }
                let mut ft_preds: u32 = 0;
                for pe in self.pred_at[ft as usize]..self.pred_at[ft as usize + 1] {
                    if self.rpo[self.preds[pe as usize] as usize] != NONE {
                        ft_preds += 1;
                    }
                }
                let dom_t = tt != ft && tt_preds == 1 && self.dominates(tt, cur);
                let dom_f = tt != ft && ft_preds == 1 && self.dominates(ft, cur);
                if dom_t != dom_f {
                    let u = Opt::h2s_icmp_ub(b, b.insts[it.a as usize], v, dom_t, bits, mask, nn);
                    if u < best {
                        best = u;
                    }
                }
            }
            cur = id;
        }
        return best;
    }

    const fn alloc_kind_args(pk: &Package, b: &Body, t: Inst) (u8, Value, Value) {
        let raw = pk.spell(pk.syms[b.syms[t.a as usize] as usize].name);
        let nm = if raw.starts_with("__sc_x_") {
            raw.slice(7, raw.len())
        } else {
            raw
        };
        if (nm == "malloc" || nm == "sc_lk_malloc") && t.aux == 1 || nm == "sc_lk_malloc_idx" && t.aux == 2 {
            return (1, b.pool[t.c as usize], VNONE);
        }
        if (nm == "calloc" || nm == "sc_lk_calloc") && t.aux == 2 {
            return (2, b.pool[t.c as usize], b.pool[t.c as usize + 1]);
        }
        if (nm == "realloc" || nm == "sc_lk_realloc") && t.aux == 2 && int_bits(b, b.pool[t.c as usize]) == Some(0u64) {
            return (1, b.pool[t.c as usize + 1], VNONE);
        }
        if nm == "aligned_alloc" && t.aux == 2 {
            return (3, b.pool[t.c as usize + 1], b.pool[t.c as usize]);
        }
        if (nm == "_aligned_malloc" || nm == "sc_lk_aligned_alloc") && t.aux == 2 {
            return (3, b.pool[t.c as usize], b.pool[t.c as usize + 1]);
        }
        return (0, VNONE, VNONE);
    }

    const fn validate_alloc_layout(sz: u64, al: u64, zero: bool) (u32, u8, bool) {
        if sz == 0 || sz > H2S_MAX_ONE as u64 || al == 0 || al > 64 || (al & al - 1) != 0 {
            return (0, 0, false);
        }
        return (sz as u32, (al.trailing_zeros() as u8).max(4), zero);
    }

    fn alloc_layout_ub(self: &Self, pk: &Package, b: &Body, blk: u32, at_inst: u32, t: Inst) (u32, u8, bool) {
        let (csz, cal, cz) = Opt::alloc_layout(pk, b, t);
        if csz != 0 {
            return (csz, cal, cz);
        }
        let (kind, a0, a1) = Opt::alloc_kind_args(pk, b, t);
        let mut sz: u64 = 0;
        let mut al: u64 = 16;
        let mut zero = false;
        if kind == 1 {
            let u = self.h2s_ubound(pk, b, blk, at_inst, a0, 5);
            if u != u64::MAX {
                sz = u.max(1);
            }
        } else if kind == 2 {
            let ua = self.h2s_ubound(pk, b, blk, at_inst, a0, 5);
            let um = self.h2s_ubound(pk, b, blk, at_inst, a1, 5);
            if ua != u64::MAX && um != u64::MAX && ua <= H2S_MAX_ONE as u64 && um <= H2S_MAX_ONE as u64 {
                sz = (ua * um).max(1);
                zero = true;
            }
        } else if kind == 3 {
            if let Some(a) = int_bits(b, a1) {
                let u = self.h2s_ubound(pk, b, blk, at_inst, a0, 5);
                if u != u64::MAX {
                    al = a;
                    sz = u.max(1);
                }
            }
        }
        return Opt::validate_alloc_layout(sz, al, zero);
    }

    const fn alloc_layout(pk: &Package, b: &Body, t: Inst) (u32, u8, bool) {
        let (kind, a0, a1) = Opt::alloc_kind_args(pk, b, t);
        let mut sz: u64 = 0;
        let mut al: u64 = 16;
        let mut zero = false;
        if kind == 1 {
            if let Some(n) = int_bits(b, a0) {
                sz = n;
            }
        } else if kind == 2 {
            if let (Some(na), Some(nm2)) = (int_bits(b, a0), int_bits(b, a1)) {
                if na > 0 && nm2 > 0 && na <= H2S_MAX_ONE as u64 && nm2 <= H2S_MAX_ONE as u64 {
                    sz = na * nm2;
                    zero = true;
                }
            }
        } else if kind == 3 {
            if let (Some(n), Some(a)) = (int_bits(b, a0), int_bits(b, a1)) {
                sz = n;
                al = a;
            }
        }
        return Opt::validate_alloc_layout(sz, al, zero);
    }

    /// Eliminates unused heap allocations, promotes bounded non-escaping allocations to stack slots
    /// (heap-to-stack, including bounded `realloc` chains), and delegates read-only `memcpy`-fed
    /// allocations to `heap_fwd`. Disabled for `b.naked` and constant-time `b.ct` bodies on the
    const fn is_free_call(self: &Self, pk: &Package, b: &Body, t: Inst) bool {
        if t.op != O_CALL {
            return false;
        }
        return named_alloc(pk, b, t) == ALLOC_FREE || t.a as usize < self.has_csum.len() && self.has_csum[t.a as usize] && (self.csums[t.a as usize].ret_flags & RET_FREE_P0) != 0;
    }

    /// heap-to-stack and forwarding paths; verifies every path frees once and no pointer escapes.
    pub(package) fn dead_allocs(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_DCALL) == 0 {
            return false;
        }
        let mut has_fresh_sym = false;
        for s in 0..b.syms.len() {
            if pk.syms[b.syms[s] as usize].alloc == ALLOC_FRESH {
                has_fresh_sym = true;
                break;
            }
        }
        if !has_fresh_sym {
            return false;
        }
        self.fresh.truncate(0);
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_CALL && t.ty == T_PTR && self.fresh.len() < FRESH_MAX && named_alloc(pk, b, t) == ALLOC_FRESH && !grows_block(
                pk,
                b,
                t,
            ) {
                self.fresh.push(i as u32);
            }
        }
        if self.fresh.len() == 0 {
            return false;
        }
        self.tables(pk, b, K_GRAPH);
        fill(&mut self.fresh_ok, self.fresh.len(), true);
        fill(&mut self.fresh_free, self.fresh.len(), NONE);
        let lo = self.fresh[0];
        let hi = self.fresh[self.fresh.len() - 1];
        let mut left = self.fresh.len();
        let nb = b.blocks.len();
        for k in 0..nb {
            if left == 0 {
                break;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = self.ops[u as usize];
                    if v < lo || v > hi {
                        continue;
                    }
                    for f in 0..self.fresh.len() {
                        if v != self.fresh[f] || !self.fresh_ok[f] {
                            continue;
                        }
                        let ok = t.op == O_STORE && t.a == v && t.b != v && (t.aux & MEM_VOLATILE) == 0 || t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (int_bits(
                            b,
                            t.a,
                        ) == Some(0u64) || int_bits(b, t.b) == Some(0u64));
                        let free = t.op == O_CALL && t.aux >= 1 && b.pool[t.c as usize] == v && self.is_free_call(
                            pk,
                            b,
                            t,
                        ) && self.fresh_free[f] == NONE;
                        if free {
                            self.fresh_free[f] = k as u32;
                        }
                        if !ok && !free {
                            self.fresh_ok[f] = false;
                            left -= 1;
                        }
                    }
                }
            }
        }
        // Phase 1: Drop write-only fresh allocations freed along every path without ever being read.
        let mut any = false;
        let mut dead_mask: u32 = 0;
        for f in 0..self.fresh.len() {
            let fb = self.fresh_free[f];
            if !self.fresh_ok[f] || fb == NONE || !self.freed_once(b, self.fresh[f], fb, false) {
                continue;
            }
            let v = self.fresh[f];
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_ICMP && (t.a == v || t.b == v) {
                    b.insts[i] = iconst(t.ty, (t.aux == C_NE) as u64);
                } else if t.op == O_STORE && t.a == v || t.op == O_CALL && t.aux >= 1 && b.pool[t.c as usize] == v && self.is_free_call(
                    pk,
                    b,
                    t,
                ) {
                    b.insts[i] = iconst(T_I8, 0);
                }
            }
            b.insts[v as usize] = iconst(T_PTR, 0);
            dead_mask |= 1u32 << f as u32;
            any = true;
        }
        let mut h2s_cands: u32 = 0;
        let mut h2s_sz: [u32; FRESH_MAX] = [0; FRESH_MAX];
        let mut h2s_al: [u8; FRESH_MAX] = [0; FRESH_MAX];
        let mut h2s_zero: [bool; FRESH_MAX] = [false; FRESH_MAX];
        let mut h2s_nfree: [u8; FRESH_MAX] = [0; FRESH_MAX];
        let mut h2s_fblk: [[u32; H2S_MAX_FREES]; FRESH_MAX] = [[NONE; H2S_MAX_FREES]; FRESH_MAX];
        let mut h2s_finst: [[u32; H2S_MAX_FREES]; FRESH_MAX] = [[NONE; H2S_MAX_FREES]; FRESH_MAX];
        let mut h2s_nreal: [u8; FRESH_MAX] = [0; FRESH_MAX];
        let mut h2s_rinst: [[u32; H2S_MAX_REALLOCS]; FRESH_MAX] = [[NONE; H2S_MAX_REALLOCS]; FRESH_MAX];
        if !b.naked && !b.ct {
            let mut rem_fresh = false;
            for f in 0..self.fresh.len() {
                if (dead_mask >> f as u32 & 1) == 0 && self.rpo[self.blk_of[self.fresh[f] as usize] as usize] != NONE {
                    rem_fresh = true;
                    break;
                }
            }
            if rem_fresh {
                self.tables(pk, b, K_DOM);
                for f in 0..self.fresh.len() {
                    if (dead_mask >> f as u32 & 1) != 0 {
                        continue;
                    }
                    let v = self.fresh[f];
                    let vb = self.blk_of[v as usize];
                    if self.rpo[vb as usize] == NONE {
                        continue;
                    }
                    let (sz, al, zero) = self.alloc_layout_ub(pk, b, vb, v, b.insts[v as usize]);
                    if sz != 0 {
                        h2s_sz[f] = sz;
                        h2s_al[f] = al;
                        h2s_zero[f] = zero;
                        self.fresh_ok[f] = true;
                        self.fresh_free[f] = NONE;
                        h2s_cands += 1;
                    } else {
                        self.fresh_ok[f] = false;
                    }
                }
            }
        }
        // Phase 2: Heap-to-stack promotion via bounded fixpoint alias tracking and escape checking.
        if h2s_cands != 0 {
            let ni = b.insts.len();
            let np = b.params.len();
            fill(&mut self.ruser, ni, 0);
            fill(&mut self.soff, ni, i64::MIN);
            let mut bp_ow = Vector::<u32>::new();
            fill(&mut bp_ow, np, 0u32);
            let mut bp_blk = Vector::<u32>::new();
            fill(&mut bp_blk, np, 0u32);
            for bk_i in 0..b.blocks.len() {
                let bki = b.blocks[bk_i];
                for pi in 0..bki.param_len as u32 {
                    bp_blk[(bki.param_start + pi) as usize] = bk_i as u32;
                }
            }
            let mut bp_null = Vector::<bool>::new();
            fill(&mut bp_null, np, false);
            let mut v_null = Vector::<bool>::new();
            fill(&mut v_null, ni, false);
            for f in 0..self.fresh.len() {
                if self.fresh_ok[f] && (dead_mask >> f as u32 & 1) == 0 {
                    let v = self.fresh[f] as usize;
                    self.ruser[v] = f as u32 + 1;
                    self.soff[v] = 0;
                }
            }
            let mut te = Vector::<u32>::new();
            for _ in 0..4u32 {
                let mut changed = false;
                for q in 0..self.order.len() {
                    let k = self.order[q];
                    let bk = b.blocks[k as usize];
                    if k != 0 && bk.param_len != 0 {
                        for pi in 0..bk.param_len as u32 {
                            let pidx = (bk.param_start + pi) as usize;
                            if b.params[pidx] != T_PTR || bp_ow[pidx] != 0 {
                                continue;
                            }
                            let bp_v = VPARAM | pidx as u32;
                            let mut cand_ow: u32 = 0;
                            let mut has_null = false;
                            let mut ok_bp = true;
                            for pe in self.pred_at[k as usize]..self.pred_at[k as usize + 1] {
                                let pr = self.preds[pe as usize];
                                if self.rpo[pr as usize] == NONE {
                                    continue;
                                }
                                te.truncate(0);
                                b.succ_edges(term(b, pr), &mut te);
                                for ei in 0..te.len() {
                                    if b.edge_target(te[ei]) != k {
                                        continue;
                                    }
                                    let arg = b.edge_arg(te[ei], pi);
                                    if arg == bp_v {
                                        continue;
                                    }
                                    if int_bits(b, arg) == Some(0u64) {
                                        has_null = true;
                                        continue;
                                    }
                                    let aow = if arg != VNONE && (arg & VFLAG) == 0 {
                                        if (arg & VPARAM) != 0 {
                                            bp_ow[(arg & ~VPARAM) as usize]
                                        } else if arg as usize < ni && self.soff[arg as usize] == 0 {
                                            self.ruser[arg as usize]
                                        } else {
                                            0u32
                                        }
                                    } else {
                                        0u32
                                    };
                                    if aow == 0 || cand_ow != 0 && cand_ow != aow {
                                        ok_bp = false;
                                        break;
                                    }
                                    cand_ow = aow;
                                    if (arg & VPARAM) != 0 && bp_null[(arg & ~VPARAM) as usize] || (arg & (VPARAM | VFLAG)) == 0 && arg as usize < ni && v_null[arg as usize] {
                                        has_null = true;
                                    }
                                }
                                if !ok_bp {
                                    break;
                                }
                            }
                            if ok_bp && cand_ow != 0 {
                                bp_ow[pidx] = cand_ow;
                                bp_null[pidx] = has_null;
                                changed = true;
                            }
                        }
                    }
                    for i in bk.start..bk.start + bk.len {
                        if self.ruser[i as usize] != 0 {
                            continue;
                        }
                        let t = b.insts[i as usize];
                        if t.op == O_PTRADD && t.a != VNONE && (t.a & VFLAG) == 0 {
                            let (ow, base_off, a_null) = if (t.a & VPARAM) != 0 {
                                let idx = (t.a & ~VPARAM) as usize;
                                (bp_ow[idx], 0i64, bp_null[idx])
                            } else {
                                (self.ruser[t.a as usize], self.soff[t.a as usize], v_null[t.a as usize])
                            };
                            let b_ow = if t.b == VNONE || (t.b & VFLAG) != 0 {
                                0u32
                            } else if (t.b & VPARAM) != 0 {
                                bp_ow[(t.b & ~VPARAM) as usize]
                            } else {
                                self.ruser[t.b as usize]
                            };
                            if ow != 0 && b_ow == 0 {
                                self.ruser[i as usize] = ow;
                                v_null[i as usize] = a_null;
                                if t.b == VNONE && base_off != i64::MIN {
                                    self.soff[i as usize] = base_off + (t.c as i32) as i64;
                                }
                                changed = true;
                            }
                        } else if t.op == O_SELECT && t.ty == T_PTR {
                            let ow_b = if t.b != VNONE && (t.b & VFLAG) == 0 {
                                if (t.b & VPARAM) != 0 {
                                    bp_ow[(t.b & ~VPARAM) as usize]
                                } else if self.soff[t.b as usize] == 0 {
                                    self.ruser[t.b as usize]
                                } else {
                                    0u32
                                }
                            } else {
                                0u32
                            };
                            let ow_c = if t.c != VNONE && (t.c & VFLAG) == 0 {
                                if (t.c & VPARAM) != 0 {
                                    bp_ow[(t.c & ~VPARAM) as usize]
                                } else if self.soff[t.c as usize] == 0 {
                                    self.ruser[t.c as usize]
                                } else {
                                    0u32
                                }
                            } else {
                                0u32
                            };
                            let nb = int_bits(b, t.b) == Some(0u64);
                            let nc = int_bits(b, t.c) == Some(0u64);
                            let ow = if ow_b != 0 && (ow_c == ow_b || nc) {
                                ow_b
                            } else if ow_c != 0 && nb {
                                ow_c
                            } else {
                                0u32
                            };
                            if ow != 0 {
                                self.ruser[i as usize] = ow;
                                self.soff[i as usize] = 0;
                                let b_mn = nb || (t.b & VPARAM) != 0 && bp_null[(t.b & ~VPARAM) as usize] || (t.b & (VPARAM | VFLAG)) == 0 && v_null[t.b as usize];
                                let c_mn = nc || (t.c & VPARAM) != 0 && bp_null[(t.c & ~VPARAM) as usize] || (t.c & (VPARAM | VFLAG)) == 0 && v_null[t.c as usize];
                                v_null[i as usize] = b_mn || c_mn;
                                changed = true;
                            }
                        } else if t.op == O_CALL && t.ty == T_PTR && t.aux == 2 && named_alloc(pk, b, t) == ALLOC_FRESH && grows_block(
                            pk,
                            b,
                            t,
                        ) {
                            let ptr_arg = b.pool[t.c as usize];
                            let sz_arg = b.pool[t.c as usize + 1];
                            let (ow, ptr_may_null) = if ptr_arg != VNONE && (ptr_arg & VFLAG) == 0 {
                                if (ptr_arg & VPARAM) != 0 {
                                    let idx = (ptr_arg & ~VPARAM) as usize;
                                    (bp_ow[idx], bp_null[idx])
                                } else if self.soff[ptr_arg as usize] == 0 {
                                    (self.ruser[ptr_arg as usize], v_null[ptr_arg as usize])
                                } else {
                                    (0u32, true)
                                }
                            } else {
                                (0u32, true)
                            };
                            if ow != 0 && !ptr_may_null {
                                let f = (ow - 1) as usize;
                                let rsz = self.h2s_ubound(pk, b, k, i, sz_arg, 5);
                                if rsz != u64::MAX && rsz <= H2S_MAX_ONE as u64 && h2s_nreal[f] as usize < H2S_MAX_REALLOCS {
                                    let need = rsz.max(1) as u32;
                                    if need > h2s_sz[f] {
                                        h2s_sz[f] = need;
                                    }
                                    self.ruser[i as usize] = ow;
                                    self.soff[i as usize] = 0;
                                    v_null[i as usize] = false;
                                    h2s_rinst[f][h2s_nreal[f] as usize] = i;
                                    h2s_nreal[f] += 1;
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            for i in 0..ni {
                let ow = self.ruser[i];
                if ow != 0 && self.soff[i] != i64::MIN {
                    let off = self.soff[i];
                    if off < 0 || off > h2s_sz[(ow - 1) as usize] as i64 {
                        self.fresh_ok[(ow - 1) as usize] = false;
                    }
                }
            }
            for q in 0..self.order.len() {
                let k = self.order[q];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    let op_end = if is_terminator(t.op) {
                        self.ops_arg[i as usize]
                    } else {
                        self.ops_at[i as usize + 1]
                    };
                    for u in self.ops_at[i as usize]..op_end {
                        let v = self.ops[u as usize];
                        if v == VNONE || (v & VFLAG) != 0 {
                            continue;
                        }
                        let (ow, v_off, is_base_ptr) = if (v & VPARAM) != 0 {
                            let idx = (v & ~VPARAM) as usize;
                            (bp_ow[idx], 0i64, bp_ow[idx] != 0)
                        } else if v as usize < ni {
                            (self.ruser[v as usize], self.soff[v as usize], self.soff[v as usize] == 0)
                        } else {
                            (0u32, i64::MIN, false)
                        };
                        if ow == 0 {
                            continue;
                        }
                        let f = (ow - 1) as usize;
                        if !self.fresh_ok[f] {
                            continue;
                        }
                        let mut ok = t.op == O_LOAD && t.a == v && (t.aux & (MEM_VOLATILE | MEM_BLOCK)) == 0 || t.op == O_STORE && t.a == v && t.b != v && (t.aux & MEM_VOLATILE) == 0 || t.op == O_MEMCPY && (t.a == v || t.b == v) && t.c != v && (t.aux & MEM_VOLATILE) == 0 || t.op == O_MEMSET && t.a == v && t.b != v && t.c != v && (t.aux & MEM_VOLATILE) == 0 || t.op == O_PTRADD && t.a == v && t.b != v && self.ruser[i as usize] == ow || t.op == O_SELECT && (t.b == v || t.c == v) && t.a != v && self.ruser[i as usize] == ow || t.op == O_ICMP && is_base_ptr && (t.aux == C_EQ || t.aux == C_NE) && (int_bits(
                            b,
                            t.a,
                        ) == Some(0u64) || int_bits(b, t.b) == Some(0u64));
                        if ok && (t.op == O_LOAD || t.op == O_STORE) && v_off != i64::MIN {
                            let off = v_off + (t.c as i32) as i64;
                            let vt = if t.op == O_LOAD {
                                t.ty
                            } else {
                                b.type_of(t.b)
                            };
                            let asz = type_bytes(vt, pk.ptr_bytes) as i64;
                            let al = (t.aux & 15) as u8;
                            if off < 0 || off + asz > h2s_sz[f] as i64 || al > 6 || al != 0 && (off & (1i64 << al as i64) - 1) != 0 {
                                ok = false;
                            } else if al > h2s_al[f] {
                                h2s_al[f] = al;
                            }
                        }
                        if !ok && is_base_ptr && t.op == O_CALL && t.aux == 2 && b.pool[t.c as usize] == v && b.pool[t.c as usize + 1] != v && self.ruser[i as usize] == ow && grows_block(
                            pk,
                            b,
                            t,
                        ) {
                            ok = true;
                        }
                        if !ok && t.op == O_CALL {
                            let na = named_alloc(pk, b, t);
                            if na == ALLOC_MEMCMP && t.aux == 3 && b.pool[t.c as usize + 2] != v {
                                ok = true;
                            } else if na == ALLOC_NONE && self.call_no_escape(pk, b, t, v) {
                                h2s_al[f] = h2s_al[f].max(4);
                                ok = true;
                            }
                        }
                        let mut free = false;
                        if !ok && is_base_ptr && t.op == O_CALL && t.ty == T_NONE && t.aux >= 1 && b.pool[t.c as usize] == v && (t.aux < 2 || b.pool[t.c as usize + 1] != v) && self.is_free_call(
                            pk,
                            b,
                            t,
                        ) {
                            let nf = h2s_nfree[f] as usize;
                            let mut dup_blk = false;
                            for fi in 0..nf {
                                if h2s_fblk[f][fi] == k {
                                    dup_blk = true;
                                    break;
                                }
                            }
                            if !dup_blk && nf < H2S_MAX_FREES {
                                h2s_fblk[f][nf] = k;
                                h2s_finst[f][nf] = i;
                                h2s_nfree[f] += 1;
                                free = true;
                            }
                        }
                        if !ok && !free {
                            self.fresh_ok[f] = false;
                        }
                    }
                    if is_terminator(t.op) {
                        te.truncate(0);
                        b.succ_edges(t, &mut te);
                        for ei in 0..te.len() {
                            let tgt = b.edge_target(te[ei]);
                            let tp0 = b.blocks[tgt as usize].param_start;
                            let na = b.edge_nargs(te[ei]);
                            for pi in 0..na {
                                let arg = b.edge_arg(te[ei], pi);
                                if arg == VNONE || (arg & VFLAG) != 0 {
                                    continue;
                                }
                                let aow = if (arg & VPARAM) != 0 {
                                    bp_ow[(arg & ~VPARAM) as usize]
                                } else if arg as usize < ni {
                                    self.ruser[arg as usize]
                                } else {
                                    0u32
                                };
                                if aow != 0 && bp_ow[(tp0 + pi) as usize] != aow {
                                    self.fresh_ok[(aow - 1) as usize] = false;
                                }
                            }
                        }
                    }
                }
            }
            // Materialize stack slots for surviving H2S candidates and zero-init `calloc`-like ones.
            let mut total_bytes: u32 = 0;
            let mut zeros: [(u32, u32); FRESH_MAX] = [(0, 0); FRESH_MAX];
            let mut nzeros: usize = 0;
            for f in 0..self.fresh.len() {
                if (dead_mask >> f as u32 & 1) != 0 || !self.fresh_ok[f] {
                    continue;
                }
                let nf = h2s_nfree[f] as usize;
                let v = self.fresh[f];
                if nf == 0 || total_bytes + h2s_sz[f] > H2S_MAX_TOTAL {
                    continue;
                }
                let ow = f as u32 + 1;
                if !self.freed_once_multi(b, v, &h2s_fblk[f][0..nf], ow, &bp_ow, &bp_blk) {
                    continue;
                }
                total_bytes += h2s_sz[f];
                let slot = b.slot(h2s_sz[f], h2s_al[f]);
                b.insts[v as usize] = Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: slot, b: VNONE, c: VNONE };
                for ri in 0..h2s_nreal[f] as usize {
                    let rpos = h2s_rinst[f][ri];
                    b.insts[rpos as usize] = Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: slot, b: VNONE, c: VNONE };
                }
                for fi in 0..nf {
                    b.insts[h2s_finst[f][fi] as usize] = iconst(T_I8, 0);
                }
                for i in 0..ni {
                    let t = b.insts[i];
                    if t.op == O_ICMP && (t.aux == C_EQ || t.aux == C_NE) && (int_bits(b, t.a) == Some(0u64) || int_bits(
                        b,
                        t.b,
                    ) == Some(0u64)) {
                        let mut is_nn = t.a == v || t.b == v;
                        if !is_nn {
                            for ri in 0..h2s_nreal[f] as usize {
                                let rpos = h2s_rinst[f][ri];
                                if t.a == rpos || t.b == rpos {
                                    is_nn = true;
                                    break;
                                }
                            }
                        }
                        if is_nn {
                            b.insts[i] = iconst(t.ty, (t.aux == C_NE) as u64);
                        }
                    }
                }
                if h2s_zero[f] {
                    zeros[nzeros] = (v, h2s_sz[f]);
                    nzeros += 1;
                }
                dead_mask |= 1u32 << f as u32;
                any = true;
            }
            if nzeros != 0 {
                self.fresh(b);
                let sty = ast::pick(pk.ptr_bytes == 4, T_I32, T_I64);
                for z in 0..nzeros {
                    let (v, sz) = zeros[z];
                    let k = self.blk_of[v as usize];
                    let z0 = self.before(b, k, v + 1, iconst(T_I8, 0));
                    let szv = self.before(b, k, v + 1, iconst(sty, sz));
                    let _ = self.before(b, k, v + 1, Inst { op: O_MEMSET, ty: T_NONE, aux: 0, a: v, b: z0, c: szv });
                }
                self.rebuild(pk, b);
            }
        }
        // Phase 3: Forward remaining `memcpy`-populated read-only heap buffers directly to source.
        if !b.naked && !b.ct {
            let mut has_rem = false;
            for f in 0..self.fresh.len() {
                if (dead_mask >> f as u32 & 1) == 0 {
                    has_rem = true;
                    break;
                }
            }
            if has_rem {
                let mut has_mc = false;
                for i in 0..b.insts.len() {
                    if b.insts[i].op == O_MEMCPY {
                        has_mc = true;
                        break;
                    }
                }
                if has_mc && self.heap_fwd(pk, b, dead_mask) {
                    any = true;
                }
            }
        }
        if any {
            self.forget_insts();
        }
        return any;
    }

    const fn alloc_size_arg(pk: &Package, b: &Body, t: Inst) Value {
        let (kind, a0, _) = Opt::alloc_kind_args(pk, b, t);
        return ast::pick(kind == 1 || kind == 3, a0, VNONE);
    }

    // Eliminates heap allocations that are populated by a single dominating `O_MEMCPY` from an
    // immutable source buffer, read only through loads or `memcmp`, and freed along every path
    // without escaping. Redirects all reads to the `O_MEMCPY` source when no intervening write can
    // alias the source between the copy and the last read.
    fn heap_fwd(self: &mut Self, pk: &Package, b: &mut Body, dead_mask: u32) bool {
        self.tables(pk, b, K_DOM);
        let ni = b.insts.len();
        let nb = b.blocks.len();
        let nf = self.fresh.len();
        let mut sz_arg: [Value; FRESH_MAX] = [VNONE; FRESH_MAX];
        let mut mc_i: [u32; FRESH_MAX] = [NONE; FRESH_MAX];
        let mut mc_blk: [u32; FRESH_MAX] = [NONE; FRESH_MAX];
        let mut mc_src: [Value; FRESH_MAX] = [VNONE; FRESH_MAX];
        let mut free_i: [u32; FRESH_MAX] = [NONE; FRESH_MAX];
        let mut free_blk: [u32; FRESH_MAX] = [NONE; FRESH_MAX];
        let mut cands: u32 = 0;
        fill(&mut self.ruser, ni, 0);
        for f in 0..nf {
            self.fresh_ok[f] = false;
            if (dead_mask >> f as u32 & 1) != 0 {
                continue;
            }
            let v = self.fresh[f];
            if v as usize >= ni || self.rpo[self.blk_of[v as usize] as usize] == NONE {
                continue;
            }
            let sa = Opt::alloc_size_arg(pk, b, b.insts[v as usize]);
            if sa != VNONE {
                sz_arg[f] = sa;
                self.fresh_ok[f] = true;
                self.ruser[v as usize] = f as u32 + 1;
                cands += 1;
            }
        }
        if cands == 0 {
            return false;
        }
        for q in 0..self.order.len() {
            let bk = b.blocks[self.order[q] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 {
                    let ow = self.ruser[t.a as usize];
                    if ow != 0 && (t.b == VNONE || (t.b & (VPARAM | VFLAG)) != 0 || self.ruser[t.b as usize] == 0) {
                        self.ruser[i as usize] = ow;
                    }
                }
            }
        }
        let mut read_cnt: [u32; FRESH_MAX] = [0; FRESH_MAX];
        for q in 0..self.order.len() {
            let k = self.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = self.ops[u as usize];
                    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= ni {
                        continue;
                    }
                    let ow = self.ruser[v as usize];
                    if ow == 0 {
                        continue;
                    }
                    let f = (ow - 1) as usize;
                    if !self.fresh_ok[f] {
                        continue;
                    }
                    let base = self.fresh[f];
                    if t.op == O_MEMCPY && v == base && t.a == base && t.b != base && t.c != base && (t.aux & MEM_VOLATILE) == 0 && mc_i[f] == NONE {
                        let same_sz = t.c == sz_arg[f];
                        let le_const = if let (Some(cl), Some(al)) = (int_bits(b, t.c), int_bits(b, sz_arg[f])) {
                            cl <= al
                        } else {
                            false
                        };
                        if same_sz || le_const {
                            mc_i[f] = i;
                            mc_blk[f] = k;
                            mc_src[f] = t.b;
                            continue;
                        }
                    }
                    if v == base && t.op == O_CALL && t.ty == T_NONE && t.aux >= 1 && b.pool[t.c as usize] == v && (t.aux < 2 || b.pool[t.c as usize + 1] != v) && self.is_free_call(
                        pk,
                        b,
                        t,
                    ) && free_i[f] == NONE {
                        free_i[f] = i;
                        free_blk[f] = k;
                        continue;
                    }
                    if t.op == O_LOAD && t.a == v && (t.aux & MEM_VOLATILE) == 0 {
                        read_cnt[f] += 1;
                        continue;
                    }
                    if t.op == O_CALL && t.aux == 3 && named_alloc(pk, b, t) == ALLOC_MEMCMP && b.pool[t.c as usize + 2] != v && (b.pool[t.c as usize] == v || b.pool[t.c as usize + 1] == v) {
                        read_cnt[f] += 1;
                        continue;
                    }
                    if t.op == O_PTRADD && t.a == v && t.b != v && self.ruser[i as usize] == ow {
                        continue;
                    }
                    if t.op == O_ICMP && v == base && (t.aux == C_EQ || t.aux == C_NE) && (int_bits(b, t.a) == Some(
                        0u64,
                    ) || int_bits(b, t.b) == Some(0u64)) {
                        continue;
                    }
                    self.fresh_ok[f] = false;
                }
            }
        }
        let mut any = false;
        let mut vis = Vector::<bool>::new();
        let mut rmax = Vector::<u32>::new();
        let mut work = Vector::<u32>::new();
        for f in 0..nf {
            if !self.fresh_ok[f] || mc_i[f] == NONE || free_i[f] == NONE || read_cnt[f] == 0 {
                continue;
            }
            let base = self.fresh[f];
            let src = mc_src[f];
            if src == VNONE || (src & VFLAG) != 0 || (src & VPARAM) == 0 && self.ruser[src as usize] == f as u32 + 1 {
                continue;
            }
            let mb = mc_blk[f];
            let mi = mc_i[f];
            if !self.freed_once(b, base, free_blk[f], true) {
                continue;
            }
            fill(&mut vis, nb, false);
            fill(&mut rmax, nb, 0);
            work.truncate(0);
            let mut safe = true;
            let ow = f as u32 + 1;
            let src_blk = if (src & VPARAM) != 0 {
                Opt::pblk_of(b, src & ~VPARAM)
            } else {
                self.blk_of[src as usize]
            };
            if src_blk == NONE {
                continue;
            }
            for q in 0..self.order.len() {
                if !safe {
                    break;
                }
                let k = self.order[q];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_PTRADD && t.a == base {
                        if !self.dominates(src_blk, k) || (src & VPARAM) == 0 && k == src_blk && i <= src {
                            safe = false;
                            break;
                        }
                    }
                    let is_read = t.op == O_LOAD && (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && self.ruser[t.a as usize] == ow || t.op == O_CALL && t.aux == 3 && named_alloc(
                        pk,
                        b,
                        t,
                    ) == ALLOC_MEMCMP && ((b.pool[t.c as usize] & (VPARAM | VFLAG)) == 0 && b.pool[t.c as usize] as usize < ni && self.ruser[b.pool[t.c as usize] as usize] == ow || (b.pool[t.c as usize + 1] & (VPARAM | VFLAG)) == 0 && b.pool[t.c as usize + 1] as usize < ni && self.ruser[b.pool[t.c as usize + 1] as usize] == ow);
                    if !is_read {
                        continue;
                    }
                    if !self.dominates(mb, k) || k == mb && i <= mi {
                        safe = false;
                        break;
                    }
                    if i + 1 > rmax[k as usize] {
                        rmax[k as usize] = i + 1;
                    }
                    if !vis[k as usize] {
                        vis[k as usize] = true;
                        work.push(k);
                    }
                }
            }
            if !safe {
                continue;
            }
            let mut leaves_mb = false;
            while let Some(k) = work.pop() {
                if k == mb {
                    continue;
                }
                for pe in self.pred_at[k as usize]..self.pred_at[k as usize + 1] {
                    let pr = self.preds[pe as usize];
                    if pr == mb {
                        leaves_mb = true;
                    }
                    if !vis[pr as usize] {
                        vis[pr as usize] = true;
                        work.push(pr);
                    }
                }
            }
            for k in 0..nb {
                if !safe {
                    break;
                }
                if !vis[k] {
                    continue;
                }
                let bk = b.blocks[k];
                let lo = ast::pick(k as u32 == mb, mi + 1, bk.start);
                let mut cont = k as u32 == mb && leaves_mb;
                if !cont {
                    for se in self.succ_at[k]..self.succ_at[k + 1] {
                        let sc = self.succs[se as usize];
                        if sc != mb && vis[sc as usize] {
                            cont = true;
                            break;
                        }
                    }
                }
                let hi = ast::pick(cont || rmax[k] == 0, bk.start + bk.len, rmax[k]);
                for i in lo..hi {
                    let t = b.insts[i as usize];
                    if i == mi {
                        continue;
                    }
                    let writes = (op_flags(t.op) & OF_MEM_WRITE) != 0 && (t.op != O_CALL || named_alloc(pk, b, t) != ALLOC_MEMCMP && (self.call_fx(
                        pk,
                        b,
                        t,
                    ) & (FX_WRITE | FX_ARG | FX_PREEMPT)) != 0);
                    if writes {
                        safe = false;
                        break;
                    }
                }
            }
            if !safe {
                continue;
            }
            for i in 0..ni {
                let t = b.insts[i];
                if t.op == O_LOAD && (t.a & (VPARAM | VFLAG)) == 0 && t.a as usize < ni && self.ruser[t.a as usize] == ow {
                    if t.a == base {
                        b.insts[i].a = src;
                    }
                    b.insts[i].aux = t.aux & ~15u16;
                } else if t.op == O_PTRADD && t.a == base {
                    b.insts[i].a = src;
                } else if t.op == O_CALL && t.aux == 3 && named_alloc(pk, b, t) == ALLOC_MEMCMP {
                    if b.pool[t.c as usize] == base {
                        b.pool[t.c as usize] = src;
                    }
                    if b.pool[t.c as usize + 1] == base {
                        b.pool[t.c as usize + 1] = src;
                    }
                } else if t.op == O_ICMP && (t.a == base || t.b == base) {
                    b.insts[i] = iconst(t.ty, (t.aux == C_NE) as u64);
                }
            }
            b.insts[mi as usize] = iconst(T_I8, 0);
            b.insts[free_i[f] as usize] = iconst(T_I8, 0);
            b.insts[base as usize] = iconst(T_PTR, 0);
            any = true;
        }
        return any;
    }

    fn freed_once_multi(
        self: &mut Self,
        b: &Body,
        v: u32,
        fblks: []u32,
        ow: u32,
        bp_ow: &Vector<u32>,
        bp_blk: &Vector<u32>,
    ) bool {
        let home = self.blk_of[v as usize];
        let mut in_home = false;
        for fi in 0..fblks.len() {
            if fblks[fi] == home {
                in_home = true;
                break;
            }
        }
        if !in_home {
            let mut any_bp_clob = false;
            fill(&mut self.seen, b.blocks.len(), false);
            self.fstack.truncate(0);
            self.fstack.push(home);
            for _ in 0..b.blocks.len() + self.fstack.len() + b.pool.len() {
                if self.fstack.len() == 0 {
                    break;
                }
                let k = self.fstack.pop().unwrap();
                if self.seen[k as usize] {
                    continue;
                }
                self.seen[k as usize] = true;
                let mut is_f = false;
                for fi in 0..fblks.len() {
                    if fblks[fi] == k {
                        is_f = true;
                        break;
                    }
                }
                if is_f {
                    continue;
                }
                let tt = term(b, k);
                b.succ_edges(tt, &mut self.edges);
                for e in 0..self.edges.len() {
                    let ed = self.edges[e];
                    let tgt = b.edge_target(ed);
                    let tp0 = b.blocks[tgt as usize].param_start;
                    for pi in 0..b.edge_nargs(ed) {
                        let pidx = (tp0 + pi) as usize;
                        if pidx < bp_ow.len() && bp_ow[pidx] == ow {
                            let arg = b.edge_arg(ed, pi);
                            let arg_nn = arg == v || arg != VNONE && (arg & VFLAG) == 0 && ((arg & VPARAM) != 0 && (arg & ~VPARAM) as usize < bp_ow.len() && bp_ow[(arg & ~VPARAM) as usize] == ow && !self.dominates(
                                bp_blk[(arg & ~VPARAM) as usize],
                                home,
                            ) || (arg & VPARAM) == 0 && arg as usize < self.ruser.len() && self.ruser[arg as usize] == ow && b.insts[arg as usize].op == O_CALL);
                            if !arg_nn {
                                any_bp_clob = true;
                            }
                        }
                    }
                    if !self.seen[tgt as usize] {
                        self.fstack.push(tgt);
                    }
                }
            }
            fill(&mut self.seen, b.blocks.len(), false);
            self.fstack.truncate(0);
            self.push_live_succs_multi(b, term(b, home), home, v, ow, bp_ow, bp_blk, any_bp_clob);
            let mut ok_fwd = false;
            for _ in 0..b.blocks.len() + self.fstack.len() + b.pool.len() {
                if self.fstack.len() == 0 {
                    ok_fwd = true;
                    break;
                }
                let k = self.fstack.pop().unwrap();
                let mut is_f = false;
                for fi in 0..fblks.len() {
                    if fblks[fi] == k {
                        is_f = true;
                        break;
                    }
                }
                if is_f || self.seen[k as usize] {
                    continue;
                }
                let tt = term(b, k);
                if k == home || tt.op == O_RET {
                    return false;
                }
                self.seen[k as usize] = true;
                self.push_live_succs_multi(b, tt, home, v, ow, bp_ow, bp_blk, any_bp_clob);
            }
            if !ok_fwd {
                return false;
            }
        }
        for fi in 0..fblks.len() {
            let fb = fblks[fi];
            fill(&mut self.seen, b.blocks.len(), false);
            self.fstack.truncate(0);
            b.succ_edges(term(b, fb), &mut self.edges);
            for e in 0..self.edges.len() {
                self.fstack.push(b.edge_target(self.edges[e]));
            }
            let mut ok_back = false;
            for _ in 0..b.blocks.len() + self.fstack.len() + b.pool.len() {
                if self.fstack.len() == 0 {
                    ok_back = true;
                    break;
                }
                let k = self.fstack.pop().unwrap();
                if k == home || self.seen[k as usize] {
                    continue;
                }
                for fj in 0..fblks.len() {
                    if fblks[fj] == k {
                        return false;
                    }
                }
                let tt = term(b, k);
                if tt.op == O_RET {
                    continue;
                }
                self.seen[k as usize] = true;
                b.succ_edges(tt, &mut self.edges);
                for e in 0..self.edges.len() {
                    self.fstack.push(b.edge_target(self.edges[e]));
                }
            }
            if !ok_back {
                return false;
            }
        }
        return true;
    }

    fn push_live_succs_multi(
        self: &mut Self,
        b: &Body,
        tt: Inst,
        home: u32,
        v: u32,
        ow: u32,
        bp_ow: &Vector<u32>,
        bp_blk: &Vector<u32>,
        any_bp_clob: bool,
    ) {
        if tt.op == O_BR && tt.a != VNONE && (tt.a & (VPARAM | VFLAG)) == 0 {
            let cmp = b.insts[tt.a as usize];
            if cmp.op == O_ICMP && (cmp.aux == C_EQ || cmp.aux == C_NE) {
                let tested = if int_bits(b, cmp.b) == Some(0u64) {
                    cmp.a
                } else if int_bits(b, cmp.a) == Some(0u64) {
                    cmp.b
                } else {
                    VNONE
                };
                let is_nn = tested == v || tested != VNONE && (tested & VFLAG) == 0 && (!any_bp_clob && (tested & VPARAM) != 0 && (tested & ~VPARAM) as usize < bp_ow.len() && bp_ow[(tested & ~VPARAM) as usize] == ow && !self.dominates(
                    bp_blk[(tested & ~VPARAM) as usize],
                    home,
                ) || (tested & VPARAM) == 0 && tested as usize < self.ruser.len() && self.ruser[tested as usize] == ow && b.insts[tested as usize].op == O_CALL);
                if is_nn {
                    self.fstack.push(b.edge_target(ast::pick(cmp.aux == C_NE, tt.b, tt.c)));
                    return;
                }
            }
        }
        b.succ_edges(tt, &mut self.edges);
        for e in 0..self.edges.len() {
            self.fstack.push(b.edge_target(self.edges[e]));
        }
    }

    fn freed_once(self: &mut Self, b: &Body, v: u32, fb: u32, nonnull: bool) bool {
        let home = self.blk_of[v as usize];
        return home == fb || self.reaches_end(b, home, fb, home, ast::pick(nonnull, v, VNONE)) && self.reaches_end(
            b,
            fb,
            home,
            fb,
            VNONE,
        );
    }

    fn reaches_end(self: &mut Self, b: &Body, from: u32, stop: u32, back: u32, nn: Value) bool {
        fill(&mut self.seen, b.blocks.len(), false);
        self.fstack.truncate(0);
        self.push_live_succs(b, term(b, from), nn);
        for _ in 0..b.blocks.len() + self.fstack.len() + b.pool.len() {
            if self.fstack.len() == 0 {
                return true;
            }
            let k = self.fstack.pop().unwrap();
            if k == stop || self.seen[k as usize] {
                continue;
            }
            let tt = term(b, k);
            if k == back || tt.op == O_RET {
                return false;
            }
            self.seen[k as usize] = true;
            self.push_live_succs(b, tt, nn);
        }
        return false;
    }

    fn push_live_succs(self: &mut Self, b: &Body, tt: Inst, nn: Value) {
        if nn != VNONE && tt.op == O_BR && tt.a != VNONE && (tt.a & (VPARAM | VFLAG)) == 0 {
            let cmp = b.insts[tt.a as usize];
            if cmp.op == O_ICMP && (cmp.aux == C_EQ || cmp.aux == C_NE) && (cmp.a == nn && int_bits(b, cmp.b) == Some(
                0u64,
            ) || cmp.b == nn && int_bits(b, cmp.a) == Some(0u64)) {
                self.fstack.push(b.edge_target(ast::pick(cmp.aux == C_NE, tt.b, tt.c)));
                return;
            }
        }
        b.succ_edges(tt, &mut self.edges);
        for e in 0..self.edges.len() {
            self.fstack.push(b.edge_target(self.edges[e]));
        }
    }

    pub(module) fn flag_test(self: &mut Self, b: &mut Body, k: u32, i: u32) bool {
        let (f, signed, fneg) = flag_of(b, b.insts[i as usize]);
        let (d, dneg) = if f == VNONE {
            borrow_of(b, b.blocks[k as usize].start, i)
        } else {
            (VNONE, false)
        };
        let s = ast::pick(f == VNONE, d, f);
        let negated = ast::pick(f == VNONE, dneg, fneg);
        if s == VNONE || self.repl[s as usize] != VNONE {
            return false;
        }
        let a = b.insts[s as usize];
        let op = ast::pick(a.op == O_ADD, O_ADDO, O_SUBO);
        b.insts[s as usize] = Inst { op: op, ty: a.ty, aux: ast::pick(signed, OV_SIGNED, 0), a: a.a, b: a.b, c: VNONE };
        if negated {
            let z = self.constant(b, T_I8, 0);
            b.insts[i as usize] = Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: VFLAG | s, b: z, c: VNONE };
        } else {
            self.repl[i as usize] = VFLAG | s;
        }
        return true;
    }

    pub(module) fn index_ivs(self: &mut Self, b: &mut Body, k: u32) bool {
        let h = self.inner[k as usize];
        if h == NONE || h == k {
            return false;
        }
        let hb = b.blocks[h as usize];
        let bk = b.blocks[k as usize];
        let tk = term(b, k);
        let th = term(b, h);
        if bk.len < 2 || hb.len != 2 || tk.op != O_JMP || b.edge_target(tk.a) != h || th.op != O_BR || th.a != hb.start || self.pred_at[h as usize + 1] - self.pred_at[h as usize] != 2 {
            return false;
        }
        let stay_t = b.edge_target(th.b) == k;
        let se = ast::pick(stay_t, th.b, th.c);
        if !stay_t && b.edge_target(th.c) != k || b.edge_nargs(se) != 0 {
            return false;
        }
        let mut pe = NONE;
        for j in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
            let pb = self.preds[j as usize];
            if pb != k {
                let tp = term(b, pb);
                b.succ_edges(tp, &mut self.edges);
                for e in 0..self.edges.len() {
                    if b.edge_target(self.edges[e]) == h {
                        pe = self.edges[e];
                    }
                }
            }
        }
        if pe == NONE {
            return false;
        }
        let c = b.insts[th.a as usize];
        if c.op != O_ICMP {
            return false;
        }
        let np = hb.param_len as u32;
        let mut m = NONE;
        for q in 0..np {
            let pv = VPARAM | hb.param_start + q;
            if c.a == pv && outside(b, c.b, h) || c.b == pv && outside(b, c.a, h) {
                m = q;
            }
        }
        if m == NONE {
            return false;
        }
        let qv = VPARAM | hb.param_start + m;
        let qt = b.params[(hb.param_start + m) as usize];
        let qnext = b.edge_arg(tk.a, m);
        let step = counter_step(b, qnext, qv);
        if step == 0 || !in_block(b, qnext, k) || !is_int(qt) || qt == T_PTR || qt == T_I128 {
            return false;
        }
        let q0 = self.val(b.edge_arg(pe, m));
        let bound = ast::pick(c.a == qv, c.b, c.a);
        let down = step == 2 && int_bits(b, bound) == Some(0u64) && (stay_t && c.aux == C_NE || !stay_t && c.aux == C_EQ);
        let up = step == 1 && int_bits(b, q0) == Some(0u64);
        if !down && !up {
            return false;
        }
        let mut ivs = StaticVector::<(u32, u32), 8>::new();
        for q in 0..np {
            let pn = b.edge_arg(tk.a, q);
            let s = ptr_step(b, pn, VPARAM | hb.param_start + q);
            if q != m && s != 0 && in_block(b, pn, k) && ivs.len() < 8 && self.only_in(
                b,
                VPARAM | hb.param_start + q,
                k,
            ) {
                ivs.push((q, s));
            }
        }
        if ivs.len() == 0 || down && !self.only_step(b, qv, qnext, h) {
            return false;
        }
        if down {
            let z = self.constant(b, qt, 0);
            b.pool[(pe + 2 + m) as usize] = z;
            let sn = b.insts[qnext as usize];
            let one = self.constant(b, qt, 1);
            b.insts[qnext as usize] = Inst { op: O_ADD, ty: qt, aux: 0, a: sn.a, b: one, c: VNONE };
            if c.a == qv {
                b.insts.index_mut(th.a as usize).b = q0;
            } else {
                b.insts.index_mut(th.a as usize).a = q0;
            }
        }
        for x in 0..ivs.len() {
            let (q, s) = ivs[x];
            let p0 = self.val(b.edge_arg(pe, q));
            let pv = self.before(b, k, bk.start, Inst { op: O_PTRADD, ty: T_PTR, aux: s as u16, a: p0, b: qv, c: 0 });
            self.prepl[(hb.param_start + q) as usize] = pv;
        }
        return true;
    }

    const fn only_in(self: &mut Self, b: &Body, v: Value, k: u32) bool {
        return self.only_step(b, v, NONE, k);
    }

    const fn only_step(self: &mut Self, b: &Body, q: Value, next: Value, h: u32) bool {
        for j in 0..b.blocks.len() {
            if j as u32 == h {
                continue;
            }
            let bj = b.blocks[j];
            for i in bj.start..bj.start + bj.len {
                if i == next {
                    continue;
                }
                let t = b.insts[i as usize];
                let m = lv::op_use_mask(t.op);
                if (m & lv::U_A) != 0 && t.a == q || (m & lv::U_B) != 0 && t.b == q || (m & lv::U_C) != 0 && t.c == q {
                    return false;
                }
                if (m & lv::U_POOL) != 0 {
                    let (s, n) = if t.op == O_CALL || t.op == O_CALLIND {
                        (t.c as usize, t.aux as usize)
                    } else {
                        (t.a as usize, t.b as usize)
                    };
                    for u in s..s + n {
                        if b.pool[u] == q {
                            return false;
                        }
                    }
                }
                if (m & lv::U_EDGE) != 0 {
                    let nec = edge_count(t);
                    for e in 0..nec {
                        let ed = edge_of(b, t, e);
                        for x in 0..b.edge_nargs(ed) {
                            if b.edge_arg(ed, x) == q {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        return true;
    }

    fn move_before(self: &mut Self, b: &Body, k: u32, s: u32, to: u32) {
        let mut between = false;
        for j in s + 1..to {
            if self.blk_of[j as usize] != k || self.repl[j as usize] == DROPPED {
                continue;
            }
            if self.reads(b, j, s) {
                return;
            }
            between = between || !self.moved[j as usize] && self.repl[j as usize] == VNONE;
        }
        let mut q = self.pre.len();
        while q > 0 {
            q -= 1;
            let at = (self.pre[q] >> 32) as u32;
            if at <= s || at > to || self.blk_of[at as usize] != k {
                continue;
            }
            if self.reads(b, self.pre[q] as u32, s) {
                return;
            }
            between = true;
        }
        if !between {
            return;
        }
        self.moved[s as usize] = true;
        self.pre.push(to as u64 << 32 | s as u64);
    }
    pub(module) fn flag_next(self: &mut Self, b: &Body, k: u32, i: u32) {
        let c = b.insts[i as usize].a;
        if c == VNONE || (c & VPARAM) != 0 {
            return;
        }
        let s = c & ~VFLAG;
        let d = b.insts[s as usize];
        let ok = if (c & VFLAG) != 0 {
            d.op >= O_ADDO && d.op <= O_MULO
        } else {
            d.op == O_ICMP || d.op == O_FCMP
        };
        if !ok || s >= i || self.blk_of[s as usize] != k || self.moved[s as usize] || i - s > FLAG_REACH {
            return;
        }
        self.move_before(b, k, s, i);
    }

    @noinline
    pub(module) fn step_next(self: &mut Self, b: &Body, k: u32, t: Inst) {
        let c = t.a;
        if c == VNONE || (c & (VPARAM | VFLAG)) != 0 || self.blk_of[c as usize] != k || self.moved[c as usize] {
            return;
        }
        let ct = b.insts[c as usize];
        if ct.op != O_ICMP {
            return;
        }
        let eq = ct.aux == C_EQ || ct.aux == C_NE;
        let s = if eq && int_bits(b, ct.b) == Some(0u64) {
            ct.a
        } else if eq && int_bits(b, ct.a) == Some(0u64) {
            ct.b
        } else if self.counter_step(b, ct.a) {
            ct.a
        } else if self.counter_step(b, ct.b) {
            ct.b
        } else {
            VNONE
        };
        if s == VNONE || (s & (VPARAM | VFLAG)) != 0 || s >= c || self.blk_of[s as usize] != k || self.moved[s as usize] || c - s > FLAG_REACH {
            return;
        }
        let d = b.insts[s as usize].op;
        if d != O_ADD && d != O_SUB && d != O_AND {
            return;
        }
        self.move_before(b, k, s, c);
    }

    pub(module) fn floor_sub(self: &Self, b: &Body, i: u32) Value {
        let t = b.insts[i as usize];
        let c = self.val(t.a);
        if is_vec(t.ty) || t.ty == T_I128 || c == VNONE || (c & (VPARAM | VFLAG)) != 0 || b.insts[c as usize].op != O_ICMP {
            return VNONE;
        }
        let tb = self.val(t.b);
        let tc = self.val(t.c);
        let on_true = int_bits(b, tc) == Some(0u64);
        let s = if on_true {
            tb
        } else if int_bits(b, tb) == Some(0u64) {
            tc
        } else {
            VNONE
        };
        if s == VNONE || (s & (VPARAM | VFLAG)) != 0 || b.insts[s as usize].op != O_SUB {
            return VNONE;
        }
        let n = self.val(b.insts[s as usize].a);
        let a = self.val(b.insts[s as usize].b);
        let ct = b.insts[c as usize];
        let (ca, cb) = (self.val(ct.a), self.val(ct.b));
        let aux = if ca == a && cb == n {
            ct.aux
        } else if ca == n && cb == a {
            mirror(ct.aux)
        } else {
            return VNONE;
        };
        let ok = if on_true {
            aux == C_ULT || aux == C_ULE
        } else {
            aux == C_UGE || aux == C_UGT
        };
        return ast::pick(!ok || !self.at_most(b, a, n, UB_DEPTH), VNONE, s);
    }

    pub(module) fn at_most(self: &Self, b: &Body, a: Value, n: Value, depth: u32) bool {
        if a == n || int_bits(b, a) == Some(0u64) {
            return true;
        }
        if depth == 0 || (a & VFLAG) != 0 {
            return false;
        }
        if (a & VPARAM) == 0 {
            let x = b.insts[a as usize];
            if x.op == O_SELECT {
                let (l, r) = (self.val(x.b), self.val(x.c));
                return self.at_most(b, l, n, depth - 1) && self.at_most(b, r, n, depth - 1);
            }
            if x.op != O_AND {
                return false;
            }
            let (p, q) = (self.val(x.a), self.val(x.b));
            return self.at_most(b, p, n, depth - 1) || self.at_most(b, q, n, depth - 1);
        }
        let k = if (a & ~VPARAM) as usize < self.pblock.len() {
            self.def_blk(a)
        } else {
            NONE
        };
        if k == NONE || k == 0 || k as usize >= self.rpo.len() || k as usize + 1 >= self.pred_at.len() || self.rpo[k as usize] == NONE {
            return false;
        }
        let np = self.pred_at[k as usize + 1] - self.pred_at[k as usize];
        if np == 0 || np > IMPLY_FAN {
            return false;
        }
        let q = (a & ~VPARAM) - b.blocks[k as usize].param_start;
        let mut pe = PredEdges::new(self, k);
        while pe.next(self, b, k) {
            if !self.at_most(b, self.val(b.edge_arg(pe.ed, q)), n, depth - 1) {
                return false;
            }
        }
        return true;
    }

    pub(module) const fn counter_step(self: &Self, b: &Body, v: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let x = b.insts[v as usize];
        return (x.op == O_ADD || x.op == O_SUB) && (int_bits(b, x.b).is_some() || x.op == O_ADD && int_bits(b, x.a).is_some());
    }

    fn fuses_all_uses(self: &mut Self, b: &Body, t: Inst) {
        self.fuses.truncate(0);
        lv::uses_into(b, t, &mut self.fuses);
        if is_terminator(t.op) {
            for g in 0..edge_count(t) {
                let ed = edge_of(b, t, g);
                for q in 0..b.edge_nargs(ed) {
                    self.fuses.push(b.edge_arg(ed, q));
                }
            }
        }
    }

    pub(module) fn reads(self: &mut Self, b: &Body, j: u32, s: u32) bool {
        lv::uses(b, b.insts[j as usize], &mut self.uses);
        for u in 0..self.uses.len() {
            let v = self.val(self.uses[u]);
            if v == s || v == (VFLAG | s) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn sign_select(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if !is_int(t.ty) || t.ty == T_PTR || t.ty == T_I128 || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let c = b.insts[t.a as usize];
        if c.op != O_ICMP || int_bits(b, c.b) != Some(0u64) || c.aux != C_SLT && c.aux != C_SGE || b.type_of(c.a) != t.ty {
            return false;
        }
        let x = int_bits(b, t.b);
        let y = int_bits(b, t.c);
        let m = width_mask(t.ty, pk.ptr_bytes);
        if x.is_none() || y.is_none() || ((x.unwrap() ^ y.unwrap()) & m) != m {
            return false;
        }
        let k0 = if c.aux == C_SLT {
            y.unwrap()
        } else {
            x.unwrap()
        };
        let sh = self.constant(b, t.ty, type_bits(t.ty, pk.ptr_bytes) as u64 - 1);
        let sg = self.made(pk, b, k, i, Inst { op: O_ASHR, ty: t.ty, aux: 0, a: c.a, b: sh, c: VNONE });
        let kv = self.constant(b, t.ty, k0 & m);
        b.insts[i as usize] = Inst { op: O_XOR, ty: t.ty, aux: 0, a: sg, b: kv, c: VNONE };
        let _ = self.number(pk, b, k, i);
        return true;
    }

    pub(module) fn icmp_select(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.aux > C_UGE {
            return false;
        }
        let left = int_bits(b, t.b).is_some();
        let s = ast::pick(left, t.a, t.b);
        if !left && int_bits(b, t.a).is_none() || (s & (VPARAM | VFLAG)) != 0 || s == VNONE || b.insts[s as usize].op != O_SELECT || !cmp_arm(
            pk,
            b,
            t,
            left,
            s,
            ZO_DEPTH,
        ) {
            return false;
        }
        self.repl[i as usize] = self.cmp_into(pk, b, k, i, t, left, s);
        return true;
    }

    fn cmp_into(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst, left: bool, v: Value) Value {
        let mut u = t;
        if left {
            u.a = v;
        } else {
            u.b = v;
        }
        let x = int_bits(b, u.a);
        let y = int_bits(b, u.b);
        if x.is_some() && y.is_some() {
            return self.constant(
                b,
                t.ty,
                holds_const(u.aux, x.unwrap(), y.unwrap(), type_bits(b.type_of(v), pk.ptr_bytes)) as u64,
            );
        }
        let f = order_test(b, u, pk.ptr_bytes);
        if f.is_some() {
            return self.made(pk, b, k, i, f.unwrap());
        }
        let sel = b.insts[v as usize];
        let p = self.cmp_into(pk, b, k, i, t, left, sel.b);
        let q = self.cmp_into(pk, b, k, i, t, left, sel.c);
        return self.made(pk, b, k, i, Inst { op: O_SELECT, ty: t.ty, aux: 0, a: sel.a, b: p, c: q });
    }

    pub(module) fn lane_call(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let s = pk.syms[b.syms[t.a as usize] as usize];
        if !is_vec(t.ty) || s.kind != SK_FUNC || s.def != NONE || pk.isa.len() == 0 {
            return false;
        }
        let n = pk.spell(s.name);
        let (op, lb, fl) = intrin::arith_form(n);
        let nb = type_bytes(t.ty, 8);
        let unary = op == O_FSQRT;
        if op == 0 || !intrin::has(pk.isa, n) || nb > pk.cpu_of(b).vector.max(16) || t.aux as u32 != ast::pick(
            unary,
            1u32,
            2u32,
        ) {
            return false;
        }
        let x = self.val(b.pool[t.c as usize]);
        let y = if unary {
            VNONE
        } else {
            self.val(b.pool[t.c as usize + 1])
        };
        if b.type_of(x) != t.ty || !unary && b.type_of(y) != t.ty {
            return false;
        }
        let lt = if fl {
            ast::pick(lb == 4, T_F32, T_F64)
        } else {
            int_type(lb)
        };
        let vt = vec_type(lt, nb / lb);
        if vt == t.ty {
            b.insts[i as usize] = Inst { op: op, ty: vt, aux: 0, a: x, b: y, c: VNONE };
        } else {
            let xb = self.made(pk, b, k, i, Inst { op: O_BITCAST, ty: vt, aux: 0, a: x, b: VNONE, c: VNONE });
            let yb = if unary {
                VNONE
            } else {
                self.made(pk, b, k, i, Inst { op: O_BITCAST, ty: vt, aux: 0, a: y, b: VNONE, c: VNONE })
            };
            let o = self.made(pk, b, k, i, Inst { op: op, ty: vt, aux: 0, a: xb, b: yb, c: VNONE });
            b.insts[i as usize] = Inst { op: O_BITCAST, ty: t.ty, aux: 0, a: o, b: VNONE, c: VNONE };
        }
        self.refold = true;
        return true;
    }

    pub(module) fn pmull_vec_call(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let v16i8 = vec_type(T_I8, 16);
        if t.aux != 2 || t.ty != v16i8 {
            return false;
        }
        let s = pk.syms[b.syms[t.a as usize] as usize];
        if s.kind != SK_FUNC || s.def != NONE || pk.spell(s.name) != "__sc_x_vmull_p64_q" {
            return false;
        }
        let v2i64 = vec_type(T_I64, 2);
        let x = self.val(b.pool[t.c as usize]);
        let y = self.val(b.pool[t.c as usize + 1]);
        let mut x_vec = VNONE;
        let mut x_lane: u16 = 0;
        if is_op(b, x, O_VEXTRACT) && b.type_of(b.insts[x as usize].a) == v2i64 && b.insts[x as usize].aux <= 1 {
            x_vec = b.insts[x as usize].a;
            x_lane = b.insts[x as usize].aux;
        }
        let mut y_vec = VNONE;
        let mut y_lane: u16 = 0;
        if is_op(b, y, O_VEXTRACT) && b.type_of(b.insts[y as usize].a) == v2i64 && b.insts[y as usize].aux <= 1 {
            y_vec = b.insts[y as usize].a;
            y_lane = b.insts[y as usize].aux;
        }
        let mut lane: u16 = 0;
        let mut va = VNONE;
        let mut vb = VNONE;
        let mut scalar_b = VNONE;
        if x_vec != VNONE && y_vec != VNONE && x_lane == y_lane {
            lane = x_lane;
            va = x_vec;
            vb = y_vec;
        } else if x_vec != VNONE && y_vec == VNONE {
            lane = x_lane;
            va = x_vec;
            scalar_b = y;
        } else if y_vec != VNONE && x_vec == VNONE {
            lane = y_lane;
            va = y_vec;
            scalar_b = x;
        } else {
            return false;
        }
        let target_nm = ast::pick(lane == 0, "__sc_x_vmull_p64_v", "__sc_x_vmull_high_p64_v");
        let sym = pk.find_symbol(target_nm);
        if sym == NONE {
            return false;
        }
        if scalar_b != VNONE {
            let kc = int_bits(b, scalar_b);
            if kc.is_some() {
                let kv = kc.unwrap();
                let at = b.words.len() as u32;
                b.words.push(kv);
                b.words.push(kv);
                vb = self.made(pk, b, k, i, Inst { op: O_WCONST, ty: v2i64, aux: 0, a: at, b: 2, c: VNONE });
            } else {
                vb = self.made(pk, b, k, i, Inst { op: O_SPLAT, ty: v2i64, aux: 0, a: scalar_b, b: VNONE, c: VNONE });
            }
        }
        let mut bsym: u32 = NONE;
        for q in 0..b.syms.len() {
            if b.syms[q] == sym {
                bsym = q as u32;
                break;
            }
        }
        if bsym == NONE {
            bsym = b.syms.len() as u32;
            b.syms.push(sym);
        }
        let tys: [u32; 2] = [v2i64 as u32, v2i64 as u32];
        let sig = b.signature(tys[0..2], 2, false, v16i8);
        let args = b.pool.len() as u32;
        b.pool.push(va);
        b.pool.push(vb);
        b.insts[i as usize] = Inst { op: O_CALL, ty: v16i8, aux: 2, a: bsym, b: sig, c: args };
        self.refold = true;
        return true;
    }

    pub(module) fn copysign_bits(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.aux != 2 || t.ty != T_F64 && t.ty != T_F32 {
            return false;
        }
        let s = pk.syms[b.syms[t.a as usize] as usize];
        let n = pk.spell(s.name);
        let want = ast::pick(t.ty == T_F64, "copysign", "copysignf");
        if s.kind != SK_FUNC || s.def != NONE || n != want {
            return false;
        }
        let (it, sign) = if t.ty == T_F64 {
            (T_I64, 1u64 << 63)
        } else {
            (T_I32, 1u64 << 31)
        };
        let x = self.val(b.pool[t.c as usize]);
        let y = self.val(b.pool[t.c as usize + 1]);
        let xb = self.made(pk, b, k, i, Inst { op: O_BITCAST, ty: it, aux: 0, a: x, b: VNONE, c: VNONE });
        let yb = self.made(pk, b, k, i, Inst { op: O_BITCAST, ty: it, aux: 0, a: y, b: VNONE, c: VNONE });
        let mag = self.constant(b, it, sign - 1);
        let sgn = self.constant(b, it, sign);
        let xa = self.made(pk, b, k, i, Inst { op: O_AND, ty: it, aux: 0, a: xb, b: mag, c: VNONE });
        let ya = self.made(pk, b, k, i, Inst { op: O_AND, ty: it, aux: 0, a: yb, b: sgn, c: VNONE });
        let o = self.made(pk, b, k, i, Inst { op: O_OR, ty: it, aux: 0, a: xa, b: ya, c: VNONE });
        b.insts[i as usize] = Inst { op: O_BITCAST, ty: t.ty, aux: 0, a: o, b: VNONE, c: VNONE };
        self.refold = true;
        return true;
    }

    // Expands constant-length `memcmp` calls (`O_CALL` with `ALLOC_MEMCMP`) into inline SIMD
    // XOR/OR reductions (for equality-only checks > 16 bytes) or wide integer loads (with `O_BSWAP`
    // for lexicographic ordering). Respects `MEMCMP_MAX`/`MEMCMP_EQ_MAX` size caps and `pk.ccmp`
    // code-size/branching preferences.
    pub(module) fn memcmp_eq(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let bk = b.blocks[k as usize];
        if t.aux != 3 || t.ty != T_I32 {
            return false;
        }
        let mut eq = false;
        self.readers(b);
        if i as usize < self.icount.len() && self.icount[i as usize] == 1 && i + 1 < bk.start + bk.len {
            let u = b.insts[i as usize + 1];
            eq = u.op == O_ICMP && (u.aux == C_EQ || u.aux == C_NE) && (u.a == i && int_bits(b, u.b) == Some(0u64) || u.b == i && int_bits(
                b,
                u.a,
            ) == Some(0u64));
        }
        let pa = self.val(b.pool[t.c as usize]);
        let pb = self.val(b.pool[t.c as usize + 1]);
        let nv = self.val(b.pool[t.c as usize + 2]);
        let mut n = int_bits(b, nv);
        if n.is_none() {
            n = self.count_fact(pk, b, k, nv);
        }
        if n.is_none() || n.unwrap() > if eq {
            MEMCMP_EQ_MAX
        } else {
            MEMCMP_MAX
        } {
            return false;
        }
        let c = n.unwrap() as u32;
        if c == 0 {
            b.insts[i as usize] = iconst(T_I32, 0);
            return true;
        }
        if eq && c > 16 && pk.cpu_of(b).vector >= 16 && (!pk.ccmp || ro_operand(pk, b, pa, pb, c)) {
            let vt = vec_type(T_I8, 16);
            let mut d = VNONE;
            for q in 0..(c + 15) / 16 {
                let off = (16 * q).min(c - 16);
                let x = self.made(pk, b, k, i, Inst { op: O_LOAD, ty: vt, aux: 0, a: pa, b: VNONE, c: off });
                let _ = fold_data(pk, b, x);
                let y = self.made(pk, b, k, i, Inst { op: O_LOAD, ty: vt, aux: 0, a: pb, b: VNONE, c: off });
                let _ = fold_data(pk, b, y);
                let z = self.made(pk, b, k, i, Inst { op: O_XOR, ty: vt, aux: 0, a: x, b: y, c: VNONE });
                d = if d == VNONE {
                    z
                } else {
                    self.made(pk, b, k, i, Inst { op: O_OR, ty: vt, aux: 0, a: d, b: z, c: VNONE })
                };
            }
            let one = [d];
            let at = b.pool_list(one[0..1]);
            let rc = (core::OP_SIMD + core::SIMD_REDUCE_OR as u32) as u16;
            let r = self.made(pk, b, k, i, Inst { op: O_VOP, ty: T_I8, aux: rc, a: at, b: 1, c: VNONE });
            let zero = self.constant(b, T_I8, 0);
            let ne = self.made(pk, b, k, i, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: r, b: zero, c: VNONE });
            b.insts[i as usize] = Inst { op: O_ZEXT, ty: T_I32, aux: 0, a: ne, b: VNONE, c: VNONE };
            return true;
        }
        let w: u32 = if c >= 8 {
            8
        } else if c >= 4 {
            4
        } else if c >= 2 {
            2
        } else {
            1
        };
        let parts = (c + w - 1) / w;
        if parts > if eq {
            MEMCMP_EQ_LOADS
        } else {
            MEMCMP_LOADS
        } || !eq && w > 1 && !pk.bswap {
            return false;
        }
        let ty = if w == 8 {
            T_I64
        } else if w == 4 {
            T_I32
        } else if w == 2 {
            T_I16
        } else {
            T_I8
        };
        let mut la = StaticVector::<Value, 8>::new();
        let mut lb = StaticVector::<Value, 8>::new();
        for q in 0..parts {
            let off = (q * w).min(c - w);
            let x = self.made(pk, b, k, i, Inst { op: O_LOAD, ty: ty, aux: 0, a: pa, b: VNONE, c: off });
            let _ = fold_data(pk, b, x);
            let y = self.made(pk, b, k, i, Inst { op: O_LOAD, ty: ty, aux: 0, a: pb, b: VNONE, c: off });
            let _ = fold_data(pk, b, y);
            la.push(x);
            lb.push(y);
        }
        let mut np: u32 = 0;
        let mut left = c;
        while left != 0 {
            let s = if left >= 8 {
                8u32
            } else if left >= 4 {
                4u32
            } else if left >= 2 {
                2u32
            } else {
                1u32
            };
            left -= s;
            np += 1;
        }
        if eq && np <= parts && np > 1 {
            let ui = i + 1;
            let rel = b.insts[ui as usize].aux;
            let mut d = VNONE;
            let mut off: u32 = 0;
            for q in 0..np {
                let s = if c - off >= 8 {
                    8u32
                } else if c - off >= 4 {
                    4u32
                } else if c - off >= 2 {
                    2u32
                } else {
                    1u32
                };
                let st = int_type(s);
                let mut x = self.made(pk, b, k, i, Inst { op: O_LOAD, ty: st, aux: 0, a: pa, b: VNONE, c: off });
                let _ = fold_data(pk, b, x);
                let mut y = self.made(pk, b, k, i, Inst { op: O_LOAD, ty: st, aux: 0, a: pb, b: VNONE, c: off });
                let _ = fold_data(pk, b, y);
                if st != ty {
                    x = self.made(pk, b, k, i, Inst { op: O_ZEXT, ty: ty, aux: 0, a: x, b: VNONE, c: VNONE });
                    y = self.made(pk, b, k, i, Inst { op: O_ZEXT, ty: ty, aux: 0, a: y, b: VNONE, c: VNONE });
                }
                off += s;
                if pk.ccmp {
                    let z = self.made(pk, b, k, i, Inst { op: O_ICMP, ty: T_I8, aux: rel, a: x, b: y, c: VNONE });
                    if q == 0 {
                        d = z;
                        continue;
                    }
                    let o = Inst { op: ast::pick(rel == C_EQ, O_AND, O_OR), ty: T_I8, aux: 0, a: d, b: z, c: VNONE };
                    if q + 1 == np {
                        b.insts[ui as usize] = o;
                        b.insts[i as usize] = iconst(T_I32, 0);
                        return true;
                    }
                    d = self.made(pk, b, k, i, o);
                    continue;
                }
                let z = self.made(pk, b, k, i, Inst { op: O_XOR, ty: ty, aux: 0, a: x, b: y, c: VNONE });
                d = if d == VNONE {
                    z
                } else {
                    self.made(pk, b, k, i, Inst { op: O_OR, ty: ty, aux: 0, a: d, b: z, c: VNONE })
                };
            }
            let zero = self.constant(b, ty, 0);
            let ne = self.made(pk, b, k, i, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: d, b: zero, c: VNONE });
            b.insts[i as usize] = Inst { op: O_ZEXT, ty: T_I32, aux: 0, a: ne, b: VNONE, c: VNONE };
            return true;
        }
        if eq {
            let (l, r) = if parts == 1 {
                (la[0], lb[0])
            } else {
                let mut d = VNONE;
                for q in 0..parts as usize {
                    let x = self.made(pk, b, k, i, Inst { op: O_XOR, ty: ty, aux: 0, a: la[q], b: lb[q], c: VNONE });
                    d = if d == VNONE {
                        x
                    } else {
                        self.made(pk, b, k, i, Inst { op: O_OR, ty: ty, aux: 0, a: d, b: x, c: VNONE })
                    };
                }
                (d, self.constant(b, ty, 0))
            };
            let ne = self.made(pk, b, k, i, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: l, b: r, c: VNONE });
            b.insts[i as usize] = Inst { op: O_ZEXT, ty: T_I32, aux: 0, a: ne, b: VNONE, c: VNONE };
            return true;
        }
        let mut r = VNONE;
        for e in 0..parts as usize {
            let q = parts as usize - 1 - e;
            let mut x = la[q];
            let mut y = lb[q];
            if w > 1 {
                x = self.made(pk, b, k, i, Inst { op: O_BSWAP, ty: ty, aux: 0, a: x, b: VNONE, c: VNONE });
                y = self.made(pk, b, k, i, Inst { op: O_BSWAP, ty: ty, aux: 0, a: y, b: VNONE, c: VNONE });
            }
            let gt = self.made(pk, b, k, i, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: x, b: y, c: VNONE });
            let lt = self.made(pk, b, k, i, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: x, b: y, c: VNONE });
            let g = self.made(pk, b, k, i, Inst { op: O_ZEXT, ty: T_I32, aux: 0, a: gt, b: VNONE, c: VNONE });
            let l = self.made(pk, b, k, i, Inst { op: O_ZEXT, ty: T_I32, aux: 0, a: lt, b: VNONE, c: VNONE });
            let o = Inst { op: O_SUB, ty: T_I32, aux: 0, a: g, b: l, c: VNONE };
            if e == 0 && parts == 1 {
                b.insts[i as usize] = o;
                return true;
            }
            let ov = self.made(pk, b, k, i, o);
            if e == 0 {
                r = ov;
                continue;
            }
            let ne = self.made(pk, b, k, i, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: la[q], b: lb[q], c: VNONE });
            let s = Inst { op: O_SELECT, ty: T_I32, aux: 0, a: ne, b: ov, c: r };
            if q == 0 {
                b.insts[i as usize] = s;
                return true;
            }
            r = self.made(pk, b, k, i, s);
        }
        return true;
    }

    pub(module) fn count_fact(self: &Self, pk: &Package, b: &Body, k: u32, n: Value) Option<u64> {
        let mut q = k;
        for _ in 0..THREAD_DEPTH {
            if self.pred_at[q as usize + 1] - self.pred_at[q as usize] != 1 {
                return None;
            }
            let src = self.preds[self.pred_at[q as usize] as usize];
            let st = term(b, src);
            if st.op == O_BR && !same_edge(b, st.b, st.c) {
                let c = eq_const(b, st.a, b.edge_target(st.b) == q, n, CCMP_DEPTH);
                if c.is_some() {
                    return ast::pick(
                        self.entry_fact(pk, b, k, n, c.unwrap(), THREAD_DEPTH) == Some(true),
                        c,
                        Option::<u64>::None,
                    );
                }
            }
            q = src;
        }
        return None;
    }

    pub(module) fn divide(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op < O_SDIV || t.op > O_UREM || t.ty == T_I128 || t.ty == T_PTR {
            return false;
        }
        let vec = is_vec(t.ty);
        let lt = if vec {
            lane_type(t.ty)
        } else {
            t.ty
        };
        if !is_int(lt) || vec && (pk.vec_mulh & type_bytes(lt, pk.ptr_bytes) as u8) == 0 || !vec && !pk.mul_high {
            return false;
        }
        let c = if vec {
            splat_of(b, t.b)
        } else {
            int_bits(b, t.b)
        };
        if c.is_none() {
            return false;
        }
        let bits = type_bits(lt, pk.ptr_bytes);
        let d = c.unwrap() & width_mask(lt, pk.ptr_bytes);
        let signed = t.op == O_SDIV || t.op == O_SREM;
        if signed && (d == 0 || d == width_mask(lt, pk.ptr_bytes)) || !signed && (d == 0 || (d & d - 1) == 0 || bits == 64 && !pk.mul_high) {
            return false;
        }
        let index = t.op == O_UREM && type_bytes(lt, pk.ptr_bytes) == pk.ptr_bytes;
        if self.defer_div && !vec && ((pk.vec_mulh & type_bytes(lt, pk.ptr_bytes) as u8) != 0 || index) {
            self.deferred = true;
            return false;
        }
        if signed {
            return self.divide_signed(pk, b, k, i, sign_extend(d, bits));
        }
        let mg = magic(d, bits);
        let (m, sh, add) = (mg.m, mg.s, mg.add);
        let n = t.a;
        let mut q = VNONE;
        if bits == 32 && !add && !vec {
            let w = self.before(b, k, i, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: n, b: VNONE, c: VNONE });
            let mv = self.constant(b, T_I64, m);
            let p = self.before(b, k, i, Inst { op: O_MUL, ty: T_I64, aux: 0, a: w, b: mv, c: VNONE });
            let sv = self.constant(b, T_I64, 32 + sh);
            let h = self.before(b, k, i, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: p, b: sv, c: VNONE });
            q = self.before(b, k, i, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: h, b: VNONE, c: VNONE });
        }
        if q == VNONE {
            q = self.mulhu_quotient(b, k, i, n, m, sh, add);
        }
        if t.op == O_UDIV {
            if !vec {
                let m = width_mask(t.ty, pk.ptr_bytes);
                let cq = self.constant(b, t.ty, m / d);
                self.enter(LOG_UB, q, cq << 1);
                if d >= 2 {
                    let cz = self.constant(b, t.ty, 0);
                    self.note_signed(pk, b, q, true, cz, 0);
                    self.note_signed(pk, b, q, false, cq, 0);
                }
                if (n & VFLAG) == 0 && int_bits(b, n).is_none() {
                    self.note_le(q, n);
                }
            }
            self.repl[i as usize] = q;
            self.refold = true;
            return true;
        }
        let prod = self.before(b, k, i, Inst { op: O_MUL, ty: t.ty, aux: 0, a: q, b: t.b, c: VNONE });
        let rem = self.before(b, k, i, Inst { op: O_SUB, ty: t.ty, aux: 0, a: n, b: prod, c: VNONE });
        if !vec {
            let m = width_mask(t.ty, pk.ptr_bytes);
            self.enter(LOG_UB, rem, t.b << 1 | 1);
            if d - 1 <= m >> 1 {
                let cz = self.constant(b, t.ty, 0);
                self.note_signed(pk, b, rem, true, cz, 0);
                self.note_signed(pk, b, rem, false, t.b, -1);
            }
            if (n & VFLAG) == 0 && int_bits(b, n).is_none() {
                self.note_le(rem, n);
            }
        }
        self.repl[i as usize] = rem;
        self.refold = true;
        return true;
    }

    fn mulhu_quotient(self: &mut Self, b: &mut Body, k: u32, i: u32, n: Value, m: u64, sh: u64, add: bool) Value {
        let t = b.insts[i as usize];
        let mv = self.lane_const(b, t.ty, m);
        let h = self.before(b, k, i, Inst { op: O_MULHU, ty: t.ty, aux: 0, a: n, b: mv, c: VNONE });
        let mut q = h;
        if add {
            let diff = self.before(b, k, i, Inst { op: O_SUB, ty: t.ty, aux: 0, a: n, b: h, c: VNONE });
            let one = self.lane_const(b, t.ty, 1);
            let half = self.before(b, k, i, Inst { op: O_LSHR, ty: t.ty, aux: 0, a: diff, b: one, c: VNONE });
            q = self.before(b, k, i, Inst { op: O_ADD, ty: t.ty, aux: 0, a: half, b: h, c: VNONE });
        }
        if sh != 0 {
            let sv = self.lane_const(b, t.ty, sh);
            q = self.before(b, k, i, Inst { op: O_LSHR, ty: t.ty, aux: 0, a: q, b: sv, c: VNONE });
        }
        return q;
    }

    fn divide_signed(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, d: i64) bool {
        let t = b.insts[i as usize];
        let ty = t.ty;
        let vec = is_vec(ty);
        let lt = if vec {
            lane_type(ty)
        } else {
            ty
        };
        let bits = type_bits(lt, pk.ptr_bytes);
        let quot = t.op == O_SDIV;
        let n = t.a;
        if d == 1 {
            self.repl[i as usize] = if quot {
                n
            } else {
                self.lane_const(b, ty, 0)
            };
            return true;
        }
        let ad = if d < 0 {
            0u64.wrapping_sub(d as u64)
        } else {
            d as u64
        };
        let wm = width_mask(lt, pk.ptr_bytes);
        let mut n_nonneg = false;
        if !vec {
            if let Some(hi) = self.ubound(pk, b, n, UB_DEPTH) {
                n_nonneg = hi <= wm >> 1;
            }
            if !n_nonneg && !self.no_srange(b, n, UB_DEPTH) {
                if let Some(sr) = self.srange(pk, b, n, UB_DEPTH) {
                    n_nonneg = sr.0 >= 0;
                }
            }
        }
        if (ad & ad - 1) == 0 {
            let s = ad.trailing_zeros() as u64;
            if n_nonneg {
                if !quot {
                    let mv = self.lane_const(b, ty, ad - 1);
                    self.repl[i as usize] = self.before(
                        b,
                        k,
                        i,
                        Inst { op: O_AND, ty: ty, aux: 0, a: n, b: mv, c: VNONE },
                    );
                    return true;
                }
                let sv = self.lane_const(b, ty, s);
                let mut q = self.before(b, k, i, Inst { op: O_LSHR, ty: ty, aux: 0, a: n, b: sv, c: VNONE });
                if d < 0 {
                    q = self.before(b, k, i, Inst { op: O_NEG, ty: ty, aux: 0, a: q, b: VNONE, c: VNONE });
                }
                self.repl[i as usize] = q;
                return true;
            }
            let mut sgn = n;
            if s > 1 {
                let sv = self.lane_const(b, ty, s - 1);
                sgn = self.before(b, k, i, Inst { op: O_ASHR, ty: ty, aux: 0, a: n, b: sv, c: VNONE });
            }
            let rv = self.lane_const(b, ty, bits as u64 - s);
            let bias = self.before(b, k, i, Inst { op: O_LSHR, ty: ty, aux: 0, a: sgn, b: rv, c: VNONE });
            let up = self.before(b, k, i, Inst { op: O_ADD, ty: ty, aux: 0, a: n, b: bias, c: VNONE });
            if !quot {
                let mv = self.lane_const(b, ty, ~(ad - 1) & wm);
                let low = self.before(b, k, i, Inst { op: O_AND, ty: ty, aux: 0, a: up, b: mv, c: VNONE });
                self.repl[i as usize] = self.before(b, k, i, Inst { op: O_SUB, ty: ty, aux: 0, a: n, b: low, c: VNONE });
                return true;
            }
            let sv = self.lane_const(b, ty, s);
            let mut q = self.before(b, k, i, Inst { op: O_ASHR, ty: ty, aux: 0, a: up, b: sv, c: VNONE });
            if d < 0 {
                q = self.before(b, k, i, Inst { op: O_NEG, ty: ty, aux: 0, a: q, b: VNONE, c: VNONE });
            }
            self.repl[i as usize] = q;
            return true;
        }
        if bits == 64 && !pk.mul_high {
            return false;
        }
        let sg = smagic(ad, bits);
        let (m, sh) = (sg.m, sg.s);
        let h = if bits <= 32 && !vec {
            let w = self.before(b, k, i, Inst { op: O_SEXT, ty: T_I64, aux: 0, a: n, b: VNONE, c: VNONE });
            let mv = self.constant(b, T_I64, m);
            let p = self.before(b, k, i, Inst { op: O_MUL, ty: T_I64, aux: 0, a: w, b: mv, c: VNONE });
            let sv = self.constant(b, T_I64, bits + sh);
            let hw = self.before(b, k, i, Inst { op: O_ASHR, ty: T_I64, aux: 0, a: p, b: sv, c: VNONE });
            self.before(b, k, i, Inst { op: O_TRUNC, ty: ty, aux: 0, a: hw, b: VNONE, c: VNONE })
        } else {
            let mv = self.lane_const(b, ty, m);
            let mut h = self.before(b, k, i, Inst { op: O_MULHS, ty: ty, aux: 0, a: n, b: mv, c: VNONE });
            if sign_extend(m, bits) < 0 {
                h = self.before(b, k, i, Inst { op: O_ADD, ty: ty, aux: 0, a: h, b: n, c: VNONE });
            }
            if sh != 0 {
                let sv = self.lane_const(b, ty, sh);
                h = self.before(b, k, i, Inst { op: O_ASHR, ty: ty, aux: 0, a: h, b: sv, c: VNONE });
            }
            h
        };
        let top = self.lane_const(b, ty, bits as u64 - 1);
        let q = if n_nonneg {
            if d > 0 {
                h
            } else {
                self.before(b, k, i, Inst { op: O_NEG, ty: ty, aux: 0, a: h, b: VNONE, c: VNONE })
            }
        } else if d > 0 {
            let neg = self.before(b, k, i, Inst { op: O_LSHR, ty: ty, aux: 0, a: n, b: top, c: VNONE });
            self.before(b, k, i, Inst { op: O_ADD, ty: ty, aux: 0, a: h, b: neg, c: VNONE })
        } else {
            let sgn = self.before(b, k, i, Inst { op: O_ASHR, ty: ty, aux: 0, a: n, b: top, c: VNONE });
            self.before(b, k, i, Inst { op: O_SUB, ty: ty, aux: 0, a: sgn, b: h, c: VNONE })
        };
        if quot {
            self.repl[i as usize] = q;
            self.refold = true;
            return true;
        }
        let prod = self.before(b, k, i, Inst { op: O_MUL, ty: ty, aux: 0, a: q, b: t.b, c: VNONE });
        self.repl[i as usize] = self.before(b, k, i, Inst { op: O_SUB, ty: ty, aux: 0, a: n, b: prod, c: VNONE });
        self.refold = true;
        return true;
    }

    fn lane_const(self: &mut Self, b: &mut Body, ty: u8, v: u64) Value {
        if !is_vec(ty) {
            return self.constant(b, ty, v);
        }
        let lb = type_bits(lane_type(ty), 8) as u64;
        let x = if lb == 64 {
            v
        } else {
            v & (1u64 << lb) - 1
        };
        let h = mix(O_WCONST as u64 | ty as u64 << 8, x);
        let f = switch self.made.get(&h) {
            Some(y) => *y,
            None => NONE,
        };
        if f != NONE && b.insts[f as usize].op == O_WCONST && b.insts[f as usize].ty == ty && splat_of(b, f) == Some(x) {
            return f;
        }
        let (w, nw) = splat_words(b, ty, x);
        return self.add_const(b, Inst { op: O_WCONST, ty: ty, aux: 0, a: w, b: nw, c: VNONE }, h);
    }

    pub(module) fn rem_by_quotient(self: &mut Self, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op != O_UREM && t.op != O_SREM || !is_int(t.ty) || t.ty == T_I128 || is_vec(t.ty) {
            return false;
        }
        let d = Inst { op: ast::pick(t.op == O_UREM, O_UDIV, O_SDIV), ty: t.ty, aux: t.aux, a: t.a, b: t.b, c: t.c };
        let q = switch self.pure.get(&value_hash(b, d)) {
            Some(v) => *v,
            None => NONE,
        };
        if q == NONE || !same_value(b, b.insts[q as usize], d) {
            return false;
        }
        let qv = self.val(q);
        let prod = self.before(b, k, i, Inst { op: O_MUL, ty: t.ty, aux: 0, a: qv, b: t.b, c: VNONE });
        self.repl[i as usize] = self.before(b, k, i, Inst { op: O_SUB, ty: t.ty, aux: 0, a: t.a, b: prod, c: VNONE });
        self.refold = true;
        return true;
    }

    pub(module) const fn copied_args(self: &mut Self, pk: &Package, b: &mut Body, i: u32) Inst {
        let t = b.insts[i as usize];
        let np = b.pool[t.b as usize].min(t.aux);
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize];
            let v = b.pool[(t.c + k) as usize];
            if (pt & AGG) == 0 {
                continue;
            }
            let big = b.pool[(pt & ~AGG) as usize] > pk.arg_copy;
            if big && (t.op != O_CALL || k >= 64 || ((self.call_wargs(pk, b, t) | self.call_esc(pk, b, t)) >> k as u64 & 1) != 0) {
                continue;
            }
            let mut m = self.recall(v, self.pprior, T_NONE, self.tprior, 0);
            if m == VNONE || (m & (VPARAM | VFLAG)) != 0 || b.insts[m as usize].op != O_MEMCPY {
                let vs = if (v & (VPARAM | VFLAG)) == 0 && v as usize < self.pder.len() {
                    self.pder[v as usize]
                } else {
                    NONE
                };
                if vs != NONE && !self.pleak[vs as usize] {
                    let bk = b.blocks[self.blk_of[i as usize] as usize];
                    let mut wslots = StaticVector::<u32, 16>::new();
                    let mut j = i;
                    let mut steps: u32 = 0;
                    while j > bk.start && steps < 16 {
                        j -= 1;
                        let w = b.insts[j as usize];
                        if self.moved[j as usize] || self.blk_of[j as usize] != self.blk_of[i as usize] {
                            break;
                        }
                        if self.repl[j as usize] != VNONE {
                            continue;
                        }
                        steps += 1;
                        if w.op == O_MEMCPY && w.a == v {
                            let bs = if (w.b & (VPARAM | VFLAG)) == 0 && w.b as usize < self.pder.len() {
                                self.pder[w.b as usize]
                            } else {
                                NONE
                            };
                            let mut clash = false;
                            for q in 0..wslots.len() {
                                if bs == wslots[q] {
                                    clash = true;
                                    break;
                                }
                            }
                            if !clash {
                                m = j;
                            }
                            break;
                        }
                        if !self.writes_inst(pk, b, w) {
                            continue;
                        }
                        if (w.op == O_STORE || w.op == O_MEMCPY || w.op == O_MEMSET) && (w.aux & MEM_VOLATILE) == 0 && (w.a & (VPARAM | VFLAG)) == 0 && w.a as usize < self.pder.len() {
                            let ws = self.pder[w.a as usize];
                            if ws != NONE && ws != vs && !self.pleak[ws as usize] && wslots.len() < 16 {
                                wslots.push(ws);
                                continue;
                            }
                        }
                        break;
                    }
                }
            }
            if m == VNONE || (m & (VPARAM | VFLAG)) != 0 || b.insts[m as usize].op != O_MEMCPY {
                let size = b.pool[(pt & ~AGG) as usize] as i64;
                let (src, rel, cp) = self.copy_of(b, self.blk_of[i as usize], i, v, 0, size);
                let n = if cp == NONE {
                    Option::<u64>::None
                } else {
                    int_bits(b, b.insts[cp as usize].c)
                };
                if !big && src != VNONE && rel == 0 && b.insts[cp as usize].a == v && n.is_some() && n.unwrap() == size as u64 {
                    b.pool[(t.c + k) as usize] = src;
                    self.rewrote = true;
                }
                continue;
            }
            let c = b.insts[m as usize];
            let n = int_bits(b, c.c);
            let ca = self.base(b, c.a);
            let cb = self.base(b, c.b);
            let s = if (c.a & (VPARAM | VFLAG)) == 0 && c.a as usize < self.pder.len() {
                self.pder[c.a as usize]
            } else {
                NONE
            };
            let foreign = s != NONE && !self.pleak[s as usize] && ((c.b & (VPARAM | VFLAG)) != 0 || c.b as usize < self.pder.len() && self.pder[c.b as usize] != s);
            let kept = big && self.kept_source(pk, b, i, t, k, c.b);
            let apart = (c.aux & MEM_OVERLAP) == 0 || ca != NONE && cb != NONE && ca != cb || foreign || kept;
            if c.a != v || c.b == v || (c.aux & MEM_VOLATILE) != 0 || n.is_none() || n.unwrap() != b.pool[(pt & ~AGG) as usize] as u64 || !apart || big && !kept {
                continue;
            }
            b.pool[(t.c + k) as usize] = c.b;
            self.rewrote = true;
        }
        return t;
    }

    pub(module) fn result_into(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) bool {
        let n = int_bits(b, t.c);
        let c = self.acc(b, i, t.a);
        if c < CL_NOALIAS || c >= CL_FROZEN || (class_bit(c) & self.sbits) != 0 {
            return false;
        }
        let mut hops = Vector::<u32>::new();
        let mut src = t.b;
        let bk = b.blocks[k as usize];
        let mut j = i;
        while j > bk.start {
            if (src & (VPARAM | VFLAG)) != 0 || b.insts[src as usize].op != O_SLOTADDR {
                return false;
            }
            j -= 1;
            let w = b.insts[j as usize];
            if self.moved[j as usize] || self.blk_of[j as usize] != k {
                return false;
            }
            if self.repl[j as usize] != VNONE || pure_op(w.op) {
                continue;
            }
            if w.op != O_MEMCPY || w.a != src || w.b == src || (w.aux & MEM_VOLATILE) != 0 || int_bits(b, w.c) != n || hops.len() as u32 == RESULT_HOPS {
                break;
            }
            hops.push(j);
            src = w.b;
        }
        let u = b.insts[j as usize];
        let late = (t.a & (VPARAM | VFLAG)) == 0 && self.blk_of[t.a as usize] == k && t.a > j;
        if j == i || u.op != O_CALL || self.repl[j as usize] != VNONE || late {
            return false;
        }
        let np = b.pool[u.b as usize];
        let rt = b.pool[u.b as usize + 2];
        if (rt & AGG) == 0 || u.aux != np + 1 || b.pool[(u.c + np) as usize] != src || np >= 64 || n != Option::<u64>::Some(
            b.pool[(rt & ~AGG) as usize],
        ) || (self.call_esc(pk, b, u) >> np as u64 & 1) != 0 || (self.call_fx(pk, b, u) & FX_STALL) != 0 {
            return false;
        }
        if (self.owned_args(pk, b, u) & class_bit(c)) != 0 {
            return false;
        }
        for q in 0..np {
            let v = b.pool[(u.c + q) as usize];
            let d = self.acc(b, j, v);
            if v == src || b.type_of(v) == T_PTR && (self.under_bits(d) & class_bit(c)) != 0 {
                return false;
            }
        }
        for x in 0..b.insts.len() as u32 {
            let mut chain = x == i || x == j;
            for h in 0..hops.len() {
                chain = chain || hops[h] == x;
            }
            if self.repl[x as usize] != VNONE || chain {
                continue;
            }
            let w = b.insts[x as usize];
            if w.op == O_SLOTADDR && result_slot(b, t, &hops, w.a) && x != t.b && !result_addr(b, t, &hops, x) {
                return false;
            }
            lv::uses_edges(b, w, &mut self.uses);
            for q in 0..self.uses.len() {
                if result_addr(b, t, &hops, self.val(self.uses[q])) {
                    return false;
                }
            }
        }
        b.pool[(u.c + np) as usize] = t.a;
        self.repl[i as usize] = DROPPED;
        for h in 0..hops.len() {
            self.repl[hops[h] as usize] = DROPPED;
        }
        self.pend.truncate(0);
        return true;
    }

    const fn kept_source(self: &Self, pk: &Package, b: &Body, i: u32, t: Inst, k: u32, a: Value) bool {
        let mut x = a;
        for _ in 0..FRAME_DEPTH {
            if (x & (VPARAM | VFLAG)) != 0 || b.insts[x as usize].op != O_PTRADD || b.insts[x as usize].b != VNONE {
                break;
            }
            x = b.insts[x as usize].a;
        }
        let q = entry_param(b, x);
        if q != NONE && q as usize < b.refs.len() && (b.refs[q as usize] & (REF_READONLY | REF_INNER)) == REF_READONLY {
            return true;
        }
        if q != NONE && b.sig != NONE && q < b.pool[b.sig as usize] && (b.pool[(b.sig + 3 + q) as usize] & AGG) != 0 {
            let ab = self.base(b, a);
            if ab != NONE && !self.sesc[ab as usize] {
                return true;
            }
        }
        let sl = if (a & (VPARAM | VFLAG)) == 0 && a as usize < self.pder.len() {
            self.pder[a as usize]
        } else {
            NONE
        };
        if sl != NONE && !self.pleak[sl as usize] {
            let sy_mask = if t.op == O_CALL {
                self.call_wargs(pk, b, t) | self.call_esc(pk, b, t)
            } else {
                ~0u64
            };
            for q2 in 0..t.aux as u32 {
                if q2 == k {
                    continue;
                }
                let av = b.pool[(t.c + q2) as usize];
                if b.type_of(av) == T_PTR && (av & (VPARAM | VFLAG)) == 0 && av as usize < self.pder.len() && self.pder[av as usize] == sl && (q2 >= 64 || (sy_mask >> q2 as u64 & 1) != 0) {
                    return false;
                }
            }
            return true;
        }
        let c = self.class(a);
        if c < CL_NOALIAS || c >= CL_FROZEN || (class_bit(c) & self.sbits) != 0 || (self.owned_args(pk, b, t) & class_bit(
            c,
        )) != 0 {
            return false;
        }
        for q in 0..t.aux as u32 {
            let v = b.pool[(t.c + q) as usize];
            let d = self.acc(b, i, v);
            if q != k && b.type_of(v) == T_PTR && (self.under_bits(d) & class_bit(c)) != 0 {
                return false;
            }
        }
        return true;
    }

    pub(module) fn number(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let h = value_hash(b, t);
        let found = switch self.pure.get(&h) {
            Some(v) => *v,
            None => NONE,
        };
        if found != NONE && same_value(b, as_plain(b.insts[found as usize]), t) {
            if t.op == O_PTRADD && (t.aux & PTR_NONNULL) == 0 {
                b.insts.index_mut(found as usize).aux &= PTR_SCALE;
            }
            self.repl[i as usize] = found;
            return true;
        }
        self.enter(LOG_PURE, h, i);
        if self.inner[k as usize] != NONE && self.hoist(pk, b, k, i, false, false, false) {
            if t.op >= O_SDIV && t.op <= O_UREM && !(self.inner[k as usize] == k && self.preh[k as usize] == self.blk_of[i as usize] && self.runs_first_pure(
                pk,
                b,
                k,
                i,
            )) {
                b.insts[i as usize] = unguarded(b.insts[i as usize]);
            }
            return true;
        }
        return false;
    }

    pub(module) fn exact_reciprocal(self: &mut Self, b: &mut Body, i: u32) {
        let mut t = b.insts[i as usize];
        if t.op != O_FDIV {
            return;
        }
        let lt = if is_vec(t.ty) {
            lane_type(t.ty)
        } else {
            t.ty
        };
        let c = float_splat(b, t.b);
        let frac = ast::pick(lt == T_F64, 0xFFFFFFFFFFFFFu64, 0x7FFFFFu64);
        if c.is_none() || (c.unwrap() & frac) != 0 || !regular(lt, c.unwrap()) {
            return;
        }
        let one = ast::pick(lt == T_F64, 0x3FF0000000000000u64, 0x3F800000u64);
        let r = le::float_op(O_FDIV, lt, one, c.unwrap());
        if regular(lt, r) {
            t.op = O_FMUL;
            t.b = self.fconst_of(b, t.ty, r);
            b.insts[i as usize] = t;
        }
    }

    // Applies IEEE-relaxing scalar and vector floating-point rewrites gated by `pk.fmath | b.fmath`:
    // identity/zero elimination (`FM_FINITE`/`FM_NSZ`), constant reciprocal multiplication
    // (`FM_RECIP`), constant reassociation (`FM_ASSOC`), and FMA contraction (`FM_CONTRACT`) when
    // the target CPU supports FMA and the addend is not loop-carried.
    pub(module) fn fast_math(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) Value {
        let fm = pk.fmath | b.fmath;
        let mut t = b.insts[i as usize];
        let op = t.op;
        let vec = is_vec(t.ty);
        let lt = if vec {
            lane_type(t.ty)
        } else {
            t.ty
        };
        if lt != T_F32 && lt != T_F64 {
            return VNONE;
        }
        if (op == O_FADD || op == O_FMUL) && float_splat(b, t.a).is_some() && float_splat(b, t.b).is_none() {
            let x = t.a;
            t.a = t.b;
            t.b = x;
            b.insts[i as usize] = t;
        }
        let one = ast::pick(lt == T_F64, 0x3FF0000000000000u64, 0x3F800000u64);
        let cb = float_splat(b, t.b);
        let finite = (fm & FM_FINITE) != 0;
        let nsz = (fm & FM_NSZ) != 0;
        if cb.is_some() {
            let c = cb.unwrap();
            let sign = ast::pick(lt == T_F64, 1u64 << 63, 1u64 << 31);
            if (op == O_FADD || op == O_FSUB) && (c & ~sign) == 0 && nsz || (op == O_FMUL || op == O_FDIV) && c == one && finite {
                return t.a;
            }
            if op == O_FMUL && c == 0 && finite && nsz {
                return t.b;
            }
            if op == O_FDIV && (fm & FM_RECIP) != 0 {
                let r = le::float_op(O_FDIV, lt, one, c);
                if regular(lt, r) {
                    t.op = O_FMUL;
                    t.b = self.fconst_of(b, t.ty, r);
                    b.insts[i as usize] = t;
                    return VNONE;
                }
            }
            if (op == O_FADD || op == O_FMUL) && (fm & FM_ASSOC) != 0 && (t.a & (VPARAM | VFLAG)) == 0 {
                let x = b.insts[t.a as usize];
                let c1 = if x.op == op && x.ty == t.ty {
                    float_splat(b, x.b)
                } else {
                    Option::<u64>::None
                };
                if c1.is_some() {
                    let r = le::float_op(op, lt, c1.unwrap(), c);
                    if regular(lt, r) || r == 0 {
                        t.a = x.a;
                        t.b = self.fconst_of(b, t.ty, r);
                        b.insts[i as usize] = t;
                        return VNONE;
                    }
                }
            }
        }
        if op == O_FSUB && t.a == t.b && finite && nsz {
            return self.fconst_of(b, t.ty, 0);
        }
        let cpu = pk.cpu_of(b);
        let nb = type_bytes(t.ty, 8);
        let fma_ok = if vec {
            cpu.fma && nb >= 8 && nb <= cpu.vector || cpu.relaxed && nb == 16
        } else {
            cpu.fma
        };
        if (op == O_FADD || op == O_FSUB) && (fm & FM_CONTRACT) != 0 && fma_ok {
            let sign = if lt == T_F64 {
                1u64 << 63
            } else {
                1u64 << 31
            };
            let mut m = VNONE;
            let mut x = VNONE;
            let mut y = VNONE;
            let mut c = VNONE;
            let mut neg_c = false;
            let mut neg_x = false;
            if is_fmul(b, t.a, t.ty) {
                m = t.a;
                c = t.b;
                x = b.insts[m as usize].a;
                y = b.insts[m as usize].b;
                if op == O_FSUB {
                    let cc = float_splat(b, c);
                    if cc.is_some() {
                        c = self.fconst_of(b, t.ty, cc.unwrap() ^ sign);
                    } else if is_fneg(b, c, t.ty) {
                        c = b.insts[c as usize].a;
                    } else if !self.carried(c, k) {
                        self.readers(b);
                        if m as usize < self.icount.len() && self.icount[m as usize] == 1 {
                            neg_c = true;
                        } else {
                            m = VNONE;
                        }
                    } else {
                        m = VNONE;
                    }
                }
            }
            if m == VNONE && is_fmul(b, t.b, t.ty) {
                m = t.b;
                c = t.a;
                x = b.insts[m as usize].a;
                y = b.insts[m as usize].b;
                if op == O_FSUB {
                    let xc = float_splat(b, x);
                    let yc = float_splat(b, y);
                    if xc.is_some() {
                        x = self.fconst_of(b, t.ty, xc.unwrap() ^ sign);
                    } else if yc.is_some() {
                        y = self.fconst_of(b, t.ty, yc.unwrap() ^ sign);
                    } else if is_fneg(b, x, t.ty) {
                        x = b.insts[x as usize].a;
                    } else if is_fneg(b, y, t.ty) {
                        y = b.insts[y as usize].a;
                    } else if !self.carried(c, k) {
                        self.readers(b);
                        if m as usize < self.icount.len() && self.icount[m as usize] == 1 {
                            neg_x = true;
                        } else {
                            m = VNONE;
                        }
                    } else {
                        m = VNONE;
                    }
                }
            }
            if m != VNONE && !self.carried(c, k) {
                if neg_c {
                    c = self.before(b, k, i, Inst { op: O_FNEG, ty: t.ty, aux: 0, a: c, b: VNONE, c: VNONE });
                } else if neg_x {
                    x = self.before(b, k, i, Inst { op: O_FNEG, ty: t.ty, aux: 0, a: x, b: VNONE, c: VNONE });
                }
                if vec {
                    let ops = [x, y, c];
                    let at3 = b.pool_list(ops[0..3]);
                    let code = (core::OP_SIMD + core::SIMD_FMA as u32) as u16;
                    b.insts[i as usize] = Inst { op: O_VOP, ty: t.ty, aux: code, a: at3, b: 3, c: VNONE };
                } else {
                    b.insts[i as usize] = Inst { op: O_FMA, ty: t.ty, aux: 0, a: x, b: y, c: c };
                }
            }
        }
        return VNONE;
    }

    const fn carried(self: &Self, c: Value, k: u32) bool {
        if (c & (VPARAM | VFLAG)) != VPARAM {
            return false;
        }
        let h = self.pblock[(c & ~VPARAM) as usize];
        return self.inner[h as usize] == h && self.in_loop(h, k);
    }
}
