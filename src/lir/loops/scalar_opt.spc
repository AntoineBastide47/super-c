// LIR loop carry-forward, trap hoisting, local-slot promotion, and division/urem strength reduction.
import lir::loops::core as *;
import lir::loops::vec_emit as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::verify as lv;
import ast::ast as ast;

struct NoFullBound {
    iv0: Value,
    bound: Value,
    has_tc: bool,
    tc: u64,
    signed: bool,
    bits: u32,
}

const EMPTY_NFB: NoFullBound = NoFullBound { iv0: VNONE, bound: VNONE, has_tc: false, tc: 0, signed: false, bits: 0 };

extend LoopOpt {
    // Eliminates loop-carried store-to-load memory forwarding (`a[i + d] = v; ... = a[i]` with small
    // constant lag `d`) by preloading initial elements in a new preheader block and threading the
    // stored values through new header block parameters across iterations.
    // Soundness: verifies non-volatile accesses, constant unit-stride IV, and no aliasing intervening store via `cl`.
    pub(module) fn carry_forward(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        u: u32,
        inner: []u32,
        dpre: []u32,
        dpost: []u32,
        cl: Classes,
    ) bool {
        if p == NONE || (b.blocks[h as usize].flags & BLOCK_NOVEC) != 0 {
            return false;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let entry_ed = tp.a;
        let hb = b.blocks[h as usize];
        let th = term(b, h);
        if hb.param_len == 0 || hb.len > 128 || th.op != O_BR {
            return false;
        }
        let mut back_ed = NONE;
        let mut back_is_b = false;
        if self.lblocks.len() == 1 && u == h {
            let tb = b.edge_target(th.b);
            let tc = b.edge_target(th.c);
            if tb == h && tc != h {
                back_ed = th.b;
                back_is_b = true;
            } else if tc == h && tb != h {
                back_ed = th.c;
                back_is_b = false;
            } else {
                return false;
            }
        } else if self.lblocks.len() == 2 && u != h {
            let ub = b.blocks[u as usize];
            let tu = term(b, u);
            let tb = b.edge_target(th.b);
            let tc = b.edge_target(th.c);
            let enters_u = tb == u && !self.inl[tc as usize] && b.edge_nargs(th.b) == 0 || tc == u && !self.inl[tb as usize] && b.edge_nargs(
                th.c,
            ) == 0;
            if !enters_u || ub.param_len != 0 || tu.op != O_JMP || b.edge_target(tu.a) != h {
                return false;
            }
            for i in ub.start..ub.start + ub.len - 1 {
                if !cf_pure(b, b.insts[i as usize]) {
                    return false;
                }
            }
            back_ed = tu.a;
        } else {
            return false;
        }
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            let ok = cf_pure(b, t) || (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) == 0;
            if !ok {
                return false;
            }
        }
        if !LoopOpt::header_in_two(b, h) {
            return false;
        }
        let mut iv = VNONE;
        let mut j_init = VNONE;
        let mut is_ptr_iv = false;
        let mut ptr_step: i64 = 0;
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            let ty = b.params[(hb.param_start + q) as usize];
            if !is_int(ty) || ty == T_I128 || is_vec(ty) {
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
            if is_inc && ji != VNONE && !self.defined_in(ji) {
                iv = pv;
                j_init = ji;
                break;
            }
        }
        if iv == VNONE {
            for q in 0..hb.param_len as u32 {
                let pv = VPARAM | hb.param_start + q;
                if b.params[(hb.param_start + q) as usize] != T_PTR {
                    continue;
                }
                let nx = b.edge_arg(back_ed, q);
                if nx == VNONE || (nx & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let nt = b.insts[nx as usize];
                if nt.op == O_PTRADD && nt.a == pv && nt.b == VNONE {
                    let st = (nt.c as i32) as i64;
                    let ji = b.edge_arg(entry_ed, q);
                    if (st == 1 || st == 2 || st == 4 || st == 8) && ji != VNONE && !self.defined_in(ji) {
                        iv = pv;
                        j_init = ji;
                        is_ptr_iv = true;
                        ptr_step = st;
                        break;
                    }
                }
            }
        }
        if iv == VNONE {
            return false;
        }
        let mut st_i: [u32; 16] = [0; 16];
        let mut st_base: [Value; 16] = [VNONE; 16];
        let mut st_off: [i64; 16] = [0; 16];
        let mut st_eb: [i64; 16] = [0; 16];
        let mut st_ty: [u8; 16] = [0; 16];
        let mut st_val: [Value; 16] = [VNONE; 16];
        let mut n_st: usize = 0;

        let mut ld_i: [u32; 32] = [0; 32];
        let mut ld_base: [Value; 32] = [VNONE; 32];
        let mut ld_off: [i64; 32] = [0; 32];
        let mut ld_eb: [i64; 32] = [0; 32];
        let mut ld_ty: [u8; 32] = [0; 32];
        let mut n_ld: usize = 0;

        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_STORE {
                if n_st >= 16 {
                    return false;
                }
                let ty = b.type_of(t.b);
                let eb = type_bytes(ty, ptr) as i64;
                let (base, sc, off) = if is_ptr_iv {
                    let (ok, d) = cf_ptr_addr(b, t.a, iv, t.c as i32);
                    (ast::pick(ok, j_init, VNONE), ptr_step, d)
                } else {
                    self.cf_addr(b, t.a, iv, t.c as i32)
                };
                st_i[n_st] = i;
                st_base[n_st] = ast::pick(sc == eb, base, VNONE);
                st_off[n_st] = off;
                st_eb[n_st] = eb;
                st_ty[n_st] = ty;
                st_val[n_st] = t.b;
                n_st += 1;
            } else if t.op == O_LOAD && !is_vec(t.ty) && t.ty != T_I128 && n_ld < 32 {
                let eb = type_bytes(t.ty, ptr) as i64;
                if eb == 1 || eb == 2 || eb == 4 || eb == 8 {
                    let (base, sc, off) = if is_ptr_iv {
                        let (ok, d) = cf_ptr_addr(b, t.a, iv, t.c as i32);
                        (ast::pick(ok, j_init, VNONE), ptr_step, d)
                    } else {
                        self.cf_addr(b, t.a, iv, t.c as i32)
                    };
                    if base != VNONE && sc == eb {
                        ld_i[n_ld] = i;
                        ld_base[n_ld] = base;
                        ld_off[n_ld] = off;
                        ld_eb[n_ld] = eb;
                        ld_ty[n_ld] = t.ty;
                        n_ld += 1;
                    }
                }
            }
        }
        if n_ld == 0 {
            return false;
        }
        let mut fwd_ld: [u32; 8] = [0; 8];
        let mut fwd_base: [Value; 8] = [VNONE; 8];
        let mut fwd_off: [i64; 8] = [0; 8];
        let mut fwd_eb: [i64; 8] = [0; 8];
        let mut fwd_ty: [u8; 8] = [0; 8];
        let mut fwd_aux: [u16; 8] = [0; 8];
        let mut fwd_carry: [Value; 8] = [VNONE; 8];
        let mut n_fwd: usize = 0;

        for li in 0..n_ld {
            if n_fwd >= 8 {
                break;
            }
            let linst = ld_i[li];
            let base = ld_base[li];
            let off = ld_off[li];
            let eb = ld_eb[li];
            let ty = ld_ty[li];
            let mut carry = VNONE;
            for si in 0..n_st {
                if st_base[si] != base || st_ty[si] != ty || st_eb[si] != eb || st_off[si] != off + eb {
                    continue;
                }
                let mut safe = true;
                for sj in 0..n_st {
                    if sj == si {
                        continue;
                    }
                    if !self.cf_disjoint(
                        b,
                        inner,
                        dpre,
                        dpost,
                        cl,
                        linst,
                        st_i[sj],
                        base,
                        st_base[sj],
                        off,
                        st_off[sj],
                        eb,
                        st_eb[sj],
                    ) || !self.cf_disjoint(
                        b,
                        inner,
                        dpre,
                        dpost,
                        cl,
                        st_i[si],
                        st_i[sj],
                        base,
                        st_base[sj],
                        off + eb,
                        st_off[sj],
                        eb,
                        st_eb[sj],
                    ) {
                        safe = false;
                        break;
                    }
                }
                if safe {
                    carry = st_val[si];
                    break;
                }
            }
            if carry == VNONE {
                for lj in 0..n_ld {
                    if lj == li || ld_base[lj] != base || ld_ty[lj] != ty || ld_eb[lj] != eb || ld_off[lj] != off + eb {
                        continue;
                    }
                    let mut already = false;
                    for fi in 0..n_fwd {
                        if fwd_ld[fi] == ld_i[lj] {
                            already = true;
                            break;
                        }
                    }
                    if already {
                        continue;
                    }
                    let mut safe = true;
                    for si in 0..n_st {
                        if !self.cf_disjoint(
                            b,
                            inner,
                            dpre,
                            dpost,
                            cl,
                            linst,
                            st_i[si],
                            base,
                            st_base[si],
                            off,
                            st_off[si],
                            eb,
                            st_eb[si],
                        ) || !self.cf_disjoint(
                            b,
                            inner,
                            dpre,
                            dpost,
                            cl,
                            ld_i[lj],
                            st_i[si],
                            base,
                            st_base[si],
                            off + eb,
                            st_off[si],
                            eb,
                            st_eb[si],
                        ) {
                            safe = false;
                            break;
                        }
                    }
                    if safe {
                        carry = ld_i[lj];
                        break;
                    }
                }
            }
            if carry != VNONE {
                fwd_ld[n_fwd] = linst;
                fwd_base[n_fwd] = base;
                fwd_off[n_fwd] = off;
                fwd_eb[n_fwd] = eb;
                fwd_ty[n_fwd] = ty;
                fwd_aux[n_fwd] = b.insts[linst as usize].aux & ~MEM_VOLATILE;
                fwd_carry[n_fwd] = carry;
                n_fwd += 1;
            }
        }
        if n_fwd == 0 {
            return false;
        }
        let pb = b.blocks[p as usize];
        let p_term = pb.start + pb.len - 1;
        let p2 = b.blocks.len() as u32;
        let p2_start = b.insts.len() as u32;
        let mut preloads: [Value; 8] = [VNONE; 8];
        for fi in 0..n_fwd {
            let base = fwd_base[fi];
            let eb = fwd_eb[fi];
            let off = fwd_off[fi];
            let ty = fwd_ty[fi];
            let aux = fwd_aux[fi];
            if is_ptr_iv {
                if off >= -2147483648 && off <= 2147483647 {
                    preloads[fi] = b.push_at(
                        Inst { op: O_LOAD, ty: ty, aux: aux, a: j_init, b: VNONE, c: (off as i32) as u32 },
                        p_term,
                    );
                    continue;
                }
            }
            if is_const(b, j_init) {
                let d = raw_const(b, j_init) as i64 * eb + off;
                if d >= -2147483648 && d <= 2147483647 {
                    preloads[fi] = b.push_at(
                        Inst { op: O_LOAD, ty: ty, aux: aux, a: base, b: VNONE, c: (d as i32) as u32 },
                        p_term,
                    );
                    continue;
                }
            }
            let addr = b.push_at(
                Inst { op: O_PTRADD, ty: T_PTR, aux: eb as u16, a: base, b: j_init, c: (off as i32) as u32 },
                p_term,
            );
            preloads[fi] = b.push_at(Inst { op: O_LOAD, ty: ty, aux: aux, a: addr, b: VNONE, c: 0 }, p_term);
        }
        // Emit preheader preloads, extend header block parameters, and rewrite forwarded load uses to the new phis.
        let old_ps = hb.param_start;
        let old_np = hb.param_len as u32;
        self.args.truncate(0);
        for q in 0..old_np {
            self.args.push(b.edge_arg(entry_ed, q));
        }
        for fi in 0..n_fwd {
            self.args.push(preloads[fi]);
        }
        let e_p2_h = b.edge(h, &self.args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p2_h, b: VNONE, c: VNONE }, p_term);
        b.blocks.push(
            Block {
                start: p2_start,
                len: b.insts.len() as u32 - p2_start,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: pb.flags,
            },
        );
        push_count(b, p);
        self.inl.push(false);
        while self.owner.len() < b.insts.len() {
            self.owner.push(p2);
        }
        let e_p_p2 = b.edge(p2, []);
        b.insts[p_term as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p_p2, b: VNONE, c: VNONE };

        let new_ps = b.params.len() as u32;
        for q in 0..old_np {
            let pt = b.params[(old_ps + q) as usize];
            b.params.push(pt);
            self.powner.push(h);
        }
        for fi in 0..n_fwd {
            b.params.push(fwd_ty[fi]);
            self.powner.push(h);
        }
        b.blocks.index_mut(h as usize).param_start = new_ps;
        b.blocks.index_mut(h as usize).param_len = (old_np + n_fwd as u32) as u16;

        let remap_v = |v: Value| {
            if v == VNONE {
                return v;
            }
            if (v & VPARAM) != 0 && (v & VFLAG) == 0 {
                let p0 = v & ~VPARAM;
                if p0 >= old_ps && p0 < old_ps + old_np {
                    return VPARAM | new_ps + (p0 - old_ps);
                }
            } else if (v & VFLAG) == 0 {
                for fi in 0..n_fwd {
                    if v == fwd_ld[fi] {
                        return VPARAM | new_ps + old_np + fi as u32;
                    }
                }
            }
            return v;
        };

        self.args.truncate(0);
        for q in 0..old_np {
            self.args.push(remap_v(b.edge_arg(back_ed, q)));
        }
        for fi in 0..n_fwd {
            self.args.push(remap_v(fwd_carry[fi]));
        }
        let new_back = b.edge(h, &self.args);
        let u_term = b.blocks[u as usize].start + b.blocks[u as usize].len - 1;
        if u == h {
            if back_is_b {
                b.insts.index_mut(u_term as usize).b = new_back;
            } else {
                b.insts.index_mut(u_term as usize).c = new_back;
            }
        } else {
            b.insts.index_mut(u_term as usize).a = new_back;
        }

        for k in 0..p2 {
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let mut t = b.insts[i as usize];
                let f = op_form(t.op);
                if lv::operand_a(f) {
                    t.a = remap_v(t.a);
                }
                if lv::operand_b(f) {
                    t.b = remap_v(t.b);
                }
                if lv::operand_c(f) {
                    t.c = remap_v(t.c);
                }
                if f == F_CALL || f == F_CALLIND {
                    let mut ch = false;
                    for q in 0..t.aux as u32 {
                        let a = b.pool[(t.c + q) as usize];
                        if remap_v(a) != a {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for q in 0..t.aux as u32 {
                            let a = remap_v(b.pool[(t.c + q) as usize]);
                            b.pool.push(a);
                        }
                        t.c = at;
                    }
                } else if f == F_VOP || f == F_ASM {
                    let mut ch = false;
                    for q in 0..t.b {
                        let a = b.pool[(t.a + q) as usize];
                        if remap_v(a) != a {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for q in 0..t.b {
                            let a = remap_v(b.pool[(t.a + q) as usize]);
                            b.pool.push(a);
                        }
                        t.a = at;
                    }
                }
                if f == F_JMP && !(k == u && i == u_term) {
                    let e0 = t.a;
                    let mut ch = false;
                    for q in 0..b.edge_nargs(e0) {
                        if remap_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        self.args.truncate(0);
                        for q in 0..b.edge_nargs(e0) {
                            self.args.push(remap_v(b.edge_arg(e0, q)));
                        }
                        t.a = b.edge(b.edge_target(e0), &self.args);
                    }
                } else if f == F_BR {
                    for side in 0..2u32 {
                        if k == u && i == u_term && u == h && side == 0 == back_is_b {
                            continue;
                        }
                        let e0 = ast::pick(side == 0, t.b, t.c);
                        let mut ch = false;
                        for q in 0..b.edge_nargs(e0) {
                            if remap_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                                ch = true;
                                break;
                            }
                        }
                        if ch {
                            self.args.truncate(0);
                            for q in 0..b.edge_nargs(e0) {
                                self.args.push(remap_v(b.edge_arg(e0, q)));
                            }
                            let ne = b.edge(b.edge_target(e0), &self.args);
                            if side == 0 {
                                t.b = ne;
                            } else {
                                t.c = ne;
                            }
                        }
                    }
                } else if f == F_SWITCH {
                    let mut ch = false;
                    for s in 0..t.aux as u32 + 1 {
                        let e0 = b.pool[(t.c + s) as usize];
                        for q in 0..b.edge_nargs(e0) {
                            if remap_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                                ch = true;
                                break;
                            }
                        }
                        if ch {
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for _ in 0..t.aux as u32 + 1 {
                            b.pool.push(0);
                        }
                        for s in 0..t.aux as u32 + 1 {
                            let e0 = b.pool[(t.c + s) as usize];
                            self.args.truncate(0);
                            for q in 0..b.edge_nargs(e0) {
                                self.args.push(remap_v(b.edge_arg(e0, q)));
                            }
                            b.pool[(at + s) as usize] = b.edge(b.edge_target(e0), &self.args);
                        }
                        t.c = at;
                    }
                }
                b.insts[i as usize] = t;
            }
        }
        for s in 0..b.scopes.len() {
            let r = b.scopes[s].root;
            let nr = remap_v(r);
            if nr != r {
                b.scopes.index_mut(s).root = nr;
            }
        }
        for fi in 0..n_fwd {
            b.insts[fwd_ld[fi] as usize] = iconst_of(fwd_ty[fi], 0);
        }
        return true;
    }

    fn top_guaranteed_body(self: &Self, b: &Body, h: u32, entry_ed: u32) u32 {
        let hb = b.blocks[h as usize];
        if hb.len == 0 || hb.param_len == 0 {
            return NONE;
        }
        for i in hb.start..hb.start + hb.len - 1 {
            if !cf_pure(b, b.insts[i as usize]) {
                return NONE;
            }
        }
        let th = term(b, h);
        if th.op != O_BR || th.a == VNONE || (th.a & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        let cmp = b.insts[th.a as usize];
        if cmp.op != O_ICMP || !is_const(b, cmp.b) || (cmp.a & VPARAM) == 0 || (cmp.a & VFLAG) != 0 {
            return NONE;
        }
        let p0 = cmp.a & ~VPARAM;
        if p0 < hb.param_start || p0 >= hb.param_start + hb.param_len as u32 {
            return NONE;
        }
        let q = p0 - hb.param_start;
        if q >= b.edge_nargs(entry_ed) {
            return NONE;
        }
        let ji = b.edge_arg(entry_ed, q);
        if !is_const(b, ji) {
            return NONE;
        }
        let ty = b.params[p0 as usize];
        if ty != T_I32 && ty != T_I64 {
            return NONE;
        }
        let bits = type_bits(ty, 8);
        let mask = mask_of(bits);
        let j0 = raw_const(b, ji) & mask;
        let bn = raw_const(b, cmp.b) & mask;
        let mut taken_known: u8 = 0;
        if cmp.aux == C_ULT {
            if j0 < bn {
                taken_known = 1;
            }
        } else if cmp.aux == C_ULE {
            if j0 <= bn {
                taken_known = 1;
            }
        } else if cmp.aux == C_NE {
            if j0 != bn {
                taken_known = 1;
            }
        } else if cmp.aux == C_UGE {
            if j0 < bn {
                taken_known = 2;
            }
        } else if cmp.aux == C_EQ {
            if j0 != bn {
                taken_known = 2;
            }
        } else if cmp.aux == C_SLT || cmp.aux == C_SGE {
            let slt = if bits == 32 {
                j0 as i32 < bn as i32
            } else {
                j0 as i64 < bn as i64
            };
            if slt {
                taken_known = ast::pick(cmp.aux == C_SLT, 1u8, 2u8);
            }
        }
        if taken_known == 0 {
            return NONE;
        }
        let stay_ed = ast::pick(taken_known == 1, th.b, th.c);
        if b.edge_nargs(stay_ed) != 0 {
            return NONE;
        }
        let body = b.edge_target(stay_ed);
        if body == h || b.blocks[body as usize].param_len != 0 {
            return NONE;
        }
        let mut preds: u32 = 0;
        let mut edges = Vector::<u32>::new();
        for k in 0..b.blocks.len() {
            let tk = term(b, k as u32);
            if !is_terminator(tk.op) {
                continue;
            }
            edges.truncate(0);
            b.succ_edges(tk, &mut edges);
            for ei in 0..edges.len() {
                if b.edge_target(edges[ei]) == body {
                    preds += 1;
                }
            }
        }
        return ast::pick(preds == 1, body, NONE);
    }

    pub(module) fn hoist_header_traps(
        self: &mut Self,
        b: &mut Body,
        preh: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        let mut any = false;
        let nb = b.blocks.len();
        for _ in 0..8u32 {
            let mut step = false;
            for h in 0..nb {
                let p = preh[h];
                if p == NONE || p as usize >= nb {
                    continue;
                }
                let tp = term(b, p);
                if tp.op != O_JMP || b.edge_target(tp.a) != h as u32 {
                    continue;
                }
                let mut cand_b = h as u32;
                let mut hoisted_h = false;
                for attempt in 0..2u32 {
                    if attempt == 1 {
                        cand_b = self.top_guaranteed_body(b, h as u32, tp.a);
                        if cand_b == NONE {
                            break;
                        }
                    }
                    let cb = b.blocks[cand_b as usize];
                    if cb.len == 0 {
                        continue;
                    }
                    let th = term(b, cand_b);
                    if th.op != O_BR || th.a == VNONE || (th.a & VFLAG) != 0 || is_const(b, th.a) {
                        continue;
                    }
                    let db = if (th.a & VPARAM) != 0 {
                        let pi = (th.a & ~VPARAM) as usize;
                        if pi < pblk.len() {
                            pblk[pi]
                        } else {
                            NONE
                        }
                    } else if th.a as usize < iblk.len() {
                        iblk[th.a as usize]
                    } else {
                        NONE
                    };
                    if db == NONE || db as usize >= dpre.len() || p as usize >= dpre.len() || !(dpre[db as usize] <= dpre[p as usize] && dpost[p as usize] <= dpost[db as usize]) {
                        continue;
                    }
                    let mut pure_blk = true;
                    for i in cb.start..cb.start + cb.len - 1 {
                        if !cf_pure(b, b.insts[i as usize]) {
                            pure_blk = false;
                            break;
                        }
                    }
                    if !pure_blk {
                        continue;
                    }
                    let mut trap_side: u32 = 2;
                    for side in 0..2u32 {
                        let ed = ast::pick(side == 0, th.b, th.c);
                        let ok_ed = ast::pick(side == 0, th.c, th.b);
                        if b.edge_nargs(ed) != 0 {
                            continue;
                        }
                        let tb = b.edge_target(ed);
                        let ok_t = b.edge_target(ok_ed);
                        if tb == h as u32 || tb == cand_b || ok_t == h as u32 || ok_t == cand_b {
                            continue;
                        }
                        let tbk = b.blocks[tb as usize];
                        if tbk.param_len == 0 && tbk.len == 1 {
                            let top = b.insts[tbk.start as usize].op;
                            if top == O_PANIC || top == O_UNREACHABLE {
                                trap_side = side;
                                break;
                            }
                        }
                    }
                    if trap_side == 2 {
                        continue;
                    }
                    let trap_ed = ast::pick(trap_side == 0, th.b, th.c);
                    let ok_ed = ast::pick(trap_side == 0, th.c, th.b);
                    let entry_ed = tp.a;
                    let pb = b.blocks[p as usize];
                    b.insts[(pb.start + pb.len - 1) as usize] = Inst {
                        op: O_BR,
                        ty: T_NONE,
                        aux: 0,
                        a: th.a,
                        b: ast::pick(trap_side == 0, trap_ed, entry_ed),
                        c: ast::pick(trap_side == 0, entry_ed, trap_ed),
                    };
                    b.insts[(cb.start + cb.len - 1) as usize] = Inst {
                        op: O_JMP,
                        ty: T_NONE,
                        aux: 0,
                        a: ok_ed,
                        b: 0,
                        c: 0,
                    };
                    hoisted_h = true;
                    break;
                }
                if hoisted_h {
                    step = true;
                    any = true;
                }
            }
            if !step {
                break;
            }
        }
        return any;
    }

    fn linear_trap_loop(self: &mut Self, b: &Body, h: u32, p: u32, u: u32) (bool, bool, u32, u32, bool, u32) {
        return self.linear_trap_chain(b, h, p, u, true);
    }

    pub(module) const fn header_in_two(b: &Body, h: u32) bool {
        let mut in_cnt: u32 = 0;
        for k in 0..b.blocks.len() {
            let tk = term(b, k as u32);
            if tk.op == O_JMP {
                if b.edge_target(tk.a) == h {
                    in_cnt += 1;
                }
            } else if tk.op == O_BR {
                if b.edge_target(tk.b) == h {
                    in_cnt += 1;
                }
                if b.edge_target(tk.c) == h {
                    in_cnt += 1;
                }
            } else if tk.op == O_SWITCH {
                for q in 0..=tk.aux as u32 {
                    if b.edge_target(b.switch_edge(tk, q)) == h {
                        in_cnt += 1;
                    }
                }
            }
            if in_cnt > 2 {
                return false;
            }
        }
        return in_cnt == 2;
    }

    pub(module) fn linear_trap_chain(self: &mut Self, b: &Body, h: u32, p: u32, u: u32, need_guar: bool) (
        bool,
        bool,
        u32,
        u32,
        bool,
        u32
    ) {
        if p == NONE || self.lblocks.len() == 0 || self.lblocks.len() > 16 {
            return (false, false, 0, 0, false, 0);
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return (false, false, 0, 0, false, 0);
        }
        return self.linear_trap_chain_slow(b, h, tp.a, u, need_guar);
    }

    @noinline
    fn linear_trap_chain_slow(self: &mut Self, b: &Body, h: u32, entry_ed: u32, u: u32, need_guar: bool) (
        bool,
        bool,
        u32,
        u32,
        bool,
        u32
    ) {
        let tu = term(b, u);
        if tu.op == O_JMP && b.edge_target(tu.a) == h && u != h {
            let th = term(b, h);
            let body = if need_guar {
                self.top_guaranteed_body(b, h, entry_ed)
            } else if th.op == O_BR && th.a != VNONE {
                let tb = b.edge_target(th.b);
                let tc = b.edge_target(th.c);
                if self.inl[tb as usize] && tb != h && b.edge_nargs(th.b) == 0 && !self.inl[tc as usize] {
                    tb
                } else if self.inl[tc as usize] && tc != h && b.edge_nargs(th.c) == 0 && !self.inl[tb as usize] {
                    tc
                } else {
                    NONE
                }
            } else {
                NONE
            };
            if body == NONE || !self.inl[body as usize] {
                return (false, false, 0, 0, false, 0);
            }
            let stay_is_b = b.edge_target(th.b) == body;
            let exit_ed = ast::pick(stay_is_b, th.c, th.b);
            let ex_t = b.edge_target(exit_ed);
            if self.inl[ex_t as usize] || self.cold_trap_ok(b, ex_t) {
                return (false, false, 0, 0, false, 0);
            }
            self.uchain.truncate(0);
            self.uchain.push(h);
            let mut cur = body;
            for _ in 1..self.lblocks.len() {
                if !self.inl[cur as usize] || b.blocks[cur as usize].param_len != 0 || self.uchain.contains(&cur) {
                    return (false, false, 0, 0, false, 0);
                }
                self.uchain.push(cur);
                if cur == u {
                    break;
                }
                let tc = term(b, cur);
                if tc.op == O_JMP {
                    let nxt = b.edge_target(tc.a);
                    if b.edge_nargs(tc.a) != 0 || !self.inl[nxt as usize] || nxt == h {
                        return (false, false, 0, 0, false, 0);
                    }
                    cur = nxt;
                } else if tc.op == O_BR && tc.a != VNONE {
                    let tb = b.edge_target(tc.b);
                    let tc2 = b.edge_target(tc.c);
                    if self.inl[tb as usize] && tb != h && b.edge_nargs(tc.b) == 0 && self.cold_trap_ok(b, tc2) {
                        cur = tb;
                    } else if self.inl[tc2 as usize] && tc2 != h && b.edge_nargs(tc.c) == 0 && self.cold_trap_ok(b, tb) {
                        cur = tc2;
                    } else {
                        return (false, false, 0, 0, false, 0);
                    }
                } else {
                    return (false, false, 0, 0, false, 0);
                }
            }
            if self.uchain.len() != self.lblocks.len() || self.uchain[self.uchain.len() - 1] != u || !LoopOpt::header_in_two(
                b,
                h,
            ) {
                return (false, false, 0, 0, false, 0);
            }
            return (true, true, entry_ed, tu.a, stay_is_b, exit_ed);
        }
        self.uchain.truncate(0);
        let mut cur = h;
        let mut back_ed: u32 = 0;
        let mut back_is_b = false;
        let mut exit_ed: u32 = 0;
        for _ in 0..self.lblocks.len() {
            if !self.inl[cur as usize] || cur != h && b.blocks[cur as usize].param_len != 0 || self.uchain.contains(
                &cur,
            ) {
                return (false, false, 0, 0, false, 0);
            }
            self.uchain.push(cur);
            let tc = term(b, cur);
            if cur == u {
                if tc.op != O_BR || tc.a == VNONE {
                    return (false, false, 0, 0, false, 0);
                }
                let tb = b.edge_target(tc.b);
                let tc2 = b.edge_target(tc.c);
                if tb == h && !self.inl[tc2 as usize] && !self.cold_trap_ok(b, tc2) {
                    back_ed = tc.b;
                    back_is_b = true;
                    exit_ed = tc.c;
                    break;
                }
                if tc2 == h && !self.inl[tb as usize] && !self.cold_trap_ok(b, tb) {
                    back_ed = tc.c;
                    back_is_b = false;
                    exit_ed = tc.b;
                    break;
                }
                return (false, false, 0, 0, false, 0);
            }
            if tc.op == O_JMP {
                let nxt = b.edge_target(tc.a);
                if b.edge_nargs(tc.a) != 0 || !self.inl[nxt as usize] || nxt == h {
                    return (false, false, 0, 0, false, 0);
                }
                cur = nxt;
            } else if tc.op == O_BR && tc.a != VNONE {
                let tb = b.edge_target(tc.b);
                let tc2 = b.edge_target(tc.c);
                if self.inl[tb as usize] && tb != h && b.edge_nargs(tc.b) == 0 && self.cold_trap_ok(b, tc2) {
                    cur = tb;
                } else if self.inl[tc2 as usize] && tc2 != h && b.edge_nargs(tc.c) == 0 && self.cold_trap_ok(b, tb) {
                    cur = tc2;
                } else {
                    return (false, false, 0, 0, false, 0);
                }
            } else {
                return (false, false, 0, 0, false, 0);
            }
        }
        if self.uchain.len() != self.lblocks.len() || self.uchain[self.uchain.len() - 1] != u || !LoopOpt::header_in_two(
            b,
            h,
        ) {
            return (false, false, 0, 0, false, 0);
        }
        return (true, false, entry_ed, back_ed, back_is_b, exit_ed);
    }

    fn remap_body_vals(
        self: &mut Self,
        b: &mut Body,
        end_blk: u32,
        skip_k: u32,
        skip_i: u32,
        old_ps: u32,
        old_np: u32,
        new_ps: u32,
        rep_from: []Value,
        rep_to: []Value,
    ) {
        let remap_v = |v: Value| {
            if v == VNONE {
                return v;
            }
            if (v & VPARAM) != 0 && (v & VFLAG) == 0 {
                let p0 = v & ~VPARAM;
                if p0 >= old_ps && p0 < old_ps + old_np {
                    return VPARAM | new_ps + (p0 - old_ps);
                }
            } else if (v & VFLAG) == 0 {
                for r in 0..rep_from.len() {
                    if v == rep_from[r] {
                        return rep_to[r];
                    }
                }
            }
            return v;
        };
        self.remap_body_insts(b, end_blk, skip_k, skip_i, true, remap_v);
    }

    fn remap_body_insts<F: fn(Value) Value>(
        self: &mut Self,
        b: &mut Body,
        end_blk: u32,
        skip_k: u32,
        skip_i: u32,
        do_scopes: bool,
        remap_v: F,
    ) {
        for k in 0..end_blk {
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let mut t = b.insts[i as usize];
                let f = op_form(t.op);
                if lv::operand_a(f) {
                    t.a = remap_v(t.a);
                }
                if lv::operand_b(f) {
                    t.b = remap_v(t.b);
                }
                if lv::operand_c(f) {
                    t.c = remap_v(t.c);
                }
                if f == F_CALL || f == F_CALLIND {
                    let mut ch = false;
                    for q in 0..t.aux as u32 {
                        let a = b.pool[(t.c + q) as usize];
                        if remap_v(a) != a {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for q in 0..t.aux as u32 {
                            let a = remap_v(b.pool[(t.c + q) as usize]);
                            b.pool.push(a);
                        }
                        t.c = at;
                    }
                } else if f == F_VOP || f == F_ASM {
                    let mut ch = false;
                    for q in 0..t.b {
                        let a = b.pool[(t.a + q) as usize];
                        if remap_v(a) != a {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for q in 0..t.b {
                            let a = remap_v(b.pool[(t.a + q) as usize]);
                            b.pool.push(a);
                        }
                        t.a = at;
                    }
                }
                if f == F_JMP && !(k == skip_k && i == skip_i) {
                    let e0 = t.a;
                    let mut ch = false;
                    for q in 0..b.edge_nargs(e0) {
                        if remap_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        self.args.truncate(0);
                        for q in 0..b.edge_nargs(e0) {
                            self.args.push(remap_v(b.edge_arg(e0, q)));
                        }
                        t.a = b.edge(b.edge_target(e0), &self.args);
                    }
                } else if f == F_BR && !(k == skip_k && i == skip_i) {
                    for side in 0..2u32 {
                        let e0 = ast::pick(side == 0, t.b, t.c);
                        let mut ch = false;
                        for q in 0..b.edge_nargs(e0) {
                            if remap_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                                ch = true;
                                break;
                            }
                        }
                        if ch {
                            self.args.truncate(0);
                            for q in 0..b.edge_nargs(e0) {
                                self.args.push(remap_v(b.edge_arg(e0, q)));
                            }
                            let ne = b.edge(b.edge_target(e0), &self.args);
                            if side == 0 {
                                t.b = ne;
                            } else {
                                t.c = ne;
                            }
                        }
                    }
                } else if f == F_SWITCH {
                    let mut ch = false;
                    for s in 0..t.aux as u32 + 1 {
                        let e0 = b.pool[(t.c + s) as usize];
                        for q in 0..b.edge_nargs(e0) {
                            if remap_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                                ch = true;
                                break;
                            }
                        }
                        if ch {
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for _ in 0..t.aux as u32 + 1 {
                            b.pool.push(0);
                        }
                        for s in 0..t.aux as u32 + 1 {
                            let e0 = b.pool[(t.c + s) as usize];
                            self.args.truncate(0);
                            for q in 0..b.edge_nargs(e0) {
                                self.args.push(remap_v(b.edge_arg(e0, q)));
                            }
                            b.pool[(at + s) as usize] = b.edge(b.edge_target(e0), &self.args);
                        }
                        t.c = at;
                    }
                }
                b.insts[i as usize] = t;
            }
        }
        if do_scopes {
            for s in 0..b.scopes.len() {
                let r = b.scopes[s].root;
                let nr = remap_v(r);
                if nr != r {
                    b.scopes.index_mut(s).root = nr;
                }
            }
        }
    }

    // Checks whether a non-escaping stack slot element `slot[oh_iv]` indexed by outer loop `oh` was
    // uniformly initialized by a dominating `O_MEMSET` with no prior outer-loop writes to `slot[oh_iv]`,
    // returning `(true, fill_val)` so `promote_local_slot` can skip the preheader load.
    fn outer_memset_val(
        self: &mut Self,
        b: &Body,
        ptr: u32,
        oh: u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        p: u32,
        cand_slot: u32,
        cand_addr: Value,
        cand_off: u32,
        cand_ty: u8,
    ) (bool, u64) {
        if oh == NONE || oh as usize >= preh.len() || !is_int(cand_ty) || cand_ty == T_I128 {
            return (false, 0);
        }
        let op = preh[oh as usize];
        if op == NONE || (cand_addr & (VPARAM | VFLAG)) != 0 || cand_addr == VNONE {
            return (false, 0);
        }
        let eb = type_bytes(cand_ty, ptr);
        if eb != 1 && eb != 2 && eb != 4 && eb != 8 {
            return (false, 0);
        }
        let pa = b.insts[cand_addr as usize];
        if pa.op != O_PTRADD || pa.c != 0 || scale_of(pa) != eb || unwrap_zero_ptradd(b, pa.a) == VNONE {
            return (false, 0);
        }
        let base_a = unwrap_zero_ptradd(b, pa.a);
        if (base_a & (VPARAM | VFLAG)) != 0 || b.insts[base_a as usize].op != O_SLOTADDR || b.insts[base_a as usize].a != cand_slot {
            return (false, 0);
        }
        let mut idx_v = pa.b;
        if idx_v == VNONE {
            return (false, 0);
        }
        if (idx_v & (VPARAM | VFLAG)) == 0 {
            let it = b.insts[idx_v as usize];
            if it.op == O_ZEXT || it.op == O_SEXT {
                idx_v = it.a;
            }
        }
        let ohb = b.blocks[oh as usize];
        let iv_q = param_in_block(ohb, idx_v);
        if iv_q == NONE {
            return (false, 0);
        }
        let ob_r = lb_at[oh as usize];
        let ob_s = (ob_r >> 32) as usize;
        let ob_e = (ob_r as u32) as usize;
        if ob_s >= ob_e || ob_e > lbs.len() {
            return (false, 0);
        }
        let ob_blks = lbs[ob_s..ob_e];
        if !ob_blks.contains(&p) {
            return (false, 0);
        }
        let mut entry_ed = NONE;
        self.edges.truncate(0);
        b.succ_edges(term(b, op), &mut self.edges);
        for ei in 0..self.edges.len() {
            if b.edge_target(self.edges[ei]) == oh {
                if entry_ed != NONE {
                    return (false, 0);
                }
                entry_ed = self.edges[ei];
            }
        }
        if entry_ed == NONE {
            return (false, 0);
        }
        let mut back_ed = NONE;
        let mut back_blk = NONE;
        for bi in 0..ob_blks.len() {
            let k = ob_blks[bi];
            self.edges.truncate(0);
            b.succ_edges(term(b, k), &mut self.edges);
            for ei in 0..self.edges.len() {
                if b.edge_target(self.edges[ei]) == oh {
                    if back_ed != NONE {
                        return (false, 0);
                    }
                    back_ed = self.edges[ei];
                    back_blk = k;
                }
            }
        }
        if back_ed == NONE {
            return (false, 0);
        }
        let iv_init = b.edge_arg(entry_ed, iv_q);
        let iv_next = b.edge_arg(back_ed, iv_q);
        let iv_ty = b.params[(ohb.param_start + iv_q) as usize];
        if !is_const(b, iv_init) || iv_next == VNONE || (iv_next & (VPARAM | VFLAG)) != 0 || iv_ty != T_I32 && iv_ty != T_I64 {
            return (false, 0);
        }
        let i0 = raw_const(b, iv_init);
        let max_v = mask_of(type_bits(iv_ty, 8));
        if i0 >= max_v {
            return (false, 0);
        }
        let nt = b.insts[iv_next as usize];
        let is_inc = (nt.op == O_ADD || nt.op == O_ADDO) && (nt.a == idx_v && is_const(b, nt.b) && raw_const(b, nt.b) == 1 || nt.b == idx_v && is_const(
            b,
            nt.a,
        ) && raw_const(b, nt.a) == 1);
        if !is_inc {
            return (false, 0);
        }
        let mut bounded = false;
        for pass in 0..2u32 {
            let tb = ast::pick(pass == 0, oh, back_blk);
            let tt = term(b, tb);
            if tt.op != O_BR || tt.a == VNONE || (tt.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let ct = b.insts[tt.a as usize];
            if ct.op != O_ICMP {
                continue;
            }
            let t_in = ob_blks.contains(&b.edge_target(tt.b));
            let f_in = ob_blks.contains(&b.edge_target(tt.c));
            if t_in == f_in {
                continue;
            }
            let cc = if t_in {
                ct.aux
            } else {
                opposite(ct.aux)
            };
            let lhs = ast::pick(pass == 0, idx_v, iv_next);
            let ok_lt = ct.a == lhs && cc == C_ULT && ct.b != VNONE && (ct.b & (VPARAM | VFLAG)) == 0 && !ob_blks.contains(
                &self.owner[ct.b as usize],
            ) || ct.b == lhs && cc == C_UGT && ct.a != VNONE && (ct.a & (VPARAM | VFLAG)) == 0 && !ob_blks.contains(
                &self.owner[ct.a as usize],
            );
            let ok_ne = cc == C_NE && (ct.a == lhs && is_const(b, ct.b) && raw_const(b, ct.b) > i0 || ct.b == lhs && is_const(
                b,
                ct.a,
            ) && raw_const(b, ct.a) > i0);
            if ok_lt || ok_ne {
                bounded = true;
                break;
            }
        }
        if !bounded {
            return (false, 0);
        }
        for bi in 0..ob_blks.len() {
            let bk = b.blocks[ob_blks[bi] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_STORE && slot_of_addr(b, t.a) == cand_slot {
                    if t.a != cand_addr || t.c != cand_off {
                        return (false, 0);
                    }
                } else if (t.op == O_MEMSET || t.op == O_MEMCPY) && slot_of_addr(b, t.a) == cand_slot {
                    return (false, 0);
                }
            }
        }
        let nb = b.blocks.len();
        let mut vis = Vector::<bool>::new();
        fill(&mut vis, nb, false);
        let mut q = Vector::<u32>::new();
        vis[p as usize] = true;
        q.push(p);
        let mut qi: usize = 0;
        while qi < q.len() {
            let cur = q[qi];
            qi += 1;
            let cb = b.blocks[cur as usize];
            for i in cb.start..cb.start + cb.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_STORE && slot_of_addr(b, t.a) == cand_slot {
                    return (false, 0);
                }
            }
            if cur == oh {
                continue;
            }
            for bi in 0..ob_blks.len() {
                let pk = ob_blks[bi];
                if vis[pk as usize] {
                    continue;
                }
                self.edges.truncate(0);
                b.succ_edges(term(b, pk), &mut self.edges);
                for ei in 0..self.edges.len() {
                    if b.edge_target(self.edges[ei]) == cur {
                        vis[pk as usize] = true;
                        q.push(pk);
                        break;
                    }
                }
            }
        }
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
        let slot_sz = b.slots[cand_slot as usize].size as u64;
        let mut cur_blk = op;
        for _ in 0..12 {
            let cb = b.blocks[cur_blk as usize];
            let mut idx = cb.start + cb.len - 1;
            while idx > cb.start {
                idx -= 1;
                let t = b.insts[idx as usize];
                if t.op == O_MEMSET && slot_of_addr(b, t.a) == cand_slot {
                    let mb = unwrap_zero_ptradd(b, t.a);
                    if (mb & (VPARAM | VFLAG)) == 0 && mb != VNONE && b.insts[mb as usize].op == O_SLOTADDR && b.insts[mb as usize].a == cand_slot && is_const(
                        b,
                        t.b,
                    ) && is_const(b, t.c) && raw_const(b, t.c) >= slot_sz {
                        let fb = raw_const(b, t.b) & 0xFF;
                        let mut val: u64 = 0;
                        for bi in 0..eb {
                            val |= fb << (bi * 8) as u64;
                        }
                        return (true, val);
                    }
                    return (false, 0);
                }
                if (t.op == O_STORE || t.op == O_MEMCPY) && slot_of_addr(b, t.a) == cand_slot {
                    return (false, 0);
                }
            }
            let mut pred = NONE;
            let mut npreds: u32 = 0;
            for k in 0..nb as u32 {
                if !reach[k as usize] {
                    continue;
                }
                self.edges.truncate(0);
                b.succ_edges(term(b, k), &mut self.edges);
                for ei in 0..self.edges.len() {
                    if b.edge_target(self.edges[ei]) == cur_blk {
                        pred = k;
                        npreds += 1;
                        break;
                    }
                }
            }
            if npreds != 1 || pred == cur_blk {
                break;
            }
            cur_blk = pred;
        }
        return (false, 0);
    }

    // Scalar-promotes a loop-invariant, non-escaping stack slot address stored inside a linear loop
    // into a header block parameter: loads (or folds from `outer_memset_val`) before the loop, replaces
    // in-loop loads/stores with SSA values, and sinks a single store to a dedicated exit block.
    pub(module) fn promote_local_slot(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        u: u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
    ) bool {
        let (ok, is_top, entry_ed, back_ed, back_is_b, exit_ed) = self.linear_trap_loop(b, h, p, u);
        if !ok {
            return false;
        }
        let mut cand_addr = VNONE;
        let mut cand_off: u32 = 0;
        let mut cand_ty: u8 = T_NONE;
        let mut cand_aux: u16 = 0;
        let mut cand_slot = NONE;
        for ci in 0..self.uchain.len() {
            let bk = b.blocks[self.uchain[ci] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_CALL || t.op == O_CALLIND || t.op == O_MEMCPY || t.op == O_MEMSET || t.op == O_ASM || t.op == O_SYS || t.op >= O_ALOAD && t.op <= O_FENCE || t.op >= O_VASTART && t.op <= O_VAEND || t.op == O_VOP && !vop_pure(
                    t,
                ) {
                    return false;
                }
                if cand_addr == VNONE && t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && !self.defined_in(t.a) {
                    let sty = b.type_of(t.b);
                    if !is_vec(sty) && sty != T_I128 && sty != T_NONE {
                        let sl = slot_of_addr(b, t.a);
                        if sl != NONE && slot_non_escaping(b, sl) {
                            cand_addr = t.a;
                            cand_off = t.c;
                            cand_ty = sty;
                            cand_aux = t.aux;
                            cand_slot = sl;
                        }
                    }
                }
            }
        }
        if cand_addr == VNONE {
            return false;
        }
        let mut n_stores: u32 = 0;
        let mut n_loads: u32 = 0;
        for ci in 0..self.uchain.len() {
            let bk = b.blocks[self.uchain[ci] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_LOAD || t.op == O_STORE {
                    let sl = slot_of_addr(b, t.a);
                    if sl != NONE && sl != cand_slot {
                        continue;
                    }
                    let ty = if t.op == O_LOAD {
                        t.ty
                    } else {
                        b.type_of(t.b)
                    };
                    if t.a != cand_addr || t.c != cand_off || ty != cand_ty || (t.aux & MEM_VOLATILE) != 0 {
                        return false;
                    }
                    if t.op == O_STORE {
                        n_stores += 1;
                    } else {
                        n_loads += 1;
                    }
                }
            }
        }
        if n_stores == 0 {
            return false;
        }
        let (have_fill, fill_val) = if h as usize < lparent.len() {
            self.outer_memset_val(
                b,
                ptr,
                lparent[h as usize],
                preh,
                lb_at,
                lbs,
                p,
                cand_slot,
                cand_addr,
                cand_off,
                cand_ty,
            )
        } else {
            (false, 0u64)
        };
        let hb = b.blocks[h as usize];
        let old_ps = hb.param_start;
        let old_np = hb.param_len as u32;
        let pb = b.blocks[p as usize];
        let p_term = pb.start + pb.len - 1;
        let p2 = b.blocks.len() as u32;
        let p2_start = b.insts.len() as u32;
        let init_v = if have_fill {
            b.push_at(iconst_of(cand_ty, fill_val), p_term)
        } else {
            b.push_at(Inst { op: O_LOAD, ty: cand_ty, aux: cand_aux, a: cand_addr, b: VNONE, c: cand_off }, p_term)
        };
        self.args.truncate(0);
        for q in 0..old_np {
            self.args.push(b.edge_arg(entry_ed, q));
        }
        self.args.push(init_v);
        let e_p2_h = b.edge(h, &self.args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p2_h, b: VNONE, c: VNONE }, p_term);
        b.blocks.push(
            Block {
                start: p2_start,
                len: b.insts.len() as u32 - p2_start,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: pb.flags,
            },
        );
        push_count(b, p);
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        while self.owner.len() < b.insts.len() {
            self.owner.push(p2);
        }
        let no_vals: []Value = [];
        let e_p_p2 = b.edge(p2, no_vals);
        b.insts[p_term as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p_p2, b: VNONE, c: VNONE };
        let new_ps = b.params.len() as u32;
        for q in 0..old_np {
            let pt = b.params[(old_ps + q) as usize];
            b.params.push(pt);
            self.powner.push(h);
        }
        b.params.push(cand_ty);
        self.powner.push(h);
        b.blocks.index_mut(h as usize).param_start = new_ps;
        b.blocks.index_mut(h as usize).param_len = (old_np + 1) as u16;
        let cur_param = VPARAM | new_ps + old_np;
        let mut rep_from = Vector::<Value>::with_capacity(n_loads as usize);
        let mut rep_to = Vector::<Value>::with_capacity(n_loads as usize);
        let mut cur_v = cur_param;
        for ci in 0..self.uchain.len() {
            let bk = b.blocks[self.uchain[ci] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_LOAD && t.a == cand_addr && t.c == cand_off && t.ty == cand_ty {
                    rep_from.push(i);
                    rep_to.push(cur_v);
                    b.insts[i as usize] = iconst_of(cand_ty, 0);
                } else if t.op == O_STORE && t.a == cand_addr && t.c == cand_off && b.type_of(t.b) == cand_ty {
                    let mut sv = t.b;
                    if (sv & VPARAM) != 0 && (sv & VFLAG) == 0 {
                        let p0 = sv & ~VPARAM;
                        if p0 >= old_ps && p0 < old_ps + old_np {
                            sv = VPARAM | new_ps + (p0 - old_ps);
                        }
                    } else if (sv & VFLAG) == 0 {
                        for r in 0..rep_from.len() {
                            if sv == rep_from[r] {
                                sv = rep_to[r];
                                break;
                            }
                        }
                    }
                    cur_v = sv;
                    b.insts[i as usize] = iconst_of(T_I8, 0);
                }
            }
        }
        let ub = b.blocks[u as usize];
        let u_term = ub.start + ub.len - 1;
        let h_term = hb.start + hb.len - 1;
        let ex_loc = ast::pick(is_top, h_term, u_term);
        let ex_val = ast::pick(is_top, cur_param, cur_v);
        let ex2 = b.blocks.len() as u32;
        let ex2_start = b.insts.len() as u32;
        let _ = b.push_at(Inst { op: O_STORE, ty: T_NONE, aux: cand_aux, a: cand_addr, b: ex_val, c: cand_off }, ex_loc);
        self.args.truncate(0);
        for q in 0..b.edge_nargs(exit_ed) {
            let mut a = b.edge_arg(exit_ed, q);
            if (a & VPARAM) != 0 && (a & VFLAG) == 0 {
                let p0 = a & ~VPARAM;
                if p0 >= old_ps && p0 < old_ps + old_np {
                    a = VPARAM | new_ps + (p0 - old_ps);
                }
            } else if (a & VFLAG) == 0 {
                for r in 0..rep_from.len() {
                    if a == rep_from[r] {
                        a = rep_to[r];
                        break;
                    }
                }
            }
            self.args.push(a);
        }
        let e_ex2_out = b.edge(b.edge_target(exit_ed), &self.args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_ex2_out, b: VNONE, c: VNONE }, ex_loc);
        b.blocks.push(
            Block {
                start: ex2_start,
                len: b.insts.len() as u32 - ex2_start,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: b.blocks[b.edge_target(exit_ed) as usize].flags,
            },
        );
        push_count(b, p);
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        while self.owner.len() < b.insts.len() {
            self.owner.push(ex2);
        }
        self.args.truncate(0);
        for q in 0..old_np {
            let mut a = b.edge_arg(back_ed, q);
            if (a & VPARAM) != 0 && (a & VFLAG) == 0 {
                let p0 = a & ~VPARAM;
                if p0 >= old_ps && p0 < old_ps + old_np {
                    a = VPARAM | new_ps + (p0 - old_ps);
                }
            } else if (a & VFLAG) == 0 {
                for r in 0..rep_from.len() {
                    if a == rep_from[r] {
                        a = rep_to[r];
                        break;
                    }
                }
            }
            self.args.push(a);
        }
        self.args.push(cur_v);
        let new_back = b.edge(h, &self.args);
        let new_exit = b.edge(ex2, no_vals);
        if is_top {
            b.insts.index_mut(u_term as usize).a = new_back;
            if back_is_b {
                b.insts.index_mut(h_term as usize).c = new_exit;
            } else {
                b.insts.index_mut(h_term as usize).b = new_exit;
            }
        } else if back_is_b {
            b.insts.index_mut(u_term as usize).b = new_back;
            b.insts.index_mut(u_term as usize).c = new_exit;
        } else {
            b.insts.index_mut(u_term as usize).c = new_back;
            b.insts.index_mut(u_term as usize).b = new_exit;
        }
        self.remap_body_vals(b, p2, u, u_term, old_ps, old_np, new_ps, &rep_from, &rep_to);
        return true;
    }

    // Strength-reduces `iv % d` (unsigned remainder by loop-invariant runtime divisor `d`) in a
    // unit-step counted loop into a carried remainder parameter incremented with wrap-at-`d` select.
    // Soundness: requires `urem` to execute before any trapping instruction so divide-by-zero traps in preheader only when reached.
    pub(module) fn strength_reduce_urem(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32) bool {
        let (ok, is_top, entry_ed, back_ed, back_is_b, _) = self.linear_trap_loop(b, h, p, u);
        if !ok {
            return false;
        }
        let hb = b.blocks[h as usize];
        let old_ps = hb.param_start;
        let old_np = hb.param_len as u32;
        let cmp_blk = ast::pick(is_top, h, u);
        let tcmp = term(b, cmp_blk);
        if (tcmp.a & (VPARAM | VFLAG)) != 0 || b.insts[tcmp.a as usize].op != O_ICMP {
            return false;
        }
        let cmp = b.insts[tcmp.a as usize];
        let mut iv = VNONE;
        let mut iv_ty: u8 = T_NONE;
        let mut j_init = VNONE;
        for q in 0..old_np {
            let pv = VPARAM | old_ps + q;
            let ty = b.params[(old_ps + q) as usize];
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
            if !is_inc || ji == VNONE || self.defined_in(ji) || !is_const(b, ji) {
                continue;
            }
            let j0 = raw_const(b, ji);
            let max_v = mask_of(type_bits(ty, 8));
            if j0 >= max_v {
                continue;
            }
            let cmp_lhs = ast::pick(is_top, pv, nx);
            let cont_lt = back_is_b && cmp.aux == C_ULT && cmp.a == cmp_lhs && !self.defined_in(cmp.b) || !back_is_b && cmp.aux == C_UGE && cmp.a == cmp_lhs && !self.defined_in(
                cmp.b,
            );
            let cont_ne = (back_is_b && cmp.aux == C_NE || !back_is_b && cmp.aux == C_EQ) && cmp.a == cmp_lhs && is_const(
                b,
                cmp.b,
            ) && raw_const(b, cmp.b) > j0;
            if cont_lt || cont_ne {
                iv = pv;
                iv_ty = ty;
                j_init = ji;
                break;
            }
        }
        if iv == VNONE {
            return false;
        }
        let mut u_div = VNONE;
        let mut found_trap = false;
        let mut urems = Vector::<Value>::new();
        let start_ci: usize = if is_top {
            1
        } else {
            0
        };
        for ci in start_ci..self.uchain.len() {
            let k = self.uchain[ci];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_UREM && t.ty == iv_ty && t.a == iv && !self.defined_in(t.b) && !is_const(b, t.b) {
                    if u_div == VNONE && !found_trap {
                        u_div = t.b;
                        urems.push(i);
                    } else if u_div == t.b {
                        urems.push(i);
                    }
                    continue;
                }
                if u_div == VNONE && (t.op >= O_SDIV && t.op <= O_UREM || t.op >= O_ADDO && t.op <= O_MULO || t.op == O_FPTOSI || t.op == O_FPTOUI || t.op == O_CALL || t.op == O_CALLIND || t.op == O_LOAD || t.op == O_STORE || t.op == O_ASM || t.op == O_SYS) {
                    found_trap = true;
                }
            }
            if u_div == VNONE && k != u && term(b, k).op == O_BR {
                found_trap = true;
            }
        }
        if u_div == VNONE || urems.len() == 0 {
            return false;
        }
        let pb = b.blocks[p as usize];
        let p_term = pb.start + pb.len - 1;
        let p2 = b.blocks.len() as u32;
        let p2_start = b.insts.len() as u32;
        let rem0 = b.push_at(Inst { op: O_UREM, ty: iv_ty, aux: 0, a: j_init, b: u_div, c: 0 }, p_term);
        let p1 = b.push_at(iconst_of(iv_ty, 1), p_term);
        let u_m1 = b.push_at(Inst { op: O_SUB, ty: iv_ty, aux: 0, a: u_div, b: p1, c: 0 }, p_term);
        self.args.truncate(0);
        for q in 0..old_np {
            self.args.push(b.edge_arg(entry_ed, q));
        }
        self.args.push(rem0);
        let e_p2_h = b.edge(h, &self.args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p2_h, b: VNONE, c: VNONE }, p_term);
        b.blocks.push(
            Block {
                start: p2_start,
                len: b.insts.len() as u32 - p2_start,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: pb.flags,
            },
        );
        push_count(b, p);
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        while self.owner.len() < b.insts.len() {
            self.owner.push(p2);
        }
        let no_vals: []Value = [];
        let e_p_p2 = b.edge(p2, no_vals);
        b.insts[p_term as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p_p2, b: VNONE, c: VNONE };
        let new_ps = b.params.len() as u32;
        for q in 0..old_np {
            let pt = b.params[(old_ps + q) as usize];
            b.params.push(pt);
            self.powner.push(h);
        }
        b.params.push(iv_ty);
        self.powner.push(h);
        b.blocks.index_mut(h as usize).param_start = new_ps;
        b.blocks.index_mut(h as usize).param_len = (old_np + 1) as u16;
        let rem_param = VPARAM | new_ps + old_np;
        let mut rep_to = Vector::<Value>::with_capacity(urems.len());
        for ri in 0..urems.len() {
            rep_to.push(rem_param);
            b.insts[urems[ri] as usize] = iconst_of(iv_ty, 0);
        }
        let ub = b.blocks[u as usize];
        let u_term = ub.start + ub.len - 1;
        let l2 = b.blocks.len() as u32;
        let l2_start = b.insts.len() as u32;
        let c1 = b.push_at(iconst_of(iv_ty, 1), u_term);
        let c0 = b.push_at(iconst_of(iv_ty, 0), u_term);
        let r1 = b.push_at(Inst { op: O_ADD, ty: iv_ty, aux: 0, a: rem_param, b: c1, c: 0 }, u_term);
        let eq = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: rem_param, b: u_m1, c: 0 }, u_term);
        let rnext = b.push_at(Inst { op: O_SELECT, ty: iv_ty, aux: 0, a: eq, b: c0, c: r1 }, u_term);
        self.args.truncate(0);
        for q in 0..old_np {
            let mut a = b.edge_arg(back_ed, q);
            if (a & VPARAM) != 0 && (a & VFLAG) == 0 {
                let p0 = a & ~VPARAM;
                if p0 >= old_ps && p0 < old_ps + old_np {
                    a = VPARAM | new_ps + (p0 - old_ps);
                }
            } else if (a & VFLAG) == 0 {
                for r in 0..urems.len() {
                    if a == urems[r] {
                        a = rem_param;
                        break;
                    }
                }
            }
            self.args.push(a);
        }
        self.args.push(rnext);
        let e_l2_h = b.edge(h, &self.args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_l2_h, b: VNONE, c: VNONE }, u_term);
        b.blocks.push(
            Block {
                start: l2_start,
                len: b.insts.len() as u32 - l2_start,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: ub.flags,
            },
        );
        push_count(b, u);
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        while self.owner.len() < b.insts.len() {
            self.owner.push(l2);
        }
        let e_u_l2 = b.edge(l2, no_vals);
        if is_top {
            b.insts.index_mut(u_term as usize).a = e_u_l2;
        } else if back_is_b {
            b.insts.index_mut(u_term as usize).b = e_u_l2;
        } else {
            b.insts.index_mut(u_term as usize).c = e_u_l2;
        }
        self.remap_body_vals(b, p2, NONE, NONE, old_ps, old_np, new_ps, &urems, &rep_to);
        return true;
    }

    const fn load_base_off(b: &Body, v: Value) (Value, i64) {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (VNONE, 0);
        }
        let t = b.insts[v as usize];
        if t.op != O_LOAD || (t.aux & MEM_VOLATILE) != 0 {
            return (VNONE, 0);
        }
        let mut base = t.a;
        let mut off = (t.c as i32) as i64;
        if base != VNONE && (base & (VPARAM | VFLAG)) == 0 && b.insts[base as usize].op == O_PTRADD {
            let pa = b.insts[base as usize];
            if pa.b == VNONE {
                base = pa.a;
                off += pa.c as i32;
            }
        }
        return (base, off);
    }

    const fn is_inc_one(b: &Body, v: Value, x: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        if t.op != O_ADD && t.op != O_ADDO {
            return false;
        }
        return t.a == x && is_const(b, t.b) && raw_const(b, t.b) == 1 || t.b == x && is_const(b, t.a) && raw_const(
            b,
            t.a,
        ) == 1;
    }

    const fn is_dec_one(b: &Body, v: Value, x: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        if t.op != O_SUB && t.op != O_SUBO {
            return false;
        }
        return t.a == x && is_const(b, t.b) && raw_const(b, t.b) == 1;
    }

    const fn dom_entry_ge_zero(b: &Body, p: u32, v: Value, bits: u32) bool {
        if is_const(b, v) && sign_extend(raw_const(b, v), bits) >= 0 || assumed_ge_zero(b, p, v) {
            return true;
        }
        let mut cur = p;
        for _ in 0..8 {
            let pr = LoopOpt::sole_pred(b, cur);
            if pr == NONE || pr == cur {
                return false;
            }
            let tp = term(b, pr);
            if tp.op == O_BR && tp.a != VNONE && (tp.a & (VPARAM | VFLAG)) == 0 && b.insts[tp.a as usize].op == O_ICMP {
                let t_tgt = b.edge_target(tp.b);
                let f_tgt = b.edge_target(tp.c);
                if t_tgt != f_tgt && (t_tgt == cur || f_tgt == cur) {
                    let cm = b.insts[tp.a as usize];
                    let cc = ast::pick(t_tgt == cur, cm.aux, opposite(cm.aux));
                    if cm.a == v && is_const(b, cm.b) {
                        let sv = sign_extend(raw_const(b, cm.b), bits);
                        if cc == C_SGE && sv >= 0 || cc == C_SGT && sv >= -1 || cc == C_EQ && sv >= 0 {
                            return true;
                        }
                    } else if cm.b == v && is_const(b, cm.a) {
                        let sv = sign_extend(raw_const(b, cm.a), bits);
                        if cc == C_SLE && sv >= 0 || cc == C_SLT && sv >= -1 || cc == C_EQ && sv >= 0 {
                            return true;
                        }
                    }
                }
            }
            cur = pr;
        }
        return false;
    }

    const fn dom_entry_le(b: &Body, p: u32, lo: Value, hi: Value, signed: bool) bool {
        let lt_op = ast::pick(signed, C_SLT, C_ULT);
        let le_op = ast::pick(signed, C_SLE, C_ULE);
        let gt_op = ast::pick(signed, C_SGT, C_UGT);
        let ge_op = ast::pick(signed, C_SGE, C_UGE);
        let mut cur = p;
        for _ in 0..8 {
            let pr = LoopOpt::sole_pred(b, cur);
            if pr == NONE || pr == cur {
                return false;
            }
            let tp = term(b, pr);
            if tp.op == O_BR && tp.a != VNONE && (tp.a & (VPARAM | VFLAG)) == 0 && b.insts[tp.a as usize].op == O_ICMP {
                let t_tgt = b.edge_target(tp.b);
                let f_tgt = b.edge_target(tp.c);
                if t_tgt != f_tgt && (t_tgt == cur || f_tgt == cur) {
                    let cm = b.insts[tp.a as usize];
                    let cc = ast::pick(t_tgt == cur, cm.aux, opposite(cm.aux));
                    if (cc == lt_op || cc == le_op || cc == C_EQ) && cm.a == lo && cm.b == hi {
                        return true;
                    }
                    if (cc == gt_op || cc == ge_op || cc == C_EQ) && cm.a == hi && cm.b == lo {
                        return true;
                    }
                }
            }
            cur = pr;
        }
        return false;
    }

    const fn cmp_implies_zero_trips(b: &Body, p: u32, cmp_v: Value, on_true: bool, bd: NoFullBound) bool {
        if cmp_v == VNONE || (cmp_v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let cm = b.insts[cmp_v as usize];
        if cm.op != O_ICMP {
            return false;
        }
        let cc = ast::pick(on_true, cm.aux, opposite(cm.aux));
        let le_op = ast::pick(bd.signed, C_SLE, C_ULE);
        let lt_op = ast::pick(bd.signed, C_SLT, C_ULT);
        let ge_op = ast::pick(bd.signed, C_SGE, C_UGE);
        let gt_op = ast::pick(bd.signed, C_SGT, C_UGT);
        if cm.a == bd.bound && cm.b == bd.iv0 && (cc == le_op || cc == lt_op || cc == C_EQ) {
            return true;
        }
        if cm.a == bd.iv0 && cm.b == bd.bound && (cc == ge_op || cc == gt_op || cc == C_EQ) {
            return true;
        }
        let start_nn = !bd.signed || LoopOpt::dom_entry_ge_zero(b, p, bd.iv0, bd.bits);
        if start_nn {
            if cm.a == bd.bound && is_const(b, cm.b) && (raw_const(b, cm.b) & mask_of(bd.bits)) == 0 && (cc == le_op || cc == lt_op || cc == C_EQ) {
                return true;
            }
            if cm.b == bd.bound && is_const(b, cm.a) && (raw_const(b, cm.a) & mask_of(bd.bits)) == 0 && (cc == ge_op || cc == gt_op || cc == C_EQ) {
                return true;
            }
        }
        return false;
    }

    const fn cmp_implies_iv_le_bound(b: &Body, p: u32, cmp_v: Value, on_true: bool, bd: NoFullBound) bool {
        if cmp_v == VNONE || (cmp_v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let cm = b.insts[cmp_v as usize];
        if cm.op != O_ICMP {
            return false;
        }
        let cc = ast::pick(on_true, cm.aux, opposite(cm.aux));
        let le_op = ast::pick(bd.signed, C_SLE, C_ULE);
        let lt_op = ast::pick(bd.signed, C_SLT, C_ULT);
        let ge_op = ast::pick(bd.signed, C_SGE, C_UGE);
        let gt_op = ast::pick(bd.signed, C_SGT, C_UGT);
        if cm.a == bd.bound && cm.b == bd.iv0 && (cc == ge_op || cc == gt_op || cc == C_EQ) {
            return true;
        }
        if cm.a == bd.iv0 && cm.b == bd.bound && (cc == le_op || cc == lt_op || cc == C_EQ) {
            return true;
        }
        let start_nn = !bd.signed || LoopOpt::dom_entry_ge_zero(b, p, bd.iv0, bd.bits);
        if start_nn {
            if cm.a == bd.bound && is_const(b, cm.b) && (raw_const(b, cm.b) & mask_of(bd.bits)) == 0 && (cc == ge_op || cc == gt_op || cc == C_EQ) {
                return true;
            }
            if cm.b == bd.bound && is_const(b, cm.a) && (raw_const(b, cm.a) & mask_of(bd.bits)) == 0 && (cc == le_op || cc == lt_op || cc == C_EQ) {
                return true;
            }
        }
        return false;
    }

    const fn nofull_val_ge_trips_one(b: &Body, p: u32, v: Value, bd: NoFullBound, guarded_le: bool, depth: u32) bool {
        if depth == 0 || v == VNONE {
            return false;
        }
        if bd.has_tc && bd.tc == 0 {
            return true;
        }
        if bd.has_tc && is_const(b, v) && raw_const(b, v) >= bd.tc {
            return true;
        }
        let start_nn = !bd.signed || LoopOpt::dom_entry_ge_zero(b, p, bd.iv0, bd.bits);
        if v == bd.bound && start_nn {
            return true;
        }
        let le_ok = guarded_le || start_nn || LoopOpt::dom_entry_le(b, p, bd.iv0, bd.bound, bd.signed);
        if (v & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[v as usize];
            if t.op == O_ZEXT && type_bits(b.type_of(t.a), 8) >= bd.bits {
                return LoopOpt::nofull_val_ge_trips_one(b, p, t.a, bd, guarded_le, depth - 1);
            }
            if t.op == O_SEXT && type_bits(b.type_of(t.a), 8) >= bd.bits && (!bd.signed || le_ok) {
                return LoopOpt::nofull_val_ge_trips_one(b, p, t.a, bd, guarded_le, depth - 1);
            }
            if t.op == O_SUB && t.a == bd.bound && t.b == bd.iv0 && le_ok {
                return true;
            }
            if (t.op == O_ADD || t.op == O_ADDO) && (t.aux & ARITH_NUW) != 0 {
                if LoopOpt::nofull_val_ge_trips_one(b, p, t.a, bd, guarded_le, depth - 1) || LoopOpt::nofull_val_ge_trips_one(
                    b,
                    p,
                    t.b,
                    bd,
                    guarded_le,
                    depth - 1,
                ) {
                    return true;
                }
            }
            if t.op == O_SELECT {
                if LoopOpt::nofull_val_ge_trips_one(b, p, t.b, bd, guarded_le, depth - 1) && LoopOpt::nofull_val_ge_trips_one(
                    b,
                    p,
                    t.c,
                    bd,
                    guarded_le,
                    depth - 1,
                ) {
                    return true;
                }
                if LoopOpt::cmp_implies_zero_trips(b, p, t.a, false, bd) && LoopOpt::nofull_val_ge_trips_one(
                    b,
                    p,
                    t.b,
                    bd,
                    guarded_le || LoopOpt::cmp_implies_iv_le_bound(b, p, t.a, true, bd),
                    depth - 1,
                ) {
                    return true;
                }
                if LoopOpt::cmp_implies_zero_trips(b, p, t.a, true, bd) && LoopOpt::nofull_val_ge_trips_one(
                    b,
                    p,
                    t.c,
                    bd,
                    guarded_le || LoopOpt::cmp_implies_iv_le_bound(b, p, t.a, false, bd),
                    depth - 1,
                ) {
                    return true;
                }
            }
        }
        return false;
    }

    const fn nofull_val_ge_trips(b: &Body, p: u32, v: Value, bounds: []NoFullBound, depth: u32) bool {
        if depth == 0 || v == VNONE {
            return false;
        }
        for i in 0..bounds.len() {
            if LoopOpt::nofull_val_ge_trips_one(b, p, v, bounds[i], false, 4) {
                return true;
            }
        }
        if (v & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[v as usize];
            if t.op == O_SELECT {
                return LoopOpt::nofull_val_ge_trips(b, p, t.b, bounds, depth - 1) && LoopOpt::nofull_val_ge_trips(
                    b,
                    p,
                    t.c,
                    bounds,
                    depth - 1,
                );
            }
        }
        return false;
    }

    const fn sole_pred(b: &Body, blk: u32) u32 {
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

    const fn dom_entry_lt(b: &Body, p: u32, iv0: Value, bound: Value, signed: bool) bool {
        let zero_start = is_const(b, iv0) && raw_const(b, iv0) == 0;
        let lt_op = ast::pick(signed, C_SLT, C_ULT);
        let gt_op = ast::pick(signed, C_SGT, C_UGT);
        let mut cur = p;
        for _ in 0..8 {
            let pr = LoopOpt::sole_pred(b, cur);
            if pr == NONE || pr == cur {
                return false;
            }
            let tp = term(b, pr);
            if tp.op == O_BR && tp.a != VNONE && (tp.a & (VPARAM | VFLAG)) == 0 && b.insts[tp.a as usize].op == O_ICMP {
                let t_tgt = b.edge_target(tp.b);
                let f_tgt = b.edge_target(tp.c);
                if t_tgt != f_tgt && (t_tgt == cur || f_tgt == cur) {
                    let cm = b.insts[tp.a as usize];
                    let cc = ast::pick(t_tgt == cur, cm.aux, opposite(cm.aux));
                    if cc == lt_op && cm.a == iv0 && cm.b == bound || cc == gt_op && cm.a == bound && cm.b == iv0 {
                        return true;
                    }
                    if zero_start && (cc == gt_op || !signed && cc == C_NE) && (cm.a == bound && is_const(b, cm.b) && raw_const(
                        b,
                        cm.b,
                    ) == 0 || cm.b == bound && is_const(b, cm.a) && raw_const(b, cm.a) == 0 && !signed && cc == C_NE) {
                        return true;
                    }
                    if zero_start && cc == lt_op && is_const(b, cm.a) && raw_const(b, cm.a) == 0 && cm.b == bound {
                        return true;
                    }
                }
            }
            cur = pr;
        }
        return false;
    }

    const fn store_base_off(b: &Body, t: Inst) (Value, i64) {
        if t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 {
            return (VNONE, 0);
        }
        let mut base = t.a;
        let mut off = (t.c as i32) as i64;
        if base != VNONE && (base & (VPARAM | VFLAG)) == 0 && b.insts[base as usize].op == O_PTRADD {
            let pa = b.insts[base as usize];
            if pa.b == VNONE {
                base = pa.a;
                off += pa.c as i32;
            }
        }
        return (base, off);
    }

    const fn nofull_slot_no_escape(self: &Self, b: &Body, slot: u32, cold_blk: u32) bool {
        let cb = b.blocks[cold_blk as usize];
        let c_lo = cb.start;
        let c_hi = cb.start + cb.len;
        for i in 0..b.insts.len() as u32 {
            if i >= c_lo && i < c_hi {
                continue;
            }
            let t = b.insts[i as usize];
            let op = t.op;
            if op == O_SLOTADDR || op == O_LOAD || op == O_ICMP {
                continue;
            }
            if op == O_PTRADD {
                if t.b != VNONE && slot_of_addr(b, t.b) == slot {
                    return false;
                }
                continue;
            }
            if op == O_STORE {
                if slot_of_addr(b, t.b) == slot {
                    return false;
                }
                continue;
            }
            if op == O_MEMSET {
                if slot_of_addr(b, t.b) == slot || slot_of_addr(b, t.c) == slot {
                    return false;
                }
                continue;
            }
            if op == O_MEMCPY {
                if slot_of_addr(b, t.c) == slot {
                    return false;
                }
                continue;
            }
            if op == O_CALL {
                let mut uses_slot = false;
                for q in 0..t.aux as u32 {
                    if slot_of_addr(b, b.pool[(t.c + q) as usize]) == slot {
                        uses_slot = true;
                        break;
                    }
                }
                if uses_slot && !(t.a as usize < self.vec_sym.len() && self.vec_sym[t.a as usize] != 0) {
                    return false;
                }
                continue;
            }
            let f = op_form(op);
            if f == F_CALLIND {
                if slot_of_addr(b, t.a) == slot {
                    return false;
                }
                for q in 0..t.aux as u32 {
                    if slot_of_addr(b, b.pool[(t.c + q) as usize]) == slot {
                        return false;
                    }
                }
                continue;
            }
            if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    if slot_of_addr(b, b.pool[(t.a + q) as usize]) == slot {
                        return false;
                    }
                }
                continue;
            }
            if op == O_JMP || op == O_BR || op == O_SWITCH {
                let nec = edge_count(t);
                for ei in 0..nec {
                    let ed = edge_of(b, t, ei);
                    for q in 0..b.edge_nargs(ed) {
                        if slot_of_addr(b, b.edge_arg(ed, q)) == slot {
                            return false;
                        }
                    }
                }
                continue;
            }
            if lv::operand_a(f) && slot_of_addr(b, t.a) == slot {
                return false;
            }
            if lv::operand_b(f) && slot_of_addr(b, t.b) == slot {
                return false;
            }
            if lv::operand_c(f) && slot_of_addr(b, t.c) == slot {
                return false;
            }
        }
        return true;
    }

    fn nofull_clean_path(b: &Body, start_blk: u32, start_inst: u32, p: u32, base_slot: u32) bool {
        let nb = b.blocks.len();
        let mut seen = Vector::<bool>::with_capacity(nb);
        for _ in 0..nb {
            seen.push(false);
        }
        let mut todo = Vector::<u32>::new();
        todo.push(p);
        seen[p as usize] = true;
        let mut steps: u32 = 0;
        while todo.len() > 0 {
            let k = todo.pop().unwrap();
            steps += 1;
            if steps > 16 {
                return false;
            }
            let bk = b.blocks[k as usize];
            let lo = ast::pick(k == start_blk, start_inst, bk.start);
            for i in lo..bk.start + bk.len {
                let t = b.insts[i as usize];
                let op = t.op;
                if op == O_STORE {
                    if base_slot != NONE {
                        let st_s = slot_of_addr(b, t.a);
                        if st_s != NONE && st_s != base_slot {
                            continue;
                        }
                    }
                    return false;
                }
                if op == O_MEMCPY || op == O_MEMSET || op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS {
                    return false;
                }
            }
            if k == start_blk {
                continue;
            }
            if k == 0 {
                return false;
            }
            let mut any_pred = false;
            for pk in 0..nb as u32 {
                let t = term(b, pk);
                let nec = edge_count(t);
                for ei in 0..nec {
                    if b.edge_target(edge_of(b, t, ei)) == k {
                        any_pred = true;
                        if !seen[pk as usize] {
                            seen[pk as usize] = true;
                            todo.push(pk);
                        }
                    }
                }
            }
            if !any_pred {
                return false;
            }
        }
        return true;
    }

    fn prove_nofull_base(
        self: &Self,
        b: &Body,
        ptr: u32,
        base: Value,
        base_slot: u32,
        p: u32,
        bounds: []NoFullBound,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        if !(p as usize < dpre.len() && (p == 0 || dpre[p as usize] != 0 || dpost[p as usize] != 0)) {
            return false;
        }
        let p_i64 = ptr as i64;
        let ndom = dpre.len().min(b.blocks.len()) as u32;
        for d in 0..ndom {
            if d != 0 && dpre[d as usize] == 0 && dpost[d as usize] == 0 {
                continue;
            }
            if !(dpre[d as usize] <= dpre[p as usize] && dpost[p as usize] <= dpost[d as usize]) {
                continue;
            }
            let mut p1 = NONE;
            let mut p2 = NONE;
            let mut npr: u32 = 0;
            for pk_i in 0..b.blocks.len() as u32 {
                let tp2 = term(b, pk_i);
                for ei in 0..edge_count(tp2) {
                    if b.edge_target(edge_of(b, tp2, ei)) == d {
                        if npr == 0 {
                            p1 = pk_i;
                        } else if npr == 1 {
                            p2 = pk_i;
                        }
                        npr += 1;
                    }
                }
            }
            if npr == 2 && p1 != p2 {
                for ord in 0..2u32 {
                    let (r_cond, r_grow) = if ord == 0 {
                        (p1, p2)
                    } else {
                        (p2, p1)
                    };
                    let tg = term(b, r_grow);
                    let tc2 = term(b, r_cond);
                    if tg.op != O_JMP || b.edge_target(tg.a) != d || tc2.op != O_BR || tc2.a == VNONE || (tc2.a & (VPARAM | VFLAG)) != 0 {
                        continue;
                    }
                    let bt2 = b.edge_target(tc2.b);
                    let bf2 = b.edge_target(tc2.c);
                    if !(bt2 == r_grow && bf2 == d || bt2 == d && bf2 == r_grow) {
                        continue;
                    }
                    let grow_on_true = bt2 == r_grow;
                    let cr = b.insts[tc2.a as usize];
                    if cr.op != O_ICMP {
                        continue;
                    }
                    let grow_cc = ast::pick(grow_on_true, cr.aux, opposite(cr.aux));
                    let (add_v, diff_v) = if grow_cc == C_UGT {
                        (cr.a, cr.b)
                    } else if grow_cc == C_ULT {
                        (cr.b, cr.a)
                    } else {
                        (VNONE, VNONE)
                    };
                    if add_v == VNONE || diff_v == VNONE || (diff_v & (VPARAM | VFLAG)) != 0 {
                        continue;
                    }
                    let subi = b.insts[diff_v as usize];
                    if subi.op != O_SUB && subi.op != O_SUBO {
                        continue;
                    }
                    let (bc2, oc2) = LoopOpt::load_base_off(b, subi.a);
                    let (bl2, ol2) = LoopOpt::load_base_off(b, subi.b);
                    if bc2 != base || oc2 != 2 * p_i64 || bl2 != base || ol2 != p_i64 {
                        continue;
                    }
                    if !LoopOpt::nofull_val_ge_trips(b, p, add_v, bounds, 4) {
                        continue;
                    }
                    let bg = b.blocks[r_grow as usize];
                    let mut has_grow = false;
                    for gi in bg.start..bg.start + bg.len - 1 {
                        let gt = b.insts[gi as usize];
                        if gt.op == O_CALL && gt.aux >= 2 && gt.a as usize < self.vec_sym.len() && (self.vec_sym[gt.a as usize] == VSYM_GROW_FOR || self.vec_sym[gt.a as usize] == VSYM_RESERVE) {
                            if b.pool[gt.c as usize] == base && b.pool[(gt.c + 1) as usize] == add_v {
                                has_grow = true;
                                break;
                            }
                        }
                    }
                    if has_grow && LoopOpt::nofull_clean_path(b, d, b.blocks[d as usize].start, p, base_slot) {
                        return true;
                    }
                }
            }
            let bd = b.blocks[d as usize];
            let mut len_st = VNONE;
            let mut cap_st = VNONE;
            let mut last_st = bd.start;
            for di in bd.start..bd.start + bd.len - 1 {
                let dt = b.insts[di as usize];
                if dt.op == O_STORE {
                    let (sb, so) = LoopOpt::store_base_off(b, dt);
                    if sb == base && so == p_i64 {
                        len_st = dt.b;
                        last_st = di;
                    } else if sb == base && so == 2 * p_i64 {
                        cap_st = dt.b;
                        last_st = di;
                    } else if sb == base && so == 0 {
                        // Data pointer write does not clobber len or cap.
                    } else if base_slot != NONE && slot_of_addr(b, dt.a) != NONE && slot_of_addr(b, dt.a) != base_slot {
                        // Store to a distinct stack slot does not clobber base.
                    } else {
                        len_st = VNONE;
                        cap_st = VNONE;
                    }
                    continue;
                }
                if dt.op == O_MEMCPY || dt.op == O_MEMSET || dt.op == O_CALLIND || dt.op == O_ASM || dt.op == O_SYS {
                    len_st = VNONE;
                    cap_st = VNONE;
                    continue;
                }
                if dt.op != O_CALL {
                    continue;
                }
                len_st = VNONE;
                cap_st = VNONE;
                if dt.a as usize >= self.vec_sym.len() {
                    continue;
                }
                let vs = self.vec_sym[dt.a as usize];
                if vs == VSYM_RESERVE && dt.aux >= 2 && b.pool[dt.c as usize] == base {
                    let add_v = b.pool[(dt.c + 1) as usize];
                    if LoopOpt::nofull_val_ge_trips(b, p, add_v, bounds, 4) && LoopOpt::nofull_clean_path(
                        b,
                        d,
                        di + 1,
                        p,
                        base_slot,
                    ) {
                        return true;
                    }
                } else if vs == VSYM_WITH_CAP && dt.aux >= 2 {
                    let sret = b.pool[(dt.c + dt.aux as u32 - 1) as usize];
                    let cap_arg = b.pool[(dt.c + dt.aux as u32 - 2) as usize];
                    if sret == base && LoopOpt::nofull_val_ge_trips(b, p, cap_arg, bounds, 4) && LoopOpt::nofull_clean_path(
                        b,
                        d,
                        di + 1,
                        p,
                        base_slot,
                    ) {
                        return true;
                    }
                }
            }
            if len_st != VNONE && cap_st != VNONE && LoopOpt::nofull_clean_path(b, d, last_st + 1, p, base_slot) {
                if is_const(b, len_st) && raw_const(b, len_st) == 0 && LoopOpt::nofull_val_ge_trips(
                    b,
                    p,
                    cap_st,
                    bounds,
                    4,
                ) {
                    return true;
                }
                if is_const(b, len_st) && is_const(b, cap_st) {
                    let l0c = raw_const(b, len_st);
                    let c0c = raw_const(b, cap_st);
                    for bi in 0..bounds.len() {
                        if bounds[bi].has_tc && c0c >= l0c && c0c - l0c >= bounds[bi].tc {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    fn collect_nofull_bounds(
        self: &Self,
        b: &Body,
        ptr: u32,
        p: u32,
        h: u32,
        entry_ed: u32,
        back_ed: u32,
        is_top: bool,
        v: Value,
        want_stay: bool,
        depth: u32,
        bounds: &mut [NoFullBound; 4],
        n_bounds: &mut usize,
    ) {
        if depth == 0 || *n_bounds >= 4 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return;
        }
        let cmp = b.insts[v as usize];
        if want_stay && cmp.op == O_AND || !want_stay && cmp.op == O_OR {
            self.collect_nofull_bounds(
                b,
                ptr,
                p,
                h,
                entry_ed,
                back_ed,
                is_top,
                cmp.a,
                want_stay,
                depth - 1,
                bounds,
                n_bounds,
            );
            self.collect_nofull_bounds(
                b,
                ptr,
                p,
                h,
                entry_ed,
                back_ed,
                is_top,
                cmp.b,
                want_stay,
                depth - 1,
                bounds,
                n_bounds,
            );
            return;
        }
        if cmp.op == O_XOR {
            if is_const(b, cmp.b) && (raw_const(b, cmp.b) & 0xFF) == 1 {
                self.collect_nofull_bounds(
                    b,
                    ptr,
                    p,
                    h,
                    entry_ed,
                    back_ed,
                    is_top,
                    cmp.a,
                    !want_stay,
                    depth - 1,
                    bounds,
                    n_bounds,
                );
                return;
            }
            if is_const(b, cmp.a) && (raw_const(b, cmp.a) & 0xFF) == 1 {
                self.collect_nofull_bounds(
                    b,
                    ptr,
                    p,
                    h,
                    entry_ed,
                    back_ed,
                    is_top,
                    cmp.b,
                    !want_stay,
                    depth - 1,
                    bounds,
                    n_bounds,
                );
                return;
            }
        }
        if cmp.op != O_ICMP {
            return;
        }
        let hb = b.blocks[h as usize];
        let ps = hb.param_start;
        let np = hb.param_len as u32;
        let cc0 = ast::pick(want_stay, cmp.aux, opposite(cmp.aux));
        for q in 0..np {
            if *n_bounds >= 4 {
                return;
            }
            let pv = VPARAM | ps + q;
            let ty = b.params[(ps + q) as usize];
            if ty != T_I32 && ty != T_I64 {
                continue;
            }
            let bits = type_bits(ty, ptr);
            let m = mask_of(bits);
            let nx = b.edge_arg(back_ed, q);
            let i0 = b.edge_arg(entry_ed, q);
            if i0 == VNONE || self.defined_in(i0) {
                continue;
            }
            let lhs = ast::pick(is_top, pv, nx);
            if LoopOpt::is_inc_one(b, nx, pv) {
                let (cc, rhs) = if cmp.a == lhs {
                    (cc0, cmp.b)
                } else if cmp.b == lhs {
                    let mc = if cc0 == C_UGT {
                        C_ULT
                    } else if cc0 == C_SGT {
                        C_SLT
                    } else if cc0 == C_NE {
                        C_NE
                    } else {
                        255u16
                    };
                    (mc, cmp.a)
                } else {
                    (255u16, VNONE)
                };
                if rhs == VNONE || self.defined_in(rhs) {
                    continue;
                }
                let signed = cc == C_SLT;
                let mut ok_cond = cc == C_ULT || cc == C_SLT;
                if cc == C_NE {
                    ok_cond = is_const(b, i0) && is_const(b, rhs) && (raw_const(b, i0) & m) <= (raw_const(b, rhs) & m) || is_const(
                        b,
                        i0,
                    ) && (raw_const(b, i0) & m) == 0 && LoopOpt::dom_entry_lt(b, p, i0, rhs, false);
                }
                if !ok_cond {
                    continue;
                }
                if !is_top {
                    let lt_ok = if is_const(b, i0) && is_const(b, rhs) {
                        if signed {
                            sign_extend(raw_const(b, i0), bits) < sign_extend(raw_const(b, rhs), bits)
                        } else {
                            (raw_const(b, i0) & m) < (raw_const(b, rhs) & m)
                        }
                    } else {
                        LoopOpt::dom_entry_lt(b, p, i0, rhs, signed)
                    };
                    if !lt_ok {
                        continue;
                    }
                }
                let mut has_tc = false;
                let mut tc: u64 = 0;
                if is_const(b, i0) && is_const(b, rhs) {
                    if signed {
                        let s0 = sign_extend(raw_const(b, i0), bits);
                        let s1 = sign_extend(raw_const(b, rhs), bits);
                        if s0 <= s1 {
                            has_tc = true;
                            tc = (s1 as u64).wrapping_sub(s0 as u64);
                        } else if is_top {
                            has_tc = true;
                            tc = 0;
                        }
                    } else {
                        let u0 = raw_const(b, i0) & m;
                        let u1 = raw_const(b, rhs) & m;
                        if u0 <= u1 {
                            has_tc = true;
                            tc = u1 - u0;
                        } else if is_top && cc != C_NE {
                            has_tc = true;
                            tc = 0;
                        }
                    }
                }
                bounds[*n_bounds] = NoFullBound {
                    iv0: i0,
                    bound: rhs,
                    has_tc: has_tc,
                    tc: tc,
                    signed: signed,
                    bits: bits,
                };
                *n_bounds += 1;
            } else if LoopOpt::is_dec_one(b, nx, pv) {
                let (cc, rhs) = if cmp.a == lhs {
                    (cc0, cmp.b)
                } else if cmp.b == lhs {
                    let mc = if cc0 == C_ULT {
                        C_UGT
                    } else if cc0 == C_SLT {
                        C_SGT
                    } else if cc0 == C_NE {
                        C_NE
                    } else {
                        255u16
                    };
                    (mc, cmp.a)
                } else {
                    (255u16, VNONE)
                };
                if rhs == VNONE || !is_const(b, rhs) || (raw_const(b, rhs) & m) != 0 {
                    continue;
                }
                if cc != C_NE && cc != C_UGT && cc != C_SGT {
                    continue;
                }
                let signed = cc == C_SGT;
                if !is_top {
                    let gt0 = if is_const(b, i0) {
                        if signed {
                            sign_extend(raw_const(b, i0), bits) > 0
                        } else {
                            (raw_const(b, i0) & m) > 0
                        }
                    } else {
                        LoopOpt::dom_entry_lt(b, p, rhs, i0, signed)
                    };
                    if !gt0 {
                        continue;
                    }
                }
                let mut has_tc = false;
                let mut tc: u64 = 0;
                if is_const(b, i0) {
                    if signed {
                        let s0 = sign_extend(raw_const(b, i0), bits);
                        if s0 >= 0 {
                            has_tc = true;
                            tc = s0 as u64;
                        } else if is_top {
                            has_tc = true;
                            tc = 0;
                        }
                    } else {
                        has_tc = true;
                        tc = raw_const(b, i0) & m;
                    }
                }
                bounds[*n_bounds] = NoFullBound {
                    iv0: rhs,
                    bound: i0,
                    has_tc: has_tc,
                    tc: tc,
                    signed: signed,
                    bits: bits,
                };
                *n_bounds += 1;
            }
        }
    }

    // Eliminates redundant `len == cap` vector-grow checks inside counted loops when pre-loop
    // `reserve`/capacity facts prove `cap - len >= remaining_trips` for the entire loop execution.
    // Folds the grow branch to the fast non-growing side without cloning the loop.
    pub(module) fn prove_nofull(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        u: u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        if !self.has_grow_sym || p == NONE || u == NONE || self.lblocks.len() < 2 {
            return false;
        }
        let hb = b.blocks[h as usize];
        let ps = hb.param_start;
        let np = hb.param_len as u32;
        if np < 1 {
            return false;
        }
        let tp = term(b, p);
        let mut entry_ed = NONE;
        for ei in 0..edge_count(tp) {
            let ed = edge_of(b, tp, ei);
            if b.edge_target(ed) == h {
                if entry_ed != NONE {
                    return false;
                }
                entry_ed = ed;
            }
        }
        let tu = term(b, u);
        let mut back_ed = NONE;
        for ei in 0..edge_count(tu) {
            let ed = edge_of(b, tu, ei);
            if b.edge_target(ed) == h {
                if back_ed != NONE {
                    return false;
                }
                back_ed = ed;
            }
        }
        if entry_ed == NONE || back_ed == NONE {
            return false;
        }
        let mut bounds: [NoFullBound; 4] = [EMPTY_NFB; 4];
        let mut n_bounds: usize = 0;
        for pass in 0..2u32 {
            let is_top = pass == 0;
            let cmp_blk = ast::pick(is_top, h, u);
            let tcmp = term(b, cmp_blk);
            if tcmp.op != O_BR || tcmp.a == VNONE || (tcmp.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let bt = b.edge_target(tcmp.b);
            let bf = b.edge_target(tcmp.c);
            let in_t = self.inl[bt as usize];
            let in_f = self.inl[bf as usize];
            if in_t == in_f {
                continue;
            }
            self.collect_nofull_bounds(
                b,
                ptr,
                p,
                h,
                entry_ed,
                back_ed,
                is_top,
                tcmp.a,
                in_t,
                4,
                &mut bounds,
                &mut n_bounds,
            );
            if n_bounds != 0 {
                break;
            }
        }
        if n_bounds == 0 {
            return false;
        }
        let cap_ty = int_type(ptr);
        let p_i64 = ptr as i64;
        for li_b in 0..self.lblocks.len() {
            let k = self.lblocks[li_b];
            let tk = term(b, k);
            if tk.op != O_BR || tk.a == VNONE || (tk.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let cm = b.insts[tk.a as usize];
            if cm.op != O_ICMP || b.type_of(cm.a) != cap_ty {
                continue;
            }
            let both_param = (cm.a & (VPARAM | VFLAG)) == VPARAM && (cm.b & (VPARAM | VFLAG)) == VPARAM;
            if both_param {
                let qa = cm.a & ~VPARAM;
                let qb = cm.b & ~VPARAM;
                if qa < ps || qa >= ps + np || qb < ps || qb >= ps + np || qa == qb {
                    continue;
                }
                let ia = qa - ps;
                let ib = qb - ps;
                let a_inc = {
                    let nb_a = b.edge_arg(back_ed, ia);
                    LoopOpt::is_inc_one(b, nb_a, cm.a) || nb_a != VNONE && (nb_a & (VPARAM | VFLAG)) == 0 && b.insts[nb_a as usize].op == O_SELECT && (LoopOpt::is_inc_one(
                        b,
                        b.insts[nb_a as usize].b,
                        cm.a,
                    ) && b.insts[nb_a as usize].c == cm.a || LoopOpt::is_inc_one(b, b.insts[nb_a as usize].c, cm.a) && b.insts[nb_a as usize].b == cm.a)
                };
                let b_inc = {
                    let nb_b = b.edge_arg(back_ed, ib);
                    LoopOpt::is_inc_one(b, nb_b, cm.b) || nb_b != VNONE && (nb_b & (VPARAM | VFLAG)) == 0 && b.insts[nb_b as usize].op == O_SELECT && (LoopOpt::is_inc_one(
                        b,
                        b.insts[nb_b as usize].b,
                        cm.b,
                    ) && b.insts[nb_b as usize].c == cm.b || LoopOpt::is_inc_one(b, b.insts[nb_b as usize].c, cm.b) && b.insts[nb_b as usize].b == cm.b)
                };
                if a_inc == b_inc {
                    continue;
                }
                let (len_i, cap_i, _len_p, cap_p, len_is_a) = if a_inc {
                    (ia, ib, cm.a, cm.b, true)
                } else {
                    (ib, ia, cm.b, cm.a, false)
                };
                let (cold_ed, fast_ed) = if cm.aux == C_EQ {
                    (tk.b, tk.c)
                } else if cm.aux == C_NE {
                    (tk.c, tk.b)
                } else if len_is_a && cm.aux == C_UGE || !len_is_a && cm.aux == C_ULE {
                    (tk.b, tk.c)
                } else if len_is_a && cm.aux == C_ULT || !len_is_a && cm.aux == C_UGT {
                    (tk.c, tk.b)
                } else {
                    (NONE, NONE)
                };
                if cold_ed == NONE || fast_ed == NONE {
                    continue;
                }
                let cold_blk = b.edge_target(cold_ed);
                let join_blk = b.edge_target(fast_ed);
                if cold_blk == h || cold_blk == join_blk || !self.inl[cold_blk as usize] || !self.inl[join_blk as usize] {
                    continue;
                }
                let tc_blk = term(b, cold_blk);
                if tc_blk.op != O_JMP || b.edge_target(tc_blk.a) != join_blk {
                    continue;
                }
                let cap_back = b.edge_arg(back_ed, cap_i);
                let mut cap_inv = cap_back == cap_p;
                if !cap_inv && (cap_back & (VPARAM | VFLAG)) == VPARAM {
                    let jb = b.blocks[join_blk as usize];
                    let qj = cap_back & ~VPARAM;
                    if qj >= jb.param_start && qj < jb.param_start + jb.param_len as u32 {
                        let slot = qj - jb.param_start;
                        if b.edge_arg(fast_ed, slot) == cap_p {
                            cap_inv = true;
                            for pk_i in 0..b.blocks.len() as u32 {
                                if pk_i == cold_blk {
                                    continue;
                                }
                                let tp2 = term(b, pk_i);
                                for ei in 0..edge_count(tp2) {
                                    let ed = edge_of(b, tp2, ei);
                                    if b.edge_target(ed) == join_blk && b.edge_arg(ed, slot) != cap_p {
                                        cap_inv = false;
                                    }
                                }
                            }
                        }
                    }
                }
                if !cap_inv {
                    continue;
                }
                let len0 = b.edge_arg(entry_ed, len_i);
                let cap0 = b.edge_arg(entry_ed, cap_i);
                if len0 == VNONE || cap0 == VNONE || self.defined_in(len0) || self.defined_in(cap0) {
                    continue;
                }
                let mut proved = false;
                if is_const(b, len0) && raw_const(b, len0) == 0 && LoopOpt::nofull_val_ge_trips(
                    b,
                    p,
                    cap0,
                    bounds[0..n_bounds],
                    4,
                ) {
                    proved = true;
                }
                if !proved && is_const(b, len0) && is_const(b, cap0) {
                    let l0c = raw_const(b, len0);
                    let c0c = raw_const(b, cap0);
                    for bi in 0..n_bounds {
                        if bounds[bi].has_tc && c0c >= l0c && c0c - l0c >= bounds[bi].tc {
                            proved = true;
                            break;
                        }
                    }
                }
                if !proved {
                    let (b_len, o_len) = LoopOpt::load_base_off(b, len0);
                    let (b_cap, o_cap) = LoopOpt::load_base_off(b, cap0);
                    if b_len != VNONE && b_len == b_cap && o_len == p_i64 && o_cap == 2 * p_i64 && !self.defined_in(
                        b_len,
                    ) {
                        let base_slot = slot_of_addr(b, b_len);
                        proved = self.prove_nofull_base(b, ptr, b_len, base_slot, p, bounds[0..n_bounds], dpre, dpost);
                    }
                }
                if !proved {
                    continue;
                }
                let kb = b.blocks[k as usize];
                b.insts[(kb.start + kb.len - 1) as usize] = Inst {
                    op: O_JMP,
                    ty: T_NONE,
                    aux: 0,
                    a: fast_ed,
                    b: VNONE,
                    c: VNONE,
                };
                return true;
            }
            // Memory-resident Vector fields: `len = load base+ptr`, `cap = load base+2*ptr`
            // (before post-loop `promote_places` promotes slots across cold `grow_for` calls).
            let (b_a, o_a) = LoopOpt::load_base_off(b, cm.a);
            let (b_b, o_b) = LoopOpt::load_base_off(b, cm.b);
            if b_a == VNONE || b_a != b_b || self.defined_in(b_a) {
                continue;
            }
            let len_is_a = if o_a == p_i64 && o_b == 2 * p_i64 {
                true
            } else if o_b == p_i64 && o_a == 2 * p_i64 {
                false
            } else {
                continue;
            };
            let base = b_a;
            let base_slot = slot_of_addr(b, base);
            if base_slot == NONE || (base & (VPARAM | VFLAG)) != 0 || b.insts[base as usize].op != O_SLOTADDR {
                continue;
            }
            let len_v = ast::pick(len_is_a, cm.a, cm.b);
            let (cold_ed, fast_ed) = if cm.aux == C_EQ {
                (tk.b, tk.c)
            } else if cm.aux == C_NE {
                (tk.c, tk.b)
            } else if len_is_a && cm.aux == C_UGE || !len_is_a && cm.aux == C_ULE {
                (tk.b, tk.c)
            } else if len_is_a && cm.aux == C_ULT || !len_is_a && cm.aux == C_UGT {
                (tk.c, tk.b)
            } else {
                (NONE, NONE)
            };
            if cold_ed == NONE || fast_ed == NONE {
                continue;
            }
            let cold_blk = b.edge_target(cold_ed);
            let join_blk = b.edge_target(fast_ed);
            if cold_blk == h || cold_blk == join_blk || !self.inl[cold_blk as usize] || !self.inl[join_blk as usize] {
                continue;
            }
            let tc_blk = term(b, cold_blk);
            if tc_blk.op != O_JMP || b.edge_target(tc_blk.a) != join_blk {
                continue;
            }
            if !self.nofull_slot_no_escape(b, base_slot, cold_blk) {
                continue;
            }
            // Verify loop body (excluding `cold_blk`) has no inner sub-loops, no calls/writes
            // clobbering `base`'s `cap`, and at most one `+1` store to `base+ptr` (`len`).
            let mut loop_ok = true;
            let mut n_len_stores: u32 = 0;
            for lj in 0..self.lblocks.len() {
                let lb = self.lblocks[lj];
                if lb == cold_blk {
                    continue;
                }
                let tlb = term(b, lb);
                if lb as usize < dpre.len() {
                    for ei in 0..edge_count(tlb) {
                        let dst = b.edge_target(edge_of(b, tlb, ei));
                        if dst != h && self.inl[dst as usize] && dst as usize < dpre.len() && dpre[dst as usize] <= dpre[lb as usize] && dpost[lb as usize] <= dpost[dst as usize] {
                            loop_ok = false;
                            break;
                        }
                    }
                }
                if !loop_ok {
                    break;
                }
                let bb = b.blocks[lb as usize];
                for ii in bb.start..bb.start + bb.len - 1 {
                    let it = b.insts[ii as usize];
                    let op = it.op;
                    if op == O_CALL || op == O_CALLIND || op == O_MEMCPY || op == O_MEMSET || op == O_ASM || op == O_SYS || op >= O_ALOAD && op <= O_FENCE {
                        loop_ok = false;
                        break;
                    }
                    if op == O_STORE {
                        let (sb, so) = LoopOpt::store_base_off(b, it);
                        if sb == base && so == p_i64 {
                            let val = it.b;
                            let mut inc_ok = LoopOpt::is_inc_one(b, val, len_v);
                            if !inc_ok && val != VNONE && (val & (VPARAM | VFLAG)) == 0 {
                                let vt = b.insts[val as usize];
                                if vt.op == O_ADD || vt.op == O_ADDO {
                                    let (l1, lo1) = LoopOpt::load_base_off(b, vt.a);
                                    let (l2, lo2) = LoopOpt::load_base_off(b, vt.b);
                                    inc_ok = l1 == base && lo1 == p_i64 && is_const(b, vt.b) && raw_const(b, vt.b) == 1 || l2 == base && lo2 == p_i64 && is_const(
                                        b,
                                        vt.a,
                                    ) && raw_const(b, vt.a) == 1;
                                } else if vt.op == O_SELECT {
                                    inc_ok = LoopOpt::is_inc_one(b, vt.b, len_v) && vt.c == len_v || LoopOpt::is_inc_one(
                                        b,
                                        vt.c,
                                        len_v,
                                    ) && vt.b == len_v;
                                }
                            }
                            if !inc_ok || n_len_stores >= 1 {
                                loop_ok = false;
                                break;
                            }
                            n_len_stores += 1;
                        } else if sb == base && so == 0 && (it.b == VNONE || type_bytes(b.type_of(it.b), ptr) <= ptr) {
                            // Writing only the data pointer field leaves len/cap untouched.
                        } else if sb == base {
                            loop_ok = false;
                            break;
                        } else {
                            // Any other store must be provably disjoint from stack slot `base_slot`.
                            let mut root = it.a;
                            let mut hops: u32 = 0;
                            while hops < 8 && root != VNONE && (root & (VPARAM | VFLAG)) == 0 && b.insts[root as usize].op == O_PTRADD {
                                root = b.insts[root as usize].a;
                                hops += 1;
                            }
                            let disjoint = if root != VNONE && (root & (VPARAM | VFLAG)) == 0 {
                                let rt = b.insts[root as usize];
                                rt.op == O_LOAD || rt.op == O_SLOTADDR && rt.a != base_slot
                            } else {
                                (root & (VPARAM | VFLAG)) == VPARAM
                            };
                            if !disjoint {
                                loop_ok = false;
                                break;
                            }
                        }
                    }
                }
                if !loop_ok {
                    break;
                }
            }
            if !loop_ok {
                continue;
            }
            if !self.prove_nofull_base(b, ptr, base, base_slot, p, bounds[0..n_bounds], dpre, dpost) {
                continue;
            }
            let kb = b.blocks[k as usize];
            b.insts[(kb.start + kb.len - 1) as usize] = Inst {
                op: O_JMP,
                ty: T_NONE,
                aux: 0,
                a: fast_ed,
                b: VNONE,
                c: VNONE,
            };
            return true;
        }
        return false;
    }

    const fn is_known_nonzero(b: &Body, p: u32, d: Value) bool {
        if d == VNONE {
            return false;
        }
        if is_const(b, d) {
            return raw_const(b, d) != 0;
        }
        if (d & (VPARAM | VFLAG)) == 0 {
            let dt = b.insts[d as usize];
            if dt.op == O_OR && (is_const(b, dt.a) && raw_const(b, dt.a) != 0 || is_const(b, dt.b) && raw_const(b, dt.b) != 0) {
                return true;
            }
            if dt.op == O_SELECT && is_const(b, dt.b) && raw_const(b, dt.b) != 0 && is_const(b, dt.c) && raw_const(
                b,
                dt.c,
            ) != 0 {
                return true;
            }
        }
        let mut cur = p;
        for _ in 0..16u32 {
            let bc = b.blocks[cur as usize];
            for i in bc.start..bc.start + bc.len - 1 {
                let t = b.insts[i as usize];
                if (t.op == O_UDIV || t.op == O_UREM || t.op == O_SDIV || t.op == O_SREM) && t.b == d {
                    return true;
                }
            }
            let pr = LoopOpt::sole_pred(b, cur);
            if pr == NONE {
                break;
            }
            let tp = term(b, pr);
            if tp.op == O_BR && tp.a != VNONE && (tp.a & (VPARAM | VFLAG)) == 0 {
                let cmp = b.insts[tp.a as usize];
                if cmp.op == O_ICMP {
                    let take_t = b.edge_target(tp.b) == cur;
                    let cc = ast::pick(take_t, cmp.aux, opposite(cmp.aux));
                    let dbits = type_bits(b.type_of(d), 8);
                    if cmp.a == d && is_const(b, cmp.b) {
                        let cv = raw_const(b, cmp.b);
                        let sv = sign_extend(cv, dbits);
                        if cc == C_NE && cv == 0 || cc == C_UGT && cv == 0 || cc == C_UGE && cv >= 1 || cc == C_SGT && sv >= 0 || cc == C_SGE && sv >= 1 {
                            return true;
                        }
                    } else if cmp.b == d && is_const(b, cmp.a) {
                        let cv = raw_const(b, cmp.a);
                        let sv = sign_extend(cv, dbits);
                        if cc == C_NE && cv == 0 || cc == C_ULT && cv == 0 || cc == C_ULE && cv >= 1 || cc == C_SLT && sv >= 0 || cc == C_SLE && sv >= 1 {
                            return true;
                        }
                    }
                }
            }
            cur = pr;
        }
        return false;
    }

    fn emit_gm_preheader(b: &mut Body, ty: u8, d: Value, from: u32) (Value, Value, Value) {
        let w = type_bits(ty, 8) as u64;
        let c0 = b.push_at(iconst_of(ty, 0), from);
        let c1 = b.push_at(iconst_of(ty, 1), from);
        let cw = b.push_at(iconst_of(ty, w), from);
        let dm1 = b.push_at(bin(O_SUB, ty, d, c1), from);
        let is1 = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: dm1, b: c0, c: 0 }, from);
        let dm1_nz = b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: is1, b: c1, c: dm1 }, from);
        let lz = b.push_at(Inst { op: O_CLZ, ty: ty, aux: CNT_NONZERO, a: dm1_nz, b: VNONE, c: VNONE }, from);
        let l_nz = b.push_at(bin(O_SUB, ty, cw, lz), from);
        let sh1 = b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: is1, b: c0, c: c1 }, from);
        let sh2_nz = b.push_at(bin(O_SUB, ty, l_nz, c1), from);
        let sh2 = b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: is1, b: c0, c: sh2_nz }, from);
        let pow_half = b.push_at(bin(O_SHL, ty, c1, sh2_nz), from);
        let pow_l = b.push_at(bin(O_SHL, ty, pow_half, c1), from);
        let rem_nz = b.push_at(bin(O_SUB, ty, pow_l, d), from);
        let rem_hi = b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: is1, b: c0, c: rem_nz }, from);
        if ty == T_I32 {
            let r64 = b.push_at(Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: rem_hi, b: VNONE, c: VNONE }, from);
            let c32 = b.push_at(iconst_of(T_I64, 32), from);
            let num64 = b.push_at(bin(O_SHL, T_I64, r64, c32), from);
            let d64 = b.push_at(Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: d, b: VNONE, c: VNONE }, from);
            let q64 = b.push_at(bin(O_UDIV, T_I64, num64, d64), from);
            let q32 = b.push_at(Inst { op: O_TRUNC, ty: T_I32, aux: 0, a: q64, b: VNONE, c: VNONE }, from);
            let m = b.push_at(bin(O_ADD, T_I32, q32, c1), from);
            return (m, sh1, sh2);
        }
        let s = b.push_at(Inst { op: O_CLZ, ty: T_I64, aux: CNT_NONZERO, a: d, b: VNONE, c: VNONE }, from);
        let vn = b.push_at(bin(O_SHL, T_I64, d, s), from);
        let c32 = b.push_at(iconst_of(T_I64, 32), from);
        let cmask = b.push_at(iconst_of(T_I64, 0xFFFFFFFFu64), from);
        let cbase = b.push_at(iconst_of(T_I64, 0x100000000u64), from);
        let vn1 = b.push_at(bin(O_LSHR, T_I64, vn, c32), from);
        let vn0 = b.push_at(bin(O_AND, T_I64, vn, cmask), from);
        let un32 = b.push_at(bin(O_SHL, T_I64, rem_hi, s), from);
        let q1_0 = b.push_at(bin(O_UDIV, T_I64, un32, vn1), from);
        let p1_0 = b.push_at(bin(O_MUL, T_I64, q1_0, vn1), from);
        let r1_0 = b.push_at(bin(O_SUB, T_I64, un32, p1_0), from);
        let ge1a = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: q1_0, b: cbase, c: 0 }, from);
        let lhs1a = b.push_at(bin(O_MUL, T_I64, q1_0, vn0), from);
        let rhs1a = b.push_at(bin(O_SHL, T_I64, r1_0, c32), from);
        let gt1a = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: lhs1a, b: rhs1a, c: 0 }, from);
        let adj1a = b.push_at(bin(O_OR, T_I8, ge1a, gt1a), from);
        let sub1a = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: adj1a, b: c1, c: c0 }, from);
        let add1a = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: adj1a, b: vn1, c: c0 }, from);
        let q1_1 = b.push_at(bin(O_SUB, T_I64, q1_0, sub1a), from);
        let r1_1 = b.push_at(bin(O_ADD, T_I64, r1_0, add1a), from);
        let lt1b = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: r1_1, b: cbase, c: 0 }, from);
        let ge1b = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: q1_1, b: cbase, c: 0 }, from);
        let lhs1b = b.push_at(bin(O_MUL, T_I64, q1_1, vn0), from);
        let rhs1b = b.push_at(bin(O_SHL, T_I64, r1_1, c32), from);
        let gt1b = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: lhs1b, b: rhs1b, c: 0 }, from);
        let or1b = b.push_at(bin(O_OR, T_I8, ge1b, gt1b), from);
        let adj1b = b.push_at(bin(O_AND, T_I8, lt1b, or1b), from);
        let sub1b = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: adj1b, b: c1, c: c0 }, from);
        let q1 = b.push_at(bin(O_SUB, T_I64, q1_1, sub1b), from);
        let un32_hi = b.push_at(bin(O_SHL, T_I64, un32, c32), from);
        let q1_vn = b.push_at(bin(O_MUL, T_I64, q1, vn), from);
        let un21 = b.push_at(bin(O_SUB, T_I64, un32_hi, q1_vn), from);
        let q0_0 = b.push_at(bin(O_UDIV, T_I64, un21, vn1), from);
        let p0_0 = b.push_at(bin(O_MUL, T_I64, q0_0, vn1), from);
        let r0_0 = b.push_at(bin(O_SUB, T_I64, un21, p0_0), from);
        let ge0a = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: q0_0, b: cbase, c: 0 }, from);
        let lhs0a = b.push_at(bin(O_MUL, T_I64, q0_0, vn0), from);
        let rhs0a = b.push_at(bin(O_SHL, T_I64, r0_0, c32), from);
        let gt0a = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: lhs0a, b: rhs0a, c: 0 }, from);
        let adj0a = b.push_at(bin(O_OR, T_I8, ge0a, gt0a), from);
        let sub0a = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: adj0a, b: c1, c: c0 }, from);
        let add0a = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: adj0a, b: vn1, c: c0 }, from);
        let q0_1 = b.push_at(bin(O_SUB, T_I64, q0_0, sub0a), from);
        let r0_1 = b.push_at(bin(O_ADD, T_I64, r0_0, add0a), from);
        let lt0b = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: r0_1, b: cbase, c: 0 }, from);
        let ge0b = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: q0_1, b: cbase, c: 0 }, from);
        let lhs0b = b.push_at(bin(O_MUL, T_I64, q0_1, vn0), from);
        let rhs0b = b.push_at(bin(O_SHL, T_I64, r0_1, c32), from);
        let gt0b = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: lhs0b, b: rhs0b, c: 0 }, from);
        let or0b = b.push_at(bin(O_OR, T_I8, ge0b, gt0b), from);
        let adj0b = b.push_at(bin(O_AND, T_I8, lt0b, or0b), from);
        let sub0b = b.push_at(Inst { op: O_SELECT, ty: T_I64, aux: 0, a: adj0b, b: c1, c: c0 }, from);
        let q0 = b.push_at(bin(O_SUB, T_I64, q0_1, sub0b), from);
        let q1_sh = b.push_at(bin(O_SHL, T_I64, q1, c32), from);
        let q64 = b.push_at(bin(O_OR, T_I64, q1_sh, q0), from);
        let m = b.push_at(bin(O_ADD, T_I64, q64, c1), from);
        return (m, sh1, sh2);
    }

    // Rewrites every `O_UDIV`/`O_UREM` by divisor `d` inside `target_blocks` to Granlund-Montgomery
    // multiply-high-and-shift sequences using precomputed `(m, sh1, sh2)`, CSE-ing shared quotients per block
    // and remapping all SSA uses across the entire body.
    fn rewrite_div_in_blocks(
        self: &mut Self,
        b: &mut Body,
        target_blocks: []u32,
        ty: u8,
        d: Value,
        m: Value,
        sh1: Value,
        sh2: Value,
    ) {
        let orig_ni = b.insts.len();
        let mut rmap = Vector::<Value>::with_capacity(orig_ni);
        fill(&mut rmap, orig_ni, VNONE);
        let mut seen_x = Vector::<Value>::new();
        let mut seen_q = Vector::<Value>::new();
        for bi in 0..target_blocks.len() {
            let k = target_blocks[bi];
            let bk = b.blocks[k as usize];
            let mut has_div = false;
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if (t.op == O_UDIV || t.op == O_UREM) && t.ty == ty && t.b == d {
                    has_div = true;
                    break;
                }
            }
            if !has_div {
                continue;
            }
            seen_x.truncate(0);
            seen_q.truncate(0);
            let new_start = b.insts.len() as u32;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if (t.op == O_UDIV || t.op == O_UREM) && t.ty == ty && t.b == d {
                    let mut x = t.a;
                    if (x & (VPARAM | VFLAG)) == 0 && x as usize < orig_ni && rmap[x as usize] != VNONE {
                        x = rmap[x as usize];
                    }
                    let mut q = VNONE;
                    for si in 0..seen_x.len() {
                        if seen_x[si] == x {
                            q = seen_q[si];
                            break;
                        }
                    }
                    if q == VNONE {
                        let t_hi = b.push_at(Inst { op: O_MULHU, ty: ty, aux: 0, a: x, b: m, c: VNONE }, i);
                        let diff = b.push_at(bin(O_SUB, ty, x, t_hi), i);
                        let half = b.push_at(bin(O_LSHR, ty, diff, sh1), i);
                        let sum = b.push_at(bin(O_ADD, ty, half, t_hi), i);
                        q = b.push_at(bin(O_LSHR, ty, sum, sh2), i);
                        seen_x.push(x);
                        seen_q.push(q);
                    }
                    let res = if t.op == O_UDIV {
                        q
                    } else {
                        let prod = b.push_at(bin(O_MUL, ty, q, d), i);
                        b.push_at(bin(O_SUB, ty, x, prod), i)
                    };
                    rmap[i as usize] = res;
                } else {
                    let ni = b.push_at(t, i);
                    rmap[i as usize] = ni;
                }
            }
            let new_len = b.insts.len() as u32 - new_start;
            b.blocks.index_mut(k as usize).start = new_start;
            b.blocks.index_mut(k as usize).len = new_len;
            while self.owner.len() < b.insts.len() {
                self.owner.push(k);
            }
        }
        let map_v = |v: Value| {
            if v == VNONE || (v & VPARAM) != 0 {
                return v;
            }
            let raw = v & ~VFLAG;
            if raw as usize < orig_ni && rmap[raw as usize] != VNONE {
                return rmap[raw as usize] | v & VFLAG;
            }
            return v;
        };
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let mut t = b.insts[i as usize];
                let f = op_form(t.op);
                if lv::operand_a(f) {
                    t.a = map_v(t.a);
                }
                if lv::operand_b(f) {
                    t.b = map_v(t.b);
                }
                if lv::operand_c(f) {
                    t.c = map_v(t.c);
                }
                if f == F_CALL || f == F_CALLIND {
                    let mut ch = false;
                    for q in 0..t.aux as u32 {
                        let a = b.pool[(t.c + q) as usize];
                        if map_v(a) != a {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for q in 0..t.aux as u32 {
                            let a = map_v(b.pool[(t.c + q) as usize]);
                            b.pool.push(a);
                        }
                        t.c = at;
                    }
                } else if f == F_VOP || f == F_ASM {
                    let mut ch = false;
                    for q in 0..t.b {
                        let a = b.pool[(t.a + q) as usize];
                        if map_v(a) != a {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        let at = b.pool.len() as u32;
                        for q in 0..t.b {
                            let a = map_v(b.pool[(t.a + q) as usize]);
                            b.pool.push(a);
                        }
                        t.a = at;
                    }
                }
                if f == F_JMP {
                    let e0 = t.a;
                    let mut ch = false;
                    for q in 0..b.edge_nargs(e0) {
                        if map_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                            ch = true;
                            break;
                        }
                    }
                    if ch {
                        self.args.truncate(0);
                        for q in 0..b.edge_nargs(e0) {
                            self.args.push(map_v(b.edge_arg(e0, q)));
                        }
                        t.a = b.edge(b.edge_target(e0), &self.args);
                    }
                } else if f == F_BR {
                    for side in 0..2u32 {
                        let e0 = ast::pick(side == 0, t.b, t.c);
                        let mut ch = false;
                        for q in 0..b.edge_nargs(e0) {
                            if map_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                                ch = true;
                                break;
                            }
                        }
                        if ch {
                            self.args.truncate(0);
                            for q in 0..b.edge_nargs(e0) {
                                self.args.push(map_v(b.edge_arg(e0, q)));
                            }
                            let ne = b.edge(b.edge_target(e0), &self.args);
                            if side == 0 {
                                t.b = ne;
                            } else {
                                t.c = ne;
                            }
                        }
                    }
                } else if f == F_SWITCH {
                    let nc = t.aux as u32 + 1;
                    let mut any_ch = false;
                    for si in 0..nc {
                        let e0 = b.switch_edge(t, si);
                        for q in 0..b.edge_nargs(e0) {
                            if map_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                                any_ch = true;
                                break;
                            }
                        }
                        if any_ch {
                            break;
                        }
                    }
                    if any_ch {
                        let mut new_edges = Vector::<u32>::with_capacity(nc as usize);
                        for si in 0..nc {
                            let e0 = b.switch_edge(t, si);
                            let mut ch = false;
                            for q in 0..b.edge_nargs(e0) {
                                if map_v(b.edge_arg(e0, q)) != b.edge_arg(e0, q) {
                                    ch = true;
                                    break;
                                }
                            }
                            if ch {
                                self.args.truncate(0);
                                for q in 0..b.edge_nargs(e0) {
                                    self.args.push(map_v(b.edge_arg(e0, q)));
                                }
                                new_edges.push(b.edge(b.edge_target(e0), &self.args));
                            } else {
                                new_edges.push(e0);
                            }
                        }
                        let at = b.pool.len() as u32;
                        for si in 0..nc {
                            b.pool.push(new_edges[si as usize]);
                        }
                        t.c = at;
                    }
                }
                b.insts[i as usize] = t;
            }
        }
    }

    // Hoists runtime-invariant unsigned integer division/remainder (`O_UDIV`/`O_UREM`) out of hot loops
    // by computing Granlund-Montgomery reciprocal constants in the preheader (in-place when `d != 0` and
    // trips >= 8 are known, or via a versioned trip-count/non-zero guard otherwise).
    pub(module) fn hoist_div_reciprocal(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        u: u32,
        dpre: []u32,
        dpost: []u32,
    ) u32 {
        let hb = b.blocks[h as usize];
        if (hb.flags & (BLOCK_COLD | BLOCK_EPI)) != 0 {
            return 0;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return 0;
        }
        let mut d = VNONE;
        let mut d_ty: u8 = T_NONE;
        let mut total_insts: u32 = 0;
        for li_b in 0..self.lblocks.len() {
            let k = self.lblocks[li_b];
            let bk = b.blocks[k as usize];
            total_insts += bk.len;
            if d != VNONE {
                continue;
            }
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if (t.op == O_UDIV || t.op == O_UREM) && (t.ty == T_I32 || t.ty == T_I64) && !self.defined_in(t.b) && !is_const(
                    b,
                    t.b,
                ) && self.defined_in(t.a) {
                    d = t.b;
                    d_ty = t.ty;
                    break;
                }
            }
        }
        if d == VNONE {
            return 0;
        }
        for k in 0..b.blocks.len() as u32 {
            if k == p || self.inl[k as usize] {
                continue;
            }
            let tk = term(b, k);
            for ei in 0..edge_count(tk) {
                if b.edge_target(edge_of(b, tk, ei)) == h {
                    return 0;
                }
            }
        }
        let known_nz = LoopOpt::is_known_nonzero(b, p, d);
        let mut const_trips = self.trip(b, ptr, h, p, u, h);
        if const_trips == 0 && u != h {
            const_trips = self.trip(b, ptr, h, p, u, u);
        }
        if const_trips != 0 && const_trips < 8 {
            return 0;
        }
        if const_trips >= 8 && known_nz {
            let pb = b.blocks[p as usize];
            let p_term = pb.start + pb.len - 1;
            let entry_ed = tp.a;
            let p_rec = b.blocks.len() as u32;
            let p_start = b.insts.len() as u32;
            let (m, sh1, sh2) = LoopOpt::emit_gm_preheader(b, d_ty, d, p_term);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: entry_ed, b: VNONE, c: VNONE }, p_term);
            b.blocks.push(
                Block {
                    start: p_start,
                    len: b.insts.len() as u32 - p_start,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            self.proxy.push(self.proxy[p as usize]);
            while self.owner.len() < b.insts.len() {
                self.owner.push(p_rec);
            }
            let no_vals: []Value = [];
            let e_p_rec = b.edge(p_rec, no_vals);
            b.insts[p_term as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p_rec, b: VNONE, c: VNONE };
            let mut tgt = Vector::<u32>::with_capacity(self.lblocks.len());
            for x in 0..self.lblocks.len() {
                tgt.push(self.lblocks[x]);
            }
            self.rewrite_div_in_blocks(b, &tgt, d_ty, d, m, sh1, sh2);
            return 1;
        }
        if self.lblocks.len() > 8 || total_insts > 48 {
            return 0;
        }
        let mut sym_ok = false;
        let mut sym_ty: u8 = T_NONE;
        let mut sym_lo = VNONE;
        let mut sym_hi = VNONE;
        if const_trips == 0 {
            let ps = hb.param_start;
            let np = hb.param_len as u32;
            let entry_ed = tp.a;
            let tu = term(b, u);
            let mut back_ed = NONE;
            for ei in 0..edge_count(tu) {
                let ed = edge_of(b, tu, ei);
                if b.edge_target(ed) == h {
                    if back_ed != NONE {
                        return 0;
                    }
                    back_ed = ed;
                }
            }
            if back_ed == NONE {
                return 0;
            }
            for pass in 0..2u32 {
                let is_top = pass == 0;
                let cmp_blk = ast::pick(is_top, h, u);
                let tcmp = term(b, cmp_blk);
                if tcmp.op != O_BR || tcmp.a == VNONE || (tcmp.a & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let in_t = self.inl[b.edge_target(tcmp.b) as usize];
                let in_f = self.inl[b.edge_target(tcmp.c) as usize];
                if in_t == in_f {
                    continue;
                }
                let cmp = b.insts[tcmp.a as usize];
                if cmp.op != O_ICMP {
                    continue;
                }
                let cc0 = ast::pick(in_t, cmp.aux, opposite(cmp.aux));
                for q in 0..np {
                    let pv = VPARAM | ps + q;
                    let ty = b.params[(ps + q) as usize];
                    if ty != T_I32 && ty != T_I64 {
                        continue;
                    }
                    let nx = b.edge_arg(back_ed, q);
                    let i0 = b.edge_arg(entry_ed, q);
                    if i0 == VNONE || self.defined_in(i0) {
                        continue;
                    }
                    let is_up = LoopOpt::is_inc_one(b, nx, pv);
                    let is_dn = !is_up && nx != VNONE && (nx & (VPARAM | VFLAG)) == 0 && (b.insts[nx as usize].op == O_SUB || b.insts[nx as usize].op == O_SUBO) && b.insts[nx as usize].a == pv && is_const(
                        b,
                        b.insts[nx as usize].b,
                    ) && raw_const(b, b.insts[nx as usize].b) == 1;
                    if !is_up && !is_dn {
                        continue;
                    }
                    let lhs = ast::pick(is_top, pv, nx);
                    let (cc, rhs) = if cmp.a == lhs {
                        (cc0, cmp.b)
                    } else if cmp.b == lhs {
                        (
                            ast::pick(
                                cc0 == C_UGT,
                                C_ULT,
                                ast::pick(cc0 == C_ULT, C_UGT, ast::pick(cc0 == C_NE, C_NE, 255u16)),
                            ),
                            cmp.a
                        )
                    } else {
                        (255u16, VNONE)
                    };
                    if rhs == VNONE || self.defined_in(rhs) {
                        continue;
                    }
                    if is_up && (cc == C_ULT || cc == C_NE) {
                        sym_ok = true;
                        sym_ty = ty;
                        sym_lo = i0;
                        sym_hi = rhs;
                        break;
                    } else if is_dn && (cc == C_UGT || cc == C_NE) {
                        sym_ok = true;
                        sym_ty = ty;
                        sym_lo = rhs;
                        sym_hi = i0;
                        break;
                    }
                }
                if sym_ok {
                    break;
                }
            }
            if !sym_ok {
                return 0;
            }
        }
        if !self.close(b, h, dpre, dpost) {
            return 0;
        }
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        fill(&mut self.bmap, b.blocks.len(), NONE);
        for x in 0..nl {
            self.bmap[self.lblocks[x as usize] as usize] = first + x;
        }
        let hc = first + self.lpos(h);
        self.copy(b, h, hc);
        let gb = b.blocks.len() as u32;
        let g_ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let g_start = b.insts.len() as u32;
        let from_i = hb.start;
        let mut gv = VNONE;
        if const_trips == 0 {
            let c8 = b.push_at(iconst_of(sym_ty, 8), from_i);
            if is_const(b, sym_lo) && raw_const(b, sym_lo) == 0 {
                gv = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: sym_hi, b: c8, c: 0 }, from_i);
            } else {
                let lt = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: sym_lo, b: sym_hi, c: 0 }, from_i);
                let diff = b.push_at(bin(O_SUB, sym_ty, sym_hi, sym_lo), from_i);
                let ge8 = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: diff, b: c8, c: 0 }, from_i);
                gv = b.push_at(bin(O_AND, T_I8, lt, ge8), from_i);
            }
        }
        if !known_nz {
            let z = b.push_at(iconst_of(d_ty, 0), from_i);
            let nz = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: d, b: z, c: 0 }, from_i);
            gv = if gv == VNONE {
                nz
            } else {
                b.push_at(bin(O_AND, T_I8, gv, nz), from_i)
            };
        }
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | g_ps + q);
        }
        let p_rec = gb + 1;
        let p_slow = gb + 2;
        let ein = b.edge(p_rec, &self.args);
        let eout = b.edge(p_slow, &self.args);
        let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: gv, b: ein, c: eout }, from_i);
        let g_len = b.insts.len() as u32 - g_start;
        b.blocks.push(Block { start: g_start, len: g_len, param_start: g_ps, param_len: hb.param_len, flags: hb.flags });
        push_count(b, p);
        for _ in 0..g_len {
            self.owner.push(gb);
        }
        for _ in 0..hb.param_len {
            self.powner.push(gb);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        let r_ps = b.params.len() as u32;
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
            self.args.push(VPARAM | r_ps + q);
        }
        let r_start = b.insts.len() as u32;
        let (m, sh1, sh2) = LoopOpt::emit_gm_preheader(b, d_ty, d, from_i);
        let e_rec_hc = b.edge(hc, &self.args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_rec_hc, b: VNONE, c: VNONE }, from_i);
        let r_len = b.insts.len() as u32 - r_start;
        b.blocks.push(Block { start: r_start, len: r_len, param_start: r_ps, param_len: hb.param_len, flags: hb.flags });
        push_count(b, p);
        for _ in 0..r_len {
            self.owner.push(p_rec);
        }
        for _ in 0..hb.param_len {
            self.powner.push(p_rec);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        self.jump_block(b, h, h, p);
        b.blocks.index_mut(p_slow as usize).flags |= BLOCK_UNLIKELY | BLOCK_COLD;
        b.blocks.index_mut(h as usize).flags |= BLOCK_COLD | BLOCK_NOVEC;
        let pe = term(b, p).a;
        b.pool[pe as usize] = gb;
        let mut tgt = Vector::<u32>::with_capacity(nl as usize);
        for x in 0..nl {
            tgt.push(first + x);
        }
        self.rewrite_div_in_blocks(b, &tgt, d_ty, d, m, sh1, sh2);
        return 2;
    }

    const fn is_known_pos_diff(b: &Body, pre: u32, k_val: Value) bool {
        if k_val == VNONE || (k_val & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let kt = b.insts[k_val as usize];
        let all1 = mask_of(type_bits(kt.ty, 8));
        let (hi_v, lo_v, lo_is_one) = if kt.op == O_SUB {
            (kt.a, kt.b, is_const(b, kt.b) && raw_const(b, kt.b) == 1)
        } else if kt.op == O_ADD && is_const(b, kt.b) && raw_const(b, kt.b) == all1 {
            (kt.a, VNONE, true)
        } else if kt.op == O_ADD && is_const(b, kt.a) && raw_const(b, kt.a) == all1 {
            (kt.b, VNONE, true)
        } else {
            return false;
        };
        let mut cur = pre;
        for _ in 0..4 {
            let mut pred = NONE;
            let mut npreds: u32 = 0;
            let mut cond = VNONE;
            let mut holds = false;
            for j in 0..b.blocks.len() as u32 {
                let tj = term(b, j);
                if tj.op == O_JMP && b.edge_target(tj.a) == cur {
                    npreds += 1;
                    pred = j;
                } else if tj.op == O_BR {
                    let tb = b.edge_target(tj.b);
                    let tc = b.edge_target(tj.c);
                    if tb == cur && tc != cur {
                        npreds += 1;
                        pred = j;
                        cond = tj.a;
                        holds = true;
                    } else if tc == cur && tb != cur {
                        npreds += 1;
                        pred = j;
                        cond = tj.a;
                        holds = false;
                    } else if tb == cur && tc == cur {
                        npreds += 2;
                    }
                }
            }
            if npreds != 1 || pred == NONE {
                return false;
            }
            if cond != VNONE && (cond & (VPARAM | VFLAG)) == 0 && b.insts[cond as usize].op == O_ICMP {
                let cm = b.insts[cond as usize];
                let cc = ast::pick(holds, cm.aux, opposite(cm.aux));
                if lo_v != VNONE {
                    if cc == C_ULT && cm.a == lo_v && cm.b == hi_v || cc == C_UGT && cm.a == hi_v && cm.b == lo_v {
                        return true;
                    }
                }
                if lo_is_one {
                    if cm.a == hi_v && is_const(b, cm.b) {
                        let c = raw_const(b, cm.b);
                        if cc == C_UGT && c >= 1 || cc == C_UGE && c >= 2 {
                            return true;
                        }
                    } else if cm.b == hi_v && is_const(b, cm.a) {
                        let c = raw_const(b, cm.a);
                        if cc == C_ULT && c >= 1 || cc == C_ULE && c >= 2 {
                            return true;
                        }
                    }
                }
            }
            cur = pred;
        }
        return false;
    }

    pub(module) const fn half_range_apart(self: &Self, b: &Body, vn0: Value, k_val: Value) bool {
        if vn0 == VNONE || k_val == VNONE {
            return false;
        }
        let mut vn = vn0;
        let mut guarded_k_nz = false;
        if (vn & (VPARAM | VFLAG)) == 0 && b.insts[vn as usize].op == O_SELECT {
            let st = b.insts[vn as usize];
            let c_z = is_const(b, st.c) && raw_const(b, st.c) == 0;
            let b_z = is_const(b, st.b) && raw_const(b, st.b) == 0;
            if c_z || b_z {
                let take_t = c_z;
                vn = ast::pick(c_z, st.b, st.c);
                if st.a != VNONE && (st.a & (VPARAM | VFLAG)) == 0 && b.insts[st.a as usize].op == O_ICMP {
                    let cm = b.insts[st.a as usize];
                    let cc = ast::pick(take_t, cm.aux, opposite(cm.aux));
                    let (lo_v, hi_v) = if cc == C_ULT {
                        (cm.a, cm.b)
                    } else if cc == C_UGT {
                        (cm.b, cm.a)
                    } else {
                        (VNONE, VNONE)
                    };
                    if lo_v != VNONE {
                        if is_const(b, lo_v) && raw_const(b, lo_v) == 0 && hi_v == k_val {
                            guarded_k_nz = true;
                        } else if (k_val & (VPARAM | VFLAG)) == 0 && b.insts[k_val as usize].op == O_SUB && b.insts[k_val as usize].a == hi_v && b.insts[k_val as usize].b == lo_v {
                            guarded_k_nz = true;
                        }
                    }
                }
            }
        }
        if is_const(b, vn) && is_const(b, k_val) {
            let n = raw_const(b, vn);
            let k = raw_const(b, k_val);
            return n == 0 || n as u128 * 2 <= k as u128 + 1;
        }
        if (vn & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let nt = b.insts[vn as usize];
        if nt.op == O_ADD {
            let half = if is_const(b, nt.b) && raw_const(b, nt.b) == 1 {
                nt.a
            } else if is_const(b, nt.a) && raw_const(b, nt.a) == 1 {
                nt.b
            } else {
                VNONE
            };
            if half != VNONE && (half & (VPARAM | VFLAG)) == 0 {
                let ht = b.insts[half as usize];
                if ht.op == O_LSHR && is_const(b, ht.b) && raw_const(b, ht.b) == 1 && (ht.a & (VPARAM | VFLAG)) == 0 {
                    let dt = b.insts[ht.a as usize];
                    let all1 = mask_of(type_bits(dt.ty, 8));
                    let mut is_km1 = dt.op == O_SUB && dt.a == k_val && is_const(b, dt.b) && raw_const(b, dt.b) == 1 || dt.op == O_ADD && (dt.a == k_val && is_const(
                        b,
                        dt.b,
                    ) && raw_const(b, dt.b) == all1 || dt.b == k_val && is_const(b, dt.a) && raw_const(b, dt.a) == all1);
                    if !is_km1 && (k_val & (VPARAM | VFLAG)) == 0 {
                        let kt = b.insts[k_val as usize];
                        let kx = if kt.op == O_SUB && is_const(b, kt.b) && raw_const(b, kt.b) == 1 {
                            kt.a
                        } else if kt.op == O_ADD && is_const(b, kt.b) && raw_const(b, kt.b) == all1 {
                            kt.a
                        } else if kt.op == O_ADD && is_const(b, kt.a) && raw_const(b, kt.a) == all1 {
                            kt.b
                        } else {
                            VNONE
                        };
                        if kx != VNONE {
                            let m2 = all1 - 1;
                            is_km1 = dt.op == O_SUB && dt.a == kx && is_const(b, dt.b) && raw_const(b, dt.b) == 2 || dt.op == O_ADD && (dt.a == kx && is_const(
                                b,
                                dt.b,
                            ) && raw_const(b, dt.b) == m2 || dt.b == kx && is_const(b, dt.a) && raw_const(b, dt.a) == m2);
                        }
                    }
                    if is_km1 && (guarded_k_nz || self.vpre != NONE && (LoopOpt::is_known_nonzero(b, self.vpre, k_val) || LoopOpt::is_known_pos_diff(
                        b,
                        self.vpre,
                        k_val,
                    ))) {
                        return true;
                    }
                }
            }
        }
        let n_src = if nt.op == O_LSHR && is_const(b, nt.b) && raw_const(b, nt.b) == 1 || nt.op == O_UDIV && is_const(
            b,
            nt.b,
        ) && raw_const(b, nt.b) == 2 {
            nt.a
        } else {
            VNONE
        };
        if n_src != VNONE {
            if n_src == k_val {
                return true;
            }
            if (k_val & (VPARAM | VFLAG)) == 0 {
                let kt = b.insts[k_val as usize];
                if kt.op == O_SUB && kt.a == n_src && is_const(b, kt.b) && raw_const(b, kt.b) == 1 {
                    return true;
                }
                if kt.op == O_ADD && (kt.a == n_src && is_const(b, kt.b) && raw_const(b, kt.b) == mask_of(
                    type_bits(kt.ty, 8),
                ) || kt.b == n_src && is_const(b, kt.a) && raw_const(b, kt.a) == mask_of(type_bits(kt.ty, 8))) {
                    return true;
                }
            }
        }
        return false;
    }

    // Normalizes a two-pointer converging loop (`while i < j { ...; i += 1; j -= 1; }`) into a
    // canonical single-counter loop `k in 0..trips` (`trips = (j0 - i0 + 1) / 2` when `i0 < j0`),
    // exposing unit-stride induction variables and reverse-index addressing for vectorization and BCE.
    pub(module) fn normalize_converging(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        if u == h || self.lblocks.len() < 2 {
            return false;
        }
        let hb = b.blocks[h as usize];
        if hb.len != 2 || hb.param_len < 2 {
            return false;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let entry_ed = tp.a;
        let cmp_i = hb.start;
        let br_i = hb.start + 1;
        let cmp = b.insts[cmp_i as usize];
        let hbr = b.insts[br_i as usize];
        if cmp.op != O_ICMP || hbr.op != O_BR || hbr.a != cmp_i {
            return false;
        }
        if b.edge_nargs(hbr.b) != 0 || b.edge_nargs(hbr.c) != 0 {
            return false;
        }
        let tb = b.edge_target(hbr.b);
        let tc = b.edge_target(hbr.c);
        let in_b = self.inl[tb as usize] && tb != h;
        let in_c = self.inl[tc as usize] && tc != h;
        if in_b == in_c {
            return false;
        }
        let body_blk = ast::pick(in_b, tb, tc);
        let e_in = ast::pick(in_b, hbr.b, hbr.c);
        let e_out = ast::pick(in_b, hbr.c, hbr.b);
        let cc = ast::pick(in_b, cmp.aux, opposite(cmp.aux));
        let (pv_i, pv_j) = if cc == C_ULT {
            (cmp.a, cmp.b)
        } else if cc == C_UGT {
            (cmp.b, cmp.a)
        } else {
            return false;
        };
        let old_ps = hb.param_start;
        let old_np = hb.param_len as u32;
        if (pv_i & (VPARAM | VFLAG)) != VPARAM || (pv_j & (VPARAM | VFLAG)) != VPARAM || pv_i == pv_j {
            return false;
        }
        let ri = pv_i & ~VPARAM;
        let rj = pv_j & ~VPARAM;
        if ri < old_ps || ri >= old_ps + old_np || rj < old_ps || rj >= old_ps + old_np {
            return false;
        }
        let q_i = ri - old_ps;
        let q_j = rj - old_ps;
        let ty = b.params[ri as usize];
        if ty != b.params[rj as usize] || ty != T_I32 && ty != T_I64 {
            return false;
        }
        let i0 = b.edge_arg(entry_ed, q_i);
        let j0 = b.edge_arg(entry_ed, q_j);
        if i0 == VNONE || j0 == VNONE || self.defined_in(i0) || self.defined_in(j0) {
            return false;
        }
        let mut back_ed = NONE;
        for k in 0..b.blocks.len() as u32 {
            if k == p {
                continue;
            }
            let tk = term(b, k);
            for ei in 0..edge_count(tk) {
                let ed = edge_of(b, tk, ei);
                if b.edge_target(ed) == h {
                    if !self.inl[k as usize] || k != u || back_ed != NONE {
                        return false;
                    }
                    back_ed = ed;
                }
            }
        }
        if back_ed == NONE {
            return false;
        }
        let nx_i = b.edge_arg(back_ed, q_i);
        let nx_j = b.edge_arg(back_ed, q_j);
        if nx_i == VNONE || nx_j == VNONE || (nx_i & (VPARAM | VFLAG)) != 0 || (nx_j & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let nti = b.insts[nx_i as usize];
        let ntj = b.insts[nx_j as usize];
        let ok_i = (nti.op == O_ADD || nti.op == O_ADDO && (nti.aux & OV_SIGNED) == 0) && (nti.a == pv_i && is_const(
            b,
            nti.b,
        ) && raw_const(b, nti.b) == 1 || nti.b == pv_i && is_const(b, nti.a) && raw_const(b, nti.a) == 1);
        let ok_j = (ntj.op == O_SUB || ntj.op == O_SUBO && (ntj.aux & OV_SIGNED) == 0) && ntj.a == pv_j && is_const(
            b,
            ntj.b,
        ) && raw_const(b, ntj.b) == 1;
        if !ok_i || !ok_j {
            return false;
        }
        let mut need_i_val = false;
        let mut need_j_val = false;
        let mut need_ridx = false;
        let mut need_ovf_zero = false;
        let mut ptr_bases = Vector::<Value>::new();
        let mut ptr_scales = Vector::<u16>::new();
        let i0_is_zero = is_const(b, i0) && raw_const(b, i0) == 0;
        let idx_ptr_width = type_bytes(ty, ptr) == ptr;
        for k in 0..b.blocks.len() as u32 {
            let bk = b.blocks[k as usize];
            let in_l = self.inl[k as usize];
            for idx in bk.start..bk.start + bk.len {
                if k == h && (idx == cmp_i || idx == br_i) {
                    continue;
                }
                let t = b.insts[idx as usize];
                if in_l && (idx == nx_i || idx == nx_j) {
                    continue;
                }
                if in_l && idx_ptr_width && t.op == O_PTRADD && !self.defined_in(t.a) && t.c == 0 && scale_of(t) != 0 && (t.b == pv_i || t.b == pv_j) {
                    if t.b == pv_j {
                        need_ridx = true;
                    }
                    if !i0_is_zero {
                        let sc = t.aux & PTR_SCALE;
                        let mut found = false;
                        for pi in 0..ptr_bases.len() {
                            if ptr_bases[pi] == t.a && ptr_scales[pi] == sc {
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            ptr_bases.push(t.a);
                            ptr_scales.push(sc);
                        }
                    }
                    continue;
                }
                self.outside_uses(b, t);
                for ui in 0..self.uses.len() {
                    let v = self.uses[ui];
                    if v == cmp_i {
                        return false;
                    }
                    if v == (VFLAG | nx_i) || v == (VFLAG | nx_j) {
                        if !in_l {
                            return false;
                        }
                        need_ovf_zero = true;
                        continue;
                    }
                    if v == nx_i || v == nx_j {
                        if !(k == u && idx == bk.start + bk.len - 1) {
                            return false;
                        }
                        continue;
                    }
                    if v == pv_i {
                        if !in_l {
                            return false;
                        }
                        need_i_val = true;
                    } else if v == pv_j {
                        if !in_l {
                            return false;
                        }
                        need_j_val = true;
                    }
                }
                if k == u && idx == bk.start + bk.len - 1 {
                    let tu = t;
                    for ei in 0..edge_count(tu) {
                        let ed = edge_of(b, tu, ei);
                        for q in 0..b.edge_nargs(ed) {
                            let a = b.edge_arg(ed, q);
                            if a == nx_i && !(ed == back_ed && q == q_i) || a == nx_j && !(ed == back_ed && q == q_j) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        let pb = b.blocks[p as usize];
        let p_term = pb.start + pb.len - 1;
        let p_norm = b.blocks.len() as u32;
        let p_start = b.insts.len() as u32;
        let c0 = b.push_at(iconst_of(ty, 0), p_term);
        let c1 = b.push_at(iconst_of(ty, 1), p_term);
        let lt = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: i0, b: j0, c: 0 }, p_term);
        let diff = if i0_is_zero {
            j0
        } else {
            b.push_at(bin(O_SUB, ty, j0, i0), p_term)
        };
        let dm1 = b.push_at(bin(O_SUB, ty, diff, c1), p_term);
        let half = b.push_at(bin(O_LSHR, ty, dm1, c1), p_term);
        let t_pos = b.push_at(bin(O_ADD, ty, half, c1), p_term);
        let trips = b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: lt, b: t_pos, c: c0 }, p_term);
        let mut shifted_bases = Vector::<Value>::with_capacity(ptr_bases.len());
        for pi in 0..ptr_bases.len() {
            let bl = b.push_at(
                Inst { op: O_PTRADD, ty: T_PTR, aux: ptr_scales[pi], a: ptr_bases[pi], b: i0, c: 0 },
                p_term,
            );
            shifted_bases.push(bl);
        }
        self.args.truncate(0);
        self.args.push(c0);
        for q in 0..old_np {
            if q != q_i && q != q_j {
                self.args.push(b.edge_arg(entry_ed, q));
            }
        }
        let e_pnorm_h = b.edge(h, &self.args);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_pnorm_h, b: VNONE, c: VNONE }, p_term);
        b.blocks.push(
            Block {
                start: p_start,
                len: b.insts.len() as u32 - p_start,
                param_start: b.params.len() as u32,
                param_len: 0,
                flags: pb.flags,
            },
        );
        push_count(b, p);
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        while self.owner.len() < b.insts.len() {
            self.owner.push(p_norm);
        }
        let no_vals: []Value = [];
        let e_p_pnorm = b.edge(p_norm, no_vals);
        b.insts[p_term as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_p_pnorm, b: VNONE, c: VNONE };
        let new_ps = b.params.len() as u32;
        b.params.push(ty);
        self.powner.push(h);
        let mut param_map = Vector::<Value>::with_capacity(old_np as usize);
        let mut next_new_q: u32 = 1;
        for q in 0..old_np {
            if q == q_i || q == q_j {
                param_map.push(VNONE);
            } else {
                let pt = b.params[(old_ps + q) as usize];
                b.params.push(pt);
                self.powner.push(h);
                param_map.push(VPARAM | new_ps + next_new_q);
                next_new_q += 1;
            }
        }
        let k_param = VPARAM | new_ps;
        b.blocks.index_mut(h as usize).param_start = new_ps;
        b.blocks.index_mut(h as usize).param_len = (old_np - 1) as u16;
        b.insts[cmp_i as usize] = Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: k_param, b: trips, c: 0 };
        b.insts[br_i as usize] = Inst { op: O_BR, ty: T_NONE, aux: 0, a: cmp_i, b: e_in, c: e_out };
        let orig_ni = b.insts.len();
        let mut rmap = Vector::<Value>::with_capacity(orig_ni);
        fill(&mut rmap, orig_ni, VNONE);
        let mut ridx_v = VNONE;
        let mut i_val = k_param;
        let mut j_val = VNONE;
        let mut ovf_zero = VNONE;
        let mut order_blks = Vector::<u32>::with_capacity(self.lblocks.len());
        order_blks.push(body_blk);
        for li_b in 0..self.lblocks.len() {
            let k = self.lblocks[li_b];
            if k != h && k != body_blk {
                order_blks.push(k);
            }
        }
        for oi in 0..order_blks.len() {
            let k = order_blks[oi];
            let bk = b.blocks[k as usize];
            let new_start = b.insts.len() as u32;
            let from_loc = bk.start;
            if k == body_blk {
                if need_ridx || i0_is_zero && need_j_val {
                    ridx_v = b.push_at(bin(O_SUB, ty, diff, k_param), from_loc);
                }
                if !i0_is_zero && need_i_val {
                    i_val = b.push_at(bin(O_ADD, ty, i0, k_param), from_loc);
                }
                if i0_is_zero {
                    j_val = ridx_v;
                } else if need_j_val {
                    j_val = b.push_at(bin(O_SUB, ty, j0, k_param), from_loc);
                }
                if need_ovf_zero {
                    ovf_zero = b.push_at(iconst_of(T_I8, 0), from_loc);
                }
            }
            for idx in bk.start..bk.start + bk.len {
                let is_term = idx == bk.start + bk.len - 1;
                let t = b.insts[idx as usize];
                if idx == nx_i || idx == nx_j {
                    let dead = b.push_at(iconst_of(ty, 0), idx);
                    rmap[idx as usize] = dead;
                    continue;
                }
                if !is_term && idx_ptr_width && t.op == O_PTRADD && !self.defined_in(t.a) && t.c == 0 && scale_of(t) != 0 && (t.b == pv_i || t.b == pv_j) {
                    let mut base_use = t.a;
                    if !i0_is_zero {
                        let sc = t.aux & PTR_SCALE;
                        for pi in 0..ptr_bases.len() {
                            if ptr_bases[pi] == t.a && ptr_scales[pi] == sc {
                                base_use = shifted_bases[pi];
                                break;
                            }
                        }
                    }
                    let idx_use = ast::pick(t.b == pv_i, k_param, ridx_v);
                    let ni = b.push_at(
                        Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux & PTR_SCALE, a: base_use, b: idx_use, c: 0 },
                        idx,
                    );
                    rmap[idx as usize] = ni;
                    continue;
                }
                if is_term && k == u {
                    let c1_u = b.push_at(iconst_of(ty, 1), idx);
                    let k_next = b.push_at(bin(O_ADD, ty, k_param, c1_u), idx);
                    self.args.truncate(0);
                    self.args.push(k_next);
                    for q in 0..old_np {
                        if q != q_i && q != q_j {
                            self.args.push(b.edge_arg(back_ed, q));
                        }
                    }
                    let new_back = b.edge(h, &self.args);
                    let mut tu = t;
                    if tu.op == O_JMP {
                        tu.a = new_back;
                    } else if tu.op == O_BR {
                        if tu.b == back_ed {
                            tu.b = new_back;
                        } else {
                            tu.c = new_back;
                        }
                    }
                    let ni = b.push_at(tu, idx);
                    rmap[idx as usize] = ni;
                    continue;
                }
                let ni = b.push_at(t, idx);
                rmap[idx as usize] = ni;
            }
            b.blocks.index_mut(k as usize).start = new_start;
            b.blocks.index_mut(k as usize).len = b.insts.len() as u32 - new_start;
            while self.owner.len() < b.insts.len() {
                self.owner.push(k);
            }
        }
        let map_v = |v: Value| {
            if v == VNONE {
                return v;
            }
            if v == pv_i {
                return i_val;
            }
            if v == pv_j {
                return j_val;
            }
            if (v & VPARAM) != 0 && (v & VFLAG) == 0 {
                let p0 = v & ~VPARAM;
                if p0 >= old_ps && p0 < old_ps + old_np {
                    return param_map[(p0 - old_ps) as usize];
                }
                return v;
            }
            if (v & VFLAG) != 0 && (v & VPARAM) == 0 {
                let raw = v & ~VFLAG;
                if raw == nx_i || raw == nx_j {
                    return ovf_zero;
                }
                if raw as usize < orig_ni && rmap[raw as usize] != VNONE {
                    return rmap[raw as usize] | VFLAG;
                }
                return v;
            }
            if (v & (VPARAM | VFLAG)) == 0 && v as usize < orig_ni && rmap[v as usize] != VNONE {
                return rmap[v as usize];
            }
            return v;
        };
        self.remap_body_insts(b, b.blocks.len() as u32, NONE, NONE, false, map_v);
        return true;
    }
}
