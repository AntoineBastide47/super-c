// LIR vector operand, gather, reduction, prefix-scan, and modulo-IV lowering helpers.
import lir::loops::core as *;
import lir::loops::vec_plan as *;
import lir::loops::vec_emit as *;
import lir::loops::linearize as *;
import lir::loops::transform as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;

extend LoopOpt {
    pub(module) const fn base_access(self: &Self, b: &Body, x: Value, o: u32) u32 {
        let site = if b.inl.len() == 0 {
            0u32
        } else {
            b.inl[o as usize]
        };
        for k in 0..self.lold.len() {
            let bk = b.blocks[self.lold[k] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || b.inl.len() != 0 && b.inl[i as usize] != site {
                    continue;
                }
                if t.a == x || (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].a == x {
                    return i;
                }
            }
        }
        return NONE;
    }

    pub(module) const fn orig(self: &Self, i: u32) u32 {
        let base = self.lsave[0];
        return if base != 0 && i >= base && (i - base) as usize < self.lorig.len() && self.lorig[(i - base) as usize] != NONE {
            self.lorig[(i - base) as usize]
        } else {
            i
        };
    }

    pub(module) fn vblock_params(self: &mut Self, b: &mut Body, h: u32) u32 {
        let hb = b.blocks[h as usize];
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        return ps;
    }

    pub(module) fn vi(self: &mut Self, b: &mut Body, t: Inst, l: u32) Value {
        let v = b.insts.len() as u32;
        b.insts.push(t);
        b.locs.push(l);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        return v;
    }

    pub(module) fn cond_step(
        self: &mut Self,
        b: &mut Body,
        h: u32,
        start: u32,
        c: Value,
        x: Value,
        y: Value,
        ty: u8,
        l: u32,
    ) Value {
        if !is_int(ty) || ty == T_I128 || ty == T_PTR {
            return VNONE;
        }
        let hb = b.blocks[h as usize];
        for side in 0..2u32 {
            let (s, a) = if side == 0 {
                (x, y)
            } else {
                (y, x)
            };
            let pi = a & ~VPARAM;
            if (a & VPARAM) == 0 || a == VNONE || pi < hb.param_start || pi >= hb.param_start + hb.param_len as u32 || (s & (VPARAM | VFLAG)) != 0 || s == VNONE {
                continue;
            }
            let o = b.insts[s as usize];
            if o.op != O_ADD && o.op != O_OR && o.op != O_XOR && o.op != O_SUB || o.ty != ty {
                continue;
            }
            let d = if o.a == a {
                o.b
            } else if o.b == a && o.op != O_SUB {
                o.a
            } else {
                VNONE
            };
            if d == VNONE || s < start || self.read_in(b, start, s) {
                continue;
            }
            b.insts[s as usize] = Inst { op: O_ICONST, ty: ty, aux: 0, a: 0, b: 0, c: VNONE };
            self.lorig[(s - start) as usize] = NONE;
            let z = s;
            let sel = if side == 0 {
                Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: d, c: z }
            } else {
                Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: z, c: d }
            };
            let sv = self.vi(b, sel, l);
            self.lorig.push(NONE);
            let r = self.vi(b, Inst { op: o.op, ty: ty, aux: 0, a: a, b: sv, c: 0 }, l);
            self.lorig.push(NONE);
            return r;
        }
        return VNONE;
    }

    fn read_in(self: &Self, b: &Body, start: u32, v: Value) bool {
        let mut us = Vector::<Value>::new();
        for i in start..b.insts.len() as u32 {
            lv::uses(b, b.insts[i as usize], &mut us);
            for q in 0..us.len() {
                if us[q] == v {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn reroll(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let th = term(b, h);
        let tp = term(b, p);
        let tu = term(b, u);
        if u == h || hb.len != 2 || hb.param_len != 1 || th.op != O_BR || th.a != hb.start || tp.op != O_JMP || b.edge_target(
            tp.a,
        ) != h || tu.op != O_JMP || b.edge_target(tu.a) != h || ub.len < 7 {
            return false;
        }
        let q = VPARAM | hb.param_start;
        let c = b.insts[th.a as usize];
        let stay_b = b.edge_target(th.b) == u;
        if !(stay_b && c.aux == C_ULT || !stay_b && b.edge_target(th.c) == u && c.aux == C_UGE) || c.a != q || self.defined_in(
            c.b,
        ) || !is_const(b, b.edge_arg(tp.a, 0)) || raw_const(b, b.edge_arg(tp.a, 0)) != 0 {
            return false;
        }
        let pa = b.insts[ub.start as usize];
        let st = b.insts[(ub.start + ub.len - 2) as usize];
        let nx = b.edge_arg(tu.a, 0);
        if pa.op != O_PTRADD || pa.b != q || pa.c != 0 || self.defined_in(pa.a) || nx != ub.start + ub.len - 2 || st.op != O_ADD || st.a != q || !is_const(
            b,
            st.b,
        ) || raw_const(b, st.b) != 1 {
            return false;
        }
        let pv = ub.start;
        let first = ub.start + 1;
        let end = ub.start + ub.len - 2;
        let mut glen: u32 = 0;
        while first + glen < end && b.insts[(first + glen) as usize].op != O_STORE {
            glen += 1;
        }
        glen += 1;
        let n = end - first;
        if glen < 2 || n % glen != 0 || n / glen < 2 {
            return false;
        }
        let k = n / glen;
        let l0 = b.insts[first as usize];
        let e = type_bytes(l0.ty, ptr);
        if l0.op != O_LOAD || e == 0 || k * e != scale_of(pa) || (l0.aux & MEM_VOLATILE) != 0 {
            return false;
        }
        let mut seen: u64 = 0;
        let mut zero = NONE;
        for g in 0..k {
            let g0 = first + g * glen;
            let l = b.insts[g0 as usize];
            let s = b.insts[(g0 + glen - 1) as usize];
            let off = (l.c as i32) as i64;
            if l.op != O_LOAD || l.a != pv || l.ty != l0.ty || l.aux != l0.aux || off < 0 || off % e as i64 != 0 || off / e as i64 >= k as i64 {
                return false;
            }
            let bit = 1u64 << (off / e as i64) as u64;
            if (seen & bit) != 0 || s.op != O_STORE || s.a != pv || s.c != l.c || s.b != g0 + glen - 2 || s.aux != b.insts[(first + glen - 1) as usize].aux {
                return false;
            }
            seen |= bit;
            if off == 0 {
                zero = g0;
            }
            for j in 1..glen - 1 {
                let x = b.insts[(g0 + j) as usize];
                let x0 = b.insts[(first + j) as usize];
                let bin_op = x.op >= O_ADD && x.op <= O_ASHR || x.op >= O_FADD && x.op <= O_FDIV;
                let left = x.a == g0 + j - 1 && x0.a == first + j - 1 && x.b == x0.b && !self.defined_in(x.b);
                let right = x.b == g0 + j - 1 && x0.b == first + j - 1 && x.a == x0.a && !self.defined_in(x.a);
                if !bin_op || x.op != x0.op || x.ty != x0.ty || x.aux != x0.aux || !left && !right {
                    return false;
                }
            }
        }
        if zero == NONE || k >= 64 {
            return false;
        }
        for g in 0..k {
            let g0 = first + g * glen;
            if g0 == zero {
                continue;
            }
            for j in 0..glen {
                b.insts[(g0 + j) as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
            }
        }
        b.insts[pv as usize].aux = e as u16;
        let nb = b.blocks.len() as u32;
        let start = b.insts.len() as u32;
        let pi = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
        let nt = b.type_of(c.b);
        let kv = b.push_at(iconst_of(nt, k), pi);
        let nk = b.push_at(bin(O_MUL, nt, c.b, kv), pi);
        let init = [b.edge_arg(tp.a, 0)];
        let he = b.edge(h, init[0..1]);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: he, b: 0, c: 0 }, pi);
        let pf = b.blocks[p as usize].flags;
        self.vblock(b, nb, start, b.params.len() as u32, 0, pf, p);
        let none: [Value; 0] = [];
        let pe = b.edge(nb, none[0..0]);
        b.insts[pi as usize].a = pe;
        b.insts[th.a as usize].b = nk;
        return true;
    }

    pub(module) fn vconst(self: &mut Self, b: &mut Body, ty: u8, v: u64, l: u32) Value {
        return self.vi(b, Inst { op: O_ICONST, ty: ty, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE }, l);
    }

    pub(module) fn both(self: &mut Self, b: &mut Body, x: Value, y: Value, l: u32) Value {
        if x == VNONE {
            return y;
        }
        return self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: x, b: y, c: 0 }, l);
    }

    pub(module) fn vblock(self: &mut Self, b: &mut Body, k: u32, start: u32, ps: u32, np: u16, fl: u16, dom: u32) {
        assert(b.blocks.len() as u32 == k, "loops: a vector block out of order");
        let n = b.insts.len() as u32 - start;
        b.blocks.push(Block { start: start, len: n, param_start: ps, param_len: np, flags: fl });
        if b.counts.len() + 1 == b.blocks.len() {
            let vc = if (fl & (BLOCK_RARE | BLOCK_UNLIKELY)) != 0 {
                0u64
            } else if dom as usize < b.counts.len() {
                b.counts[dom as usize]
            } else {
                0u64
            };
            b.counts.push(vc);
        }
        for _ in 0..n {
            self.owner.push(k);
        }
        for _ in 0..np {
            self.powner.push(k);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[dom as usize]);
    }

    pub(module) fn vrange(self: &mut Self, b: &mut Body, i: u32, i0: Value, l: u32) (Value, Value) {
        let t = b.insts[i as usize];
        if t.op == O_LOAD && !self.defined_in(t.a) {
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: t.a, b: VNONE, c: t.c }, l);
            let n = (((t.c as i32) as i64 + type_bytes(t.ty, self.vptr) as i64) as i32) as u32;
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: t.a, b: VNONE, c: n }, l);
            return (lo, hi);
        }
        let a = b.insts[t.a as usize];
        let base = self.invp_base(a.a);
        let off = (((a.c as i32) as i64 + (t.c as i32) as i64) as i32) as u32;
        if self.kind(b, self.latch, t.a) == VK_RADDR {
            let k = b.insts[a.b as usize].a;
            let qt = b.type_of(k);
            let one = self.vconst(b, qt, 1, l);
            let vn1 = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: one, c: 0 }, l);
            let ix_lo = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: k, b: vn1, c: 0 }, l);
            let ix_hi = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: k, b: i0, c: 0 }, l);
            let o1 = (((off as i32) as i64 + scale_of(a) as i64) as i32) as u32;
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix_lo, c: off }, l);
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix_hi, c: o1 }, l);
            return (lo, hi);
        }
        if self.kind(b, self.latch, t.a) == VK_MADDR {
            let k = mod_k(b, b.insts[a.b as usize]) as u64;
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: base, b: VNONE, c: off }, l);
            let kv = self.vconst(b, b.type_of(a.b), k, l);
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: kv, c: off }, l);
            return (lo, hi);
        }
        let ext_op = if (a.b & (VPARAM | VFLAG)) == 0 && a.b != VNONE && b.insts[a.b as usize].op == O_SEXT {
            O_SEXT
        } else {
            O_ZEXT
        };
        let i0x = if b.type_of(i0) != self.vblkt {
            self.vi(b, Inst { op: ext_op, ty: self.vblkt, aux: 0, a: i0, b: VNONE, c: VNONE }, l)
        } else {
            i0
        };
        if self.vrev {
            let o1 = if a.b == self.vstep && self.vstep != VNONE {
                off
            } else {
                (((off as i32) as i64 + scale_of(a) as i64) as i32) as u32
            };
            let mut ix0 = i0x;
            if self.kind(b, self.latch, a.b) == VK_XIV {
                let e = b.insts[a.b as usize];
                if b.type_of(ix0) != e.ty {
                    ix0 = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix0, b: VNONE, c: VNONE }, l);
                }
            }
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: base, b: VNONE, c: o1 }, l);
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix0, c: o1 }, l);
            return (lo, hi);
        }
        let mut vnx = if b.type_of(self.vn) != self.vblkt {
            self.vi(b, Inst { op: ext_op, ty: self.vblkt, aux: 0, a: self.vn, b: VNONE, c: VNONE }, l)
        } else {
            self.vn
        };
        let mut ix0 = i0x;
        if self.kind(b, self.latch, a.b) == VK_XIV {
            let e = b.insts[a.b as usize];
            if b.type_of(ix0) != e.ty {
                ix0 = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix0, b: VNONE, c: VNONE }, l);
            }
            if b.type_of(vnx) != e.ty {
                vnx = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: vnx, b: VNONE, c: VNONE }, l);
            }
        }
        let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix0, c: off }, l);
        let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: vnx, c: off }, l);
        return (lo, hi);
    }

    pub(module) const fn invp_base(self: &Self, v: Value) Value {
        for k in 0..self.vinvp.len() {
            if self.vinvp[k].0 == v {
                return self.vinvp[k].1;
            }
        }
        return v;
    }

    pub(module) fn store_group(self: &mut Self, b: &mut Body, u: u32, c: u32, i: u32) {
        let t = b.insts[i as usize];
        let ty = b.type_of(t.b);
        let eb = type_bytes(ty, 8);
        let step = self.stride(b, t.a);
        let n = step / eb;
        let mut lo = (t.c as i32) as i64;
        let mut last = i;
        for y in 0..self.vacc.len() {
            let o = b.insts[self.vacc[y] as usize];
            if o.op == O_STORE && o.a == t.a {
                lo = lo.min(o.c as i32);
                last = last.max(self.vacc[y]);
            }
        }
        if last != i {
            return;
        }
        let mut parts = Vector::<Value>::with_capacity(n as usize);
        parts.resize_default(n as usize);
        for y in 0..self.vacc.len() {
            let o = b.insts[self.vacc[y] as usize];
            if o.op == O_STORE && o.a == t.a {
                parts[(((o.c as i32) as i64 - lo) / eb as i64) as usize] = self.vval(b, u, c, o.b);
            }
        }
        let vt = vec_type(ty, self.vlanes);
        let l = b.locs[i as usize];
        let mut r: u32 = ast::pick(n == 3, 1u32, n);
        if n == 3 {
            let src = parts.clone();
            for k in 0..3u32 {
                parts[k as usize] = self.vperm(b, vt, &src, k, true, l);
            }
        }
        if n == 2 && self.alternate(b, &mut parts, l) {
            r = 1;
        }
        while r > 1 {
            let mut next = Vector::<Value>::with_capacity(n as usize);
            next.resize_default(n as usize);
            let hf = n / 2;
            for k in 0..hf {
                next[(2 * k) as usize] = self.vi(
                    b,
                    Inst { op: O_VZIPLO, ty: vt, aux: 0, a: parts[k as usize], b: parts[(k + hf) as usize], c: VNONE },
                    l,
                );
                next[(2 * k + 1) as usize] = self.vi(
                    b,
                    Inst { op: O_VZIPHI, ty: vt, aux: 0, a: parts[k as usize], b: parts[(k + hf) as usize], c: VNONE },
                    l,
                );
            }
            parts = next;
            r /= 2;
        }
        let a = self.vval(b, u, c, t.a);
        let base = lo + (ast::pick(self.vrev, self.vnc - 1 - c, c) * self.vlanes * step) as i64;
        for k in 0..n {
            let off = ((base + (k * self.vlanes * eb) as i64) as i32) as u32;
            let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: t.aux, a: a, b: parts[k as usize], c: off }, l);
        }
    }

    pub(module) fn vexit_test(
        self: &mut Self,
        b: &mut Body,
        ub: Block,
        nv: u32,
        vps: u32,
        vi: Value,
        vx: u32,
        lb: u32,
        lstart: u32,
        fl: u16,
        vp: u32,
        l0: u32,
    ) u32 {
        let nred = self.vred.len() as u32;
        let vl = lb - 1;
        let x = self.vxc - ub.start;
        let mut m = self.vmap[x as usize];
        let mt = b.type_of(m);
        for c in 1..nv {
            m = self.vi(
                b,
                Inst {
                    op: ast::pick(self.vxs, O_AND, O_OR),
                    ty: mt,
                    aux: 0,
                    a: m,
                    b: self.vmap[(c * ub.len + x) as usize],
                    c: 0,
                },
                l0,
            );
        }
        let lt2 = lane_type(mt);
        let rc = (core::OP_SIMD + ast::pick(self.vxs, core::SIMD_REDUCE_AND, core::SIMD_REDUCE_OR) as u32) as u16;
        let one = [m];
        let at = b.pool_list(one[0..1]);
        let r = self.vi(b, Inst { op: O_VOP, ty: lt2, aux: rc, a: at, b: 1, c: VNONE }, l0);
        let want = self.vconst(b, lt2, ast::pick(self.vxs, mask_of(type_bits(lt2, 8)), 0u64), l0);
        let stay = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: r, b: want, c: 0 }, l0);
        self.args.truncate(0);
        self.args.push(vi);
        for r2 in 0..nred {
            for c in 0..nv {
                self.args.push(VPARAM | vps + 1 + r2 * nv + c);
            }
        }
        let leave = b.edge(vx, &self.args);
        let none2: []Value = [];
        let on = b.edge(lb, none2);
        let quiet = nred == 0 && !self.vone && !self.vrev && nv * self.vlanes <= 1u32 << type_bits(lt2, 8).min(16) && !self.body_writes(
            b,
            ub,
        );
        self.vxbr = ast::pick(quiet, b.insts.len() as u32, NONE);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: stay, b: on, c: leave }, l0);
        let ls = b.insts.len() as u32;
        self.vblock(b, vl, lstart, vps, (1 + nred * nv) as u16, fl & ~BLOCK_EPI | BLOCK_NOVEC, vp);
        return ls;
    }

    const fn body_writes(self: &Self, b: &Body, ub: Block) bool {
        let _ = self;
        for i in ub.start..ub.start + ub.len - 1 {
            if writes_memory(b.insts[i as usize]) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn first_lane(
        self: &mut Self,
        b: &mut Body,
        ub: Block,
        nv: u32,
        vi: Value,
        vx: u32,
        vl: u32,
        fl: u16,
        l0: u32,
    ) {
        let fx = b.blocks.len() as u32;
        let start = b.insts.len() as u32;
        let x = self.vxc - ub.start;
        let mt = b.type_of(self.vmap[x as usize]);
        let lt = lane_type(mt);
        let lb = type_bits(lt, 8);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(mt, 8);
        let qt = b.type_of(vi);
        let qb = type_bits(qt, 8);
        let j = if self.vmsk && nb >= VBYTES && nb <= self.vmax {
            let total = nv * self.vlanes;
            let mi = mask_int(self.vlanes);
            let z = self.vsplat_const(b, mt, 0u64, l0);
            let lt_s = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16 | VOP_SIGNED;
            if total <= 64 {
                let bt = ast::pick(total <= 32, T_I32, T_I64);
                let mut bits = VNONE;
                for c in 0..nv {
                    let m = self.vmap[(c * ub.len + x) as usize];
                    let ops = [m, z];
                    let at2 = b.pool_list(ops[0..2]);
                    let raw = self.vi(b, Inst { op: O_VOP, ty: mi, aux: lt_s, a: at2, b: 2, c: VNONE }, l0);
                    let w = if mi == bt {
                        raw
                    } else {
                        self.vi(b, Inst { op: O_ZEXT, ty: bt, aux: 0, a: raw, b: VNONE, c: VNONE }, l0)
                    };
                    if c == 0 {
                        bits = w;
                    } else {
                        let sh = self.vconst(b, bt, c * self.vlanes, l0);
                        let sw = self.vi(b, Inst { op: O_SHL, ty: bt, aux: 0, a: w, b: sh, c: 0 }, l0);
                        bits = self.vi(b, Inst { op: O_OR, ty: bt, aux: 0, a: bits, b: sw, c: 0 }, l0);
                    }
                }
                if self.vxs {
                    let full = self.vconst(b, bt, mask_of(total), l0);
                    bits = self.vi(b, Inst { op: O_XOR, ty: bt, aux: 0, a: bits, b: full, c: 0 }, l0);
                }
                let tz = self.vi(b, Inst { op: O_CTZ, ty: bt, aux: CNT_NONZERO, a: bits, b: VNONE, c: VNONE }, l0);
                let bb = type_bits(bt, 8);
                if bb == qb {
                    tz
                } else {
                    self.vi(
                        b,
                        Inst { op: ast::pick(bb < qb, O_ZEXT, O_TRUNC), ty: qt, aux: 0, a: tz, b: VNONE, c: VNONE },
                        l0,
                    )
                }
            } else {
                let bt = ast::pick(self.vlanes <= 32, T_I32, T_I64);
                let z0 = self.vconst(b, bt, 0u64, l0);
                let full = self.vconst(b, bt, mask_of(self.vlanes), l0);
                let mut best_w = VNONE;
                let mut best_off = VNONE;
                let mut c = nv;
                while c > 0 {
                    c -= 1;
                    let m = self.vmap[(c * ub.len + x) as usize];
                    let ops = [m, z];
                    let at2 = b.pool_list(ops[0..2]);
                    let raw = self.vi(b, Inst { op: O_VOP, ty: mi, aux: lt_s, a: at2, b: 2, c: VNONE }, l0);
                    let mut w = if mi == bt {
                        raw
                    } else {
                        self.vi(b, Inst { op: O_ZEXT, ty: bt, aux: 0, a: raw, b: VNONE, c: VNONE }, l0)
                    };
                    if self.vxs {
                        w = self.vi(b, Inst { op: O_XOR, ty: bt, aux: 0, a: w, b: full, c: 0 }, l0);
                    }
                    let off = self.vconst(b, qt, c * self.vlanes, l0);
                    if best_w == VNONE {
                        best_w = w;
                        best_off = off;
                    } else {
                        let nz = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: w, b: z0, c: 0 }, l0);
                        best_w = self.vi(b, Inst { op: O_SELECT, ty: bt, aux: 0, a: nz, b: w, c: best_w }, l0);
                        best_off = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: nz, b: off, c: best_off }, l0);
                    }
                }
                let tz = self.vi(b, Inst { op: O_CTZ, ty: bt, aux: CNT_NONZERO, a: best_w, b: VNONE, c: VNONE }, l0);
                let bb = type_bits(bt, 8);
                let lane = if bb == qb {
                    tz
                } else {
                    self.vi(
                        b,
                        Inst { op: ast::pick(bb < qb, O_ZEXT, O_TRUNC), ty: qt, aux: 0, a: tz, b: VNONE, c: VNONE },
                        l0,
                    )
                };
                self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: best_off, b: lane, c: 0 }, l0)
            }
        } else if !self.vmsk && (nb == 16 || nb == 8) {
            let z64 = self.vconst(b, T_I64, 0u64, l0);
            let ht = vec_type(T_I16, 8);
            let nt8 = vec_type(T_I8, 8);
            let k4 = if nb == 16 && eb == 1 {
                self.vsplat_const(b, ht, 4, l0)
            } else {
                VNONE
            };
            let mut best_w = VNONE;
            let mut best_off = VNONE;
            let mut c = nv;
            while c > 0 {
                c -= 1;
                let mut m = self.vmap[(c * ub.len + x) as usize];
                if self.vxs {
                    m = self.vi(b, Inst { op: O_NOT, ty: mt, aux: 0, a: m, b: VNONE, c: VNONE }, l0);
                }
                let w = if nb == 8 {
                    self.vi(b, Inst { op: O_BITCAST, ty: T_I64, aux: 0, a: m, b: VNONE, c: VNONE }, l0)
                } else if eb >= 2 {
                    let half_ty = vec_type(int_type(eb / 2), self.vlanes);
                    let nr = self.vi(b, Inst { op: O_TRUNC, ty: half_ty, aux: 0, a: m, b: VNONE, c: VNONE }, l0);
                    self.vi(b, Inst { op: O_BITCAST, ty: T_I64, aux: 0, a: nr, b: VNONE, c: VNONE }, l0)
                } else {
                    let h = self.vi(b, Inst { op: O_BITCAST, ty: ht, aux: 0, a: m, b: VNONE, c: VNONE }, l0);
                    let sh = self.vi(b, Inst { op: O_LSHR, ty: ht, aux: 0, a: h, b: k4, c: 0 }, l0);
                    let nr = self.vi(b, Inst { op: O_TRUNC, ty: nt8, aux: 0, a: sh, b: VNONE, c: VNONE }, l0);
                    self.vi(b, Inst { op: O_BITCAST, ty: T_I64, aux: 0, a: nr, b: VNONE, c: VNONE }, l0)
                };
                let off = self.vconst(b, qt, c * self.vlanes, l0);
                if best_w == VNONE {
                    best_w = w;
                    best_off = off;
                } else {
                    let nz = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: w, b: z64, c: 0 }, l0);
                    best_w = self.vi(b, Inst { op: O_SELECT, ty: T_I64, aux: 0, a: nz, b: w, c: best_w }, l0);
                    best_off = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: nz, b: off, c: best_off }, l0);
                }
            }
            let tz = self.vi(b, Inst { op: O_CTZ, ty: T_I64, aux: CNT_NONZERO, a: best_w, b: VNONE, c: VNONE }, l0);
            let sh = self.vconst(b, T_I64, ast::pick(nb == 16, 2u32, 3u32) + eb.trailing_zeros() as u32, l0);
            let lane64 = self.vi(b, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: tz, b: sh, c: 0 }, l0);
            let lane = if qt == T_I64 {
                lane64
            } else {
                self.vi(b, Inst { op: O_TRUNC, ty: qt, aux: 0, a: lane64, b: VNONE, c: VNONE }, l0)
            };
            if nv == 1 {
                lane
            } else {
                self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: best_off, b: lane, c: 0 }, l0)
            }
        } else {
            let past = self.vsplat_const(b, mt, ~0u64, l0);
            let nw = (self.vlanes * lb + 63) / 64;
            let mut acc = VNONE;
            for c in 0..nv {
                let w = b.words.len() as u32;
                b.words.resize_default(b.words.len() + nw as usize);
                for j2 in 0..self.vlanes {
                    let bit = (j2 * lb) as u64;
                    let at = (w as u64 + bit / 64) as usize;
                    b.words[at] = b.words[at] | (c * self.vlanes + j2) as u64 << bit % 64;
                }
                let ix = self.vi(b, Inst { op: O_WCONST, ty: mt, aux: 0, a: w, b: nw, c: VNONE }, l0);
                let m = self.vmap[(c * ub.len + x) as usize];
                let (y, z) = if self.vxs {
                    (past, ix)
                } else {
                    (ix, past)
                };
                let s = self.vi(b, Inst { op: O_VSEL, ty: mt, aux: 0, a: m, b: y, c: z }, l0);
                acc = if acc == VNONE {
                    s
                } else {
                    self.vbeat(b, C_ULT, s, acc, l0)
                };
            }
            let one = [acc];
            let at = b.pool_list(one[0..1]);
            let code = (core::OP_SIMD + core::SIMD_REDUCE_MIN as u32) as u16;
            let r = self.vi(b, Inst { op: O_VOP, ty: lt, aux: code, a: at, b: 1, c: VNONE }, l0);
            if lb == qb {
                r
            } else {
                self.vi(
                    b,
                    Inst { op: ast::pick(lb < qb, O_ZEXT, O_TRUNC), ty: qt, aux: 0, a: r, b: VNONE, c: VNONE },
                    l0,
                )
            }
        };
        let k = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: vi, b: j, c: 0 }, l0);
        let args = [k];
        let to_vx = b.edge(vx, args[0..1]);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vx, b: 0, c: 0 }, l0);
        self.vblock(b, fx, start, b.params.len() as u32, 0, fl, vl);
        let none: []Value = [];
        let e = b.edge(fx, none);
        b.insts.index_mut(self.vxbr as usize).c = e;
        self.vxbr = NONE;
    }

    pub(module) const fn lcl_masked(self: &Self, eb: u32) bool {
        return self.vpred || self.vmax >= 32 && (eb == 4 || eb == 8);
    }

    pub(module) fn vgather(self: &mut Self, b: &mut Body, u: u32, c: u32, t: Inst, l: u32) Value {
        let ga = b.insts[t.a as usize];
        let it = b.type_of(ga.b);
        let st = if t.op == O_STORE {
            b.type_of(t.b)
        } else {
            t.ty
        };
        let eb = type_bytes(st, 8);
        let nb = self.vlanes * eb;
        let vt = vec_type(st, self.vlanes);
        let hw_ok = (t.op == O_LOAD && self.vmax >= 32 || t.op == O_STORE && self.vmax == 64) && (eb == 4 || eb == 8) && nb >= 16 && nb <= self.vmax && scale_of(
            ga,
        ) == eb;
        if hw_ok {
            let mut idx_v = VNONE;
            if (ga.b & (VPARAM | VFLAG)) == 0 && self.in_body(b, u, ga.b) && b.insts[ga.b as usize].op == O_ZEXT && b.type_of(
                b.insts[ga.b as usize].a,
            ) == T_I32 && self.vlanes * 4 <= self.vmax {
                idx_v = self.vval(b, u, c, b.insts[ga.b as usize].a);
            } else if type_bytes(it, 8) == 8 && self.vlanes * 8 <= self.vmax {
                idx_v = self.vval(b, u, c, ga.b);
            }
            if idx_v != VNONE {
                let mut bp = ga.a;
                let off = (ga.c as i32) as i64 + (t.c as i32) as i64;
                if off != 0 {
                    bp = self.vi(
                        b,
                        Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: bp, b: VNONE, c: (off as i32) as u32 },
                        l,
                    );
                }
                let sl = b.slots.len() as u32;
                b.slots.push(Slot { size: 8, align_log2: 3, owned_mask: 0 });
                let sa = self.vi(b, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: sl, b: VNONE, c: VNONE }, l);
                let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: 3, a: sa, b: bp, c: 0 }, l);
                let mt = mask_int(self.vlanes);
                let m = if self.vtr != VNONE {
                    self.tail_lanes(b, 1, true, l)
                } else {
                    self.vconst(b, mt, trunc_bits(~0u64, self.vlanes), l)
                };
                if t.op == O_LOAD {
                    let fb = self.vsplat_const(b, vt, 0, l);
                    let ops = [sa, idx_v, m, fb];
                    let at4 = b.pool_list(ops[0..4]);
                    let code = (core::OP_SIMD + core::SIMD_GATHER_UNCHECKED as u32) as u16;
                    return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at4, b: 4, c: VNONE }, l);
                }
                let xv = self.vval(b, u, c, t.b);
                let ops = [sa, idx_v, m, xv];
                let at4 = b.pool_list(ops[0..4]);
                let code = (core::OP_SIMD + core::SIMD_SCATTER as u32) as u16 | VOP_UNCHECKED;
                let _ = self.vi(b, Inst { op: O_VOP, ty: T_NONE, aux: code, a: at4, b: 4, c: VNONE }, l);
                return VNONE;
            }
        }
        let iv = self.vval(b, u, c, ga.b);
        let xv = if t.op == O_STORE {
            self.vval(b, u, c, t.b)
        } else {
            VNONE
        };
        let mut v = VNONE;
        for k in 0..self.vlanes {
            let ik = self.vi(b, Inst { op: O_VEXTRACT, ty: it, aux: k as u16, a: iv, b: VNONE, c: VNONE }, l);
            let ak = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: ga.aux & PTR_SCALE, a: ga.a, b: ik, c: ga.c }, l);
            if t.op == O_STORE {
                let xk = self.vi(b, Inst { op: O_VEXTRACT, ty: st, aux: k as u16, a: xv, b: VNONE, c: VNONE }, l);
                let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: t.aux, a: ak, b: xk, c: t.c }, l);
                continue;
            }
            let xk = self.vi(b, Inst { op: O_LOAD, ty: t.ty, aux: t.aux, a: ak, b: VNONE, c: t.c }, l);
            v = if k == 0 {
                self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: xk, b: VNONE, c: VNONE }, l)
            } else {
                self.vi(b, Inst { op: O_VINSERT, ty: vt, aux: k as u16, a: v, b: xk, c: VNONE }, l)
            };
        }
        return v;
    }

    pub(module) fn mul_by_halves(self: &mut Self, b: &mut Body, vt: u8, x: Value, k: u64, l: u32) Value {
        let wt = vec_type(T_I32, 2 * lanes(vt));
        let xw = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let kw = self.vsplat_const(b, wt, k & 0xFFFFFFFF, l);
        let sh = self.vsplat_const(b, vt, 32, l);
        let mut hi = VNONE;
        let mut lo = VNONE;
        if (k & 0xFFFFFFFF) != 0 {
            let p = self.vi(b, Inst { op: O_MUL, ty: wt, aux: 0, a: xw, b: kw, c: 0 }, l);
            lo = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: p, b: VNONE, c: VNONE }, l);
            hi = self.vi(b, Inst { op: O_MULHU, ty: wt, aux: 0, a: xw, b: kw, c: VNONE }, l);
        }
        if k >> 32 != 0 {
            let kh = self.vsplat_const(b, wt, k >> 32, l);
            let q = self.vi(b, Inst { op: O_MUL, ty: wt, aux: 0, a: xw, b: kh, c: 0 }, l);
            hi = if hi == VNONE {
                q
            } else {
                self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: hi, b: q, c: 0 }, l)
            };
        }
        let h64 = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: hi, b: VNONE, c: VNONE }, l);
        let up = self.vi(b, Inst { op: O_SHL, ty: vt, aux: 0, a: h64, b: sh, c: 0 }, l);
        if lo == VNONE {
            return up;
        }
        return self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: lo, b: up, c: 0 }, l);
    }

    pub(module) fn mul_var_by_halves(self: &mut Self, b: &mut Body, vt: u8, x: Value, y: Value, l: u32) Value {
        let wt = vec_type(T_I32, 2 * lanes(vt));
        let sh = self.vsplat_const(b, vt, 32, l);
        let mask = self.vsplat_const(b, vt, 0xFFFFFFFF, l);
        let xw = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let yw = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: y, b: VNONE, c: VNONE }, l);
        let xh64 = self.vi(b, Inst { op: O_LSHR, ty: vt, aux: 0, a: x, b: sh, c: 0 }, l);
        let yh64 = self.vi(b, Inst { op: O_LSHR, ty: vt, aux: 0, a: y, b: sh, c: 0 }, l);
        let xh = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: xh64, b: VNONE, c: VNONE }, l);
        let yh = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: yh64, b: VNONE, c: VNONE }, l);
        let p_lo = self.vi(b, Inst { op: O_MUL, ty: wt, aux: 0, a: xw, b: yw, c: 0 }, l);
        let p_hi = self.vi(b, Inst { op: O_MULHU, ty: wt, aux: 0, a: xw, b: yw, c: VNONE }, l);
        let c1 = self.vi(b, Inst { op: O_MUL, ty: wt, aux: 0, a: xw, b: yh, c: 0 }, l);
        let c2 = self.vi(b, Inst { op: O_MUL, ty: wt, aux: 0, a: xh, b: yw, c: 0 }, l);
        let s1 = self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: p_hi, b: c1, c: 0 }, l);
        let hi_w = self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: s1, b: c2, c: 0 }, l);
        let hi64 = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: hi_w, b: VNONE, c: VNONE }, l);
        let up = self.vi(b, Inst { op: O_SHL, ty: vt, aux: 0, a: hi64, b: sh, c: 0 }, l);
        let lo_raw = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: p_lo, b: VNONE, c: VNONE }, l);
        let lo64 = self.vi(b, Inst { op: O_AND, ty: vt, aux: 0, a: lo_raw, b: mask, c: 0 }, l);
        return self.vi(b, Inst { op: O_OR, ty: vt, aux: 0, a: lo64, b: up, c: 0 }, l);
    }

    pub(module) fn ctr_off_trunc(self: &mut Self, b: &Body, ptr: u32, u: u32, q: Value, i: u32) bool {
        let t = b.insts[i as usize];
        if i == self.vstep || t.op != O_ADD && t.op != O_SUB || !is_int(t.ty) {
            return false;
        }
        let inv = if t.a == q && t.b != q && !self.defined_in(t.b) {
            t.b
        } else if t.b == q && t.a != q && !self.defined_in(t.a) {
            t.a
        } else {
            return false;
        };
        if inv == VNONE || self.lout.contains(&i) {
            return false;
        }
        let ub = b.blocks[u as usize];
        let mut n_trunc: u32 = 0;
        for j in ub.start..ub.start + ub.len {
            let tj = b.insts[j as usize];
            if j == ub.start + ub.len - 1 {
                self.outside_uses(b, tj);
                if self.uses.contains(&i) {
                    return false;
                }
                continue;
            }
            if tj.op == O_TRUNC && tj.a == i {
                if !is_int(tj.ty) || !self.lane_size(tj.ty, ptr) {
                    return false;
                }
                n_trunc += 1;
                continue;
            }
            self.outside_uses(b, tj);
            if self.uses.contains(&i) {
                return false;
            }
        }
        return n_trunc > 0;
    }

    pub(module) fn vector_ind(self: &mut Self, b: &mut Body, t: Inst, vi: Value, c: u32, l: u32) Value {
        let s = self.vi(b, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: vi, b: VNONE, c: VNONE }, l);
        let r = self.vector_ctr(b, t.ty, s, c, l);
        if t.a == self.viv {
            return r;
        }
        let st = b.insts[t.a as usize];
        let (inv, sub_first) = if t.a == self.vstep || st.a == self.viv {
            (st.b, false)
        } else {
            (st.a, st.op == O_SUB)
        };
        let vt = self.lane_ty(t.ty);
        let k = if let Some(kv) = const_bits(b, inv) {
            self.vsplat_const(b, vt, kv, l)
        } else {
            let it = self.vi(b, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: inv, b: VNONE, c: VNONE }, l);
            self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: it, b: VNONE, c: VNONE }, l)
        };
        let a = ast::pick(sub_first, k, r);
        let bv = ast::pick(sub_first, r, k);
        return self.vi(b, Inst { op: st.op, ty: vt, aux: 0, a: a, b: bv, c: VNONE }, l);
    }

    pub(module) fn vector_ctr(self: &mut Self, b: &mut Body, ty: u8, s: Value, c: u32, l: u32) Value {
        if self.vrev {
            let d = self.vconst(b, ty, self.vlanes * (c + 1) - 1, l);
            let lo = self.vi(b, Inst { op: O_SUB, ty: ty, aux: 0, a: s, b: d, c: 0 }, l);
            return self.vector_ramp(b, ty, lo, 0, 1, l);
        }
        return self.vector_ramp(b, ty, s, c, self.vqk, l);
    }

    pub(module) fn ind_at(
        self: &mut Self,
        b: &mut Body,
        qt: u8,
        ty: u8,
        p0: Value,
        r: usize,
        q: Value,
        i0: Value,
        l: u32,
    ) Value {
        let k = self.vivk[r];
        let mut d = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: q, b: i0, c: 0 }, l);
        if self.vqk > 1 {
            if self.vqk.is_power_of_two() {
                let sh = self.vconst(b, qt, self.vqk.trailing_zeros() as u64, l);
                d = self.vi(b, Inst { op: O_LSHR, ty: qt, aux: 0, a: d, b: sh, c: 0 }, l);
            } else {
                let kv = self.vconst(b, qt, self.vqk, l);
                d = self.vi(b, Inst { op: O_UDIV, ty: qt, aux: 0, a: d, b: kv, c: 0 }, l);
            }
        }
        let (qb, tb) = (type_bytes(qt, 8), type_bytes(ty, 8));
        if qb != tb {
            d = self.vi(
                b,
                Inst { op: ast::pick(qb > tb, O_TRUNC, O_ZEXT), ty: ty, aux: 0, a: d, b: VNONE, c: VNONE },
                l,
            );
        }
        let kc = if self.vivs[r] == VNONE {
            self.vconst(b, ty, k & mask_of(type_bits(ty, 8)), l)
        } else {
            self.vivs[r]
        };
        let m = self.vi(b, Inst { op: O_MUL, ty: ty, aux: 0, a: d, b: kc, c: 0 }, l);
        let op = ast::pick(self.vivs[r] != VNONE && self.vivn[r], O_SUB, O_ADD);
        return self.vi(b, Inst { op: op, ty: ty, aux: 0, a: p0, b: m, c: 0 }, l);
    }

    pub(module) fn vector_ramp_by(self: &mut Self, b: &mut Body, ty: u8, s: Value, c: u32, r: usize, l: u32) Value {
        let vt = vec_type(ty, self.vlanes);
        let op = ast::pick(self.vivn[r], O_SUB, O_ADD);
        let k = self.vivs[r];
        let mut s0 = s;
        if c != 0 {
            let cc = self.vconst(b, ty, c * self.vlanes, l);
            let m = self.vi(b, Inst { op: O_MUL, ty: ty, aux: 0, a: k, b: cc, c: 0 }, l);
            s0 = self.vi(b, Inst { op: op, ty: ty, aux: 0, a: s, b: m, c: 0 }, l);
        }
        let mut acc = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: s0, b: VNONE, c: VNONE }, l);
        let lb = type_bits(ty, 8);
        let nw = (self.vlanes * lb + 63) / 64;
        let mut x: u32 = 0;
        while 1u32 << x < self.vlanes {
            let sh = self.vconst(b, ty, x, l);
            let kx = self.vi(b, Inst { op: O_SHL, ty: ty, aux: 0, a: k, b: sh, c: 0 }, l);
            let ks = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: kx, b: VNONE, c: VNONE }, l);
            let w = b.words.len() as u32;
            b.words.resize_default(b.words.len() + nw as usize);
            let mask = mask_of(lb);
            for j in 0..self.vlanes {
                if (j >> x & 1) != 0 {
                    pack_lane(b, w, j, lb, mask);
                }
            }
            let m = self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
            let part = self.vi(b, Inst { op: O_AND, ty: vt, aux: 0, a: ks, b: m, c: VNONE }, l);
            acc = self.vi(b, Inst { op: op, ty: vt, aux: 0, a: acc, b: part, c: VNONE }, l);
            x += 1;
        }
        return acc;
    }

    pub(module) fn vector_ramp(self: &mut Self, b: &mut Body, ty: u8, s: Value, c: u32, k: u64, l: u32) Value {
        let vt = vec_type(ty, self.vlanes);
        let sv = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: s, b: VNONE, c: VNONE }, l);
        let ks = self.ramp_const(b, ty, c, k, l);
        return self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: sv, b: ks, c: VNONE }, l);
    }

    pub(module) fn ramp_const(self: &mut Self, b: &mut Body, ty: u8, c: u32, k: u64, l: u32) Value {
        let vt = vec_type(ty, self.vlanes);
        let lb = type_bits(ty, 8);
        let nw = (self.vlanes * lb + 63) / 64;
        let w = b.words.len() as u32;
        b.words.resize_default(b.words.len() + nw as usize);
        let mask = mask_of(lb);
        for j in 0..self.vlanes {
            pack_lane(b, w, j, lb, ((c * self.vlanes + j) as u64).wrapping_mul(k) & mask);
        }
        return self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
    }

    pub(module) fn vconv(self: &mut Self, b: &mut Body, t: Inst, l: u32) Value {
        let ft = b.type_of(t.a);
        let fl = lane_type(ft);
        let tl = lane_type(t.ty);
        let fb = type_bytes(fl, 8);
        let tb = type_bytes(tl, 8);
        let n = lanes(t.ty);
        let mut v = t.a;
        if (t.op == O_FPTOSI || t.op == O_FPTOUI) && tb < 4 {
            let sg = t.op == O_FPTOSI;
            let it = vec_type(T_I32, n);
            let mut y = self.vi(b, Inst { op: t.op, ty: it, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
            let bits = 8 * tb;
            let hi = ast::pick(sg, (1u64 << (bits - 1) as u64) - 1, (1u64 << bits as u64) - 1);
            let hv = self.vsplat_const(b, it, hi, l);
            if sg {
                let lo = self.vsplat_const(b, it, 0u64.wrapping_sub(1u64 << (bits - 1) as u64), l);
                y = self.vbeat(b, C_SGT, y, lo, l);
            }
            y = self.vbeat(b, ast::pick(sg, C_SLT, C_ULT), y, hv, l);
            return self.vconv(b, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: y, b: VNONE, c: VNONE }, l);
        }
        if (t.op == O_FPTOSI || t.op == O_FPTOUI) && tb > fb {
            v = self.vi(b, Inst { op: O_FPEXT, ty: vec_type(T_F64, n), aux: 0, a: v, b: VNONE, c: VNONE }, l);
            return self.vi(b, Inst { op: t.op, ty: t.ty, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
        }
        if (t.op == O_SITOFP || t.op == O_UITOFP) && fb < tb {
            let it = int_type(tb);
            let e = Inst {
                op: ast::pick(t.op == O_SITOFP, O_SEXT, O_ZEXT),
                ty: vec_type(it, n),
                aux: 0,
                a: v,
                b: VNONE,
                c: VNONE,
            };
            v = self.vconv(b, e, l);
            return self.vi(b, Inst { op: O_SITOFP, ty: t.ty, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
        }
        let mut w = fb;
        while (t.op == O_SEXT || t.op == O_ZEXT) && 2 * w < tb || t.op == O_TRUNC && w > 2 * tb {
            w = ast::pick(t.op == O_TRUNC, w / 2, w * 2);
            v = self.vi(b, Inst { op: t.op, ty: vec_type(int_type(w), n), aux: 0, a: v, b: VNONE, c: VNONE }, l);
        }
        return self.vi(b, Inst { op: t.op, ty: t.ty, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
    }

    pub(module) fn vmask(self: &mut Self, b: &mut Body, m: Value, want: u8, l: u32) Value {
        let mt = b.type_of(m);
        if mt == want {
            return m;
        }
        let op = ast::pick(type_bytes(lane_type(want), 8) > type_bytes(lane_type(mt), 8), O_SEXT, O_TRUNC);
        return self.vconv(b, Inst { op: op, ty: want, aux: 0, a: m, b: VNONE, c: VNONE }, l);
    }

    pub(module) fn vbeat(self: &mut Self, b: &mut Body, rel: u16, x: Value, m: Value, l: u32) Value {
        let vt = b.type_of(x);
        let mk = self.vi(b, Inst { op: O_VCMP, ty: mask_type(vt), aux: rel, a: x, b: m, c: 0 }, l);
        return self.vi(b, Inst { op: O_VSEL, ty: vt, aux: 0, a: mk, b: x, c: m }, l);
    }

    pub(module) fn vsplat(self: &mut Self, b: &mut Body, u: u32, v: Value, l: u32) {
        if v == VNONE || self.in_body(b, u, v) || self.vinv.contains(&v) || self.vone && v == self.viv || self.vivp.contains(
            &v,
        ) || self.vfop.contains(&v) || self.vpsp.contains(&v) || self.vmdp.contains(&v) {
            return;
        }
        if self.vone {
            self.vinv.push(v);
            self.vspl.push(v);
            return;
        }
        let ty = b.type_of(v);
        let vt = vec_type(ty, self.vlanes);
        let mut sv = VNONE;
        if (v & (VPARAM | VFLAG)) == 0 && (b.insts[v as usize].op == O_ICONST || b.insts[v as usize].op == O_FCONST) {
            let t = b.insts[v as usize];
            sv = self.vsplat_const(b, vt, t.a as u64 | t.b as u64 << 32, l);
        } else {
            sv = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l);
        }
        self.vinv.push(v);
        self.vspl.push(sv);
    }

    pub(module) const fn lane_ty(self: &Self, t: u8) u8 {
        return if self.vone {
            t
        } else {
            vec_type(t, self.vlanes)
        };
    }

    pub(module) fn vround_away(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        if self.vrnda {
            let at = b.pool_list([x][0..1]);
            return self.vi(
                b,
                Inst { op: O_VOP, ty: vt, aux: lane_code(core::SIMD_ROUND_EVEN) | VOP_NUM, a: at, b: 1, c: VNONE },
                l,
            );
        }
        let d = lane_type(vt) == T_F64;
        let it = vec_type(ast::pick(d, T_I64, T_I32), lanes(vt));
        let (half, sign) = if d {
            (0x3FDFFFFFFFFFFFFFu64, 1u64 << 63)
        } else {
            (0x3EFFFFFFu64, 1u64 << 31)
        };
        let xi = self.vi(b, Inst { op: O_BITCAST, ty: it, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let sm = self.vsplat_const(b, it, sign, l);
        let s = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: xi, b: sm, c: VNONE }, l);
        let hb = self.vsplat_const(b, it, half, l);
        let o = self.vi(b, Inst { op: O_OR, ty: it, aux: 0, a: s, b: hb, c: VNONE }, l);
        let c = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: o, b: VNONE, c: VNONE }, l);
        let a = self.vi(b, Inst { op: O_FADD, ty: vt, aux: 0, a: x, b: c, c: VNONE }, l);
        let at = b.pool_list([a][0..1]);
        return self.vi(b, Inst { op: O_VOP, ty: vt, aux: lane_code(core::SIMD_TRUNC), a: at, b: 1, c: VNONE }, l);
    }

    pub(module) fn swar_count(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        let wt = vec_type(T_I64, type_bytes(vt, 8) / 8);
        let mut v = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let steps: [(u64, u64); 3] = [(1, 0x5555555555555555), (2, 0x3333333333333333), (4, 0x0F0F0F0F0F0F0F0F)];
        for q in 0..3 {
            let (s, m) = steps[q];
            let ks = self.vsplat_const(b, wt, s, l);
            let km = self.vsplat_const(b, wt, m, l);
            let sh = self.vi(b, Inst { op: O_LSHR, ty: wt, aux: 0, a: v, b: ks, c: 0 }, l);
            if q == 0 {
                let a = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: sh, b: km, c: 0 }, l);
                v = self.vi(b, Inst { op: O_SUB, ty: wt, aux: 0, a: v, b: a, c: 0 }, l);
            } else if q == 1 {
                let a = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: v, b: km, c: 0 }, l);
                let c = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: sh, b: km, c: 0 }, l);
                v = self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: a, b: c, c: 0 }, l);
            } else {
                let a = self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: v, b: sh, c: 0 }, l);
                v = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: a, b: km, c: 0 }, l);
            }
        }
        v = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l);
        return self.byte_sums(b, vt, v, l);
    }

    pub(module) const fn count_cost(self: &Self, eb: u32, nb: u32) u32 {
        let tbl = self.by_table(nb);
        let bytes = ast::pick(tbl, 6u32, 9u32);
        if eb == 1 {
            return bytes;
        }
        if tbl && (self.vsumw & sumw_bit(1, eb)) != 0 {
            return bytes + 1;
        }
        return bytes + 2 * eb.trailing_zeros() as u32 + 1;
    }

    pub(module) const fn by_table(self: &Self, nb: u32) bool {
        return self.vtbl && nb >= 16;
    }

    pub(module) fn nibble_count(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        let nb = type_bytes(vt, 8);
        let bt = vec_type(T_I8, nb);
        let ht = vec_type(T_I16, nb / 2);
        let y = if vt == bt {
            x
        } else {
            self.vi(b, Inst { op: O_BITCAST, ty: bt, aux: 0, a: x, b: VNONE, c: VNONE }, l)
        };
        let w = b.words.len() as u32;
        for k in 0..nb / 8 {
            b.words.push(ast::pick(k % 2 == 0, 0x0302020102010100u64, 0x0403030203020201u64));
        }
        let tbl = self.vi(b, Inst { op: O_WCONST, ty: bt, aux: 0, a: w, b: nb / 8, c: VNONE }, l);
        let k15 = self.vsplat_const(b, bt, 0x0F, l);
        let k4 = self.vsplat_const(b, ht, 4, l);
        let lo = self.vi(b, Inst { op: O_AND, ty: bt, aux: 0, a: y, b: k15, c: 0 }, l);
        let yh = self.vi(b, Inst { op: O_BITCAST, ty: ht, aux: 0, a: y, b: VNONE, c: VNONE }, l);
        let sh = self.vi(b, Inst { op: O_LSHR, ty: ht, aux: 0, a: yh, b: k4, c: 0 }, l);
        let shb = self.vi(b, Inst { op: O_BITCAST, ty: bt, aux: 0, a: sh, b: VNONE, c: VNONE }, l);
        let hi = self.vi(b, Inst { op: O_AND, ty: bt, aux: 0, a: shb, b: k15, c: 0 }, l);
        let code = (core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32) as u16;
        let ol = [tbl, lo];
        let al = b.pool_list(ol[0..2]);
        let cl = self.vi(b, Inst { op: O_VOP, ty: bt, aux: code, a: al, b: 2, c: VNONE }, l);
        let oh = [tbl, hi];
        let ah = b.pool_list(oh[0..2]);
        let ch = self.vi(b, Inst { op: O_VOP, ty: bt, aux: code, a: ah, b: 2, c: VNONE }, l);
        let cs = self.vi(b, Inst { op: O_ADD, ty: bt, aux: 0, a: cl, b: ch, c: 0 }, l);
        if vt == bt {
            return cs;
        }
        let eb = type_bytes(lane_type(vt), 8);
        if (self.vsumw & sumw_bit(1, eb)) != 0 {
            let z = self.vsplat_const(b, vt, 0, l);
            return self.vi(b, Inst { op: O_VSUMW, ty: vt, aux: 0, a: z, b: cs, c: VNONE }, l);
        }
        if eb == 4 && (self.vdot & 1) != 0 {
            let z = self.vsplat_const(b, vt, 0, l);
            let ones = self.vsplat_const(b, bt, 1, l);
            return self.vi(b, Inst { op: O_VDOT, ty: vt, aux: 0, a: z, b: cs, c: ones }, l);
        }
        let v = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: cs, b: VNONE, c: VNONE }, l);
        return self.byte_sums(b, vt, v, l);
    }

    fn alternate(self: &mut Self, b: &mut Body, parts: &mut Vector<Value>, l: u32) bool {
        let p0 = parts[0];
        let p1 = parts[1];
        if (p0 & (VPARAM | VFLAG)) != 0 || (p1 & (VPARAM | VFLAG)) != 0 || p0 == VNONE || p1 == VNONE {
            return false;
        }
        let t0 = b.insts[p0 as usize];
        let t1 = b.insts[p1 as usize];
        if !lane_wise(t0.op) || !lane_wise(t1.op) || t0.ty != t1.ty || !is_vec(t0.ty) {
            return false;
        }
        let (xa, xb) = unzipped(b, t0.a, 0);
        let (ya, yb) = unzipped(b, t0.b, 0);
        let (ua, ub) = unzipped(b, t1.a, 1);
        let (va, vb) = unzipped(b, t1.b, 1);
        if xa == VNONE || ya == VNONE || !same_access(b, xa, ua) || !same_access(b, xb, ub) || !same_access(b, ya, va) || !same_access(
            b,
            yb,
            vb,
        ) {
            return false;
        }
        let mt = mask_type(t0.ty);
        let mb = type_bytes(mt, 8);
        let lb = type_bits(lane_type(mt), 8);
        let mut m = mask_of(lb);
        let mut w = 2 * lb;
        while w < 64 {
            m |= m << w as u64;
            w *= 2;
        }
        let ins = [(xa, ya), (xb, yb)];
        for k in 0..2usize {
            let (x, y) = ins[k];
            let e = self.vi(b, Inst { op: t0.op, ty: t0.ty, aux: t0.aux, a: x, b: y, c: t0.c }, l);
            if t0.op == t1.op {
                parts[k] = e;
                continue;
            }
            let o = self.vi(b, Inst { op: t1.op, ty: t0.ty, aux: t1.aux, a: x, b: y, c: t1.c }, l);
            let wa = b.words.len() as u32;
            let nw = (mb + 7) / 8;
            for q in 0..nw {
                b.words.push(
                    if lb == 64 && q % 2 == 1 {
                        0
                    } else {
                        m & mask_of(8 * mb.min(8))
                    },
                );
            }
            let mk = self.vi(b, Inst { op: O_WCONST, ty: mt, aux: 0, a: wa, b: nw, c: VNONE }, l);
            parts[k] = self.vi(b, Inst { op: O_VSEL, ty: t0.ty, aux: 0, a: mk, b: e, c: o }, l);
        }
        return true;
    }

    pub(module) fn smear_clz(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        let bits = type_bits(lane_type(vt), 8);
        let mut v = x;
        let mut s: u32 = 1;
        while s < bits {
            let ks = self.vsplat_const(b, vt, s, l);
            let sh = self.vi(b, Inst { op: O_LSHR, ty: vt, aux: 0, a: v, b: ks, c: 0 }, l);
            v = self.vi(b, Inst { op: O_OR, ty: vt, aux: 0, a: v, b: sh, c: 0 }, l);
            s *= 2;
        }
        let one = [v];
        let at = b.pool_list(one[0..1]);
        let code = (core::OP_SIMD + core::SIMD_POPCNT as u32) as u16;
        let n = self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 1, c: VNONE }, l);
        let w = self.vsplat_const(b, vt, bits, l);
        return self.vi(b, Inst { op: O_SUB, ty: vt, aux: 0, a: w, b: n, c: 0 }, l);
    }

    fn byte_sums(self: &mut Self, b: &mut Body, vt: u8, v0: Value, l: u32) Value {
        let eb = type_bytes(lane_type(vt), 8);
        let mut v = v0;
        let mut s: u64 = 8;
        while s < 8 * eb as u64 {
            let ks = self.vsplat_const(b, vt, s, l);
            let sh = self.vi(b, Inst { op: O_LSHR, ty: vt, aux: 0, a: v, b: ks, c: 0 }, l);
            v = self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: v, b: sh, c: 0 }, l);
            s *= 2;
        }
        if eb > 1 {
            let km = self.vsplat_const(b, vt, 0xFF, l);
            v = self.vi(b, Inst { op: O_AND, ty: vt, aux: 0, a: v, b: km, c: 0 }, l);
        }
        return v;
    }

    pub(module) fn vsplat_const(self: &mut Self, b: &mut Body, vt: u8, x: u64, l: u32) Value {
        if !is_vec(vt) {
            let op = ast::pick(is_float(vt), O_FCONST, O_ICONST);
            let v = x & if type_bits(vt, 8) >= 64 {
                ~0u64
            } else {
                (1u64 << type_bits(vt, 8) as u64) - 1
            };
            return self.vi(b, Inst { op: op, ty: vt, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE }, l);
        }
        let (w, nw) = splat_words(b, vt, x);
        return self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
    }

    pub(module) const fn identity(self: &Self, b: &Body, op: u8, ty: u8) u64 {
        let _ = b;
        if op == O_AND {
            return 0xFFFFFFFFFFFFFFFF;
        }
        if op == O_FADD {
            return ast::pick(ty == T_F32, 0x80000000u64, 0x8000000000000000u64);
        }
        if op == O_MUL {
            return 1;
        }
        if op == O_FMUL {
            return ast::pick(ty == T_F32, 0x3F800000u64, 0x3FF0000000000000u64);
        }
        return 0;
    }

    pub(module) fn vval(self: &Self, b: &Body, u: u32, c: u32, v: Value) Value {
        if self.vone && v == self.viv {
            return self.vqc[c as usize];
        }
        if self.vctr && v == self.viv {
            return self.vctrv[c as usize];
        }
        if v == self.vstep && v != VNONE && !self.vone {
            return self.vstepv[c as usize];
        }
        for r in 0..self.vivp.len() {
            if self.vivp[r] == v {
                return self.vivv[r * self.vnc as usize + c as usize];
            }
        }
        for r in 0..self.vfop.len() {
            if self.vfop[r] == v {
                return self.vfov[r * self.vnc as usize + c as usize];
            }
        }
        for ps in 0..self.vpsp.len() {
            if self.vpsp[ps] == v {
                return self.vpxv[ps * self.vnc as usize + c as usize];
            }
        }
        for m in 0..self.vmdp.len() {
            if self.vmdp[m] == v {
                return self.vmd_cur[m * self.vnc as usize + c as usize];
            }
        }
        if self.in_body(b, u, v) {
            let ub = b.blocks[u as usize];
            return self.vmap[(c * ub.len + v - ub.start) as usize];
        }
        for k in 0..self.vinv.len() {
            if self.vinv[k] == v {
                return self.vspl[k];
            }
        }
        if self.vone && !self.defined_in(v) {
            return v;
        }
        assert(false, "loops: a vector operand without a splat");
        return VNONE;
    }

    pub(module) const fn all_powers(self: &Self, b: &Body, u: u32) bool {
        if !self.vone || self.vred.len() == 0 {
            return false;
        }
        for r in 0..self.vred.len() {
            let t = b.insts[self.vrup[r] as usize];
            let o = ast::pick(t.a == self.vred[r], t.b, t.a);
            if t.op != O_MUL || self.defined_in(o) || self.in_body(b, u, o) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn vpowers(self: &mut Self, b: &mut Body, u: u32, nv: u32, l: u32) {
        self.vpow.truncate(0);
        for r in 0..self.vred.len() {
            let t = b.insts[self.vrup[r] as usize];
            let o = ast::pick(t.a == self.vred[r], t.b, t.a);
            if !self.vone || t.op != O_MUL || self.defined_in(o) || self.in_body(b, u, o) || nv < 2 {
                self.vpow.push(VNONE);
                continue;
            }
            let mut p = o;
            if (nv & nv - 1) == 0 {
                for _ in 0..nv.trailing_zeros() {
                    p = self.vi(b, Inst { op: O_MUL, ty: t.ty, aux: 0, a: p, b: p, c: VNONE }, l);
                }
            } else {
                for _ in 1..nv {
                    p = self.vi(b, Inst { op: O_MUL, ty: t.ty, aux: 0, a: p, b: o, c: VNONE }, l);
                }
            }
            self.vpow.push(p);
        }
    }

    pub(module) fn int_mask(self: &mut Self, b: &mut Body, u: u32, c: u32, v: Value, when: bool, l: u32) Value {
        let ci = b.insts[v as usize];
        let mt = mask_int(self.vlanes);
        let code = cmp_code(ci);
        let m = if code != NONE16 {
            let ops = [self.vval(b, u, c, ci.a), self.vval(b, u, c, ci.b)];
            let at2 = b.pool_list(ops[0..2]);
            self.vi(b, Inst { op: O_VOP, ty: mt, aux: code, a: at2, b: 2, c: VNONE }, l)
        } else {
            let mv = self.vval(b, u, c, v);
            let z = self.vsplat_const(b, b.type_of(mv), 0u64, l);
            let ops = [mv, z];
            let at2 = b.pool_list(ops[0..2]);
            let lt_s = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16 | VOP_SIGNED;
            self.vi(b, Inst { op: O_VOP, ty: mt, aux: lt_s, a: at2, b: 2, c: VNONE }, l)
        };
        if when {
            return m;
        }
        let full = self.vconst(b, mt, mask_of(self.vlanes), l);
        return self.vi(b, Inst { op: O_XOR, ty: mt, aux: 0, a: m, b: full, c: 0 }, l);
    }

    pub(module) const fn red_code(self: &Self, b: &Body, r: u32) u16 {
        let f = self.vfr[r as usize];
        if b.insts[self.vrup[r as usize] as usize].op == O_SELECT && (f == core::SIMD_MIN || f == core::SIMD_MAX) && self.vminnum == VMIN_EXACT {
            return (core::OP_SIMD + f as u32) as u16;
        }
        return lane_code(f);
    }

    pub(module) const fn side_load(self: &Self, i: u32) u32 {
        for x in 0..self.lcl.len() {
            if self.lcl[x] == i {
                return x as u32;
            }
        }
        return NONE;
    }

    pub(module) const fn cond_store(self: &Self, i: u32) u32 {
        for x in 0..self.lcs.len() {
            if self.lcs[x] == i {
                return x as u32;
            }
        }
        return NONE;
    }

    pub(module) fn red_of(self: &Self, i: u32) u32 {
        for r in 0..self.vrup.len() {
            if self.vrup[r] == i {
                return r as u32;
            }
        }
        assert(false, "loops: no reduction for the update");
        return 0;
    }

    pub(module) fn minmax(self: &mut Self, b: &Body, ptr: u32, fmath: u8, u: u32, pv: Value, a: u32) u16 {
        let s = b.insts[a as usize];
        let ty = s.ty;
        if !(is_int(ty) && ty != T_I128 || is_float(ty) && (fmath & FM_NSZ) != 0) || !self.lane_size(ty, ptr) || !self.in_body(
            b,
            u,
            s.a,
        ) {
            return NONE16;
        }
        let c = b.insts[s.a as usize];
        let x = ast::pick(s.b == pv, s.c, s.b);
        if s.b != pv && s.c != pv || x == pv || c.op != O_ICMP && c.op != O_FCMP || !(c.a == x && c.b == pv || c.a == pv && c.b == x) {
            return NONE16;
        }
        if self.reads(b, u, pv) != 2 || self.reads(b, u, a) != 1 || self.reads(b, u, s.a) != 1 {
            return NONE16;
        }
        let mut rel = c.aux;
        if c.a == pv && c.op == O_FCMP && rel >= C_OLT && rel <= C_OGE {
            rel ^= 2;
        } else if c.a == pv {
            rel = mirror(rel);
        }
        if s.b == pv {
            if c.op != O_FCMP {
                rel = opposite(rel);
            } else if (fmath & FM_FINITE) != 0 && rel >= C_OLT && rel <= C_OGE {
                rel = C_OLT + C_OGE - rel;
            } else {
                return NONE16;
            }
        }
        let less = rel == C_SLT || rel == C_SLE || rel == C_ULT || rel == C_ULE || rel == C_OLT || rel == C_OLE;
        let more = rel == C_SGT || rel == C_SGE || rel == C_UGT || rel == C_UGE || rel == C_OGT || rel == C_OGE;
        if !less && !more {
            return NONE16;
        }
        return if rel == C_SLE {
            C_SLT
        } else if rel == C_ULE {
            C_ULT
        } else if rel == C_OLE {
            C_OLT
        } else if rel == C_SGE {
            C_SGT
        } else if rel == C_UGE {
            C_UGT
        } else if rel == C_OGE {
            C_OGT
        } else {
            rel
        };
    }

    pub(module) fn call_red(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) u8 {
        let t = b.insts[a as usize];
        if t.op != O_CALL || t.a as usize >= self.vfn.len() || t.aux != 2 || !is_float(t.ty) || !self.lane_size(
            t.ty,
            ptr,
        ) {
            return 0;
        }
        let f = self.vfn[t.a as usize];
        let x = b.pool[t.c as usize];
        let y = b.pool[t.c as usize + 1];
        if f != core::SIMD_MIN && f != core::SIMD_MAX || x == pv == (y == pv) || b.type_of(x) != t.ty || b.type_of(y) != t.ty || self.reads(
            b,
            u,
            pv,
        ) != 1 || self.reads(b, u, a) != 1 {
            return 0;
        }
        return f;
    }

    pub(module) fn ieee_red(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) u8 {
        let t = b.insts[a as usize];
        if !self.vfloat || !is_float(t.ty) || !self.lane_size(t.ty, ptr) || !self.in_body(b, u, t.a) || !self.in_body(
            b,
            u,
            t.b,
        ) || !self.in_body(b, u, t.c) {
            return 0;
        }
        let q = b.insts[t.b as usize];
        let r = b.insts[t.c as usize];
        if q.op != O_FADD || r.op != O_SELECT || r.b != t.b || !self.in_body(b, u, r.a) || !self.in_body(b, u, r.c) {
            return 0;
        }
        let (x, y) = (q.a, q.b);
        let c2 = b.insts[t.a as usize];
        let c1 = b.insts[r.a as usize];
        let k = b.insts[r.c as usize];
        let nan = c2.op == O_FCMP && (c2.aux == C_UNE || c2.aux == C_UNO) && c2.a == c2.b && c1.op == O_FCMP && (c1.aux == C_UNE || c1.aux == C_UNO) && c1.a == c1.b;
        if !nan || !(c1.a == x && c2.a == y || c1.a == y && c2.a == x) || x == y || !(x == pv || y == pv) || k.op != O_SELECT || !self.in_body(
            b,
            u,
            k.a,
        ) || !self.in_body(b, u, k.b) || !self.in_body(b, u, k.c) {
            return 0;
        }
        let ce = b.insts[k.a as usize];
        let e = b.insts[k.b as usize];
        let m = b.insts[k.c as usize];
        if ce.op != O_FCMP || ce.aux != C_OEQ || !of_pair(ce, x, y) || e.op != O_BITCAST || !self.in_body(b, u, e.a) || m.op != O_SELECT || !of_pair(
            m,
            x,
            y,
        ) || !self.in_body(b, u, m.a) {
            return 0;
        }
        let w = b.insts[e.a as usize];
        let cg = b.insts[m.a as usize];
        if w.op != O_AND && w.op != O_OR || !self.in_body(b, u, w.a) || !self.in_body(b, u, w.b) || cg.op != O_FCMP || cg.aux != C_OGT && cg.aux != C_OLT || !of_pair(
            cg,
            x,
            y,
        ) {
            return 0;
        }
        let (wa, wb) = (b.insts[w.a as usize], b.insts[w.b as usize]);
        if wa.op != O_BITCAST || wb.op != O_BITCAST || !(wa.a == x && wb.a == y || wa.a == y && wb.a == x) {
            return 0;
        }
        let max = cg.aux == C_OGT == (m.b == cg.a);
        if max != (w.op == O_AND) {
            return 0;
        }
        let parts = [t.a, t.b, t.c, r.a, r.c, k.a, k.b, k.c, e.a, w.a, w.b, m.a];
        for j in 0usize..12 {
            if self.reads(b, u, parts[j]) != ast::pick(j == 1, 2u32, 1) {
                return 0;
            }
        }
        if self.reads(b, u, pv) != 7 || self.reads(b, u, a) != 1 {
            return 0;
        }
        let ub = b.blocks[u as usize];
        for j in 0usize..12 {
            self.vk[(parts[j] - ub.start) as usize] = VK_RCMP;
        }
        return ast::pick(max, core::SIMD_MAXIMUM, core::SIMD_MINIMUM);
    }

    pub(module) fn num_red(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) u8 {
        let t = b.insts[a as usize];
        let x = t.b;
        if self.vminnum == 0 || !self.vfloat || !is_float(t.ty) || !self.lane_size(t.ty, ptr) || x == pv || !self.in_body(
            b,
            u,
            t.a,
        ) || !self.in_body(b, u, t.c) {
            return 0;
        }
        let c1 = b.insts[t.a as usize];
        let s2 = b.insts[t.c as usize];
        if c1.op != O_FCMP || !of_pair(c1, x, pv) || s2.op != O_SELECT || s2.c != pv || !self.in_body(b, u, s2.a) || !self.in_body(
            b,
            u,
            s2.b,
        ) {
            return 0;
        }
        let rel = ast::pick(
            c1.a == x,
            c1.aux,
            ast::pick(c1.aux == C_OLT, C_OGT, ast::pick(c1.aux == C_OGT, C_OLT, 0u16)),
        );
        let c2 = b.insts[s2.a as usize];
        let s3 = b.insts[s2.b as usize];
        if rel != C_OLT && rel != C_OGT || c2.op != O_FCMP || c2.aux != C_OEQ || !of_pair(c2, x, pv) || s3.op != O_SELECT || !of_pair(
            s3,
            x,
            pv,
        ) || !self.in_body(b, u, s3.a) {
            return 0;
        }
        let (sx, neg) = sign_test(b, s3.a);
        if sx != x {
            return 0;
        }
        let min = rel == C_OLT;
        if neg == min != (s3.b == x) {
            return 0;
        }
        let parts = [t.a, t.c, s2.a, s2.b];
        for j in 0usize..4 {
            if self.reads(b, u, parts[j]) != 1 {
                return 0;
            }
        }
        if self.reads(b, u, pv) != 4 || self.reads(b, u, a) != 1 {
            return 0;
        }
        let ub = b.blocks[u as usize];
        for j in 0usize..4 {
            self.vk[(parts[j] - ub.start) as usize] = VK_RCMP;
        }
        if self.reads(b, u, s3.a) == 1 {
            self.vk[(s3.a - ub.start) as usize] = VK_RCMP;
        }
        return ast::pick(min, core::SIMD_MIN, core::SIMD_MAX);
    }

    pub(module) fn carry(self: &mut Self, b: &Body, u: u32, nv: u32) {
        self.vcar.truncate(0);
        if self.vone || self.vexit || self.vtail || self.vrev || self.vmodk != self.vlanes * nv {
            return;
        }
        let ub = b.blocks[u as usize];
        let mut bases = Vector::<Value>::new();
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op != O_LOAD && t.op != O_STORE || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
                continue;
            }
            let root = slot_root(b, t.a);
            if root == VNONE {
                continue;
            }
            let ty = if t.op == O_LOAD {
                t.ty
            } else {
                b.type_of(t.b)
            };
            let a = b.insts[t.a as usize];
            let whole = self.kind(b, u, t.a) == VK_MADDR && a.a == root && mod_k(b, b.insts[a.b as usize]) == self.vlanes * nv && scale_of(
                a,
            ) == type_bytes(ty, 8) && (t.aux & MEM_VOLATILE) == 0;
            let g = self.car_of(t.a, t.c);
            if !whole || g == NONE && bases.contains(&root) || g != NONE && self.car_ty(b, u, t.a) != ty {
                self.vcar.truncate(0);
                return;
            }
            if g == NONE {
                if !slot_private(b, root) {
                    self.vcar.truncate(0);
                    return;
                }
                bases.push(root);
                self.vcar.push((t.a, t.c, t.aux));
            }
        }
    }

    pub(module) const fn car_of(self: &Self, a: Value, off: u32) u32 {
        for g in 0..self.vcar.len() {
            if self.vcar[g].0 == a && self.vcar[g].1 == off {
                return g as u32;
            }
        }
        return NONE;
    }

    const fn car_ty(self: &Self, b: &Body, u: u32, a: Value) u8 {
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_LOAD && t.a == a {
                return t.ty;
            }
            if t.op == O_STORE && t.a == a {
                return b.type_of(t.b);
            }
        }
        return T_NONE;
    }

    pub(module) const fn car_at(self: &Self, b: &Body, u: u32, a: Value) (Value, u8) {
        return (b.insts[a as usize].a, self.car_ty(b, u, a));
    }

    pub(module) const fn call_other(self: &Self, b: &Body, i: u32) Value {
        let t = b.insts[i as usize];
        if t.op == O_SELECT && is_op(b, t.b, O_FADD) {
            let q = b.insts[t.b as usize];
            return ast::pick(self.vred.contains(&q.a), q.b, q.a);
        }
        if t.op == O_SELECT {
            return t.b;
        }
        let x = b.pool[t.c as usize];
        return if self.vred.contains(&x) {
            b.pool[t.c as usize + 1]
        } else {
            x
        };
    }

    pub(module) fn cond_red(self: &mut Self, b: &Body, ptr: u32, fmath: u8, u: u32, pv: Value, a: u32) Value {
        let s = b.insts[a as usize];
        let w = ast::pick(s.b == pv, s.c, s.b);
        if !self.in_body(b, u, s.a) || s.b == pv == (s.c == pv) || !self.in_body(b, u, w) {
            return VNONE;
        }
        let t = b.insts[w as usize];
        let ty = s.ty;
        let int_op = t.op == O_ADD || t.op == O_SUB && t.a == pv || t.op == O_AND || t.op == O_OR || t.op == O_XOR || t.op == O_MUL && type_bytes(
            ty,
            ptr,
        ) < 8;
        let f_op = (t.op == O_FADD || t.op == O_FMUL) && (fmath & FM_ASSOC) != 0;
        if !(is_int(ty) && ty != T_I128 && int_op || is_float(ty) && f_op) || t.ty != ty || t.a == pv == (t.b == pv) || self.reads(
            b,
            u,
            pv,
        ) != 2 || self.reads(b, u, w) != 1 || self.reads(b, u, a) != 1 {
            return VNONE;
        }
        return w;
    }

    pub(module) fn bool_red(self: &mut Self, b: &Body, ptr: u32, p: u32, u: u32, k: u32, pv: Value, a: u32) u8 {
        let s = b.insts[a as usize];
        let x = ast::pick(s.b == pv, s.c, s.b);
        if s.ty != T_I8 || s.a != pv || s.b == pv == (s.c == pv) || !self.in_body(b, u, x) || self.reads(b, u, pv) != 2 || self.reads(
            b,
            u,
            a,
        ) != 1 || !self.lane_size(T_I8, ptr) {
            return 0;
        }
        let op = b.insts[x as usize].op;
        let init = b.edge_arg(term(b, p).a, k);
        if op != O_ICMP && op != O_FCMP && op != O_AND && op != O_OR && op != O_XOR || !is_const(b, init) || (raw_const(
            b,
            init,
        ) & 0xFF) > 1 {
            return 0;
        }
        return ast::pick(s.b == pv, O_OR, O_AND);
    }

    pub(module) fn last_match(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) bool {
        let s = b.insts[a as usize];
        let ty = s.ty;
        if self.vrev || self.vexit || self.vsigned || s.b == pv == (s.c == pv) || !self.in_body(b, u, s.a) {
            return false;
        }
        if !(is_int(ty) && ty != T_I128 || is_float(ty)) || !self.lane_size(ty, ptr) || !self.lane_size(
            b.type_of(self.viv),
            ptr,
        ) {
            return false;
        }
        if self.reads(b, u, pv) != 1 || self.reads(b, u, a) != 1 {
            return false;
        }
        self.vlmp.push(pv);
        self.vlma.push(a);
        self.vlminv.push(s.b == pv);
        return true;
    }

    pub(module) const fn pscan_of(self: &Self, a: u32) u32 {
        for ps in 0..self.vpsa.len() {
            if self.vpsa[ps] == a {
                return ps as u32;
            }
        }
        return NONE;
    }

    pub(module) const fn pscan_param(self: &Self, pv: Value) u32 {
        for ps in 0..self.vpsp.len() {
            if self.vpsp[ps] == pv {
                return ps as u32;
            }
        }
        return NONE;
    }

    pub(module) const fn is_red_rcmp(self: &Self, b: &Body, i: u32) bool {
        for r in 0..self.vred.len() {
            if self.vcw[r] == i {
                return true;
            }
            let up = b.insts[self.vrup[r] as usize];
            if up.op == O_SELECT && up.a == i {
                return true;
            }
        }
        return false;
    }

    fn minmax_parts(self: &mut Self, b: &Body, u: u32, i: u32) (u16, Value, Value, u32) {
        let ub = b.blocks[u as usize];
        let s = b.insts[i as usize];
        if s.op != O_SELECT || !(is_int(s.ty) && s.ty != T_I128 && s.ty != T_PTR) || s.b == s.c || !self.in_body(
            b,
            u,
            s.a,
        ) {
            return (0, VNONE, VNONE, NONE);
        }
        let cmp = s.a;
        if self.vid[(cmp - ub.start) as usize] != 0 || self.vk[(cmp - ub.start) as usize] != 0 || self.reads(b, u, cmp) != 1 {
            return (0, VNONE, VNONE, NONE);
        }
        let c = b.insts[cmp as usize];
        if c.op != O_ICMP || !(c.a == s.b && c.b == s.c || c.a == s.c && c.b == s.b) {
            return (0, VNONE, VNONE, NONE);
        }
        let r = ast::pick(c.a == s.c, mirror(c.aux), c.aux);
        let rel: u16 = if r == C_SLT || r == C_SLE {
            C_SLT
        } else if r == C_ULT || r == C_ULE {
            C_ULT
        } else if r == C_SGT || r == C_SGE {
            C_SGT
        } else if r == C_UGT || r == C_UGE {
            C_UGT
        } else {
            0
        };
        if rel == 0 {
            return (0, VNONE, VNONE, NONE);
        }
        return (rel, s.b, s.c, cmp);
    }

    // Recognizes associative prefix-scan recurrences (`acc = acc op expr` for add/xor/and/or/fadd,
    // or affine min/max `acc = min/max(acc + c, expr)` with `ARITH_NSW`/`ARITH_NUW` non-wrapping
    // proof) so `vectorize` can emit an intra-vector Hillis-Steele prefix scan + cross-vector carry.
    pub(module) fn prefix_scan(self: &mut Self, b: &Body, ptr: u32, fmath: u8, u: u32, pv: Value, a: u32) bool {
        if self.vone || self.vrev || self.vexit {
            return false;
        }
        let ub = b.blocks[u as usize];
        if self.vid[(a - ub.start) as usize] != 0 || self.vk[(a - ub.start) as usize] != 0 {
            return false;
        }
        let at = b.insts[a as usize];
        let ty = b.params[(pv & ~VPARAM) as usize];
        if at.ty != ty {
            return false;
        }
        let mut op: u8 = 0;
        let mut rel: u16 = 0;
        let mut step: u64 = 0;
        let mut sub = false;
        let mut carried = VNONE;
        let mut scan_pv_reads: u32 = 0;
        let mut stack: [Value; 16] = [VNONE; 16];
        let mut sp: usize = 0;
        let mut leaves: [Value; 8] = [VNONE; 8];
        let mut nleaves: usize = 0;
        let mut ints: [u32; 32] = [0; 32];
        let mut nints: usize = 0;
        if at.op == O_SELECT {
            let (r0, b0, c0, cmp0) = self.minmax_parts(b, u, a);
            if r0 == 0 {
                return false;
            }
            rel = r0;
            ints[nints] = cmp0;
            nints += 1;
            stack[sp] = c0;
            sp += 1;
            stack[sp] = b0;
            sp += 1;
            let signed = rel == C_SLT || rel == C_SGT;
            let need = ast::pick(signed, ARITH_NSW, ARITH_NUW);
            let bits = type_bits(ty, ptr);
            while sp > 0 {
                sp -= 1;
                let v = stack[sp];
                if v == pv {
                    if carried != VNONE {
                        return false;
                    }
                    carried = pv;
                    scan_pv_reads = 2;
                    continue;
                }
                if self.in_body(b, u, v) && self.vid[(v - ub.start) as usize] == 0 && self.vk[(v - ub.start) as usize] == 0 && self.reads(
                    b,
                    u,
                    v,
                ) == 2 {
                    let vi = b.insts[v as usize];
                    if (vi.op == O_ADD || vi.op == O_SUB) && vi.ty == ty && (vi.a == pv && is_const(b, vi.b) || vi.op == O_ADD && vi.b == pv && is_const(
                        b,
                        vi.a,
                    )) {
                        if carried != VNONE || (vi.aux & need) == 0 || nints >= 32 {
                            return false;
                        }
                        let kv = ast::pick(vi.a == pv, vi.b, vi.a);
                        let raw = raw_const(b, kv) & mask_of(bits);
                        if !signed {
                            step = raw;
                            sub = vi.op == O_SUB;
                        } else {
                            let sv = int_value(raw, bits, true);
                            if sv == smin(bits) {
                                return false;
                            }
                            sub = ast::pick(vi.op == O_ADD, sv < 0, sv > 0);
                            step = ast::pick(sv < 0, (-sv) as u64, sv as u64);
                        }
                        if step == 0 {
                            return false;
                        }
                        carried = v;
                        scan_pv_reads = 1;
                        ints[nints] = v;
                        nints += 1;
                        continue;
                    }
                    if vi.op == O_SELECT && vi.ty == ty {
                        let (r1, b1, c1, cmp1) = self.minmax_parts(b, u, v);
                        if r1 == rel {
                            if nints + 2 > 32 || sp + 2 > 16 {
                                return false;
                            }
                            ints[nints] = v;
                            nints += 1;
                            ints[nints] = cmp1;
                            nints += 1;
                            stack[sp] = c1;
                            sp += 1;
                            stack[sp] = b1;
                            sp += 1;
                            continue;
                        }
                    }
                }
                if nleaves >= 8 {
                    return false;
                }
                leaves[nleaves] = v;
                nleaves += 1;
            }
        } else {
            let dead_addo = at.op == O_ADDO && !self.flag_used(b, u, a);
            let int_ok = is_int(ty) && ty != T_I128 && ty != T_PTR && (at.op == O_ADD || dead_addo || at.op == O_XOR || at.op == O_AND || at.op == O_OR);
            let flt_ok = is_float(ty) && at.op == O_FADD && (fmath & FM_ASSOC) != 0;
            if !int_ok && !flt_ok {
                return false;
            }
            op = ast::pick(dead_addo, O_ADD, at.op);
            stack[sp] = at.b;
            sp += 1;
            stack[sp] = at.a;
            sp += 1;
            while sp > 0 {
                sp -= 1;
                let v = stack[sp];
                if v == pv {
                    if carried != VNONE {
                        return false;
                    }
                    carried = pv;
                    scan_pv_reads = 1;
                    continue;
                }
                if self.in_body(b, u, v) && self.vid[(v - ub.start) as usize] == 0 && self.vk[(v - ub.start) as usize] == 0 && self.reads(
                    b,
                    u,
                    v,
                ) == 1 {
                    let vi = b.insts[v as usize];
                    let same = vi.ty == ty && (vi.op == op || op == O_ADD && vi.op == O_ADDO && !self.flag_used(b, u, v));
                    if same {
                        if nints >= 32 || sp + 2 > 16 {
                            return false;
                        }
                        ints[nints] = v;
                        nints += 1;
                        stack[sp] = vi.b;
                        sp += 1;
                        stack[sp] = vi.a;
                        sp += 1;
                        continue;
                    }
                }
                if nleaves >= 8 {
                    return false;
                }
                leaves[nleaves] = v;
                nleaves += 1;
            }
        }
        if carried == VNONE || nleaves == 0 {
            return false;
        }
        let total_pv = self.reads(b, u, pv);
        if total_pv < scan_pv_reads {
            return false;
        }
        let excl = total_pv > scan_pv_reads;
        if excl {
            for i in ub.start..ub.start + ub.len - 1 {
                if i == a || self.vk[(i - ub.start) as usize] == VK_ASSUME {
                    continue;
                }
                let mut internal = false;
                for j in 0..nints {
                    if ints[j] == i {
                        internal = true;
                        break;
                    }
                }
                if internal {
                    continue;
                }
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                self.outside_uses(b, t);
                if self.uses.contains(&pv) && (i <= a || t.op == O_CALL || t.op == O_CALLIND || t.op == O_VOP) {
                    return false;
                }
            }
            let tu = term(b, u);
            for q in 0..b.edge_nargs(tu.a) {
                if b.edge_arg(tu.a, q) == pv {
                    return false;
                }
            }
        }
        if !self.lane_size(ty, ptr) {
            return false;
        }
        self.vk[(a - ub.start) as usize] = VK_PSCAN;
        for j in 0..nints {
            self.vk[(ints[j] - ub.start) as usize] = VK_RCMP;
        }
        let lstart = self.vps_leaves.len() as u32;
        for j in 0..nleaves {
            self.vps_leaves.push(leaves[j]);
        }
        self.vpsp.push(pv);
        self.vpsa.push(a);
        self.vps_lstart.push(lstart);
        self.vps_llen.push(nleaves as u32);
        self.vps_nint.push(nints as u32);
        self.vpsop.push(op);
        self.vpsrel.push(rel);
        self.vpsstep.push(step);
        self.vpssub.push(sub);
        self.vpsexcl.push(excl);
        return true;
    }

    fn vslide_up(self: &mut Self, b: &mut Body, vt: u8, id_vec: Value, v: Value, d: u32, l: u32) Value {
        let n = lanes(vt);
        let ix = b.pool.len() as u32;
        b.pool.push(n);
        for k in 0..n {
            b.pool.push(n - d + k);
        }
        let vs = [id_vec, v];
        let ops = b.pool_list(vs[0..2]);
        let code = (core::OP_SIMD + core::SIMD_SHUFFLE as u32) as u16;
        return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: ops, b: 2, c: ix }, l);
    }

    fn vsat_const_shift(self: &mut Self, b: &mut Body, vt: u8, x: Value, k: u64, signed: bool, sub: bool, l: u32) Value {
        let ty = lane_type(vt);
        let eb = type_bytes(ty, 8);
        let kv = self.vsplat_const(b, vt, k, l);
        if (self.vsat & eb as u8) != 0 {
            let rule = ast::pick(sub, core::SIMD_SAT_SUB, core::SIMD_SAT_ADD);
            let code = (core::OP_SIMD + rule as u32) as u16 | ast::pick(signed, VOP_SIGNED, 0u16);
            let vs = [x, kv];
            let at = b.pool_list(vs[0..2]);
            return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 2, c: VNONE }, l);
        }
        let bits = type_bits(ty, 8);
        let mask = mask_of(bits);
        if !sub {
            let cap = type_max(bits, signed).wrapping_sub(k) & mask;
            let cv = self.vsplat_const(b, vt, cap, l);
            let cl = self.vbeat(b, ast::pick(signed, C_SLT, C_ULT), x, cv, l);
            return self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: cl, b: kv, c: 0 }, l);
        }
        let cap = type_min(bits, signed).wrapping_add(k) & mask;
        let cv = self.vsplat_const(b, vt, cap, l);
        let cl = self.vbeat(b, ast::pick(signed, C_SGT, C_UGT), x, cv, l);
        return self.vi(b, Inst { op: O_SUB, ty: vt, aux: 0, a: cl, b: kv, c: 0 }, l);
    }

    fn vsat_ramp_shift(self: &mut Self, b: &mut Body, vt: u8, x: Value, step: u64, signed: bool, sub: bool, l: u32) Value {
        let ty = lane_type(vt);
        let eb = type_bytes(ty, 8);
        let bits = type_bits(ty, 8);
        let mask = mask_of(bits);
        let n = lanes(vt);
        let nw = (n * bits + 63) / 64;
        let wk = b.words.len() as u32;
        b.words.resize_default(b.words.len() + nw as usize);
        for j in 0..n {
            pack_lane(b, wk, j, bits, ((j + 1) as u64).wrapping_mul(step) & mask);
        }
        let kv = self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: wk, b: nw, c: VNONE }, l);
        if (self.vsat & eb as u8) != 0 {
            let rule = ast::pick(sub, core::SIMD_SAT_SUB, core::SIMD_SAT_ADD);
            let code = (core::OP_SIMD + rule as u32) as u16 | ast::pick(signed, VOP_SIGNED, 0u16);
            let vs = [x, kv];
            let at = b.pool_list(vs[0..2]);
            return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 2, c: VNONE }, l);
        }
        let wc = b.words.len() as u32;
        b.words.resize_default(b.words.len() + nw as usize);
        let bound = ast::pick(sub, type_min(bits, signed), type_max(bits, signed));
        for j in 0..n {
            let kj = ((j + 1) as u64).wrapping_mul(step);
            let cap = if sub {
                bound.wrapping_add(kj)
            } else {
                bound.wrapping_sub(kj)
            } & mask;
            pack_lane(b, wc, j, bits, cap);
        }
        let cv = self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: wc, b: nw, c: VNONE }, l);
        if !sub {
            let cl = self.vbeat(b, ast::pick(signed, C_SLT, C_ULT), x, cv, l);
            return self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: cl, b: kv, c: 0 }, l);
        }
        let cl = self.vbeat(b, ast::pick(signed, C_SGT, C_UGT), x, cv, l);
        return self.vi(b, Inst { op: O_SUB, ty: vt, aux: 0, a: cl, b: kv, c: 0 }, l);
    }

    const fn vpscan_id(self: &Self, b: &Body, ps: usize, ty: u8) u64 {
        let rel = self.vpsrel[ps];
        if rel != 0 {
            let bits = type_bits(ty, 8);
            let signed = rel == C_SLT || rel == C_SGT;
            let is_min = rel == C_SLT || rel == C_ULT;
            return ast::pick(is_min, type_max(bits, signed), type_min(bits, signed));
        }
        return self.identity(b, self.vpsop[ps], ty);
    }

    pub(module) fn vpscan_combine(self: &mut Self, b: &mut Body, ps: usize, vt: u8, x: Value, y: Value, l: u32) Value {
        let rel = self.vpsrel[ps];
        if rel != 0 {
            return self.vbeat(b, rel, x, y, l);
        }
        return self.vi(b, Inst { op: self.vpsop[ps], ty: vt, aux: 0, a: x, b: y, c: 0 }, l);
    }

    pub(module) fn vpscan_step(self: &mut Self, b: &mut Body, ps: usize, c: u32, u_vec: Value, carry_vec: Value, l: u32) (
        Value,
        Value,
        Value
    ) {
        let vt = b.type_of(u_vec);
        let ty = lane_type(vt);
        let n = lanes(vt);
        let id_vec = self.vsplat_const(b, vt, self.vpscan_id(b, ps, ty), l);
        let step = self.vpsstep[ps];
        let rel = self.vpsrel[ps];
        let signed = rel == C_SLT || rel == C_SGT;
        let sub = self.vpssub[ps];
        let mut v = u_vec;
        let mut d: u32 = 1;
        while d < n {
            let src = if step != 0 {
                self.vsat_const_shift(b, vt, v, step * d as u64, signed, sub, l)
            } else {
                v
            };
            let sh = self.vslide_up(b, vt, id_vec, src, d, l);
            v = self.vpscan_combine(b, ps, vt, v, sh, l);
            d *= 2;
        }
        let cv = if step != 0 {
            self.vsat_ramp_shift(b, vt, carry_vec, step, signed, sub, l)
        } else {
            carry_vec
        };
        let res = self.vpscan_combine(b, ps, vt, v, cv, l);
        let excl = if self.vpsexcl[ps] {
            self.vslide_up(b, vt, carry_vec, res, 1, l)
        } else {
            VNONE
        };
        let v_last = self.vi(b, Inst { op: O_VEXTRACT, ty: ty, aux: (n - 1) as u16, a: v, b: VNONE, c: VNONE }, l);
        let v_dup = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: v_last, b: VNONE, c: VNONE }, l);
        let next_carry = if c == 0 {
            self.vps_base[ps] = carry_vec;
            self.vps_agg[ps] = v_dup;
            let c_shift = if step != 0 {
                self.vsat_const_shift(b, vt, carry_vec, step * n as u64, signed, sub, l)
            } else {
                carry_vec
            };
            self.vpscan_combine(b, ps, vt, v_dup, c_shift, l)
        } else {
            let total_lanes = (c + 1) as u64 * n as u64;
            let bits = type_bits(ty, 8);
            let can_reassoc = self.vps_agg[ps] != VNONE && (step == 0 || step <= type_max(bits, signed) / total_lanes);
            if can_reassoc {
                let prev_agg = if step != 0 {
                    self.vsat_const_shift(b, vt, self.vps_agg[ps], step * n as u64, signed, sub, l)
                } else {
                    self.vps_agg[ps]
                };
                let agg = self.vpscan_combine(b, ps, vt, v_dup, prev_agg, l);
                self.vps_agg[ps] = agg;
                let base_shift = if step != 0 {
                    self.vsat_const_shift(b, vt, self.vps_base[ps], step * total_lanes, signed, sub, l)
                } else {
                    self.vps_base[ps]
                };
                self.vpscan_combine(b, ps, vt, agg, base_shift, l)
            } else {
                self.vps_agg[ps] = VNONE;
                let c_shift = if step != 0 {
                    self.vsat_const_shift(b, vt, carry_vec, step * n as u64, signed, sub, l)
                } else {
                    carry_vec
                };
                self.vpscan_combine(b, ps, vt, v_dup, c_shift, l)
            }
        };
        return (res, excl, next_carry);
    }

    pub(module) const fn mod_of(self: &Self, a: u32) u32 {
        for m in 0..self.vmda.len() {
            if self.vmda[m] == a {
                return m as u32;
            }
        }
        return NONE;
    }

    pub(module) const fn mod_param(self: &Self, pv: Value) u32 {
        for m in 0..self.vmdp.len() {
            if self.vmdp[m] == pv {
                return m as u32;
            }
        }
        return NONE;
    }

    pub(module) fn mod_iv(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) bool {
        let s = b.insts[a as usize];
        let ty = s.ty;
        if self.vrev || self.vexit || ty != T_I32 && ty != T_I64 || !self.in_body(b, u, s.a) {
            return false;
        }
        if !self.lane_size(ty, ptr) || self.reads(b, u, s.a) != 1 {
            return false;
        }
        let cmp = b.insts[s.a as usize];
        if cmp.op != O_ICMP || cmp.aux != C_EQ && cmp.aux != C_NE {
            return false;
        }
        let (zero_arm, inc_arm) = if cmp.aux == C_EQ {
            (s.b, s.c)
        } else {
            (s.c, s.b)
        };
        if !is_const(b, zero_arm) || raw_const(b, zero_arm) != 0 || !self.in_body(b, u, inc_arm) {
            return false;
        }
        let inc = b.insts[inc_arm as usize];
        let is_inc = (inc.op == O_ADD || inc.op == O_ADDO && !self.flag_used(b, u, inc_arm)) && inc.ty == ty && (inc.a == pv && is_const(
            b,
            inc.b,
        ) && raw_const(b, inc.b) == 1 || inc.b == pv && is_const(b, inc.a) && raw_const(b, inc.a) == 1);
        if !is_inc {
            return false;
        }
        let mut u_val = VNONE;
        let inc_reads = self.reads(b, u, inc_arm);
        if (cmp.a == pv || cmp.b == pv) && inc_reads == 1 {
            let other = ast::pick(cmp.a == pv, cmp.b, cmp.a);
            if !self.defined_in(other) && (other & (VPARAM | VFLAG)) == 0 && other != VNONE {
                let ot = b.insts[other as usize];
                if ot.op == O_SUB && ot.ty == ty && is_const(b, ot.b) && raw_const(b, ot.b) == 1 && !self.defined_in(
                    ot.a,
                ) {
                    u_val = ot.a;
                }
            }
        } else if (cmp.a == inc_arm || cmp.b == inc_arm) && inc_reads == 2 {
            let other = ast::pick(cmp.a == inc_arm, cmp.b, cmp.a);
            if !self.defined_in(other) && b.type_of(other) == ty {
                u_val = other;
            }
        }
        if u_val == VNONE {
            return false;
        }
        let ub = b.blocks[u as usize];
        self.vk[(a - ub.start) as usize] = VK_MOD;
        self.vk[(s.a - ub.start) as usize] = VK_RCMP;
        self.vk[(inc_arm - ub.start) as usize] = VK_RCMP;
        self.vmdp.push(pv);
        self.vmda.push(a);
        self.vmdu.push(u_val);
        return true;
    }

    pub(module) const fn bool_other(self: &Self, b: &Body, i: u32) Value {
        let t = b.insts[i as usize];
        return ast::pick(t.b == t.a, t.c, t.b);
    }

    pub(module) fn cond_other(self: &Self, b: &Body, i: u32) Value {
        let w = b.insts[self.vcw[self.red_of(i) as usize] as usize];
        return ast::pick(w.a == self.vred[self.red_of(i) as usize], w.b, w.a);
    }

    pub(module) const fn red_op(self: &Self, b: &Body, r: u32) u8 {
        if self.vbo[r as usize] != 0 {
            return self.vbo[r as usize];
        }
        let w = self.vcw[r as usize];
        let op = b.insts[ast::pick(w == VNONE, self.vrup[r as usize], w) as usize].op;
        return ast::pick(op == O_SUB, O_ADD, op);
    }

    pub(module) fn arg_pair(self: &mut Self, b: &Body, ptr: u32, p: u32, u: u32, hb: Block, e: u32, pv: Value, a: u32) bool {
        let s = b.insts[a as usize];
        if self.vrev || self.vexit || !self.in_body(b, u, s.a) {
            return false;
        }
        let c = b.insts[s.a as usize];
        if c.op != O_ICMP && c.op != O_FCMP {
            return false;
        }
        let inv = s.b == pv;
        if inv && (c.op != O_ICMP || s.c == pv) || !inv && s.c != pv {
            return false;
        }
        let mut pm = VNONE;
        let mut pk = VNONE;
        let mut am = VNONE;
        let mut ak = VNONE;
        for j in 0..hb.param_len as u32 {
            let pj = VPARAM | hb.param_start + j;
            let aj = b.edge_arg(e, j);
            if !self.in_body(b, u, aj) {
                continue;
            }
            let sj = b.insts[aj as usize];
            if sj.op != O_SELECT || sj.a != s.a {
                continue;
            }
            let (old_v, new_v) = ast::pick(inv, (sj.b, sj.c), (sj.c, sj.b));
            if old_v != pj {
                continue;
            }
            if new_v == self.viv && b.params[(pj & ~VPARAM) as usize] == b.type_of(self.viv) {
                pk = pj;
                ak = aj;
            } else if c.a == new_v && c.b == pj || c.a == pj && c.b == new_v {
                pm = pj;
                am = aj;
            }
        }
        if pm == VNONE || pk == VNONE || pm != pv && pk != pv {
            return false;
        }
        let ty = b.params[(pm & ~VPARAM) as usize];
        let mut rel = c.aux;
        if inv {
            rel = opposite(rel);
        }
        if c.a == pm && c.op == O_FCMP {
            if rel < C_OLT || rel > C_OGE {
                return false;
            }
            rel ^= 2;
        } else if c.a == pm {
            rel = mirror(rel);
        }
        let strict = c.op == O_ICMP && (rel == C_SLT || rel == C_SGT || rel == C_ULT || rel == C_UGT) || c.op == O_FCMP && (rel == C_OLT || rel == C_OGT);
        let non_strict = c.op == O_ICMP && (rel == C_SLE || rel == C_SGE || rel == C_ULE || rel == C_UGE) || c.op == O_FCMP && (rel == C_OLE || rel == C_OGE);
        if !strict && !non_strict || !(is_int(ty) && ty != T_I128 || is_float(ty)) || !self.lane_size(ty, ptr) || !self.lane_size(
            b.type_of(self.viv),
            ptr,
        ) {
            return false;
        }
        if non_strict {
            let tp = term(b, p);
            if tp.op != O_JMP {
                return false;
            }
            let init_k = b.edge_arg(tp.a, (pk & ~VPARAM) - hb.param_start);
            let init_i = b.edge_arg(tp.a, (self.viv & ~VPARAM) - hb.param_start);
            if !is_const(b, init_k) || !is_const(b, init_i) {
                return false;
            }
            let bits = type_bits(b.type_of(self.viv), ptr);
            let kv = raw_const(b, init_k) & mask_of(bits);
            let iv = raw_const(b, init_i) & mask_of(bits);
            if self.vsigned && sign_extend(kv, bits) > sign_extend(iv, bits) || !self.vsigned && kv > iv {
                return false;
            }
        }
        if self.reads(b, u, pm) != 2 || self.reads(b, u, pk) != 1 || self.reads(b, u, s.a) != 2 || self.reads(b, u, am) != 1 || self.reads(
            b,
            u,
            ak,
        ) != 1 {
            return false;
        }
        self.vam.push(pm);
        self.vak.push(pk);
        self.vapr.push(rel);
        self.vapl.push(non_strict);
        return true;
    }

    pub(module) fn arg_exit(self: &mut Self, b: &mut Body, pv: Value, xps: u32, nv: u32, l: u32) Value {
        let mut y: usize = 0;
        while self.vam[y] != pv && self.vak[y] != pv {
            y += 1;
        }
        if self.vares.len() < 2 * self.vam.len() {
            fill(&mut self.vares, 2 * self.vam.len(), VNONE);
        }
        if self.vares[2 * y] == VNONE {
            let rm = self.red_param(self.vam[y]);
            let rk = self.red_param(self.vak[y]);
            let mt = b.params[(self.vam[y] & ~VPARAM) as usize];
            let kt = b.params[(self.vak[y] & ~VPARAM) as usize];
            let rel = self.vapr[y];
            let fp = is_float(mt);
            let mut bm = VNONE;
            let mut bk = VNONE;
            for c in 0..nv {
                for j in 0..self.vlanes {
                    let xm = self.vi(
                        b,
                        Inst {
                            op: O_VEXTRACT,
                            ty: mt,
                            aux: j as u16,
                            a: VPARAM | xps + rm * nv + c,
                            b: VNONE,
                            c: VNONE,
                        },
                        l,
                    );
                    let xk = self.vi(
                        b,
                        Inst {
                            op: O_VEXTRACT,
                            ty: kt,
                            aux: j as u16,
                            a: VPARAM | xps + rk * nv + c,
                            b: VNONE,
                            c: VNONE,
                        },
                        l,
                    );
                    if bm == VNONE {
                        bm = xm;
                        bk = xk;
                        continue;
                    }
                    let cop = ast::pick(fp, O_FCMP, O_ICMP);
                    let brel = if rel == C_SLE {
                        C_SLT
                    } else if rel == C_SGE {
                        C_SGT
                    } else if rel == C_ULE {
                        C_ULT
                    } else if rel == C_UGE {
                        C_UGT
                    } else if rel == C_OLE {
                        C_OLT
                    } else if rel == C_OGE {
                        C_OGT
                    } else {
                        rel
                    };
                    let better = self.vi(b, Inst { op: cop, ty: T_I8, aux: brel, a: xm, b: bm, c: 0 }, l);
                    let same = self.vi(
                        b,
                        Inst { op: cop, ty: T_I8, aux: ast::pick(fp, C_OEQ, C_EQ), a: xm, b: bm, c: 0 },
                        l,
                    );
                    let tie_cond = if self.vapl[y] {
                        ast::pick(self.vsigned, C_SGT, C_UGT)
                    } else {
                        ast::pick(self.vsigned, C_SLT, C_ULT)
                    };
                    let first = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: tie_cond, a: xk, b: bk, c: 0 }, l);
                    let tie = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: same, b: first, c: 0 }, l);
                    let take = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: better, b: tie, c: 0 }, l);
                    bm = self.vi(b, Inst { op: O_SELECT, ty: mt, aux: 0, a: take, b: xm, c: bm }, l);
                    bk = self.vi(b, Inst { op: O_SELECT, ty: kt, aux: 0, a: take, b: xk, c: bk }, l);
                }
            }
            self.vares[2 * y] = bm;
            self.vares[2 * y + 1] = bk;
        }
        return self.vares[2 * y + ast::pick(self.vak[y] == pv, 1usize, 0)];
    }

    pub(module) fn red_param(self: &Self, pv: Value) u32 {
        for r in 0..self.vred.len() {
            if self.vred[r] == pv {
                return r as u32;
            }
        }
        assert(false, "loops: a header parameter that is no reduction");
        return 0;
    }
}
