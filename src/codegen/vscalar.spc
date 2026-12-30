// Target-independent scalar lowering for portable vector operations (`O_VOP`) and vector
// conversions unsupported by the target hardware. Runs once per package inside
// `target::native::prepare`: retains every instruction accepted by the backend's `keeps` predicate
// and rewrites remaining vector ops into scalar LIR. Bodies without unkept vector ops are not copied.

import lir::ir as *;
import lir::rebuild as rb;
import ir::core as core;
import codegen::place as pl;
import ast::ast as ast;

const fn int_of_bytes(n: u32) u8 {
    return switch n {
        1 => T_I8,
        2 => T_I16,
        4 => T_I32,
        _ => T_I64,
    };
}

const fn flt_int(t: u8) u8 {
    return ast::pick(t == T_F64, T_I64, T_I32);
}

const fn is_vconv_op(op: u8) bool {
    return op >= O_SEXT && op <= O_UITOFP;
}

fn body_needs_lower(cpu: Cpu, b: &Body, keeps: fn(Cpu, &Body, u32, Inst) bool) bool {
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if (t.op == O_VOP || is_vconv_op(t.op) && is_vec(t.ty)) && !keeps(cpu, b, i as u32, t) {
            return true;
        }
    }
    return false;
}

pub(package) fn needs_lower(p: &Package, keeps: fn(Cpu, &Body, u32, Inst) bool) bool {
    for bi in 0..p.bodies.len() {
        let b = &p.bodies[bi];
        if body_needs_lower(p.cpu_of(b), b, keeps) {
            return true;
        }
    }
    return false;
}

/// Rewrite every `O_VOP` and vector conversion in `p` rejected by `keeps(cpu, b, i, t)` into
/// scalar LIR. Skips bodies where `keeps` accepts all vector ops without allocating a new body.
pub(package) fn lower_package(p: &mut Package, has_fma: bool, has_bitrev: bool, keeps: fn(Cpu, &Body, u32, Inst) bool) {
    let mut ls = Lowerer::new(has_fma, has_bitrev);
    for bi in 0..p.bodies.len() {
        let cpu = p.cpu_of(&p.bodies[bi]);
        if !body_needs_lower(cpu, &p.bodies[bi], keeps) {
            continue;
        }
        let b = replace(p.bodies.index_mut(bi), Body::new());
        let mut o = Body::new();
        ls.lower_body(p, cpu, &b, &mut o, keeps);
        p.bodies.set(bi, o);
    }
}

// Per-package reusable state for scalarizing unsupported `O_VOP` and vector conversions.
// Implements `lir::rebuild::Rebuilder` with 1:1 value mapping (`vals` holds old inst/param -> new value).
struct Lowerer {
    ni: usize, // source instruction count; param `p` lives at `vals[ni + p]`
    vals: Vector<Value>,
    order: Vector<u32>, // reachable blocks in RPO order
    rpo: Vector<u32>, // block id -> RPO rank (`NONE` if unreachable)
    sc: rb::Scratch,
    loc: u32, // inherited source location stamped onto expanded instructions
    inl: u32, // inherited inline-site id
    has_inl: bool,
    has_fma: bool, // target supports scalar FMA instructions
    has_bitrev: bool, // target supports scalar bit-reverse (`rbit`)
    ptr: u32, // pointer byte width (4 or 8)
    pt: u8, // pointer integer type (`T_I32` or `T_I64`)
}

extend Lowerer as rb::Rebuilder {
    fn is_split(self: &Self, _t: u8) bool {
        return false;
    }

    fn push_split_types(self: &Self, _t: u8, _types: &mut Vector<u8>) {}

    fn bind_param(self: &mut Self, x: usize, _t: u8, _split: bool, p: u32) u32 {
        self.vals[x] = VPARAM | p;
        return 1;
    }

    fn whole_val(self: &mut Self, _b: &Body, _out: &mut Body, _i: u32, v: Value) Value {
        return self.map_v(v);
    }

    fn push_edge_parts(self: &mut Self, _b: &Body, _out: &mut Body, _i: u32, _a: Value, _vs: &mut Vector<Value>) {}
}

extend Lowerer {
    const fn new(has_fma: bool, has_bitrev: bool) Lowerer {
        return Lowerer { sc: rb::Scratch::new(), has_fma: has_fma, has_bitrev: has_bitrev, ptr: 8, pt: T_I64 };
    }

    fn compute_rpo(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.order.truncate(0);
        fill(&mut self.rpo, nb, NONE);
        if nb == 0 {
            return;
        }
        let mut vis = Vector::<bool>::new();
        vis.resize_default(nb);
        let mut st = Vector::<(u32, u32)>::with_capacity(nb);
        vis[0] = true;
        st.push((0, 0));
        let mut post = Vector::<u32>::with_capacity(nb);
        let mut es = Vector::<u32>::new();
        while st.len() != 0 {
            let top = st.len() - 1;
            let (k, idx) = st[top];
            let bk = b.blocks[k as usize];
            es.truncate(0);
            if bk.len != 0 {
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
            }
            if idx as usize < es.len() {
                st[top] = (k, idx + 1);
                let tg = b.edge_target(es[idx as usize]);
                if !vis[tg as usize] {
                    vis[tg as usize] = true;
                    st.push((tg, 0));
                }
            } else {
                let _ = st.pop();
                post.push(k);
            }
        }
        let m = post.len();
        for q in 0..m {
            let k = post[m - 1 - q];
            self.rpo[k as usize] = q as u32;
            self.order.push(k);
        }
    }

    const fn map_v(self: &Self, v: Value) Value {
        if v == VNONE {
            return v;
        }
        let u = self.vals[rb::val_ix(self.ni, v)];
        return ast::pick((v & VPARAM) != 0, u, u | v & VFLAG);
    }

    fn put(self: &Self, o: &mut Body, t: Inst) Value {
        let v = o.emit(t, self.loc);
        if self.has_inl {
            o.inl.push(self.inl);
        }
        return v;
    }

    fn iconst(self: &Self, o: &mut Body, ty: u8, u: u64) Value {
        return self.put(o, Inst { op: O_ICONST, ty: ty, aux: 0, a: u as u32, b: (u >> 32) as u32, c: VNONE });
    }

    fn fconst(self: &Self, o: &mut Body, ty: u8, bits: u64) Value {
        return self.put(o, Inst { op: O_FCONST, ty: ty, aux: 0, a: bits as u32, b: (bits >> 32) as u32, c: VNONE });
    }

    fn un(self: &Self, o: &mut Body, op: u8, ty: u8, aux: u16, a: Value) Value {
        return self.put(o, Inst { op: op, ty: ty, aux: aux, a: a, b: VNONE, c: VNONE });
    }

    fn bin(self: &Self, o: &mut Body, op: u8, ty: u8, aux: u16, a: Value, b: Value) Value {
        return self.put(o, Inst { op: op, ty: ty, aux: aux, a: a, b: b, c: VNONE });
    }

    fn sel(self: &Self, o: &mut Body, ty: u8, cond: Value, tv: Value, fv: Value) Value {
        return self.put(o, Inst { op: O_SELECT, ty: ty, aux: 0, a: cond, b: tv, c: fv });
    }

    fn icmp(self: &Self, o: &mut Body, c: u16, a: Value, b: Value) Value {
        return self.bin(o, O_ICMP, T_I8, c, a, b);
    }

    fn fcmp(self: &Self, o: &mut Body, c: u16, a: Value, b: Value) Value {
        return self.bin(o, O_FCMP, T_I8, c, a, b);
    }

    fn and8(self: &Self, o: &mut Body, a: Value, b: Value) Value {
        return self.bin(o, O_AND, T_I8, 0, a, b);
    }

    fn or8(self: &Self, o: &mut Body, a: Value, b: Value) Value {
        return self.bin(o, O_OR, T_I8, 0, a, b);
    }

    fn mask_bit_on(self: &Self, o: &mut Body, m64: Value, k: u32) Value {
        let bit = self.bin(o, O_AND, T_I64, 0, m64, self.iconst(o, T_I64, 1u64 << k));
        return self.icmp(o, C_NE, bit, self.iconst(o, T_I64, 0));
    }

    fn zero_of(self: &Self, o: &mut Body, lt: u8) Value {
        return if is_float(lt) {
            self.fconst(o, lt, 0)
        } else {
            self.iconst(o, lt, 0)
        };
    }

    fn int_to(self: &Self, o: &mut Body, v: Value, from: u8, to: u8, sg: bool) Value {
        if from == to {
            return v;
        }
        let fb = type_bytes(from, self.ptr);
        let tb = type_bytes(to, self.ptr);
        if tb > fb {
            return self.un(o, ast::pick(sg, O_SEXT, O_ZEXT), to, 0, v);
        }
        if tb < fb {
            return self.un(o, O_TRUNC, to, 0, v);
        }
        return v;
    }

    fn slot_addr(self: &Self, o: &mut Body, bytes: u32, align: u32) Value {
        let s = o.slot(bytes, align.trailing_zeros() as u8);
        return self.put(o, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: s, b: VNONE, c: VNONE });
    }

    fn load_at(self: &Self, o: &mut Body, ty: u8, addr: Value, off: i32) Value {
        return self.put(o, Inst { op: O_LOAD, ty: ty, aux: 0, a: addr, b: VNONE, c: off as u32 });
    }

    fn store_at(self: &Self, o: &mut Body, addr: Value, v: Value, off: i32) {
        let _ = self.put(o, Inst { op: O_STORE, ty: T_NONE, aux: 0, a: addr, b: v, c: off as u32 });
    }

    fn ptr_idx(self: &Self, o: &mut Body, base: Value, ix: Value, scale: u32) Value {
        return self.put(o, Inst { op: O_PTRADD, ty: T_PTR, aux: scale as u16, a: base, b: ix, c: 0 });
    }

    fn vec_slot(self: &Self, o: &mut Body, v: Value, vt: u8) Value {
        let sa = self.slot_addr(o, type_bytes(vt, self.ptr), type_align(vt, self.ptr));
        self.store_at(o, sa, v, 0);
        return sa;
    }

    fn vec_slots(self: &Self, o: &mut Body, ops: &[Value; 4], tys: &[u8; 4]) [Value; 3] {
        let mut ssa: [Value; 3] = [VNONE, VNONE, VNONE];
        for q in 0..3 {
            if ops[q] != VNONE && is_vec(tys[q]) {
                ssa[q] = self.vec_slot(o, ops[q], tys[q]);
            }
        }
        return ssa;
    }

    fn ld_lane(self: &Self, o: &mut Body, sa: Value, k: u32, lt: u8) Value {
        return self.load_at(o, lt, sa, (k * type_bytes(lt, self.ptr)) as i32);
    }

    fn st_lane(self: &Self, o: &mut Body, sa: Value, k: u32, lt: u8, v: Value) {
        self.store_at(o, sa, v, (k * type_bytes(lt, self.ptr)) as i32);
    }

    fn jmp(self: &Self, o: &mut Body, tg: u32) {
        let e = o.edge(tg, []);
        let _ = self.put(o, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: VNONE, c: VNONE });
    }

    fn br(self: &Self, o: &mut Body, cond: Value, tb: u32, fb: u32) {
        let et = o.edge(tb, []);
        let ef = o.edge(fb, []);
        let _ = self.put(o, Inst { op: O_BR, ty: T_NONE, aux: 0, a: cond, b: et, c: ef });
    }

    fn new_block(self: &Self, o: &mut Body, rare: bool) u32 {
        let k = o.add_block([]);
        if rare {
            o.blocks.index_mut(k as usize).flags |= BLOCK_RARE;
        }
        return k;
    }

    fn call_rt(self: &Self, p: &mut Package, o: &mut Body, name: str, args: []Value, tys: []u32, ret: u32) Value {
        let bs = o.ref_sym(p.symbol(name, SK_FUNC));
        let sg = o.signature(tys, tys.len() as u32, false, ret);
        let at = o.pool_list(args);
        let rty = ast::pick((ret & AGG) != 0, T_NONE, ret as u8);
        return self.put(o, Inst { op: O_CALL, ty: rty, aux: args.len() as u16, a: bs, b: sg, c: at });
    }

    fn trap_rt(self: &Self, p: &mut Package, o: &mut Body, cond: Value, next: u32, name: str, args: []Value, tys: []u32) {
        let pb = self.new_block(o, true);
        self.br(o, cond, pb, next);
        o.begin(pb);
        let _ = self.call_rt(p, o, name, args, tys, T_NONE);
        let _ = self.put(o, Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE });
        o.begin(next);
    }

    fn lower_body(
        self: &mut Self,
        p: &mut Package,
        cpu: Cpu,
        b: &Body,
        o: &mut Body,
        keeps: fn(Cpu, &Body, u32, Inst) bool,
    ) {
        self.ptr = p.ptr_bytes;
        self.pt = int_of_bytes(self.ptr);
        self.has_inl = b.inl.len() != 0;
        let save_fma = self.has_fma;
        self.has_fma = save_fma || cpu.fma;
        self.ni = b.insts.len();
        fill(&mut self.vals, self.ni + b.params.len(), VNONE);
        self.compute_rpo(b);
        let mut sc = replace(&mut self.sc, rb::Scratch::new());
        let rpo = replace(&mut self.rpo, Vector::<u32>::new());
        rb::init_blocks(self, &mut sc, b, &rpo, o);
        self.rpo = rpo;
        for q in 0..self.order.len() {
            let k = self.order[q];
            let bk = b.blocks[k as usize];
            o.begin(k);
            for i in bk.start..bk.start + bk.len {
                self.loc = b.locs[i as usize];
                self.inl = if self.has_inl {
                    b.inl[i as usize]
                } else {
                    0
                };
                let t = b.insts[i as usize];
                self.vals[i as usize] = if (t.op == O_VOP || is_vconv_op(t.op) && is_vec(t.ty)) && !keeps(cpu, b, i, t) {
                    if t.op == O_VOP {
                        self.lower_vop(p, b, o, t)
                    } else {
                        self.lower_vconv(b, o, t)
                    }
                } else {
                    rb::rewrite_inst(self, &mut sc, b, o, i, t)
                };
            }
        }
        rb::remap_scopes(b, o, self.ni, &self.vals);
        self.sc = sc;
        self.has_fma = save_fma;
    }

    fn lower_vconv(self: &Self, b: &Body, o: &mut Body, t: Inst) Value {
        let vt = b.type_of(t.a);
        return self.vec_conv(
            o,
            self.map_v(t.a),
            vt,
            lane_type(vt),
            t.op == O_SEXT || t.op == O_SITOFP,
            t.ty,
            lane_type(t.ty),
            t.op == O_FPTOSI,
            t.aux == CV_UNCHECKED,
        );
    }

    fn vec_conv(
        self: &Self,
        o: &mut Body,
        src: Value,
        svt: u8,
        fl: u8,
        fs: bool,
        dvt: u8,
        tl: u8,
        ts: bool,
        unchecked: bool,
    ) Value {
        let ssa = self.vec_slot(o, src, svt);
        let dsa = self.slot_addr(o, type_bytes(dvt, self.ptr), type_align(dvt, self.ptr));
        let cv_aux: u16 = ast::pick(unchecked, CV_UNCHECKED, 0u16);
        for k in 0..lanes(svt) {
            let v = self.ld_lane(o, ssa, k, fl);
            let r = if is_float(fl) && is_float(tl) {
                if fl == tl {
                    v
                } else {
                    self.un(o, ast::pick(tl == T_F64, O_FPEXT, O_FPTRUNC), tl, 0, v)
                }
            } else if is_float(tl) {
                self.un(o, ast::pick(fs, O_SITOFP, O_UITOFP), tl, 0, v)
            } else if is_float(fl) {
                self.un(o, ast::pick(ts, O_FPTOSI, O_FPTOUI), tl, cv_aux, v)
            } else {
                self.int_to(o, v, fl, tl, fs)
            };
            self.st_lane(o, dsa, k, tl, r);
        }
        return self.load_at(o, dvt, dsa, 0);
    }

    fn lower_vop(self: &Self, p: &mut Package, b: &Body, o: &mut Body, t: Inst) Value {
        let code = (t.aux & VOP_CODE) as u32;
        let sg = (t.aux & VOP_SIGNED) != 0;
        let dsg = (t.aux & VOP_DSIGNED) != 0;
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        for k in 0..ast::pick(t.b < 4, t.b, 4u32) {
            let ov = b.pool[(t.a + k) as usize];
            ops[k as usize] = self.map_v(ov);
            tys[k as usize] = b.type_of(ov);
        }
        if code == core::OP_CAST {
            let fl = lane_type(tys[0]);
            let tl = lane_type(t.ty);
            let ext = is_float(fl) || is_float(tl) || type_bits(fl, self.ptr) < type_bits(tl, self.ptr) && sg;
            return self.vec_conv(o, ops[0], tys[0], fl, sg && ext, t.ty, tl, dsg, (t.aux & VOP_UNCHECKED) != 0);
        }
        if code == core::OP_REM || code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            let vt = tys[0];
            let lt = lane_type(vt);
            let sa0 = self.vec_slot(o, ops[0], vt);
            let dsa = self.slot_addr(o, type_bytes(vt, self.ptr), type_align(vt, self.ptr));
            if code == core::OP_REM {
                let sa1 = self.vec_slot(o, ops[1], vt);
                let fn_name = ast::pick(lt == T_F64, "fmod", "fmodf");
                let ft: [u32; 2] = [lt as u32, lt as u32];
                for k in 0..lanes(vt) {
                    let args: [Value; 2] = [self.ld_lane(o, sa0, k, lt), self.ld_lane(o, sa1, k, lt)];
                    self.st_lane(o, dsa, k, lt, self.call_rt(p, o, fn_name, args[0..2], ft[0..2], lt));
                }
            } else {
                let c0 = self.int_to(o, ops[1], tys[1], lt, false);
                let cnt = self.bin(o, O_AND, lt, 0, c0, self.iconst(o, lt, type_bits(lt, self.ptr) - 1));
                let sop = if code == core::OP_SHL_SCALAR {
                    O_SHL
                } else {
                    ast::pick(sg, O_ASHR, O_LSHR)
                };
                for k in 0..lanes(vt) {
                    self.st_lane(o, dsa, k, lt, self.bin(o, sop, lt, 0, self.ld_lane(o, sa0, k, lt), cnt));
                }
            }
            return self.load_at(o, vt, dsa, 0);
        }
        let c = core::op_simd_code(code) as u8;
        let rule = core::simd_op(c).rule;
        if rule == core::SR_LOAD || rule == core::SR_STORE {
            return self.vmem(o, t, c, &ops, &tys);
        }
        if rule == core::SR_MLOAD || rule == core::SR_MSTORE {
            return self.vmem_masked(p, o, t, c, &ops, &tys);
        }
        if rule == core::SR_REDUCE || rule == core::SR_DOT {
            return self.vreduce(o, t, c, sg, &ops, &tys);
        }
        if rule == core::SR_INDEX || rule == core::SR_RT_INDEX || rule == core::SR_MASKED {
            return self.vrearrange(b, o, t, c, &ops, &tys);
        }
        if rule == core::SR_WIDEN_HALF || rule == core::SR_DOT4 {
            return self.vwiden(o, t, c, sg, dsg, &ops, &tys);
        }
        return self.vlanes(p, o, t, c, sg, dsg, &ops, &tys);
    }

    fn vwiden(self: &Self, o: &mut Body, t: Inst, c: u8, sg: bool, dsg: bool, ops: &[Value; 4], tys: &[u8; 4]) Value {
        let rt = t.ty;
        let rlt = lane_type(rt);
        let rn = lanes(rt);
        let dsa = self.slot_addr(o, type_bytes(rt, self.ptr), type_align(rt, self.ptr));
        let ssa = self.vec_slots(o, ops, tys);
        if c == core::SIMD_DOT4_ADD {
            let alt = lane_type(tys[1]);
            let blt = lane_type(tys[2]);
            for k in 0..rn {
                let mut acc = self.ld_lane(o, ssa[0], k, rlt);
                for j in 0..4u32 {
                    let a = self.int_to(o, self.ld_lane(o, ssa[1], 4 * k + j, alt), alt, rlt, sg);
                    let bv = self.int_to(o, self.ld_lane(o, ssa[2], 4 * k + j, blt), blt, rlt, dsg);
                    acc = self.bin(o, O_ADD, rlt, 0, acc, self.bin(o, O_MUL, rlt, 0, a, bv));
                }
                self.st_lane(o, dsa, k, rlt, acc);
            }
            return self.load_at(o, rt, dsa, 0);
        }
        let lt = lane_type(tys[0]);
        let off = ast::pick(c == core::SIMD_WIDEN_ADD_HI || c == core::SIMD_WIDEN_MUL_HI, rn, 0u32);
        for k in 0..rn {
            let r = if c == core::SIMD_WIDEN_ADD_LO || c == core::SIMD_WIDEN_ADD_HI {
                let a = self.int_to(o, self.ld_lane(o, ssa[0], off + k, lt), lt, rlt, sg);
                let bv = self.int_to(o, self.ld_lane(o, ssa[1], off + k, lt), lt, rlt, sg);
                self.bin(o, O_ADD, rlt, 0, a, bv)
            } else if c == core::SIMD_WIDEN_MUL_LO || c == core::SIMD_WIDEN_MUL_HI {
                let a = self.int_to(o, self.ld_lane(o, ssa[0], off + k, lt), lt, rlt, sg);
                let bv = self.int_to(o, self.ld_lane(o, ssa[1], off + k, lt), lt, rlt, sg);
                self.bin(o, O_MUL, rlt, 0, a, bv)
            } else if c == core::SIMD_PAIRWISE_ADD_WIDEN {
                let a0 = self.int_to(o, self.ld_lane(o, ssa[0], 2 * k, lt), lt, rlt, sg);
                let a1 = self.int_to(o, self.ld_lane(o, ssa[0], 2 * k + 1, lt), lt, rlt, sg);
                self.bin(o, O_ADD, rlt, 0, a0, a1)
            } else {
                let a0 = self.int_to(o, self.ld_lane(o, ssa[0], 2 * k, lt), lt, rlt, sg);
                let b0 = self.int_to(o, self.ld_lane(o, ssa[1], 2 * k, lt), lt, rlt, sg);
                let a1 = self.int_to(o, self.ld_lane(o, ssa[0], 2 * k + 1, lt), lt, rlt, sg);
                let b1 = self.int_to(o, self.ld_lane(o, ssa[1], 2 * k + 1, lt), lt, rlt, sg);
                self.bin(o, O_ADD, rlt, 0, self.bin(o, O_MUL, rlt, 0, a0, b0), self.bin(o, O_MUL, rlt, 0, a1, b1))
            };
            self.st_lane(o, dsa, k, rlt, r);
        }
        return self.load_at(o, rt, dsa, 0);
    }

    fn vlanes(
        self: &Self,
        p: &mut Package,
        o: &mut Body,
        t: Inst,
        c: u8,
        sg: bool,
        dsg: bool,
        ops: &[Value; 4],
        tys: &[u8; 4],
    ) Value {
        let rule = core::simd_op(c).rule;
        let vt = if rule == core::SR_CHOOSE {
            tys[1]
        } else if rule == core::SR_ANY {
            t.ty
        } else {
            tys[0]
        };
        let lt = lane_type(vt);
        let eb = type_bytes(lt, self.ptr);
        let n = lanes(vt);
        let fl = is_float(lt);
        if c == core::SIMD_IOTA && is_vec(t.ty) && (fl && (lt == T_F32 || lt == T_F64) || is_int(lt) && lt != T_I128) {
            let lb = eb * 8;
            let nw = (type_bytes(t.ty, self.ptr) + 7) / 8;
            let w0 = o.words.len() as u32;
            o.words.resize_default(w0 as usize + nw as usize);
            let lm = if lb == 64 {
                ~0u64
            } else {
                (1u64 << lb as u64) - 1
            };
            for k in 0..n {
                let lv = if fl {
                    pl::float_bits(lt, k)
                } else {
                    k as u64 & lm
                };
                let bit = (k * lb) as u64;
                let at = (w0 as u64 + bit / 64) as usize;
                o.words[at] = o.words[at] | lv << bit % 64;
            }
            return self.put(o, Inst { op: O_WCONST, ty: t.ty, aux: 0, a: w0, b: nw, c: VNONE });
        }
        if rule == core::SR_BITCAST || rule == core::SR_HALF || rule == core::SR_CONCAT {
            let rb = type_bytes(t.ty, self.ptr);
            if rule == core::SR_CONCAT {
                let dsa = self.slot_addr(o, rb, type_align(t.ty, self.ptr));
                self.store_at(o, dsa, ops[0], 0);
                self.store_at(o, dsa, ops[1], (n * eb) as i32);
                return self.load_at(o, t.ty, dsa, 0);
            }
            let s0 = self.vec_slot(o, ops[0], tys[0]);
            return self.load_at(o, t.ty, s0, ast::pick(c == core::SIMD_HIGH_HALF, rb as i32, 0i32));
        }
        let mask = rule == core::SR_MASK || rule == core::SR_CHANGED;
        if !mask && rule == core::SR_VEC && !fl && !sg && (c == core::SIMD_ABS || c == core::SIMD_WRAP_ABS) {
            return ops[0];
        }
        let rlt = if mask || !is_vec(t.ty) {
            lt
        } else {
            lane_type(t.ty)
        };
        let ssa = self.vec_slots(o, ops, tys);
        let dsa = if mask {
            VNONE
        } else {
            self.slot_addr(o, type_bytes(t.ty, self.ptr), type_align(t.ty, self.ptr))
        };
        let mut mk = if mask {
            self.iconst(o, T_I64, 0)
        } else {
            VNONE
        };
        let traps = !fl && sg && c == core::SIMD_ABS || c == core::SIMD_NARROW_CHECKED;
        let mut fail_mk = if traps {
            self.iconst(o, T_I64, 0)
        } else {
            VNONE
        };
        let scalar1 = rule != core::SR_CHOOSE && tys[1] != T_NONE && !is_vec(tys[1]);
        let cm64 = if rule == core::SR_CHOOSE {
            self.int_to(o, ops[0], tys[0], T_I64, false)
        } else {
            VNONE
        };
        for k in 0..n {
            if c == core::SIMD_IOTA {
                let v = if fl {
                    self.fconst(o, lt, pl::float_bits(lt, k))
                } else {
                    self.iconst(o, lt, k)
                };
                self.st_lane(o, dsa, k, lt, v);
                continue;
            }
            if rule == core::SR_CHOOSE {
                let a = self.ld_lane(o, ssa[1], k, lt);
                let bv = self.ld_lane(o, ssa[2], k, lt);
                self.st_lane(o, dsa, k, lt, self.sel(o, lt, self.mask_bit_on(o, cm64, k), a, bv));
                continue;
            }
            if c == core::SIMD_CAST_CHANGED {
                mk = self.or_mask_bit(o, mk, self.lane_changed(o, ssa[0], ssa[1], k, tys[0], tys[1], sg, dsg), k);
                continue;
            }
            if fl {
                let (res, bit) = self.float_rule(p, o, c, (t.aux & VOP_NUM) != 0, k, &ssa, lt);
                if mask {
                    mk = self.or_mask_bit(o, mk, bit, k);
                } else {
                    self.st_lane(o, dsa, k, lt, res);
                }
                continue;
            }
            let x = self.ld_lane(o, ssa[0], k, lt);
            let y = if scalar1 {
                ops[1]
            } else if tys[1] != T_NONE {
                self.ld_lane(o, ssa[1], k, lane_type(tys[1]))
            } else {
                VNONE
            };
            if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
                mk = self.or_mask_bit(o, mk, self.icmp(o, simd_cond(c, sg, false), x, y), k);
                continue;
            }
            if c >= core::SIMD_OVF_ADD && c <= core::SIMD_OVF_MUL {
                let op = switch c {
                    core::SIMD_OVF_ADD => O_ADDO,
                    core::SIMD_OVF_SUB => O_SUBO,
                    _ => O_MULO,
                };
                let r = self.bin(o, op, lt, ast::pick(sg, OV_SIGNED, 0u16), x, y);
                mk = self.or_mask_bit(o, mk, r | VFLAG, k);
                continue;
            }
            let (res, bad) = self.int_rule(o, c, lt, eb * 8, sg, rlt, dsg, x, y, tys[1]);
            if traps {
                fail_mk = self.or_mask_bit(o, fail_mk, bad, k);
            }
            self.st_lane(o, dsa, k, rlt, res);
        }
        if traps {
            let pb = self.new_block(o, true);
            let next = self.new_block(o, false);
            self.br(o, self.icmp(o, C_NE, fail_mk, self.iconst(o, T_I64, 0)), pb, next);
            o.begin(pb);
            let bm = o.ref_msg(p.add_message(core::lane_trap_msg(core::RV_SIMD, c, false)));
            let _ = self.put(o, Inst { op: O_PANIC, ty: T_NONE, aux: 0, a: bm, b: fail_mk, c: VNONE });
            o.begin(next);
        }
        if mask {
            return self.int_to(o, mk, T_I64, t.ty, false);
        }
        return self.load_at(o, t.ty, dsa, 0);
    }

    fn or_mask_bit(self: &Self, o: &mut Body, mk: Value, cond: Value, k: u32) Value {
        let b64 = self.int_to(o, cond, T_I8, T_I64, false);
        let sh = if k == 0 {
            b64
        } else {
            self.bin(o, O_SHL, T_I64, 0, b64, self.iconst(o, T_I64, k))
        };
        return self.bin(o, O_OR, T_I64, 0, mk, sh);
    }

    fn int_rule(
        self: &Self,
        o: &mut Body,
        c: u8,
        lt: u8,
        lb: u32,
        sg: bool,
        rlt: u8,
        rsg: bool,
        x: Value,
        y: Value,
        yt: u8,
    ) (Value, Value) {
        let z0 = self.iconst(o, T_I8, 0);
        if c == core::SIMD_WRAP_ADD || c == core::SIMD_WRAP_SUB || c == core::SIMD_WRAP_MUL {
            let op = switch c {
                core::SIMD_WRAP_ADD => O_ADD,
                core::SIMD_WRAP_SUB => O_SUB,
                _ => O_MUL,
            };
            return (self.bin(o, op, lt, 0, x, y), z0);
        }
        if c == core::SIMD_BITREV && !self.has_bitrev {
            let mut v = x;
            let steps: [(u64, u64); 3] = [(1, 0x5555555555555555), (2, 0x3333333333333333), (4, 0x0F0F0F0F0F0F0F0F)];
            for s in 0..3usize {
                let (sh, mk) = steps[s];
                let m = self.iconst(o, lt, trunc_bits(mk, lb));
                let sv = self.iconst(o, lt, sh);
                let hi = self.bin(o, O_AND, lt, 0, self.bin(o, O_LSHR, lt, 0, v, sv), m);
                let lo = self.bin(o, O_SHL, lt, 0, self.bin(o, O_AND, lt, 0, v, m), sv);
                v = self.bin(o, O_OR, lt, 0, hi, lo);
            }
            if lb > 8 {
                v = self.un(o, O_BSWAP, lt, 0, v);
            }
            return (v, z0);
        }
        if c == core::SIMD_WRAP_NEG || c == core::SIMD_CLZ || c == core::SIMD_CTZ || c == core::SIMD_POPCNT || c == core::SIMD_BITREV || c == core::SIMD_BSWAP {
            if c == core::SIMD_BSWAP && lb == 8 {
                return (x, z0);
            }
            let op = switch c {
                core::SIMD_WRAP_NEG => O_NEG,
                core::SIMD_CLZ => O_CLZ,
                core::SIMD_CTZ => O_CTZ,
                core::SIMD_POPCNT => O_POPCNT,
                core::SIMD_BITREV => O_BITREV,
                _ => O_BSWAP,
            };
            return (self.un(o, op, lt, 0, x), z0);
        }
        if c == core::SIMD_WRAP_SHL || c == core::SIMD_WRAP_SHR {
            let y0 = self.int_to(o, y, ast::pick(is_vec(yt), lane_type(yt), yt), lt, false);
            let cnt = self.bin(o, O_AND, lt, 0, y0, self.iconst(o, lt, lb - 1));
            let op = if c == core::SIMD_WRAP_SHL {
                O_SHL
            } else {
                ast::pick(sg, O_ASHR, O_LSHR)
            };
            return (self.bin(o, op, lt, 0, x, cnt), z0);
        }
        if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
            let add = c == core::SIMD_SAT_ADD;
            let r = self.bin(o, ast::pick(add, O_ADDO, O_SUBO), lt, ast::pick(sg, OV_SIGNED, 0u16), x, y);
            let max = if sg {
                (1u64 << lb - 1) - 1
            } else {
                trunc_bits(~0u64, lb)
            };
            let min = if sg {
                1u64 << lb - 1
            } else {
                0u64
            };
            let lim = if sg {
                let yneg = self.icmp(o, C_SLT, y, self.iconst(o, lt, 0));
                self.sel(
                    o,
                    lt,
                    yneg,
                    self.iconst(o, lt, ast::pick(add, min, max)),
                    self.iconst(o, lt, ast::pick(add, max, min)),
                )
            } else {
                self.iconst(o, lt, ast::pick(add, max, min))
            };
            return (self.sel(o, lt, r | VFLAG, lim, r), z0);
        }
        if c == core::SIMD_MIN || c == core::SIMD_MAX {
            let cmp = self.icmp(o, ast::pick(sg, C_SLT, C_ULT), x, y);
            return (
                self.sel(o, lt, cmp, ast::pick(c == core::SIMD_MIN, x, y), ast::pick(c == core::SIMD_MIN, y, x)),
                z0
            );
        }
        if c == core::SIMD_ABS || c == core::SIMD_WRAP_ABS {
            let bad = if c == core::SIMD_ABS {
                self.icmp(o, C_EQ, x, self.iconst(o, lt, 1u64 << lb - 1))
            } else {
                z0
            };
            let neg = self.icmp(o, C_SLT, x, self.iconst(o, lt, 0));
            return (self.sel(o, lt, neg, self.un(o, O_NEG, lt, 0, x), x), bad);
        }
        if c == core::SIMD_ABS_DIFF {
            let gt = self.icmp(o, ast::pick(sg, C_SGT, C_UGT), x, y);
            return (self.sel(o, lt, gt, self.bin(o, O_SUB, lt, 0, x, y), self.bin(o, O_SUB, lt, 0, y, x)), z0);
        }
        if c == core::SIMD_ROTL || c == core::SIMD_ROTR {
            let y0 = self.int_to(o, y, ast::pick(is_vec(yt), lane_type(yt), yt), lt, false);
            let m = self.iconst(o, lt, lb - 1);
            let k0 = self.bin(o, O_AND, lt, 0, y0, m);
            let k1 = self.bin(o, O_AND, lt, 0, self.un(o, O_NEG, lt, 0, k0), m);
            let (s0, s1) = if c == core::SIMD_ROTL {
                (O_SHL, O_LSHR)
            } else {
                (O_LSHR, O_SHL)
            };
            return (self.bin(o, O_OR, lt, 0, self.bin(o, s0, lt, 0, x, k0), self.bin(o, s1, lt, 0, x, k1)), z0);
        }
        return self.narrow_lane(o, c == core::SIMD_NARROW_SAT, lt, lb, sg, rlt, type_bits(rlt, self.ptr), rsg, x);
    }

    fn narrow_lane(
        self: &Self,
        o: &mut Body,
        sat: bool,
        lt: u8,
        lb: u32,
        sg: bool,
        rlt: u8,
        rw: u32,
        rsg: bool,
        x0: Value,
    ) (Value, Value) {
        let x = self.int_to(o, x0, lt, T_I64, sg);
        let z = self.iconst(o, T_I64, 0);
        if !sat {
            let mut bad = self.iconst(o, T_I8, 0);
            if rsg {
                if rw < 64 {
                    let t1 = self.int_to(o, self.int_to(o, x, T_I64, rlt, true), rlt, T_I64, true);
                    bad = self.or8(o, bad, self.icmp(o, C_NE, t1, x));
                }
                if !sg && lb == 64 {
                    bad = self.or8(o, bad, self.icmp(o, C_SLT, x, z));
                }
            } else {
                if sg {
                    bad = self.or8(o, bad, self.icmp(o, C_SLT, x, z));
                }
                if rw < 64 {
                    let hi = self.bin(o, O_LSHR, T_I64, 0, x, self.iconst(o, T_I64, rw));
                    bad = self.or8(o, bad, self.icmp(o, C_NE, hi, z));
                }
            }
            return (self.int_to(o, x, T_I64, rlt, false), bad);
        }
        let rmax = if rsg {
            (1u64 << (rw - 1) as u64) - 1
        } else {
            trunc_bits(~0u64, rw)
        };
        let mut r = if sg && !rsg {
            self.sel(o, T_I64, self.icmp(o, C_SLT, x, z), z, x)
        } else {
            x
        };
        let cmax = self.iconst(o, T_I64, rmax);
        r = self.sel(o, T_I64, self.icmp(o, ast::pick(sg && rsg, C_SGT, C_UGT), r, cmax), cmax, r);
        if sg && rsg {
            let cmin = self.iconst(o, T_I64, (1u64 << (rw - 1) as u64).wrapping_neg());
            r = self.sel(o, T_I64, self.icmp(o, C_SLT, r, cmin), cmin, r);
        }
        return (self.int_to(o, r, T_I64, rlt, false), self.iconst(o, T_I8, 0));
    }

    fn fminmax(self: &Self, o: &mut Body, lt: u8, lo: bool, nan: bool, quiet: bool, a: Value, b: Value) Value {
        let it = flt_int(lt);
        let sb = ast::pick(lt == T_F64, 1u64 << 63, 1u64 << 31);
        let a_nan = self.fcmp(o, C_UNO, a, a);
        let b_nan = self.fcmp(o, C_UNO, b, b);
        let a_lt = self.fcmp(o, C_OLT, a, b);
        let eq = self.fcmp(o, C_OEQ, a, b);
        let ab = self.un(o, O_BITCAST, it, 0, a);
        let a_neg = self.icmp(o, C_NE, self.bin(o, O_AND, it, 0, ab, self.iconst(o, it, sb)), self.iconst(o, it, 0));
        let (p0, p1) = if lo {
            (a, b)
        } else {
            (b, a)
        };
        let tie = self.sel(o, lt, a_neg, p0, p1);
        let ord = self.sel(o, lt, a_lt, p0, self.sel(o, lt, eq, tie, p1));
        if nan {
            return self.sel(o, lt, a_nan, a, self.sel(o, lt, b_nan, b, ord));
        }
        let qa = if quiet {
            let qb = ast::pick(lt == T_F64, 0x0008000000000000u64, 0x00400000u64);
            self.un(o, O_BITCAST, lt, 0, self.bin(o, O_OR, it, 0, ab, self.iconst(o, it, qb)))
        } else {
            a
        };
        let r2 = self.sel(o, lt, a_nan, b, self.sel(o, lt, b_nan, a, ord));
        return self.sel(o, lt, self.and8(o, a_nan, b_nan), qa, r2);
    }

    fn fround(self: &Self, o: &mut Body, lt: u8, c: u8, num: bool, x: Value) Value {
        let dd = lt == T_F64;
        let it = flt_int(lt);
        let mbits: u64 = ast::pick(dd, 52, 23);
        let bias: u64 = ast::pick(dd, 1023, 127);
        let sbit: u64 = ast::pick(dd, 1u64 << 63, 1u64 << 31);
        let one_b: u64 = bias << mbits;
        let bits = self.un(o, O_BITCAST, it, 0, x);
        let z = self.iconst(o, it, 0);
        let sign = self.bin(o, O_AND, it, 0, bits, self.iconst(o, it, sbit));
        let mag = self.bin(o, O_AND, it, 0, bits, self.iconst(o, it, sbit - 1));
        let is_neg = self.icmp(o, C_NE, sign, z);
        let keep = self.or8(
            o,
            self.icmp(o, C_UGE, mag, self.iconst(o, it, bias + mbits << mbits)),
            self.icmp(o, C_EQ, mag, z),
        );
        let keep_v = self.sel(o, lt, self.fcmp(o, C_UNO, x, x), self.bin(o, O_FADD, lt, 0, x, x), x);
        let pos_one = self.iconst(o, it, one_b);
        let sub_bits = switch c {
            core::SIMD_TRUNC => sign,
            core::SIMD_FLOOR => self.sel(o, it, is_neg, self.iconst(o, it, sbit | one_b), z),
            core::SIMD_CEIL => self.sel(o, it, is_neg, sign, pos_one),
            _ => {
                let ge = self.icmp(o, ast::pick(num, C_UGE, C_UGT), mag, self.iconst(o, it, bias - 1 << mbits));
                self.sel(o, it, ge, self.bin(o, O_OR, it, 0, sign, pos_one), sign)
            },
        };
        let exp_s = self.bin(
            o,
            O_SUB,
            it,
            0,
            self.bin(o, O_LSHR, it, 0, mag, self.iconst(o, it, mbits)),
            self.iconst(o, it, bias),
        );
        let one = self.iconst(o, it, 1);
        let mb = self.iconst(o, it, mbits);
        let fb0 = self.bin(o, O_SUB, it, 0, mb, exp_s);
        let fb1 = self.sel(o, it, self.icmp(o, C_SLT, fb0, one), one, fb0);
        let fb = self.sel(o, it, self.icmp(o, C_SGT, fb1, mb), mb, fb1);
        let unit = self.bin(o, O_SHL, it, 0, one, fb);
        let fmask = self.bin(o, O_SUB, it, 0, unit, one);
        let frac = self.bin(o, O_AND, it, 0, mag, fmask);
        let base = self.bin(o, O_AND, it, 0, bits, self.un(o, O_NOT, it, 0, fmask));
        let bump = switch c {
            core::SIMD_TRUNC => self.iconst(o, T_I8, 0),
            core::SIMD_FLOOR => self.and8(o, is_neg, self.icmp(o, C_NE, frac, z)),
            core::SIMD_CEIL => self.and8(o, self.icmp(o, C_EQ, sign, z), self.icmp(o, C_NE, frac, z)),
            _ => {
                let half = self.bin(o, O_LSHR, it, 0, unit, one);
                if num {
                    self.icmp(o, C_UGE, frac, half)
                } else {
                    let odd = self.icmp(o, C_NE, self.bin(o, O_AND, it, 0, base, unit), z);
                    self.or8(o, self.icmp(o, C_UGT, frac, half), self.and8(o, self.icmp(o, C_EQ, frac, half), odd))
                }
            },
        };
        let norm_bits = self.bin(o, O_ADD, it, 0, base, self.sel(o, it, bump, unit, z));
        let r_bits = self.sel(o, it, self.icmp(o, C_ULT, mag, pos_one), sub_bits, norm_bits);
        return self.sel(o, lt, keep, keep_v, self.un(o, O_BITCAST, lt, 0, r_bits));
    }

    fn float_rule(self: &Self, p: &mut Package, o: &mut Body, c: u8, num: bool, k: u32, ssa: &[Value; 3], lt: u8) (
        Value,
        Value
    ) {
        let dd = lt == T_F64;
        let it = flt_int(lt);
        let sb = ast::pick(dd, 1u64 << 63, 1u64 << 31);
        let fa = self.ld_lane(o, ssa[0], k, lt);
        if c == core::SIMD_COPYSIGN || c == core::SIMD_IS_SIGN_NEG {
            let ab = self.un(o, O_BITCAST, it, 0, fa);
            if c == core::SIMD_IS_SIGN_NEG {
                return (
                    VNONE,
                    self.icmp(o, C_NE, self.bin(o, O_AND, it, 0, ab, self.iconst(o, it, sb)), self.iconst(o, it, 0))
                );
            }
            let bb = self.un(o, O_BITCAST, it, 0, self.ld_lane(o, ssa[1], k, lt));
            let m = self.bin(o, O_AND, it, 0, ab, self.iconst(o, it, sb - 1));
            let s = self.bin(o, O_AND, it, 0, bb, self.iconst(o, it, sb));
            return (self.un(o, O_BITCAST, lt, 0, self.bin(o, O_OR, it, 0, m, s)), VNONE);
        }
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
            return (VNONE, self.fcmp(o, simd_cond(c, false, true), fa, self.ld_lane(o, ssa[1], k, lt)));
        }
        if c >= core::SIMD_IS_NAN && c <= core::SIMD_IS_SUBNORMAL {
            if c == core::SIMD_IS_NAN {
                return (VNONE, self.fcmp(o, C_UNO, fa, fa));
            }
            let absf = self.un(
                o,
                O_BITCAST,
                lt,
                0,
                self.bin(o, O_AND, it, 0, self.un(o, O_BITCAST, it, 0, fa), self.iconst(o, it, sb - 1)),
            );
            let minn = self.fconst(o, lt, ast::pick(dd, 0x0010000000000000u64, 0x00800000u64));
            let maxf = self.fconst(o, lt, ast::pick(dd, 0x7FEFFFFFFFFFFFFFu64, 0x7F7FFFFFu64));
            return (
                VNONE,
                switch c {
                    core::SIMD_IS_SUBNORMAL => self.and8(
                        o,
                        self.fcmp(o, C_OLT, absf, minn),
                        self.fcmp(o, C_ONE, absf, self.fconst(o, lt, 0)),
                    ),
                    core::SIMD_IS_INF => self.fcmp(o, C_OGT, absf, maxf),
                    core::SIMD_IS_FINITE => self.fcmp(o, C_OLE, absf, maxf),
                    _ => self.and8(o, self.fcmp(o, C_OLE, absf, maxf), self.fcmp(o, C_OGE, absf, minn)),
                }
            );
        }
        if c == core::SIMD_FMA {
            let fb = self.ld_lane(o, ssa[1], k, lt);
            let fc = self.ld_lane(o, ssa[2], k, lt);
            if self.has_fma {
                return (self.put(o, Inst { op: O_FMA, ty: lt, aux: 0, a: fa, b: fb, c: fc }), VNONE);
            }
            let args: [Value; 3] = [fa, fb, fc];
            let ft: [u32; 3] = [lt as u32, lt as u32, lt as u32];
            return (self.call_rt(p, o, ast::pick(dd, "fma", "fmaf"), args[0..3], ft[0..3], lt), VNONE);
        }
        if c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM {
            let lo = c == core::SIMD_MIN || c == core::SIMD_MINIMUM;
            return (self.fminmax(o, lt, lo, c >= core::SIMD_MINIMUM, true, fa, self.ld_lane(o, ssa[1], k, lt)), VNONE);
        }
        if c == core::SIMD_ABS {
            let ab = self.bin(o, O_AND, it, 0, self.un(o, O_BITCAST, it, 0, fa), self.iconst(o, it, sb - 1));
            return (self.un(o, O_BITCAST, lt, 0, ab), VNONE);
        }
        if c == core::SIMD_SQRT {
            return (self.un(o, O_FSQRT, lt, 0, fa), VNONE);
        }
        if c == core::SIMD_CEIL || c == core::SIMD_FLOOR || c == core::SIMD_TRUNC || c == core::SIMD_ROUND_EVEN {
            return (self.fround(o, lt, c, num, fa), VNONE);
        }
        return (self.un(o, O_FNEG, lt, 0, fa), VNONE);
    }

    fn lane_changed(self: &Self, o: &mut Body, sa0: Value, sa1: Value, k: u32, ty0: u8, ty1: u8, bs: bool, rs: bool) Value {
        let bt = lane_type(ty0);
        let rt = lane_type(ty1);
        let ff = is_float(bt);
        let tf = is_float(rt);
        if ff && tf {
            let a = self.ld_lane(o, sa0, k, bt);
            let bv = self.ld_lane(o, sa1, k, rt);
            return self.fcmp(
                o,
                C_UNE,
                if bt == T_F32 {
                    self.un(o, O_FPEXT, T_F64, 0, a)
                } else {
                    a
                },
                if rt == T_F32 {
                    self.un(o, O_FPEXT, T_F64, 0, bv)
                } else {
                    bv
                },
            );
        }
        if !ff && !tf {
            let x = self.ld_lane(o, sa0, k, bt);
            return self.narrow_lane(o, false, bt, type_bits(bt, self.ptr), bs, rt, type_bits(rt, self.ptr), rs, x).1;
        }
        let ib = ast::pick(ff, rt, bt);
        let isg = ast::pick(ff, rs, bs);
        let hi_b = 1023u64 + (type_bits(ib, self.ptr) - isg as u32) as u64 << 52;
        let lo_b = if isg {
            hi_b | 1u64 << 63
        } else {
            0u64
        };
        let mut va = if ff {
            self.ld_lane(o, sa0, k, bt)
        } else {
            self.ld_lane(o, sa1, k, rt)
        };
        if ast::pick(ff, bt, rt) == T_F32 {
            va = self.un(o, O_FPEXT, T_F64, 0, va);
        }
        let in_rng = self.and8(
            o,
            self.fcmp(o, C_OGE, va, self.fconst(o, T_F64, lo_b)),
            self.fcmp(o, C_OLT, va, self.fconst(o, T_F64, hi_b)),
        );
        let exact = if ff {
            self.fcmp(o, C_OEQ, va, self.fround(o, T_F64, core::SIMD_TRUNC, false, va))
        } else {
            let x = self.int_to(o, self.ld_lane(o, sa0, k, bt), bt, T_I64, bs);
            self.icmp(o, C_EQ, self.un(o, ast::pick(bs, O_FPTOSI, O_FPTOUI), T_I64, 0, va), x)
        };
        return self.bin(o, O_XOR, T_I8, 0, self.and8(o, in_rng, exact), self.iconst(o, T_I8, 1));
    }

    fn vmem(self: &Self, o: &mut Body, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) Value {
        let raw = c == core::SIMD_LOAD_RAW || c == core::SIMD_STORE_RAW;
        let load = c == core::SIMD_LOAD || c == core::SIMD_LOAD_RAW;
        let vt = if load {
            t.ty
        } else if raw {
            tys[1]
        } else {
            tys[2]
        };
        let addr = if raw {
            ops[0]
        } else {
            let p = self.load_at(o, T_PTR, ops[0], 0);
            self.ptr_idx(o, p, self.int_to(o, ops[1], tys[1], self.pt, false), type_bytes(lane_type(vt), self.ptr))
        };
        if load {
            return self.load_at(o, vt, addr, 0);
        }
        self.store_at(o, addr, ast::pick(raw, ops[1], ops[2]), 0);
        return VNONE;
    }

    fn vmem_masked(self: &Self, p: &mut Package, o: &mut Body, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) Value {
        let op = core::simd_op(c);
        let ar = op.arity as usize;
        let store = op.rule == core::SR_MSTORE;
        let vt = tys[ar - 1];
        let vv = ops[ar - 1];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, self.ptr);
        let n = lanes(vt);
        let ptrs = c == core::SIMD_GATHER_PTR || c == core::SIMD_SCATTER_PTR;
        let gat = c == core::SIMD_GATHER || c == core::SIMD_SCATTER || c == core::SIMD_GATHER_UNCHECKED;
        let sl = c < core::SIMD_GATHER_PTR;
        let cs = c == core::SIMD_COMPRESS_STORE;
        let base_p = if sl {
            self.load_at(o, T_PTR, ops[0], 0)
        } else {
            ops[0]
        };
        let len64 = if sl {
            self.int_to(o, self.load_at(o, self.pt, ops[0], self.ptr as i32), self.pt, T_I64, false)
        } else {
            VNONE
        };
        let st64 = if sl && !gat {
            self.int_to(o, ops[1], tys[1], T_I64, false)
        } else {
            VNONE
        };
        let all = trunc_bits(~0u64, n);
        let act = if c == core::SIMD_LOAD_OR {
            let rem = self.bin(o, O_SUB, T_I64, 0, len64, st64);
            let one = self.iconst(o, T_I64, 1);
            let m0 = self.bin(o, O_SUB, T_I64, 0, self.bin(o, O_SHL, T_I64, 0, one, rem), one);
            let m1 = self.sel(
                o,
                T_I64,
                self.icmp(o, C_UGE, rem, self.iconst(o, T_I64, n)),
                self.iconst(o, T_I64, all),
                m0,
            );
            self.sel(o, T_I64, self.icmp(o, C_UGE, len64, st64), m1, self.iconst(o, T_I64, 0))
        } else {
            let m0 = self.int_to(o, ops[ar - 2], tys[ar - 2], T_I64, false);
            if n < 64 {
                self.bin(o, O_AND, T_I64, 0, m0, self.iconst(o, T_I64, all))
            } else {
                m0
            }
        };
        let ix_sa = if gat {
            self.vec_slot(o, ops[1], tys[1])
        } else {
            VNONE
        };
        let ilt = if gat {
            lane_type(tys[1])
        } else {
            T_NONE
        };
        if cs && (t.aux & VOP_UNCHECKED) == 0 {
            let cnt = self.un(o, O_POPCNT, T_I64, 0, act);
            let ok = self.and8(
                o,
                self.icmp(o, C_UGE, len64, st64),
                self.icmp(o, C_UGE, self.bin(o, O_SUB, T_I64, 0, len64, st64), cnt),
            );
            let ta: [Value; 3] = [cnt, st64, len64];
            let tt: [u32; 3] = [T_I64 as u32, T_I64 as u32, T_I64 as u32];
            self.trap_rt(
                p,
                o,
                self.icmp(o, C_EQ, ok, self.iconst(o, T_I8, 0)),
                self.new_block(o, false),
                "__sc_vec_bounds",
                ta[0..3],
                tt[0..3],
            );
        }
        if sl && !cs && c != core::SIMD_GATHER_UNCHECKED && !(c == core::SIMD_SCATTER && (t.aux & VOP_UNCHECKED) != 0) {
            let tt: [u32; 4] = [T_I64 as u32, T_I64 as u32, T_I64 as u32, T_I8 as u32];
            for k in 0..n {
                let chk = self.new_block(o, false);
                let after = self.new_block(o, false);
                self.br(o, self.mask_bit_on(o, act, k), chk, after);
                o.begin(chk);
                let (xv, bad, is_st) = if gat {
                    let ix = self.int_to(o, self.ld_lane(o, ix_sa, k, ilt), ilt, T_I64, false);
                    (ix, self.icmp(o, C_UGE, ix, len64), 0u64)
                } else {
                    let rem = self.bin(o, O_SUB, T_I64, 0, len64, st64);
                    let ok = self.and8(
                        o,
                        self.icmp(o, C_UGE, len64, st64),
                        self.icmp(o, C_UGT, rem, self.iconst(o, T_I64, k)),
                    );
                    (st64, self.icmp(o, C_EQ, ok, self.iconst(o, T_I8, 0)), 1u64)
                };
                let ta: [Value; 4] = [self.iconst(o, T_I64, k), xv, len64, self.iconst(o, T_I8, is_st)];
                self.trap_rt(p, o, bad, after, "__sc_lane_bounds", ta[0..4], tt[0..4]);
            }
        }
        let vslot = self.vec_slot(o, vv, vt);
        let cur_ix_slot = if cs {
            let s = self.slot_addr(o, 8, 8);
            self.store_at(o, s, st64, 0);
            s
        } else {
            VNONE
        };
        for k in 0..n {
            let body_b = self.new_block(o, false);
            let after = self.new_block(o, false);
            self.br(o, self.mask_bit_on(o, act, k), body_b, after);
            o.begin(body_b);
            let ea = if ptrs {
                self.load_at(o, T_PTR, base_p, (k * self.ptr) as i32)
            } else {
                let ix64 = if gat {
                    self.int_to(o, self.ld_lane(o, ix_sa, k, ilt), ilt, T_I64, false)
                } else if cs {
                    self.load_at(o, T_I64, cur_ix_slot, 0)
                } else if sl {
                    self.bin(o, O_ADD, T_I64, 0, st64, self.iconst(o, T_I64, k))
                } else {
                    self.iconst(o, T_I64, k)
                };
                self.ptr_idx(o, base_p, self.int_to(o, ix64, T_I64, self.pt, false), eb)
            };
            if store {
                self.store_at(o, ea, self.ld_lane(o, vslot, k, lt), 0);
            } else {
                self.st_lane(o, vslot, k, lt, self.load_at(o, lt, ea, 0));
            }
            if cs {
                let cur = self.load_at(o, T_I64, cur_ix_slot, 0);
                self.store_at(o, cur_ix_slot, self.bin(o, O_ADD, T_I64, 0, cur, self.iconst(o, T_I64, 1)), 0);
            }
            self.jmp(o, after);
            o.begin(after);
        }
        if cs && t.ty != T_NONE {
            return self.int_to(
                o,
                self.bin(o, O_SUB, T_I64, 0, self.load_at(o, T_I64, cur_ix_slot, 0), st64),
                T_I64,
                t.ty,
                false,
            );
        }
        return if store {
            VNONE
        } else {
            self.load_at(o, vt, vslot, 0)
        };
    }

    fn vreduce(self: &Self, o: &mut Body, t: Inst, c: u8, sg: bool, ops: &[Value; 4], tys: &[u8; 4]) Value {
        let vt = tys[0];
        let lt = lane_type(vt);
        let n = lanes(vt);
        let sa0 = self.vec_slot(o, ops[0], vt);
        if c == core::SIMD_REDUCE_ADD_OVF || c == core::SIMD_REDUCE_MUL_OVF {
            return self.reduce_ovf(o, c == core::SIMD_REDUCE_ADD_OVF, sa0, lt, n, sg);
        }
        if c >= core::SIMD_ARG_MIN && c <= core::SIMD_ARG_MAX_NUM {
            return self.reduce_arg(o, c == core::SIMD_ARG_MIN || c == core::SIMD_ARG_MIN_NUM, sa0, lt, n, sg, t.ty);
        }
        let at = t.ty;
        let add = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_DOT;
        let mul = c == core::SIMD_REDUCE_MUL || c == core::SIMD_REDUCE_MUL_ORD || c == core::SIMD_REDUCE_MUL_TREE;
        let dot = c == core::SIMD_DOT;
        let sa1 = if dot {
            self.vec_slot(o, ops[1], tys[1])
        } else {
            VNONE
        };
        if is_float(lt) {
            let fop = ast::pick(add, O_FADD, O_FMUL);
            if c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE {
                let mut cur = Vector::<Value>::with_capacity(n as usize);
                for k in 0..n {
                    cur.push(self.ld_lane(o, sa0, k, lt));
                }
                let mut h = n / 2;
                while h != 0 {
                    for j in 0..h {
                        cur[j as usize] = self.bin(o, fop, lt, 0, cur[j as usize], cur[(j + h) as usize]);
                    }
                    h /= 2;
                }
                return cur[0];
            }
            let fold = add || mul;
            let neg0 = ast::pick(at == T_F64, 0x8000000000000000u64, 0x80000000u64);
            let mut acc = if fold {
                self.fconst(
                    o,
                    at,
                    if add {
                        neg0
                    } else {
                        pl::float_bits(at, 1)
                    },
                )
            } else {
                self.ld_lane(o, sa0, 0, lt)
            };
            let lo = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MINIMUM;
            for k in ast::pick(fold, 0u32, 1u32)..n {
                let mut fa = self.ld_lane(o, sa0, k, lt);
                if dot {
                    let mut fb = self.ld_lane(o, sa1, k, lt);
                    if at != lt {
                        fa = self.un(o, O_FPEXT, at, 0, fa);
                        fb = self.un(o, O_FPEXT, at, 0, fb);
                    }
                    fa = self.bin(o, O_FMUL, at, 0, fa, fb);
                }
                acc = if fold {
                    self.bin(o, fop, at, 0, acc, fa)
                } else {
                    self.fminmax(o, at, lo, c >= core::SIMD_REDUCE_MINIMUM, false, acc, fa)
                };
            }
            return acc;
        }
        let mut acc = if dot {
            self.iconst(o, at, 0)
        } else {
            self.int_to(o, self.ld_lane(o, sa0, 0, lt), lt, at, sg)
        };
        let lt_c = ast::pick(sg, C_SLT, C_ULT);
        for k in ast::pick(dot, 0u32, 1u32)..n {
            let x = self.int_to(o, self.ld_lane(o, sa0, k, lt), lt, at, sg);
            if dot {
                let y = self.int_to(o, self.ld_lane(o, sa1, k, lt), lt, at, sg);
                acc = self.bin(o, O_ADD, at, 0, acc, self.bin(o, O_MUL, at, 0, x, y));
            } else if c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX {
                let cmp = self.icmp(o, lt_c, x, acc);
                acc = self.sel(
                    o,
                    at,
                    cmp,
                    ast::pick(c == core::SIMD_REDUCE_MIN, x, acc),
                    ast::pick(c == core::SIMD_REDUCE_MIN, acc, x),
                );
            } else {
                let bop = if add {
                    O_ADD
                } else if mul {
                    O_MUL
                } else if c == core::SIMD_REDUCE_AND {
                    O_AND
                } else if c == core::SIMD_REDUCE_OR {
                    O_OR
                } else {
                    O_XOR
                };
                acc = self.bin(o, bop, at, 0, acc, x);
            }
        }
        return acc;
    }

    fn reduce_ovf(self: &Self, o: &mut Body, add: bool, sa: Value, lt: u8, n: u32, sg: bool) Value {
        let lb = type_bits(lt, self.ptr);
        let z64 = self.iconst(o, T_I64, 0);
        if add {
            let mut lo = z64;
            let mut hi = z64;
            for k in 0..n {
                let x = self.int_to(o, self.ld_lane(o, sa, k, lt), lt, T_I64, sg);
                let xhi = if sg {
                    self.bin(o, O_ASHR, T_I64, 0, x, self.iconst(o, T_I64, 63))
                } else {
                    z64
                };
                let s = self.bin(o, O_ADDO, T_I64, 0, lo, x);
                lo = s;
                hi = self.bin(
                    o,
                    O_ADD,
                    T_I64,
                    0,
                    self.bin(o, O_ADD, T_I64, 0, hi, xhi),
                    self.int_to(o, s | VFLAG, T_I8, T_I64, false),
                );
            }
            let want_hi = if sg {
                self.bin(o, O_ASHR, T_I64, 0, lo, self.iconst(o, T_I64, 63))
            } else {
                z64
            };
            let mut ovf = self.icmp(o, C_NE, hi, want_hi);
            if lb < 64 {
                let trunc_back = self.int_to(o, self.int_to(o, lo, T_I64, lt, sg), lt, T_I64, sg);
                ovf = self.or8(o, ovf, self.icmp(o, C_NE, trunc_back, lo));
            }
            return ovf;
        }
        let mut lo = self.iconst(o, T_I64, 1);
        let mut hi = z64;
        let mut sgn = z64;
        let mut has_zero = self.iconst(o, T_I8, 0);
        for k in 0..n {
            let mut x = self.int_to(o, self.ld_lane(o, sa, k, lt), lt, T_I64, sg);
            if sg {
                let neg = self.icmp(o, C_SLT, x, z64);
                sgn = self.bin(o, O_XOR, T_I64, 0, sgn, self.int_to(o, neg, T_I8, T_I64, false));
                x = self.sel(o, T_I64, neg, self.un(o, O_NEG, T_I64, 0, x), x);
            }
            has_zero = self.or8(o, has_zero, self.icmp(o, C_EQ, x, z64));
            hi = self.bin(o, O_OR, T_I64, 0, hi, self.bin(o, O_MULHU, T_I64, 0, lo, x));
            lo = self.bin(o, O_MUL, T_I64, 0, lo, x);
        }
        let lim = self.iconst(
            o,
            T_I64,
            if sg {
                1u64 << (lb - 1) as u64
            } else {
                trunc_bits(~0u64, lb)
            },
        );
        let mut ovf = self.icmp(o, C_UGT, lo, lim);
        if sg {
            ovf = self.or8(o, ovf, self.and8(o, self.icmp(o, C_EQ, lo, lim), self.icmp(o, C_EQ, sgn, z64)));
        }
        ovf = self.or8(o, ovf, self.icmp(o, C_NE, hi, z64));
        return self.sel(o, T_I8, has_zero, self.iconst(o, T_I8, 0), ovf);
    }

    fn reduce_arg(self: &Self, o: &mut Body, min: bool, sa: Value, lt: u8, n: u32, sg: bool, rty: u8) Value {
        if !is_float(lt) {
            let c = if min {
                ast::pick(sg, C_SLT, C_ULT)
            } else {
                ast::pick(sg, C_SGT, C_UGT)
            };
            let mut best = self.ld_lane(o, sa, 0, lt);
            let mut idx = self.iconst(o, rty, 0);
            for k in 1..n {
                let x = self.ld_lane(o, sa, k, lt);
                let better = self.icmp(o, c, x, best);
                best = self.sel(o, lt, better, x, best);
                idx = self.sel(o, rty, better, self.iconst(o, rty, k), idx);
            }
            return idx;
        }
        let it = flt_int(lt);
        let sb = ast::pick(lt == T_F64, 1u64 << 63, 1u64 << 31);
        let nv = self.iconst(o, rty, n);
        let mut idx = nv;
        let mut best = self.fconst(o, lt, 0);
        for k in 0..n {
            let cur = self.ld_lane(o, sa, k, lt);
            let not_nan = self.fcmp(o, C_OEQ, cur, cur);
            let take = if k == 0 {
                not_nan
            } else {
                let cb = self.bin(o, O_AND, it, 0, self.un(o, O_BITCAST, it, 0, cur), self.iconst(o, it, sb));
                let bb = self.bin(o, O_AND, it, 0, self.un(o, O_BITCAST, it, 0, best), self.iconst(o, it, sb));
                let want_neg = self.icmp(o, ast::pick(min, C_NE, C_EQ), cb, self.iconst(o, it, 0));
                let tie = self.and8(
                    o,
                    self.fcmp(o, C_OEQ, cur, best),
                    self.and8(o, self.icmp(o, C_NE, cb, bb), want_neg),
                );
                let win = self.or8(
                    o,
                    self.icmp(o, C_EQ, idx, nv),
                    self.or8(o, self.fcmp(o, ast::pick(min, C_OLT, C_OGT), cur, best), tie),
                );
                self.and8(o, not_nan, win)
            };
            best = self.sel(o, lt, take, cur, best);
            idx = self.sel(o, rty, take, self.iconst(o, rty, k), idx);
        }
        return idx;
    }

    fn vrearrange(self: &Self, b: &Body, o: &mut Body, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) Value {
        let rule = core::simd_op(c).rule;
        let vt = if rule == core::SR_MASKED {
            tys[1]
        } else {
            tys[0]
        };
        let lt = lane_type(vt);
        let eb = type_bytes(lt, self.ptr);
        let n = lanes(vt);
        if rule == core::SR_MASKED {
            let dsa = self.vec_slot(o, ops[2], vt);
            let vsa = self.vec_slot(o, ops[1], vt);
            let m64 = self.int_to(o, ops[0], tys[0], T_I64, false);
            let ix_slot = self.slot_addr(o, self.ptr, self.ptr);
            self.store_at(o, ix_slot, self.iconst(o, self.pt, 0), 0);
            let packed = if c == core::SIMD_COMPRESS {
                dsa
            } else {
                vsa
            };
            for k in 0..n {
                let body_b = self.new_block(o, false);
                let after = self.new_block(o, false);
                self.br(o, self.mask_bit_on(o, m64, k), body_b, after);
                o.begin(body_b);
                let ix = self.load_at(o, self.pt, ix_slot, 0);
                let pa = self.ptr_idx(o, packed, ix, eb);
                if c == core::SIMD_COMPRESS {
                    self.store_at(o, pa, self.ld_lane(o, vsa, k, lt), 0);
                } else {
                    self.st_lane(o, dsa, k, lt, self.load_at(o, lt, pa, 0));
                }
                self.store_at(o, ix_slot, self.bin(o, O_ADD, self.pt, 0, ix, self.iconst(o, self.pt, 1)), 0);
                self.jmp(o, after);
                o.begin(after);
            }
            return self.load_at(o, vt, dsa, 0);
        }
        let swz2 = c == core::SIMD_SWIZZLE2_ZERO || c == core::SIMD_SWIZZLE2_OOB;
        let oob = c == core::SIMD_SWIZZLE_OOB || c == core::SIMD_SWIZZLE2_OOB;
        let iop = ast::pick(swz2, 2usize, 1usize);
        let cnt = if rule == core::SR_INDEX {
            b.pool[t.c as usize]
        } else {
            lanes(tys[iop])
        };
        if oob {
            let ilt = lane_type(tys[iop]);
            let isa = self.vec_slot(o, ops[iop], tys[iop]);
            let lim = ast::pick(swz2, 2 * n, n);
            let mut mk = self.iconst(o, T_I64, 0);
            for k in 0..cnt {
                let ix = self.int_to(o, self.ld_lane(o, isa, k, ilt), ilt, T_I64, false);
                mk = self.or_mask_bit(o, mk, self.icmp(o, C_UGE, ix, self.iconst(o, T_I64, lim)), k);
            }
            return self.int_to(o, mk, T_I64, t.ty, false);
        }
        let dsa = self.slot_addr(o, type_bytes(t.ty, self.ptr), type_align(t.ty, self.ptr));
        let ssa = self.vec_slots(o, ops, tys);
        let zero = self.zero_of(o, lt);
        if rule == core::SR_INDEX {
            for k in 0..cnt {
                let j = b.pool[(t.c + 1 + k) as usize];
                let v = if j < n {
                    self.ld_lane(o, ssa[0], j, lt)
                } else if c == core::SIMD_SHUFFLE {
                    self.ld_lane(o, ssa[(j / n) as usize], j % n, lt)
                } else {
                    zero
                };
                self.st_lane(o, dsa, k, lt, v);
            }
            return self.load_at(o, t.ty, dsa, 0);
        }
        let ilt = lane_type(tys[iop]);
        let zpt = self.iconst(o, self.pt, 0);
        for k in 0..cnt {
            let ix64 = self.int_to(o, self.ld_lane(o, ssa[iop], k, ilt), ilt, T_I64, false);
            let ok0 = self.icmp(o, C_ULT, ix64, self.iconst(o, T_I64, n));
            let idx0 = self.sel(o, self.pt, ok0, self.int_to(o, ix64, T_I64, self.pt, false), zpt);
            let v0 = self.load_at(o, lt, self.ptr_idx(o, ssa[0], idx0, eb), 0);
            let v = if swz2 {
                let ok1 = self.icmp(o, C_ULT, ix64, self.iconst(o, T_I64, 2 * n));
                let sub = self.bin(o, O_SUB, T_I64, 0, ix64, self.iconst(o, T_I64, n));
                let idx1 = self.sel(
                    o,
                    self.pt,
                    ok1,
                    self.sel(o, self.pt, ok0, zpt, self.int_to(o, sub, T_I64, self.pt, false)),
                    zpt,
                );
                let v1 = self.load_at(o, lt, self.ptr_idx(o, ssa[1], idx1, eb), 0);
                self.sel(o, lt, ok0, v0, self.sel(o, lt, ok1, v1, zero))
            } else {
                self.sel(o, lt, ok0, v0, zero)
            };
            self.st_lane(o, dsa, k, lt, v);
        }
        return self.load_at(o, t.ty, dsa, 0);
    }
}
