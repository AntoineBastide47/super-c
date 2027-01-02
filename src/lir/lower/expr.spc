// Core-to-LIR rvalue, cast, operator, SIMD, aggregate, closure/dyn, and call emission.
import lir::lower::types as *;
import lir::lower::body as *;
import lir::lower::stmt as *;
import lir::lower::unit as *;
import lir::lower::wrappers as *;
import lir::ir as *;
import ast::ast as *;
import emit::cemit as cbe;
import ir::core as irc;
import ir::cpu_features as cf;
import ir::interp as iri;
import ir::layout as lay;
import lexer::token_type as tt;
import target::table as tgt;
import lir::eval as le;
import typechecker::render as rnd;

extend Lower {
    // Emits a fresh `PTR_NONNULL` copy for non-local addresses so `lir::opt` preserves non-nullness without tainting the source pointer.
    pub(module) fn nonnull_copy(self: &mut Self, a: Value) Value {
        if (a & VPARAM) == 0 {
            let t = self.b.insts[a as usize];
            if t.op == O_SLOTADDR || t.op == O_SYMADDR || t.op == O_PTRADD && (t.aux & PTR_NONNULL) != 0 {
                return a;
            }
        }
        return self.inst(O_PTRADD, T_PTR, PTR_NONNULL, a, VNONE, 0);
    }

    pub(module) fn rvalue(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rid: u32, ti: TyI) Value {
        let rv = b.rvalue(rid);
        let res = if rv.kind == irc::RV_USE {
            let v = self.operand(c, b, rv.a);
            if v != VNONE && (v & VFLAG) == 0 && rv.target != TYPE_NONE && self.vty(v) == T_PTR {
                let (mut rm, mut rt) = (b.module, TYPE_NONE);
                let (mut om, mut ot) = (b.module, TYPE_NONE);
                let ry = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
                let oy = Lower::resolved(c, b.module, Lower::op_ty(b, rv.a), &mut om, &mut ot);
                if ry.kind == TypeKind::TYPE_REFERENCE && oy.kind == TypeKind::TYPE_POINTER {
                    return self.nonnull_copy(v);
                }
            }
            v
        } else if rv.kind == irc::RV_ADDR {
            self.place_addr(c, b, rv.a)
        } else if rv.kind == irc::RV_REF {
            let n = self.b.insts.len() as u32;
            let a = self.place_addr(c, b, rv.a);
            if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && a >= n && self.b.insts[a as usize].op == O_PTRADD {
                self.b.insts.index_mut(a as usize).aux |= PTR_NONNULL;
                a
            } else if a == VNONE || (a & VFLAG) != 0 || self.vty(a) != T_PTR {
                a
            } else {
                self.nonnull_copy(a)
            }
        } else if rv.kind == irc::RV_CAST {
            self.cast(c, b, rv, ti)
        } else if rv.kind == irc::RV_UNARY {
            self.unary(c, b, rv, ti)
        } else if rv.kind == irc::RV_BINARY {
            self.binary(c, b, rv, ti)
        } else if rv.kind == irc::RV_LEN {
            self.len(c, b, rv.a, ti)
        } else if rv.kind == irc::RV_DISCRIMINANT {
            self.discriminant(c, b, rv.a, ti)
        } else if rv.kind == irc::RV_INTRINSIC {
            self.intrinsic(c, b, rv, ti)
        } else if rv.kind == irc::RV_AGGREGATE && rv.c == irc::AGG_VARIANT {
            let mut d: i64 = 0;
            if !self.variant_value(c, rv.item.module, rv.item.node, &mut d) {
                VNONE
            } else {
                self.iconst(ti.mty, d as u64)
            }
        } else if rv.kind == irc::RV_CLOSURE && rv.b == 0 {
            let mut s = String::new();
            c.mg.closure_sym(rv.item.module, rv.item.node, &mut s);
            self.symaddr(&s, SK_FUNC)
        } else if rv.kind == irc::RV_SIMD {
            self.simd(c, b, rv, ti, VNONE)
        } else {
            self.fail_v("rvalue")
        };
        if res != VNONE && (res & VFLAG) == 0 && (rv.pflags & 0x78) != 0 && float_like(self.vty(res)) {
            let af = (rv.pflags >> 3 & 0xF) as u16;
            let _ = self.inst(O_ASSUME, T_NONE, AK_FLOAT | af, res, VNONE, VNONE);
        }
        return res;
    }

    pub(module) fn variant_value(self: &mut Self, c: &mut cbe::CEmit, vm: ModuleId, vd: NodeId, out: &mut i64) bool {
        let pk = Lower::p(c);
        let mut pos: i64 = 0;
        let en = pk.variant_enum(DefId { module: vm, node: vd }, &mut pos);
        if pk.cir == null {
            return self.fail("variant");
        }
        let a = Lower::ast(c, vm);
        let mut ms = NodeList { start: 0, len: 0 };
        if en == NODE_NONE {
            ms = Lower::extern_enum_members(a, vd);
            if ms.len == 0 {
                return self.fail("variant");
            }
        } else {
            ms = a.ext(en).aggregate.members;
        }
        let mut cur: i64 = -1;
        let it = pk.cir as *mut iri::Interp;
        for k in 0..ms.len {
            let mid = a.list(ms)[k as usize];
            // Safety: `pk.cir` is non-null (checked above) and points to the package's CTFE interpreter.
            if !unsafe (*it).discr(vm, mid, cur, &mut cur) {
                return self.fail("discriminant");
            }
            if mid == vd {
                *out = cur;
                return true;
            }
        }
        return self.fail("variant");
    }

    pub(module) fn cast(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        if rv.b == irc::CAST_COERCE_FROM {
            return self.coerce(c, b, rv, VNONE, ti);
        }
        let ft0 = Lower::op_ty(b, rv.a);
        let ft = ast::pick(ft0 == TYPE_NONE, rv.target, ft0);
        let mut fi = TyI { cls: 0 };
        if !self.ty(c, b.module, ft, &mut fi) {
            return VNONE;
        }
        if c.mg.reaches_dyn(b.module, ft) {
            self.dyn_use(DYN_OUT);
        }
        self.hint = fi;
        if rv.b == irc::CAST_SIMD_ARRAY {
            let a = self.operand_addr(c, b, rv.a, fi);
            if a == VNONE {
                return VNONE;
            }
            return self.inst(O_LOAD, ti.mty, log2(fi.align) as u16, a, VNONE, 0);
        }
        let v = self.operand(c, b, rv.a);
        if v == VNONE || fi.cls != VC_SCALAR {
            return self.fail_v("cast-operand");
        }
        let from = fi.mty;
        let to = ti.mty;
        let fs = Lower::signed(c, b.module, ft);
        let ts = Lower::signed(c, b.module, rv.target);
        if is_vec(from) || is_vec(to) {
            let unchk = rv.b == irc::CAST_UNCHECKED || (rv.pflags & irc::RVF_NSW) != 0;
            if is_vec(from) && is_vec(to) && lanes(from) == lanes(to) {
                return self.vec_convert(v, from, to, fs, ts, unchk);
            }
            let flags = ast::pick(fs, VOP_SIGNED, 0) | ast::pick(ts, VOP_DSIGNED, 0) | ast::pick(
                unchk,
                VOP_UNCHECKED,
                0,
            );
            return self.vop(irc::OP_CAST as u16 | flags, to, [v], VNONE);
        }
        if rv.b == irc::CAST_MASK_BITS {
            return self.int_to(v, to, false);
        }
        return self.convert(v, from, to, fs, ts, rv.b == irc::CAST_UNCHECKED);
    }

    fn vec_convert(self: &mut Self, v: Value, from: u8, to: u8, fs: bool, ts: bool, unchecked: bool) Value {
        if from == to {
            return v;
        }
        let fl = lane_type(from);
        let tl = lane_type(to);
        let n = lanes(to);
        if fl == tl {
            return v;
        }
        let fb = type_bytes(fl, 8);
        let tb = type_bytes(tl, 8);
        if is_float(fl) && is_float(tl) {
            return self.inst(ast::pick(tl == T_F64, O_FPEXT, O_FPTRUNC), to, 0, v, VNONE, VNONE);
        }
        if is_int(fl) && is_int(tl) {
            let mut cur = v;
            let mut w = fb;
            if fb < tb {
                let op = ast::pick(fs, O_SEXT, O_ZEXT);
                while w < tb {
                    w *= 2;
                    cur = self.inst(op, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
                }
            } else {
                while w > tb {
                    w /= 2;
                    cur = self.inst(O_TRUNC, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
                }
            }
            return cur;
        }
        if is_int(fl) && is_float(tl) {
            if fb < 4 {
                let mut cur = v;
                let mut w = fb;
                let op = ast::pick(fs, O_SEXT, O_ZEXT);
                while w < 4 {
                    w *= 2;
                    cur = self.inst(op, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
                }
                return self.inst(O_SITOFP, to, 0, cur, VNONE, VNONE);
            }
            return self.inst(ast::pick(fs, O_SITOFP, O_UITOFP), to, 0, v, VNONE, VNONE);
        }
        let cv_aux: u16 = ast::pick(unchecked, CV_UNCHECKED, 0u16);
        let op = ast::pick(ts, O_FPTOSI, O_FPTOUI);
        if fl == T_F32 && tb == 8 {
            let ext = self.inst(O_FPEXT, vec_type(T_F64, n), 0, v, VNONE, VNONE);
            return self.inst(op, to, cv_aux, ext, VNONE, VNONE);
        }
        if tb >= 4 {
            return self.inst(op, to, cv_aux, v, VNONE, VNONE);
        }
        let it32 = vec_type(T_I32, n);
        let mut cur = self.inst(op, it32, cv_aux, v, VNONE, VNONE);
        if !unchecked {
            let bits = 8 * tb;
            let hi = ast::pick(ts, (1u64 << (bits - 1) as u64) - 1, (1u64 << bits as u64) - 1);
            let hc = self.iconst(T_I32, hi);
            let hv = self.inst(O_SPLAT, it32, 0, hc, VNONE, VNONE);
            let mt = mask_type(it32);
            if ts {
                let lo = 0u64.wrapping_sub(1u64 << (bits - 1) as u64);
                let lc = self.iconst(T_I32, lo);
                let lv = self.inst(O_SPLAT, it32, 0, lc, VNONE, VNONE);
                let ml = self.inst(O_VCMP, mt, C_SGT, cur, lv, VNONE);
                cur = self.inst(O_VSEL, it32, 0, ml, cur, lv);
            }
            let mh = self.inst(O_VCMP, mt, ast::pick(ts, C_SLT, C_ULT), cur, hv, VNONE);
            cur = self.inst(O_VSEL, it32, 0, mh, cur, hv);
        }
        let mut w: u32 = 4;
        while w > tb {
            w /= 2;
            cur = self.inst(O_TRUNC, vec_type(int_type(w), n), 0, cur, VNONE, VNONE);
        }
        return cur;
    }

    pub(module) fn convert(self: &mut Self, v: Value, from: u8, to: u8, fs: bool, ts: bool, unchecked: bool) Value {
        if from == to {
            return v;
        }
        if is_float(from) && is_float(to) {
            return self.inst(ast::pick(to == T_F64, O_FPEXT, O_FPTRUNC), to, 0, v, VNONE, VNONE);
        }
        if is_float(from) {
            let it = ast::pick(to == T_PTR, self.ptr_int(), to);
            let r = self.inst(
                ast::pick(ts, O_FPTOSI, O_FPTOUI),
                it,
                ast::pick(unchecked, CV_UNCHECKED, 0),
                v,
                VNONE,
                VNONE,
            );
            return self.int_to(r, to, ts);
        }
        if is_float(to) {
            let mut x = v;
            if from == T_PTR {
                x = self.int_to(v, self.ptr_int(), false);
            }
            return self.inst(ast::pick(fs, O_SITOFP, O_UITOFP), to, 0, x, VNONE, VNONE);
        }
        return self.int_to(v, to, fs);
    }

    fn unary(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        let t = (rv.b as u8) as tt::TokenType;
        let mut x = self.operand(c, b, rv.a);
        if x == VNONE {
            return self.fail_v("unary-operand");
        }
        let at = Lower::op_ty(b, rv.a);
        let mut rm = b.module;
        let mut rt = at;
        let y = Lower::resolved(c, b.module, at, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_REFERENCE {
            let mut ei = TyI { cls: 0 };
            if !self.ty(c, rm, y.as_data.elem, &mut ei) {
                return VNONE;
            }
            x = self.load(ei.mty, x, 0, false);
        }
        let ty = self.vty(x);
        let tyy = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
        if tyy.kind == TypeKind::TYPE_MASK {
            let n = c.mg.arr_len(rm, &tyy) as u64;
            let ones = self.iconst(ty, ~0u64 >> 64 - n);
            return self.arith(O_XOR, x, ones);
        }
        let signed = Lower::signed(c, b.module, at);
        if t == tt::TokenType::Minus {
            if is_float(ty) || is_vec(ty) && is_float(lane_type(ty)) {
                return self.inst(O_FNEG, ty, 0, x, VNONE, VNONE);
            }
            if is_vec(ty) {
                let z = self.zero(ty);
                let nsw = (rv.pflags & irc::RVF_NSW) != 0;
                if !self.wrap && signed && !nsw {
                    let m = self.vop(
                        (irc::OP_SIMD + irc::SIMD_OVF_SUB as u32) as u16 | VOP_SIGNED,
                        mask_int(lanes(ty)),
                        [z, x],
                        VNONE,
                    );
                    self.lane_check(m, "attempt to negate with overflow");
                }
                return self.inst(O_SUB, ty, ast::pick(nsw, ARITH_NSW, 0u16), z, x, VNONE);
            }
            let z = self.zero(ty);
            let nsw = (rv.pflags & irc::RVF_NSW) != 0;
            if !self.wrap && signed && !nsw {
                let o = self.inst(O_SUBO, ty, OV_SIGNED, z, x, VNONE);
                self.check(VFLAG | o, "attempt to negate with overflow");
                return o;
            }
            return self.inst(O_SUB, ty, ast::pick(nsw, ARITH_NSW, 0u16), z, x, VNONE);
        }
        if t == tt::TokenType::Bang && !is_vec(ty) && Lower::builtin(c, b.module, at) == BuiltinType::BT_BOOL {
            let one = self.iconst(T_I8, 1);
            let r = self.arith(O_XOR, x, one);
            for q in 0..self.hints.len() {
                if (self.hints[q] >> 1) as u32 == x {
                    self.hints.push(r as u64 << 1 | (self.hints[q] ^ 1) & 1);
                    break;
                }
            }
            return r;
        }
        if t == tt::TokenType::Bang || t == tt::TokenType::Tilde {
            return self.inst(O_NOT, ty, 0, x, VNONE, VNONE);
        }
        let _ = ti;
        return self.fail_v("unary");
    }

    fn lane_check(self: &mut Self, m: Value, msg: str) {
        self.lane_checks(m, msg, VNONE, "");
    }

    fn lane_checks(self: &mut Self, m0: Value, msg0: str, m1: Value, msg1: str) {
        let f = if m1 == VNONE {
            m0
        } else {
            self.arith(O_OR, m0, m1)
        };
        let z = self.zero(self.vty(f));
        let fail = self.icmp(C_NE, f, z);
        let next = self.br_cold(fail);
        if m1 == VNONE {
            self.lane_panic(msg0, f);
        } else {
            let neg = self.arith(O_SUB, z, f);
            let low = self.arith(O_AND, f, neg);
            let in0 = self.arith(O_AND, m0, low);
            let s = self.icmp(C_NE, in0, z);
            let p0 = self.cold_block();
            let p1 = self.cold_block();
            self.br(s, p0, p1);
            self.b.begin(p0);
            self.lane_panic(msg0, f);
            self.b.begin(p1);
            self.lane_panic(msg1, f);
        }
        self.b.begin(next);
    }

    fn trap_call(self: &mut Self, fail: Value, name: str, args: []Value, tys: []u32) {
        let next = self.br_cold(fail);
        let _ = self.call_sym(name, args, tys, T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        self.b.begin(next);
    }

    fn panic_now(self: &mut Self, msg: str) {
        let pb = self.cold_block();
        let next = self.block();
        let ep = self.edge(pb, NONE, NONE);
        let en = self.edge(next, NONE, NONE);
        let yes = self.iconst(T_I8, 1);
        let _ = self.inst(O_BR, T_NONE, 0, yes, ep, en);
        self.b.begin(pb);
        let mid = self.b.ref_msg(self.pkg.add_message(msg));
        let _ = self.inst(O_PANIC, T_NONE, 0, mid, VNONE, VNONE);
        self.b.begin(next);
    }

    fn cold_block(self: &mut Self) u32 {
        let k = self.block();
        self.b.blocks.index_mut(k as usize).flags = BLOCK_COLD;
        return k;
    }

    pub(module) fn jmp(self: &mut Self, dst: u32) {
        let e = self.edge(dst, NONE, NONE);
        let _ = self.inst(O_JMP, T_NONE, 0, e, VNONE, VNONE);
    }

    pub(module) fn br(self: &mut Self, cond: Value, yes: u32, no: u32) {
        let ey = self.edge(yes, NONE, NONE);
        let en = self.edge(no, NONE, NONE);
        let _ = self.inst(O_BR, T_NONE, 0, cond, ey, en);
    }

    fn br_cold(self: &mut Self, fail: Value) u32 {
        let pb = self.cold_block();
        let next = self.block();
        self.br(fail, pb, next);
        self.b.begin(pb);
        return next;
    }

    fn lane_panic(self: &mut Self, msg: str, m: Value) {
        let mid = self.b.ref_msg(self.pkg.add_message(msg));
        let _ = self.inst(O_PANIC, T_NONE, 0, mid, m, VNONE);
    }

    pub(module) fn vop(self: &mut Self, op: u16, ty: u8, args: []Value, lanes: u32) Value {
        let at = self.b.pool_list(args);
        return self.inst(O_VOP, ty, op, at, args.len() as u32, lanes);
    }

    fn halves(self: &mut Self, v: Value, chunks: u32, out: &mut Vector<Value>) {
        let lo = (irc::OP_SIMD + irc::SIMD_LOW_HALF as u32) as u16;
        let hi = (irc::OP_SIMD + irc::SIMD_HIGH_HALF as u32) as u16;
        let mut level = Vector::<Value>::new();
        let mut next = Vector::<Value>::new();
        level.push(v);
        while level.len() as u32 < chunks {
            next.truncate(0);
            for k in 0..level.len() {
                let x = level[k];
                let ht = vec_type(lane_type(self.vty(x)), lanes(self.vty(x)) / 2);
                next.push(self.vop(lo, ht, [x], VNONE));
                next.push(self.vop(hi, ht, [x], VNONE));
            }
            level.truncate(0);
            level.extend_copy(&next);
        }
        out.extend_copy(&level);
    }

    fn compress_steps(
        self: &mut Self,
        swz: str,
        v: Value,
        p: Value,
        m: Value,
        steps: u32,
        cl: u32,
        ub: u32,
        cb: u32,
        pop: bool,
        tbl: Value,
        tcnt: Value,
    ) Value {
        let vt = self.vty(v);
        let lt = lane_type(vt);
        let lb = type_bytes(lt, self.pkg.ptr_bytes);
        let it = int_type(self.pkg.ptr_bytes);
        let rw = cb / ub.max(1);
        let bt = vec_type(ast::pick(ub == 4, T_I32, T_I8), rw);
        let swizzle = (irc::OP_SIMD + irc::SIMD_SWIZZLE_ZERO as u32) as u16 | VOP_UNCHECKED;
        let sty: [u32; 2] = [bt as u32, bt as u32];
        let mut parts = Vector::<Value>::with_capacity(steps as usize);
        if ub != 0 {
            self.halves(v, steps, &mut parts);
        }
        let mut k = self.iconst(it, 0);
        for j in 0..steps {
            let sh = self.inst(O_LSHR, T_I64, 0, m, self.iconst(T_I64, j * cl), VNONE);
            let bits = self.arith(O_AND, sh, self.iconst(T_I64, (1u32 << cl) - 1));
            let row = self.int_to(bits, it, false);
            let q = self.ptradd(p, k, lb, 0);
            if ub == 0 {
                for i in 0..cl {
                    let e = self.inst(O_VEXTRACT, lt, (j * cl + i) as u16, v, VNONE, VNONE);
                    if i == 0 {
                        self.store(e, q, 0, true);
                        continue;
                    }
                    let o = self.load(T_I8, self.ptradd(tbl, row, cl, i - 1), 0, true);
                    self.store(e, self.ptradd(q, self.int_to(o, it, false), lb, 0), 0, true);
                }
            } else {
                let x = self.inst(O_BITCAST, bt, 0, parts[j as usize], VNONE, VNONE);
                let ra = self.ptradd(tbl, row, rw, 0);
                let r = if ub == 4 {
                    let ix = self.load(vec_type(T_I8, rw), ra, 0, true);
                    let wx = self.inst(O_ZEXT, bt, 0, ix, VNONE, VNONE);
                    self.vop(swizzle, bt, [x, wx], VNONE)
                } else {
                    let ix = self.load(bt, ra, 0, true);
                    let sargs: [Value; 2] = [x, ix];
                    self.call_sym(swz, sargs[0..2], sty[0..2], sig_code(bt, false))
                };
                self.store(r, q, 0, true);
            }
            let pc = if pop {
                self.inst(O_POPCNT, T_I64, 0, bits, VNONE, VNONE)
            } else if ub != 0 {
                self.load(T_I8, self.ptradd(tcnt, row, 1, 0), 0, true)
            } else {
                self.load(T_I8, self.ptradd(tbl, row, cl, cl - 1), 0, true)
            };
            k = self.arith(O_ADD, k, self.int_to(pc, it, false));
        }
        return k;
    }

    // Lowers checked SIMD `compress_store` via lookup-table swizzles split into fast (full-vector
    // headroom), tight-headroom, and slow scalar/panic tail blocks.
    // Keeps only the mask live across the fast/tail branch so x86-64 avoids spills and Wasm avoids rematerializing tables in cold blocks.
    fn compress_chunks(self: &mut Self, c: &mut cbe::CEmit, args: []Value, code: u16, rt: u8) Value {
        let vt = self.vty(args[3]);
        let lb = type_bytes(lane_type(vt), self.pkg.ptr_bytes);
        let n = lanes(vt);
        let cpu = self.pkg.cpu_of(&self.b);
        let mut cb: u32 = 32;
        let mut ub: u32 = ast::pick(cpu.vector >= 32 && lb >= 4 && n * lb >= 32, 4u32, 0u32);
        let mut swz = String::new();
        if ub == 0 {
            cb = ast::pick(n * lb >= 16, 16u32, 8u32);
            let mut byt = c.lir_entry(irc::SIMD_SWIZZLE_ZERO, BuiltinType::BT_U8, BuiltinType::BT_U8, cb, &mut swz);
            if !byt && cb == 16 {
                cb = 8;
                swz.clear();
                byt = c.lir_entry(irc::SIMD_SWIZZLE_ZERO, BuiltinType::BT_U8, BuiltinType::BT_U8, 8, &mut swz);
            }
            ub = byt as u32;
        }
        let cl = ast::pick(ub != 0, cb / lb, n.min(4));
        if ub == 1 && (swz.len() == 0 || cl < 2 || cl > 8 || n % cl != 0) || ub == 0 && lb < 2 {
            return VNONE;
        }
        let rows = 1u32 << cl;
        let rw = ast::pick(ub != 0, cb / ub.max(1), cl);
        let mut tb = String::with_capacity((rows * rw) as usize);
        for r in 0..rows {
            if ub == 0 {
                for i in 0..cl {
                    tb.push_byte((r & (2u32 << i) - 1).count_ones() as u8);
                }
                continue;
            }
            for pass in 0..2u32 {
                for i in 0..cl {
                    if (r >> i & 1) == 1 - pass {
                        for j in 0..lb / ub {
                            tb.push_byte((i * (lb / ub) + j) as u8);
                        }
                    }
                }
            }
        }
        let it = int_type(self.pkg.ptr_bytes);
        let m = self.int_to(args[2], T_I64, false);
        let st = self.int_to(args[1], it, false);
        let ptr = self.load(T_PTR, args[0], 0, false);
        let len = self.load(it, args[0], self.pkg.ptr_bytes, false);
        let s = self.rodata(&mut tb);
        let ks = self.sym_of(s);
        let tbl = self.inst(O_SYMADDR, T_PTR, 0, ks, 0, VNONE);
        let pop = ub != 0 && (cpu.popcnt || cpu.cssc);
        let mut tcnt = VNONE;
        if ub != 0 && !pop {
            let mut tc = String::with_capacity(rows as usize);
            for r in 0..rows {
                tc.push_byte(r.count_ones() as u8);
            }
            let sc = self.rodata(&mut tc);
            let kc = self.sym_of(sc);
            tcnt = self.inst(O_SYMADDR, T_PTR, 0, kc, 0, VNONE);
        }
        // Emit fast-path headroom check, tight-tail swizzle path, and cold bounds-panic fallback.
        let steps = n / cl;
        let cs = self.new_slot(TyI { cls: VC_SCALAR, mty: it, size: self.pkg.ptr_bytes, align: self.pkg.ptr_bytes });
        let n1 = self.iconst(it, n - 1);
        let big = self.icmp(C_UGT, len, n1);
        let lim = self.inst(O_SELECT, it, 0, big, self.arith(O_SUB, len, n1), self.iconst(it, 0));
        let fast = self.icmp(C_ULT, st, lim);
        let nb = self.block();
        self.b.blocks.index_mut(nb as usize).flags = BLOCK_UNLIKELY;
        let fb = self.block();
        let hb = if ub == 1 {
            fb
        } else {
            let k = self.block();
            self.b.blocks.index_mut(k as usize).flags = BLOCK_UNLIKELY;
            k
        };
        let sb = self.block();
        self.b.blocks.index_mut(sb as usize).flags = BLOCK_UNLIKELY;
        let join = self.block();
        self.br(fast, fb, nb);
        self.b.begin(nb);
        let all = self.inst(O_POPCNT, T_I64, 0, m, VNONE, VNONE);
        let cnt = self.int_to(all, it, false);
        let tl = ast::pick(ub == 4, cl / 2, ast::pick(ub == 0, 1u32, cl));
        let inside = self.icmp(C_UGE, len, st);
        let after = self.arith(O_SUB, len, st);
        let more = self.arith(O_ADD, after, self.iconst(it, 1));
        let room = self.inst(O_SELECT, it, 0, inside, more, self.iconst(it, 0));
        let need = self.arith(O_ADD, cnt, self.iconst(it, tl));
        let tight = self.icmp(C_ULT, need, room);
        self.br(tight, hb, sb);
        self.b.begin(fb);
        let p = self.ptradd(ptr, st, lb, 0);
        let fc = self.compress_steps(&swz, args[3], p, m, steps, cl, ub, cb, pop, tbl, tcnt);
        self.store(fc, cs, 0, false);
        self.jmp(join);
        if ub == 0 {
            self.b.begin(hb);
            let hp = self.ptradd(ptr, st, lb, 0);
            let _ = self.compress_steps(&swz, args[3], hp, m, steps, cl, ub, cb, pop, tbl, tcnt);
            self.store(cnt, cs, 0, false);
            self.jmp(join);
        }
        if ub == 4 {
            self.b.begin(hb);
            let hp = self.ptradd(ptr, st, lb, 0);
            let bt = vec_type(T_I32, rw);
            let swizzle = (irc::OP_SIMD + irc::SIMD_SWIZZLE_ZERO as u32) as u16 | VOP_UNCHECKED;
            let low = (irc::OP_SIMD + irc::SIMD_LOW_HALF as u32) as u16;
            let mut parts = Vector::<Value>::with_capacity(steps as usize);
            self.halves(args[3], steps, &mut parts);
            let mut hk = self.iconst(it, 0);
            for h in 0..2 * steps {
                let sh = self.inst(O_LSHR, T_I64, 0, m, self.iconst(T_I64, h * tl), VNONE);
                let bits = self.arith(O_AND, sh, self.iconst(T_I64, (1u32 << tl) - 1));
                let place = self.arith(O_SHL, bits, self.iconst(T_I64, (h & 1) * tl));
                let x = self.inst(O_BITCAST, bt, 0, parts[(h / 2) as usize], VNONE, VNONE);
                let ix = self.load(vec_type(T_I8, rw), self.ptradd(tbl, self.int_to(place, it, false), rw, 0), 0, true);
                let wx = self.inst(O_ZEXT, bt, 0, ix, VNONE, VNONE);
                let r = self.vop(swizzle, bt, [x, wx], VNONE);
                let half = self.vop(low, vec_type(T_I32, 4), [r], VNONE);
                self.store(half, self.ptradd(hp, hk, lb, 0), 0, true);
                if h + 1 == 2 * steps {
                    break;
                }
                let pc = if pop {
                    self.inst(O_POPCNT, T_I64, 0, bits, VNONE, VNONE)
                } else {
                    self.load(T_I8, self.ptradd(tcnt, self.int_to(bits, it, false), 1, 0), 0, true)
                };
                hk = self.arith(O_ADD, hk, self.int_to(pc, it, false));
            }
            self.store(cnt, cs, 0, false);
            self.jmp(join);
        }
        self.b.begin(sb);
        let pb = self.cold_block();
        let past = self.icmp(C_UGE, cnt, room);
        self.split(past, pb, true);
        let last = self.b.blocks.len() - 1;
        self.b.blocks.index_mut(last).flags = BLOCK_UNLIKELY;
        let _ = self.vop(code | VOP_UNCHECKED, rt, args, VNONE);
        self.store(cnt, cs, 0, false);
        self.jmp(join);
        self.b.begin(pb);
        let tys: [u32; 3] = [T_I64 as u32, T_I64 as u32, T_I64 as u32];
        let targs: [Value; 3] = [
            self.int_to(cnt, T_I64, false),
            self.int_to(st, T_I64, false),
            self.int_to(len, T_I64, false),
        ];
        let _ = self.call_sym("__sc_vec_bounds", targs[0..3], tys[0..3], T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        self.b.begin(join);
        let total = self.load(it, cs, 0, false);
        return self.int_to(total, rt, false);
    }

    fn gather_checked(self: &mut Self, args: []Value, code: u16, rt: u8) Value {
        self.simd_lane_bounds(args);
        let unchecked = (irc::OP_SIMD + irc::SIMD_GATHER_UNCHECKED as u32) as u16 | code & ~VOP_CODE;
        return self.vop(unchecked, rt, args, VNONE);
    }

    fn scatter_checked(self: &mut Self, args: []Value, code: u16) Value {
        if (code & VOP_UNCHECKED) != 0 {
            return self.vop(code, T_NONE, args, VNONE);
        }
        self.simd_lane_bounds(args);
        return self.vop(code | VOP_UNCHECKED, T_NONE, args, VNONE);
    }

    fn simd_lane_bounds(self: &mut Self, args: []Value) {
        let xt = self.vty(args[1]);
        let il = lane_type(xt);
        let pt = int_type(self.pkg.ptr_bytes);
        let mt = mask_int(lanes(xt));
        let len = self.load(pt, args[0], self.pkg.ptr_bytes, false);
        let mut lim = len;
        let mut m = self.int_to(args[2], mt, false);
        if type_bits(il, 8) < type_bits(pt, 8) {
            let top = self.iconst(pt, ~0u64 >> (64 - type_bits(il, 8)) as u64);
            let over = self.icmp(C_UGT, len, top);
            lim = self.inst(O_SELECT, pt, 0, over, top, len);
            m = self.inst(O_SELECT, mt, 0, over, self.zero(mt), m);
        }
        let lanes_lim = self.inst(O_SPLAT, xt, 0, self.int_to(lim, il, false), VNONE, VNONE);
        let past = self.vop((irc::OP_SIMD + irc::SIMD_CMP_GE as u32) as u16, mt, [args[1], lanes_lim], VNONE);
        let active = self.arith(O_AND, past, m);
        let fail = self.icmp(C_NE, active, self.zero(mt));
        let next = self.br_cold(fail);
        let lane = self.inst(O_CTZ, T_I64, 0, self.int_to(active, T_I64, false), VNONE, VNONE);
        let s = self.b.slot(type_bytes(xt, self.pkg.ptr_bytes), log2(type_align(xt, self.pkg.ptr_bytes)) as u8);
        let sa = self.inst(O_SLOTADDR, T_PTR, 0, s, VNONE, VNONE);
        self.store(args[1], sa, 0, false);
        let at = self.ptradd(sa, self.int_to(lane, pt, false), type_bytes(il, 8), 0);
        let x = self.load(il, at, 0, false);
        let tys: [u32; 4] = [T_I64 as u32, T_I64 as u32, T_I64 as u32, T_I8 as u32];
        let ta: [Value; 4] = [lane, self.int_to(x, T_I64, false), self.int_to(len, T_I64, false), self.iconst(T_I8, 0)];
        let _ = self.call_sym("__sc_lane_bounds", ta[0..4], tys[0..4], T_NONE);
        let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
        self.b.begin(next);
    }

    // IEEE 754-2019 `minimumNumber`/`maximumNumber`: quiets signaling NaNs (`fmaxnm(x, x)` on arm64, `x + -0.0` on x86-64) before the hardware op.
    fn min_num(self: &mut Self, code: u16, vt: u8, x: Value, y: Value) Value {
        let m = self.pkg.vminnum;
        if m == VMIN_EXACT {
            return self.vop(code, vt, [x, y], VNONE);
        }
        let c = code | VOP_NUM | VOP_FIRST;
        if m == VMIN_QUIET {
            let mx = (irc::OP_SIMD + irc::SIMD_MAX as u32) as u16 | VOP_NUM;
            let qx = self.vop(mx, vt, [x, x], VNONE);
            let qy = self.vop(mx, vt, [y, y], VNONE);
            return self.vop(c, vt, [qx, qy], VNONE);
        }
        if m == VMIN_NUM {
            let (w, nw) = splat_words(&mut self.b, vt, 1u64 << (type_bits(lane_type(vt), 8) - 1) as u64);
            let zs = self.inst(O_WCONST, vt, 0, w, nw, VNONE);
            let qx = self.inst(O_FADD, vt, 0, x, zs, VNONE);
            return self.vop(c, vt, [qx, y], VNONE);
        }
        return VNONE;
    }

    fn split_entry(self: &mut Self, ename: &String, args: []Value, chunks: u32, rt: u8) Value {
        assert(chunks >= 2 && (chunks & chunks - 1) == 0, "split_entry: a power-of-two chunk count");
        let cat = (irc::OP_SIMD + irc::SIMD_CONCAT as u32) as u16;
        let mut parts = Vector::<Value>::with_capacity(args.len() * chunks as usize);
        for q in 0..args.len() {
            self.halves(args[q], chunks, &mut parts);
        }
        let mut level = Vector::<Value>::new();
        let mut next = Vector::<Value>::new();
        let mut tys = Vector::<u32>::with_capacity(args.len());
        for q in 0..args.len() {
            tys.push(self.vty(parts[q * chunks as usize]));
        }
        let ct = vec_type(lane_type(rt), lanes(rt) / chunks);
        let cret = sig_code(ct, false);
        level.truncate(0);
        let mut one = Vector::<Value>::with_capacity(args.len());
        for j in 0..chunks as usize {
            one.truncate(0);
            for q in 0..args.len() {
                one.push(parts[q * chunks as usize + j]);
            }
            level.push(self.call_sym(ename.as_str(), one[0..one.len()], tys[0..tys.len()], cret));
        }
        while level.len() > 1 {
            next.truncate(0);
            for k in 0..level.len() / 2 {
                let x = level[2 * k];
                let wt = vec_type(lane_type(self.vty(x)), 2 * lanes(self.vty(x)));
                next.push(self.vop(cat, wt, [x, level[2 * k + 1]], VNONE));
            }
            level.truncate(0);
            level.extend_copy(&next);
        }
        return level[0];
    }

    fn bin_operand(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        opid: u32,
        rm: &mut ModuleId,
        rt: &mut TypeId,
    ) Value {
        let t = Lower::op_ty(b, opid);
        let y = Lower::resolved(c, b.module, t, rm, rt);
        let v = self.operand(c, b, opid);
        if v == VNONE {
            return VNONE;
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            let em = *rm;
            let mut ei = TyI { cls: 0 };
            let _ = Lower::resolved(c, em, y.as_data.elem, rm, rt);
            if !self.ty(c, *rm, *rt, &mut ei) {
                return VNONE;
            }
            if ei.cls != VC_SCALAR {
                return v;
            }
            return self.load(ei.mty, v, 0, false);
        }
        return v;
    }
}

extend Lower {
    fn binary(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        let t = rv.c as tt::TokenType;
        let mut am = b.module;
        let mut at = TYPE_NONE;
        let ay = Lower::resolved(c, b.module, Lower::op_ty(b, rv.a), &mut am, &mut at);
        let aref = ay.kind == TypeKind::TYPE_REFERENCE;
        if aref {
            let _ = Lower::resolved(c, am, ay.as_data.elem, &mut am, &mut at);
        }
        let cmp = t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual || t == tt::TokenType::LessThan || t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThan || t == tt::TokenType::GreaterThanEqual;
        let mut ai = TyI { cls: 0 };
        if !self.ty(c, am, at, &mut ai) {
            return VNONE;
        }
        if (ai.cls == VC_MEM || ai.cls == VC_ZST) && c.op_dispatch_agg(am, at) && (cmp || t.op_method().len() != 0) {
            return self.agg_op(c, b, rv, am, at, aref, ti, VNONE);
        }
        let mut bm = b.module;
        let mut bt = TYPE_NONE;
        let mut x = self.bin_operand(c, b, rv.a, &mut am, &mut at);
        let mut y = self.bin_operand(c, b, rv.b, &mut bm, &mut bt);
        if x == VNONE || y == VNONE {
            return self.fail_v("binary-operand");
        }
        let tx = self.vty(x);
        if is_vec(tx) {
            return self.vec_binary(c, b, rv, x, y, ti, Lower::signed(c, am, at));
        }
        let ya = *Lower::ast(c, am).type_at(at);
        if ya.kind == TypeKind::TYPE_POINTER && (t == tt::TokenType::Plus || t == tt::TokenType::Minus) {
            return self.ptr_arith(c, am, ya, t, x, y, bm, bt, ti);
        }
        let sa = Lower::signed(c, am, at);
        let sb = Lower::signed(c, bm, bt);
        if cmp {
            if irc::generic_cmp(&rv) && is_float(self.vty(x)) && self.vty(x) == self.vty(y) {
                let kx = self.total_key(x);
                let ky = self.total_key(y);
                return self.compare(t, kx, ky, false, false);
            }
            return self.compare(t, x, y, sa, sb);
        }
        let shift = t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift;
        if shift {
            return self.shift(c, b, rv, t, x, y, sa, sb);
        }
        let ct = ti.mty;
        if is_float(ct) {
            x = self.convert(x, self.vty(x), ct, sa, sa, false);
            y = self.convert(y, self.vty(y), ct, sb, sb, false);
            if t == tt::TokenType::Percent {
                let tys: []u32 = [ct as u32, ct as u32];
                let args: []Value = [x, y];
                return self.call_sym(ast::pick(ct == T_F32, "fmodf", "fmod"), args, tys, ct);
            }
            let op = switch t {
                Plus => O_FADD,
                Minus => O_FSUB,
                Star => O_FMUL,
                Slash => O_FDIV,
                _ => 0u8,
            };
            if op == 0 {
                return self.fail_v("float-operator");
            }
            if (x & (VPARAM | VFLAG)) == 0 && (y & (VPARAM | VFLAG)) == 0 && self.b.insts[x as usize].op == O_FCONST && self.b.insts[y as usize].op == O_FCONST {
                let xi = self.b.insts[x as usize];
                let yi = self.b.insts[y as usize];
                return self.fconst(
                    ct,
                    le::float_op(op, ct, xi.b as u64 << 32 | xi.a as u64, yi.b as u64 << 32 | yi.a as u64),
                );
            }
            return self.arith(op, x, y);
        }
        x = self.int_to(x, ct, sa);
        y = self.int_to(y, ct, sb);
        let rb = Lower::builtin(c, b.module, rv.target);
        let signed = ast::pick(rb != BuiltinType::BT_VOID, Lower::signed(c, b.module, rv.target), sa);
        let checked = rb != BuiltinType::BT_VOID && rb != BuiltinType::BT_BOOL && rb != BuiltinType::BT_CHAR;
        let proved = rv.item.module == irc::CHECK_PROVER;
        if t == tt::TokenType::Plus || t == tt::TokenType::Minus || t == tt::TokenType::Star {
            let op = ast::pick(t == tt::TokenType::Plus, O_ADD, ast::pick(t == tt::TokenType::Minus, O_SUB, O_MUL));
            let aflags = ast::pick((rv.pflags & irc::RVF_NUW) != 0, ARITH_NUW, 0u16) | ast::pick(
                (rv.pflags & irc::RVF_NSW) != 0,
                ARITH_NSW,
                0u16,
            );
            let no_ovf = proved || signed && (aflags & ARITH_NSW) != 0 || !signed && (aflags & ARITH_NUW) != 0;
            if checked && !self.wrap && !no_ovf {
                let oo = ast::pick(
                    t == tt::TokenType::Plus,
                    O_ADDO,
                    ast::pick(t == tt::TokenType::Minus, O_SUBO, O_MULO),
                );
                let o = self.inst(oo, ct, ast::pick(signed, OV_SIGNED, 0), x, y, VNONE);
                self.check(VFLAG | o, irc::lane_trap_msg(irc::RV_BINARY, t as u8, false));
                return o;
            }
            return self.inst(op, ct, aflags, x, y, VNONE);
        }
        if t == tt::TokenType::Slash || t == tt::TokenType::Percent {
            let div = t == tt::TokenType::Slash;
            let mut cv: i64 = 0;
            let known = proved || self.const_int(c, b, rv.b, &mut cv) && cv != 0 && !(signed && cv == -1);
            if !known && checked {
                let z = self.zero(ct);
                let f = self.icmp(C_EQ, y, z);
                self.check(f, irc::lane_trap_msg(irc::RV_BINARY, t as u8, false));
                if signed {
                    let bits = type_bits(ct, self.pkg.ptr_bytes);
                    let mn = self.iconst(ct, 1u64 << (bits - 1) as u64);
                    let m1 = self.iconst(ct, 0xFFFFFFFFFFFFFFFF);
                    let fx = self.icmp(C_EQ, x, mn);
                    let fy = self.icmp(C_EQ, y, m1);
                    let f2 = self.arith(O_AND, fx, fy);
                    self.check(f2, irc::lane_trap_msg(irc::RV_BINARY, t as u8, true));
                }
            }
            let op = if div {
                ast::pick(signed, O_SDIV, O_UDIV)
            } else {
                ast::pick(signed, O_SREM, O_UREM)
            };
            let df = ast::pick(div && (rv.pflags & irc::RVF_EXACT) != 0, DIV_EXACT, 0u16);
            return self.inst(op, ct, df, x, y, VNONE);
        }
        let op = switch t {
            Ampersand => O_AND,
            AmpersandAmpersand => O_AND,
            Pipe => O_OR,
            PipePipe => O_OR,
            Caret => O_XOR,
            _ => 0u8,
        };
        if op == 0 {
            return self.fail_v("operator");
        }
        return self.arith(op, x, y);
    }

    pub(module) const fn const_int(self: &Self, c: &cbe::CEmit, b: &irc::CoreBody, opid: u32, out: &mut i64) bool {
        let op = b.operand(opid);
        if op.kind != irc::OP_CONST {
            return false;
        }
        let k = b.constant(op.data);
        return k.kind == irc::CK_INT && k.int_value(Lower::const_src(c, b, &k), out);
    }

    fn total_key(self: &mut Self, v: Value) Value {
        let wide = self.vty(v) == T_F64;
        let it = ast::pick(wide, T_I64, T_I32);
        let w: u64 = ast::pick(wide, 64u64, 32u64);
        let u = self.inst(O_BITCAST, it, 0, v, VNONE, VNONE);
        let sh = self.iconst(it, w - 1);
        let neg = self.arith(O_ASHR, u, sh);
        let top = self.iconst(it, 1u64 << w - 1);
        let m = self.arith(O_OR, neg, top);
        return self.arith(O_XOR, u, m);
    }

    fn compare(self: &mut Self, t: tt::TokenType, x0: Value, y0: Value, sa: bool, sb: bool) Value {
        let mut x = x0;
        let mut y = y0;
        let tx = self.vty(x);
        let ty = self.vty(y);
        if is_float(tx) || is_float(ty) {
            let ft = ast::pick(tx == T_F64 || ty == T_F64, T_F64, T_F32);
            x = self.convert(x, tx, ft, sa, sa, false);
            y = self.convert(y, ty, ft, sb, sb, false);
            let cond = switch t {
                EqualEqual => C_OEQ,
                BangEqual => C_UNE,
                LessThan => C_OLT,
                LessThanEqual => C_OLE,
                GreaterThan => C_OGT,
                _ => C_OGE,
            };
            return self.inst(O_FCMP, T_I8, cond, x, y, VNONE);
        }
        let mut signed = sa && sb;
        if tx == T_PTR || ty == T_PTR {
            x = self.int_to(x, T_PTR, false);
            y = self.int_to(y, T_PTR, false);
            signed = false;
        } else if tx != ty {
            let pb = self.pkg.ptr_bytes;
            let wide = ast::pick(type_bits(tx, pb) >= type_bits(ty, pb), tx, ty);
            signed = ast::pick(type_bits(tx, pb) == type_bits(ty, pb), sa && sb, ast::pick(wide == tx, sa, sb));
            x = self.int_to(x, wide, sa);
            y = self.int_to(y, wide, sb);
        }
        let cond = switch t {
            EqualEqual => C_EQ,
            BangEqual => C_NE,
            LessThan => ast::pick(signed, C_SLT, C_ULT),
            LessThanEqual => ast::pick(signed, C_SLE, C_ULE),
            GreaterThan => ast::pick(signed, C_SGT, C_UGT),
            _ => ast::pick(signed, C_SGE, C_UGE),
        };
        return self.icmp(cond, x, y);
    }

    fn shift(
        self: &mut Self,
        c: &cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        t: tt::TokenType,
        x: Value,
        y0: Value,
        sa: bool,
        sb: bool,
    ) Value {
        let tx = self.vty(x);
        let bits = type_bits(tx, self.pkg.ptr_bytes);
        let mut cv: i64 = 0;
        let known = rv.item.module == irc::CHECK_PROVER || self.const_int(c, b, rv.b, &mut cv) && cv >= 0 && cv < bits as i64;
        if !known {
            let c64 = self.int_to(y0, T_I64, sb);
            let lim = self.iconst(T_I64, bits);
            let f = self.icmp(C_UGE, c64, lim);
            self.check(
                f,
                ast::pick(
                    t == tt::TokenType::LeftShift,
                    "attempt to shift left with overflow",
                    "attempt to shift right with overflow",
                ),
            );
        }
        let y = self.int_to(y0, tx, false);
        if t == tt::TokenType::LeftShift {
            return self.arith(O_SHL, x, y);
        }
        return self.arith(ast::pick(sa, O_ASHR, O_LSHR), x, y);
    }

    fn ptr_arith(
        self: &mut Self,
        c: &mut cbe::CEmit,
        am: ModuleId,
        ya: Ty,
        t: tt::TokenType,
        x: Value,
        y: Value,
        bm: ModuleId,
        bt: TypeId,
        ti: TyI,
    ) Value {
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, am, ya.as_data.elem, &mut ei) {
            return VNONE;
        }
        let yb = *Lower::ast(c, bm).type_at(bt);
        if yb.kind == TypeKind::TYPE_POINTER {
            if ei.size == 0 {
                let none: []Value = [];
                let nt: []u32 = [];
                let _ = self.call_sym("__sc_zst_ptrdiff", none, nt, T_NONE);
                return self.iconst(ti.mty, 0);
            }
            let pi = self.ptr_int();
            let xi = self.inst(O_PTRTOINT, pi, 0, x, VNONE, VNONE);
            let yi = self.inst(O_PTRTOINT, pi, 0, y, VNONE, VNONE);
            let d = self.arith(O_SUB, xi, yi);
            let sz = self.iconst(pi, ei.size);
            let q = self.arith(O_SDIV, d, sz);
            return self.int_to(q, ti.mty, true);
        }
        if ei.size == 0 {
            return x;
        }
        let mut ix = self.int_to(y, self.ptr_int(), Lower::signed(c, bm, bt));
        if t == tt::TokenType::Minus {
            let z = self.zero(self.ptr_int());
            ix = self.arith(O_SUB, z, ix);
        }
        return self.ptradd(x, ix, ei.size, 0);
    }

    fn agg_op(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        am: ModuleId,
        at: TypeId,
        _aref: bool,
        ti: TyI,
        dst: Value,
    ) Value {
        let t = rv.c as tt::TokenType;
        let eq = t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual;
        let ord = !eq && (t == tt::TokenType::LessThan || t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThan || t == tt::TokenType::GreaterThanEqual);
        let mn = if eq {
            "eq"
        } else if ord {
            "cmp"
        } else {
            t.op_method()
        };
        let mut s = String::new();
        if !c.agg_op_sym(am, at, mn, &mut s) {
            return self.fail_v("agg-op-sym");
        }
        let mut args = [VNONE, VNONE];
        let mut tys = [T_PTR as u32, T_PTR as u32];
        for k in 0..2 {
            let opid = ast::pick(k == 0, rv.a, rv.b);
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let y = Lower::resolved(c, b.module, Lower::op_ty(b, opid), &mut rm, &mut rt);
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, rm, rt, &mut oi) {
                return VNONE;
            }
            let isref = y.kind == TypeKind::TYPE_REFERENCE;
            let agg = y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE;
            let v = if isref && (k == 0 || eq || ord || agg) {
                self.operand(c, b, opid)
            } else if k == 0 || eq || ord || agg {
                self.operand_addr(c, b, opid, oi)
            } else if isref {
                let p = self.operand(c, b, opid);
                let mut ei = TyI { cls: 0 };
                if !self.ty(c, rm, y.as_data.elem, &mut ei) {
                    return VNONE;
                }
                self.load(ei.mty, p, 0, false)
            } else {
                self.operand(c, b, opid)
            };
            if v == VNONE {
                return self.fail_v("agg-op-operand");
            }
            args[k] = v;
            tys[k] = self.vty(v);
        }
        if eq {
            let r = self.call_sym(&s, args, tys, T_I8 as u32 | SIG_BOOL);
            if t == tt::TokenType::EqualEqual {
                return r;
            }
            let one = self.iconst(T_I8, 1);
            return self.arith(O_XOR, r, one);
        }
        if ord {
            let r = self.call_sym(&s, args, tys, T_I32);
            let z = self.zero(T_I32);
            return self.compare(t, r, z, true, true);
        }
        if ti.cls == VC_SCALAR {
            return self.call_sym(&s, args, tys, ret_code(c, b.module, rv.target, ti.mty));
        }
        let lt = self.layout_of(c, b.module, rv.target, ti);
        let all: []Value = [args[0], args[1], dst];
        let atys: []u32 = [tys[0], tys[1], T_PTR as u32];
        let sg = self.b.signature(atys[0..2], 2, false, AGG | lt);
        let ap = self.b.pool_list(all);
        let k = self.sym(&s, SK_FUNC);
        let _ = self.inst(O_CALL, T_NONE, 3, k, sg, ap);
        return dst;
    }

    fn vec_binary(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        x: Value,
        y: Value,
        ti: TyI,
        signed: bool,
    ) Value {
        let t = rv.c as tt::TokenType;
        let vt = self.vty(x);
        let flt = is_float(lane_type(vt));
        let sg = ast::pick(signed, VOP_SIGNED, 0);
        let mt = mask_int(lanes(vt));
        if t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual {
            let m = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16 | sg, mt, [x, y], VNONE);
            let all = self.iconst(mt, ~0u64 >> (64 - lanes(vt)) as u64);
            return self.icmp(ast::pick(t == tt::TokenType::EqualEqual, C_EQ, C_NE), m, all);
        }
        if t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift {
            let bits = type_bits(lane_type(vt), 8);
            let proved = rv.item.module == irc::CHECK_PROVER;
            if !is_vec(self.vty(y)) {
                if !proved {
                    let c64 = self.int_to(y, T_I64, false);
                    let lim = self.iconst(T_I64, bits);
                    let f = self.icmp(C_UGE, c64, lim);
                    self.check(
                        f,
                        ast::pick(
                            t == tt::TokenType::LeftShift,
                            "lane 0: attempt to shift left with overflow",
                            "lane 0: attempt to shift right with overflow",
                        ),
                    );
                }
                let cnt = self.int_to(y, lane_type(vt), false);
                return self.vop(
                    ast::pick(t == tt::TokenType::LeftShift, irc::OP_SHL_SCALAR, irc::OP_SHR_SCALAR) as u16 | sg,
                    vt,
                    [x, cnt],
                    VNONE,
                );
            }
            if !proved {
                let lim = self.splat(vt, bits);
                let m = self.vop((irc::OP_SIMD + irc::SIMD_CMP_GE as u32) as u16, mt, [y, lim], VNONE);
                self.lane_check(
                    m,
                    ast::pick(
                        t == tt::TokenType::LeftShift,
                        "attempt to shift left with overflow",
                        "attempt to shift right with overflow",
                    ),
                );
            }
            return self.arith(ast::pick(t == tt::TokenType::LeftShift, O_SHL, ast::pick(signed, O_ASHR, O_LSHR)), x, y);
        }
        if flt {
            let op = switch t {
                Plus => O_FADD,
                Minus => O_FSUB,
                Star => O_FMUL,
                Slash => O_FDIV,
                _ => 0u8,
            };
            if op != 0 {
                return self.arith(op, x, y);
            }
            if t == tt::TokenType::Percent {
                return self.vop(irc::OP_REM as u16, vt, [x, y], VNONE);
            }
            return self.fail_v("vector-float-operator");
        }
        if t == tt::TokenType::Plus || t == tt::TokenType::Minus || t == tt::TokenType::Star {
            let aflags = ast::pick((rv.pflags & irc::RVF_NUW) != 0, ARITH_NUW, 0u16) | ast::pick(
                (rv.pflags & irc::RVF_NSW) != 0,
                ARITH_NSW,
                0u16,
            );
            let safe = (aflags & ast::pick(signed, ARITH_NSW, ARITH_NUW)) != 0;
            if !self.wrap && !safe {
                let code = ast::pick(
                    t == tt::TokenType::Plus,
                    irc::SIMD_OVF_ADD,
                    ast::pick(t == tt::TokenType::Minus, irc::SIMD_OVF_SUB, irc::SIMD_OVF_MUL),
                );
                let m = self.vop((irc::OP_SIMD + code as u32) as u16 | sg, mt, [x, y], VNONE);
                self.lane_check(m, irc::lane_trap_msg(irc::RV_BINARY, t as u8, false));
            }
            return self.inst(
                ast::pick(t == tt::TokenType::Plus, O_ADD, ast::pick(t == tt::TokenType::Minus, O_SUB, O_MUL)),
                vt,
                aflags,
                x,
                y,
                VNONE,
            );
        }
        if t == tt::TokenType::Slash || t == tt::TokenType::Percent {
            let div = t == tt::TokenType::Slash;
            if rv.item.module != irc::CHECK_PROVER {
                let z = self.zero(vt);
                let m = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16, mt, [y, z], VNONE);
                let zmsg = irc::lane_trap_msg(irc::RV_BINARY, t as u8, false);
                if signed {
                    let bits = type_bits(lane_type(vt), 8);
                    let mn = self.splat(vt, 1u64 << (bits - 1) as u64);
                    let m1 = self.splat(vt, 0xFFFFFFFFFFFFFFFF);
                    let fx = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16, mt, [x, mn], VNONE);
                    let fy = self.vop((irc::OP_SIMD + irc::SIMD_CMP_EQ as u32) as u16, mt, [y, m1], VNONE);
                    let f = self.arith(O_AND, fx, fy);
                    self.lane_checks(m, zmsg, f, irc::lane_trap_msg(irc::RV_BINARY, t as u8, true));
                } else {
                    self.lane_check(m, zmsg);
                }
            }
            let op = if div {
                ast::pick(signed, O_SDIV, O_UDIV)
            } else {
                ast::pick(signed, O_SREM, O_UREM)
            };
            let df = ast::pick(div && (rv.pflags & irc::RVF_EXACT) != 0, DIV_EXACT, 0u16);
            return self.inst(op, vt, df, x, y, VNONE);
        }
        let op = switch t {
            Ampersand => O_AND,
            Pipe => O_OR,
            Caret => O_XOR,
            _ => 0u8,
        };
        if op == 0 {
            return self.fail_v("vector-operator");
        }
        let _ = ti;
        let _ = c;
        let _ = b;
        return self.arith(op, x, y);
    }

    fn splat(self: &mut Self, vt: u8, v: u64) Value {
        let lb = type_bits(lane_type(vt), 8);
        let n = lanes(vt);
        let nw = (n * lb + 63) / 64;
        let w = self.b.words.len() as u32;
        self.b.words.resize_default(self.b.words.len() + nw as usize);
        let mut lv = v;
        if lb < 64 {
            lv &= (1u64 << lb as u64) - 1;
        }
        for k in 0..n {
            let bit = (k * lb) as u64;
            let at = (w as u64 + bit / 64) as usize;
            self.b.words[at] = self.b.words[at] | lv << bit % 64;
        }
        return self.inst(O_WCONST, vt, 0, w, nw, VNONE);
    }
}

extend Lower {
    pub(module) fn zero_here(self: &mut Self, t: u8) Value {
        if is_vec(t) {
            return self.splat(t, 0);
        }
        if is_float(t) {
            return self.fconst(t, 0);
        }
        return self.iconst(t, 0);
    }

    pub(module) fn len(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32, ti: TyI) Value {
        let mut ti_lv: u64 = 0;
        if self.ti_len_place(b, pid, &mut ti_lv) {
            return self.iconst(ti.mty, ti_lv);
        }
        let pl = b.place(pid);
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, pl.ty, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD {
            let n = c.mg.arr_len(rm, &y);
            if n < 0 {
                return self.fail_v("len-array");
            }
            return self.iconst(ti.mty, n as u64);
        }
        let nm = Lower::agg_name(c, rm, rt);
        let mut f = FIELD_NONE;
        if nm == "Array" {
            if !self.named_field(c, rm, rt, "data", &mut f) {
                return self.fail_v("len-array-field");
            }
            let mut fm = f.m;
            let mut ft = TYPE_NONE;
            let fy = Lower::resolved(c, f.m, f.t, &mut fm, &mut ft);
            return self.iconst(ti.mty, c.mg.arr_len(fm, &fy) as u64);
        }
        if nm != "Slice" && nm != "SliceMut" && nm != "Vector" && nm != "String" && nm != "str" {
            return self.fail_v("len");
        }
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) || p.kind != PR_MEM {
            return self.fail_v("len-place");
        }
        if !self.named_field(c, rm, rt, "len", &mut f) {
            return self.fail_v("len-field");
        }
        return self.load(ti.mty, p.addr, f.off, p.packed);
    }

    fn discriminant(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32, ti: TyI) Value {
        let pl = b.place(pid);
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) {
            return VNONE;
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let mut y = Lower::resolved(c, b.module, pl.ty, &mut rm, &mut rt);
        let mut v = VNONE;
        let mut addr = p.addr;
        let mut val = p.kind != PR_MEM;
        let mut in_u = p.in_union;
        if val {
            v = self.read(c, p);
        }
        for _ in 0..4 {
            if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
                break;
            }
            addr = if val {
                v
            } else {
                self.load_tagged(T_PTR, addr, 0, false, self.tag_of(T_PTR, in_u))
            };
            val = false;
            in_u = false;
            y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
        }
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, rm, rt, &mut ei) {
            return VNONE;
        }
        if ei.cls == VC_SCALAR {
            let x = if val {
                v
            } else {
                self.load_bounded(
                    ei.mty,
                    addr,
                    0,
                    false,
                    self.tag_of_type(c, ei.mty, rm, rt, in_u),
                    self.enum_bound(c, rm, rt),
                )
            };
            return self.int_to(x, ti.mty, Lower::signed(c, rm, rt));
        }
        let mut el = EnumL { ok: false };
        if val || !self.enum_of(c, rm, rt, &mut el) {
            return self.fail_v("discriminant");
        }
        if el.niche.kind != lay::NK_NONE {
            let mut ds: i64 = 0;
            let mut dn: i64 = 0;
            if !self.variant_value(c, el.vm, el.some, &mut ds) || !self.variant_value(c, el.vm, el.none, &mut dn) {
                return VNONE;
            }
            let set = self.niche_some(el.niche, addr);
            let vs = self.iconst(ti.mty, ds as u64);
            let vn = self.iconst(ti.mty, dn as u64);
            return self.inst(O_SELECT, ti.mty, 0, set, vs, vn);
        }
        let tag = self.load_bounded(
            el.tag,
            addr,
            0,
            false,
            self.tag_of_type(c, el.tag, rm, rt, in_u),
            self.enum_bound(c, rm, rt),
        );
        return self.int_to(tag, ti.mty, el.tag != T_I8);
    }

    // Lowers Core IR compiler intrinsics (layout queries, reflection metadata, volatile/nontemporal
    // memory ops, bit/math ops, and coroutine preemption tick accounting) into LIR instructions.
    // Preserves `Zeroed` safety by panicking when zero-initializing a type containing `Box<T>`.
    fn intrinsic(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI) Value {
        let k = rv.c;
        if k == irc::IN_SIZEOF || k == irc::IN_ALIGNOF {
            let mut x = TyI { cls: 0 };
            if !self.ty(c, b.module, rv.b, &mut x) {
                return VNONE;
            }
            let v = if k == irc::IN_SIZEOF {
                x.size
            } else {
                ast::pick(x.align == 0, 1u32, x.align)
            };
            return self.iconst(ti.mty, v);
        }
        if k == irc::IN_TYPE_INFO {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            let a = self.type_info(c, rm, rt);
            if a == VNONE {
                return VNONE;
            }
            return self.load(ti.mty, a, 0, false);
        }
        if k == irc::IN_TYPE_ID {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            if !c.mg.ground(b.module, rv.b, b.module, &mut rt) {
                let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            }
            let tid = rnd::canon_type_id(Lower::p(c), rm, rt);
            return self.iconst(ti.mty, tid);
        }
        if k == irc::IN_SIMD_NATIVE_LANES {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let ry = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            let bt = if ry.kind == TypeKind::TYPE_BUILTIN {
                ry.builtin()
            } else {
                BuiltinType::BT_U32
            };
            let nl = cf::native_lanes(c.fs, Lower::p(c).simd_width, cf::simd_elem_bytes(bt, self.pkg.ptr_bytes));
            return self.iconst(ti.mty, nl);
        }
        if k == irc::IN_CUSTOM_ATTR || k == irc::IN_CUSTOM_ATTRS || k == irc::IN_ANNOTATED || k == irc::IN_ANNOTATED_FNS {
            let mode: u8 = if k == irc::IN_CUSTOM_ATTR {
                0
            } else if k == irc::IN_CUSTOM_ATTRS {
                1
            } else if k == irc::IN_ANNOTATED {
                2
            } else {
                3
            };
            let a = self.custom_attr(c, b.module, rv.item, rv.b, rv.target, mode);
            if a == VNONE {
                return VNONE;
            }
            return self.load(ti.mty, a, 0, false);
        }
        if k == irc::IN_DANGLING {
            return self.sentinel(c, b.module, rv.b);
        }
        if k == irc::IN_ZEROED {
            if c.mg.holds_box(b.module, rv.target, 0) {
                self.panic_now(cbe::ZEROED_BOX_MSG);
            }
            return self.zero_here(ti.mty);
        }
        if k == irc::IN_VOLATILE_LOAD || k == irc::IN_NT_LOAD || k == irc::IN_SIMD_LOAD_NT {
            let a = self.operand(c, b, b.oper_arg(rv.a as usize));
            if a == VNONE {
                return VNONE;
            }
            let al = log2(type_align(ti.mty, self.pkg.ptr_bytes)) as u16;
            let fl = ast::pick(k == irc::IN_VOLATILE_LOAD, MEM_VOLATILE, MEM_NONTEMPORAL);
            return self.inst(O_LOAD, ti.mty, al | fl, a, VNONE, 0);
        }
        if k == irc::IN_DECLASSIFY {
            let x = self.operand(c, b, b.oper_arg(rv.a as usize));
            if x == VNONE {
                return VNONE;
            }
            if (x & (VPARAM | VFLAG)) == 0 && x as usize + 1 == self.b.insts.len() && self.b.insts[x as usize].op == O_SECRET {
                self.b.insts[x as usize].op = O_PUBLIC;
                return x;
            }
            return self.inst(O_PUBLIC, ti.mty, 0, x, VNONE, VNONE);
        }
        if k == irc::IN_VA_ARG {
            let ap = self.place_addr_op(c, b, b.oper_arg(rv.a as usize));
            if ap == VNONE {
                return VNONE;
            }
            let mt = ti.mty;
            if mt == T_F32 {
                let d = self.inst(O_VAARG, T_F64, 0, ap, VNONE, VNONE);
                return self.inst(O_FPTRUNC, T_F32, 0, d, VNONE, VNONE);
            }
            if mt == T_I8 || mt == T_I16 {
                let d = self.inst(O_VAARG, T_I32, 0, ap, VNONE, VNONE);
                return self.inst(O_TRUNC, mt, 0, d, VNONE, VNONE);
            }
            return self.inst(O_VAARG, mt, 0, ap, VNONE, VNONE);
        }
        if k == irc::IN_DYN_TID || k == irc::IN_DYN_DATA {
            let opid = b.oper_arg(rv.a as usize);
            let fat = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * self.pkg.ptr_bytes, align: self.pkg.ptr_bytes };
            let fa = self.operand_addr(c, b, opid, fat);
            if fa == VNONE {
                return VNONE;
            }
            if k == irc::IN_DYN_DATA {
                return self.load(T_PTR, fa, 0, false);
            }
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let y = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
            if y.kind != TypeKind::TYPE_REFERENCE {
                return self.fail_v("dyn-tid");
            }
            let mut sp = String::new();
            if !c.mg.type_m(rm, y.as_data.elem, &mut sp) {
                return self.fail_v("dyn-tid");
            }
            let vt = self.load(T_PTR, fa, self.pkg.ptr_bytes, false);
            let tid = self.load(T_PTR, vt, self.pkg.ptr_bytes, false);
            let lit = self.cstr(&sp);
            let args: []Value = [tid, lit];
            let tys: []u32 = [T_PTR as u32, T_PTR as u32];
            let r = self.call_sym("strcmp", args, tys, T_I32);
            let z = self.zero(T_I32);
            return self.icmp(C_EQ, r, z);
        }
        let n = check_args(k);
        let mut v = [VNONE, VNONE, VNONE];
        let sg = k == irc::IN_CHUNK && Lower::signed(c, b.module, rv.target);
        for i in 0..n {
            let x = self.operand(c, b, b.oper_arg((rv.a + i) as usize));
            if x == VNONE {
                return self.fail_v("intrinsic-operand");
            }
            v[i as usize] = if k == irc::IN_LIKELY || k == irc::IN_UNLIKELY {
                x
            } else {
                self.int_to(x, self.ptr_int(), sg)
            };
        }
        if k == irc::IN_BOUNDS {
            let f = self.icmp(C_UGE, v[0], v[1]);
            if rv.item.node == irc::CHECK_LANES {
                let tys: [u32; 2] = [T_I64 as u32, T_I64 as u32];
                let args: [Value; 2] = [self.int_to(v[0], T_I64, false), self.int_to(v[1], T_I64, false)];
                self.trap_call(f, "__sc_index_bounds", args[0..2], tys[0..2]);
            } else {
                self.check(f, "index out of bounds");
            }
            return self.int_to(v[0], ti.mty, false);
        }
        if k == irc::IN_BOUNDS_PROVEN || k == irc::IN_BOUNDS_GROUP_PROVEN {
            return self.int_to(v[0], ti.mty, false);
        }
        if k == irc::IN_GROUP_FITS {
            let f1 = self.icmp(C_ULE, v[0], v[1]);
            let room = self.arith(O_SUB, v[1], v[0]);
            let f2 = self.icmp(C_ULE, v[2], room);
            return self.arith(O_AND, f1, f2);
        }
        if k == irc::IN_BOUNDS_GROUP {
            let f1 = self.icmp(C_UGT, v[0], v[1]);
            if rv.item.node == irc::CHECK_VEC {
                let tys: [u32; 3] = [T_I64 as u32, T_I64 as u32, T_I64 as u32];
                let args: [Value; 3] = [
                    self.int_to(v[2], T_I64, false),
                    self.int_to(v[0], T_I64, false),
                    self.int_to(v[1], T_I64, false),
                ];
                let pb = self.cold_block();
                let b2 = self.block();
                self.br(f1, pb, b2);
                self.b.begin(pb);
                let _ = self.call_sym("__sc_vec_bounds", args[0..3], tys[0..3], T_NONE);
                let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
                self.b.begin(b2);
                let room = self.arith(O_SUB, v[1], v[0]);
                let f2 = self.icmp(C_UGT, v[2], room);
                let next = self.block();
                self.br(f2, pb, next);
                self.b.begin(next);
            } else {
                self.check(f1, "index out of bounds");
                let room = self.arith(O_SUB, v[1], v[0]);
                let f2 = self.icmp(C_UGT, v[2], room);
                self.check(f2, "index out of bounds");
            }
            return self.int_to(v[0], ti.mty, false);
        }
        if k == irc::IN_RANGE_BOUNDS {
            let f1 = self.icmp(C_UGT, v[0], v[1]);
            self.check(f1, "range out of bounds");
            let f2 = self.icmp(C_UGT, v[1], v[2]);
            self.check(f2, "range out of bounds");
            return self.int_to(v[1], ti.mty, false);
        }
        if k == irc::IN_RANGE_BOUNDS_PROVEN {
            return self.int_to(v[1], ti.mty, false);
        }
        if k == irc::IN_LIKELY || k == irc::IN_UNLIKELY {
            let is_likely = k == irc::IN_LIKELY;
            self.hints.push(v[0] as u64 << 1 | is_likely as u64);
            if self.branch_hints && !self.bh_skip {
                self.record_branch_hint(c, v[0], is_likely);
            }
            return v[0];
        }
        if k == irc::IN_RETURN_ADDRESS {
            if tgt::isa(Lower::p(c).arch).return_address {
                return self.inst(O_RETADDR, T_PTR, 0, VNONE, VNONE, VNONE);
            }
            return self.iconst(T_PTR, 0);
        }
        if k == irc::IN_CHUNK {
            if self.spc == NONE {
                return self.int_to(v[1], ti.mty, false);
            }
            let i = self.int_to(v[0], T_I64, sg);
            let e = self.int_to(v[1], T_I64, sg);
            let d = self.arith(O_SUB, e, i);
            let cnt = self.read_var(self.spc, self.cur);
            let one32 = self.iconst(T_I32, 1);
            let sh = self.iconst(T_I32, TICK_SHIFT);
            let low = self.arith(O_LSHR, self.arith(O_SUB, cnt, self.iconst(T_I32, TICK_STEP)), sh);
            let bud = self.arith(O_ADD, low, one32);
            let b64 = self.int_to(bud, T_I64, true);
            let over = self.icmp(C_UGT, d, b64);
            let nn = self.inst(O_SELECT, T_I64, 0, over, b64, d);
            let one = self.iconst(T_I64, 1);
            let used = self.arith(O_SUB, nn, one);
            let u32v = self.int_to(used, T_I32, false);
            let left = self.arith(O_SUB, cnt, self.arith(O_SHL, u32v, sh));
            self.write_var(self.spc, left);
            let r = self.arith(O_ADD, i, nn);
            return self.int_to(r, ti.mty, false);
        }
        return self.fail_v("intrinsic");
    }

    fn place_addr_op(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32) Value {
        let op = b.operand(opid);
        if op.kind == irc::OP_CONST {
            return self.fail_v("place-operand");
        }
        return self.place_addr(c, b, op.data);
    }

    pub(module) fn cstr(self: &mut Self, s: str) Value {
        let mut bytes = String::from_str(s);
        let sy = self.rodata(&mut bytes);
        let k = self.sym_of(sy);
        return self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
    }

    fn vaddr(self: &mut Self, view: Value, start: Value, vt: u8, raw: bool) Value {
        if raw {
            return view;
        }
        let p = self.load(T_PTR, view, 0, false);
        return self.ptradd(p, start, type_bytes(lane_type(vt), self.pkg.ptr_bytes), 0);
    }

    // Lowers Core IR SIMD rvalues into native LIR vector ops, inline reductions, or split runtime
    // helper calls according to target CPU features and `RVF_NSW` proof flags.
    // Encodes lane signedness and unchecked-bounds flags into the `O_VOP` aux code.
    pub(module) fn simd(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, ti: TyI, dst: Value) Value {
        let mut args = Vector::<Value>::new();
        let mut signed = false;
        let mut mem_arg = false;
        let mut last_mem = false;
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            let t = Lower::op_ty(b, opid);
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, b.module, t, &mut oi) {
                return VNONE;
            }
            if i == 0 {
                signed = Lower::signed(c, b.module, t);
            }
            mem_arg = mem_arg || oi.cls == VC_MEM;
            last_mem = oi.cls == VC_MEM;
            let v = if oi.cls == VC_MEM {
                self.operand_addr(c, b, opid, oi)
            } else {
                self.operand(c, b, opid)
            };
            if v == VNONE {
                return self.fail_v("simd-operand");
            }
            args.push(v);
        }
        if rv.b == 0 {
            signed = Lower::signed(c, b.module, rv.target);
        } else if rv.c == irc::SIMD_DOT4_ADD && rv.b == 3 {
            signed = Lower::signed(c, b.module, Lower::op_ty(b, b.oper_arg((rv.a + 1) as usize)));
        }
        let mut lanes = VNONE;
        if (rv.c == irc::SIMD_SWIZZLE || rv.c == irc::SIMD_SHUFFLE) && rv.item.node != irc::IR_NONE {
            let n = b.simd_aux[rv.item.node as usize];
            lanes = self.b.pool.len() as u32;
            self.b.pool.push(n);
            for k in 0..n {
                self.b.pool.push(irc::aux_lane(b, rv.item.node, k));
            }
        } else if rv.c == irc::SIMD_SWIZZLE || rv.c == irc::SIMD_SHUFFLE {
            return self.fail_v("simd-lanes");
        }
        let wt = if rv.c == irc::SIMD_CAST_CHANGED && rv.b > 1 {
            Lower::op_ty(b, b.oper_arg((rv.a + 1) as usize))
        } else if rv.c == irc::SIMD_DOT4_ADD && rv.b == 3 {
            Lower::op_ty(b, b.oper_arg((rv.a + 2) as usize))
        } else {
            rv.target
        };
        let dsg = wt != TYPE_NONE && Lower::signed(c, b.module, wt);
        let mut rv0 = rv;
        if rv0.c == irc::SIMD_APPROX_REDUCE_ADD {
            rv0.c = irc::SIMD_REDUCE_ADD_TREE;
        } else if rv0.c == irc::SIMD_APPROX_REDUCE_MUL {
            rv0.c = irc::SIMD_REDUCE_MUL_TREE;
        }
        if rv0.c == irc::SIMD_ABS && (rv0.pflags & irc::RVF_NSW) != 0 && is_vec(ti.mty) && !is_float(lane_type(ti.mty)) {
            rv0.c = irc::SIMD_WRAP_ABS;
        }
        if rv0.c == irc::SIMD_NARROW_CHECKED && (rv0.pflags & irc::RVF_NSW) != 0 && ti.cls == VC_SCALAR && !mem_arg && args.len() == 1 && is_vec(
            ti.mty,
        ) && is_vec(self.vty(args[0])) && type_bytes(self.vty(args[0]), 8) / type_bytes(lane_type(self.vty(args[0])), 8) == type_bytes(
            ti.mty,
            8,
        ) / type_bytes(lane_type(ti.mty), 8) {
            return self.vec_convert(args[0], self.vty(args[0]), ti.mty, signed, dsg, false);
        }
        let swz_unchk = rv0.c == irc::SIMD_SWIZZLE_ZERO && (rv0.pflags & irc::RVF_NSW) != 0;
        let code = irc::simd_op_code(rv0.c) as u16 | ast::pick(signed, VOP_SIGNED, 0) | ast::pick(dsg, VOP_DSIGNED, 0) | ast::pick(
            swz_unchk,
            VOP_UNCHECKED,
            0,
        );
        let rt = ast::pick(ti.cls == VC_SCALAR, ti.mty, T_NONE);
        if swz_unchk && ti.cls == VC_SCALAR && !mem_arg && args.len() == 2 && is_vec(ti.mty) && self.vty(args[0]) == ti.mty && (type_bytes(
            ti.mty,
            8,
        ) <= 16 && lane_type(ti.mty) == T_I8 || type_bytes(ti.mty, 8) == 32 && type_bytes(lane_type(ti.mty), 8) == 4) {
            return self.vop(code, ti.mty, args[0..2], VNONE);
        }
        if rv0.c == irc::SIMD_APPROX_TRUNC && ti.cls == VC_SCALAR && !mem_arg && args.len() == 1 && is_vec(ti.mty) && is_vec(
            self.vty(args[0]),
        ) && tgt::isa(Lower::p(c).arch).fn_features {
            return self.vec_convert(args[0], self.vty(args[0]), ti.mty, true, dsg, true);
        }
        let raw = rv.c == irc::SIMD_LOAD_RAW || rv.c == irc::SIMD_STORE_RAW;
        if (rv.c == irc::SIMD_LOAD || rv.c == irc::SIMD_LOAD_RAW) && ti.cls == VC_SCALAR && is_vec(ti.mty) {
            let st = ast::pick(raw, VNONE, args[args.len() - 1]);
            return self.load(ti.mty, self.vaddr(args[0], st, ti.mty, raw), 0, true);
        }
        if (rv.c == irc::SIMD_STORE || raw) && !last_mem {
            let v = args[args.len() - 1];
            let st = ast::pick(raw, VNONE, args[1]);
            let (a, o) = self.fold_addr(self.vaddr(args[0], st, self.vty(v), raw), 0);
            return self.inst(O_STORE, T_NONE, 0, a, v, o);
        }
        let ord = rv.c == irc::SIMD_REDUCE_ADD_ORD || rv.c == irc::SIMD_REDUCE_MUL_ORD;
        if ord && ti.cls == VC_SCALAR && !mem_arg && args.len() == 1 && (ti.mty == T_F32 || ti.mty == T_F64) && self.vty(
            args[0],
        ) != T_NONE && is_vec(self.vty(args[0])) && lane_type(self.vty(args[0])) == ti.mty {
            let lt = ti.mty;
            let add = rv.c == irc::SIMD_REDUCE_ADD_ORD;
            let bits: u64 = if add {
                1u64 << (type_bits(lt, 8) - 1) as u64
            } else if lt == T_F32 {
                0x3F800000
            } else {
                0x3FF0000000000000
            };
            let mut acc = self.fconst(lt, bits);
            for k in 0..type_bytes(self.vty(args[0]), 8) / type_bytes(lt, 8) {
                let x = self.inst(O_VEXTRACT, lt, k as u16, args[0], VNONE, VNONE);
                acc = self.inst(ast::pick(add, O_FADD, O_FMUL), lt, 0, acc, x, VNONE);
            }
            return acc;
        }
        // Dispatch target-native entry helpers and fast-path min/max/saturating/abs-diff vector ops.
        let mut ename = String::new();
        let mut chunks: u64 = 1;
        if ti.cls == VC_SCALAR && !mem_arg && c.lir_simd_entry(b, &rv0, &mut ename, &mut chunks) {
            let fl = is_vec(ti.mty) && is_float(lane_type(ti.mty));
            if (rv.c == irc::SIMD_MIN || rv.c == irc::SIMD_MAX) && fl && args.len() == 2 && !c.minmax_exact() {
                let r = self.min_num((irc::OP_SIMD + rv.c as u32) as u16, ti.mty, args[0], args[1]);
                if r != VNONE {
                    return r;
                }
            }
            if (rv.c == irc::SIMD_MIN || rv.c == irc::SIMD_MAX) && is_vec(ti.mty) && is_int(lane_type(ti.mty)) && args.len() == 2 && type_bytes(
                ti.mty,
                8,
            ) <= 32 && self.vty(args[0]) == ti.mty && self.vty(args[1]) == ti.mty {
                let lb = type_bytes(lane_type(ti.mty), 8);
                if lb <= 4 {
                    return self.vop(code, ti.mty, args[0..2], VNONE);
                }
                let cc = ast::pick(signed, C_SGT, C_UGT);
                let m = self.inst(O_VCMP, mask_type(ti.mty), cc, args[0], args[1], VNONE);
                let (t_arg, f_arg) = ast::pick(rv.c == irc::SIMD_MAX, (args[0], args[1]), (args[1], args[0]));
                return self.inst(O_VSEL, ti.mty, 0, m, t_arg, f_arg);
            }
            if (rv.c == irc::SIMD_SAT_ADD || rv.c == irc::SIMD_SAT_SUB || rv.c == irc::SIMD_ABS_DIFF) && is_vec(ti.mty) && is_int(
                lane_type(ti.mty),
            ) && args.len() == 2 && type_bytes(ti.mty, 8) >= 16 && type_bytes(ti.mty, 8) <= 32 && self.vty(args[0]) == ti.mty && self.vty(
                args[1],
            ) == ti.mty {
                let lb = type_bytes(lane_type(ti.mty), 8);
                let mask = ast::pick(rv.c == irc::SIMD_ABS_DIFF, self.pkg.vec_absd, self.pkg.vec_sat);
                if lb <= 4 && (mask & lb as u8) != 0 {
                    return self.vop(code, ti.mty, args[0..2], VNONE);
                }
            }
            let ret = ret_code(c, b.module, rv.target, ti.mty);
            if chunks > 1 {
                return self.split_entry(&ename, args[0..args.len()], chunks as u32, ti.mty);
            }
            let mut tys = Vector::<u32>::with_capacity(args.len());
            for i in 0..args.len() {
                tys.push(self.vty(args[i]));
            }
            return self.call_sym(&ename, args[0..args.len()], tys[0..tys.len()], ret);
        }
        if rv0.c >= irc::SIMD_APPROX_MIN && rv0.c <= irc::SIMD_APPROX_SWIZZLE && ti.cls == VC_SCALAR && !mem_arg {
            if (rv0.c == irc::SIMD_APPROX_MIN || rv0.c == irc::SIMD_APPROX_MAX) && args.len() == 2 && is_vec(ti.mty) {
                let cc = ast::pick(rv0.c == irc::SIMD_APPROX_MIN, C_OLT, C_OGT);
                let m = self.inst(O_VCMP, mask_type(ti.mty), cc, args[0], args[1], VNONE);
                return self.inst(O_VSEL, ti.mty, 0, m, args[0], args[1]);
            }
            if (rv0.c == irc::SIMD_APPROX_MADD || rv0.c == irc::SIMD_APPROX_MSUB) && args.len() == 3 && is_vec(ti.mty) {
                let p = self.inst(O_FMUL, ti.mty, 0, args[0], args[1], VNONE);
                let op = ast::pick(rv0.c == irc::SIMD_APPROX_MADD, O_FADD, O_FSUB);
                return self.inst(op, ti.mty, 0, p, args[2], VNONE);
            }
            if (rv0.c == irc::SIMD_APPROX_RCP || rv0.c == irc::SIMD_APPROX_RCP_NR || rv0.c == irc::SIMD_APPROX_RSQRT || rv0.c == irc::SIMD_APPROX_RSQRT_NR) && args.len() == 1 && is_vec(
                ti.mty,
            ) {
                let lt = lane_type(ti.mty);
                let one_bits: u64 = ast::pick(lt == T_F32, 0x3F800000u64, 0x3FF0000000000000u64);
                let one = self.fconst(lt, one_bits);
                let vone = self.inst(O_SPLAT, ti.mty, 0, one, VNONE, VNONE);
                let denom = if rv0.c == irc::SIMD_APPROX_RSQRT || rv0.c == irc::SIMD_APPROX_RSQRT_NR {
                    self.inst(O_FSQRT, ti.mty, 0, args[0], VNONE, VNONE)
                } else {
                    args[0]
                };
                return self.inst(O_FDIV, ti.mty, 0, vone, denom, VNONE);
            }
            if rv0.c == irc::SIMD_APPROX_TRUNC && args.len() == 1 && is_vec(ti.mty) && is_vec(self.vty(args[0])) {
                return self.vec_convert(args[0], self.vty(args[0]), ti.mty, true, dsg, false);
            }
            if (rv0.c == irc::SIMD_APPROX_REDUCE_MIN || rv0.c == irc::SIMD_APPROX_REDUCE_MAX) && args.len() == 1 && (ti.mty == T_F32 || ti.mty == T_F64) && is_vec(
                self.vty(args[0]),
            ) {
                let lt = ti.mty;
                let n = type_bytes(self.vty(args[0]), 8) / type_bytes(lt, 8);
                let mut cur = Vector::<Value>::with_capacity(n as usize);
                for k in 0..n {
                    cur.push(self.inst(O_VEXTRACT, lt, k as u16, args[0], VNONE, VNONE));
                }
                let cc = ast::pick(rv0.c == irc::SIMD_APPROX_REDUCE_MIN, C_OLT, C_OGT);
                let mut h = n / 2;
                while h > 0 {
                    for k in 0..h {
                        let a = cur[k as usize];
                        let bv = cur[(k + h) as usize];
                        let cmp = self.inst(O_FCMP, T_I8, cc, a, bv, VNONE);
                        cur[k as usize] = self.inst(O_SELECT, lt, 0, cmp, a, bv);
                    }
                    h /= 2;
                }
                return cur[0];
            }
            if rv0.c == irc::SIMD_APPROX_SWIZZLE && args.len() == 2 && is_vec(ti.mty) && self.vty(args[0]) == ti.mty {
                let raw_ok = type_bytes(ti.mty, 8) <= 16 && lane_type(ti.mty) == T_I8 || type_bytes(ti.mty, 8) == 32 && type_bytes(
                    lane_type(ti.mty),
                    8,
                ) == 4;
                let scode = (irc::OP_SIMD + irc::SIMD_SWIZZLE_ZERO as u32) as u16 | ast::pick(signed, VOP_SIGNED, 0) | ast::pick(
                    dsg,
                    VOP_DSIGNED,
                    0,
                ) | ast::pick(raw_ok, VOP_UNCHECKED, 0);
                return self.vop(scode, ti.mty, args[0..2], VNONE);
            }
        }
        if rv.c == irc::SIMD_COMPRESS_STORE && ti.cls == VC_SCALAR {
            let r = self.compress_chunks(c, args[0..args.len()], code, rt);
            if r != VNONE {
                return r;
            }
        }
        if rv.c == irc::SIMD_GATHER && ti.cls == VC_SCALAR && is_vec(rt) && args.len() == 4 {
            return self.gather_checked(args[0..4], code, rt);
        }
        if rv.c == irc::SIMD_SCATTER && rt == T_NONE && args.len() == 4 {
            return self.scatter_checked(args[0..4], code);
        }
        if ti.cls == VC_MEM {
            args.push(dst);
        }
        if rv.c == irc::SIMD_BITCAST && args.len() == 1 && is_vec(rt) && is_vec(self.vty(args[0])) && type_bytes(
            self.vty(args[0]),
            8,
        ) == type_bytes(rt, 8) {
            return self.inst(O_BITCAST, rt, 0, args[0], VNONE, VNONE);
        }
        if rv.c == irc::SIMD_SHUFFLE && args.len() == 2 && is_vec(rt) && self.vty(args[0]) == rt && self.vty(args[1]) == rt {
            let z = zip_of(&self.b.pool, lanes, type_bytes(rt, 8) / type_bytes(lane_type(rt), 8));
            if z != 0 {
                return self.inst(z, rt, 0, args[0], args[1], VNONE);
            }
        }
        return self.vop(code, rt, args[0..args.len()], lanes);
    }
}

const fn zip_of(pool: &Vector<u32>, at: u32, n: u32) u8 {
    if pool[at as usize] != n || n < 2 || n % 2 != 0 {
        return 0;
    }
    let mut lo = true;
    let mut hi = true;
    for k in 0..n / 2 {
        let x = pool[(at + 1 + 2 * k) as usize];
        let y = pool[(at + 2 + 2 * k) as usize];
        lo = lo && x == k && y == n + k;
        hi = hi && x == n / 2 + k && y == n + n / 2 + k;
    }
    return ast::pick(lo, O_VZIPLO, ast::pick(hi, O_VZIPHI, 0u8));
}

const fn check_args(k: u8) u32 {
    if k == irc::IN_LIKELY || k == irc::IN_UNLIKELY {
        return 1;
    }
    if k == irc::IN_BOUNDS || k == irc::IN_BOUNDS_PROVEN || k == irc::IN_CHUNK {
        return 2;
    }
    return ast::pick(irc::is_check(k) || k == irc::IN_GROUP_FITS, 3, 0);
}

extend Lower {
    pub(module) fn rvalue_into(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rid: u32,
        dst: Value,
        ti: TyI,
        place_ty: TypeId,
    ) bool {
        let rv = b.rvalue(rid);
        if rv.kind == irc::RV_USE {
            if rv.target != TYPE_NONE && self.arr_view(c, b, rv.a, rv.target, dst) {
                return true;
            }
            if self.err.len() != 0 {
                return false;
            }
            return self.operand_into(c, b, rv.a, dst, ti);
        }
        if rv.kind == irc::RV_AGGREGATE {
            return self.aggregate(c, b, rv, dst, ti, place_ty);
        }
        if rv.kind == irc::RV_REPEAT {
            return self.repeat(c, b, rv, dst, place_ty);
        }
        if rv.kind == irc::RV_SLICE {
            return self.slice(c, b, rv, dst, place_ty);
        }
        if rv.kind == irc::RV_CLOSURE {
            return self.closure_env(c, b, rv, dst);
        }
        if rv.kind == irc::RV_DYN {
            return self.dyn_value(c, b, rv, dst);
        }
        if rv.kind == irc::RV_CAST && rv.b == irc::CAST_COERCE_FROM {
            return self.coerce(c, b, rv, dst, ti) != VNONE || self.err.len() == 0;
        }
        if rv.kind == irc::RV_CAST && rv.b != irc::CAST_SIMD_ARRAY {
            return self.operand_into(c, b, rv.a, dst, ti);
        }
        if rv.kind == irc::RV_CAST && rv.b == irc::CAST_SIMD_ARRAY {
            let v = self.operand(c, b, rv.a);
            if v == VNONE {
                return self.fail("simd-array");
            }
            let _ = self.inst(O_STORE, T_NONE, log2(ti.align) as u16, dst, v, 0);
            return true;
        }
        if rv.kind == irc::RV_BINARY {
            let mut am = b.module;
            let mut at = TYPE_NONE;
            let ay = Lower::resolved(c, b.module, Lower::op_ty(b, rv.a), &mut am, &mut at);
            let aref = ay.kind == TypeKind::TYPE_REFERENCE;
            if aref {
                let _ = Lower::resolved(c, am, ay.as_data.elem, &mut am, &mut at);
            }
            return self.agg_op(c, b, rv, am, at, aref, ti, dst) != VNONE;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_ZEROED {
            if c.mg.holds_box(b.module, rv.target, 0) {
                self.panic_now(cbe::ZEROED_BOX_MSG);
            }
            self.memset0(dst, ti.size);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_SIMD_LOAD_INTERLEAVED {
            return self.simd_interleaved(c, b, rv, dst, true);
        }
        if rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_VOLATILE_LOAD || rv.c == irc::IN_NT_LOAD || rv.c == irc::IN_SIMD_LOAD_NT) {
            let a = self.operand(c, b, b.oper_arg(rv.a as usize));
            if a == VNONE {
                return false;
            }
            if rv.c == irc::IN_VOLATILE_LOAD {
                self.volatile_copy(dst, a, ti, true);
            } else if ti.size >= 16 && (ti.size & 15) == 0 && ti.align >= 16 {
                let vt = vec_type(T_I64, 2);
                let mut off: u32 = 0;
                while off < ti.size {
                    let v = self.inst(O_LOAD, vt, 4 | MEM_NONTEMPORAL, a, VNONE, off);
                    let _ = self.inst(O_STORE, T_NONE, 4, dst, v, off);
                    off += 16;
                }
            } else {
                self.memcpy(dst, a, ti.size);
            }
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_TYPE_NAME {
            if rv.b == TYPE_NONE {
                return self.fail("type-name");
            }
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            if !c.mg.ground(b.module, rv.b, b.module, &mut rt) {
                let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            }
            let mut nm = String::new();
            rnd::render_qualified_name(Lower::p(c), Lower::p(c).module_ast_const(rm), rt, &mut nm);
            let n = self.iconst(self.ptr_int(), nm.len() as u64);
            let s = self.cstr(&nm);
            self.store(s, dst, 0, false);
            self.store(n, dst, self.pkg.ptr_bytes, false);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_TYPE_INFO {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let _ = Lower::resolved(c, b.module, rv.b, &mut rm, &mut rt);
            let a = self.type_info(c, rm, rt);
            if a == VNONE {
                return false;
            }
            self.memcpy(dst, a, ti.size);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_CUSTOM_ATTR || rv.c == irc::IN_CUSTOM_ATTRS || rv.c == irc::IN_ANNOTATED || rv.c == irc::IN_ANNOTATED_FNS) {
            let mode: u8 = if rv.c == irc::IN_CUSTOM_ATTR {
                0
            } else if rv.c == irc::IN_CUSTOM_ATTRS {
                1
            } else if rv.c == irc::IN_ANNOTATED {
                2
            } else {
                3
            };
            let a = self.custom_attr(c, b.module, rv.item, rv.b, rv.target, mode);
            if a == VNONE {
                return false;
            }
            self.memcpy(dst, a, ti.size);
            return true;
        }
        if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_VA_ARG {
            let ap = self.place_addr_op(c, b, b.oper_arg(rv.a as usize));
            if ap == VNONE {
                return false;
            }
            return self.va_arg_into(c, b, ap, dst, ti, place_ty);
        }
        if rv.kind == irc::RV_SIMD {
            return self.simd(c, b, rv, ti, dst) != VNONE || self.err.len() == 0;
        }
        return self.fail("rvalue-memory");
    }

    fn align_ptr(self: &mut Self, p: Value, a: u32) Value {
        if a <= 1 {
            return p;
        }
        let pi = self.ptr_int();
        let x = self.inst(O_PTRTOINT, pi, 0, p, VNONE, VNONE);
        let add_c = self.iconst(pi, a - 1);
        let sum = self.inst(O_ADD, pi, 0, x, add_c, VNONE);
        let mask_c = self.iconst(pi, ~((a - 1) as u64));
        let al = self.inst(O_AND, pi, 0, sum, mask_c, VNONE);
        return self.inst(O_INTTOPTR, T_PTR, 0, al, VNONE, VNONE);
    }

    const fn va_hfa(self: &Self, lf: &Vector<(u32, u8)>, sz: u32) (u32, u32) {
        let nl = lf.len() as u32;
        if nl == 0 || nl > 4 {
            return (0, 0);
        }
        let t0 = lf[0].1;
        let eb = type_bytes(t0, self.pkg.ptr_bytes);
        if !(t0 == T_F32 || t0 == T_F64 || is_vec(t0) && (eb == 8 || eb == 16)) {
            return (0, 0);
        }
        if nl * eb != sz {
            return (0, 0);
        }
        for k in 0..nl {
            if lf[k as usize].0 != k * eb || lf[k as usize].1 != t0 {
                return (0, 0);
            }
        }
        return (nl, eb);
    }

    // Lowers `va_arg` for aggregate and scalar memory types into `dst` following the target ABI
    // (`win64`, `wasm-c`, `apple-aapcs64`/`win-aapcs64`, System V AMD64 eightbyte classification,
    // and AAPCS64 HFA/GP register-save-area spillover).
    fn va_arg_into(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        ap: Value,
        dst: Value,
        ti: TyI,
        place_ty: TypeId,
    ) bool {
        if ti.cls == VC_ZST || ti.size == 0 {
            return true;
        }
        let mut rm = b.module;
        let mut rt = place_ty;
        let _ = Lower::resolved(c, b.module, place_ty, &mut rm, &mut rt);
        if ti.size == 16 && self.int128(c, rm, rt) {
            let v = self.inst(O_VAARG, T_I128, 0, ap, VNONE, VNONE);
            let _ = self.inst(O_STORE, T_NONE, log2(ti.align.min(16)) as u16, dst, v, 0);
            return true;
        }
        let cc = tgt::callconv_of(Lower::p(c).build_target, Lower::p(c).arch).name;
        let al = ti.align;
        let mut lf = Vector::<(u32, u8)>::new();
        if !self.leaves(c, rm, rt, 0, &mut lf, 0) {
            return self.fail("va-arg-leaves");
        }
        let nl = lf.len() as u32;
        if cc == "win64" {
            if ti.size == 1 || ti.size == 2 || ti.size == 4 || ti.size == 8 {
                let p = self.load(T_PTR, ap, 0, false);
                let nxt = self.ptradd(p, VNONE, 0, 8);
                self.store(nxt, ap, 0, false);
                self.memcpy(dst, p, ti.size);
                return true;
            }
            let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
            self.memcpy(dst, src, ti.size);
            return true;
        }
        if cc == "wasm-c" {
            if nl == 1 {
                let a = al.max(4);
                let step = ti.size + 3 & ~3u32;
                let p0 = self.load(T_PTR, ap, 0, false);
                let p = if a > 4 {
                    self.align_ptr(p0, a)
                } else {
                    p0
                };
                let nxt = self.ptradd(p, VNONE, 0, step);
                self.store(nxt, ap, 0, false);
                self.memcpy(dst, p, ti.size);
                return true;
            }
            let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
            self.memcpy(dst, src, ti.size);
            return true;
        }
        if cc == "apple-aapcs64" || cc == "win-aapcs64" {
            let (hfa_n, _) = self.va_hfa(&lf, ti.size);
            if ti.size > 16 && hfa_n == 0 {
                let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
                self.memcpy(dst, src, ti.size);
                return true;
            }
            let a = al.max(8);
            let step = ti.size + 7 & ~7u32;
            let p0 = self.load(T_PTR, ap, 0, false);
            let p = if a > 8 {
                self.align_ptr(p0, a)
            } else {
                p0
            };
            let nxt = self.ptradd(p, VNONE, 0, step);
            self.store(nxt, ap, 0, false);
            self.memcpy(dst, p, ti.size);
            return true;
        }
        // SysV AMD64: classify up to two eightbytes as GP/SSE and branch between reg-save area and overflow stack.
        if cc == "sysv" {
            let step = ti.size + 7 & ~7u32;
            let a = al.max(8);
            let mut reg_ok = ti.size <= 16 && nl > 0;
            let mut eb_any: [bool; 2] = [false; 2];
            let mut eb_gp: [bool; 2] = [false; 2];
            if reg_ok {
                for k in 0..nl {
                    let off = lf[k as usize].0;
                    let mt = lf[k as usize].1;
                    let mb = type_bytes(mt, self.pkg.ptr_bytes);
                    let ma = type_align(mt, self.pkg.ptr_bytes);
                    if ma > 1 && (off & ma - 1) != 0 || off + mb > 16 {
                        reg_ok = false;
                        break;
                    }
                    let e0 = (off / 8) as usize;
                    let e1 = ((off + mb - 1) / 8) as usize;
                    for eb in e0..e1 + 1 {
                        eb_any[eb] = true;
                        if mt != T_F32 && mt != T_F64 {
                            eb_gp[eb] = true;
                        }
                    }
                }
            }
            if !reg_ok {
                let p0 = self.load(T_PTR, ap, 8, false);
                let p = if a > 8 {
                    self.align_ptr(p0, a)
                } else {
                    p0
                };
                let nxt = self.ptradd(p, VNONE, 0, step);
                self.store(nxt, ap, 8, false);
                self.memcpy(dst, p, ti.size);
                return true;
            }
            let n_eb: usize = if ti.size > 8 {
                2
            } else {
                1
            };
            let mut ngp: u32 = 0;
            let mut nfp: u32 = 0;
            for eb in 0..n_eb {
                if eb_any[eb] && !eb_gp[eb] {
                    nfp += 1;
                } else {
                    ngp += 1;
                }
            }
            let mut cond = self.iconst(T_I8, 1);
            let mut gp = VNONE;
            let mut fp = VNONE;
            if ngp > 0 {
                gp = self.load(T_I32, ap, 0, false);
                let lim = self.iconst(T_I32, 48 - ngp * 8);
                cond = self.icmp(C_ULE, gp, lim);
            }
            if nfp > 0 {
                fp = self.load(T_I32, ap, 4, false);
                let lim = self.iconst(T_I32, 176 - nfp * 16);
                let fc = self.icmp(C_ULE, fp, lim);
                cond = if ngp > 0 {
                    self.inst(O_AND, T_I8, 0, cond, fc, VNONE)
                } else {
                    fc
                };
            }
            let reg_b = self.block();
            let ovf_b = self.block();
            let done_b = self.block();
            let er = self.edge(reg_b, NONE, NONE);
            let eo = self.edge(ovf_b, NONE, NONE);
            let _ = self.inst(O_BR, T_NONE, 0, cond, er, eo);
            self.b.begin(reg_b);
            let rsa = self.load(T_PTR, ap, 16, false);
            let mut cur_gp = gp;
            let mut cur_fp = fp;
            let c8 = self.iconst(T_I32, 8);
            let c16 = self.iconst(T_I32, 16);
            for eb in 0..n_eb {
                let copy_sz = (ti.size - eb as u32 * 8).min(8);
                let d_eb = if eb == 0 {
                    dst
                } else {
                    self.ptradd(dst, VNONE, 0, 8)
                };
                if eb_any[eb] && !eb_gp[eb] {
                    let off64 = self.inst(O_ZEXT, T_I64, 0, cur_fp, VNONE, VNONE);
                    let src = self.ptradd(rsa, off64, 1, 0);
                    self.memcpy(d_eb, src, copy_sz);
                    cur_fp = self.inst(O_ADD, T_I32, 0, cur_fp, c16, VNONE);
                } else {
                    let off64 = self.inst(O_ZEXT, T_I64, 0, cur_gp, VNONE, VNONE);
                    let src = self.ptradd(rsa, off64, 1, 0);
                    self.memcpy(d_eb, src, copy_sz);
                    cur_gp = self.inst(O_ADD, T_I32, 0, cur_gp, c8, VNONE);
                }
            }
            if ngp > 0 {
                self.store(cur_gp, ap, 0, false);
            }
            if nfp > 0 {
                self.store(cur_fp, ap, 4, false);
            }
            let ed1 = self.edge(done_b, NONE, NONE);
            let _ = self.inst(O_JMP, T_NONE, 0, ed1, VNONE, VNONE);
            self.b.begin(ovf_b);
            let p0 = self.load(T_PTR, ap, 8, false);
            let p = if a > 8 {
                self.align_ptr(p0, a)
            } else {
                p0
            };
            let nxt = self.ptradd(p, VNONE, 0, step);
            self.store(nxt, ap, 8, false);
            self.memcpy(dst, p, ti.size);
            let ed2 = self.edge(done_b, NONE, NONE);
            let _ = self.inst(O_JMP, T_NONE, 0, ed2, VNONE, VNONE);
            self.b.begin(done_b);
            return true;
        }
        // AAPCS64: branch between VR/GR save area (negative offsets from top) and stack overflow pointer.
        if cc == "aapcs64" {
            let (hfa_n, hfa_sz) = self.va_hfa(&lf, ti.size);
            if ti.size > 16 && hfa_n == 0 {
                let src = self.inst(O_VAARG, T_PTR, 0, ap, VNONE, VNONE);
                self.memcpy(dst, src, ti.size);
                return true;
            }
            let step = ti.size + 7 & ~7u32;
            let a = al.max(8);
            let zero = self.iconst(T_I32, 0);
            let reg_b = self.block();
            let stk_b = self.block();
            let done_b = self.block();
            if hfa_n > 0 {
                let offs = self.load(T_I32, ap, 28, false);
                let in_reg = self.icmp(C_SLT, offs, zero);
                let inc = self.iconst(T_I32, hfa_n * 16);
                let noffs = self.inst(O_ADD, T_I32, 0, offs, inc, VNONE);
                let fits = self.icmp(C_SLE, noffs, zero);
                let ok = self.inst(O_AND, T_I8, 0, in_reg, fits, VNONE);
                let er = self.edge(reg_b, NONE, NONE);
                let es = self.edge(stk_b, NONE, NONE);
                let _ = self.inst(O_BR, T_NONE, 0, ok, er, es);
                self.b.begin(reg_b);
                self.store(noffs, ap, 28, false);
                let vtop = self.load(T_PTR, ap, 16, false);
                let o64 = self.inst(O_SEXT, T_I64, 0, offs, VNONE, VNONE);
                let base = self.ptradd(vtop, o64, 1, 0);
                for q in 0..hfa_n {
                    let dq = if q == 0 {
                        dst
                    } else {
                        self.ptradd(dst, VNONE, 0, q * hfa_sz)
                    };
                    let sq = if q == 0 {
                        base
                    } else {
                        self.ptradd(base, VNONE, 0, q * 16)
                    };
                    self.memcpy(dq, sq, hfa_sz);
                }
                let ed1 = self.edge(done_b, NONE, NONE);
                let _ = self.inst(O_JMP, T_NONE, 0, ed1, VNONE, VNONE);
                self.b.begin(stk_b);
                self.store(zero, ap, 28, false);
            } else {
                let offs0 = self.load(T_I32, ap, 24, false);
                let in_reg = self.icmp(C_SLT, offs0, zero);
                let offs = if al >= 16 {
                    let c15 = self.iconst(T_I32, 15);
                    let cm16 = self.iconst(T_I32, 0xFFFFFFF0u64);
                    let sum = self.inst(O_ADD, T_I32, 0, offs0, c15, VNONE);
                    self.inst(O_AND, T_I32, 0, sum, cm16, VNONE)
                } else {
                    offs0
                };
                let inc = self.iconst(T_I32, step);
                let noffs = self.inst(O_ADD, T_I32, 0, offs, inc, VNONE);
                let fits = self.icmp(C_SLE, noffs, zero);
                let ok = self.inst(O_AND, T_I8, 0, in_reg, fits, VNONE);
                let er = self.edge(reg_b, NONE, NONE);
                let es = self.edge(stk_b, NONE, NONE);
                let _ = self.inst(O_BR, T_NONE, 0, ok, er, es);
                self.b.begin(reg_b);
                self.store(noffs, ap, 24, false);
                let gtop = self.load(T_PTR, ap, 8, false);
                let o64 = self.inst(O_SEXT, T_I64, 0, offs, VNONE, VNONE);
                let base = self.ptradd(gtop, o64, 1, 0);
                self.memcpy(dst, base, ti.size);
                let ed1 = self.edge(done_b, NONE, NONE);
                let _ = self.inst(O_JMP, T_NONE, 0, ed1, VNONE, VNONE);
                self.b.begin(stk_b);
                self.store(zero, ap, 24, false);
            }
            let p0 = self.load(T_PTR, ap, 0, false);
            let p = if a > 8 {
                self.align_ptr(p0, a)
            } else {
                p0
            };
            let nxt = self.ptradd(p, VNONE, 0, step);
            self.store(nxt, ap, 0, false);
            self.memcpy(dst, p, ti.size);
            let ed2 = self.edge(done_b, NONE, NONE);
            let _ = self.inst(O_JMP, T_NONE, 0, ed2, VNONE, VNONE);
            self.b.begin(done_b);
            return true;
        }
        return self.fail("rvalue-memory");
    }

    fn arr_view(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32, want: TypeId, dst: Value) bool {
        let op = b.operand(opid);
        if op.kind == irc::OP_CONST {
            return false;
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, op.ty, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_ARRAY {
            return false;
        }
        let n = c.mg.arr_len(rm, &y);
        let mut wm = b.module;
        let mut wt = TYPE_NONE;
        let wy = Lower::resolved(c, b.module, want, &mut wm, &mut wt);
        let nm = Lower::agg_name(c, wm, wt);
        if wy.kind != TypeKind::TYPE_INSTANCE || nm != "Slice" && nm != "SliceMut" || n < 0 {
            return false;
        }
        let a = self.place_addr(c, b, op.data);
        if a == VNONE {
            return false;
        }
        let len = self.iconst(self.ptr_int(), n as u64);
        self.store(a, dst, 0, false);
        self.store(len, dst, self.pkg.ptr_bytes, false);
        return true;
    }

    // Materializes an array, slice-view, enum-variant, or struct/tuple aggregate directly into `dst`.
    // Zero-fills `dst` first whenever omitted fields/elements exist, and writes struct fields sorted
    // by ascending byte offset to expose sequential store patterns to downstream optimizers.
    pub(module) fn aggregate(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        dst: Value,
        ti: TyI,
        place_ty: TypeId,
    ) bool {
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let ty = Lower::resolved(c, b.module, rv.target, &mut rm, &mut rt);
        if rv.c == irc::AGG_ARRAY {
            let mut pm = b.module;
            let mut pt = TYPE_NONE;
            let py = Lower::resolved(c, b.module, place_ty, &mut pm, &mut pt);
            let pn = Lower::agg_name(c, pm, pt);
            let view = py.kind == TypeKind::TYPE_INSTANCE && (pn == "Slice" || pn == "SliceMut");
            let mut ei = TyI { cls: 0 };
            let et = if view {
                Lower::ast(c, pm).instance(py.as_data.inst).args[0]
            } else if ty.kind == TypeKind::TYPE_ARRAY {
                ty.as_data.arr.elem
            } else {
                TYPE_NONE
            };
            let em = ast::pick(view, pm, rm);
            if et == TYPE_NONE || !self.ty(c, em, et, &mut ei) {
                return self.fail("array-literal");
            }
            let base = if view {
                let at = TyI {
                    cls: VC_MEM,
                    mty: T_NONE,
                    size: ast::pick(ei.size * rv.b == 0, 1u32, ei.size * rv.b),
                    align: ei.align,
                };
                self.new_slot(at)
            } else {
                dst
            };
            let mut holes = false;
            for i in 0..rv.b {
                holes = holes || b.oper_arg((rv.a + i) as usize) == irc::IR_NONE;
            }
            if holes {
                self.memset0(base, ei.size * rv.b);
            }
            for i in 0..rv.b {
                let opid = b.oper_arg((rv.a + i) as usize);
                if opid == irc::IR_NONE {
                    continue;
                }
                let aop = b.operand(opid);
                if aop.kind == irc::OP_CONST && b.constant(aop.data).kind == irc::CK_UNDEF {
                    continue;
                }
                let ea = self.ptradd(base, VNONE, 0, i * ei.size);
                if !self.operand_into(c, b, opid, ea, ei) {
                    return false;
                }
            }
            if view {
                let len = self.iconst(self.ptr_int(), rv.b);
                self.store(base, dst, 0, false);
                self.store(len, dst, self.pkg.ptr_bytes, false);
            }
            return true;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return self.fail("aggregate-fields");
        }
        if rv.c == irc::AGG_VARIANT {
            let mut d: i64 = 0;
            let mut el = EnumL { ok: false };
            if !self.variant_value(c, rv.item.module, rv.item.node, &mut d) || !self.enum_of(c, rm, rt, &mut el) {
                return false;
            }
            if el.niche.kind != lay::NK_NONE && rv.item.node != el.some {
                let w = self.iconst(niche_int(el.niche), el.niche.none);
                self.store(w, dst, el.niche.off, false);
                self.give_fields(fl);
                return true;
            }
            if el.niche.kind == lay::NK_NONE {
                let tag = self.iconst(el.tag, d as u64);
                self.store_tagged(tag, dst, 0, false, self.tag_of_type(c, el.tag, rm, rt, false));
            }
            let mut k: u32 = 0;
            for j in 0..fl.len() {
                let f = fl[j];
                if f.variant != rv.item.node || f.idx == 0xFFFFFFFF {
                    continue;
                }
                if k >= rv.b {
                    break;
                }
                let opid = b.oper_arg((rv.a + k) as usize);
                k += 1;
                if opid == irc::IR_NONE {
                    continue;
                }
                let mut fi = TyI { cls: 0 };
                if !self.ty(c, f.m, f.t, &mut fi) {
                    return false;
                }
                let fa = self.ptradd(dst, VNONE, 0, f.off);
                if !self.operand_into(c, b, opid, fa, fi) {
                    return false;
                }
            }
            self.give_fields(fl);
            return true;
        }
        let is_uninit = Lower::p(c).is_prelude_item(rv.item, "Uninit");
        if is_uninit && rv.b == 2 && b.oper_arg(rv.a as usize) == irc::IR_NONE && b.oper_arg((rv.a + 1) as usize) != irc::IR_NONE {
            let mut none_v: i64 = 0;
            if self.const_int(c, b, b.oper_arg((rv.a + 1) as usize), &mut none_v) && none_v == 0 {
                self.give_fields(fl);
                return true;
            }
        }
        let mut holes = rv.b != fl.len() as u32;
        for i in 0..rv.b {
            holes = holes || b.oper_arg((rv.a + i) as usize) == irc::IR_NONE;
        }
        if holes && !is_uninit {
            self.memset0(dst, ti.size);
        }
        self.ls.ag_ord.truncate(0);
        for i in 0..rv.b.min(fl.len() as u32) {
            self.ls.ag_ord.push(fl[i as usize].off as u64 << 32 | i as u64);
        }
        self.ls.ag_ord.sort();
        for k in 0..self.ls.ag_ord.len() {
            let i = self.ls.ag_ord[k] as u32;
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == irc::IR_NONE {
                continue;
            }
            let aop = b.operand(opid);
            if aop.kind == irc::OP_CONST && b.constant(aop.data).kind == irc::CK_UNDEF {
                continue;
            }
            let f = fl[i as usize];
            let mut fi = TyI { cls: 0 };
            if !self.ty(c, f.m, f.t, &mut fi) {
                return false;
            }
            let fa = self.ptradd(dst, VNONE, 0, f.off);
            if fi.cls == VC_SCALAR && f.packed {
                let v = self.operand(c, b, opid);
                if v == VNONE {
                    return self.fail("aggregate-member");
                }
                self.store(v, fa, 0, true);
                continue;
            }
            if !self.operand_into(c, b, opid, fa, fi) {
                return false;
            }
        }
        self.give_fields(fl);
        return true;
    }

    fn repeat(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value, place_ty: TypeId) bool {
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, place_ty, &mut rm, &mut rt);
        let mut n: i64 = -1;
        if !self.const_int(c, b, rv.b, &mut n) || n < 0 {
            n = ast::pick(y.kind == TypeKind::TYPE_ARRAY, c.mg.arr_len(rm, &y), -1);
        }
        if n < 0 {
            return self.fail("repeat-count");
        }
        let mut em = b.module;
        let mut et = Lower::op_ty(b, rv.a);
        if y.kind == TypeKind::TYPE_ARRAY {
            em = rm;
            et = y.as_data.arr.elem;
        }
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, em, et, &mut ei) {
            return false;
        }
        if ei.cls == VC_ZST || n == 0 {
            return true;
        }
        let scalar = ei.cls == VC_SCALAR;
        let mut fv = VNONE;
        if scalar {
            self.hint = ei;
            let v = self.operand(c, b, rv.a);
            if v == VNONE {
                return self.fail("operand");
            }
            let ot = Lower::op_ty(b, rv.a);
            fv = self.fit(v, ei.mty, ot != TYPE_NONE && Lower::signed(c, b.module, ot));
            let k = const_bits(&self.b, fv);
            if k.is_some() && k.unwrap() == 0 {
                self.memset0(dst, ei.size * n as u32);
                return true;
            }
            if (is_int(ei.mty) && ei.mty != T_I128 || is_float(ei.mty)) && n >= 2 && n <= 256 {
                let total = ei.size * n as u32;
                if total >= 16 && (total & 15) == 0 && total <= 256 {
                    let chunk: u32 = if (total & 63) == 0 && 64 / ei.size <= 64 {
                        64
                    } else if (total & 31) == 0 && 32 / ei.size <= 64 {
                        32
                    } else {
                        16
                    };
                    let vt = vec_type(ei.mty, chunk / ei.size);
                    let sv = self.inst(O_SPLAT, vt, 0, fv, VNONE, VNONE);
                    let mut off: u32 = 0;
                    while off < total {
                        self.store(sv, dst, off, true);
                        off += chunk;
                    }
                    return true;
                }
            }
        }
        if n <= 16 {
            for i in 0..n as u32 {
                let ea = self.ptradd(dst, VNONE, 0, i * ei.size);
                if scalar {
                    self.store(fv, ea, 0, false);
                } else if !self.operand_into(c, b, rv.a, ea, ei) {
                    return false;
                }
            }
            return true;
        }
        if !scalar && !self.operand_into(c, b, rv.a, dst, ei) {
            return false;
        }
        let pi = self.ptr_int();
        let cnt = self.new_slot(TyI { cls: VC_SCALAR, mty: pi, size: self.pkg.ptr_bytes, align: self.pkg.ptr_bytes });
        let first = self.iconst(pi, (!scalar) as u64);
        self.store(first, cnt, 0, false);
        let head = self.block();
        let body = self.block();
        let done = self.block();
        self.jmp(head);
        self.b.begin(head);
        let i = self.load(pi, cnt, 0, false);
        let lim = self.iconst(pi, n as u64);
        let more = self.icmp(C_ULT, i, lim);
        self.br(more, body, done);
        self.b.begin(body);
        let i2 = self.load(pi, cnt, 0, false);
        let ea = self.ptradd(dst, i2, ei.size, 0);
        if scalar {
            self.store(fv, ea, 0, false);
        } else {
            self.memcpy(ea, dst, ei.size);
        }
        let one = self.iconst(pi, 1);
        let nx = self.arith(O_ADD, i2, one);
        self.store(nx, cnt, 0, false);
        self.jmp(head);
        self.b.begin(done);
        return true;
    }

    pub(module) fn slice(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        dst: Value,
        place_ty: TypeId,
    ) bool {
        let bpl = b.place(rv.a);
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let by = Lower::resolved(c, b.module, bpl.ty, &mut rm, &mut rt);
        let nm = Lower::agg_name(c, rm, rt);
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, rv.a, &mut p) || p.kind != PR_MEM && p.kind != PR_ZST {
            return self.fail("slice-base");
        }
        let pi = self.ptr_int();
        let mut ptr = p.addr;
        let mut len = VNONE;
        let mut et = TYPE_NONE;
        let mut em = rm;
        let mut f = FIELD_NONE;
        if by.kind == TypeKind::TYPE_ARRAY {
            len = self.iconst(pi, c.mg.arr_len(rm, &by) as u64);
            et = by.as_data.arr.elem;
        } else if nm == "Array" {
            if !self.named_field(c, rm, rt, "data", &mut f) {
                return self.fail("slice-array");
            }
            ptr = self.ptradd(p.addr, VNONE, 0, f.off);
            let mut fm = f.m;
            let mut ft = TYPE_NONE;
            let fy = Lower::resolved(c, f.m, f.t, &mut fm, &mut ft);
            len = self.iconst(pi, c.mg.arr_len(fm, &fy) as u64);
            et = fy.as_data.arr.elem;
            em = fm;
        } else {
            if !self.named_field(c, rm, rt, "ptr", &mut f) {
                return self.fail("slice-ptr");
            }
            ptr = self.load(T_PTR, p.addr, f.off, false);
            let mut fm = f.m;
            let mut ft = TYPE_NONE;
            let fy = Lower::resolved(c, f.m, f.t, &mut fm, &mut ft);
            et = fy.as_data.elem;
            em = fm;
            if nm == "str" {
                et = TYPE_NONE;
            }
            if !self.named_field(c, rm, rt, "len", &mut f) {
                return self.fail("slice-len");
            }
            len = self.load(pi, p.addr, f.off, false);
        }
        let mut vm = b.module;
        let mut vt = TYPE_NONE;
        let vy = Lower::resolved(c, b.module, place_ty, &mut vm, &mut vt);
        if et != TYPE_NONE && vy.kind == TypeKind::TYPE_INSTANCE {
            et = Lower::ast(c, vm).instance(vy.as_data.inst).args[0];
            em = vm;
        }
        let mut esz: u32 = 1;
        if et != TYPE_NONE {
            let mut ei = TyI { cls: 0 };
            if !self.ty(c, em, et, &mut ei) {
                return false;
            }
            esz = ei.size;
        }
        let mut start = VNONE;
        if rv.b != irc::IR_NONE {
            let s = self.operand(c, b, rv.b);
            start = self.int_to(s, pi, false);
            ptr = self.ptradd(ptr, start, esz, 0);
        }
        if rv.item.node != irc::IR_NONE {
            let e = self.operand(c, b, rv.item.node);
            len = self.int_to(e, pi, false);
        }
        if start != VNONE {
            len = self.arith(O_SUB, len, start);
        }
        self.store(ptr, dst, 0, false);
        self.store(len, dst, self.pkg.ptr_bytes, false);
        return true;
    }

    pub(module) fn closure_env(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value) bool {
        let a = Lower::ast(c, rv.item.module);
        let cf = switch a.closure_fact_ref(rv.item.node) {
            Some(cf) => *cf,
            None => {
                return self.fail("closure-caps");
            },
        };
        if cf.ncaps != rv.b {
            return self.fail("closure-caps");
        }
        let by = cf.mut_caps | cf.ref_caps;
        let mut off: u32 = 0;
        let mut any = false;
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, b.module, Lower::op_ty(b, opid), &mut oi) {
                return false;
            }
            if oi.cls == VC_ZST {
                continue;
            }
            any = true;
            let byref = (by >> i as u64 & 1) != 0;
            let sz = ast::pick(byref, self.pkg.ptr_bytes, oi.size);
            let al = ast::pick(byref, self.pkg.ptr_bytes, oi.align);
            off = round_up(off, al);
            let fa = self.ptradd(dst, VNONE, 0, off);
            if byref {
                let pa = self.place_addr_op(c, b, opid);
                if pa == VNONE {
                    return false;
                }
                self.store(pa, fa, 0, false);
            } else if !self.operand_into(c, b, opid, fa, oi) {
                return false;
            }
            off += sz;
        }
        if !any {
            let z = self.iconst(T_I8, 0);
            self.store(z, dst, 0, false);
        }
        return true;
    }

    fn dyn_value(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value) bool {
        let ot = Lower::op_ty(b, rv.a);
        let mut om = b.module;
        let mut ott = TYPE_NONE;
        let oy = Lower::resolved(c, b.module, ot, &mut om, &mut ott);
        let mut dm = b.module;
        let mut dt = TYPE_NONE;
        let _ = Lower::resolved(c, b.module, rv.target, &mut dm, &mut dt);
        let mut pair = String::new();
        let pb = self.pkg.ptr_bytes;
        if oy.kind == TypeKind::TYPE_DYN {
            let fat = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * pb, align: pb };
            let fa = self.operand_addr(c, b, rv.a, fat);
            if fa == VNONE {
                return false;
            }
            let slot = c.super_slot(om, ott, dm, dt);
            if slot == NONE {
                return self.fail("dyn-upcast");
            }
            let d = self.load(T_PTR, fa, 0, false);
            let vt = self.load(T_PTR, fa, pb, false);
            let sv = self.load_tagged(T_PTR, vt, slot * pb, false, self.tag_of(T_PTR, false));
            self.store(d, dst, 0, false);
            self.store(sv, dst, pb, false);
            return true;
        }
        if oy.kind == TypeKind::TYPE_REFERENCE || oy.kind == TypeKind::TYPE_POINTER {
            let mut em = om;
            let mut et = TYPE_NONE;
            let ey = Lower::resolved(c, om, oy.as_data.elem, &mut em, &mut et);
            if ey.kind == TypeKind::TYPE_DYN {
                let p = self.operand(c, b, rv.a);
                if p == VNONE {
                    return false;
                }
                let d = self.load(T_PTR, p, 0, false);
                let vt = self.load(T_PTR, p, pb, false);
                self.store(d, dst, 0, false);
                self.store(vt, dst, pb, false);
                return true;
            }
            if !c.dyn_pair(dm, dt, em, et, false, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-pair");
            }
            let d = if ey.kind == TypeKind::TYPE_FUNCTION && !ey.fn_sig() && Lower::closure_caps(c, ey) == 0 {
                self.iconst(T_PTR, 0)
            } else {
                self.operand(c, b, rv.a)
            };
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(d, dst, 0, false);
            self.store(vt, dst, pb, false);
            return true;
        }
        if oy.kind == TypeKind::TYPE_FUNCTION {
            let mut ei = TyI { cls: 0 };
            if !self.ty(c, om, ott, &mut ei) || !c.dyn_pair(dm, dt, om, ott, true, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-closure");
            }
            let pa = self.sentinel1(c);
            let sz = self.iconst(self.ptr_int(), ast::pick(ei.size == 0, 1u32, ei.size));
            let al = self.iconst(self.ptr_int(), ast::pick(ei.align == 0, 1u32, ei.align));
            let args: []Value = [pa, sz, al];
            let tys: []u32 = [T_PTR as u32, self.ptr_int() as u32, self.ptr_int() as u32];
            let p = self.call_sym("Global__alloc", args, tys, T_PTR);
            if !self.operand_into(c, b, rv.a, p, ei) {
                return false;
            }
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(p, dst, 0, false);
            self.store(vt, dst, pb, false);
            return true;
        }
        if oy.kind == TypeKind::TYPE_INSTANCE && Lower::agg_name(c, om, ott) == "Box" {
            let it = *Lower::ast(c, om).instance(oy.as_data.inst);
            let mut em = om;
            let mut et = TYPE_NONE;
            let _ = Lower::resolved(c, om, it.args[0], &mut em, &mut et);
            let mut alm = b.module;
            let mut alt = rv.b;
            if alt != TYPE_NONE {
                let _ = Lower::resolved(c, b.module, rv.b, &mut alm, &mut alt);
                if c.mg.is_global(alm, alt) {
                    alt = TYPE_NONE;
                }
            }
            if !c.dyn_pair(dm, dt, em, et, true, alm, alt, &mut pair) {
                return self.fail("dyn-pair");
            }
            let mut oi = TyI { cls: 0 };
            if !self.ty(c, om, ott, &mut oi) {
                return false;
            }
            let ba = self.operand_addr(c, b, rv.a, oi);
            let mut f = FIELD_NONE;
            if ba == VNONE || !self.named_field(c, om, ott, "ptr", &mut f) {
                return self.fail("dyn-box");
            }
            let d = self.load(T_PTR, ba, f.off, false);
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(d, dst, 0, false);
            self.store(vt, dst, pb, false);
            return true;
        }
        return self.fail("dyn-owned");
    }

    pub(module) fn sentinel1(self: &mut Self, c: &mut cbe::CEmit) Value {
        let _ = self.sentinel_sym(c, 1);
        return self.symaddr("__sc_zst_1", SK_DATA);
    }

    fn coerce(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue, dst: Value, ti: TyI) Value {
        let cvr = Lower::op_ty(b, rv.a);
        let ga = Lower::ast(c, rv.item.module);
        let own = ga.at_const(rv.item.node).kind == NodeKind::NODE_FUNCTION && ga.ext(rv.item.node).function.generics.len != 0;
        let mut s = String::new();
        let ok = if own {
            c.conv_sym(b, rv.item, cvr, rv.target, &mut s)
        } else {
            c.callee_sym(b, rv.item, 0, 0, cvr, rv.target, TYPE_NONE, TYPE_NONE, &mut s)
        };
        if !ok {
            return self.fail_v("coerce-sym");
        }
        let mut args = Vector::<Value>::new();
        let mut tys = Vector::<u32>::new();
        if !self.call_arg(c, b, rv.item, rv.item, 0, rv.a, &mut args, &mut tys) {
            return VNONE;
        }
        return self.emit_call(&s, VNONE, &args, &tys, tys.len() as u32, false, ti, c, b.module, rv.target, dst);
    }
}

extend Lower {
    // Classifies how call argument `i` must be coerced to match the callee parameter ABI
    // (by-value, auto-deref, address-of/ZST sentinel, `Box<T>` auto-deref, f32->f64 promotion,
    // wide constant, or variadic tail). Populates `self.pmty`/`self.psgn` for scalar coercions.
    pub(module) fn arg_mode(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, callee: DefId, i: u32, opid: u32) u8 {
        self.pmty = T_NONE;
        let mut pm = callee.module;
        let mut pty = TYPE_NONE;
        let mut clos_n: usize = 0;
        if callee.node == NODE_NONE {
            if self.ind_t == TYPE_NONE {
                return AM_VAL;
            }
            let ia = Lower::ast(c, self.ind_m);
            let iy = *ia.type_at(self.ind_t);
            if iy.fn_sig() {
                if i >= ia.sig_len(&iy, false) {
                    return AM_VAL;
                }
                pm = self.ind_m;
                pty = ia.sig_at(&iy, false, i);
            } else if iy.kind == TypeKind::TYPE_FUNCTION {
                let da = Lower::ast(c, iy.module);
                switch da.closure_fact_ref(iy.as_data.decl) {
                    Some(cf) => {
                        if i >= cf.nparams {
                            return AM_VAL;
                        }
                        pty = da.cap_facts[(cf.cap_start + cf.ncaps + i) as usize].ty;
                        clos_n = c.mg.push_closure_subs(self.ind_m, &iy);
                    },
                    None => {
                        let fnn = da.at_const(iy.as_data.decl);
                        if fnn.kind != NodeKind::NODE_FUNCTION || i >= da.ext(iy.as_data.decl).function.params.len {
                            return AM_VAL;
                        }
                        let pn = da.at_const(da.list(da.ext(iy.as_data.decl).function.params)[i as usize]);
                        if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
                            return AM_VAL;
                        }
                        pty = da.type_of(pn.as_data.parameter.ty);
                    },
                }
                pm = iy.module;
            } else {
                return AM_VAL;
            }
        } else {
            let fa = Lower::ast(c, callee.module);
            let fnn = fa.at_const(callee.node);
            if fnn.kind != NodeKind::NODE_FUNCTION {
                return AM_VAL;
            }
            let ps = fa.ext(callee.node).function.params;
            if i >= ps.len {
                return ast::pick(fa.ext(callee.node).function.is_variadic(), AM_VARARG, AM_VAL);
            }
            let pn = fa.at_const(fa.list(ps)[i as usize]);
            if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
                return AM_VAL;
            }
            pty = fa.type_of(pn.as_data.parameter.ty);
        }
        if pty == TYPE_NONE {
            if clos_n != 0 {
                c.mg.pop_subs(clos_n);
            }
            return AM_VAL;
        }
        let pk0 = Lower::ast(c, pm).type_at(pty).kind;
        if pk0 == TypeKind::TYPE_GENERIC || pk0 == TypeKind::TYPE_ASSOC {
            let mut xm = pm;
            let mut xt = pty;
            self.push_binds(c);
            let grounded = c.mg.resolve(pm, pty, &mut xm, &mut xt);
            c.mg.pop_subs(self.binds.len());
            let xk = Lower::ast(c, xm).type_at(xt).kind;
            if !grounded || xk == TypeKind::TYPE_GENERIC || xk == TypeKind::TYPE_ASSOC {
                if clos_n != 0 {
                    c.mg.pop_subs(clos_n);
                }
                return AM_VAL;
            }
            pty = xt;
            pm = xm;
        }
        let py = *Lower::ast(c, pm).type_at(pty);
        let aty = Lower::op_ty(b, opid);
        {
            let mut pi = TyI { cls: 0 };
            let e0 = self.err;
            self.push_binds(c);
            if self.ty(c, pm, pty, &mut pi) && pi.cls == VC_SCALAR {
                self.pmty = pi.mty;
                self.psgn = Lower::signed(c, pm, pty);
            }
            c.mg.pop_subs(self.binds.len());
            self.err = e0;
        }
        if clos_n != 0 {
            c.mg.pop_subs(clos_n);
        }
        if py.kind == TypeKind::TYPE_BUILTIN && py.builtin() == BuiltinType::BT_F64 && Lower::builtin(c, b.module, aty) == BuiltinType::BT_F32 {
            return AM_F64;
        }
        if callee.node == NODE_NONE {
            return AM_VAL;
        }
        // Compare resolved parameter reference/pointer shape against argument type for auto-ref/Box deref.
        if py.kind != TypeKind::TYPE_REFERENCE && py.kind != TypeKind::TYPE_POINTER {
            if py.kind == TypeKind::TYPE_BUILTIN {
                let op = b.operand(opid);
                if op.kind == irc::OP_CONST && b.constant(op.data).kind == irc::CK_WIDE {
                    return AM_WIDE;
                }
            }
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            return ast::pick(
                aty != TYPE_NONE && Lower::resolved(c, b.module, aty, &mut rm, &mut rt).kind == TypeKind::TYPE_REFERENCE,
                AM_DEREF,
                AM_VAL,
            );
        }
        if py.kind != TypeKind::TYPE_REFERENCE {
            return AM_VAL;
        }
        let mut param_box = false;
        let pe = py.as_data.elem;
        let pa = Lower::ast(c, pm);
        if pe != TYPE_NONE && pa.type_at(pe).kind == TypeKind::TYPE_GENERIC {
            param_box = true;
        } else if pe != TYPE_NONE && pa.type_at(pe).kind == TypeKind::TYPE_INSTANCE {
            let pit = *pa.instance(pa.type_at(pe).as_data.inst);
            let pn2 = Lower::ast(c, pit.module).at_const(pit.decl);
            param_box = (pn2.kind == NodeKind::NODE_STRUCT || pn2.kind == NodeKind::NODE_ENUM) && Lower::decl_name(
                c,
                pit.module,
                pit.decl,
            ) == "Box";
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let mut ay = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
        let mut through = false;
        if ay.kind == TypeKind::TYPE_REFERENCE || ay.kind == TypeKind::TYPE_POINTER {
            let mut em = rm;
            let mut et = TYPE_NONE;
            if !c.mg.resolve(rm, ay.as_data.elem, &mut em, &mut et) {
                return AM_VAL;
            }
            let ey = *Lower::ast(c, em).type_at(et);
            if ey.kind != TypeKind::TYPE_INSTANCE {
                return AM_VAL;
            }
            rm = em;
            rt = et;
            ay = ey;
            through = true;
        }
        if ay.kind == TypeKind::TYPE_INSTANCE && !param_box && Lower::agg_name(c, rm, rt) == "Box" {
            return ast::pick(through, AM_BOXREF, AM_BOX);
        }
        if through {
            return AM_VAL;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, b.module, aty, &mut ti) {
            return AM_VAL;
        }
        return ast::pick(
            ti.cls == VC_ZST && aty != TYPE_NONE && Lower::builtin(c, b.module, aty) != BuiltinType::BT_VOID && ay.kind != TypeKind::TYPE_NEVER,
            AM_ZST_REF,
            AM_REF,
        );
    }

    pub(module) fn decl_name(c: &cbe::CEmit, m: ModuleId, d: NodeId) str<'static> {
        let a = Lower::ast(c, m);
        let sp = a.at_const(a.ext_name(d)).as_data.name.text;
        return Lower::p(c).modules.at(m as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
    }

    pub(module) fn call_arg(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        callee: DefId,
        pcallee: DefId,
        i: u32,
        opid: u32,
        args: &mut Vector<Value>,
        tys: &mut Vector<u32>,
    ) bool {
        let _ = callee;
        let am = self.arg_mode(c, b, pcallee, i, opid);
        let aty = Lower::op_ty(b, opid);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, b.module, aty, &mut ti) {
            return false;
        }
        if aty == TYPE_NONE && self.pmty != T_NONE {
            let n = type_bytes(self.pmty, self.pkg.ptr_bytes);
            ti = TyI { cls: VC_SCALAR, mty: self.pmty, size: n, align: n };
        }
        let mut v = VNONE;
        let mut t: u32 = 0;
        if am == AM_REF || am == AM_ZST_REF {
            let op = b.operand(opid);
            if am == AM_ZST_REF {
                v = self.sentinel(c, b.module, aty);
            } else if op.kind == irc::OP_CONST || ti.cls != VC_MEM {
                v = self.operand_addr(c, b, opid, ti);
            } else {
                v = self.place_addr(c, b, op.data);
            }
            t = T_PTR;
        } else if am == AM_BOX || am == AM_BOXREF {
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let mut y = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
            let ba = if am == AM_BOXREF {
                let p = self.operand(c, b, opid);
                y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
                p
            } else {
                self.operand_addr(c, b, opid, ti)
            };
            let mut f = FIELD_NONE;
            if ba == VNONE || !self.named_field(c, rm, rt, "ptr", &mut f) {
                return self.fail("box-arg");
            }
            let _ = y;
            v = self.load(T_PTR, ba, f.off, false);
            t = T_PTR;
        } else if am == AM_DEREF {
            let p = self.operand(c, b, opid);
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let y = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
            let mut ei = TyI { cls: 0 };
            if p == VNONE || !self.ty(c, rm, y.as_data.elem, &mut ei) {
                return self.fail("deref-arg");
            }
            if ei.cls == VC_ZST {
                return true;
            }
            if ei.cls == VC_SCALAR {
                v = self.load(ei.mty, p, 0, false);
                t = ei.mty;
            } else {
                v = self.new_slot(ei);
                if !self.copy_small_agg(c, rm, y.as_data.elem, v, p, ei, true, false, true) {
                    self.memcpy(v, p, ei.size);
                }
                t = self.param_sig(c, rm, y.as_data.elem, ei);
            }
        } else if am == AM_WIDE {
            let k = b.constant(b.operand(opid).data);
            let w = *Lower::ast(c, b.module).wide_lits.at(k.val as usize);
            let wt = ast::pick(self.pmty != T_NONE, self.pmty, T_I64);
            v = self.iconst(wt, w.limbs[0]);
            t = wt;
        } else {
            if ti.cls == VC_ZST {
                return true;
            }
            if ti.cls == VC_SCALAR {
                self.hint = ti;
                v = self.operand(c, b, opid);
                t = ti.mty;
                if v != VNONE {
                    if am == AM_VAL && self.pmty != T_NONE && self.pmty != t {
                        v = self.fit(v, self.pmty, aty != TYPE_NONE && Lower::signed(c, b.module, aty));
                        t = self.pmty;
                    }
                    if am == AM_F64 {
                        v = self.inst(O_FPEXT, T_F64, 0, v, VNONE, VNONE);
                        t = T_F64;
                    } else if am == AM_VARARG && (ti.mty == T_F32 || ti.mty == T_I8 || ti.mty == T_I16) {
                        if ti.mty == T_F32 {
                            v = self.inst(O_FPEXT, T_F64, 0, v, VNONE, VNONE);
                            t = T_F64;
                        } else {
                            v = self.int_to(v, T_I32, Lower::signed(c, b.module, aty));
                            t = T_I32;
                        }
                    }
                }
            } else {
                let op = b.operand(opid);
                let pl = if op.kind == irc::OP_CONST {
                    irc::Place { base: 0, proj_start: 0, proj_len: 1, ty: TYPE_NONE }
                } else {
                    b.place(op.data)
                };
                if Lower::is_sysv_valist(c, b.module, aty) && op.kind != irc::OP_CONST {
                    v = self.operand_addr(c, b, opid, ti);
                } else if op.kind == irc::OP_MOVE && pl.proj_len == 0 && self.li[pl.base as usize].kind == LK_MEM && !self.escaped[pl.base as usize] && pl.base >= b.returns + b.args {
                    v = self.li[pl.base as usize].addr;
                } else {
                    v = self.new_slot(ti);
                    if op.kind != irc::OP_CONST && self.opt && ti.size > 0 && ti.size <= 32 {
                        let a = self.operand_addr(c, b, opid, ti);
                        if a == VNONE {
                            return false;
                        }
                        if !self.copy_small_agg(c, b.module, aty, v, a, ti, (a & VPARAM) == 0, false, true) {
                            self.memcpy(v, a, ti.size);
                        }
                    } else if !self.operand_into(c, b, opid, v, ti) {
                        return false;
                    }
                }
                t = self.param_sig(c, b.module, aty, ti);
            }
        }
        if v == VNONE {
            return self.fail("argument");
        }
        args.push(v);
        if t == T_I8 as u32 || t == T_I16 as u32 {
            let s = ast::pick(self.pmty != T_NONE, self.psgn, aty != TYPE_NONE && Lower::signed(c, b.module, aty));
            t |= ast::pick(s, SIG_SEXT, 0);
        }
        tys.push(t);
        return true;
    }

    pub(module) fn guarded_call(
        self: &mut Self,
        name: str,
        off: u32,
        vt: Value,
        tab: Value,
        th: Value,
        args: &Vector<Value>,
        tys: &Vector<u32>,
        nfixed: u32,
        variadic: bool,
        ti: TyI,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        dst: Value,
    ) Value {
        let out = if ti.cls == VC_MEM && dst == VNONE {
            self.new_slot(ti)
        } else {
            dst
        };
        let slot = if ti.cls == VC_SCALAR {
            self.new_slot(ti)
        } else {
            VNONE
        };
        let same = self.icmp(C_EQ, vt, tab);
        let bd = self.block();
        let bt = self.block();
        let bj = self.block();
        self.br(same, bd, bt);
        for k in 0..2 {
            self.b.begin(ast::pick(k == 0, bd, bt));
            let f = if k == 0 {
                th
            } else {
                self.load_tagged(T_PTR, vt, off, false, self.tag_of(T_PTR, false))
            };
            let r = self.emit_call(name, f, args, tys, nfixed, variadic, ti, c, m, t, out);
            if slot != VNONE {
                self.store(r, slot, 0, false);
            }
            self.jmp(bj);
        }
        self.b.begin(bj);
        return if slot != VNONE {
            self.load(ti.mty, slot, 0, false)
        } else {
            out
        };
    }

    pub(module) fn emit_call(
        self: &mut Self,
        name: str,
        fv: Value,
        args: &Vector<Value>,
        tys: &Vector<u32>,
        nfixed: u32,
        variadic: bool,
        ti: TyI,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        dst: Value,
    ) Value {
        let mut ret = T_NONE as u32;
        let mut all = replace(&mut self.ls.ct_all, Vector::<Value>::new());
        all.truncate(0);
        all.extend_copy(args);
        let mut out = VNONE;
        if ti.cls == VC_SCALAR {
            ret = ret_code(c, m, t, ti.mty);
        } else if ti.cls == VC_MEM {
            out = dst;
            if out == VNONE {
                out = self.new_slot(ti);
            }
            ret = AGG | self.layout_of(c, m, t, ti);
            all.push(out);
        }
        let sg = self.b.signature(tys[0..tys.len()], nfixed, variadic, ret);
        let at = self.b.pool_list(all[0..all.len()]);
        let rty = ast::pick(ti.cls == VC_SCALAR, ti.mty, T_NONE);
        let r = if fv != VNONE {
            self.inst(O_CALLIND, rty, all.len() as u16, fv, sg, at)
        } else {
            let k = self.sym(name, SK_FUNC);
            self.inst(O_CALL, rty, all.len() as u16, k, sg, at)
        };
        self.ls.ct_all = all;
        return ast::pick(ti.cls == VC_SCALAR, r, out);
    }
}
