// Wasm32 SIMD128 lowering and vector capability predicates.
import lir::ir as *;
import codegen::live as lv;
import target::wasm as w;
import target::wasmobj as wo;
import target::wasmabi as wa;
import ir::core as core;
import ast::ast as ast;
import target::wasmgen::core as *;
import target::wasmgen::inst as *;

extend Gen {
    pub(module) fn vdef(self: &mut Self, i: u32) u32 {
        let h = self.home[i as usize];
        if h == NONE {
            let _ = self.refuse("internal: a vector result without a home");
            return 0;
        }
        return h;
    }

    pub(module) fn ld_lane(self: &mut Self, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        let eb = type_bytes(lt, 4);
        let off = self.mhome(v) + k * eb;
        self.c.local(w::LOCAL_GET, self.fp);
        self.lane_load(lt, sg, raw, off);
    }

    fn lane_load(self: &mut Self, lt: u8, sg: bool, raw: bool, off: u32) {
        let eb = type_bytes(lt, 4);
        let al = log2u(eb);
        let op = if is_float(lt) && !raw {
            ast::pick(lt == T_F64, w::F64_LOAD, w::F32_LOAD)
        } else if eb == 1 {
            ast::pick(sg, w::I64_LOAD8_S, w::I64_LOAD8_U)
        } else if eb == 2 {
            ast::pick(sg, w::I64_LOAD16_S, w::I64_LOAD16_U)
        } else if eb == 4 {
            ast::pick(sg, w::I64_LOAD32_S, w::I64_LOAD32_U)
        } else {
            w::I64_LOAD
        };
        self.c.op(op);
        self.c.memarg(al, off);
    }

    pub(module) fn ld_lane_to(self: &mut Self, l: u32, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        self.ld_lane(v, k, lt, sg, raw);
        self.c.local(w::LOCAL_SET, l);
    }

    pub(module) fn st_lane(self: &mut Self, l: u32, d: u32, k: u32, lt: u8, raw: bool) {
        self.c.local(w::LOCAL_GET, self.fp);
        self.c.local(w::LOCAL_GET, l);
        self.lane_store(lt, raw, d + k * type_bytes(lt, 4));
    }

    fn lane_store(self: &mut Self, lt: u8, raw: bool, off: u32) {
        let eb = type_bytes(lt, 4);
        let op = if is_float(lt) && !raw {
            ast::pick(lt == T_F64, w::F64_STORE, w::F32_STORE)
        } else if eb == 1 {
            w::I64_STORE8
        } else if eb == 2 {
            w::I64_STORE16
        } else if eb == 4 {
            w::I64_STORE32
        } else {
            w::I64_STORE
        };
        self.c.op(op);
        self.c.memarg(log2u(eb), off);
    }

    fn get64(self: &mut Self, v: Value) {
        self.get(v);
        if wa::wtype(self.vt(v)) == w::I32 {
            self.c.op(w::I64_EXTEND_I32_U);
        }
    }

    // Lower a vector instruction either to native Wasm SIMD128 (`vinst`/`vop_reg`) or, when SIMD is
    // disabled or the vector exceeds 16 bytes, scalarized lane-by-lane against its shadow-stack home.
    pub(module) fn vector(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        if self.simd && op != O_VOP && self.vform(t) {
            return self.vinst(i, t);
        }
        if op == O_VOP {
            if self.simd && self.vop_form(t) {
                return self.vop_reg(i, t);
            }
            return self.refuse("an unlowered vector operation");
        }
        if op == O_SPLAT {
            let lt = lane_type(t.ty);
            let d = self.vdef(i);
            let l = if is_float(lt) {
                self.get(t.a);
                self.tmp(ast::pick(lt == T_F64, w::F64, w::F32))
            } else {
                self.get64(t.a);
                self.tmp(w::I64)
            };
            self.c.local(w::LOCAL_SET, l);
            for k in 0..lanes(t.ty) {
                self.st_lane(l, d, k, lt, false);
            }
            return true;
        }
        if op >= O_ADD && op <= O_NOT || op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            self.vec_arith(i, t);
            return true;
        }
        if op == O_MULHS || op == O_MULHU {
            self.vec_mulh(i, t);
            return true;
        }
        if op == O_VCMP {
            self.vcmp(i, t);
            return true;
        }
        if op == O_VINSERT {
            let lt = lane_type(t.ty);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..lanes(t.ty) {
                self.ld_lane(t.a, k, lt, false, true);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, true);
            }
            let l = if is_float(lt) {
                self.get(t.b);
                self.tmp(ast::pick(lt == T_F64, w::F64, w::F32))
            } else {
                self.get64(t.b);
                x
            };
            self.c.local(w::LOCAL_SET, l);
            self.st_lane(l, d, t.aux, lt, false);
            return true;
        }
        if op == O_VZIPLO || op == O_VZIPHI {
            let lt = lane_type(t.ty);
            let n = lanes(t.ty);
            let h = if op == O_VZIPHI {
                n / 2
            } else {
                0
            };
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n / 2 {
                self.ld_lane(t.a, h + k, lt, false, true);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, 2 * k, lt, true);
                self.ld_lane(t.b, h + k, lt, false, true);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, 2 * k + 1, lt, true);
            }
            return true;
        }
        if op == O_VMULW {
            let lt = lane_type(t.ty);
            let nl = lane_type(self.vt(t.a));
            let sg = (t.aux & MULW_SIGNED) != 0;
            let n = lanes(t.ty);
            let h = ast::pick((t.aux & MULW_HIGH) != 0, n, 0u32);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n {
                self.ld_lane(t.a, h + k, nl, sg, false);
                self.ld_lane(t.b, h + k, nl, sg, false);
                self.c.op(w::I64_MUL);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, false);
            }
            return true;
        }
        if op == O_VDOT {
            let lt = lane_type(t.ty);
            let nl = lane_type(self.vt(t.b));
            let sg = (t.aux & DOT_SIGNED) != 0;
            let n = lanes(t.ty);
            let g = lanes(self.vt(t.b)) / n;
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n {
                self.ld_lane(t.a, k, lt, false, false);
                for j in 0..g {
                    self.ld_lane(t.b, k * g + j, nl, sg, false);
                    self.ld_lane(t.c, k * g + j, nl, sg, false);
                    self.c.op(w::I64_MUL);
                    self.c.op(w::I64_ADD);
                }
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, false);
            }
            return true;
        }
        if op == O_VSUMW {
            let lt = lane_type(t.ty);
            let nl = lane_type(self.vt(t.b));
            let n = lanes(t.ty);
            let g = lanes(self.vt(t.b)) / n;
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            let zero = zero_vec(self.b(), t.a);
            for k in 0..n {
                if zero {
                    self.c.i64_const(0);
                } else {
                    self.ld_lane(t.a, k, lt, false, false);
                }
                for j in 0..g {
                    self.ld_lane(t.b, k * g + j, nl, false, false);
                    self.c.op(w::I64_ADD);
                }
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, false);
            }
            return true;
        }
        if op == O_VUNZIP {
            let lt = lane_type(t.ty);
            let n = lanes(t.ty);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n {
                let j = 2 * k + t.aux as u32;
                if j < n {
                    self.ld_lane(t.a, j, lt, false, true);
                } else {
                    self.ld_lane(t.b, j - n, lt, false, true);
                }
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, true);
            }
            return true;
        }
        if op == O_VSEL {
            let lt = lane_type(t.ty);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..lanes(t.ty) {
                self.ld_lane(t.b, k, lt, false, true);
                self.ld_lane(t.c, k, lt, false, true);
                self.c.op(w::I64_XOR);
                self.ld_lane(t.a, k, lt, false, true);
                self.c.op(w::I64_AND);
                self.ld_lane(t.c, k, lt, false, true);
                self.c.op(w::I64_XOR);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, true);
            }
            return true;
        }
        return self.refuse("a vector instruction the verifier rejects");
    }

    fn vcmp(self: &mut Self, i: u32, t: Inst) {
        let vt = self.vt(t.a);
        let lt = lane_type(vt);
        let ml = lane_type(mask_type(vt));
        let c = t.aux;
        let d = self.vdef(i);
        let x = self.tmp(w::I64);
        let fd = ast::pick(lt == T_F64, w::F64_EQ - w::F32_EQ, 0);
        let fo = fcmp_op(c);
        let sg = c >= C_SLT && c <= C_SGE;
        for k in 0..lanes(vt) {
            self.c.i64_const(0);
            if is_float(lt) {
                self.ld_lane(t.a, k, lt, false, false);
                self.ld_lane(t.b, k, lt, false, false);
                self.c.op(fo + fd);
            } else {
                self.ld_lane(t.a, k, lt, sg, false);
                self.ld_lane(t.b, k, lt, sg, false);
                self.c.op(CMP_OPS[c as usize] + (w::I64_EQ - w::I32_EQ));
            }
            self.c.op(w::I64_EXTEND_I32_U);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_SET, x);
            self.st_lane(x, d, k, ml, false);
        }
    }

    fn vec_arith(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let d = self.vdef(i);
        if is_float(lt) {
            let ft = ast::pick(lt == T_F64, w::F64, w::F32);
            let fd = ast::pick(lt == T_F64, w::F64_ADD - w::F32_ADD, 0);
            let fa = self.tmp(ft);
            for k in 0..n {
                self.ld_lane(t.a, k, lt, false, false);
                if op == O_FNEG {
                    self.c.op(ast::pick(lt == T_F64, w::F64_NEG, w::F32_NEG));
                } else if op == O_FSQRT {
                    self.c.op(ast::pick(lt == T_F64, w::F64_SQRT, w::F32_SQRT));
                } else {
                    self.ld_lane(t.b, k, lt, false, false);
                    self.c.op(w::F32_ADD + (op - O_FADD) + fd);
                }
                self.c.local(w::LOCAL_SET, fa);
                self.st_lane(fa, d, k, lt, false);
            }
            return;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM;
        let x = self.tmp(w::I64);
        for k in 0..n {
            if op == O_NEG {
                self.c.i64_const(0);
                self.ld_lane(t.a, k, lt, false, false);
                self.c.op(w::I64_SUB);
            } else if op == O_NOT {
                self.ld_lane(t.a, k, lt, false, false);
                self.c.i64_const(-1);
                self.c.op(w::I64_XOR);
            } else {
                self.ld_lane(t.a, k, lt, sg, false);
                self.ld_lane(t.b, k, lt, sg && op != O_ASHR, false);
                self.c.op(INT_OPS[(op - O_ADD) as usize] + (w::I64_ADD - w::I32_ADD));
            }
            self.c.local(w::LOCAL_SET, x);
            self.st_lane(x, d, k, lt, false);
        }
    }
}

const NOP: u32 = 0xFFFF;
const V_ADD: [u32; 4] = [0x6E, 0x8E, 0xAE, 0xCE];
const V_SUB: [u32; 4] = [0x71, 0x91, 0xB1, 0xD1];
const V_MUL: [u32; 4] = [NOP, 0x95, 0xB5, 0xD5];
const V_NEG: [u32; 4] = [0x61, 0x81, 0xA1, 0xC1];
const V_SHL: [u32; 4] = [0x6B, 0x8B, 0xAB, 0xCB];
pub(module) const V_SPLAT: [u32; 4] = [0x0F, 0x10, 0x11, 0x12];
const V_EXTRACT: [u32; 4] = [0x16, 0x19, 0x1B, 0x1D];
const V_REPLACE: [u32; 4] = [0x17, 0x1A, 0x1C, 0x1E];
const V_EQ: [u32; 4] = [0x23, 0x2D, 0x37, 0xD6];
const V_EXTMUL: [u32; 3] = [0x9C, 0xBC, 0xDC];
const V_DOT_I16: u32 = 0xBA;
const V_RELAXED_SWIZZLE: u32 = 0x100;
const V_LANESELECT: u32 = 0x109;
const V_EXTEND: [u32; 3] = [0x87, 0xA7, 0xC7];
const V_CMP: [u32; 10] = [0, 1, 2, 6, 4, 8, 3, 7, 5, 9];
const V_CMP64: [u32; 6] = [0, 1, 2, 4, 3, 5];

pub(module) const VL_SPLAT: u8 = 0;
pub(module) const VL_EXTRACT: u8 = 1;
const VL_REPLACE: u8 = 2;

pub(module) const fn vfit(t: u8) bool {
    let n = type_bytes(t, 4);
    return is_vec(t) && (n == 4 || n == 8 || n == 16);
}

const fn size_log(t: u8) u32 {
    return log2u(type_bytes(t, 4));
}

extend Gen {
    pub(module) fn vec_homes(self: &mut Self) {
        let b = self.b();
        let n = self.lv.end.len();
        let ni = b.insts.len();
        self.vreg.truncate(0);
        for x in 0..n {
            self.vreg.push(self.simd && vfit(self.xty(x as u32)));
        }
        if !self.simd {
            return;
        }
        let e0 = ni + b.blocks[0].param_start as usize;
        for k in 0..b.pool[b.sig as usize] as usize {
            if self.me.params[k].kind != wa::P_V128 {
                self.vreg[e0 + k] = false;
            }
        }
        for i in 0..ni {
            let t = b.insts[i];
            let op = t.op;
            if op == O_JMP || op == O_BR || op == O_SWITCH || op == O_LOAD || op == O_STORE || op == O_WCONST || op == O_VEXTRACT {
                continue;
            }
            if op == O_SELECT || op == O_BITCAST {
                if op == O_SELECT && vfit(t.ty) || op == O_BITCAST && self.cast_fits(t) {
                    continue;
                }
            } else if op == O_RET {
                if self.me.ret.kind == wa::P_V128 {
                    continue;
                }
            } else if op == O_CALL || op == O_CALLIND {
                self.call_homes(i as u32, t);
                continue;
            } else if op == O_VOP && self.vop_form(t) || (is_vec(t.ty) || op == O_VCMP) && op != O_VOP && op != O_VAARG && self.vform(
                t,
            ) {
                continue;
            }
            self.vreg[i] = false;
            lv::each_use(b, t, &mut self.uses);
            for k in 0..self.uses.len() {
                let x = self.vx(self.uses[k]);
                if x != NONE {
                    self.vreg[x as usize] = false;
                }
            }
        }
        for _ in 0..n + 1 {
            let mut changed = false;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.succ);
                for q in 0..self.succ.len() {
                    let e = self.succ[q];
                    let ps = ni as u32 + b.blocks[b.edge_target(e) as usize].param_start;
                    for j in 0..b.edge_nargs(e) {
                        let ax = self.vx(b.edge_arg(e, j));
                        if ax != NONE && self.vreg[ax as usize] != self.vreg[(ps + j) as usize] {
                            self.vreg[ax as usize] = false;
                            self.vreg[(ps + j) as usize] = false;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn call_homes(self: &mut Self, i: u32, t: Inst) {
        let b = self.b();
        let tpl = if t.op == O_CALL {
            self.intrinsic(t.a)
        } else {
            ""
        };
        wa::classify(b, t.b, ast::pick(tpl.len() != 0, 16u32, self.vregs), &mut self.cs);
        if self.cs.ret.kind != wa::P_V128 {
            self.vreg[i as usize] = false;
        }
        let np = b.pool[t.b as usize];
        for k in 0..np {
            let x = self.vx(b.pool[(t.c + k) as usize]);
            if x != NONE && (k >= self.cs.nfixed || self.cs.params[k as usize].kind != wa::P_V128) {
                self.vreg[x as usize] = false;
            }
        }
        if t.op == O_CALLIND {
            let x = self.vx(t.a);
            if x != NONE {
                self.vreg[x as usize] = false;
            }
        }
    }

    pub(module) fn sop(self: &mut Self, code: u32) {
        self.c.simd(code);
        self.obj().simd = true;
        if code >= 0x100 {
            self.obj().relaxed_simd = true;
        }
    }

    pub(module) fn vconst(self: &mut Self, lo: u64, hi: u64) {
        self.sop(w::V128_CONST);
        self.c.u64le(lo);
        self.c.u64le(hi);
    }

    fn shuffle(self: &mut Self, idx: &[u8; 16]) {
        self.sop(w::I8X16_SHUFFLE);
        for j in 0..16usize {
            self.c.byte(idx[j]);
        }
    }

    pub(module) fn vget(self: &mut Self, v: Value) {
        if !self.mem_v(v) {
            self.get(v);
            return;
        }
        let h = self.mhome(v);
        self.c.local(w::LOCAL_GET, self.fp);
        self.sop(w::V128_LOAD);
        self.c.memarg(4, h);
    }

    fn vget_one(self: &mut Self, v: Value) {
        self.vget(v);
        let l = if !self.mem_v(v) {
            self.plain_local(v)
        } else {
            NONE
        };
        if l != NONE {
            self.c.local(w::LOCAL_GET, l);
            return;
        }
        if self.v128_dummy == NONE {
            self.v128_dummy = self.new_local(w::V128);
        }
        self.c.local(w::LOCAL_GET, self.v128_dummy);
    }

    pub(module) fn vpre(self: &mut Self, i: u32) {
        if self.mem_x(i) && self.home[i as usize] != NONE {
            self.c.local(w::LOCAL_GET, self.fp);
        }
    }

    pub(module) fn vpost(self: &mut Self, i: u32) {
        if !self.mem_x(i) {
            self.put(i);
        } else if self.home[i as usize] == NONE {
            self.c.op(w::DROP);
        } else {
            self.sop(w::V128_STORE);
            self.c.memarg(4, self.home[i as usize]);
        }
    }

    pub(module) fn lane_op(self: &mut Self, kind: u8, lt: u8) {
        let code = if is_float(lt) {
            let f = ast::pick(lt == T_F64, 1u32, 0);
            if kind == VL_SPLAT {
                0x13 + f
            } else {
                0x1F + 2 * f + (kind - VL_EXTRACT) as u32
            }
        } else {
            let k = size_log(lt) as usize;
            if kind == VL_SPLAT {
                V_SPLAT[k]
            } else if kind == VL_EXTRACT {
                V_EXTRACT[k]
            } else {
                V_REPLACE[k]
            }
        };
        self.sop(code);
    }

    pub(module) const fn vform(self: &Self, t: Inst) bool {
        let op = t.op;
        if op >= O_SEXT && op <= O_UITOFP {
            return self.conv_form(t);
        }
        if op == O_VCMP {
            return vfit(self.vt(t.a));
        }
        if !vfit(t.ty) {
            return false;
        }
        if op == O_ADD || op == O_SUB || op == O_MUL || op >= O_AND && op <= O_XOR || op == O_NEG || op == O_NOT || op == O_VSUMW {
            return true;
        }
        if op == O_VMULW {
            return vfit(self.vt(t.a));
        }
        if op == O_VDOT {
            let eb = type_bytes(lane_type(self.vt(t.b)), 8);
            return type_bytes(lane_type(t.ty), 8) == 4 && (eb == 1 || eb == 2 && (t.aux & DOT_SIGNED) != 0);
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            return self.uniform(t.b);
        }
        if op == O_MULHS || op == O_MULHU {
            return lane_type(t.ty) != T_I64;
        }
        return op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_SPLAT || op == O_VSEL || op == O_VINSERT || op == O_VZIPLO || op == O_VZIPHI || op == O_VUNZIP;
    }

    const fn uniform(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let b = self.b();
        let t = b.insts[v as usize];
        if t.op == O_SPLAT {
            return true;
        }
        if t.op != O_WCONST || t.b != 2 || b.words[t.a as usize] != b.words[t.a as usize + 1] {
            return false;
        }
        let lb = type_bits(lane_type(t.ty), 4) as u64;
        let x = b.words[t.a as usize];
        return lb == 64 || (x >> lb | x << 64 - lb) == x;
    }

    fn shift_count(self: &mut Self, v: Value, lt: u8) {
        let t = self.b().insts[v as usize];
        if t.op == O_WCONST {
            self.c.i32_const((self.b().words[t.a as usize] & 0x3F) as i32);
            return;
        }
        self.vget(v);
        self.lane_op(VL_EXTRACT, lt);
        self.c.byte(0);
        if lt == T_I64 {
            self.c.op(w::I32_WRAP_I64);
        }
    }

    fn vinst(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        if op >= O_SEXT && op <= O_UITOFP {
            self.vconv(i, t);
            return true;
        }
        self.vpre(i);
        self.vpush(i, t);
        self.vpost(i);
        return true;
    }

    // Evaluate one SIMD128 vector instruction `t` onto the Wasm operand stack (caller frames with `vpre`/`vpost`),
    // handling comparisons, shuffles, widening sums/dot products (using relaxed-simd when enabled), and arithmetic.
    pub(module) fn vpush(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let lt = lane_type(t.ty);
        let k = size_log(lt) as usize;
        let mut idx: [u8; 16] = [0; 16];
        if op == O_VCMP {
            self.vcmp_reg(t);
        } else if op == O_SPLAT {
            self.get(t.a);
            self.lane_op(VL_SPLAT, lt);
        } else if op == O_VINSERT {
            self.vget(t.a);
            self.get(t.b);
            self.lane_op(VL_REPLACE, lt);
            self.c.byte(t.aux as u8);
        } else if op == O_VSEL {
            self.vget(t.b);
            self.vget(t.c);
            self.vget(t.a);
            let mt = self.vt(t.a);
            if self.p().cpu_of(self.b()).relaxed && is_int(lane_type(mt)) && lane_mask(self.b(), t.a, lv::MASK_DEPTH) {
                self.sop(V_LANESELECT + type_bytes(lane_type(mt), 4).trailing_zeros() as u32);
            } else {
                self.sop(0x52);
            }
        } else if op == O_VZIPLO || op == O_VZIPHI || op == O_VUNZIP {
            let eb = type_bytes(lt, 4);
            let n = lanes(t.ty);
            let nr = 16 / eb;
            let h = ast::pick(op == O_VZIPHI, n / 2, 0);
            for j in 0..16u32 {
                let ln = j / eb;
                let s2 = 2 * ln + t.aux as u32;
                let src = if op != O_VUNZIP {
                    (ln & 1) * nr + h + ln / 2
                } else if s2 < n {
                    s2
                } else {
                    ast::pick(s2 < 2 * n, nr + s2 - n, 0)
                };
                idx[j as usize] = (src * eb + j % eb) as u8;
            }
            self.vget(t.a);
            self.vget(t.b);
            self.shuffle(&idx);
        } else if op == O_VSUMW && zero_vec(self.b(), t.a) {
            self.vsum_pairs(t.b, lane_type(self.vt(t.b)), lt);
        } else if op == O_VSUMW {
            self.vget(t.a);
            self.vsum_pairs(t.b, lane_type(self.vt(t.b)), lt);
            self.sop(V_ADD[k]);
        } else if op == O_VDOT {
            let eb = type_bytes(lane_type(self.vt(t.b)), 4);
            let sg = (t.aux & DOT_SIGNED) != 0;
            let zero = zero_vec(self.b(), t.a);
            if eb == 2 {
                if !zero {
                    self.vget(t.a);
                }
                self.vget(t.b);
                self.vget(t.c);
                self.sop(V_DOT_I16);
                if !zero {
                    self.sop(V_ADD[k]);
                }
            } else {
                let (cb, kb) = const_byte_vec(self.b(), t.b);
                let (cc, kc) = const_byte_vec(self.b(), t.c);
                let b_i7 = cb && kb <= 127;
                let c_i7 = cc && kc <= 127;
                if sg && self.p().cpu_of(self.b()).relaxed && (b_i7 || c_i7) {
                    let (sv, kv) = if c_i7 {
                        (t.b, t.c)
                    } else {
                        (t.c, t.b)
                    };
                    self.vget(sv);
                    self.vget(kv);
                    self.vget(t.a);
                    self.sop(0x113);
                } else if cb && kb == 1 || cc && kc == 1 {
                    let xv = if cb && kb == 1 {
                        t.c
                    } else {
                        t.b
                    };
                    if !zero {
                        self.vget(t.a);
                    }
                    self.vget(xv);
                    self.sop(ast::pick(sg, 0x7Cu32, 0x7D));
                    self.sop(ast::pick(sg, 0x7Eu32, 0x7F));
                    if !zero {
                        self.sop(V_ADD[k]);
                    }
                } else {
                    let u = ast::pick(!sg, 2u32, 0);
                    let pa = ast::pick(sg, 0x7Eu32, 0x7F);
                    let lo = self.tmp(w::V128);
                    let hi = self.tmp(w::V128);
                    self.vget(t.b);
                    self.vget(t.c);
                    self.sop(V_EXTMUL[0] + u);
                    self.sop(pa);
                    self.c.local(w::LOCAL_SET, lo);
                    self.vget(t.b);
                    self.vget(t.c);
                    self.sop(V_EXTMUL[0] + u + 1);
                    self.sop(pa);
                    self.c.local(w::LOCAL_SET, hi);
                    if !zero {
                        self.vget(t.a);
                    }
                    let even: [u8; 16] = [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27];
                    let odd: [u8; 16] = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31];
                    self.c.local(w::LOCAL_GET, lo);
                    self.c.local(w::LOCAL_GET, hi);
                    self.shuffle(&even);
                    self.c.local(w::LOCAL_GET, lo);
                    self.c.local(w::LOCAL_GET, hi);
                    self.shuffle(&odd);
                    self.sop(V_ADD[k]);
                    if !zero {
                        self.sop(V_ADD[k]);
                    }
                }
            }
        } else if op == O_VMULW {
            self.vget(t.a);
            self.vget(t.b);
            self.sop(
                V_EXTMUL[k - 1] + ast::pick((t.aux & MULW_SIGNED) == 0, 2u32, 0) + ast::pick(
                    (t.aux & MULW_HIGH) != 0,
                    1u32,
                    0,
                ),
            );
        } else if op == O_MULHS || op == O_MULHU {
            let u = ast::pick(op == O_MULHU, 2u32, 0);
            let eb = 1u32 << k as u32;
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EXTMUL[k] + u);
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EXTMUL[k] + u + 1);
            for j in 0..16u32 {
                idx[j as usize] = (j / eb * 2 * eb + eb + j % eb) as u8;
            }
            self.shuffle(&idx);
        } else if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            let f = lt == T_F64;
            let swap = (op == O_FADD || op == O_FMUL) && self.swap_reads(t.a, t.b);
            self.vget(ast::pick(swap, t.b, t.a));
            if op == O_FNEG {
                self.sop(ast::pick(f, 0xEDu32, 0xE1));
            } else if op == O_FSQRT {
                self.sop(ast::pick(f, 0xEFu32, 0xE3));
            } else {
                self.vget(ast::pick(swap, t.a, t.b));
                self.sop(ast::pick(f, 0xF0u32, 0xE4) + (op - O_FADD) as u32);
            }
        } else if op == O_NOT {
            self.vget(t.a);
            self.sop(0x4D);
        } else if op == O_NEG {
            self.vget(t.a);
            self.sop(V_NEG[k]);
        } else if op >= O_SHL && op <= O_ASHR {
            self.vget(t.a);
            self.shift_count(t.b, lt);
            self.sop(V_SHL[k] + ast::pick(op == O_SHL, 0, ast::pick(op == O_ASHR, 1u32, 2)));
        } else if op == O_MUL && k == 0 {
            self.vmul_i8x16(t.a, t.b);
        } else if op == O_OR || op == O_XOR {
            let (mask, tv, fv) = if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.lv.pfold[t.a as usize] && self.lv.pfold[t.b as usize] && !self.lv.sunk[t.a as usize] && !self.lv.sunk[t.b as usize] {
                lv::vec_bitselect_of(self.b(), t)
            } else {
                (VNONE, VNONE, VNONE)
            };
            if mask != VNONE {
                self.vget(tv);
                self.vget(fv);
                self.vget(mask);
                self.sop(0x52);
            } else {
                let swap = (t.b & (VPARAM | VFLAG)) == 0 && t.b + 1 == i;
                self.vget(ast::pick(swap, t.b, t.a));
                self.vget(ast::pick(swap, t.a, t.b));
                self.sop(ast::pick(op == O_OR, 0x50u32, 0x51u32));
            }
        } else {
            let swap = op != O_SUB && (t.b & (VPARAM | VFLAG)) == 0 && t.b + 1 == i;
            self.vget(ast::pick(swap, t.b, t.a));
            self.vget(ast::pick(swap, t.a, t.b));
            let code = if op == O_ADD {
                V_ADD[k]
            } else if op == O_SUB {
                V_SUB[k]
            } else if op == O_MUL {
                V_MUL[k]
            } else if op == O_AND {
                0x4Eu32
            } else if op == O_OR {
                0x50u32
            } else {
                0x51u32
            };
            self.sop(code);
        }
    }

    fn vcmp_reg(self: &mut Self, t: Inst) {
        let lt = lane_type(self.vt(t.a));
        let c = t.aux;
        if is_float(lt) {
            self.vget(t.a);
            self.vget(t.b);
            let off = (fcmp_op(c) - w::F32_EQ) as u32;
            self.sop(ast::pick(lt == T_F64, 0x47u32, 0x41) + off);
            return;
        }
        let k = size_log(lt) as usize;
        if lt != T_I64 {
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EQ[k] + V_CMP[c as usize]);
            return;
        }
        let un = c >= C_ULT;
        let sc = if un {
            c - 4
        } else {
            c
        };
        self.vget(t.a);
        if un {
            self.vconst(1u64 << 63, 1u64 << 63);
            self.sop(0x51);
        }
        self.vget(t.b);
        if un {
            self.vconst(1u64 << 63, 1u64 << 63);
            self.sop(0x51);
        }
        self.sop(V_EQ[3] + V_CMP64[sc as usize]);
    }

    fn vsum_pairs(self: &mut Self, v: Value, nl: u8, lt: u8) {
        self.vget(v);
        let mut eb = type_bytes(nl, 4);
        while eb < type_bytes(lt, 4) {
            if eb == 1 {
                self.sop(0x7D);
            } else if eb == 2 {
                self.sop(0x7F);
            } else {
                self.vsum_u32_to_u64();
            }
            eb *= 2;
        }
    }

    pub(module) fn emit_call_indirect(self: &mut Self, callee: Value, is_tail: bool) {
        wa::encode(&self.cs, &mut self.enc);
        let ty = self.obj().type_index(&self.enc);
        self.get(callee);
        if self.table_sym == NONE {
            self.table_sym = self.obj().sym("__indirect_function_table", wo::K_TABLE);
            self.obj().syms.index_mut(self.table_sym as usize).flags = wo::F_UNDEFINED | wo::F_NO_STRIP;
        }
        if is_tail {
            self.epilogue();
            self.obj().tail_call = true;
            self.c.op(w::RETURN_CALL_INDIRECT);
        } else {
            self.c.op(w::CALL_INDIRECT);
        }
        self.reloc(w::R_TYPE_INDEX_LEB, ty, 0);
        self.c.uleb5(ty);
        self.reloc(w::R_TABLE_NUMBER_LEB, self.table_sym, 0);
        self.c.uleb5(0);
    }

    fn vsum_u32_to_u64(self: &mut Self) {
        let x = self.tmp(w::V128);
        self.c.local(w::LOCAL_TEE, x);
        self.vconst(0xFFFFFFFF, 0xFFFFFFFF);
        self.sop(0x4E);
        self.c.local(w::LOCAL_GET, x);
        self.c.i32_const(32);
        self.sop(V_SHL[3] + 2);
        self.sop(V_ADD[3]);
    }

    fn vmul_i8x16(self: &mut Self, a: Value, b: Value) {
        let x = self.vlocal(a);
        let z = self.vlocal(b);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, z);
        self.sop(V_EXTMUL[0] + 2);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, z);
        self.sop(V_EXTMUL[0] + 3);
        let mut idx: [u8; 16] = [0; 16];
        for j in 0..16u32 {
            idx[j as usize] = (2 * j) as u8;
        }
        self.shuffle(&idx);
    }

    pub(module) const fn cast_fits(self: &Self, t: Inst) bool {
        let from = self.vt(t.a);
        let n = type_bytes(t.ty, 4);
        if n != type_bytes(from, 4) || !vfit(t.ty) && !vfit(from) {
            return false;
        }
        let other = ast::pick(vfit(t.ty), from, t.ty);
        return is_vec(other) || other == T_I128 || is_float(other) || other == T_I32 || other == T_I64;
    }

    const fn conv_form(self: &Self, t: Inst) bool {
        return conv_form_of(self.b(), t);
    }

    fn vext_low(self: &mut Self, v: Value, fl: u8, sg: bool, te: u32) {
        let mut e = type_bytes(fl, 4);
        if !self.mem_v(v) || type_bytes(self.vt(v), 4) != 8 || e >= te {
            self.vget(v);
        } else {
            self.c.local(w::LOCAL_GET, self.fp);
            self.sop(1 + 2 * log2u(e) + ast::pick(sg, 0u32, 1));
            self.c.memarg(3, self.mhome(v));
            e *= 2;
        }
        while e < te {
            self.sop(V_EXTEND[log2u(e) as usize] + ast::pick(sg, 0u32, 2));
            e *= 2;
        }
    }

    fn vconv(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let st = self.vt(t.a);
        let fl = lane_type(st);
        let fb = type_bytes(st, 4);
        let tb = type_bytes(t.ty, 4);
        let fe = type_bytes(fl, 4);
        let te = type_bytes(lane_type(t.ty), 4);
        let sg = op == O_SEXT || op == O_SITOFP || op == O_FPTOSI;
        let mut idx: [u8; 16] = [0; 16];
        if tb == 32 {
            let h = self.home[i as usize];
            if h == NONE {
                return;
            }
            let x = self.vlocal(t.a);
            for j in 0..16u32 {
                idx[j as usize] = (8 + j % 8) as u8;
            }
            for half in 0..2u32 {
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.local(w::LOCAL_GET, x);
                if op == O_SEXT || op == O_ZEXT {
                    self.sop(V_EXTEND[log2u(fe) as usize] + half + ast::pick(sg, 0u32, 2));
                } else {
                    if half == 1 {
                        self.c.local(w::LOCAL_GET, x);
                        self.shuffle(&idx);
                    }
                    self.sop(
                        if op == O_FPEXT {
                            0x5Fu32
                        } else {
                            ast::pick(sg, 0xFEu32, 0xFF)
                        },
                    );
                }
                self.sop(w::V128_STORE);
                self.c.memarg(4, h + 16 * half);
            }
            return;
        }
        self.vpre(i);
        if fb == 32 {
            let h = self.mhome(t.a);
            for half in 0..2u32 {
                self.c.local(w::LOCAL_GET, self.fp);
                self.sop(w::V128_LOAD);
                self.c.memarg(4, h + 16 * half);
                if op == O_FPTRUNC {
                    self.sop(0x5E);
                } else if op != O_TRUNC {
                    self.sop(ast::pick(sg, 0xFCu32, 0xFD));
                }
            }
            for j in 0..16u32 {
                idx[j as usize] = if op == O_TRUNC {
                    (j / te * fe + j % te) as u8
                } else {
                    (j + ast::pick(j >= 8, 8u32, 0)) as u8
                };
            }
            self.shuffle(&idx);
        } else if op == O_SEXT || op == O_ZEXT {
            self.vext_low(t.a, fl, sg, te);
        } else if op == O_TRUNC {
            self.vget_one(t.a);
            for j in 0..16u32 {
                idx[j as usize] = (j / te % (16 / fe) * fe + j % te) as u8;
            }
            self.shuffle(&idx);
        } else if op == O_FPEXT {
            self.vget(t.a);
            self.sop(0x5F);
        } else if op == O_FPTRUNC {
            self.vget(t.a);
            self.sop(0x5E);
        } else if op == O_SITOFP || op == O_UITOFP {
            if te == 8 && fe == 8 {
                // Exact single-rounding 64-bit int -> f64 via 32-bit magic-exponent split (2^52 and 2^84 biases).
                let x = self.vlocal(t.a);
                self.c.local(w::LOCAL_GET, x);
                self.c.i32_const(32);
                self.sop(V_SHL[3] + 2);
                if sg {
                    self.vconst(0x0000000080000000, 0x0000000080000000);
                    self.sop(0x51);
                }
                self.vconst(0x4530000000000000, 0x4530000000000000);
                self.sop(0x50);
                let bias: u64 = ast::pick(sg, 0x4530000080100000u64, 0x4530000000100000);
                self.vconst(bias, bias);
                self.sop(0xF1);
                self.c.local(w::LOCAL_GET, x);
                self.vconst(0x00000000FFFFFFFF, 0x00000000FFFFFFFF);
                self.sop(0x4E);
                self.vconst(0x4330000000000000, 0x4330000000000000);
                self.sop(0x50);
                self.sop(0xF0);
            } else if te == 8 {
                self.vget(t.a);
                self.sop(ast::pick(sg, 0xFEu32, 0xFF));
            } else {
                self.vext_low(t.a, fl, sg, 4);
                self.sop(ast::pick(sg, 0xFAu32, 0xFB));
            }
        } else {
            self.vget(t.a);
            self.sop(ast::pick(fe == 8, ast::pick(sg, 0xFCu32, 0xFD), ast::pick(sg, 0xF8u32, 0xF9)));
        }
        self.vpost(i);
    }
}

const V_MIN: [u32; 3] = [0x76, 0x96, 0xB6];
const V_SAT: [u32; 2] = [0x6F, 0x8F];

extend Gen {
    fn vlocal(self: &mut Self, v: Value) u32 {
        let x = self.vx(v);
        if !self.mem_v(v) && x != NONE && self.local_of[x as usize] != NONE {
            return self.local_of[x as usize];
        }
        let l = self.tmp(w::V128);
        self.vget(v);
        self.c.local(w::LOCAL_SET, l);
        return l;
    }

    const fn cast_inst(self: &Self, t: Inst) Inst {
        return cast_inst_of(self.b(), t);
    }

    const fn vop_form(self: &Self, t: Inst) bool {
        return vop_form_of(self.p().cpu_of(self.b()), self.b(), t);
    }

    // Lower `SIMD_LOAD_MASKED_PTR` / `SIMD_STORE_MASKED_PTR` to Wasm SIMD128: folds constant full or
    // 4/8/12-byte prefix masks into wide loads/stores, and guards dynamic masks with per-lane `if` blocks.
    fn vmask_reg(self: &mut Self, i: u32, t: Inst) {
        let b = self.b();
        let store = (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32;
        let vv = b.pool[t.a as usize + 2];
        let vt = self.vt(vv);
        let n = lanes(vt);
        let eb = type_bytes(lane_type(vt), 4);
        let nb = type_bytes(vt, 4);
        let lane = log2u(eb);
        let mv = b.pool[t.a as usize + 1];
        let mut km: u64 = 0;
        let known = self.const_of(mv, &mut km);
        let full = trunc_to(~0u64, n);
        let p = self.tmp(w::I32);
        self.get(b.pool[t.a as usize]);
        self.c.local(w::LOCAL_SET, p);
        if known {
            km = trunc_to(km, n);
            let every = km == full;
            let ones = km.count_ones() as u32;
            let pb = ones * eb;
            let prefix = km != 0 && !every && km == (1u64 << ones as u64) - 1 && (pb == 4 || pb == 8 || pb == 12);
            if store {
                if km == 0 {
                    return;
                }
                let l = self.vlocal(vv);
                if every && nb == 16 {
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(w::V128_STORE);
                    self.c.memarg(0, 0);
                    return;
                }
                if every && nb == 8 || prefix && (pb == 8 || pb == 12) {
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(0x58 + 3);
                    self.c.memarg(0, 0);
                    self.c.byte(0);
                    if prefix && pb == 12 {
                        self.c.local(w::LOCAL_GET, p);
                        self.c.local(w::LOCAL_GET, l);
                        self.sop(0x58 + 2);
                        self.c.memarg(0, 8);
                        self.c.byte(2);
                    }
                    return;
                }
                if prefix && pb == 4 {
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(0x58 + 2);
                    self.c.memarg(0, 0);
                    self.c.byte(0);
                    return;
                }
                for k in 0..n {
                    if (km >> k as u64 & 1) == 0 {
                        continue;
                    }
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(0x58 + lane);
                    self.c.memarg(0, k * eb);
                    self.c.byte(k as u8);
                }
                return;
            }
            self.vpre(i);
            if km == 0 {
                self.vget(vv);
            } else if every && nb == 16 {
                self.c.local(w::LOCAL_GET, p);
                self.sop(w::V128_LOAD);
                self.c.memarg(0, 0);
            } else if every && nb == 8 || prefix && (pb == 8 || pb == 12) {
                if prefix && pb == 12 {
                    self.c.local(w::LOCAL_GET, p);
                }
                self.c.local(w::LOCAL_GET, p);
                self.vget(vv);
                self.sop(0x54 + 3);
                self.c.memarg(0, 0);
                self.c.byte(0);
                if prefix && pb == 12 {
                    self.sop(0x54 + 2);
                    self.c.memarg(0, 8);
                    self.c.byte(2);
                }
            } else if prefix && pb == 4 {
                self.c.local(w::LOCAL_GET, p);
                self.vget(vv);
                self.sop(0x54 + 2);
                self.c.memarg(0, 0);
                self.c.byte(0);
            } else {
                for _ in 0..ones {
                    self.c.local(w::LOCAL_GET, p);
                }
                self.vget(vv);
                for k in 0..n {
                    if (km >> k as u64 & 1) != 0 {
                        self.sop(0x54 + lane);
                        self.c.memarg(0, k * eb);
                        self.c.byte(k as u8);
                    }
                }
            }
            self.vpost(i);
            return;
        }
        let m = self.tmp(w::I32);
        self.get(mv);
        if self.vt(mv) == T_I64 {
            self.c.op(w::I32_WRAP_I64);
        }
        self.c.local(w::LOCAL_SET, m);
        if store {
            let l = self.vlocal(vv);
            for k in 0..n {
                self.c.local(w::LOCAL_GET, m);
                self.c.i32_const((1u32 << k) as i32);
                self.c.op(w::I32_AND);
                self.c.op(w::IF);
                self.c.op(w::BLOCK_EMPTY);
                self.c.local(w::LOCAL_GET, p);
                self.c.local(w::LOCAL_GET, l);
                self.sop(0x58 + lane);
                self.c.memarg(0, k * eb);
                self.c.byte(k as u8);
                self.c.op(w::END);
            }
            return;
        }
        self.vpre(i);
        let acc = self.tmp(w::V128);
        self.vget(vv);
        self.c.local(w::LOCAL_SET, acc);
        for k in 0..n {
            self.c.local(w::LOCAL_GET, m);
            self.c.i32_const((1u32 << k) as i32);
            self.c.op(w::I32_AND);
            self.c.op(w::IF);
            self.c.op(w::BLOCK_EMPTY);
            self.c.local(w::LOCAL_GET, p);
            self.c.local(w::LOCAL_GET, acc);
            self.sop(0x54 + lane);
            self.c.memarg(0, k * eb);
            self.c.byte(k as u8);
            self.c.local(w::LOCAL_SET, acc);
            self.c.op(w::END);
        }
        self.c.local(w::LOCAL_GET, acc);
        self.vpost(i);
    }

    // Lower `O_VOP` SIMD intrinsics (casts, masked loads/stores, scalar shifts, bitmask comparisons,
    // reductions, compress/expand LUT swizzles, permutes, FMA, bswap, popcnt, and binary idioms) to SIMD128.
    fn vop_reg(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.b();
        let code = (t.aux & VOP_CODE) as u32;
        let sg = (t.aux & VOP_SIGNED) != 0;
        let a = b.pool[t.a as usize];
        if code == core::OP_CAST {
            self.vconv(i, self.cast_inst(t));
            return true;
        }
        if code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 || code == core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 {
            self.vmask_reg(i, t);
            return true;
        }
        let lt = lane_type(self.vt(a));
        let k = size_log(lt) as usize;
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            self.vpre(i);
            self.vget(a);
            self.get(b.pool[t.a as usize + 1]);
            if self.vt(b.pool[t.a as usize + 1]) == T_I64 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.sop(V_SHL[k] + ast::pick(code == core::OP_SHL_SCALAR, 0, ast::pick(sg, 1u32, 2)));
            self.vpost(i);
            return true;
        }
        let c = core::op_simd_code(code) as u8;
        let rule = core::simd_op(c).rule;
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE && !is_vec(t.ty) {
            let (cc, p, q) = mask_cmp_of(b, t).unwrap();
            if cc == C_SLT && zero_vec(b, q) {
                self.vget(p);
            } else {
                self.vcmp_reg(Inst { op: O_VCMP, ty: mask_type(self.vt(p)), aux: cc, a: p, b: q, c: VNONE });
            }
            self.sop(0x64 + 0x20 * k as u32);
            if t.ty == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
            }
            self.put(i);
            return true;
        }
        if c >= core::SIMD_OVF_ADD && c <= core::SIMD_OVF_MUL && !is_vec(t.ty) {
            self.vovf_reg(i, c, a, b.pool[t.a as usize + 1], lt, sg);
            return true;
        }
        if c == core::SIMD_DOT {
            self.vdot_reg(i, a, b.pool[t.a as usize + 1], lt, sg);
            return true;
        }
        if rule == core::SR_REDUCE {
            self.vreduce_reg(i, c, a, lt, sg);
            return true;
        }
        if rule == core::SR_MASKED {
            let n = lanes(t.ty);
            let eb = type_bytes(lane_type(t.ty), 4);
            let sym = self.ce_lut(c == core::SIMD_COMPRESS, n, eb);
            let idx = self.tmp(w::V128);
            self.vpre(i);
            self.data_addr(sym, 0);
            self.get(a);
            if self.vt(a) == T_I64 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.c.i32_const(((1u32 << n) - 1) as i32);
            self.c.op(w::I32_AND);
            self.c.i32_const(4);
            self.c.op(w::I32_SHL);
            self.c.op(w::I32_ADD);
            self.sop(w::V128_LOAD);
            self.c.memarg(4, 0);
            self.c.local(w::LOCAL_SET, idx);
            self.vget(b.pool[t.a as usize + 2]);
            self.vget(b.pool[t.a as usize + 1]);
            self.c.local(w::LOCAL_GET, idx);
            self.sop(w::I8X16_SWIZZLE);
            self.c.local(w::LOCAL_GET, idx);
            self.c.i32_const(7);
            self.sop(V_SHL[0] + 1);
            self.sop(0x52);
            self.vpost(i);
            return true;
        }
        if rule == core::SR_INDEX && type_bytes(t.ty, 4) == 32 && type_bytes(self.vt(a), 4) == 32 {
            let hd = self.mhome(i);
            let t0 = self.tmp(w::V128);
            self.vindex32_half(t, lt, 0);
            self.c.local(w::LOCAL_SET, t0);
            self.c.local(w::LOCAL_GET, self.fp);
            self.vindex32_half(t, lt, 1);
            self.sop(w::V128_STORE);
            self.c.memarg(4, hd + 16);
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.local(w::LOCAL_GET, t0);
            self.sop(w::V128_STORE);
            self.c.memarg(4, hd);
            return true;
        }
        self.vpre(i);
        if c == core::SIMD_SWIZZLE_ZERO && t.c == VNONE {
            let ix = b.pool[t.a as usize + 1];
            self.vget(a);
            self.vget(ix);
            self.sop(
                ast::pick(self.p().cpu_of(self.b()).relaxed && small_bytes(b, ix), V_RELAXED_SWIZZLE, w::I8X16_SWIZZLE),
            );
            self.vpost(i);
            return true;
        }
        if rule == core::SR_INDEX {
            if type_bytes(self.vt(a), 4) == 32 {
                self.vindex32_reg(t, lt);
                self.vpost(i);
                return true;
            }
            let eb = type_bytes(lt, 4);
            let n = lanes(self.vt(a));
            let cnt = b.pool[t.c as usize];
            let mut idx: [u8; 16] = [0; 16];
            let mut idx3: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                let x = if j / eb < cnt {
                    b.pool[(t.c + 1 + j / eb) as usize]
                } else {
                    0
                };
                let y = ast::pick(x < 2 * n, x, 0);
                idx[j as usize] = (ast::pick(y < n, y, 16 / eb + y - n) * eb + j % eb) as u8;
                idx3[j as usize] = if x < 2 * n {
                    j as u8
                } else {
                    (16 + (x - 2 * n) * eb + j % eb) as u8
                };
            }
            if t.b >= 2 {
                self.vget(a);
                self.vget(b.pool[t.a as usize + 1]);
            } else {
                self.vget_one(a);
            }
            self.shuffle(&idx);
            if t.b == 3 {
                self.vget(b.pool[t.a as usize + 2]);
                self.shuffle(&idx3);
            }
        } else if rule == core::SR_BITCAST {
            self.vget(a);
        } else if rule == core::SR_HALF {
            if c == core::SIMD_LOW_HALF {
                self.vget(a);
            } else {
                let hb = type_bytes(t.ty, 4);
                let mut idx: [u8; 16] = [0; 16];
                for j in 0..16u32 {
                    idx[j as usize] = ast::pick(j < hb, hb + j, 0) as u8;
                }
                self.vget_one(a);
                self.shuffle(&idx);
            }
        } else if rule == core::SR_CONCAT {
            let hb = type_bytes(self.vt(a), 4);
            let mut idx: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                idx[j as usize] = if j < hb {
                    j as u8
                } else if j < 2 * hb {
                    (16 + j - hb) as u8
                } else {
                    0
                };
            }
            self.vget(a);
            self.vget(b.pool[t.a as usize + 1]);
            self.shuffle(&idx);
        } else if c == core::SIMD_FMA {
            self.vget(a);
            self.vget(b.pool[t.a as usize + 1]);
            self.vget(b.pool[t.a as usize + 2]);
            self.sop(ast::pick(lt == T_F64, 0x107u32, 0x105));
        } else if c == core::SIMD_BSWAP {
            let eb = type_bytes(lt, 4);
            let mut idx: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                idx[j as usize] = (j / eb * eb + eb - 1 - j % eb) as u8;
            }
            self.vget_one(a);
            self.shuffle(&idx);
        } else if c == core::SIMD_POPCNT {
            let eb = type_bytes(lt, 4);
            self.vget(a);
            self.sop(w::I8X16_POPCNT);
            if eb >= 2 {
                self.sop(w::I16X8_EXTADD_PAIRWISE_I8X16_U);
            }
            if eb >= 4 {
                self.sop(w::I32X4_EXTADD_PAIRWISE_I16X8_U);
            }
            if eb == 8 {
                self.vsum_u32_to_u64();
            }
        } else if c == core::SIMD_DOT4_ADD {
            self.vdot4_add(a, b.pool[t.a as usize + 1], b.pool[t.a as usize + 2], sg, (t.aux & VOP_DSIGNED) != 0);
        } else {
            let y = if t.b == 2 {
                b.pool[t.a as usize + 1]
            } else {
                VNONE
            };
            self.vec_rule(c, a, y, lt, sg, (t.aux & VOP_NUMBER) != 0);
        }
        self.vpost(i);
        return true;
    }

    fn vec_rule(self: &mut Self, c: u8, a: Value, y: Value, lt: u8, sg: bool, number: bool) {
        let k = size_log(lt) as usize;
        let f = ast::pick(lt == T_F64, 1u32, 0);
        if is_float(lt) && (c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM) {
            self.float_minmax(c, a, y, lt == T_F64, number);
            return;
        }
        if c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_ABS_DIFF {
            let x = self.vlocal(a);
            let z = self.vlocal(y);
            if c == core::SIMD_ABS_DIFF {
                self.int_minmax(x, z, lt, sg, true);
                self.int_minmax(x, z, lt, sg, false);
                self.sop(V_SUB[k]);
            } else {
                self.int_minmax(x, z, lt, sg, c == core::SIMD_MAX);
            }
            return;
        }
        if !is_float(lt) && c == core::SIMD_WRAP_MUL && k == 0 {
            self.vmul_i8x16(a, y);
            return;
        }
        self.vget(a);
        if y != VNONE {
            self.vget(y);
        }
        let code = if is_float(lt) {
            if c == core::SIMD_ABS {
                0xE0 + 12 * f
            } else if c == core::SIMD_SQRT {
                0xE3 + 12 * f
            } else if c == core::SIMD_CEIL {
                ast::pick(f == 1, 0x74u32, 0x67)
            } else if c == core::SIMD_FLOOR {
                ast::pick(f == 1, 0x75u32, 0x68)
            } else if c == core::SIMD_TRUNC {
                ast::pick(f == 1, 0x7Au32, 0x69)
            } else {
                ast::pick(f == 1, 0x94u32, 0x6A)
            }
        } else if c == core::SIMD_WRAP_ADD {
            V_ADD[k]
        } else if c == core::SIMD_WRAP_SUB {
            V_SUB[k]
        } else if c == core::SIMD_WRAP_MUL {
            V_MUL[k]
        } else if c == core::SIMD_WRAP_NEG {
            V_NEG[k]
        } else if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
            V_SAT[k] + ast::pick(c == core::SIMD_SAT_SUB, 3u32, 0) + ast::pick(sg, 0u32, 1)
        } else if sg {
            0x60 + 0x20 * k as u32
        } else {
            NOP
        };
        if code != NOP {
            self.sop(code);
        }
    }

    fn int_minmax(self: &mut Self, x: u32, z: u32, lt: u8, sg: bool, max: bool) {
        let k = size_log(lt) as usize;
        if k < 3 {
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, z);
            self.sop(V_MIN[k] + ast::pick(max, 2u32, 0) + ast::pick(sg, 0u32, 1));
            return;
        }
        self.c.local(w::LOCAL_GET, ast::pick(max, x, z));
        self.c.local(w::LOCAL_GET, ast::pick(max, z, x));
        let ls: [u32; 2] = [x, z];
        for q in 0..2usize {
            self.c.local(w::LOCAL_GET, ls[q]);
            if !sg {
                self.vconst(1u64 << 63, 1u64 << 63);
                self.sop(0x51);
            }
        }
        self.sop(V_EQ[3] + V_CMP64[C_SGT as usize]);
        self.sop(0x52);
    }

    fn float_minmax(self: &mut Self, c: u8, a: Value, y: Value, dd: bool, number: bool) {
        let x = self.vlocal(a);
        let z = self.vlocal(y);
        let ne = ast::pick(dd, 0x48u32, 0x42);
        let num = c == core::SIMD_MIN || c == core::SIMD_MAX;
        if num && number {
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, z);
            self.sop(ast::pick(dd, 0xF4u32, 0xE8) + ast::pick(c == core::SIMD_MIN, 0u32, 1));
            self.c.local(w::LOCAL_GET, z);
            self.c.local(w::LOCAL_GET, z);
            self.sop(ne);
            self.sop(0x52);
            return;
        }
        let an = self.tmp(w::V128);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, x);
        self.sop(ne);
        self.c.local(w::LOCAL_SET, an);
        self.c.local(w::LOCAL_GET, x);
        if num {
            self.c.local(w::LOCAL_GET, an);
            let qb = ast::pick(dd, 1u64 << 51, 0x0040000000400000);
            self.vconst(qb, qb);
            self.sop(0x4E);
            self.sop(0x50);
        }
        self.c.local(w::LOCAL_GET, z);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, z);
        self.sop(ast::pick(dd, 0xF4u32, 0xE8) + ast::pick(c == core::SIMD_MIN || c == core::SIMD_MINIMUM, 0u32, 1));
        for q in 0..2u32 {
            if num == (q == 0) {
                self.c.local(w::LOCAL_GET, an);
            } else {
                self.c.local(w::LOCAL_GET, z);
                self.c.local(w::LOCAL_GET, z);
                self.sop(ne);
            }
            self.sop(0x52);
        }
    }

    fn truth_only(self: &mut Self, i: u32) bool {
        let b = self.b();
        let n = b.insts.len();
        if self.not_truth.len() == 0 {
            fill(&mut self.not_truth, n, false);
            for j in 0..n {
                let t = b.insts[j];
                let us = self.lv.uses_of(j as u32);
                for u in 0..us.len() {
                    let x = us[u];
                    if (x & (VPARAM | VFLAG)) != 0 || x == VNONE {
                        continue;
                    }
                    let at_cond = t.op == O_BR || t.op == O_SELECT && t.b != x && t.c != x && self.inc_fold(t) == 0;
                    let c = if at_cond && (t.a & (VPARAM | VFLAG)) == 0 && self.lv.pfold[t.a as usize] {
                        b.insts[t.a as usize]
                    } else {
                        t
                    };
                    let mut k: u64 = 1;
                    let other = ast::pick(c.a == x, c.b, c.a);
                    let zero_cmp = c.op == O_ICMP && (c.aux == C_EQ || c.aux == C_NE) && self.const_of(other, &mut k) && k == 0;
                    let cond = at_cond && t.a == x;
                    if !zero_cmp && !cond {
                        self.not_truth[x as usize] = true;
                        continue;
                    }
                    let mut occ: u32 = 0;
                    for q in 0..us.len() {
                        occ += ast::pick(us[q] == x, 1u32, 0);
                    }
                    if occ != 1 {
                        self.not_truth[x as usize] = true;
                    }
                }
            }
        }
        return self.lv.uses[i as usize] != 0 && !self.not_truth[i as usize];
    }

    fn vreduce_reg(self: &mut Self, i: u32, c: u8, a: Value, lt: u8, sg: bool) {
        if is_float(lt) && (c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM) {
            self.vreduce_fminmax_num(i, a, lt, c == core::SIMD_REDUCE_MIN_NUM);
            return;
        }
        let eb = type_bytes(lt, 4);
        let k = size_log(lt) as usize;
        let f = ast::pick(lt == T_F64, 1u32, 0);
        let add = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c == core::SIMD_REDUCE_ADD_TREE;
        let code = if is_float(lt) {
            ast::pick(add, 0xE4u32, 0xE6) + 12 * f
        } else if add {
            V_ADD[k]
        } else if c == core::SIMD_REDUCE_AND {
            0x4Eu32
        } else if c == core::SIMD_REDUCE_OR {
            0x50u32
        } else if c == core::SIMD_REDUCE_XOR {
            0x51u32
        } else {
            V_MUL[k]
        };
        if c == core::SIMD_REDUCE_OR && type_bytes(self.vt(a), 4) == 16 && self.truth_only(i) {
            self.vget(a);
            self.sop(0x53);
            if lt == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
            }
            self.put(i);
            return;
        }
        if c == core::SIMD_REDUCE_AND && type_bytes(self.vt(a), 4) == 16 && self.truth_only(i) && lane_mask(
            self.b(),
            a,
            lv::MASK_DEPTH,
        ) {
            self.vget(a);
            self.sop(0x63 + 0x20 * k as u32);
            if lt == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
            }
            self.put(i);
            return;
        }
        let pair = (c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX) && k == 3;
        let acc = self.tmp(w::V128);
        let s = self.tmp(w::V128);
        let own = if pair || self.mem_v(a) {
            NONE
        } else {
            self.plain_local(a)
        };
        let mut src = ast::pick(own != NONE, own, acc);
        self.vget(a);
        let mut idx: [u8; 16] = [0; 16];
        let mut h = lanes(self.vt(a)) / 2;
        while h != 0 {
            for j in 0..16u32 {
                idx[j as usize] = (j + h * eb & 15) as u8;
            }
            if src == acc {
                self.c.local(ast::pick(pair, w::LOCAL_SET, w::LOCAL_TEE), acc);
            }
            self.c.local(w::LOCAL_GET, src);
            if pair {
                self.c.local(w::LOCAL_GET, acc);
                self.shuffle(&idx);
                self.c.local(w::LOCAL_SET, s);
                self.int_minmax(acc, s, lt, sg, c == core::SIMD_REDUCE_MAX);
            } else {
                self.c.local(w::LOCAL_GET, src);
                self.shuffle(&idx);
                if c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX {
                    self.sop(V_MIN[k] + ast::pick(c == core::SIMD_REDUCE_MAX, 2u32, 0) + ast::pick(sg, 0u32, 1));
                } else {
                    self.sop(code);
                }
            }
            src = acc;
            h /= 2;
        }
        self.lane_op(VL_EXTRACT, lt);
        self.c.byte(0);
        self.put(i);
    }

    fn vsum_lanes(self: &mut Self, n: u32, lt: u8) {
        if n == 1 {
            self.lane_op(VL_EXTRACT, lt);
            self.c.byte(0);
            return;
        }
        if lt == T_I64 && n == 2 {
            let t = self.tmp(w::V128);
            self.c.local(w::LOCAL_TEE, t);
            self.lane_op(VL_EXTRACT, T_I64);
            self.c.byte(0);
            self.c.local(w::LOCAL_GET, t);
            self.lane_op(VL_EXTRACT, T_I64);
            self.c.byte(1);
            self.c.op(w::I64_ADD);
            return;
        }
        let eb = type_bytes(lt, 4);
        let k = size_log(lt) as usize;
        let acc = self.tmp(w::V128);
        let mut idx: [u8; 16] = [0; 16];
        let mut h = n / 2;
        while h != 0 {
            for j in 0..16u32 {
                idx[j as usize] = (j + h * eb & 15) as u8;
            }
            self.c.local(w::LOCAL_TEE, acc);
            self.c.local(w::LOCAL_GET, acc);
            self.c.local(w::LOCAL_GET, acc);
            self.shuffle(&idx);
            self.sop(V_ADD[k]);
            h /= 2;
        }
        self.lane_op(VL_EXTRACT, lt);
        self.c.byte(0);
    }

    fn vovf_reg(self: &mut Self, i: u32, c: u8, a: Value, b_val: Value, lt: u8, sg: bool) {
        let rt = self.b().insts[i as usize].ty;
        let vt = self.vt(a);
        let nb = type_bytes(vt, 4);
        let n = lanes(vt);
        let k = size_log(lt) as usize;
        let x = self.vlocal(a);
        let y = self.vlocal(b_val);
        if c == core::SIMD_OVF_ADD || c == core::SIMD_OVF_SUB {
            let add = c == core::SIMD_OVF_ADD;
            if sg {
                let s = self.tmp(w::V128);
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.sop(ast::pick(add, V_ADD[k], V_SUB[k]));
                self.c.local(w::LOCAL_SET, s);
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, ast::pick(add, s, y));
                self.sop(0x51);
                self.c.local(w::LOCAL_GET, ast::pick(add, y, x));
                self.c.local(w::LOCAL_GET, s);
                self.sop(0x51);
                self.sop(0x4E);
            } else if k < 3 {
                if add {
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, y);
                    self.sop(V_ADD[k]);
                    self.c.local(w::LOCAL_GET, x);
                } else {
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, y);
                }
                self.sop(V_EQ[k] + V_CMP[C_ULT as usize]);
            } else {
                let s = self.tmp(w::V128);
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.sop(ast::pick(add, V_ADD[3], V_SUB[3]));
                self.c.local(w::LOCAL_SET, s);
                if add {
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, y);
                    self.sop(0x4E);
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, y);
                    self.sop(0x50);
                    self.c.local(w::LOCAL_GET, s);
                    self.sop(0x4F);
                    self.sop(0x50);
                } else {
                    self.c.local(w::LOCAL_GET, y);
                    self.c.local(w::LOCAL_GET, x);
                    self.sop(0x4F);
                    self.c.local(w::LOCAL_GET, s);
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, y);
                    self.sop(0x51);
                    self.sop(0x4F);
                    self.sop(0x50);
                }
            }
        } else if k < 3 {
            let eb = 1u32 << k as u32;
            let u = ast::pick(sg, 0u32, 2);
            let lo = self.tmp(w::V128);
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, y);
            self.sop(V_EXTMUL[k] + u);
            self.c.local(w::LOCAL_SET, lo);
            let hi = if nb == 16 {
                let h = self.tmp(w::V128);
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.sop(V_EXTMUL[k] + u + 1);
                self.c.local(w::LOCAL_SET, h);
                h
            } else {
                lo
            };
            let mut idx_hi: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                idx_hi[j as usize] = (j / eb * 2 * eb + eb + j % eb) as u8;
            }
            self.c.local(w::LOCAL_GET, lo);
            self.c.local(w::LOCAL_GET, hi);
            self.shuffle(&idx_hi);
            if sg {
                let mut idx_lo: [u8; 16] = [0; 16];
                for j in 0..16u32 {
                    idx_lo[j as usize] = (j / eb * 2 * eb + j % eb) as u8;
                }
                self.c.local(w::LOCAL_GET, lo);
                self.c.local(w::LOCAL_GET, hi);
                self.shuffle(&idx_lo);
                self.c.i32_const((8 * eb - 1) as i32);
                self.sop(V_SHL[k] + 1);
            } else {
                self.vconst(0, 0);
            }
            self.sop(V_EQ[k] + 1);
        } else {
            // Exact 64x64->128-bit high-half computation via 32-bit partial products (`i64x2.extmul_*_i32x4_u`).
            let ap = self.tmp(w::V128);
            let bp = self.tmp(w::V128);
            let bs = self.tmp(w::V128);
            let lh = self.tmp(w::V128);
            let hl = self.tmp(w::V128);
            let pair_idx: [u8; 16] = [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15];
            let swap_idx: [u8; 16] = [4, 5, 6, 7, 12, 13, 14, 15, 0, 1, 2, 3, 8, 9, 10, 11];
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, x);
            self.shuffle(&pair_idx);
            self.c.local(w::LOCAL_SET, ap);
            self.c.local(w::LOCAL_GET, y);
            self.c.local(w::LOCAL_GET, y);
            self.shuffle(&pair_idx);
            self.c.local(w::LOCAL_SET, bp);
            self.c.local(w::LOCAL_GET, y);
            self.c.local(w::LOCAL_GET, y);
            self.shuffle(&swap_idx);
            self.c.local(w::LOCAL_SET, bs);
            self.c.local(w::LOCAL_GET, ap);
            self.c.local(w::LOCAL_GET, bs);
            self.sop(V_EXTMUL[2] + 2);
            self.c.local(w::LOCAL_SET, lh);
            self.c.local(w::LOCAL_GET, ap);
            self.c.local(w::LOCAL_GET, bs);
            self.sop(V_EXTMUL[2] + 3);
            self.c.local(w::LOCAL_SET, hl);
            self.c.local(w::LOCAL_GET, ap);
            self.c.local(w::LOCAL_GET, bp);
            self.sop(V_EXTMUL[2] + 3);
            self.c.local(w::LOCAL_GET, lh);
            self.c.i32_const(32);
            self.sop(V_SHL[3] + 2);
            self.sop(V_ADD[3]);
            self.c.local(w::LOCAL_GET, hl);
            self.c.i32_const(32);
            self.sop(V_SHL[3] + 2);
            self.sop(V_ADD[3]);
            self.c.local(w::LOCAL_GET, ap);
            self.c.local(w::LOCAL_GET, bp);
            self.sop(V_EXTMUL[2] + 2);
            self.c.i32_const(32);
            self.sop(V_SHL[3] + 2);
            self.c.local(w::LOCAL_GET, lh);
            self.vconst(0xFFFFFFFF, 0xFFFFFFFF);
            self.sop(0x4E);
            self.sop(V_ADD[3]);
            self.c.local(w::LOCAL_GET, hl);
            self.vconst(0xFFFFFFFF, 0xFFFFFFFF);
            self.sop(0x4E);
            self.sop(V_ADD[3]);
            self.c.i32_const(32);
            self.sop(V_SHL[3] + 2);
            self.sop(V_ADD[3]);
            if sg {
                self.c.local(w::LOCAL_GET, x);
                self.c.i32_const(63);
                self.sop(V_SHL[3] + 1);
                self.c.local(w::LOCAL_GET, y);
                self.sop(0x4E);
                self.sop(V_SUB[3]);
                self.c.local(w::LOCAL_GET, y);
                self.c.i32_const(63);
                self.sop(V_SHL[3] + 1);
                self.c.local(w::LOCAL_GET, x);
                self.sop(0x4E);
                self.sop(V_SUB[3]);
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.sop(V_MUL[3]);
                self.c.i32_const(63);
                self.sop(V_SHL[3] + 1);
            } else {
                self.vconst(0, 0);
            }
            self.sop(V_EQ[3] + 1);
        }
        self.sop(0x64 + 0x20 * k as u32);
        if nb < 16 {
            self.c.i32_const(((1u32 << n) - 1) as i32);
            self.c.op(w::I32_AND);
        }
        if rt == T_I64 {
            self.c.op(w::I64_EXTEND_I32_U);
        }
        self.put(i);
    }

    fn vdot_reg(self: &mut Self, i: u32, a: Value, b_val: Value, lt: u8, sg: bool) {
        let at = self.b().insts[i as usize].ty;
        let vt = self.vt(a);
        let nb = type_bytes(vt, 4);
        let n = lanes(vt);
        let eb = type_bytes(lt, 4);
        let ae = type_bytes(at, 4);
        let k = size_log(lt) as usize;
        if is_float(lt) {
            if lt == T_F32 && at == T_F64 {
                let hi_idx: [u8; 16] = [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7];
                let x = self.vlocal(a);
                let y = self.vlocal(b_val);
                let lo = self.tmp(w::V128);
                self.c.local(w::LOCAL_GET, x);
                self.sop(0x5F);
                self.c.local(w::LOCAL_GET, y);
                self.sop(0x5F);
                self.sop(0xF2);
                if n == 1 {
                    self.lane_op(VL_EXTRACT, T_F64);
                    self.c.byte(0);
                    self.put(i);
                    return;
                }
                self.c.local(w::LOCAL_TEE, lo);
                self.lane_op(VL_EXTRACT, T_F64);
                self.c.byte(0);
                self.c.local(w::LOCAL_GET, lo);
                self.lane_op(VL_EXTRACT, T_F64);
                self.c.byte(1);
                self.c.op(w::F64_ADD);
                if n == 4 {
                    let hi = self.tmp(w::V128);
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, x);
                    self.shuffle(&hi_idx);
                    self.sop(0x5F);
                    self.c.local(w::LOCAL_GET, y);
                    self.c.local(w::LOCAL_GET, y);
                    self.shuffle(&hi_idx);
                    self.sop(0x5F);
                    self.sop(0xF2);
                    self.c.local(w::LOCAL_TEE, hi);
                    self.lane_op(VL_EXTRACT, T_F64);
                    self.c.byte(0);
                    self.c.op(w::F64_ADD);
                    self.c.local(w::LOCAL_GET, hi);
                    self.lane_op(VL_EXTRACT, T_F64);
                    self.c.byte(1);
                    self.c.op(w::F64_ADD);
                }
                self.put(i);
                return;
            }
            let dd = lt == T_F64;
            let p = self.tmp(w::V128);
            self.vget(a);
            self.vget(b_val);
            self.sop(ast::pick(dd, 0xF2u32, 0xE6));
            if n == 1 {
                self.lane_op(VL_EXTRACT, lt);
                self.c.byte(0);
            } else {
                self.c.local(w::LOCAL_TEE, p);
                self.lane_op(VL_EXTRACT, lt);
                self.c.byte(0);
                for q in 1..n {
                    self.c.local(w::LOCAL_GET, p);
                    self.lane_op(VL_EXTRACT, lt);
                    self.c.byte(q as u8);
                    self.c.op(ast::pick(dd, w::F64_ADD, w::F32_ADD));
                }
            }
            self.put(i);
            return;
        }
        if ae <= eb {
            if k == 0 {
                self.vmul_i8x16(a, b_val);
            } else {
                self.vget(a);
                self.vget(b_val);
                self.sop(V_MUL[k]);
            }
            self.vsum_lanes(n, lt);
            if k == 3 && ae < 8 {
                self.c.op(w::I32_WRAP_I64);
            }
            let nm = narrow_mask(at);
            if nm != 0 && ae < eb {
                self.c.i32_const(nm as i32);
                self.c.op(w::I32_AND);
            }
            self.put(i);
            return;
        }
        let u = ast::pick(sg, 0u32, 2);
        if eb == 2 && sg && at == T_I32 && nb == 16 {
            self.vget(a);
            self.vget(b_val);
            self.sop(V_DOT_I16);
            self.vsum_lanes(4, T_I32);
            self.put(i);
            return;
        }
        let x = self.vlocal(a);
        let y = self.vlocal(b_val);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, y);
        self.sop(V_EXTMUL[k] + u);
        if eb == 1 {
            let pa = ast::pick(sg, 0x7Eu32, 0x7F);
            if at == T_I16 {
                if nb == 16 {
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, y);
                    self.sop(V_EXTMUL[0] + u + 1);
                    self.sop(V_ADD[1]);
                }
                self.vsum_lanes(ast::pick(nb == 16, 8u32, n), T_I16);
                self.put(i);
                return;
            }
            self.sop(pa);
            if nb == 16 {
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.sop(V_EXTMUL[0] + u + 1);
                self.sop(pa);
                self.sop(V_ADD[2]);
            }
            let n32 = ast::pick(nb == 4, 2u32, 4);
            if at == T_I32 {
                self.vsum_lanes(n32, T_I32);
                self.put(i);
                return;
            }
            let s32 = self.tmp(w::V128);
            self.c.local(w::LOCAL_TEE, s32);
            self.sop(V_EXTEND[2] + u);
            if n32 == 4 {
                self.c.local(w::LOCAL_GET, s32);
                self.sop(V_EXTEND[2] + u + 1);
                self.sop(V_ADD[3]);
            }
            self.vsum_lanes(2, T_I64);
            self.put(i);
            return;
        }
        if eb == 2 {
            if at == T_I32 {
                if nb == 16 {
                    self.c.local(w::LOCAL_GET, x);
                    self.c.local(w::LOCAL_GET, y);
                    self.sop(V_EXTMUL[1] + u + 1);
                    self.sop(V_ADD[2]);
                }
                self.vsum_lanes(ast::pick(nb == 16, 4u32, n), T_I32);
                self.put(i);
                return;
            }
            let lo32 = self.tmp(w::V128);
            self.c.local(w::LOCAL_TEE, lo32);
            self.sop(V_EXTEND[2] + u);
            if n >= 4 {
                self.c.local(w::LOCAL_GET, lo32);
                self.sop(V_EXTEND[2] + u + 1);
                self.sop(V_ADD[3]);
            }
            if nb == 16 {
                let hi32 = self.tmp(w::V128);
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.sop(V_EXTMUL[1] + u + 1);
                self.c.local(w::LOCAL_TEE, hi32);
                self.sop(V_EXTEND[2] + u);
                self.sop(V_ADD[3]);
                self.c.local(w::LOCAL_GET, hi32);
                self.sop(V_EXTEND[2] + u + 1);
                self.sop(V_ADD[3]);
            }
            self.vsum_lanes(2, T_I64);
            self.put(i);
            return;
        }
        if nb == 16 {
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, y);
            self.sop(V_EXTMUL[2] + u + 1);
            self.sop(V_ADD[3]);
        }
        self.vsum_lanes(ast::pick(nb == 16, 2u32, n), T_I64);
        self.put(i);
    }

    fn vdot4_add(self: &mut Self, acc: Value, a: Value, b_val: Value, sg: bool, dsg: bool) {
        let nb1 = type_bytes(self.vt(a), 4);
        let zero = zero_vec(self.b(), acc);
        let x = self.vlocal(a);
        let y = self.vlocal(b_val);
        let same_sg = sg == dsg;
        let pa = ast::pick(!sg && !dsg, 0x7Fu32, 0x7E);
        if sg && dsg && self.p().cpu_of(self.b()).relaxed {
            let (cb, kb) = const_byte_vec(self.b(), a);
            let (cc, kc) = const_byte_vec(self.b(), b_val);
            if cb && kb <= 127 || cc && kc <= 127 {
                self.c.local(w::LOCAL_GET, ast::pick(cc && kc <= 127, x, y));
                self.c.local(w::LOCAL_GET, ast::pick(cc && kc <= 127, y, x));
                self.vget(acc);
                self.sop(0x113);
                return;
            }
        }
        let lo = self.tmp(w::V128);
        let hi = self.tmp(w::V128);
        for half in 0..ast::pick(nb1 == 16, 2u32, 1) {
            if same_sg {
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.sop(V_EXTMUL[0] + ast::pick(sg, 0u32, 2) + half);
            } else {
                self.c.local(w::LOCAL_GET, x);
                self.sop(V_EXTEND[0] + ast::pick(sg, 0u32, 2) + half);
                self.c.local(w::LOCAL_GET, y);
                self.sop(V_EXTEND[0] + ast::pick(dsg, 0u32, 2) + half);
                self.sop(V_MUL[1]);
            }
            self.sop(pa);
            self.c.local(w::LOCAL_SET, ast::pick(half == 0, lo, hi));
        }
        if !zero {
            self.vget(acc);
        }
        let even: [u8; 16] = [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27];
        let odd: [u8; 16] = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31];
        let hi_src = ast::pick(nb1 == 16, hi, lo);
        self.c.local(w::LOCAL_GET, lo);
        self.c.local(w::LOCAL_GET, hi_src);
        self.shuffle(&even);
        self.c.local(w::LOCAL_GET, lo);
        self.c.local(w::LOCAL_GET, hi_src);
        self.shuffle(&odd);
        self.sop(V_ADD[2]);
        if !zero {
            self.sop(V_ADD[2]);
        }
    }

    fn vreduce_fminmax_num(self: &mut Self, i: u32, a: Value, lt: u8, min: bool) {
        let vt = self.vt(a);
        let nb = type_bytes(vt, 4);
        let n = lanes(vt);
        if n == 1 {
            self.vget(a);
            self.lane_op(VL_EXTRACT, lt);
            self.c.byte(0);
            self.put(i);
            return;
        }
        let dd = lt == T_F64;
        let x = self.vlocal(a);
        let nan = self.tmp(w::V128);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, x);
        self.sop(ast::pick(dd, 0x48u32, 0x42));
        self.c.local(w::LOCAL_SET, nan);
        self.c.local(w::LOCAL_GET, x);
        self.lane_op(VL_EXTRACT, lt);
        self.c.byte(0);
        let inf = if dd {
            0x7FF0000000000000u64 | ast::pick(min, 0u64, 1u64 << 63)
        } else {
            let u = 0x7F800000u64 | ast::pick(min, 0u64, 0x80000000u64);
            u | u << 32
        };
        self.vconst(inf, inf);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, nan);
        self.sop(0x52);
        let acc = self.tmp(w::V128);
        let eb = type_bytes(lt, 4);
        let mut idx: [u8; 16] = [0; 16];
        let mut h = n / 2;
        let mm = ast::pick(dd, 0xF4u32, 0xE8) + ast::pick(min, 0u32, 1);
        while h != 0 {
            for j in 0..16u32 {
                idx[j as usize] = (j + h * eb & 15) as u8;
            }
            self.c.local(w::LOCAL_TEE, acc);
            self.c.local(w::LOCAL_GET, acc);
            self.c.local(w::LOCAL_GET, acc);
            self.shuffle(&idx);
            self.sop(mm);
            h /= 2;
        }
        self.lane_op(VL_EXTRACT, lt);
        self.c.byte(0);
        self.c.local(w::LOCAL_GET, nan);
        if nb == 16 {
            self.sop(ast::pick(dd, 0xC3u32, 0xA3));
        } else {
            let m = ((1u32 << n) - 1) as i32;
            self.sop(0xA4);
            self.c.i32_const(m);
            self.c.op(w::I32_AND);
            self.c.i32_const(m);
            self.c.op(w::I32_EQ);
        }
        self.c.op(w::SELECT);
        self.put(i);
    }

    fn vindex32_reg(self: &mut Self, t: Inst, lt: u8) {
        self.vindex32_half(t, lt, 0);
    }

    fn vindex32_half(self: &mut Self, t: Inst, lt: u8, out_half: u32) {
        let b = self.b();
        let a = b.pool[t.a as usize];
        let vt = self.vt(a);
        let eb = type_bytes(lt, 4);
        let n = lanes(vt);
        let hn = n / 2;
        let cnt = b.pool[t.c as usize];
        let rn = 16 / eb;
        let base_k = out_half * rn;
        let mut halves: [u32; 6] = [0; 6];
        let mut nh: usize = 0;
        let mut ident = (type_bytes(t.ty, 4) == 16 || type_bytes(t.ty, 4) == 32) && base_k + rn <= cnt;
        for k in 0..rn {
            let mut x = if base_k + k < cnt {
                b.pool[(t.c + 1 + base_k + k) as usize]
            } else {
                0
            };
            if x >= t.b * n {
                x = 0;
            }
            let hid = 2 * (x / n) + x % n / hn;
            let in_half = x % hn;
            if in_half != k {
                ident = false;
            }
            let mut seen = false;
            for r in 0..nh {
                if halves[r] == hid {
                    seen = true;
                    break;
                }
            }
            if !seen {
                halves[nh] = hid;
                nh += 1;
            }
        }
        if nh == 0 {
            halves[0] = 0;
            nh = 1;
        }
        let h0 = self.mhome(b.pool[(t.a + halves[0] / 2) as usize]);
        self.c.local(w::LOCAL_GET, self.fp);
        self.sop(w::V128_LOAD);
        self.c.memarg(4, h0 + 16 * (halves[0] & 1));
        if nh == 1 {
            if ident {
                return;
            }
            let d = self.tmp(w::V128);
            self.c.local(w::LOCAL_TEE, d);
            self.c.local(w::LOCAL_GET, d);
        } else {
            let h1 = self.mhome(b.pool[(t.a + halves[1] / 2) as usize]);
            self.c.local(w::LOCAL_GET, self.fp);
            self.sop(w::V128_LOAD);
            self.c.memarg(4, h1 + 16 * (halves[1] & 1));
        }
        let mut idx: [u8; 16] = [0; 16];
        for j in 0..16u32 {
            let k = j / eb;
            let mut x = if base_k + k < cnt {
                b.pool[(t.c + 1 + base_k + k) as usize]
            } else {
                0
            };
            if x >= t.b * n {
                x = 0;
            }
            let hid = 2 * (x / n) + x % n / hn;
            let in_half = x % hn;
            if hid == halves[0] {
                idx[j as usize] = (in_half * eb + j % eb) as u8;
            } else if nh >= 2 && hid == halves[1] {
                idx[j as usize] = (16 + in_half * eb + j % eb) as u8;
            } else {
                idx[j as usize] = 0;
            }
        }
        self.shuffle(&idx);
        for r in 2..nh {
            let hr = self.mhome(b.pool[(t.a + halves[r] / 2) as usize]);
            self.c.local(w::LOCAL_GET, self.fp);
            self.sop(w::V128_LOAD);
            self.c.memarg(4, hr + 16 * (halves[r] & 1));
            for j in 0..16u32 {
                let k = j / eb;
                let mut x = if base_k + k < cnt {
                    b.pool[(t.c + 1 + base_k + k) as usize]
                } else {
                    0
                };
                if x >= t.b * n {
                    x = 0;
                }
                let hid = 2 * (x / n) + x % n / hn;
                let in_half = x % hn;
                idx[j as usize] = if hid == halves[r] {
                    (16 + in_half * eb + j % eb) as u8
                } else {
                    j as u8
                };
            }
            self.shuffle(&idx);
        }
    }
}
/// Return whether `wasmgen` lowers `O_VOP` or vector conversion `t` via SIMD128.
pub(package) const fn keeps_vop(cpu: Cpu, b: &Body, _i: u32, t: Inst) bool {
    if cpu.vector < 16 {
        return false;
    }
    if t.op == O_VOP {
        return vop_form_of(cpu, b, t);
    }
    return conv_form_of(b, t);
}

const fn conv_form_of(b: &Body, t: Inst) bool {
    let op = t.op;
    let st = b.type_of(t.a);
    if !is_vec(st) || !is_vec(t.ty) {
        return false;
    }
    let fb = type_bytes(st, 4);
    let tb = type_bytes(t.ty, 4);
    let fe = type_bytes(lane_type(st), 4);
    let te = type_bytes(lane_type(t.ty), 4);
    if fb == 32 || tb == 32 {
        let wide = op == O_SEXT || op == O_ZEXT || op == O_FPEXT || (op == O_SITOFP || op == O_UITOFP) && fe == 4;
        let narrow = op == O_TRUNC || op == O_FPTRUNC || (op == O_FPTOSI || op == O_FPTOUI) && te == 4;
        return fb == 16 && tb == 32 && wide && te == 2 * fe || fb == 32 && tb == 16 && narrow && fe == 2 * te;
    }
    if fb > 16 || tb > 16 {
        return false;
    }
    if op == O_SITOFP || op == O_UITOFP {
        return te == 4 && fe <= 4 || te == 8 && (fe == 4 || fe == 8);
    }
    if op == O_FPTOSI || op == O_FPTOUI {
        return te == 4 && (fe == 4 || fe == 8);
    }
    return true;
}

const fn cast_inst_of(b: &Body, t: Inst) Inst {
    let a = b.pool[t.a as usize];
    let fl = lane_type(b.type_of(a));
    let tl = lane_type(t.ty);
    let fe = type_bytes(fl, 4);
    let te = type_bytes(tl, 4);
    let sg = (t.aux & VOP_SIGNED) != 0;
    let op = if is_float(fl) && is_float(tl) {
        ast::pick(fe < te, O_FPEXT, ast::pick(fe > te, O_FPTRUNC, 0))
    } else if is_float(tl) {
        ast::pick(sg, O_SITOFP, O_UITOFP)
    } else if is_float(fl) {
        ast::pick((t.aux & VOP_DSIGNED) != 0, O_FPTOSI, O_FPTOUI)
    } else {
        ast::pick(fe < te, ast::pick(sg, O_SEXT, O_ZEXT), ast::pick(fe > te, O_TRUNC, 0))
    };
    return Inst { op: op, ty: t.ty, aux: 0, a: a, b: 0, c: 0 };
}

const fn mask_v128_of(b: &Body, t: Inst) bool {
    if t.b != 3 || t.c != VNONE {
        return false;
    }
    let vt = b.type_of(b.pool[t.a as usize + 2]);
    let nb = type_bytes(vt, 4);
    return vfit(vt) && (nb == 16 || nb == 8);
}

const fn vop_form_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.b == 0 {
        return false;
    }
    let t0 = b.type_of(b.pool[t.a as usize]);
    if code == core::OP_CAST {
        let ct = cast_inst_of(b, t);
        return ct.op != 0 && conv_form_of(b, ct);
    }
    if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
        return vfit(t0) && t0 == t.ty;
    }
    let sc = core::op_simd_code(code);
    if sc < 0 {
        return false;
    }
    let c = sc as u8;
    let rule = core::simd_op(c).rule;
    if c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR {
        return mask_v128_of(b, t);
    }
    if c == core::SIMD_SWIZZLE_ZERO && t.c == VNONE {
        return t.b == 2 && t.ty == t0 && lane_type(t0) == T_I8 && type_bytes(t0, 4) == 16 && b.type_of(
            b.pool[t.a as usize + 1],
        ) == t0;
    }
    if rule == core::SR_INDEX {
        let two = c == core::SIMD_SHUFFLE && (t.b == 2 || t.b == 3) && b.type_of(b.pool[t.a as usize + 1]) == t0 && (t.b == 2 || b.type_of(
            b.pool[t.a as usize + 2],
        ) == t0);
        let fit0 = vfit(t0) || type_bytes(t0, 4) == 32 && (type_bytes(t.ty, 4) == 16 || type_bytes(t.ty, 4) == 32);
        let fit_r = vfit(t.ty) || type_bytes(t0, 4) == 32 && type_bytes(t.ty, 4) == 32;
        return (c == core::SIMD_SWIZZLE && t.b == 1 || two) && t.c != VNONE && fit0 && fit_r && lane_type(t0) == lane_type(
            t.ty,
        );
    }
    if rule == core::SR_MASKED {
        return t.b == 3 && t.c == VNONE && vfit(t.ty) && lanes(t.ty) <= 4 && b.type_of(b.pool[t.a as usize + 1]) == t.ty && b.type_of(
            b.pool[t.a as usize + 2],
        ) == t.ty;
    }
    if t.c != VNONE || !vfit(t0) {
        return false;
    }
    let lt = lane_type(t0);
    let fl = is_float(lt);
    if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE && !is_vec(t.ty) {
        return type_bytes(t0, 4) == 16 && is_int(t.ty) && mask_cmp_of(b, t).is_some();
    }
    if c >= core::SIMD_OVF_ADD && c <= core::SIMD_OVF_MUL && !is_vec(t.ty) {
        return t.b == 2 && b.type_of(b.pool[t.a as usize + 1]) == t0 && !fl && lt != T_I128 && is_int(t.ty) && t.ty != T_I128;
    }
    if c == core::SIMD_DOT {
        return t.b == 2 && b.type_of(b.pool[t.a as usize + 1]) == t0 && !is_vec(t.ty) && (fl && is_float(t.ty) && type_bytes(
            t.ty,
            4,
        ) >= type_bytes(lt, 4) || !fl && is_int(t.ty) && t.ty != T_I128 && lt != T_I128);
    }
    if c == core::SIMD_DOT4_ADD {
        let t1 = if t.b == 3 {
            b.type_of(b.pool[t.a as usize + 1])
        } else {
            T_NONE
        };
        return t.b == 3 && t.ty == t0 && lt == T_I32 && vfit(t1) && b.type_of(b.pool[t.a as usize + 2]) == t1 && lane_type(
            t1,
        ) == T_I8 && lanes(t1) == 4 * lanes(t0);
    }
    if rule == core::SR_BITCAST {
        return vfit(t.ty) && type_bytes(t.ty, 4) == type_bytes(t0, 4);
    }
    if rule == core::SR_HALF {
        return t.b == 1 && vfit(t.ty) && type_bytes(t0, 4) == 2 * type_bytes(t.ty, 4);
    }
    if rule == core::SR_CONCAT {
        return t.b == 2 && vfit(t.ty) && b.type_of(b.pool[t.a as usize + 1]) == t0 && type_bytes(t.ty, 4) == 2 * type_bytes(
            t0,
            4,
        );
    }
    if rule == core::SR_REDUCE {
        let tree = c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE;
        let mul = c == core::SIMD_REDUCE_MUL || c == core::SIMD_REDUCE_MUL_ORD || c == core::SIMD_REDUCE_MUL_TREE;
        let any = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c >= core::SIMD_REDUCE_AND && c <= core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
        let fmm = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM;
        return t.ty == lt && t.b == 1 && (tree || fl && fmm || !fl && (any || mul && lt != T_I8));
    }
    if rule != core::SR_VEC && c != core::SIMD_ABS_DIFF || t.ty != t0 || t.b >= 2 && b.type_of(b.pool[t.a as usize + 1]) != t0 || t.b > 3 || t.b == 3 && (c != core::SIMD_FMA || b.type_of(
        b.pool[t.a as usize + 2],
    ) != t0) {
        return false;
    }
    if fl {
        return c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM || c == core::SIMD_ABS || c >= core::SIMD_SQRT && c <= core::SIMD_ROUND_EVEN || c == core::SIMD_FMA && cpu.relaxed;
    }
    let eb = type_bytes(lt, 4);
    if t.b == 1 && (c == core::SIMD_POPCNT && eb <= 8 || c == core::SIMD_BSWAP && eb > 1) {
        return true;
    }
    return c == core::SIMD_WRAP_ADD || c == core::SIMD_WRAP_SUB || c == core::SIMD_WRAP_NEG || c == core::SIMD_WRAP_MUL || c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_WRAP_ABS || c == core::SIMD_ABS && (t.aux & VOP_SIGNED) == 0 || (c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB) && eb <= 2 || c == core::SIMD_ABS_DIFF && eb <= 8;
}
