// ARM64 NEON/SIMD emission, system/inline-asm lowering, and vector capability queries.
import target::a64gen::core as *;
import target::a64gen::scalar as *;
import target::a64gen::ctrl_finish as *;
import target::a64gen::opt as *;
import lir::ir as *;
import codegen::live as lv;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import target::a64 as a;
import ir::core as core;
import ast::ast as ast;

const fn movi_of(w: u64) u32 {
    let lo = w & 0xFF;
    if w == lo * 0x0101010101010101 {
        return 0x0F00E400 | movi_imm(lo);
    }
    let mut m: u64 = 0;
    let mut mask = true;
    for k in 0..8u64 {
        let x = w >> 8 * k & 0xFF;
        mask = mask && (x == 0 || x == 0xFF);
        m |= (x & 1) << k;
    }
    if mask {
        return 0x2F00E400 | movi_imm(m);
    }
    let w32 = w & 0xFFFFFFFF;
    if w == (w32 << 32 | w32) {
        for p in 0..4u64 {
            if (w32 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F000400 | p as u32 * 2 << 12 | movi_imm(w32 >> 8 * p);
            }
        }
    }
    let w16 = w & 0xFFFF;
    if w == w16 * 0x0001000100010001 {
        for p in 0..2u64 {
            if (w16 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F008400 | p as u32 * 2 << 12 | movi_imm(w16 >> 8 * p);
            }
        }
    }
    return NONE;
}

const fn movi_imm(k: u64) u32 {
    return (k as u32 >> 5 & 7) << 16 | (k as u32 & 31) << 5;
}

const fn reduce_in_reg(c: u8, vt: u8, ty: u8) bool {
    let lt = lane_type(vt);
    if in_vreg(vt) && is_float(lt) && ty == lt {
        let fl_op = c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE || c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM || c == core::SIMD_REDUCE_MINIMUM || c == core::SIMD_REDUCE_MAXIMUM;
        return fl_op && type_bytes(vt, 8) / type_bytes(lt, 8) <= 4;
    }
    if !in_vreg(vt) || is_float(lt) || type_bytes(ty, 8) != type_bytes(lt, 8) {
        return false;
    }
    let eb = type_bytes(lt, 8);
    let n = type_bytes(vt, 8) / eb;
    return c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR || (c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX) && !(eb == 8 && n != 2);
}
const fn lane_ld(lt: u8, sg: bool, raw: bool) u32 {
    let n = type_bytes(lt, 8);
    if is_float(lt) && !raw {
        return mkind(lt, true);
    }
    if n == 8 {
        return a::M_X;
    }
    if sg && n == 1 {
        return a::M_SB;
    }
    if sg && n == 2 {
        return a::M_SH;
    }
    if sg {
        return a::M_SW;
    }
    return size_kind(n);
}

const fn lane_st(lt: u8, raw: bool) u32 {
    if is_float(lt) && !raw {
        return mkind(lt, false);
    }
    return size_kind(type_bytes(lt, 8));
}

const fn mull_word(t: Inst, opc: u32) u32 {
    return 0x0E200000u32 | opc | a::on((t.aux & MULW_SIGNED) == 0, 1u32 << 29) | a::on(
        (t.aux & MULW_HIGH) != 0,
        1u32 << 30,
    ) | vsize(type_bytes(lane_type(t.ty), 8) / 2) << 22;
}

const fn vsize(eb: u32) u32 {
    return eb.trailing_zeros() as u32;
}

const fn neon_conv(op: u8, fl: u8, tl: u8) u32 {
    let fb = type_bytes(fl, 8);
    let tb = type_bytes(tl, 8);
    let fi = !is_float(fl);
    let ti = !is_float(tl);
    if (op == O_SEXT || op == O_ZEXT) && fi && ti && tb == 2 * fb {
        return 0x0F00A400 | a::on(op == O_ZEXT, 1u32 << 29) | fb * 8 << 16;
    }
    if op == O_TRUNC && fi && ti && fb == 2 * tb {
        return a::v2op(false, 0x12, vsize(tb), 0, 0);
    }
    if (op == O_SITOFP || op == O_UITOFP) && fi && !ti && fb == tb {
        return a::v2op(false, 0x1D | a::on(op == O_UITOFP, 0x20), (tb == 8) as u32, 0, 0);
    }
    if (op == O_FPTOSI || op == O_FPTOUI) && !fi && ti && fb == tb {
        return a::v2op(false, 0x1B | a::on(op == O_FPTOUI, 0x20), 2 | (fb == 8) as u32, 0, 0);
    }
    if op == O_FPEXT && fl == T_F32 && tl == T_F64 {
        return a::v2op(false, 0x17, 1, 0, 0);
    }
    if op == O_FPTRUNC && fl == T_F64 && tl == T_F32 {
        return a::v2op(false, 0x16, 1, 0, 0);
    }
    return NONE;
}

const fn neon_of_op(op: u8, lt: u8, un: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let s = vsize(eb);
    let sz = (lt == T_F64) as u32;
    *un = op == O_NOT || op == O_NEG || op == O_FNEG || op == O_FSQRT;
    if op == O_ADD {
        return a::v3op(false, a::V3_ADD, s, 0, 0, 0);
    }
    if op == O_SUB {
        return a::v3op(false, a::V3_SUB, s, 0, 0, 0);
    }
    if op == O_MUL && eb < 8 {
        return a::v3op(false, a::V3_MUL, s, 0, 0, 0);
    }
    if op == O_SHL {
        return 0x2E204400 | s << 22;
    }
    if op == O_AND {
        return a::v3op(false, a::V3_AND, 0, 0, 0, 0);
    }
    if op == O_OR {
        return a::v3op(false, a::V3_AND, 2, 0, 0, 0);
    }
    if op == O_XOR {
        return a::v3op(false, a::V3_EOR, 0, 0, 0, 0);
    }
    if op == O_NOT {
        return a::v2op(false, a::V2_NOT, 0, 0, 0);
    }
    if op == O_NEG {
        return a::v2op(false, a::V2_NEG, s, 0, 0);
    }
    if op == O_FADD {
        return a::v3op(false, a::V3_FADD, sz, 0, 0, 0);
    }
    if op == O_FSUB {
        return a::v3op(false, a::V3_FSUB, 2 | sz, 0, 0, 0);
    }
    if op == O_FMUL {
        return a::v3op(false, a::V3_FMUL, sz, 0, 0, 0);
    }
    if op == O_FDIV {
        return a::v3op(false, a::V3_FDIV, sz, 0, 0, 0);
    }
    if op == O_FNEG {
        return a::v2op(false, a::V2_FNEG, 2 | sz, 0, 0);
    }
    if op == O_FSQRT {
        return a::v2op(false, a::V2_FSQRT, 2 | sz, 0, 0);
    }
    return NONE;
}

const fn neon_cmp(c: u16, lt: u8) (u32, bool) {
    if is_float(lt) {
        let sz = (lt == T_F64) as u32;
        if c == C_OEQ || c == C_UNE {
            return (a::v3op(false, 0x1C, sz, 0, 0, 0), false);
        }
        let size = if c == C_OGE || c == C_OLE {
            sz
        } else {
            2 | sz
        };
        return (a::v3op(false, 0x3C, size, 0, 0, 0), c == C_OLT || c == C_OLE);
    }
    let s = vsize(type_bytes(lt, 8));
    if c == C_EQ || c == C_NE {
        return (a::v3op(false, 0x31, s, 0, 0, 0), false);
    }
    let u = c >= C_ULT;
    let ge = c == C_SGE || c == C_SLE || c == C_UGE || c == C_ULE;
    let op = a::on(u, 0x20) | 0x06 | ge as u32;
    return (a::v3op(false, op, s, 0, 0, 0), c == C_SLT || c == C_SLE || c == C_ULT || c == C_ULE);
}

const fn neon_of_simd(c: u8, lt: u8, sg: bool, num: bool, un: &mut bool, fma: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let s = vsize(eb);
    let sz = (lt == T_F64) as u32;
    *un = false;
    *fma = false;
    if is_float(lt) {
        if num && (c == core::SIMD_MIN || c == core::SIMD_MAX) {
            return a::v3op(false, a::V3_FMAXNM, (c == core::SIMD_MIN) as u32 * 2 | sz, 0, 0, 0);
        }
        if c == core::SIMD_FMA {
            *fma = true;
            return a::v3op(false, a::V3_FMLA, sz, 0, 0, 0);
        }
        *un = true;
        if c == core::SIMD_ABS {
            return a::v2op(false, a::V2_FABS, 2 | sz, 0, 0);
        }
        if c == core::SIMD_SQRT {
            return a::v2op(false, a::V2_FSQRT, 2 | sz, 0, 0);
        }
        if c == core::SIMD_CEIL {
            return a::v2op(false, a::V2_FRINTP, 2 | sz, 0, 0);
        }
        if c == core::SIMD_FLOOR {
            return a::v2op(false, a::V2_FRINTM, sz, 0, 0);
        }
        if c == core::SIMD_TRUNC {
            return a::v2op(false, a::V2_FRINTZ, 2 | sz, 0, 0);
        }
        if c == core::SIMD_ROUND_EVEN {
            return a::v2op(false, ast::pick(num, a::V2_FRINTA, a::V2_FRINTN), sz, 0, 0);
        }
        return NONE;
    }
    if c == core::SIMD_WRAP_ADD {
        return a::v3op(false, a::V3_ADD, s, 0, 0, 0);
    }
    if c == core::SIMD_WRAP_SUB {
        return a::v3op(false, a::V3_SUB, s, 0, 0, 0);
    }
    if c == core::SIMD_WRAP_MUL && eb < 8 {
        return a::v3op(false, a::V3_MUL, s, 0, 0, 0);
    }
    if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
        let opc: u32 = ast::pick(c == core::SIMD_SAT_ADD, 0x01, 0x05);
        return a::v3(false, !sg, s, opc, 0, 0, 0);
    }
    if c == core::SIMD_MIN && eb < 8 {
        return a::v3op(false, ast::pick(sg, a::V3_SMIN, a::V3_UMIN), s, 0, 0, 0);
    }
    if c == core::SIMD_MAX && eb < 8 {
        return a::v3op(false, ast::pick(sg, a::V3_SMAX, a::V3_UMAX), s, 0, 0, 0);
    }
    *un = true;
    if c == core::SIMD_WRAP_NEG {
        return a::v2op(false, a::V2_NEG, s, 0, 0);
    }
    if c == core::SIMD_WRAP_ABS && sg {
        return a::v2op(false, a::V2_ABS, s, 0, 0);
    }
    if c == core::SIMD_POPCNT && eb == 1 {
        return a::v2op(false, a::V2_CNT, 0, 0, 0);
    }
    return NONE;
}

const fn bits_in_reg(c: u8, eb: u32) bool {
    return c == core::SIMD_POPCNT || c == core::SIMD_CLZ && eb < 8 || c == core::SIMD_BSWAP && eb > 1;
}

extend Gen {
    fn lane(self: &mut Self, v: Value, k: u32, eb: u32) (u32, i64) {
        let (b, o) = self.mloc(v);
        return (b, o + (k * eb) as i64);
    }

    fn ld_lane(self: &mut Self, r: u8, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        let (b, o) = self.lane(v, k, type_bytes(lt, 8));
        self.mem(lane_ld(lt, sg, raw), true, r, b, o);
    }

    fn st_lane(self: &mut Self, r: u8, d: i64, k: u32, lt: u8, raw: bool) {
        self.mem(lane_st(lt, raw), false, r, a::SP, d + (k * type_bytes(lt, 8)) as i64);
    }

    fn neon(self: &mut Self, w: u32, d: i64, x: Value, y: Value, acc: Value, nb: u32) {
        let q = nb >= 16;
        let step: u32 = ast::pick(q, 16, 8);
        let m = ast::pick(q, a::M_VQ, a::M_VD);
        let wq = w | a::on(q, 1u32 << 30);
        let r30 = V0 + 30;
        let r31 = V0 + 31;
        let rc = if acc != VNONE {
            self.tmp(true)
        } else {
            r30
        };
        let mut at: u32 = 0;
        while at < nb {
            let (bx, ox) = self.lane(x, at, 1);
            self.mem(m, true, r30, bx, ox);
            if y != VNONE {
                let (by, oy) = self.lane(y, at, 1);
                self.mem(m, true, r31, by, oy);
            }
            if acc != VNONE {
                let (ba, oa) = self.lane(acc, at, 1);
                self.mem(m, true, rc, ba, oa);
            }
            let rm: u32 = if y != VNONE {
                31u32 << 16
            } else {
                0u32
            };
            self.emit(wq | (rc - V0) as u32 | 30u32 << 5 | rm);
            self.mem(m, false, rc, a::SP, d + at as i64);
            at += step;
        }
    }

    fn neon_reg_m(self: &mut Self, w: u32, i: u32, x: Value, m: u32, nb: u32) {
        let rx = self.vec_use(x, V0 + 30);
        let rd = self.def_step(i);
        self.emit(w | a::on(nb == 16, 1u32 << 30) | (rd - V0) as u32 | (rx - V0) as u32 << 5 | m << 16);
    }

    fn neon_reg(self: &mut Self, w: u32, i: u32, x: Value, y: Value, acc: Value, nb: u32) {
        let wq = w | a::on(nb == 16, 1u32 << 30);
        let rx = self.vec_use(x, V0 + 30);
        let ry = if y != VNONE {
            self.vec_use(y, V0 + 31)
        } else {
            0u8
        };
        let rd = if acc == VNONE {
            self.def_step(i)
        } else {
            self.def(i)
        };
        if acc != VNONE {
            let xa = self.cr.vx(acc);
            let ra = self.cr.va[xa as usize].reg;
            if ra != NOREG {
                if rd != ra {
                    self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
                }
            } else if !self.movi_into(acc, rd) {
                let (base, off) = self.mloc(acc);
                self.mem(mkind(self.cr.vt(acc), true), true, rd, base, off);
            }
        }
        let rm: u32 = if y != VNONE {
            (ry - V0) as u32 << 16
        } else {
            0u32
        };
        self.emit(wq | (rd - V0) as u32 | (rx - V0) as u32 << 5 | rm);
    }

    pub(module) fn vcmp(self: &mut Self, i: u32, t: Inst) {
        let vt = self.cr.vt(t.a);
        let lt = lane_type(vt);
        let nb = type_bytes(vt, 8);
        if in_vreg(vt) {
            let (w, swap) = neon_cmp(t.aux, lt);
            if swap {
                self.neon_reg(w, i, t.b, t.a, VNONE, nb);
            } else {
                self.neon_reg(w, i, t.a, t.b, VNONE, nb);
            }
            if t.aux == C_NE || t.aux == C_UNE {
                let rd = self.cr.va[self.cr.vx(i) as usize].reg;
                self.emit(a::v2op(nb == 16, a::V2_NOT, 0, rd - V0, rd - V0));
            }
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let ml = lane_type(mask_type(vt));
        let x = self.tmp(false);
        if is_float(lt) {
            let dd = lt == T_F64;
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            let mut c2: u32 = NONE;
            let cond = fcond(t.aux, &mut c2);
            for k in 0..lanes(vt) {
                self.ld_lane(fa, t.a, k, lt, false, false);
                self.ld_lane(fb, t.b, k, lt, false, false);
                self.emit(a::fcmp(dd, fa - V0, fb - V0));
                self.emit(a::csel(true, 1, 0, x, a::ZR, a::ZR, a::invert(cond)));
                if c2 != NONE {
                    self.emit(a::csel(true, 1, 0, x, x, a::ZR, a::invert(c2)));
                }
                self.st_lane(x, d, k, ml, false);
            }
            return;
        }
        let y = self.tmp(false);
        let sg = signed_cond(t.aux);
        for k in 0..lanes(vt) {
            self.ld_lane(x, t.a, k, lt, sg, false);
            self.ld_lane(y, t.b, k, lt, sg, false);
            self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
            self.emit(a::csel(true, 1, 0, x, a::ZR, a::ZR, a::invert(icond(t.aux))));
            self.st_lane(x, d, k, ml, false);
        }
    }

    pub(module) fn wconst_reg(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let q = type_bytes(t.ty, 8) == 16;
        let w0 = b.words[t.a as usize];
        let w1 = if q {
            b.words[t.a as usize + 1]
        } else {
            w0
        };
        let rd = self.def(i) - V0;
        let mv = if w0 == w1 {
            movi_of(w0)
        } else {
            NONE
        };
        if mv != NONE {
            self.emit(mv | a::on(q, 1u32 << 30) | rd as u32);
            return;
        }
        let e: u32 = if w0 != w1 || w0 >> 32 != (w0 & 0xFFFFFFFF) {
            8
        } else if (w0 >> 16 & 0xFFFF) != (w0 & 0xFFFF) {
            4
        } else {
            2
        };
        if w0 == w1 && (q || e < 8) {
            self.mov_imm(a::IP0 as u8, w0 & ast::pick(e == 2, 0xFFFF, u64::MAX), e == 8);
            self.emit(0x0E000C00 | a::on(q, 1u32 << 30) | e << 16 | a::IP0 << 5 | rd as u32);
            return;
        }
        if q {
            let k = self.cr.const_sym("__sc_k.", [w0, w1]);
            self.reloc(a::R_PAGE21, k, 0);
            self.emit(a::adr(true, a::IP1, 0));
            self.reloc(a::R_PAGEOFF12, k, 0);
            self.emit(a::ldst_uimm(a::M_VQ, true, rd, a::IP1, 0));
            return;
        }
        self.mov_imm(a::IP0 as u8, w0, true);
        self.emit(a::fmov_gv(true, true, rd, a::IP0 as u8));
    }

    fn operand_in(self: &mut Self, v: Value, scratch: u8) u8 {
        if (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize] && self.cr.b().insts[v as usize].op == O_LOAD {
            let l = self.cr.b().insts[v as usize];
            let (base, off) = self.addr(l.a, l.c as i32);
            self.mem(mkind(l.ty, true), true, scratch, base, off);
            return scratch;
        }
        return self.vec_use(v, scratch);
    }

    const fn ld3_free(self: &Self, r: u8) bool {
        if r == V0 + 30 || r == V0 + 31 {
            return true;
        }
        let x = self.cr.owner[r as usize];
        return (valloc() & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy) & bit(r)) != 0 && (x == NONE || self.cr.va[x as usize].home != H_FIXED);
    }

    fn ld3(self: &mut Self, i: u32, t: Inst) {
        let f = self.cr.lv.ld3_field(self.cr.b(), i);
        let lo = if self.ld3_free(V0 + 29) {
            29u32
        } else if self.ld3_free(V0) {
            30u32
        } else {
            NONE
        };
        let b = self.cr.b();
        if lo == NONE {
            let ops: [Value; 4] = [b.pool[t.a as usize], b.pool[(t.a + 1) as usize], b.pool[(t.a + 2) as usize], VNONE];
            self.tbl_lanes(i, t, &ops);
            return;
        }
        let other = ast::pick(lo == 29, V0 + 29, V0);
        place::evict(self, other);
        self.cr.tmps |= bit(other);
        let l0 = b.insts[b.pool[t.a as usize] as usize];
        let (base, off) = self.addr(l0.a, l0.c as i32);
        let rp = if base == a::SP || base == a::FP || off != 0 {
            self.add_off(a::IP1 as u8, base, off);
            a::IP1
        } else {
            base
        };
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let size = (nb / lanes(t.ty)).trailing_zeros() as u32;
        self.emit(0x0C404000 | a::on(q, 1u32 << 30) | size << 10 | rp << 5 | lo);
        let rd = (self.def_step(i) - V0) as u32;
        let rf = (lo + f) % 32;
        if rd != rf {
            self.emit(0x0EA01C00 | a::on(q, 1u32 << 30) | rf << 16 | rf << 5 | rd);
        }
    }

    fn load_v30_const(self: &mut Self, q: bool, w: [u64; 2]) {
        if q {
            let k = self.cr.const_sym("__sc_k.", [w[0], w[1]]);
            self.reloc(a::R_PAGE21, k, 0);
            self.emit(a::adr(true, a::IP1, 0));
            self.reloc(a::R_PAGEOFF12, k, 0);
            self.emit(a::ldst_uimm(a::M_VQ, true, 30, a::IP1, 0));
        } else {
            self.mov_imm(a::IP0 as u8, w[0], true);
            self.emit(a::fmov_gv(true, true, 30, a::IP0 as u8));
        }
    }

    fn tbl_lanes(self: &mut Self, i: u32, t: Inst, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let n = lanes(t.ty);
        let eb = nb / n;
        let acc = self.tmp(true) - V0;
        for o in 0..t.b {
            let mut w: [u64; 2] = [0, 0];
            for m in 0..n {
                let j = self.cr.b().pool[(t.c + 1 + m) as usize];
                for y in 0..eb {
                    let byte = if j / n == o {
                        (j % n * eb + y) as u64
                    } else {
                        0xFF
                    };
                    let at = m * eb + y;
                    w[(at / 8) as usize] = w[(at / 8) as usize] | byte << (at % 8 * 8) as u64;
                }
            }
            let ro = self.operand_in(ops[o as usize], V0 + 31) - V0;
            self.load_v30_const(q, w);
            self.emit(
                0x0E000000 | a::on(q, 1u32 << 30) | 30u32 << 16 | a::on(o != 0, 1u32 << 12) | ro as u32 << 5 | acc as u32,
            );
        }
        let rd = (self.def_step(i) - V0) as u32;
        self.emit(0x0EA01C00 | a::on(q, 1u32 << 30) | acc as u32 << 16 | acc as u32 << 5 | rd);
    }

    fn emit_perm(self: &mut Self, i: u32, t: Inst, pp: lv::PermPlan, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let eb = type_bytes(lane_type(t.ty), 8);
        if pp.kind == lv::PK_ID {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let rd = self.def_step(i);
            if rd != rx {
                self.emit(a::vmov(q, rd - V0, rx - V0));
            }
            return;
        }
        if pp.kind == lv::PK_DUP {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let rd = self.def_step(i);
            let imm5 = eb | pp.arg << eb.trailing_zeros() as u32 + 1;
            self.emit(0x0E000400 | a::on(q, 1u32 << 30) | imm5 << 16 | (rx - V0) as u32 << 5 | (rd - V0) as u32);
            return;
        }
        if pp.kind == lv::PK_ROT {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let ry = if pp.src2 == pp.src {
                rx
            } else {
                self.vec_use(ops[pp.src2 as usize], V0 + 31)
            };
            let rd = self.def_step(i);
            self.emit(
                0x2E000000 | a::on(q, 1u32 << 30) | (ry - V0) as u32 << 16 | pp.arg << 11 | (rx - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return;
        }
        if pp.kind == lv::PK_REV {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let rd = self.def_step(i);
            let mut src = rx;
            if (pp.arg as u8 & lv::PERM_REV8) != 0 {
                self.emit(
                    0x0E200800 | a::on(q, 1u32 << 30) | vsize(eb) << 22 | (src - V0) as u32 << 5 | (rd - V0) as u32,
                );
                src = rd;
            }
            if (pp.arg as u8 & lv::PERM_SWAP8) != 0 {
                self.emit(0x6E000000 | (src - V0) as u32 << 16 | 8 << 11 | (src - V0) as u32 << 5 | (rd - V0) as u32);
            }
            return;
        }
        if pp.kind == lv::PK_ZIP {
            let w: u32 = if pp.arg == lv::PZIP_LO {
                0x0E003800
            } else if pp.arg == lv::PZIP_HI {
                0x0E007800
            } else if pp.arg == lv::PUZP_LO {
                0x0E001800
            } else {
                0x0E005800
            };
            self.neon_reg(w | vsize(eb) << 22, i, ops[pp.src as usize], ops[pp.src2 as usize], VNONE, nb);
            return;
        }
        if pp.kind == lv::PK_TBL1 {
            let n = lanes(t.ty);
            let mut w: [u64; 2] = [0, 0];
            for m in 0..n {
                let j = self.cr.b().pool[(t.c + 1 + m) as usize] % n;
                for y in 0..eb {
                    let at = m * eb + y;
                    w[(at / 8) as usize] |= (j * eb + y) as u64 << (at % 8 * 8) as u64;
                }
            }
            let ro = self.operand_in(ops[pp.src as usize], V0 + 31) - V0;
            self.load_v30_const(q, w);
            let rd = (self.def_step(i) - V0) as u32;
            self.emit(0x0E000000 | a::on(q, 1u32 << 30) | 30u32 << 16 | ro as u32 << 5 | rd);
            return;
        }
        self.tbl_lanes(i, t, ops);
    }

    pub(module) fn vunzip(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        if in_vreg(t.ty) {
            self.neon_reg(0x0E001800 | t.aux as u32 << 14 | vsize(type_bytes(lt, 8)) << 22, i, t.a, t.b, VNONE, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let x = self.tmp(false);
        for k in 0..n {
            let j = 2 * k + t.aux as u32;
            if j < n {
                self.ld_lane(x, t.a, j, lt, false, true);
            } else {
                self.ld_lane(x, t.b, j - n, lt, false, true);
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    pub(module) fn vmulw(self: &mut Self, i: u32, t: Inst) {
        assert(in_vreg(t.ty), "a64gen: a widening product wider than a register (lir::wide splits it)");
        let rn = self.vec_use(t.a, V0 + 30);
        let rm = self.vec_use(t.b, V0 + 31);
        let rd = self.def(i);
        self.emit(mull_word(t, 0xC000) | (rm - V0) as u32 << 16 | (rn - V0) as u32 << 5 | (rd - V0) as u32);
    }

    pub(module) fn vsumw(self: &mut Self, i: u32, t: Inst) {
        let nt = self.cr.vt(t.b);
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        let ab = type_bytes(lt, 8);
        let mut eb = type_bytes(lane_type(nt), 8);
        let zero = zero_vec(self.cr.b(), t.a);
        if in_vreg(t.ty) {
            let q = a::on(nb == 16, 1u32 << 30);
            let mut rn = self.vec_use(t.b, V0 + 31);
            while 2 * eb < ab {
                self.emit(0x2E202800u32 | q | vsize(eb) << 22 | (rn - V0) as u32 << 5 | 31);
                rn = V0 + 31;
                eb *= 2;
            }
            if zero {
                let rd = self.def(i);
                self.emit(0x2E202800u32 | q | vsize(eb) << 22 | (rn - V0) as u32 << 5 | (rd - V0) as u32);
                return;
            }
            self.accumulate(0x2E206800u32 | q | vsize(eb) << 22, i, t.a, rn, NOREG);
            return;
        }
        if !zero {
            self.sync(t.a);
        }
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let x = self.tmp(false);
        let y = self.tmp(false);
        for k in 0..n {
            if zero {
                self.mov_imm(x, 0, true);
            } else {
                self.ld_lane(x, t.a, k, lt, false, true);
            }
            for j in 0..g {
                self.ld_lane(y, t.b, k * g + j, lane_type(nt), false, false);
                self.emit(a::addsub_reg(true, 0, false, x, x, y, 0, 0));
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    pub(module) const fn dot_reg(self: &Self, t: Inst) bool {
        let sh = ast::pick((t.aux & DOT_SIGNED) != 0, 8u32, 0u32);
        return t.op == O_VDOT && in_vreg(t.ty) && type_bytes(lane_type(t.ty), 8) == 4 && type_bytes(
            lane_type(self.cr.vt(t.b)),
            8,
        ) == 1 && (self.cpu().vec_dot >> sh & 1) != 0;
    }

    pub(module) fn vdot(self: &mut Self, i: u32, t: Inst) {
        let nt = self.cr.vt(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        if self.dot_reg(t) {
            let q = a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30);
            let rn = self.vec_use(t.b, V0 + 30);
            let rm = self.vec_use(t.c, V0 + 31);
            self.accumulate(0x0E809400u32 | q | a::on(!sg, 1u32 << 29), i, t.a, rn, rm);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let x = self.tmp(false);
        let y = self.tmp(false);
        let z = self.tmp(false);
        for k in 0..n {
            self.ld_lane(x, t.a, k, lt, false, true);
            for j in 0..g {
                self.ld_lane(y, t.b, k * g + j, lane_type(nt), sg, false);
                self.ld_lane(z, t.c, k * g + j, lane_type(nt), sg, false);
                self.emit(a::madd(true, false, x, y, z, x));
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    pub(module) fn vzip(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        if in_vreg(t.ty) {
            let w = ast::pick(t.op == O_VZIPLO, 0x0E003800u32, 0x0E007800u32);
            self.neon_reg(w | vsize(type_bytes(lt, 8)) << 22, i, t.a, t.b, VNONE, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let h = if t.op == O_VZIPHI {
            n / 2
        } else {
            0
        };
        let x = self.tmp(false);
        for k in 0..n / 2 {
            self.ld_lane(x, t.a, h + k, lt, false, true);
            self.st_lane(x, d, 2 * k, lt, true);
            self.ld_lane(x, t.b, h + k, lt, false, true);
            self.st_lane(x, d, 2 * k + 1, lt, true);
        }
    }

    const fn zero_lanes(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op == O_SPLAT && (t.a & (VPARAM | VFLAG)) == 0 {
            let x = b.insts[t.a as usize];
            return (x.op == O_ICONST || x.op == O_FCONST) && x.a == 0 && x.b == 0;
        }
        if t.op != O_WCONST {
            return false;
        }
        for q in 0..t.b {
            if b.words[(t.a + q) as usize] != 0 {
                return false;
            }
        }
        return true;
    }

    pub(module) fn vlane(self: &mut Self, i: u32, t: Inst) {
        let k = t.aux as u32;
        if t.op == O_VEXTRACT {
            let eb = type_bytes(t.ty, 8);
            if in_vreg(self.cr.vt(t.a)) {
                let rv = self.vec_use(t.a, V0 + 31) as u32 - V0 as u32;
                if is_float(t.ty) && k == 0 {
                    let _ = self.def_from(i, t.a, (rv + V0 as u32) as u8);
                    return;
                }
                let rd = self.def(i) as u32;
                let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
                if is_float(t.ty) {
                    self.emit(0x5E000400 | imm5 << 16 | rv << 5 | rd - V0 as u32);
                } else {
                    self.emit(0x0E003C00 | a::on(eb == 8, 1u32 << 30) | imm5 << 16 | rv << 5 | rd);
                }
                return;
            }
            let rd = self.def(i);
            self.ld_lane(rd, t.a, k, t.ty, false, false);
            return;
        }
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(t.ty, 8);
        if !in_vreg(t.ty) {
            let (sb, so) = self.mloc(t.a);
            let rs = self.reg(t.b);
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, sb, so, nb);
            self.st_lane(rs, d, k, lt, false);
            return;
        }
        if (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] {
            // A lane of a vector in a register (`lv::FOLD_LANE`): DUP (scalar) when inserting into lane 0
            // of zeros (zeros upper lanes in one instruction), else element-to-element INS Vd.T[k], Vn.T[j].
            let x = self.cr.b().insts[t.b as usize];
            let sh = eb.trailing_zeros() as u32;
            let j = x.aux as u32;
            let mut rv = self.vec_use(x.a, V0 + 31);
            if k == 0 && self.zero_lanes(t.a) {
                let rd = self.def(i);
                if j == 0 && eb >= 4 {
                    self.emit(ast::pick(eb == 8, 0x1E604000u32, 0x1E204000) | (rv - V0) as u32 << 5 | (rd - V0) as u32);
                } else {
                    let imm5 = (j << 1 | 1) << sh;
                    self.emit(0x5E000400 | imm5 << 16 | (rv - V0) as u32 << 5 | (rd - V0) as u32);
                }
                return;
            }
            let ra = self.vec_use(t.a, V0 + 30);
            let rd = if self.takes(i, t.a, ra) {
                ra
            } else {
                self.def(i)
            };
            if ra != rd && rv == rd {
                self.emit(a::vmov(true, 31, rd - V0));
                rv = V0 + 31;
            }
            if ra != rd {
                self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
            }
            let imm5 = (k << 1 | 1) << sh;
            self.emit(0x6E000400 | imm5 << 16 | j << sh << 11 | (rv - V0) as u32 << 5 | (rd - V0) as u32);
            return;
        }
        if k == 0 && eb >= 4 && self.zero_lanes(t.a) {
            let rs = self.reg(t.b) as u32;
            let rd = self.def(i) as u32 - V0 as u32;
            if is_float(lt) {
                self.emit(ast::pick(eb == 8, 0x1E604000u32, 0x1E204000) | rs - V0 as u32 << 5 | rd);
            } else {
                self.emit(ast::pick(eb == 8, 0x9E670000u32, 0x1E270000) | rs << 5 | rd);
            }
            return;
        }
        let mut rs = self.reg(t.b) as u32;
        let ra = self.vec_use(t.a, V0 + 30);
        let rd = if self.takes(i, t.a, ra) {
            ra
        } else {
            self.def(i)
        };
        if is_float(lt) && rs == rd as u32 {
            self.emit(a::vmov(true, 31, rd - V0));
            rs = V0 as u32 + 31;
        }
        if ra != rd {
            self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
        }
        let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
        if is_float(lt) {
            self.emit(0x6E000400 | imm5 << 16 | rs - V0 as u32 << 5 | (rd - V0) as u32);
        } else {
            self.emit(0x4E001C00 | imm5 << 16 | rs << 5 | (rd - V0) as u32);
        }
    }

    pub(module) fn vsel(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let sz = type_bytes(lane_type(t.ty), 8).trailing_zeros() as u32;
        let folded = (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize];
        if folded || in_vreg(t.ty) && self.holds_pred(t.a, sz) {
            if folded && !self.holds_pred(t.a, sz) {
                let c = self.cr.b().insts[t.a as usize];
                self.set_pred(c.aux, c.a, c.b, sz, lanes(t.ty));
            }
            let rn = self.vec_use(t.b, V0 + 30) as u32 - V0 as u32;
            let rm = self.vec_use(t.c, V0 + 31) as u32 - V0 as u32;
            let rd = self.def_step(i) as u32 - V0 as u32;
            self.emit(a::sve_sel(sz, rd, 0, rn, rm));
            return;
        }
        if in_vreg(t.ty) {
            self.vsel_neon(i, t, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let m = self.tmp(false);
        let x = self.tmp(false);
        let y = self.tmp(false);
        for k in 0..lanes(t.ty) {
            self.ld_lane(m, t.a, k, lt, false, true);
            self.ld_lane(x, t.b, k, lt, false, true);
            self.ld_lane(y, t.c, k, lt, false, true);
            self.emit(a::logic_reg(true, 0, false, x, x, m, 0, 0));
            self.emit(a::logic_reg(true, 0, true, y, y, m, 0, 0));
            self.emit(a::logic_reg(true, 1, false, x, x, y, 0, 0));
            self.st_lane(x, d, k, lt, true);
        }
    }

    pub(module) fn half_conv(self: &mut Self, i: u32, t: Inst) {
        let h = self.hform[i as usize];
        if t.op == O_HTOF {
            let ra = self.reg(t.a) as u32;
            let rd = self.def(i) as u32 - V0 as u32;
            self.emit(a::fmov_gv(false, true, rd, ra));
            if !h {
                self.emit(a::fcvt_h(true, rd, rd));
            }
            return;
        }
        let ra = self.reg(t.a) as u32 - V0 as u32;
        let rd = self.def(i) as u32;
        if h {
            self.emit(a::fmov_gv(false, false, rd, ra));
            return;
        }
        let s = 31u32;
        self.emit(a::fcvt_h(false, s, ra));
        self.emit(a::fmov_gv(false, false, rd, s));
    }

    pub(module) fn splat(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        if !in_vreg(t.ty) {
            let r = self.reg(t.a);
            let d = self.cr.mdef(i);
            for k in 0..lanes(t.ty) {
                self.st_lane(r, d, k, lt, false);
            }
            return;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            let x = self.cr.b().insts[t.a as usize];
            let rv = self.vec_use(x.a, V0 + 30);
            let rd = self.def(i);
            let imm5 = eb | x.aux as u32 << eb.trailing_zeros() as u32 + 1;
            self.emit(
                0x0E000400 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | imm5 << 16 | (rv - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return;
        }
        let rs = self.reg(t.a);
        let rd = self.def(i);
        let w = a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | eb << 16 | (rd - V0) as u32;
        if is_float(lt) {
            self.emit(0x0E000400 | w | (rs - V0) as u32 << 5);
        } else {
            self.emit(0x0E000C00 | w | rs as u32 << 5);
        }
    }

    pub(module) fn vec_use(self: &mut Self, v: Value, scratch: u8) u8 {
        let r = self.cr.va[self.cr.vx(v) as usize].reg;
        if r == NOREG && self.movi_into(v, scratch) {
            return scratch;
        }
        return gc::vec_use(self, v, scratch);
    }

    // If `v` is a uniform 1-instruction `movi_of` vector constant, emit MOVI into `dst` and return true.
    pub(module) fn movi_into(self: &mut Self, v: Value, dst: u8) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op != O_WCONST || !in_vreg(t.ty) {
            return false;
        }
        let q = type_bytes(t.ty, 8) == 16;
        let w0 = b.words[t.a as usize];
        let w1 = if q {
            b.words[t.a as usize + 1]
        } else {
            w0
        };
        if w0 != w1 {
            return false;
        }
        let mv = movi_of(w0);
        if mv == NONE {
            return false;
        }
        self.emit(mv | a::on(q, 1u32 << 30) | (dst - V0) as u32);
        return true;
    }

    const fn can_take_vec(self: &Self, v: Value, a: Value, ra: u8) bool {
        if ra == NOREG || ra < V0 || (valloc() & bit(ra)) == 0 {
            return false;
        }
        let x = self.cr.vx(v);
        if self.cr.va[x as usize].home == H_FIXED || self.cr.homed(x) {
            return false;
        }
        let xa = self.cr.vx(a);
        let own = self.cr.owner[ra as usize];
        let temp = own == NONE && (self.cr.tmps & bit(ra)) != 0;
        let dies = own == xa && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos && (!self.cr.lv.seg_val(
            xa,
        ) || self.cr.lv.releases_reg(self.cr.b(), self.cr.pos, self.cr.cur, xa, ra));
        return temp || dies;
    }

    fn vsel_neon(self: &mut Self, i: u32, t: Inst, nb: u32) {
        let ra0 = self.cr.va[self.cr.vx(t.a) as usize].reg;
        let rb0 = self.cr.va[self.cr.vx(t.b) as usize].reg;
        let rc0 = self.cr.va[self.cr.vx(t.c) as usize].reg;
        let xi = self.cr.vx(i);
        let hr = if self.cr.va[xi as usize].home == H_FIXED {
            self.cr.va[xi as usize].reg
        } else if self.cr.homed(xi) {
            self.cr.seg_reg[self.cr.lv.seg_of(xi, self.cr.pos) as usize]
        } else {
            NOREG
        };
        let mut mode: u32 = 1;
        let mut acc = t.a;
        let mut x = t.b;
        let mut y = t.c;
        let mut matched = true;
        if hr != NOREG {
            if hr == ra0 {
                mode = 1;
            } else if hr == rc0 {
                mode = 2;
                acc = t.c;
                x = t.b;
                y = t.a;
            } else if hr == rb0 {
                mode = 3;
                acc = t.b;
                x = t.c;
                y = t.a;
            } else {
                matched = false;
            }
        } else if t.a != t.b && t.a != t.c && self.can_take_vec(i, t.a, ra0) {
            mode = 1;
        } else if t.c != t.a && t.c != t.b && self.can_take_vec(i, t.c, rc0) {
            mode = 2;
            acc = t.c;
            x = t.b;
            y = t.a;
        } else if t.b != t.a && t.b != t.c && self.can_take_vec(i, t.b, rb0) {
            mode = 3;
            acc = t.b;
            x = t.c;
            y = t.a;
        } else {
            matched = false;
        }
        if !matched {
            if ra0 == NOREG {
                mode = 1;
            } else if rc0 == NOREG {
                mode = 2;
                acc = t.c;
                x = t.b;
                y = t.a;
            } else if rb0 == NOREG {
                mode = 3;
                acc = t.b;
                x = t.c;
                y = t.a;
            }
        }
        let rx = self.vec_use(x, V0 + 30);
        let ry = self.vec_use(y, V0 + 31);
        let ra = self.cr.va[self.cr.vx(acc) as usize].reg;
        let rd = if ra != NOREG && acc != x && acc != y && self.takes(i, acc, ra) {
            ra
        } else {
            if ra != NOREG {
                self.cr.lock |= bit(ra);
            }
            self.def(i)
        };
        if rd != ra {
            if ra != NOREG {
                self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
            } else if !self.movi_into(acc, rd) {
                let (base, off) = self.mloc(acc);
                self.mem(mkind(self.cr.vt(acc), true), true, rd, base, off);
            }
        }
        self.emit(a::v3op(nb == 16, a::V3_EOR, mode, rd - V0, rx - V0, ry - V0));
    }

    fn mask_reg(self: &mut Self, i: u32, c: u8, sg: bool, lt: u8, nb: u32, ops: &[Value; 4]) {
        let q = nb == 16;
        let fl = is_float(lt);
        let sz = (lt == T_F64) as u32;
        let rx = self.vec_use(ops[0], V0 + 30) - V0;
        let m = self.tmp(true);
        let mv = (m - V0) as u32;
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
            let ry = self.vec_use(ops[1], V0 + 31) - V0;
            let (w, swap) = neon_cmp(simd_cond(c, sg, fl), lt);
            let (p, r) = if swap {
                (ry, rx)
            } else {
                (rx, ry)
            };
            self.emit(w | a::on(q, 1u32 << 30) | mv | p as u32 << 5 | r as u32 << 16);
            if c == core::SIMD_CMP_NE {
                self.emit(a::v2op(q, a::V2_NOT, 0, mv, mv));
            }
        } else if c == core::SIMD_IS_NAN {
            self.emit(a::v3op(q, 0x1C, sz, mv, rx, rx));
            self.emit(a::v2op(q, a::V2_NOT, 0, mv, mv));
        } else if c == core::SIMD_IS_SIGN_NEG {
            self.emit(0x0E20A800 | a::on(q, 1u32 << 30) | vsize(type_bytes(lt, 8)) << 22 | rx as u32 << 5 | mv);
        } else {
            let inf = self.tmp(true);
            let ib = ast::pick(sz != 0, 0x7FF0000000000000u64, 0x7F8000007F800000u64);
            self.vwords(inf, ib, ib, q);
            if c == core::SIMD_IS_FINITE {
                self.emit(a::v3op(q, 0x3D, 2 | sz, mv, inf - V0, rx));
            } else {
                self.emit(a::v3op(q, 0x3D, sz, mv, rx, inf - V0));
            }
        }
        let mk = self.def(i);
        self.mask_bits(mk, m, type_bytes(lt, 8), nb);
    }

    fn mask_bits(self: &mut Self, mk: u8, m: u8, eb: u32, nb: u32) {
        let q = nb == 16;
        let n = nb / eb;
        let mv = (m - V0) as u32;
        let w = self.tmp(true);
        let wv = (w - V0) as u32;
        self.lane_bits(w, eb, q);
        self.emit(a::v3op(q, a::V3_AND, 0, mv, mv, wv));
        if n == 16 {
            self.emit(0x4E20BC00 | mv << 16 | mv << 5 | mv);
            self.emit(0x4E20BC00 | mv << 16 | mv << 5 | mv);
            self.emit(0x4E20BC00 | mv << 16 | mv << 5 | mv);
            self.emit(0x0E023C00 | mv << 5 | mk as u32);
            return;
        }
        if n == 2 && eb == 8 {
            self.emit(0x5EF1B800 | mv << 5 | mv);
            self.emit(a::fmov_gv(true, false, mk, mv));
            return;
        }
        if n == 2 {
            self.emit(0x0E20BC00 | 2u32 << 22 | mv << 16 | mv << 5 | mv);
        } else {
            self.emit(0x0E31B800 | a::on(q, 1u32 << 30) | vsize(eb) << 22 | mv << 5 | mv);
        }
        self.emit(a::fmov_gv(false, false, mk, mv));
    }

    fn lane_bits(self: &mut Self, w: u8, eb: u32, q: bool) {
        let (w0, w1) = if eb == 8 {
            (1u64, 2u64)
        } else if eb == 4 {
            (0x0000000200000001u64, 0x0000000800000004u64)
        } else if eb == 2 {
            (0x0008000400020001u64, 0x0080004000200010u64)
        } else {
            (0x8040201008040201u64, 0x8040201008040201u64)
        };
        self.vwords(w, w0, w1, q);
    }

    fn vwords(self: &mut Self, w: u8, w0: u64, w1: u64, q: bool) {
        let wv = (w - V0) as u32;
        self.mov_imm(a::IP0 as u8, w0, true);
        if q && w0 == w1 {
            self.emit(0x4E080C00 | a::IP0 << 5 | wv);
            return;
        }
        self.emit(a::fmov_gv(true, true, wv, a::IP0));
        if q {
            self.mov_imm(a::IP0 as u8, w1, true);
            self.emit(0x4E181C00 | a::IP0 << 5 | wv);
        }
    }

    fn choose_reg(self: &mut Self, i: u32, ops: &[Value; 4], lt: u8, nb: u32) {
        let q = nb == 16;
        let eb = type_bytes(lt, 8);
        let rx = self.vec_use(ops[1], V0 + 30) - V0;
        let ry = self.vec_use(ops[2], V0 + 31) - V0;
        let rm = self.reg(ops[0]) as u32;
        let m = self.tmp(true);
        let mv = (m - V0) as u32;
        let w = self.tmp(true);
        let wv = (w - V0) as u32;
        if eb == 1 && q {
            self.emit(0x4E020C00 | rm << 5 | mv);
            self.emit(0x4E001800 | mv << 16 | mv << 5 | wv);
            self.emit(0x4E005800 | mv << 16 | mv << 5 | mv);
            self.emit(0x4EC03800 | mv << 16 | wv << 5 | mv);
        } else {
            self.emit(0x0E000C00 | a::on(q, 1u32 << 30) | eb << 16 | rm << 5 | mv);
        }
        self.lane_bits(w, eb, q);
        self.emit(a::v3op(q, 0x11, vsize(eb), mv, mv, wv));
        let rd = self.def(i);
        self.emit(a::vmov(q, rd - V0, mv));
        self.emit(a::v3op(q, a::V3_EOR, 1, rd - V0, rx, ry));
    }

    pub(module) fn lane_panic_call(self: &mut Self, msg: str) {
        let os = self.cr.cstr(msg);
        self.reloc(a::R_PAGE21, os, 0);
        self.emit(a::adr(true, 1, 0));
        self.reloc(a::R_PAGEOFF12, os, 0);
        self.emit(a::add_imm(true, 1, 1, 0));
        self.noret_rels.push(self.cr.rels.len() as u32 | NORET_TERM);
        self.call_rt("__sc_lane_panic");
    }

    fn accumulate(self: &mut Self, w0: u32, i: u32, acc: Value, rn: u8, rm: u8) {
        let nb = type_bytes(self.cr.vt(acc), 8);
        let w = w0 | (rn - V0) as u32 << 5 | if rm == NOREG {
            0
        } else {
            (rm - V0) as u32 << 16
        };
        let xa = self.cr.vx(acc);
        let ra = self.cr.va[xa as usize].reg;
        if (acc & (VPARAM | VFLAG)) == 0 && ra != NOREG && ra != rn && ra != rm && self.cr.owner[ra as usize] == xa && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos && self.takes(
            i,
            acc,
            ra,
        ) {
            self.emit(w | (ra - V0) as u32);
            return;
        }
        let rd = self.def_step(i);
        let r = if rd == rn || rd == rm {
            self.tmp(true)
        } else {
            rd
        };
        if ra == NOREG {
            if !self.movi_into(acc, r) {
                let (base, off) = self.mloc(acc);
                self.mem(mkind(self.cr.vt(acc), true), true, r, base, off);
            }
        } else if ra != r {
            self.emit(a::vmov(nb == 16, r - V0, ra - V0));
        }
        self.emit(w | (r - V0) as u32);
        if r != rd {
            self.emit(a::vmov(nb == 16, rd - V0, r - V0));
        }
    }

    // Emit NEON (AdvSIMD) vector arithmetic, shifts, widening add/mul idioms
    // (`addw`/`subw`/`mlal`), and unary ops (`neg`/`not`/`fsqrt`) for 64-bit
    // and 128-bit vector types, falling back to lane-wise scalar ops when needed.
    pub(module) fn vec_arith(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true;
        }
        let op = t.op;
        if op == O_ADD {
            let p = self.cr.lv.vwadd_ext(self.cr.b(), t);
            if p != VNONE && self.cr.lv.pfold[p as usize] {
                let b = self.cr.b();
                let z = b.insts[b.insts[p as usize].a as usize];
                let acc = ast::pick(t.b == p, t.a, t.b);
                let rn = self.vec_use(acc, V0 + 30);
                let rm = self.vec_use(z.a, V0 + 31);
                let rd = self.def_step(i);
                self.emit(
                    0x2E201000u32 | a::on(z.op == O_VZIPHI, 1u32 << 30) | vsize(type_bytes(lane_type(z.ty), 8)) << 22 | (rd - V0) as u32 | (rn - V0) as u32 << 5 | (rm - V0) as u32 << 16,
                );
                return true;
            }
        }
        if op == O_FMUL && is_vec(t.ty) {
            let (sp_ok, rn, rm, h, l) = self.splat_lane_pair(t.a, t.b, lane_type(t.ty));
            if sp_ok {
                let rd = self.def_step(i);
                let dbl = lane_type(t.ty) == T_F64;
                self.emit(
                    0x0F809000u32 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | a::on(dbl, 1u32 << 22) | l << 21 | (rm - V0) as u32 << 16 | h << 11 | (rn - V0) as u32 << 5 | (rd - V0) as u32,
                );
                return true;
            }
        }
        if (op == O_ADD || op == O_SUB) && is_vec(t.ty) {
            let p = self.cr.lv.vmla_mul(self.cr.b(), t);
            if p != VNONE && self.cr.lv.pfold[p as usize] {
                let m = self.cr.b().insts[p as usize];
                let acc = ast::pick(t.b == p, t.a, t.b);
                let w = if m.op == O_VMULW {
                    mull_word(m, ast::pick(op == O_SUB, 0xA000u32, 0x8000u32))
                } else {
                    ast::pick(op == O_SUB, 0x2E209400u32, 0x0E209400u32) | vsize(type_bytes(lane_type(t.ty), 8)) << 22 | a::on(
                        type_bytes(t.ty, 8) == 16,
                        1u32 << 30,
                    )
                };
                let rn = self.vec_use(m.a, V0 + 30);
                let rm = self.vec_use(m.b, V0 + 31);
                self.accumulate(w, i, acc, rn, rm);
                return true;
            }
            let s = if op == O_ADD {
                self.cr.lv.vsra_shift(self.cr.b(), t)
            } else {
                VNONE
            };
            if s != VNONE && self.cr.lv.pfold[s as usize] {
                let sh = self.cr.b().insts[s as usize];
                let k = self.cr.lv.vshimm(self.cr.b(), sh);
                let acc = ast::pick(t.b == s, t.a, t.b);
                let bits = 8 * type_bytes(lane_type(t.ty), 8);
                let w = ast::pick(sh.op == O_ASHR, 0x0F001400u32, 0x2F001400u32) | 2 * bits - k << 16 | a::on(
                    type_bytes(t.ty, 8) == 16,
                    1u32 << 30,
                );
                let rn = self.vec_use(sh.a, V0 + 31);
                self.accumulate(w, i, acc, rn, NOREG);
                return true;
            }
        }
        if (op == O_OR || op == O_ADD || op == O_XOR) && is_vec(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.lv.pfold[t.b as usize] {
            let (xv, rk) = self.cr.lv.vrot_of(self.cr.b(), t);
            if xv != VNONE && rk != 0 {
                let nb = type_bytes(t.ty, 8);
                let eb = type_bytes(lane_type(t.ty), 8);
                let bits = 8 * eb;
                let q = a::on(nb == 16, 1u32 << 30);
                if eb == 4 && rk == 16 {
                    let rx = (self.vec_use(xv, V0 + 30) - V0) as u32;
                    let rd = (self.def(i) - V0) as u32;
                    self.emit(0x2E600800 | q | rx << 5 | rd);
                    return true;
                }
                let rx_r = self.vec_use(xv, V0 + 30);
                let l0 = self.cr.lock;
                self.cr.lock |= bit(rx_r);
                let rd_r = self.def(i);
                self.cr.lock = l0;
                let rx = (rx_r - V0) as u32;
                let rd = (rd_r - V0) as u32;
                let lk = bits - rk;
                if rd != rx {
                    self.emit(0x0F005400 | q | bits + lk << 16 | rx << 5 | rd);
                    self.emit(0x2F001400 | q | 2 * bits - rk << 16 | rx << 5 | rd);
                } else {
                    self.emit(0x0F005400 | q | bits + lk << 16 | rx << 5 | 31u32);
                    self.emit(0x2F001400 | q | 2 * bits - rk << 16 | rx << 5 | 31u32);
                    self.emit(a::vmov(nb == 16, rd, 31u32));
                }
                return true;
            }
        }
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let nb = type_bytes(t.ty, 8);
        let mut un = false;
        let w = neon_of_op(op, lt, &mut un);
        let y = ast::pick(un, VNONE, t.b);
        let k = self.cr.lv.vshimm(self.cr.b(), t);
        if k != NONE {
            let bits = 8 * type_bytes(lt, 8);
            let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
            let rd = (self.def(i) - V0) as u32;
            let q = a::on(nb == 16, 1u32 << 30);
            if k == 0 {
                if rd != rx {
                    self.emit(a::vmov(nb == 16, rd, rx));
                }
            } else if op == O_SHL {
                self.emit(0x0F005400 | q | bits + k << 16 | rx << 5 | rd);
            } else {
                let base: u32 = ast::pick(op == O_ASHR, 0x0F000400, 0x2F000400);
                self.emit(base | q | 2 * bits - k << 16 | rx << 5 | rd);
            }
            return true;
        }
        if w != NONE && in_vreg(t.ty) {
            self.neon_reg(w, i, t.a, y, VNONE, nb);
            return true;
        }
        if op == O_MUL && in_vreg(t.ty) && lt == T_I64 && nb == 16 {
            self.mul64_reg(i, t.a, t.b);
            return true;
        }
        if (op == O_LSHR || op == O_ASHR) && in_vreg(t.ty) {
            let s = vsize(type_bytes(lt, 8));
            let rx = self.vec_use(t.a, V0 + 30);
            let ry = self.vec_use(t.b, V0 + 31);
            let rd = self.def(i);
            let m = self.tmp(true);
            self.emit(a::v2op(nb == 16, a::V2_NEG, s, m - V0, ry - V0));
            let sh = ast::pick(op == O_ASHR, 0x0E204400u32, 0x2E204400u32);
            self.emit(
                sh | a::on(nb == 16, 1u32 << 30) | s << 22 | (m - V0) as u32 << 16 | (rx - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        self.sync(t.a);
        if y != VNONE {
            self.sync(y);
        }
        let d = self.cr.mdef(i);
        if w != NONE && nb >= 8 {
            self.neon(w, d, t.a, y, VNONE, nb);
            return true;
        }
        if is_float(lt) {
            let dd = lt == T_F64;
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            let f = if op == O_FADD {
                a::FP_ADD
            } else if op == O_FSUB {
                a::FP_SUB
            } else if op == O_FMUL {
                a::FP_MUL
            } else {
                a::FP_DIV
            };
            for k in 0..n {
                self.ld_lane(fa, t.a, k, lt, false, false);
                if op == O_FNEG || op == O_FSQRT {
                    self.emit(
                        a::fp1(dd, a::on(op == O_FNEG, a::FP_NEG) | a::on(op == O_FSQRT, a::FP_SQRT), fa - V0, fa - V0),
                    );
                } else {
                    self.ld_lane(fb, t.b, k, lt, false, false);
                    self.emit(a::fp2(dd, f, fa - V0, fa - V0, fb - V0));
                }
                self.st_lane(fa, d, k, lt, false);
            }
            return true;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM;
        let x = self.tmp(false);
        let yr = self.tmp(false);
        let z = self.tmp(false);
        for k in 0..n {
            self.ld_lane(x, t.a, k, lt, sg, false);
            if !un {
                self.ld_lane(yr, t.b, k, lt, sg, false);
            }
            self.int_lane(op, x, yr, z);
            self.st_lane(x, d, k, lt, false);
        }
        return true;
    }

    pub(module) fn vec_mulh(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let lb = type_bits(lt, 8);
        let s = vsize(type_bytes(lt, 8));
        let nb = type_bytes(t.ty, 8);
        let mull = 0x0E20C000u32 | a::on(t.op == O_MULHU, 1u32 << 29) | s << 22;
        let uzp2 = 0x4E005800u32 | s << 22;
        if in_vreg(t.ty) {
            let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
            let ry = (self.vec_use(t.b, V0 + 31) - V0) as u32;
            let rd = (self.def(i) - V0) as u32;
            let lo = (self.tmp(true) - V0) as u32;
            self.emit(mull | ry << 16 | rx << 5 | lo);
            if nb == 8 {
                self.emit(0x0F008400u32 | lb << 16 | lo << 5 | rd);
                return;
            }
            let hi = (self.tmp(true) - V0) as u32;
            self.emit(mull | 1u32 << 30 | ry << 16 | rx << 5 | hi);
            self.emit(uzp2 | hi << 16 | lo << 5 | rd);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let lo = (self.tmp(true) - V0) as u32;
        let hi = (self.tmp(true) - V0) as u32;
        let mut at: u32 = 0;
        while at < nb {
            let (bx, ox) = self.lane(t.a, at, 1);
            self.mem(a::M_VQ, true, V0 + 30, bx, ox);
            let (by, oy) = self.lane(t.b, at, 1);
            self.mem(a::M_VQ, true, V0 + 31, by, oy);
            self.emit(mull | 31u32 << 16 | 30u32 << 5 | lo);
            self.emit(mull | 1u32 << 30 | 31u32 << 16 | 30u32 << 5 | hi);
            self.emit(uzp2 | hi << 16 | lo << 5 | 30);
            self.mem(a::M_VQ, false, V0 + 30, a::SP, d + at as i64);
            at += 16;
        }
    }

    fn int_lane(self: &mut Self, op: u8, x: u8, y: u8, z: u8) {
        if op == O_ADD || op == O_SUB {
            self.emit(a::addsub_reg(true, (op == O_SUB) as u32, false, x, x, y, 0, 0));
        } else if op == O_MUL {
            self.emit(a::mul(true, x, x, y));
        } else if op == O_SDIV || op == O_UDIV {
            self.emit(a::dp2(true, ast::pick(op == O_SDIV, a::DP2_SDIV, a::DP2_UDIV), x, x, y));
        } else if op == O_SREM || op == O_UREM {
            self.emit(a::dp2(true, ast::pick(op == O_SREM, a::DP2_SDIV, a::DP2_UDIV), z, x, y));
            self.emit(a::madd(true, true, x, z, y, x));
        } else if op == O_AND || op == O_OR || op == O_XOR {
            self.emit(a::logic_reg(true, op - O_AND, false, x, x, y, 0, 0));
        } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
            self.emit(a::dp2(true, a::DP2_LSLV + (op - O_SHL) as u32, x, x, y));
        } else if op == O_NEG {
            self.emit(a::addsub_reg(true, 1, false, x, a::ZR, x, 0, 0));
        } else {
            self.emit(a::logic_reg(true, 1, true, x, a::ZR, x, 0, 0));
        }
    }

    pub(module) fn clamp_lane(self: &mut Self, r: u8, tb: u32, signed: bool) {
        let hi: u64 = if signed {
            (1u64 << (tb - 1) as u64) - 1
        } else {
            (1u64 << tb as u64) - 1
        };
        self.mov_imm(a::IP0 as u8, hi, false);
        self.emit(a::addsub_reg(false, 1, true, a::ZR, r, a::IP0, 0, 0));
        self.emit(a::csel(false, 0, 0, r, a::IP0, r, ast::pick(signed, a::GT, a::HI)));
        if signed {
            self.mov_imm(a::IP0 as u8, ~hi & 0xFFFFFFFF, false);
            self.emit(a::addsub_reg(false, 1, true, a::ZR, r, a::IP0, 0, 0));
            self.emit(a::csel(false, 0, 0, r, a::IP0, r, a::LT));
        }
    }

    pub(module) const fn conv_reg(self: &Self, t: Inst) bool {
        return conv_reg_of(self.cr.b(), t);
    }

    fn mul64_reg(self: &mut Self, i: u32, va: Value, vb: Value) {
        let rx = (self.vec_use(va, V0 + 30) - V0) as u32;
        let ry = (self.vec_use(vb, V0 + 31) - V0) as u32;
        let al = (self.tmp(true) - V0) as u32;
        let bl = (self.tmp(true) - V0) as u32;
        let hi = (self.tmp(true) - V0) as u32;
        let rd = (self.def(i) - V0) as u32;
        self.emit(a::v2op(false, 0x12, 2, al, rx));
        self.emit(a::v2op(false, 0x12, 2, bl, ry));
        self.emit(0x0F208400 | rx << 5 | hi);
        self.emit(a::v3op(false, a::V3_MUL, 2, hi, hi, bl));
        self.emit(0x0F208400 | ry << 5 | rd);
        self.emit(a::v3op(false, 0x12, 2, hi, rd, al));
        self.emit(0x2EA0C000 | bl << 16 | al << 5 | rd);
        self.emit(a::v2op(false, 0x33, 2, hi, hi));
        self.emit(a::v3op(true, a::V3_ADD, 3, rd, rd, hi));
    }

    pub(module) fn vec_convert(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let fl = lane_type(self.cr.vt(t.a));
        let tl = lane_type(t.ty);
        if op == O_TRUNC && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_LSHR {
            let sh = self.cr.b().insts[t.a as usize];
            let k = self.cr.lv.vshimm(self.cr.b(), sh);
            let tb = type_bytes(tl, 8);
            let rx = (self.vec_use(sh.a, V0 + 30) - V0) as u32;
            let rd = (self.def(i) - V0) as u32;
            self.emit(0x0F008400u32 | tb * 16 - k << 16 | rx << 5 | rd);
            return;
        }
        let w = neon_conv(op, fl, tl);
        if w != NONE {
            let same = type_bytes(fl, 8) == type_bytes(tl, 8);
            let nb = ast::pick(same, type_bytes(t.ty, 8), 8u32);
            self.neon_reg(w, i, t.a, VNONE, VNONE, nb);
            return;
        }
        let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
        let rd = (self.def(i) - V0) as u32;
        if (op == O_SITOFP || op == O_UITOFP) && fl == T_I32 && tl == T_F64 {
            let ext = neon_conv(ast::pick(op == O_SITOFP, O_SEXT, O_ZEXT), T_I32, T_I64);
            let cvt = neon_conv(op, T_I64, T_F64) | 1u32 << 30;
            self.emit(ext | rx << 5 | rd);
            self.emit(cvt | rd << 5 | rd);
        } else if (op == O_FPTOSI || op == O_FPTOUI) && fl == T_F64 && tl == T_I32 {
            let cvt = neon_conv(op, T_F64, T_I64) | 1u32 << 30;
            self.emit(cvt | rx << 5 | rd);
            let nar = if t.aux == CV_UNCHECKED {
                a::v2op(false, 0x12, 2, rd, rd)
            } else {
                a::v2op(false, ast::pick(op == O_FPTOSI, 0x14u32, 0x34), 2, rd, rd)
            };
            self.emit(nar);
        } else {
            self.emit(neon_conv(O_FPEXT, T_F32, T_F64) | rx << 5 | rd);
            self.emit(neon_conv(op, T_F64, T_I64) | 1u32 << 30 | rd << 5 | rd);
        }
    }

    pub(module) fn vop(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true;
        }
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        let (code, sg) = gc::vop_unpack(&self.cr, t, &mut ops, &mut tys);
        let simd = code >= core::OP_SIMD && code < core::OP_CMP_LANES;
        let rule = if simd {
            core::simd_op((code - core::OP_SIMD) as u8).rule
        } else {
            0u8
        };
        let sc = if simd {
            (code - core::OP_SIMD) as u8
        } else {
            0u8
        };
        if (sc == core::SIMD_LOAD_MASKED_PTR || sc == core::SIMD_STORE_MASKED_PTR) && Gen::masked_reg(self.cr.b(), t) {
            self.masked_in_reg(i, sc == core::SIMD_STORE_MASKED_PTR, &ops, &tys);
            return true;
        }
        if self.cr.lv.ld3_field(self.cr.b(), i) != NONE {
            self.ld3(i, t);
            return true;
        }
        let pp = lv::classify_perm(self.cr.b(), t);
        if pp.kind != lv::PK_NONE && in_vreg(t.ty) {
            self.emit_perm(i, t, pp, &ops);
            return true;
        }
        if tbl_swizzle_of(self.cr.b(), t) {
            let rv = self.vec_use(ops[0], V0 + 30);
            let rx = self.vec_use(ops[1], V0 + 31);
            let rd = self.def_step(i);
            self.emit(
                0x0E000000 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | (rx - V0) as u32 << 16 | (rv - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        if rule == core::SR_REDUCE && in_vreg(tys[0]) && self.reduce_reg(i, t, sc, sg, ops[0], tys[0]) {
            return true;
        }
        if sc == core::SIMD_GATHER_UNCHECKED && Gen::gather_reg(self.cr.b(), t) {
            self.gather_in_reg(i, &ops, &tys);
            return true;
        }
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            let lt = lane_type(tys[0]);
            let lb = type_bits(lt, 8);
            let cnt = self.reg(ops[1]);
            let kr = self.tmp(false);
            self.emit(a::logic_imm(true, 0, kr, cnt, a::logical_imm(lb - 1, true)));
            let nb = type_bytes(t.ty, 8);
            let eb = type_bytes(lt, 8);
            if code == core::OP_SHR_SCALAR {
                self.emit(a::addsub_reg(true, 1, false, kr, a::ZR, kr, 0, 0));
            }
            self.emit(0x0E000C00 | a::on(nb == 16, 1u32 << 30) | eb << 16 | kr as u32 << 5 | 31);
            let u = code == core::OP_SHL_SCALAR || !sg;
            let w = a::on(u, 0x20000000) | 0x0E204400 | vsize(eb) << 22;
            self.neon_reg_m(w, i, ops[0], 31, nb);
            return true;
        }
        assert(simd, "a64gen: unlowered vector operation");
        self.vlanes(i, t, sc, sg, &ops, &tys);
        return true;
    }
}

pub(module) const fn a64_gp_arg(k: u32) u8 {
    return k as u8;
}

extend Gen {
    fn vlanes(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let (rule, vt, lt, eb, n, nb) = gc::vlanes_meta(t, c, tys);
        let fl = is_float(lt);
        let lane_test = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
        if n >= 2 && in_vreg(vt) && (rule == core::SR_MASK && lane_test || rule == core::SR_CHOOSE) {
            if rule == core::SR_CHOOSE {
                self.choose_reg(i, ops, lt, nb);
            } else {
                self.mask_reg(i, c, sg, lt, nb, ops);
            }
            return;
        }
        if c == core::SIMD_ABS_DIFF && in_vreg(t.ty) && in_vreg(vt) && (eb < 8 || nb == 16) {
            if eb < 8 {
                self.neon_reg(a::on(!sg, 0x20000000) | 0x0E207400 | vsize(eb) << 22, i, ops[0], ops[1], VNONE, nb);
                return;
            }
            let rx = (self.vec_use(ops[0], V0 + 30) - V0) as u32;
            let ry = (self.vec_use(ops[1], V0 + 31) - V0) as u32;
            let m = (self.tmp(true) - V0) as u32;
            let d1 = (self.tmp(true) - V0) as u32;
            let d2 = (self.tmp(true) - V0) as u32;
            let rd = (self.def_step(i) - V0) as u32;
            self.emit(a::v3op(true, ast::pick(sg, 0x06u32, 0x26), 3, m, rx, ry));
            self.emit(a::v3op(true, a::V3_SUB, 3, d1, rx, ry));
            self.emit(a::v2op(true, a::V2_NEG, 3, d2, d1));
            self.emit(0x6E601C00 | d2 << 16 | d1 << 5 | m);
            if rd != m {
                self.emit(a::vmov(true, rd, m));
            }
            return;
        }
        if !fl && eb == 8 && nb == 16 && in_vreg(t.ty) {
            if c == core::SIMD_WRAP_MUL {
                self.mul64_reg(i, ops[0], ops[1]);
                return;
            }
            if c == core::SIMD_MIN || c == core::SIMD_MAX {
                let rx = (self.vec_use(ops[0], V0 + 30) - V0) as u32;
                let ry = (self.vec_use(ops[1], V0 + 31) - V0) as u32;
                let m = (self.tmp(true) - V0) as u32;
                let rd = (self.def_step(i) - V0) as u32;
                self.emit(a::v3op(true, ast::pick(sg, 0x06u32, 0x26), 3, m, rx, ry));
                let pick_t = ast::pick(c == core::SIMD_MAX, rx, ry);
                let pick_f = ast::pick(c == core::SIMD_MAX, ry, rx);
                self.emit(0x6E601C00 | pick_f << 16 | pick_t << 5 | m);
                if rd != m {
                    self.emit(a::vmov(true, rd, m));
                }
                return;
            }
        }
        if (c == core::SIMD_POPCNT || c == core::SIMD_CLZ || c == core::SIMD_BSWAP) && in_vreg(t.ty) && vt == t.ty && bits_in_reg(
            c,
            eb,
        ) {
            let q = nb == 16;
            let rx = self.vec_use(ops[0], V0 + 30);
            let rd = self.def_step(i);
            let (d, x) = ((rd - V0) as u32, (rx - V0) as u32);
            if c == core::SIMD_CLZ {
                self.emit(a::v2op(q, a::V2_CLZ, vsize(eb), d, x));
            } else if c == core::SIMD_BSWAP {
                self.emit(
                    a::v2op(q, ast::pick(eb == 2, a::V2_REV16, ast::pick(eb == 4, a::V2_REV32, a::V2_REV64)), 0, d, x),
                );
            } else {
                self.emit(a::v2op(q, a::V2_CNT, 0, d, x));
                let mut s: u32 = 0;
                while 1u32 << s < eb {
                    self.emit(a::v2op(q, a::V2_UADDLP, s, d, d));
                    s += 1;
                }
            }
            return;
        }
        if rule == core::SR_BITCAST && in_vreg(t.ty) && in_vreg(vt) && type_bytes(t.ty, 8) == nb {
            let rx = self.vec_use(ops[0], V0 + 30);
            let rd = self.def_step(i);
            if rd != rx {
                self.emit(a::vmov(nb == 16, rd - V0, rx - V0));
            }
            return;
        }
        if rule == core::SR_MASKED && in_vreg(t.ty) && n <= 4 {
            let comp = c == core::SIMD_COMPRESS;
            let rows = 1u32 << n;
            let mut ws: [u64; 32] = [0; 32];
            for r in 0..rows {
                let mut row: [u8; 16] = [0xFF; 16];
                let mut pos: u32 = 0;
                for k in 0..n {
                    if (r >> k & 1) != 0 {
                        let (dst_l, src_l) = ast::pick(comp, (pos, k), (k, pos));
                        for j in 0..eb {
                            row[(dst_l * eb + j) as usize] = (src_l * eb + j) as u8;
                        }
                        pos += 1;
                    }
                }
                let mut lo: u64 = 0;
                let mut hi: u64 = 0;
                for j in 0..8u32 {
                    lo |= row[j as usize] as u64 << (8 * j) as u64;
                    hi |= row[(8 + j) as usize] as u64 << (8 * j) as u64;
                }
                ws[(2 * r) as usize] = lo;
                ws[(2 * r + 1) as usize] = hi;
            }
            let tk = self.cr.const_sym("__sc_ce.", ws[0..(2 * rows) as usize]);
            let rm = self.reg(ops[0]);
            let mut rv = (self.vec_use(ops[1], V0 + 30) - V0) as u32;
            let rf = (self.vec_use(ops[2], V0 + 31) - V0) as u32;
            let idx = (self.tmp(true) - V0) as u32;
            let rd = (self.def_step(i) - V0) as u32;
            if rd == rv && rd != rf {
                let s = (self.tmp(true) - V0) as u32;
                self.emit(a::vmov(nb == 16, s, rv));
                rv = s;
            }
            if rd != rf {
                self.emit(a::vmov(nb == 16, rd, rf));
            }
            self.reloc(a::R_PAGE21, tk, 0);
            self.emit(a::adr(true, a::IP0, 0));
            self.reloc(a::R_PAGEOFF12, tk, 0);
            self.emit(a::add_imm(true, a::IP0, a::IP0, 0));
            self.emit(a::logic_imm(true, 0, a::IP1, rm, a::logical_imm(rows - 1, true)));
            self.emit(a::ldst_reg(a::M_VQ, true, idx, a::IP0, a::IP1, true));
            self.emit(0x0E001000 | a::on(nb == 16, 1u32 << 30) | idx << 16 | rv << 5 | rd);
            return;
        }
        if rule == core::SR_HALF && nb == 16 && type_bytes(t.ty, 8) == 8 {
            let rx = self.vec_use(ops[0], V0 + 30);
            if c == core::SIMD_HIGH_HALF {
                let rd = self.def_step(i);
                self.emit(0x6E000000 | (rx - V0) as u32 << 16 | 8 << 11 | (rx - V0) as u32 << 5 | (rd - V0) as u32);
                return;
            }
            let _ = self.def_from(i, ops[0], rx);
            return;
        }
        if rule == core::SR_CONCAT && nb == 8 && type_bytes(t.ty, 8) == 16 {
            let rx = (self.vec_use(ops[0], V0 + 30) - V0) as u32;
            let ry = (self.vec_use(ops[1], V0 + 31) - V0) as u32;
            let rd = (self.def_step(i) - V0) as u32;
            self.emit(0x4EC03800 | ry << 16 | rx << 5 | rd);
            return;
        }
        let mut un = false;
        let mut fma = false;
        let w = if rule != core::SR_VEC || nb < 8 {
            NONE
        } else {
            neon_of_simd(c, lt, sg, (t.aux & VOP_NUM) != 0, &mut un, &mut fma)
        };
        if w != NONE && in_vreg(t.ty) {
            if fma {
                let (sp_ok, rn, rm, h, l) = self.splat_lane_pair(ops[0], ops[1], lt);
                if sp_ok {
                    let we = 0x0F801000u32 | a::on(nb == 16, 1u32 << 30) | a::on(lt == T_F64, 1u32 << 22) | l << 21 | h << 11;
                    self.accumulate(we, i, ops[2], rn, rm);
                } else {
                    self.neon_reg(w, i, ops[0], ops[1], ops[2], nb);
                }
            } else if un {
                self.neon_reg(w, i, ops[0], VNONE, VNONE, nb);
            } else {
                self.neon_reg(w, i, ops[0], ops[1], VNONE, nb);
            }
            return;
        }
        gc::sync_ops(self, ops, 16);
        assert(w != NONE, "vlanes requires keeps_vop neon op");
        let d = self.cr.mdef(i);
        if fma {
            self.neon(w, d, ops[0], ops[1], ops[2], nb);
        } else if un {
            self.neon(w, d, ops[0], VNONE, VNONE, nb);
        } else {
            self.neon(w, d, ops[0], ops[1], VNONE, nb);
        }
    }

    fn splat_lane_pair(self: &mut Self, a: Value, b: Value, lt: u8) (bool, u8, u8, u32, u32) {
        let sp_v = if (b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[b as usize] {
            b
        } else if (a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[a as usize] {
            a
        } else {
            VNONE
        };
        if sp_v == VNONE {
            return (false, 0, 0, 0, 0);
        }
        let other = ast::pick(sp_v == b, a, b);
        let sp = self.cr.b().insts[sp_v as usize];
        let is_ext = (sp.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[sp.a as usize];
        let (rm, k) = if is_ext {
            let x = self.cr.b().insts[sp.a as usize];
            (self.vec_use(x.a, V0 + 31), x.aux as u32)
        } else {
            (self.reg(sp.a), 0u32)
        };
        let rn = self.vec_use(other, ast::pick(rm == V0 + 30, V0 + 31, V0 + 30));
        let (h, l) = if lt == T_F64 {
            (k, 0u32)
        } else {
            (k >> 1, k & 1)
        };
        return (true, rn, rm, h, l);
    }

    const fn gather_reg(b: &Body, t: Inst) bool {
        if t.b != 4 {
            return false;
        }
        let it = b.type_of(b.pool[(t.a + 1) as usize]);
        return in_vreg(t.ty) && in_vreg(it) && lanes(it) == lanes(t.ty) && type_bytes(lane_type(it), 8) >= 4;
    }

    const fn masked_reg(b: &Body, t: Inst) bool {
        return t.b == 3 && in_vreg(b.type_of(b.pool[(t.a + 2) as usize]));
    }

    fn masked_in_reg(self: &mut Self, i: u32, store: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        if (ops[1] & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[ops[1] as usize] {
            self.masked_pred(i, store, ops, tys);
            return;
        }
        let vt = tys[2];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let n = lanes(vt);
        let nb = type_bytes(vt, 8);
        let mut mc: u64 = 0;
        let known = self.cr.const_of(ops[1], &mut mc);
        let full: u64 = if n >= 64 {
            ~0u64
        } else {
            (1u64 << n as u64) - 1
        };
        if known {
            mc &= full;
            if mc == 0 {
                if !store {
                    let rv = self.vec_use(ops[2], V0 + 31);
                    let rd = self.def(i);
                    if rd != rv {
                        self.emit(a::vmov(nb == 16, rd - V0, rv - V0));
                    }
                }
                return;
            }
            if mc == full {
                let p = self.reg(ops[0]);
                let rd = if store {
                    self.vec_use(ops[2], V0 + 31)
                } else {
                    self.def(i)
                };
                self.mem(ast::pick(nb == 16, a::M_VQ, a::M_VD), !store, rd, p, 0);
                return;
            }
            let ones = mc.count_ones() as u32;
            let pb = ones * eb;
            if mc == (1u64 << ones as u64) - 1 && (pb == 4 || pb == 8 || pb == 12) {
                let p = self.reg(ops[0]);
                let rv = self.vec_use(ops[2], V0 + 31);
                let rd = if store {
                    rv
                } else {
                    let r = self.def(i);
                    if r != rv {
                        self.emit(a::vmov(nb == 16, r - V0, rv - V0));
                    }
                    r
                };
                if pb == 4 {
                    if store {
                        self.mem(a::M_VS, false, rd, p, 0);
                    } else {
                        self.emit(0x0D408000 | p as u32 << 5 | (rd - V0) as u32);
                    }
                    return;
                }
                if store {
                    self.mem(a::M_VD, false, rd, p, 0);
                } else {
                    self.emit(0x0D408400 | p as u32 << 5 | (rd - V0) as u32);
                }
                if pb == 12 {
                    let x = self.tmp(false);
                    let im32: u32 = (2 << 1 | 1) << 2;
                    if store {
                        self.emit(0x0E003C00 | im32 << 16 | (rd - V0) as u32 << 5 | x as u32);
                        self.mem(a::M_W, false, x, p, 8);
                    } else {
                        self.mem(a::M_W, true, x, p, 8);
                        self.emit(0x4E001C00 | im32 << 16 | x as u32 << 5 | (rd - V0) as u32);
                    }
                }
                return;
            }
        }
        let act = if known {
            NOREG
        } else {
            self.reg(ops[1])
        };
        let p = self.reg(ops[0]);
        let x = self.tmp(false);
        let rv = self.vec_use(ops[2], V0 + 31);
        let rd = if store {
            rv
        } else {
            let r = self.def(i);
            if r != rv {
                self.emit(a::vmov(nb == 16, r - V0, rv - V0));
            }
            r
        };
        for k in 0..n {
            if known && (mc >> k as u64 & 1) == 0 {
                continue;
            }
            let w0 = self.code.len() as u32;
            if !known {
                self.emit(a::tbz(false, act, k, 0));
            }
            let im = (k << 1 | 1) << eb.trailing_zeros() as u32;
            if k == 0 {
                let sz: [u32; 4] = [0x0000, 0x4000, 0x8000, 0x8400];
                self.emit(
                    0x0D000000 | a::on(!store, 1u32 << 22) | sz[eb.trailing_zeros()] | p as u32 << 5 | (rd - V0) as u32,
                );
            } else if store {
                self.emit(0x0E003C00 | a::on(eb == 8, 1u32 << 30) | im << 16 | (rd - V0) as u32 << 5 | x as u32);
                self.mem(lane_st(lt, true), false, x, p, k * eb);
            } else {
                self.mem(lane_ld(lt, false, true), true, x, p, k * eb);
                self.emit(0x4E001C00 | im << 16 | x as u32 << 5 | (rd - V0) as u32);
            }
            if !known {
                self.here(w0);
            }
        }
    }

    fn masked_pred(self: &mut Self, i: u32, store: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[2];
        let nb = type_bytes(vt, 8);
        let sz = type_bytes(lane_type(vt), 8).trailing_zeros() as u32;
        let n = lanes(vt);
        let (c, v, w) = pred_mask(self.cr.b(), self.cr.b().insts[i as usize]);
        let rm = self.vec_use(v, V0 + 30) as u32 - V0 as u32;
        let p = self.reg(ops[0]) as u32;
        if self.pv != ops[1] || self.psz != sz || self.calls_in(self.pat, self.code.len() as u32) {
            self.set_pred(c, v, w, sz, n);
            self.pv = ops[1];
        }
        if store {
            let rv = self.vec_use(ops[2], V0 + 31);
            self.emit(a::sve_st1(sz, rv - V0, 0, p));
            return;
        }
        if zero_vec(self.cr.b(), ops[2]) {
            let rd = self.def(i);
            self.emit(a::sve_ld1(sz, rd - V0, 0, p));
            return;
        }
        let rf = self.vec_use(ops[2], V0 + 31);
        let x = self.tmp(true);
        self.emit(a::sve_ld1(sz, x - V0, 0, p));
        self.emit(0x2EE01C00 | a::on(nb == 16, 1u32 << 30) | rm << 16 | (rf - V0) as u32 << 5 | (x - V0) as u32);
        let rd = self.def(i);
        if rd != x {
            self.emit(a::vmov(nb == 16, rd - V0, x - V0));
        }
    }

    fn gather_in_reg(self: &mut Self, i: u32, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[3];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let ib = type_bytes(lane_type(tys[1]), 8);
        let n = lanes(vt);
        let nb = type_bytes(vt, 8);
        let mut mc: u64 = 0;
        let all = trunc_bits(~0u64, n);
        let act = if self.cr.const_of(ops[2], &mut mc) && (mc & all) == all {
            NOREG
        } else {
            self.reg(ops[2])
        };
        let r0 = self.reg(ops[0]);
        let p = self.tmp(false);
        self.mem(a::M_X, true, p, r0, 0);
        let ix = self.tmp(false);
        let x = self.tmp(false);
        let ri = self.vec_use(ops[1], V0 + 30) as u32 - V0 as u32;
        let rf = self.vec_use(ops[3], V0 + 31);
        let rd = self.def(i);
        if rd != rf {
            self.emit(a::vmov(nb == 16, rd - V0, rf - V0));
        }
        let s = eb.trailing_zeros() as u32;
        for k in 0..n {
            let w0 = self.code.len() as u32;
            if act != NOREG {
                self.emit(a::tbz(false, act, k, 0));
            }
            let im = (k << 1 | 1) << ib.trailing_zeros() as u32;
            self.emit(0x0E003C00 | a::on(ib == 8, 1u32 << 30) | im << 16 | ri << 5 | ix as u32);
            self.emit(a::addsub_reg(true, 0, false, x, p, ix, 0, s));
            self.mem(lane_ld(lt, false, true), true, x, x, 0);
            let em = (k << 1 | 1) << eb.trailing_zeros() as u32;
            self.emit(0x4E001C00 | em << 16 | x as u32 << 5 | (rd - V0) as u32);
            if act != NOREG {
                self.here(w0);
            }
        }
    }

    fn call_rt(self: &mut Self, name: str) {
        let s = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, s, 0);
        self.emit(a::bl(0));
    }
}

extend Gen {
    fn reduce_reg(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, v: Value, vt: u8) bool {
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let n = nb / eb;
        if !reduce_in_reg(c, vt, t.ty) {
            return false;
        }
        if c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR {
            self.reduce_bits(i, c, v, eb, nb);
            return true;
        }
        let s = (self.vec_use(v, V0 + 31) - V0) as u32;
        if is_float(lt) {
            let rd = (self.def(i) - V0) as u32;
            if c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE {
                let mut p = s;
                if n == 4 {
                    self.emit(0x6E000000 | s << 16 | 8 << 11 | s << 5 | 30);
                    if c == core::SIMD_REDUCE_ADD_TREE {
                        self.emit(0x0E20D400 | 30 << 16 | s << 5 | 30);
                    } else {
                        self.emit(a::v3op(false, a::V3_FMUL, 0, 30, s, 30));
                    }
                    p = 30;
                }
                if c == core::SIMD_REDUCE_ADD_TREE {
                    self.emit(0x7E30D800 | (eb == 8) as u32 << 22 | p << 5 | rd);
                } else {
                    self.emit(0x6E000000 | p << 16 | eb << 11 | p << 5 | 31);
                    self.emit(a::fp2(eb == 8, a::FP_MUL, rd, p, 31));
                }
                return true;
            }
            let num = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM;
            let min = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MINIMUM;
            let mut src = s;
            if num {
                self.emit(a::v3op(nb == 16, 0x1E, (eb == 8) as u32, 30, s, s));
                src = 30;
            }
            let base: u32 = if n == 4 {
                ast::pick(num, ast::pick(min, 0x6EB0C800u32, 0x6E30C800), ast::pick(min, 0x6EB0F800u32, 0x6E30F800))
            } else {
                ast::pick(num, ast::pick(min, 0x7EB0C800u32, 0x7E30C800), ast::pick(min, 0x7EB0F800u32, 0x7E30F800)) | (eb == 8) as u32 << 22
            };
            self.emit(base | src << 5 | rd);
            return true;
        }
        if n == 2 && eb == 8 && c != core::SIMD_REDUCE_ADD {
            let rd = self.def(i);
            let t1 = self.tmp(false);
            self.emit(0x4E083C00 | s << 5 | rd as u32);
            self.emit(0x4E183C00 | s << 5 | t1 as u32);
            self.emit(a::addsub_reg(true, 1, true, a::ZR, rd, t1, 0, 0));
            let cc = if c == core::SIMD_REDUCE_MAX {
                ast::pick(sg, a::GT, a::HI)
            } else {
                ast::pick(sg, a::LT, a::LO)
            };
            self.emit(a::csel(true, 0, 0, rd, rd, t1, cc));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if n == 2 && eb == 8 {
            self.emit(0x5EF1B800 | s << 5 | 31);
        } else if n == 2 {
            let pw: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E20BC00
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E20A400
            } else {
                a::on(!sg, 0x20000000) | 0x0E20AC00
            };
            self.emit(pw | vsize(eb) << 22 | s << 16 | s << 5 | 31);
        } else {
            let base: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E31B800
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E30A800
            } else {
                a::on(!sg, 0x20000000) | 0x0E31A800
            };
            self.emit(base | a::on(nb == 16, 1u32 << 30) | vsize(eb) << 22 | s << 5 | 31);
        }
        let rd = self.def(i) as u32;
        self.emit(a::on(eb == 8, 0x40000000) | 0x0E003C00 | eb << 16 | 31 << 5 | rd);
        self.cr.va.index_mut(i as usize).clean = true;
        return true;
    }

    fn reduce_bits(self: &mut Self, i: u32, c: u8, v: Value, eb: u32, nb: u32) {
        let s = (self.vec_use(v, V0 + 31) - V0) as u32;
        if (c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_AND) && eb <= 4 && nb / eb > 2 && lane_mask(
            self.cr.b(),
            v,
            lv::MASK_DEPTH,
        ) {
            let tv: u32 = ast::pick(s == 31, 30, 31);
            let base: u32 = ast::pick(c == core::SIMD_REDUCE_OR, 0x2E30A800, 0x2E31A800);
            self.emit(base | (nb == 16) as u32 << 30 | eb.trailing_zeros() as u32 << 22 | s << 5 | tv);
            let rd = self.def(i) as u32;
            self.emit(a::fmov_gv(false, false, rd, tv));
            self.cr.va.index_mut(i as usize).clean = true;
            return;
        }
        let mut lo = s;
        if nb == 16 {
            let tv: u32 = ast::pick(s == 31, 30, 31);
            self.emit(0x6E000000 | s << 16 | 8 << 11 | s << 5 | tv);
            let vop: u32 = if c == core::SIMD_REDUCE_AND {
                0x0E201C00
            } else if c == core::SIMD_REDUCE_OR {
                0x0EA01C00
            } else {
                0x2E201C00
            };
            self.emit(vop | s << 16 | tv << 5 | tv);
            lo = tv;
        }
        let rd = self.def(i) as u32;
        self.emit(a::fmov_gv(true, false, rd, lo));
        let opc: u32 = if c == core::SIMD_REDUCE_AND {
            0
        } else if c == core::SIMD_REDUCE_OR {
            1
        } else {
            2
        };
        let mut w: u32 = 32;
        while w >= eb * 8 {
            self.emit(a::logic_reg(true, opc, false, rd, rd, rd, 1, w));
            w = w / 2;
        }
    }
}

extend Gen {
    pub(module) fn sys(self: &mut Self, i: u32, t: Inst) bool {
        let s = t.aux;
        if s == SYS_BARRIER || s == SYS_KEEP {
            return true;
        }
        if s == SYS_SPIN {
            self.emit(a::ISB);
            return true;
        }
        if s == SYS_SFENCE {
            self.emit(a::DMB_ISHST);
            return true;
        }
        if sys_is_prefetch(s) {
            let ra = self.reg(t.a);
            let prfop = if s == SYS_PREFETCH_R0 {
                0u32
            } else if s == SYS_PREFETCH_RNTA {
                1u32
            } else if s == SYS_PREFETCH_R1 {
                2u32
            } else if s == SYS_PREFETCH_R2 {
                4u32
            } else if s == SYS_PREFETCH_W0 {
                16u32
            } else if s == SYS_PREFETCH_WNTA {
                17u32
            } else if s == SYS_PREFETCH_W1 {
                18u32
            } else {
                20u32
            };
            self.emit(a::prfm(prfop, ra, 0));
            return true;
        }
        if s == SYS_SVE {
            let rd = self.def(i) as u32;
            let os = self.cr.obj().sym("__sc_sve");
            let got = self.elf && self.cr.p().pic;
            self.reloc(ast::pick(got, a::R_GOT_PAGE21, a::R_PAGE21), os, 0);
            self.emit(a::adr(true, rd, 0));
            if got {
                self.reloc(a::R_GOT_PAGEOFF12, os, 0);
                self.emit(a::ldst_uimm(a::M_X, true, rd, rd, 0));
            } else {
                self.reloc(a::R_PAGEOFF12, os, 0);
            }
            self.emit(a::ldst_uimm(a::M_B, true, rd, rd, 0));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if s == SYS_CYCLES || s == SYS_SVL || s == SYS_TPIDRRO {
            let rd = self.def(i);
            self.emit(
                if s == SYS_CYCLES {
                    a::mrs_cntvct(rd)
                } else if s == SYS_SVL {
                    a::rdsvl1(rd)
                } else {
                    a::mrs_tpidrro(rd)
                },
            );
            return true;
        }
        if s == SYS_FPSAVE {
            let ra = self.reg(t.a);
            self.emit(a::mrs_fpcr(a::IP0));
            self.mem(a::M_X, false, a::IP0 as u8, ra, 0);
            return true;
        }
        return self.cr.refuse("a system operation of another processor");
    }

    pub(module) fn asm_inst(self: &mut Self, i: u32, t: Inst) bool {
        let xa = self.xalloc();
        return gc::asm_inst(
            self,
            i,
            t,
            false,
            clobber_reg,
            asm_operand_text,
            xa | valloc(),
            XFIX | vfix(),
            xa,
            valloc(),
            a::IP0 as u8,
            V0 + 31,
            a::IP1 as u8,
        );
    }
}

fn asm_operand_text(o: &mut String, c: u8, rg: u8, ty: u8, k: i64, md: u8, _out: bool) bool {
    if c == gc::AK_IMM {
        if md != 0 && md != b'c' {
            return false;
        }
        o.push_i64(k);
        return true;
    }
    if c == gc::AK_MEM {
        o.format_into("[x{}]", rg);
        return md == 0;
    }
    if c == gc::AK_GP {
        let wide = if md == 0 {
            ty == T_I64 || ty == T_PTR
        } else {
            md == b'x'
        };
        if md != 0 && md != b'w' && md != b'x' {
            return false;
        }
        o.format_into(
            "{}{}",
            if wide {
                "x"
            } else {
                "w"
            },
            rg,
        );
        return true;
    }
    let l = if md != 0 {
        md
    } else if ty == T_F64 {
        b'd'
    } else {
        b's'
    };
    if l != b'b' && l != b'h' && l != b's' && l != b'd' && l != b'q' && l != b'v' {
        return false;
    }
    o.push_byte(l);
    o.push_u64(rg - V0);
    return true;
}

pub(module) const fn clobber_reg(s: str) u8 {
    if s.len() < 2 {
        return NOREG;
    }
    if s == "lr" {
        return 30;
    }
    if s == "fp" {
        return 29;
    }
    let n = switch s.slice(1, s.len()).parse_u32() {
        Some(x) => x,
        None => 99u32,
    };
    if n > 31 {
        return NOREG;
    }
    let c = s.byte_at(0);
    if c == b'x' || c == b'w' {
        return n as u8;
    }
    if c == b'v' || c == b'd' || c == b's' || c == b'q' || c == b'b' || c == b'h' || c == b'z' {
        return V0 + n as u8;
    }
    return NOREG;
}

/// Return whether `a64gen` lowers `O_VOP` or vector conversion `t` via NEON/SVE.
pub(package) const fn keeps_vop(_cpu: Cpu, b: &Body, _i: u32, t: Inst) bool {
    if t.op != O_VOP {
        return conv_reg_of(b, t);
    }
    if vop_reg_of(b, t) {
        return true;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if t.b == 0 || t.c != VNONE || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let rule = core::simd_op(c).rule;
    let vt = b.type_of(b.pool[t.a as usize]);
    let mut un = false;
    let mut fma = false;
    return rule == core::SR_VEC && type_bytes(vt, 8) >= 8 && neon_of_simd(
        c,
        lane_type(vt),
        (t.aux & VOP_SIGNED) != 0,
        (t.aux & VOP_NUM) != 0,
        &mut un,
        &mut fma,
    ) != NONE;
}

pub(module) const fn can_mul_const(sf: bool, m: u64) bool {
    if m == 0 {
        return false;
    }
    let sh_lim: u32 = ast::pick(sf, 64u32, 32u32);
    let s = m.trailing_zeros() as u32;
    let odd = m >> s as u64;
    if odd == 1 && s < sh_lim {
        return true;
    }
    if odd >= 3 && (odd - 1 & odd - 2) == 0 {
        let a = (odd - 1).trailing_zeros() as u32;
        return a < sh_lim && s < sh_lim;
    }
    if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
        let a = (odd + 1).trailing_zeros() as u32;
        return a + s < sh_lim;
    }
    return false;
}

const fn conv_reg_of(b: &Body, t: Inst) bool {
    if !is_vec(t.ty) || t.op < O_SEXT || t.op > O_UITOFP || !in_vreg(t.ty) || !in_vreg(b.type_of(t.a)) {
        return false;
    }
    let fl = lane_type(b.type_of(t.a));
    let tl = lane_type(t.ty);
    if neon_conv(t.op, fl, tl) != NONE {
        return true;
    }
    return (t.op == O_SITOFP || t.op == O_UITOFP) && fl == T_I32 && tl == T_F64 || (t.op == O_FPTOSI || t.op == O_FPTOUI) && (fl == T_F64 && tl == T_I32 || fl == T_F32 && tl == T_I64);
}

const fn tbl_swizzle_of(b: &Body, t: Inst) bool {
    let nb = type_bytes(t.ty, 8);
    if t.op != O_VOP || t.c != VNONE || lane_type(t.ty) != T_I8 || nb != 8 && nb != 16 || !in_vreg(t.ty) {
        return false;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if code == core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32 && t.b == 2 {
        return b.type_of(b.pool[t.a as usize]) == t.ty && b.type_of(b.pool[(t.a + 1) as usize]) == t.ty;
    }
    if code == core::OP_SIMD + core::SIMD_SWIZZLE2_ZERO as u32 && t.b == 3 {
        return b.type_of(b.pool[t.a as usize]) == t.ty && b.type_of(b.pool[(t.a + 1) as usize]) == t.ty && b.type_of(
            b.pool[(t.a + 2) as usize],
        ) == t.ty;
    }
    return false;
}

const fn vop_reg_of(b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if lv::classify_perm(b, t).kind != lv::PK_NONE {
        return in_vreg(t.ty) || type_bytes(t.ty, 8) == 32;
    }
    if tbl_swizzle_of(b, t) {
        return true;
    }
    if t.b == 0 || t.c != VNONE {
        return false;
    }
    let t0 = b.type_of(b.pool[t.a as usize]);
    if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
        return in_vreg(t.ty) && t0 == t.ty;
    }
    if code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let rule = core::simd_op(c).rule;
    if rule == core::SR_BITCAST {
        return in_vreg(t.ty) && in_vreg(t0) && type_bytes(t.ty, 8) == type_bytes(t0, 8);
    }
    if rule == core::SR_HALF {
        return type_bytes(t0, 8) == 16 && type_bytes(t.ty, 8) == 8;
    }
    if rule == core::SR_CONCAT {
        return t.b == 2 && type_bytes(t0, 8) == 8 && type_bytes(t.ty, 8) == 16 && b.type_of(b.pool[(t.a + 1) as usize]) == t0;
    }
    if rule == core::SR_MASKED {
        return t.b == 3 && in_vreg(t.ty) && lanes(t.ty) <= 4 && b.type_of(b.pool[(t.a + 1) as usize]) == t.ty && b.type_of(
            b.pool[(t.a + 2) as usize],
        ) == t.ty;
    }
    if c == core::SIMD_GATHER_UNCHECKED {
        return Gen::gather_reg(b, t);
    }
    if c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR {
        return Gen::masked_reg(b, t);
    }
    if c == core::SIMD_ABS_DIFF {
        return in_vreg(t.ty) && in_vreg(t0) && (type_bytes(lane_type(t0), 8) < 8 || type_bytes(t0, 8) == 16);
    }
    if !is_float(lane_type(t0)) && type_bytes(lane_type(t0), 8) == 8 && type_bytes(t.ty, 8) == 16 && in_vreg(t.ty) && (c == core::SIMD_WRAP_MUL || c == core::SIMD_MIN || c == core::SIMD_MAX) {
        return true;
    }
    if c == core::SIMD_POPCNT || c == core::SIMD_CLZ || c == core::SIMD_BSWAP {
        return in_vreg(t.ty) && t0 == t.ty && bits_in_reg(c, type_bytes(lane_type(t0), 8));
    }
    if rule == core::SR_CHOOSE {
        return in_vreg(t.ty) && lanes(t.ty) >= 2;
    }
    if rule == core::SR_REDUCE {
        return reduce_in_reg(c, t0, t.ty);
    }
    let lt = lane_type(t0);
    if rule == core::SR_MASK {
        let fl = is_float(lt);
        let test = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
        return test && in_vreg(t0) && lanes(t0) >= 2;
    }
    let mut un = false;
    let mut fma = false;
    return rule == core::SR_VEC && in_vreg(t.ty) && neon_of_simd(
        c,
        lt,
        (t.aux & VOP_SIGNED) != 0,
        (t.aux & VOP_NUM) != 0,
        &mut un,
        &mut fma,
    ) != NONE;
}
