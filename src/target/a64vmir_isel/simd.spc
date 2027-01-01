// ARM64 VMIR NEON/SIMD and wide-vector instruction selection.
import target::a64vmir_isel::isel as *;
import target::a64vmir_isel::scalar as *;
import target::a64vmir_isel::ctrl_call as *;
import lir::ir as *;
import ir::core as core;
import codegen::live as lv;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import target::a64 as a;
import target::a64vmir as m;
import ast::ast as ast;

// SVE comparison into p0 governed by p7 of each LIR condition (`C_*` order; matches `a64gen::SVE_CMP`).
const SVE_CMP: [(u32, bool); 18] = [
    (0x2400A000, false), // eq: CMPEQ
    (0x2400A010, false), // ne: CMPNE
    (0x24008010, true), // slt: CMPGT
    (0x24008000, true), // sle: CMPGE
    (0x24008010, false), // sgt
    (0x24008000, false), // sge
    (0x24000010, true), // ult: CMPHI
    (0x24000000, true), // ule: CMPHS
    (0x24000010, false), // ugt
    (0x24000000, false), // uge
    (0x65006000, false), // oeq: FCMEQ
    (0, false), // one
    (0x65004010, true), // olt: FCMGT
    (0x65004000, true), // ole: FCMGE
    (0x65004010, false), // ogt
    (0x65004000, false), // oge
    (0, false), // ueq
    (0x65006010, false), // une: FCMNE
];
const fn vsize(eb: u32) u32 {
    return eb.trailing_zeros() as u32;
}

const fn mull_word(t: Inst, opc: u32) u32 {
    return 0x0E200000u32 | opc | a::on((t.aux & MULW_SIGNED) == 0, 1u32 << 29) | a::on(
        (t.aux & MULW_HIGH) != 0,
        1u32 << 30,
    ) | vsize(type_bytes(lane_type(t.ty), 8) / 2) << 22;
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
extend Isel {
    // ---- ARM64 NEON / SIMD / Wide-Vector Lowering ----

    fn emit_vwords(self: &Self, mf: &mut m::MirFn, dst: u32, w0: u64, w1: u64, q: bool) {
        self.emit_fmovi(
            mf,
            dst,
            w0,
            w1,
            if q {
                16u8
            } else {
                8u8
            },
            false,
        );
    }

    fn emit_lane_bits(self: &Self, mf: &mut m::MirFn, dst: u32, eb: u32, q: bool) {
        let (w0, w1) = if eb == 8 {
            (1u64, 2u64)
        } else if eb == 4 {
            (0x0000000200000001u64, 0x0000000800000004u64)
        } else if eb == 2 {
            (0x0008000400020001u64, 0x0080004000200010u64)
        } else {
            (0x8040201008040201u64, 0x8040201008040201u64)
        };
        self.emit_vwords(mf, dst, w0, w1, q);
    }

    fn emit_mask_bits(self: &Self, mf: &mut m::MirFn, dst_gp: u32, mask_vec: u32, eb: u32, nb: u32) {
        let q = nb == 16;
        let n = nb / eb;
        let w = mf.new_vreg(true, nb as u8);
        self.emit_lane_bits(mf, w, eb, q);
        let m1 = mf.new_vreg(true, nb as u8);
        self.emit_raw2(mf, a::v3op(q, a::V3_AND, 0, 0, 0, 0), m1, mask_vec, w, m::AIF_FP);
        if n == 16 {
            let m2 = mf.new_vreg(true, 16);
            let m3 = mf.new_vreg(true, 16);
            let m4 = mf.new_vreg(true, 16);
            self.emit_raw2(mf, 0x4E20BC00u32, m2, m1, m1, m::AIF_FP);
            self.emit_raw2(mf, 0x4E20BC00u32, m3, m2, m2, m::AIF_FP);
            self.emit_raw2(mf, 0x4E20BC00u32, m4, m3, m3, m::AIF_FP);
            self.emit_raw1(mf, 0x0E023C00u32, dst_gp, m4, 0);
            return;
        }
        if n == 2 && eb == 8 {
            let m2 = mf.new_vreg(true, 8);
            self.emit_raw1(mf, 0x5EF1B800u32, m2, m1, m::AIF_FP);
            self.emit_raw1(mf, a::fmov_gv(true, false, 0, 0), dst_gp, m2, m::AIF_64);
            return;
        }
        let m2 = mf.new_vreg(true, 8);
        if n == 2 {
            self.emit_raw2(mf, 0x0E20BC00u32 | 2u32 << 22, m2, m1, m1, m::AIF_FP);
        } else {
            self.emit_raw1(mf, 0x0E31B800u32 | a::on(q, 1u32 << 30) | vsize(eb) << 22, m2, m1, m::AIF_FP);
        }
        self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dst_gp, m2, 0);
    }

    // Apply NEON instruction `w` chunk-by-chunk (16B or 8B) to wide memory vectors (`!in_vreg(ty)`).
    fn emit_neon_mem_chunks(
        self: &mut Self,
        cr: &mut place::Core,
        mf: &mut m::MirFn,
        w: u32,
        doff: i32,
        vx: Value,
        vy: Value,
        vacc: Value,
        nb: u32,
    ) {
        let sx = self.vslot[self.vx(vx) as usize];
        let sy = if vy != VNONE {
            self.vslot[self.vx(vy) as usize]
        } else {
            -1i32
        };
        let sa = if vacc != VNONE {
            self.vslot[self.vx(vacc) as usize]
        } else {
            -1i32
        };
        let mut at: u32 = 0;
        while at < nb {
            let step: u32 = if nb - at >= 16 {
                16
            } else if nb - at >= 8 {
                8
            } else {
                4
            };
            let q = step == 16;
            let wq = w | a::on(q, 1u32 << 30);
            let rx = mf.new_vreg(true, step as u8);
            self.emit_load(mf, rx, m::MEM_SP_SLOT, sx + at as i32, step as u8, true, false, 0);
            let rd = mf.new_vreg(true, step as u8);
            if vacc != VNONE {
                let ry = mf.new_vreg(true, step as u8);
                let ra = mf.new_vreg(true, step as u8);
                self.emit_load(mf, ry, m::MEM_SP_SLOT, sy + at as i32, step as u8, true, false, 0);
                self.emit_load(mf, ra, m::MEM_SP_SLOT, sa + at as i32, step as u8, true, false, 0);
                self.emit_raw_tied(mf, wq, m::RAW_RN | m::RAW_RM, rd, ra, rx, ry, m::AIF_FP);
            } else if vy != VNONE {
                let ry = mf.new_vreg(true, step as u8);
                self.emit_load(mf, ry, m::MEM_SP_SLOT, sy + at as i32, step as u8, true, false, 0);
                self.emit_raw2(mf, wq, rd, rx, ry, m::AIF_FP);
            } else {
                self.emit_raw1(mf, wq, rd, rx, m::AIF_FP);
            }
            self.emit_store(mf, rd, m::MEM_SP_SLOT, doff + at as i32, step as u8, true, 0);
            at += step;
        }
        let _ = cr;
    }

    pub(module) fn lower_wconst(self: &mut Self, cr: &mut place::Core, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let ty = t.ty;
        if ty == T_I128 {
            let (w0, w1) = self.wconst_words(b, t);
            let (dlo, dhi) = self.ensure_i128(mf, i);
            self.emit_movi(mf, dlo, w0, true, true);
            self.emit_movi(mf, dhi, w1, true, true);
            return;
        }
        let nb = type_bytes(ty, 8);
        if in_vreg(ty) {
            let (w0, w1) = self.wconst_words(b, t);
            let dst = self.ensure_vreg(mf, i, ty);
            self.emit_fmovi(mf, dst, w0, w1, nb as u8, true);
            return;
        }
        // Wide >16B or narrow <8B constant vector -> write into local stack slot.
        let doff = self.ensure_slot(cr, i, ty);
        if nb < 8 {
            let (w0, _) = self.wconst_words(b, t);
            let tmp = mf.new_vreg(false, 4);
            self.emit_movi(mf, tmp, w0 & 0xFFFFFFFFu64, false, false);
            self.emit_store(mf, tmp, m::MEM_SP_SLOT, doff, nb as u8, false, 0);
            return;
        }
        let nwords = ((nb + 7) / 8) as usize;
        let ws = b.words.as_slice();
        let os = cr.const_sym("__sc_wc.", ws[t.a as usize..t.a as usize + nwords]);
        let sidx = mf.add_sym(NONE, os, 0);
        let p = mf.new_vreg(false, 8);
        let mut sa = m::minit(m::AI_SYMADDR, 8);
        sa.dst = p;
        sa.sub = m::SYM_RODATA;
        sa.disp = sidx as i32;
        sa.fl = m::AIF_64;
        self.push_ins(mf, sa);
        self.emit_copy_slots(mf, m::MEM_SP_SLOT, doff, p, 0, nb);
    }

    pub(module) fn lower_splat(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        let q = nb == 16;
        if in_vreg(ty) {
            let dst = self.ensure_vreg(mf, i, ty);
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if is_float(lt) {
                // `dup vd.T, vn.T[0]`
                let imm5 = eb;
                self.emit_raw1(mf, 0x0E000400u32 | a::on(q, 1u32 << 30) | imm5 << 16, dst, rn, m::AIF_FP);
            } else {
                // `dup vd.T, wn/xn`
                self.emit_raw1(mf, 0x0E000C00u32 | a::on(q, 1u32 << 30) | eb << 16, dst, rn, m::AIF_FP);
            }
            return;
        }
        // Wide vector splat: dup into 16B vreg and store chunks.
        let doff = self.ensure_slot(cr, i, ty);
        let rn = self.val_reg(cr, cfg, mf, t.a);
        let vq = mf.new_vreg(true, 16);
        if is_float(lt) {
            self.emit_raw1(mf, 0x4E000400u32 | eb << 16, vq, rn, m::AIF_FP);
        } else {
            self.emit_raw1(mf, 0x4E000C00u32 | eb << 16, vq, rn, m::AIF_FP);
        }
        let mut at: u32 = 0;
        while at < nb {
            let step: u32 = if nb - at >= 16 {
                16
            } else if nb - at >= 8 {
                8
            } else {
                4
            };
            self.emit_store(mf, vq, m::MEM_SP_SLOT, doff + at as i32, step as u8, true, 0);
            at += step;
        }
    }

    fn lower_mul64_reg(self: &Self, mf: &mut m::MirFn, dst: u32, rx: u32, ry: u32) {
        // 2x64-bit integer lane wrap multiply using 32-bit `umull` + `umlal` + `uzp1.4s`/`uzp2.4s`:
        // lo = a_lo * b_lo; mid = (a_lo * b_hi + a_hi * b_lo) << 32; res = lo + mid.
        let alo = mf.new_vreg(true, 16);
        let ahi = mf.new_vreg(true, 16);
        let blo = mf.new_vreg(true, 16);
        let bhi = mf.new_vreg(true, 16);
        let p0 = mf.new_vreg(true, 16);
        let p1 = mf.new_vreg(true, 16);
        let p2 = mf.new_vreg(true, 16);
        let sh = mf.new_vreg(true, 16);
        // uzp1.4s / uzp2.4s (Q=1 reads all 128 bits -> low 64 bits hold [lane0_lo, lane1_lo] / [lane0_hi, lane1_hi])
        self.emit_raw2(mf, 0x4E801800u32, alo, rx, rx, m::AIF_FP);
        self.emit_raw2(mf, 0x4E805800u32, ahi, rx, rx, m::AIF_FP);
        self.emit_raw2(mf, 0x4E801800u32, blo, ry, ry, m::AIF_FP);
        self.emit_raw2(mf, 0x4E805800u32, bhi, ry, ry, m::AIF_FP);
        // umull.2d p0, alo.2s, blo.2s
        self.emit_raw2(mf, 0x2EA0C000u32, p0, alo, blo, m::AIF_FP);
        // umull.2d p1, alo.2s, bhi.2s
        self.emit_raw2(mf, 0x2EA0C000u32, p1, alo, bhi, m::AIF_FP);
        // umlal.2d p2(p1), ahi.2s, blo.2s
        self.emit_raw_tied(mf, 0x2EA08000u32, m::RAW_RN | m::RAW_RM, p2, p1, ahi, blo, m::AIF_FP);
        // shl.2d sh, p2, #32  (0x4F605400 = shl v.2d, v.2d, #32; immh=0b1000, immb=0b100000 -> 0x4F605400? immh:immb = 64+32=96 = 0b1100000 -> 0x4F605400)
        self.emit_raw1(mf, 0x4F605400u32, sh, p2, m::AIF_FP);
        // add.2d dst, p0, sh
        self.emit_raw2(mf, a::v3op(true, a::V3_ADD, 3, 0, 0, 0), dst, p0, sh, m::AIF_FP);
    }

    fn emit_vcmp_eq(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        dst: u32,
        va: Value,
        vb: Value,
        lt: u8,
        eb: u32,
        q: bool,
    ) {
        if !is_float(lt) && !(eb == 8 && !q) {
            if zero_vec(cr.b(), vb) {
                let rx = self.val_reg(cr, cfg, mf, va);
                self.emit_raw1(mf, a::v2op(q, a::V2_CMEQ0, vsize(eb), 0, 0), dst, rx, m::AIF_FP);
                return;
            }
            if zero_vec(cr.b(), va) {
                let ry = self.val_reg(cr, cfg, mf, vb);
                self.emit_raw1(mf, a::v2op(q, a::V2_CMEQ0, vsize(eb), 0, 0), dst, ry, m::AIF_FP);
                return;
            }
        }
        let (w, _) = neon_cmp(
            if is_float(lt) {
                C_OEQ
            } else {
                C_EQ
            },
            lt,
        );
        let rx = self.val_reg(cr, cfg, mf, va);
        let ry = self.val_reg(cr, cfg, mf, vb);
        self.emit_raw2(mf, w | a::on(q, 1u32 << 30), dst, rx, ry, m::AIF_FP);
    }

    pub(module) fn lower_vec_arith(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        let op = t.op;
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        let n = lanes(ty);
        let q = nb == 16;

        // `O_MULHU` / `O_MULHS` on vectors -> lane-wise scalar or NEON `smull`/`umull` + `uzp2`.
        if op == O_MULHU || op == O_MULHS {
            let sg = op == O_MULHS;
            if in_vreg(ty) && eb <= 4 {
                let dst = self.ensure_vreg(mf, i, ty);
                let rx = self.val_reg(cr, cfg, mf, t.a);
                let ry = self.val_reg(cr, cfg, mf, t.b);
                let u_bit = a::on(!sg, 1u32 << 29);
                let sz = vsize(eb);
                let lo = mf.new_vreg(true, 16);
                self.emit_raw2(mf, 0x0E20C000u32 | u_bit | sz << 22, lo, rx, ry, m::AIF_FP);
                if q {
                    let hi = mf.new_vreg(true, 16);
                    self.emit_raw2(mf, 0x4E20C000u32 | u_bit | sz << 22, hi, rx, ry, m::AIF_FP);
                    self.emit_raw2(mf, 0x4E005800u32 | sz << 22, dst, lo, hi, m::AIF_FP);
                } else {
                    let lb = type_bits(lt, 8);
                    // SHRN by the lane width: the high half of each double-width lane.
                    self.emit_raw1(mf, 0x0F008400u32 | lb << 16, dst, lo, m::AIF_FP);
                }
                return;
            }
            self.lower_vec_scalar_lanes(cr, cfg, mf, i, t);
            return;
        }

        // `O_SHL` / `O_LSHR` / `O_ASHR` on vectors -> immediate shift when RHS is a uniform constant.
        if (op == O_SHL || op == O_LSHR || op == O_ASHR) && in_vreg(ty) && !(eb == 8 && !q) {
            let k = lv::vec_shift_amount(cr.b(), t);
            if k != NONE {
                let bits = eb * 8;
                let dst = self.ensure_vreg(mf, i, ty);
                let rx = self.val_reg(cr, cfg, mf, t.a);
                if k == 0 {
                    self.emit_copy(mf, dst, rx, true, nb as u8);
                } else if op == O_SHL {
                    let immhb = bits + k << 16;
                    self.emit_raw1(mf, 0x0F005400u32 | a::on(q, 1u32 << 30) | immhb, dst, rx, m::AIF_FP);
                } else {
                    let immhb = 2 * bits - k << 16;
                    let u_bit = a::on(op == O_LSHR, 1u32 << 29);
                    self.emit_raw1(mf, 0x0F000400u32 | a::on(q, 1u32 << 30) | u_bit | immhb, dst, rx, m::AIF_FP);
                }
                return;
            }
        }

        // `O_LSHR` / `O_ASHR` on vectors -> negate shift count + `ushl`/`sshl`.
        if op == O_LSHR || op == O_ASHR {
            let sg = op == O_ASHR;
            let s = vsize(eb);
            if in_vreg(ty) {
                let dst = self.ensure_vreg(mf, i, ty);
                let rx = self.val_reg(cr, cfg, mf, t.a);
                let ry = self.val_reg(cr, cfg, mf, t.b);
                let neg_y = mf.new_vreg(true, nb as u8);
                self.emit_raw1(mf, a::v2op(q, a::V2_NEG, s, 0, 0), neg_y, ry, m::AIF_FP);
                let w = a::on(!sg, 0x20000000) | 0x0E204400u32 | a::on(q, 1u32 << 30) | s << 22;
                self.emit_raw2(mf, w, dst, rx, neg_y, m::AIF_FP);
                return;
            }
            self.lower_vec_scalar_lanes(cr, cfg, mf, i, t);
            return;
        }

        // `O_AND` with `O_NOT(y)` or single-use `O_VCMP(ne/une)` -> `bic` (and `cmeq` without `mvn`).
        if op == O_AND && in_vreg(ty) {
            let b = cr.b();
            let cur_blk = cr.lv.def_blk[i as usize];
            for side in 0..2u32 {
                let (val_v, mask_v) = if side == 0 {
                    (t.a, t.b)
                } else {
                    (t.b, t.a)
                };
                if (mask_v & (VPARAM | VFLAG)) != 0 || mask_v == VNONE {
                    continue;
                }
                let mt = b.insts[mask_v as usize];
                if mt.op == O_NOT && cr.lv.def_blk[mask_v as usize] == cur_blk {
                    let dst = self.ensure_vreg(mf, i, ty);
                    let rx = self.val_reg(cr, cfg, mf, val_v);
                    let ry = self.val_reg(cr, cfg, mf, mt.a);
                    self.emit_raw2(mf, a::v3op(q, a::V3_AND, 1, 0, 0, 0), dst, rx, ry, m::AIF_FP);
                    return;
                }
                if mt.op == O_VCMP && (mt.aux == C_NE || mt.aux == C_UNE) && cr.lv.count[mask_v as usize] == 1 && cr.lv.def_blk[mask_v as usize] == cur_blk {
                    let cvt = cr.vt(mt.a);
                    if in_vreg(cvt) && type_bytes(cvt, 8) == nb {
                        let clt = lane_type(cvt);
                        let ceb = type_bytes(clt, 8);
                        let dst = self.ensure_vreg(mf, i, ty);
                        let rx = self.val_reg(cr, cfg, mf, val_v);
                        let eq_v = mf.new_vreg(true, nb as u8);
                        self.emit_vcmp_eq(cr, cfg, mf, eq_v, mt.a, mt.b, clt, ceb, q);
                        self.emit_raw2(mf, a::v3op(q, a::V3_AND, 1, 0, 0, 0), dst, rx, eq_v, m::AIF_FP);
                        return;
                    }
                }
            }
        }

        // `O_ADD` / `O_SUB` of single-use `O_MUL` -> NEON `mla` / `mls` (eb <= 4).
        if (op == O_ADD || op == O_SUB) && in_vreg(ty) && !is_float(lt) && eb <= 4 {
            let b = cr.b();
            let cur_blk = cr.lv.def_blk[i as usize];
            let sides: u32 = if op == O_ADD {
                2
            } else {
                1
            };
            for side in 0..sides {
                let (mul_v, acc_v) = if side == 0 {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                if (mul_v & (VPARAM | VFLAG)) != 0 || mul_v == VNONE {
                    continue;
                }
                let mt = b.insts[mul_v as usize];
                if mt.op == O_MUL && mt.ty == ty && cr.lv.count[mul_v as usize] == 1 && cr.lv.def_blk[mul_v as usize] == cur_blk {
                    let dst = self.ensure_vreg(mf, i, ty);
                    let ra = self.val_reg(cr, cfg, mf, acc_v);
                    let rx = self.val_reg(cr, cfg, mf, mt.a);
                    let ry = self.val_reg(cr, cfg, mf, mt.b);
                    let vop = if op == O_ADD {
                        a::V3_MLA
                    } else {
                        a::V3_MLS
                    };
                    self.emit_raw_tied(
                        mf,
                        a::v3op(q, vop, vsize(eb), 0, 0, 0),
                        m::RAW_RN | m::RAW_RM,
                        dst,
                        ra,
                        rx,
                        ry,
                        m::AIF_FP,
                    );
                    return;
                }
            }
        }

        // Indexed `fmul` by lane/scalar (`O_FMUL` with folded `O_SPLAT`).
        if op == O_FMUL && in_vreg(ty) {
            let sp_v = if (t.b & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.b as usize].op == O_SPLAT {
                t.b
            } else if (t.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.a as usize].op == O_SPLAT {
                t.a
            } else {
                VNONE
            };
            if sp_v != VNONE {
                let other = if sp_v == t.b {
                    t.a
                } else {
                    t.b
                };
                let sp = cr.b().insts[sp_v as usize];
                let mut rm = m::NO_REG;
                let mut k: u32 = 0;
                if (sp.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[sp.a as usize].op == O_VEXTRACT && in_vreg(
                    cr.vt(cr.b().insts[sp.a as usize].a),
                ) {
                    let ex = cr.b().insts[sp.a as usize];
                    rm = self.val_reg(cr, cfg, mf, ex.a);
                    k = ex.aux;
                } else {
                    rm = self.val_reg(cr, cfg, mf, sp.a);
                }
                let rn = self.val_reg(cr, cfg, mf, other);
                let dst = self.ensure_vreg(mf, i, ty);
                let dbl = lt == T_F64;
                let (h, l) = if dbl {
                    (k, 0u32)
                } else {
                    (k >> 1, k & 1)
                };
                self.emit_raw2(
                    mf,
                    0x0F809000u32 | a::on(q, 1u32 << 30) | a::on(dbl, 1u32 << 22) | l << 21 | h << 11,
                    dst,
                    rn,
                    rm,
                    m::AIF_FP,
                );
                return;
            }
        }

        // Bitwise select `(a & m) | (b & ~m)` (or `^`) -> NEON `bsl` (DIT-safe, handles splatted scalar masks).
        if (op == O_OR || op == O_XOR) && in_vreg(ty) {
            let (mask, tv, fv) = lv::vec_bitselect_of(cr.b(), t);
            if mask != VNONE {
                let dst = self.ensure_vreg(mf, i, ty);
                let rm = self.val_reg(cr, cfg, mf, mask);
                let rt = self.val_reg(cr, cfg, mf, tv);
                let rf = self.val_reg(cr, cfg, mf, fv);
                self.emit_raw_tied(
                    mf,
                    a::v3op(q, a::V3_EOR, 1, 0, 0, 0),
                    m::RAW_RN | m::RAW_RM,
                    dst,
                    rm,
                    rt,
                    rf,
                    m::AIF_FP,
                );
                return;
            }
        }

        // `O_MUL` on `<2 x i64>` in vreg.
        if op == O_MUL && eb == 8 && q && in_vreg(ty) {
            let dst = self.ensure_vreg(mf, i, ty);
            let rx = self.val_reg(cr, cfg, mf, t.a);
            let ry = self.val_reg(cr, cfg, mf, t.b);
            self.lower_mul64_reg(mf, dst, rx, ry);
            return;
        }

        let mut un = false;
        let w = neon_of_op(op, lt, &mut un);
        if w != NONE {
            if in_vreg(ty) {
                let dst = self.ensure_vreg(mf, i, ty);
                let wq = w | a::on(q, 1u32 << 30);
                let rx = self.val_reg(cr, cfg, mf, t.a);
                if un {
                    self.emit_raw1(mf, wq, dst, rx, m::AIF_FP);
                } else {
                    let ry = self.val_reg(cr, cfg, mf, t.b);
                    self.emit_raw2(mf, wq, dst, rx, ry, m::AIF_FP);
                }
                return;
            }
            let doff = self.ensure_slot(cr, i, ty);
            self.emit_neon_mem_chunks(
                cr,
                mf,
                w,
                doff,
                t.a,
                if un {
                    VNONE
                } else {
                    t.b
                },
                VNONE,
                nb,
            );
            return;
        }

        // Fallback: scalar lane-by-lane loop (e.g. vector `sdiv`/`udiv`/`srem`/`urem`/64-bit mul in wide vec).
        let _ = n;
        self.lower_vec_scalar_lanes(cr, cfg, mf, i, t);
    }

    // Generic scalar lane-by-lane fallback for any vector op lacking a direct NEON instruction.
    fn lower_vec_scalar_lanes(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        let n = lanes(ty);
        let op = t.op;
        let in_v = in_vreg(ty);
        let dst_slot = if in_v {
            cr.slot_alloc(nb, 16) as i32
        } else {
            self.ensure_slot(cr, i, ty)
        };
        let a_slot = if in_vreg(cr.vt(t.a)) {
            let sl = cr.slot_alloc(nb, 16) as i32;
            let rv = self.val_reg(cr, cfg, mf, t.a);
            self.emit_store(mf, rv, m::MEM_SP_SLOT, sl, nb as u8, true, 0);
            sl
        } else {
            self.vslot[self.vx(t.a) as usize]
        };
        let b_slot = if t.b != VNONE && is_vec(cr.vt(t.b)) {
            if in_vreg(cr.vt(t.b)) {
                let sl = cr.slot_alloc(nb, 16) as i32;
                let rv = self.val_reg(cr, cfg, mf, t.b);
                self.emit_store(mf, rv, m::MEM_SP_SLOT, sl, nb as u8, true, 0);
                sl
            } else {
                self.vslot[self.vx(t.b) as usize]
            }
        } else {
            -1i32
        };
        let sf = eb == 8;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let signed = op == O_SDIV || op == O_SREM || op == O_ASHR || op == O_MULHS;
        for k in 0..n {
            let off = (k * eb) as i32;
            let ra = mf.new_vreg(is_float(lt), 8);
            self.emit_load(mf, ra, m::MEM_SP_SLOT, a_slot + off, eb as u8, is_float(lt), signed && eb < 4, 0);
            let rd = mf.new_vreg(is_float(lt), 8);
            if b_slot >= 0 {
                let rb = mf.new_vreg(is_float(lt), 8);
                self.emit_load(mf, rb, m::MEM_SP_SLOT, b_slot + off, eb as u8, is_float(lt), signed && eb < 4, 0);
                if op == O_MUL {
                    self.emit_raw2(mf, a::mul(sf, 0, 0, 0), rd, ra, rb, fl64);
                } else if op == O_MULHU || op == O_MULHS {
                    if sf {
                        self.emit_raw2(mf, a::mulh(signed, 0, 0, 0), rd, ra, rb, m::AIF_64);
                    } else {
                        let p = mf.new_vreg(false, 8);
                        if eb == 4 {
                            self.emit_raw2(mf, a::mull(signed, 0, 0, 0), p, ra, rb, m::AIF_64);
                            self.emit_raw1(mf, a::lsr_imm(true, 0, 0, 32), rd, p, m::AIF_64);
                        } else {
                            self.emit_raw2(mf, a::mul(false, 0, 0, 0), p, ra, rb, 0);
                            self.emit_raw1(mf, a::lsr_imm(false, 0, 0, eb * 8), rd, p, 0);
                        }
                    }
                } else if op == O_SDIV || op == O_UDIV {
                    self.emit_raw2(
                        mf,
                        a::dp2(
                            sf,
                            if signed {
                                a::DP2_SDIV
                            } else {
                                a::DP2_UDIV
                            },
                            0,
                            0,
                            0,
                        ),
                        rd,
                        ra,
                        rb,
                        fl64,
                    );
                } else if op == O_SREM || op == O_UREM {
                    let qv = mf.new_vreg(false, 8);
                    self.emit_raw2(
                        mf,
                        a::dp2(
                            sf,
                            if signed {
                                a::DP2_SDIV
                            } else {
                                a::DP2_UDIV
                            },
                            0,
                            0,
                            0,
                        ),
                        qv,
                        ra,
                        rb,
                        fl64,
                    );
                    self.emit_raw3(mf, a::madd(sf, true, 0, 0, 0, 0), rd, qv, rb, ra, fl64);
                } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
                    let mut sh = rb;
                    if eb < 4 {
                        let m = mf.new_vreg(false, 8);
                        self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(eb * 8 - 1, false)), m, rb, 0);
                        sh = m;
                    }
                    let opc = if op == O_SHL {
                        a::DP2_LSLV
                    } else if op == O_LSHR {
                        a::DP2_LSRV
                    } else {
                        a::DP2_ASRV
                    };
                    self.emit_raw2(mf, a::dp2(sf, opc, 0, 0, 0), rd, ra, sh, fl64);
                } else {
                    self.emit_raw2(mf, a::addsub_reg(sf, (op == O_SUB) as u32, false, 0, 0, 0, 0, 0), rd, ra, rb, fl64);
                }
            } else {
                self.emit_copy(mf, rd, ra, is_float(lt), 8);
            }
            self.emit_store(mf, rd, m::MEM_SP_SLOT, dst_slot + off, eb as u8, is_float(lt), 0);
        }
        if in_v {
            let dst = self.ensure_vreg(mf, i, ty);
            self.emit_load(mf, dst, m::MEM_SP_SLOT, dst_slot, nb as u8, true, false, 0);
        }
    }

    pub(module) fn lower_vcmp(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let vt = cr.vt(t.a);
        let lt = lane_type(vt);
        let nb = type_bytes(vt, 8);
        let q = nb == 16;
        let (w, swap) = neon_cmp(t.aux, lt);
        let neg = t.aux == C_NE || t.aux == C_UNE;
        if in_vreg(vt) {
            let dst = self.ensure_vreg(mf, i, t.ty);
            if t.aux == C_EQ || t.aux == C_NE {
                let eb = type_bytes(lt, 8);
                if neg {
                    let tmp = mf.new_vreg(true, nb as u8);
                    self.emit_vcmp_eq(cr, cfg, mf, tmp, t.a, t.b, lt, eb, q);
                    self.emit_raw1(mf, a::v2op(q, a::V2_NOT, 0, 0, 0), dst, tmp, m::AIF_FP);
                } else {
                    self.emit_vcmp_eq(cr, cfg, mf, dst, t.a, t.b, lt, eb, q);
                }
                return;
            }
            let rx = self.val_reg(
                cr,
                cfg,
                mf,
                if swap {
                    t.b
                } else {
                    t.a
                },
            );
            let ry = self.val_reg(
                cr,
                cfg,
                mf,
                if swap {
                    t.a
                } else {
                    t.b
                },
            );
            let wq = w | a::on(q, 1u32 << 30);
            if neg {
                let tmp = mf.new_vreg(true, nb as u8);
                self.emit_raw2(mf, wq, tmp, rx, ry, m::AIF_FP);
                self.emit_raw1(mf, a::v2op(q, a::V2_NOT, 0, 0, 0), dst, tmp, m::AIF_FP);
            } else {
                self.emit_raw2(mf, wq, dst, rx, ry, m::AIF_FP);
            }
            return;
        }
        let doff = self.ensure_slot(cr, i, t.ty);
        let va = if swap {
            t.b
        } else {
            t.a
        };
        let vb = if swap {
            t.a
        } else {
            t.b
        };
        let sa = self.vslot[self.vx(va) as usize];
        let sb = self.vslot[self.vx(vb) as usize];
        let mut at: u32 = 0;
        while at < nb {
            let step: u32 = if nb - at >= 16 {
                16
            } else if nb - at >= 8 {
                8
            } else {
                4
            };
            let sq = step == 16;
            let rx = mf.new_vreg(true, step as u8);
            let ry = mf.new_vreg(true, step as u8);
            self.emit_load(mf, rx, m::MEM_SP_SLOT, sa + at as i32, step as u8, true, false, 0);
            self.emit_load(mf, ry, m::MEM_SP_SLOT, sb + at as i32, step as u8, true, false, 0);
            let tmp = mf.new_vreg(true, step as u8);
            self.emit_raw2(mf, w | a::on(sq, 1u32 << 30), tmp, rx, ry, m::AIF_FP);
            let res = if neg {
                let r2 = mf.new_vreg(true, step as u8);
                self.emit_raw1(mf, a::v2op(sq, a::V2_NOT, 0, 0, 0), r2, tmp, m::AIF_FP);
                r2
            } else {
                tmp
            };
            self.emit_store(mf, res, m::MEM_SP_SLOT, doff + at as i32, step as u8, true, 0);
            at += step;
        }
    }

    fn set_pred(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        c: u16,
        v: Value,
        w: Value,
        sz: u32,
        n: u32,
    ) {
        let rm = self.val_reg(cr, cfg, mf, v);
        // PTRUE p7.T, vlN (VL1..VL8 = 1..8, VL16 = 9).
        self.emit_raw(
            mf,
            a::sve_ptrue(sz, 7, ast::pick(n <= 8, n, 9u32)),
            m::RAW_NO_WR,
            m::NO_REG,
            m::NO_REG,
            m::NO_REG,
            m::NO_REG,
            m::AIF_VOLATILE,
        );
        if c != C_COUNT {
            let rw = self.val_reg(cr, cfg, mf, w);
            let (base, swap) = SVE_CMP[c as usize];
            let rn = if swap {
                rw
            } else {
                rm
            };
            let rm2 = if swap {
                rm
            } else {
                rw
            };
            self.emit_raw(
                mf,
                base | sz << 22 | 7u32 << 10,
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                rn,
                rm2,
                m::NO_REG,
                m::AIF_FP | m::AIF_VOLATILE,
            );
        } else {
            self.emit_raw(
                mf,
                a::sve_cmpne_imm(sz, 0, 7, 0, 0),
                m::RAW_RN | m::RAW_NO_WR,
                m::NO_REG,
                rm,
                m::NO_REG,
                m::NO_REG,
                m::AIF_FP | m::AIF_VOLATILE,
            );
        }
        self.pv = VNONE;
        self.psz = sz;
        self.pc = c;
        self.pa = v;
        self.pb = w;
    }

    const fn holds_pred(self: &Self, cr: &place::Core, m_val: Value, sz: u32) bool {
        if self.pa == VNONE || self.psz != sz {
            return false;
        }
        if self.pc == C_COUNT {
            return m_val == self.pa;
        }
        if (m_val & (VPARAM | VFLAG)) != 0 || m_val == VNONE {
            return false;
        }
        let t = cr.b().insts[m_val as usize];
        return t.op == O_VCMP && t.aux == self.pc && t.a == self.pa && t.b == self.pb;
    }

    fn lower_masked_pred(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        store: bool,
        ops: &[Value; 4],
        tys: &[u8; 4],
    ) {
        let vt = tys[2];
        let nb = type_bytes(vt, 8);
        let sz = type_bytes(lane_type(vt), 8).trailing_zeros() as u32;
        let n = lanes(vt);
        let (c, v, w) = pred_mask(cr.b(), cr.b().insts[i as usize]);
        let p = self.val_reg(cr, cfg, mf, ops[0]);
        if self.pv != ops[1] || self.psz != sz {
            self.set_pred(cr, cfg, mf, c, v, w, sz, n);
            self.pv = ops[1];
        }
        if store {
            let rv = self.val_reg(cr, cfg, mf, ops[2]);
            self.emit_raw(
                mf,
                a::sve_st1(sz, 0, 0, 0),
                m::RAW_RD_TIED | m::RAW_NO_WR | m::RAW_RN,
                m::NO_REG,
                rv,
                p,
                m::NO_REG,
                m::AIF_FP | m::AIF_VOLATILE,
            );
            return;
        }
        let dst = self.ensure_vreg(mf, i, vt);
        if zero_vec(cr.b(), ops[2]) {
            self.emit_raw(
                mf,
                a::sve_ld1(sz, 0, 0, 0),
                m::RAW_RD | m::RAW_RN,
                dst,
                p,
                m::NO_REG,
                m::NO_REG,
                m::AIF_FP | m::AIF_VOLATILE,
            );
            return;
        }
        let rf = self.val_reg(cr, cfg, mf, ops[2]);
        let rm = self.val_reg(cr, cfg, mf, v);
        let x = mf.new_vreg(true, nb as u8);
        self.emit_raw(
            mf,
            a::sve_ld1(sz, 0, 0, 0),
            m::RAW_RD | m::RAW_RN,
            x,
            p,
            m::NO_REG,
            m::NO_REG,
            m::AIF_FP | m::AIF_VOLATILE,
        );
        // BIF dst, rf, rm (dst tied to x): rf's lanes where rm's are 0.
        self.emit_raw_tied(
            mf,
            0x2EE01C00u32 | a::on(nb == 16, 1u32 << 30),
            m::RAW_RN | m::RAW_RM,
            dst,
            x,
            rf,
            rm,
            m::AIF_FP,
        );
    }

    pub(module) fn lower_vsel(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        let nb = type_bytes(ty, 8);
        if in_vreg(ty) {
            let sz = type_bytes(lane_type(ty), 8).trailing_zeros() as u32;
            let folded = (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[t.a as usize];
            if folded || self.holds_pred(cr, t.a, sz) {
                if folded && !self.holds_pred(cr, t.a, sz) {
                    let c = cr.b().insts[t.a as usize];
                    self.set_pred(cr, cfg, mf, c.aux, c.a, c.b, sz, lanes(ty));
                }
                let dst = self.ensure_vreg(mf, i, ty);
                let rx = self.val_reg(cr, cfg, mf, t.b);
                let ry = self.val_reg(cr, cfg, mf, t.c);
                self.emit_raw2(mf, a::sve_sel(sz, 0, 0, 0, 0), dst, rx, ry, m::AIF_FP | m::AIF_VOLATILE);
                return;
            }
            let q = nb == 16;
            let dst = self.ensure_vreg(mf, i, ty);
            let rm = self.val_reg(cr, cfg, mf, t.a);
            let rx = self.val_reg(cr, cfg, mf, t.b);
            let ry = self.val_reg(cr, cfg, mf, t.c);
            // `bsl vd, vn, vm` (vd tied to mask `rm`, selects vn where 1 else vm).
            self.emit_raw_tied(mf, a::v3op(q, a::V3_EOR, 1, 0, 0, 0), m::RAW_RN | m::RAW_RM, dst, rm, rx, ry, m::AIF_FP);
            return;
        }
        let doff = self.ensure_slot(cr, i, ty);
        let sm = self.vslot[self.vx(t.a) as usize];
        let sx = self.vslot[self.vx(t.b) as usize];
        let sy = self.vslot[self.vx(t.c) as usize];
        let mut at: u32 = 0;
        while at < nb {
            let step: u32 = if nb - at >= 16 {
                16
            } else if nb - at >= 8 {
                8
            } else {
                4
            };
            let sq = step == 16;
            let rm = mf.new_vreg(true, step as u8);
            let rx = mf.new_vreg(true, step as u8);
            let ry = mf.new_vreg(true, step as u8);
            let rd = mf.new_vreg(true, step as u8);
            self.emit_load(mf, rm, m::MEM_SP_SLOT, sm + at as i32, step as u8, true, false, 0);
            self.emit_load(mf, rx, m::MEM_SP_SLOT, sx + at as i32, step as u8, true, false, 0);
            self.emit_load(mf, ry, m::MEM_SP_SLOT, sy + at as i32, step as u8, true, false, 0);
            self.emit_raw_tied(mf, a::v3op(sq, a::V3_EOR, 1, 0, 0, 0), m::RAW_RN | m::RAW_RM, rd, rm, rx, ry, m::AIF_FP);
            self.emit_store(mf, rd, m::MEM_SP_SLOT, doff + at as i32, step as u8, true, 0);
            at += step;
        }
    }

    pub(module) fn lower_vec_select(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        // Scalar condition selecting between two vectors: broadcast condition to all-1s/0s mask and `bsl`.
        let ty = t.ty;
        let nb = type_bytes(ty, 8);
        let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
        let mask_gp = mf.new_vreg(false, 8);
        // `csetm x, cc` = `csinv x, xzr, xzr, inv(cc)`
        self.emit_raw(
            mf,
            a::csel(true, 1, 0, 0, a::ZR, a::ZR, a::invert(cc)),
            m::RAW_RD,
            mask_gp,
            m::NO_REG,
            m::NO_REG,
            m::NO_REG,
            m::AIF_64 | m::AIF_RFLAGS,
        );
        if in_vreg(ty) {
            let q = nb == 16;
            let dst = self.ensure_vreg(mf, i, ty);
            let mv = mf.new_vreg(true, nb as u8);
            self.emit_raw1(mf, 0x0E080C00u32 | a::on(q, 1u32 << 30), mv, mask_gp, m::AIF_FP);
            let rx = self.val_reg(cr, cfg, mf, t.b);
            let ry = self.val_reg(cr, cfg, mf, t.c);
            self.emit_raw_tied(mf, a::v3op(q, a::V3_EOR, 1, 0, 0, 0), m::RAW_RN | m::RAW_RM, dst, mv, rx, ry, m::AIF_FP);
            return;
        }
        let doff = self.ensure_slot(cr, i, ty);
        let sx = self.vslot[self.vx(t.b) as usize];
        let sy = self.vslot[self.vx(t.c) as usize];
        let mv = mf.new_vreg(true, 16);
        self.emit_raw1(mf, 0x4E080C00u32, mv, mask_gp, m::AIF_FP);
        let mut at: u32 = 0;
        while at < nb {
            let step: u32 = if nb - at >= 16 {
                16
            } else if nb - at >= 8 {
                8
            } else {
                4
            };
            let sq = step == 16;
            let rx = mf.new_vreg(true, step as u8);
            let ry = mf.new_vreg(true, step as u8);
            let rd = mf.new_vreg(true, step as u8);
            self.emit_load(mf, rx, m::MEM_SP_SLOT, sx + at as i32, step as u8, true, false, 0);
            self.emit_load(mf, ry, m::MEM_SP_SLOT, sy + at as i32, step as u8, true, false, 0);
            self.emit_raw_tied(mf, a::v3op(sq, a::V3_EOR, 1, 0, 0, 0), m::RAW_RN | m::RAW_RM, rd, mv, rx, ry, m::AIF_FP);
            self.emit_store(mf, rd, m::MEM_SP_SLOT, doff + at as i32, step as u8, true, 0);
            at += step;
        }
    }

    pub(module) fn lower_vextract_vinsert(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let k = t.aux as u32;
        if t.op == O_VEXTRACT {
            let eb = type_bytes(t.ty, 8);
            if in_vreg(cr.vt(t.a)) {
                let rv = self.val_reg(cr, cfg, mf, t.a);
                if is_float(t.ty) && k == 0 {
                    self.vmap[i as usize] = rv;
                    return;
                }
                let dst = self.ensure_vreg(mf, i, t.ty);
                let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
                if is_float(t.ty) {
                    self.emit_raw1(mf, 0x5E000400u32 | imm5 << 16, dst, rv, m::AIF_FP);
                } else {
                    self.emit_raw1(
                        mf,
                        0x0E003C00u32 | a::on(eb == 8, 1u32 << 30) | imm5 << 16,
                        dst,
                        rv,
                        if eb == 8 {
                            m::AIF_64
                        } else {
                            0u16
                        },
                    );
                    if eb < 4 {
                        self.clean[i as usize] = true;
                    }
                }
                return;
            }
            let dst = self.ensure_vreg(mf, i, t.ty);
            let soff = self.vslot[self.vx(t.a) as usize];
            self.emit_load(mf, dst, m::MEM_SP_SLOT, soff + (k * eb) as i32, eb as u8, is_float(t.ty), false, 0);
            if !is_float(t.ty) && eb < 4 {
                self.clean[i as usize] = true;
            }
            return;
        }
        // `O_VINSERT`
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(t.ty, 8);
        if !in_vreg(t.ty) {
            let doff = self.ensure_slot(cr, i, t.ty);
            let soff = self.vslot[self.vx(t.a) as usize];
            self.emit_copy_slots(mf, m::MEM_SP_SLOT, doff, m::MEM_SP_SLOT, soff, nb);
            let rs = self.val_reg(cr, cfg, mf, t.b);
            self.emit_store(mf, rs, m::MEM_SP_SLOT, doff + (k * eb) as i32, eb as u8, is_float(lt), 0);
            return;
        }
        let dst = self.ensure_vreg(mf, i, t.ty);
        if k == 0 && (t.a & (VPARAM | VFLAG)) == 0 {
            let at = cr.b().insts[t.a as usize];
            let mut is_zero_vec = false;
            if at.op == O_WCONST {
                let (w0, w1) = self.wconst_words(cr.b(), at);
                is_zero_vec = w0 == 0 && w1 == 0;
            } else if at.op == O_SPLAT && (at.a & (VPARAM | VFLAG)) == 0 {
                let st = cr.b().insts[at.a as usize];
                if st.op == O_ICONST {
                    let u = st.b as u64 << 32 | st.a as u64;
                    is_zero_vec = (u & mask_of(type_bits(st.ty, 8))) == 0;
                } else if st.op == O_FCONST {
                    let u = st.b as u64 << 32 | st.a as u64;
                    is_zero_vec = if st.ty == T_F64 {
                        u == 0
                    } else {
                        (u & 0xFFFFFFFF) == 0
                    };
                }
            }
            if is_zero_vec {
                let rs = self.val_reg(cr, cfg, mf, t.b);
                if is_float(lt) {
                    self.emit_raw1(mf, a::fmov(eb == 8, 0, 0), dst, rs, m::AIF_FP);
                    return;
                }
                if eb == 4 || eb == 8 {
                    self.emit_raw1(mf, a::fmov_gv(eb == 8, true, 0, 0), dst, rs, m::AIF_FP);
                    return;
                }
            }
        }
        let ra = self.val_reg(cr, cfg, mf, t.a);
        let rs = self.val_reg(cr, cfg, mf, t.b);
        let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
        if is_float(lt) {
            self.emit_raw_tied(mf, 0x6E000400u32 | imm5 << 16, m::RAW_RN, dst, ra, rs, m::NO_REG, m::AIF_FP);
        } else {
            self.emit_raw_tied(mf, 0x4E001C00u32 | imm5 << 16, m::RAW_RN, dst, ra, rs, m::NO_REG, m::AIF_FP);
        }
    }

    pub(module) fn lower_vunzip_vzip(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        let q = nb == 16;
        if in_vreg(t.ty) {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, t.a);
            let ry = self.val_reg(cr, cfg, mf, t.b);
            let w: u32 = if t.op == O_VUNZIP {
                0x0E001800u32 | t.aux as u32 << 14
            } else if t.op == O_VZIPLO {
                0x0E003800u32
            } else {
                0x0E007800u32
            };
            self.emit_raw2(mf, w | a::on(q, 1u32 << 30) | vsize(eb) << 22, dst, rx, ry, m::AIF_FP);
            return;
        }
        let doff = self.ensure_slot(cr, i, t.ty);
        let sa = self.vslot[self.vx(t.a) as usize];
        let sb = self.vslot[self.vx(t.b) as usize];
        let n = lanes(t.ty);
        if t.op == O_VUNZIP {
            for k in 0..n {
                let j = 2 * k + t.aux as u32;
                let (sbase, idx) = if j < n {
                    (sa, j)
                } else {
                    (sb, j - n)
                };
                let tmp = mf.new_vreg(false, 8);
                self.emit_load(mf, tmp, m::MEM_SP_SLOT, sbase + (idx * eb) as i32, eb as u8, false, false, 0);
                self.emit_store(mf, tmp, m::MEM_SP_SLOT, doff + (k * eb) as i32, eb as u8, false, 0);
            }
        } else {
            let h = if t.op == O_VZIPHI {
                n / 2
            } else {
                0u32
            };
            for k in 0..n / 2 {
                let ta = mf.new_vreg(false, 8);
                let tb = mf.new_vreg(false, 8);
                self.emit_load(mf, ta, m::MEM_SP_SLOT, sa + ((h + k) * eb) as i32, eb as u8, false, false, 0);
                self.emit_store(mf, ta, m::MEM_SP_SLOT, doff + (2 * k * eb) as i32, eb as u8, false, 0);
                self.emit_load(mf, tb, m::MEM_SP_SLOT, sb + ((h + k) * eb) as i32, eb as u8, false, false, 0);
                self.emit_store(mf, tb, m::MEM_SP_SLOT, doff + ((2 * k + 1) * eb) as i32, eb as u8, false, 0);
            }
        }
    }

    pub(module) fn lower_vmulw_vsumw_vdot(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        if t.op == O_VMULW {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, t.a);
            let ry = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw2(mf, mull_word(t, 0xC000), dst, rx, ry, m::AIF_FP);
            return;
        }
        if t.op == O_VSUMW {
            let nt = cr.vt(t.b);
            let nb = type_bytes(t.ty, 8);
            let lt = lane_type(t.ty);
            let ab = type_bytes(lt, 8);
            let mut eb = type_bytes(lane_type(nt), 8);
            let zero = zero_vec(cr.b(), t.a);
            if in_vreg(t.ty) {
                let q = a::on(nb == 16, 1u32 << 30);
                let mut cur = self.val_reg(cr, cfg, mf, t.b);
                while 2 * eb < ab {
                    let nxt = mf.new_vreg(true, nb as u8);
                    self.emit_raw1(mf, 0x2E202800u32 | q | vsize(eb) << 22, nxt, cur, m::AIF_FP);
                    cur = nxt;
                    eb *= 2;
                }
                let dst = self.ensure_vreg(mf, i, t.ty);
                if zero {
                    self.emit_raw1(mf, 0x2E202800u32 | q | vsize(eb) << 22, dst, cur, m::AIF_FP);
                } else {
                    let acc = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_raw_tied(
                        mf,
                        0x2E206800u32 | q | vsize(eb) << 22,
                        m::RAW_RN,
                        dst,
                        acc,
                        cur,
                        m::NO_REG,
                        m::AIF_FP,
                    );
                }
                return;
            }
            let doff = self.ensure_slot(cr, i, t.ty);
            let sa = if !zero {
                self.vslot[self.vx(t.a) as usize]
            } else {
                -1i32
            };
            let sb = self.vslot[self.vx(t.b) as usize];
            let n = lanes(t.ty);
            let g = lanes(nt) / n;
            let sg = t.aux != 0;
            for k in 0..n {
                let mut acc = mf.new_vreg(false, 8);
                if zero {
                    self.emit_movi(mf, acc, 0, true, false);
                } else {
                    self.emit_load(mf, acc, m::MEM_SP_SLOT, sa + (k * ab) as i32, ab as u8, false, false, 0);
                }
                for j in 0..g {
                    let y = mf.new_vreg(false, 8);
                    self.emit_load(mf, y, m::MEM_SP_SLOT, sb + ((k * g + j) * eb) as i32, eb as u8, false, sg, 0);
                    let nxt = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, a::addsub_reg(true, 0, false, 0, 0, 0, 0, 0), nxt, acc, y, m::AIF_64);
                    acc = nxt;
                }
                self.emit_store(mf, acc, m::MEM_SP_SLOT, doff + (k * ab) as i32, ab as u8, false, 0);
            }
            return;
        }
        // `O_VDOT`
        let nt = cr.vt(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        let sh = if sg {
            8u32
        } else {
            0u32
        };
        let use_dot = in_vreg(t.ty) && type_bytes(lane_type(t.ty), 8) == 4 && type_bytes(lane_type(nt), 8) == 1 && (cfg.cpu.vec_dot >> sh & 1) != 0;
        if use_dot {
            let q = a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30);
            let dst = self.ensure_vreg(mf, i, t.ty);
            let acc = self.val_reg(cr, cfg, mf, t.a);
            let rn = self.val_reg(cr, cfg, mf, t.b);
            let rm = self.val_reg(cr, cfg, mf, t.c);
            self.emit_raw_tied(
                mf,
                0x0E809400u32 | q | a::on(!sg, 1u32 << 29),
                m::RAW_RN | m::RAW_RM,
                dst,
                acc,
                rn,
                rm,
                m::AIF_FP,
            );
            return;
        }
        // Fallback lane-by-lane dot product.
        let nb = type_bytes(t.ty, 8);
        let in_v = in_vreg(t.ty);
        let doff = if in_v {
            cr.slot_alloc(nb, 16) as i32
        } else {
            self.ensure_slot(cr, i, t.ty)
        };
        let sa = if in_vreg(cr.vt(t.a)) {
            let sl = cr.slot_alloc(nb, 16) as i32;
            let rv = self.val_reg(cr, cfg, mf, t.a);
            self.emit_store(mf, rv, m::MEM_SP_SLOT, sl, nb as u8, true, 0);
            sl
        } else {
            self.vslot[self.vx(t.a) as usize]
        };
        let nnb = type_bytes(nt, 8);
        let sb = if in_vreg(nt) {
            let sl = cr.slot_alloc(nnb, 16) as i32;
            let rv = self.val_reg(cr, cfg, mf, t.b);
            self.emit_store(mf, rv, m::MEM_SP_SLOT, sl, nnb as u8, true, 0);
            sl
        } else {
            self.vslot[self.vx(t.b) as usize]
        };
        let sc = if in_vreg(nt) {
            let sl = cr.slot_alloc(nnb, 16) as i32;
            let rv = self.val_reg(cr, cfg, mf, t.c);
            self.emit_store(mf, rv, m::MEM_SP_SLOT, sl, nnb as u8, true, 0);
            sl
        } else {
            self.vslot[self.vx(t.c) as usize]
        };
        let lt = lane_type(t.ty);
        let ab = type_bytes(lt, 8);
        let eb = type_bytes(lane_type(nt), 8);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        for k in 0..n {
            let mut acc = mf.new_vreg(false, 8);
            self.emit_load(mf, acc, m::MEM_SP_SLOT, sa + (k * ab) as i32, ab as u8, false, false, 0);
            for j in 0..g {
                let y = mf.new_vreg(false, 8);
                let z = mf.new_vreg(false, 8);
                self.emit_load(mf, y, m::MEM_SP_SLOT, sb + ((k * g + j) * eb) as i32, eb as u8, false, sg, 0);
                self.emit_load(mf, z, m::MEM_SP_SLOT, sc + ((k * g + j) * eb) as i32, eb as u8, false, sg, 0);
                let nxt = mf.new_vreg(false, 8);
                self.emit_raw3(mf, a::madd(true, false, 0, 0, 0, 0), nxt, y, z, acc, m::AIF_64);
                acc = nxt;
            }
            self.emit_store(mf, acc, m::MEM_SP_SLOT, doff + (k * ab) as i32, ab as u8, false, 0);
        }
        if in_v {
            let dst = self.ensure_vreg(mf, i, t.ty);
            self.emit_load(mf, dst, m::MEM_SP_SLOT, doff, nb as u8, true, false, 0);
        }
    }

    pub(module) fn lower_vec_conv(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ft = cr.vt(t.a);
        let tt = t.ty;
        let op = t.op;
        if op == O_BITCAST {
            if in_vreg(ft) && in_vreg(tt) {
                let dst = self.ensure_vreg(mf, i, tt);
                let rn = self.val_reg(cr, cfg, mf, t.a);
                self.emit_copy(mf, dst, rn, true, type_bytes(tt, 8) as u8);
                return;
            }
            if in_vreg(ft) && type_bytes(ft, 8) == 8 && !is_vec(tt) {
                let dst = self.ensure_vreg(mf, i, tt);
                let rn = self.val_reg(cr, cfg, mf, t.a);
                if is_float(tt) {
                    self.emit_copy(mf, dst, rn, true, 8);
                } else {
                    self.emit_raw1(mf, a::fmov_gv(true, false, 0, 0), dst, rn, m::AIF_64);
                }
                return;
            }
            if !is_vec(ft) && in_vreg(tt) && type_bytes(tt, 8) == 8 {
                let dst = self.ensure_vreg(mf, i, tt);
                let rn = self.val_reg(cr, cfg, mf, t.a);
                if is_float(ft) {
                    self.emit_copy(mf, dst, rn, true, 8);
                } else {
                    self.emit_raw1(mf, a::fmov_gv(true, true, 0, 0), dst, rn, m::AIF_FP);
                }
                return;
            }
            // Bitcast via stack slot for 128-bit <-> i128 or wide vectors.
            let nb = type_bytes(tt, 8);
            let sl = if is_mem_ty(tt) {
                self.ensure_slot(cr, i, tt)
            } else {
                cr.slot_alloc(nb, 16) as i32
            };
            if ft == T_I128 {
                let (lo, hi) = self.val_i128(cr, mf, t.a);
                self.emit_store(mf, lo, m::MEM_SP_SLOT, sl, 8, false, 0);
                self.emit_store(mf, hi, m::MEM_SP_SLOT, sl + 8, 8, false, 0);
            } else if is_mem_ty(ft) {
                self.emit_copy_slots(mf, m::MEM_SP_SLOT, sl, m::MEM_SP_SLOT, self.vslot[self.vx(t.a) as usize], nb);
            } else {
                let rv = self.val_reg(cr, cfg, mf, t.a);
                self.emit_store(mf, rv, m::MEM_SP_SLOT, sl, nb as u8, is_fp_ty(ft), 0);
            }
            if tt == T_I128 {
                let (dlo, dhi) = self.ensure_i128(mf, i);
                self.emit_load(mf, dlo, m::MEM_SP_SLOT, sl, 8, false, false, 0);
                self.emit_load(mf, dhi, m::MEM_SP_SLOT, sl + 8, 8, false, false, 0);
            } else if !is_mem_ty(tt) {
                let dst = self.ensure_vreg(mf, i, tt);
                self.emit_load(mf, dst, m::MEM_SP_SLOT, sl, nb as u8, is_fp_ty(tt), false, 0);
            }
            return;
        }
        let fl = lane_type(ft);
        let tl = lane_type(tt);
        let nb_f = type_bytes(ft, 8);
        let nb_t = type_bytes(tt, 8);
        // Fold `trunc(lshr(v, splat(k)))` into NEON `shrn` (`0x0F008400 | (2*eb_t_bits - k)<<16`).
        if op == O_TRUNC && nb_f == 16 && nb_t == 8 && type_bytes(fl, 8) == 2 * type_bytes(tl, 8) && (t.a & (VPARAM | VFLAG)) == 0 {
            let sh = cr.b().insts[t.a as usize];
            if sh.op == O_LSHR && (sh.b & (VPARAM | VFLAG)) == 0 && cr.b().insts[sh.b as usize].op == O_SPLAT {
                let mut kv: u64 = 0;
                if cr.const_of(cr.b().insts[sh.b as usize].a, &mut kv) {
                    let tb_bits = type_bits(tl, 8);
                    let k = (kv & mask_of(type_bits(fl, 8))) as u32;
                    if k >= 1 && k <= tb_bits {
                        let dst = self.ensure_vreg(mf, i, tt);
                        let rx = self.val_reg(cr, cfg, mf, sh.a);
                        let immhb = 2 * tb_bits - k << 16;
                        self.emit_raw1(mf, 0x0F008400u32 | immhb, dst, rx, m::AIF_FP);
                        return;
                    }
                }
            }
        }
        let w = neon_conv(op, fl, tl);
        if w != NONE && in_vreg(ft) && in_vreg(tt) {
            let dst = self.ensure_vreg(mf, i, tt);
            let rx = self.val_reg(cr, cfg, mf, t.a);
            let q_same = nb_f == nb_t && nb_t == 16;
            self.emit_raw1(mf, w | a::on(q_same, 1u32 << 30), dst, rx, m::AIF_FP);
            return;
        }
        // Two-step NEON conversions (i32->f64, f64->i32, f32->i64).
        if in_vreg(ft) && in_vreg(tt) {
            let dst = self.ensure_vreg(mf, i, tt);
            let rx = self.val_reg(cr, cfg, mf, t.a);
            if (op == O_SITOFP || op == O_UITOFP) && fl == T_I32 && tl == T_F64 {
                let w1 = neon_conv(
                    if op == O_SITOFP {
                        O_SEXT
                    } else {
                        O_ZEXT
                    },
                    T_I32,
                    T_I64,
                );
                let w2 = neon_conv(op, T_I64, T_F64) | 1u32 << 30;
                let tmp = mf.new_vreg(true, 16);
                self.emit_raw1(mf, w1, tmp, rx, m::AIF_FP);
                self.emit_raw1(mf, w2, dst, tmp, m::AIF_FP);
                return;
            }
            if (op == O_FPTOSI || op == O_FPTOUI) && fl == T_F64 && tl == T_I32 {
                let w1 = neon_conv(op, T_F64, T_I64) | 1u32 << 30;
                let w2 = if t.aux == CV_UNCHECKED {
                    a::v2op(false, 0x12, 2, 0, 0)
                } else {
                    a::v2op(false, ast::pick(op == O_FPTOSI, 0x14u32, 0x34), 2, 0, 0)
                };
                let tmp = mf.new_vreg(true, 16);
                self.emit_raw1(mf, w1, tmp, rx, m::AIF_FP);
                self.emit_raw1(mf, w2, dst, tmp, m::AIF_FP);
                return;
            }
            if (op == O_FPTOSI || op == O_FPTOUI) && fl == T_F32 && tl == T_I64 {
                let w1 = neon_conv(O_FPEXT, T_F32, T_F64);
                let w2 = neon_conv(op, T_F64, T_I64) | 1u32 << 30;
                let tmp = mf.new_vreg(true, 16);
                self.emit_raw1(mf, w1, tmp, rx, m::AIF_FP);
                self.emit_raw1(mf, w2, dst, tmp, m::AIF_FP);
                return;
            }
        }
        // General lane-by-lane conversion fallback.
        let in_vt = in_vreg(tt);
        let doff = if in_vt {
            cr.slot_alloc(nb_t, 16) as i32
        } else {
            self.ensure_slot(cr, i, tt)
        };
        let soff = if in_vreg(ft) {
            let sl = cr.slot_alloc(nb_f, 16) as i32;
            let rv = self.val_reg(cr, cfg, mf, t.a);
            self.emit_store(mf, rv, m::MEM_SP_SLOT, sl, nb_f as u8, true, 0);
            sl
        } else {
            self.vslot[self.vx(t.a) as usize]
        };
        let feb = type_bytes(fl, 8);
        let teb = type_bytes(tl, 8);
        let n = lanes(tt);
        for k in 0..n {
            let ra = mf.new_vreg(is_float(fl), 8);
            self.emit_load(
                mf,
                ra,
                m::MEM_SP_SLOT,
                soff + (k * feb) as i32,
                feb as u8,
                is_float(fl),
                op == O_SEXT || op == O_SITOFP,
                0,
            );
            let rd = mf.new_vreg(is_float(tl), 8);
            if op == O_SEXT || op == O_ZEXT || op == O_TRUNC {
                self.emit_copy(mf, rd, ra, false, 8);
            } else if op == O_FPEXT {
                self.emit_raw1(mf, a::fcvt(true, 0, 0), rd, ra, m::AIF_FP);
            } else if op == O_FPTRUNC {
                self.emit_raw1(mf, a::fcvt(false, 0, 0), rd, ra, m::AIF_FP);
            } else if op == O_SITOFP || op == O_UITOFP {
                self.emit_raw1(mf, a::cvtf(feb == 8, tl == T_F64, op == O_SITOFP, 0, 0), rd, ra, m::AIF_FP);
            } else if op == O_FPTOSI || op == O_FPTOUI {
                let signed = op == O_FPTOSI;
                if teb < 4 && t.aux != CV_UNCHECKED {
                    let raw = mf.new_vreg(false, 4);
                    self.emit_raw1(mf, a::fcvtz(false, fl == T_F64, signed, 0, 0), raw, ra, 0);
                    self.emit_clamp_lane(mf, rd, raw, teb * 8, signed);
                } else {
                    self.emit_raw1(
                        mf,
                        a::fcvtz(teb == 8, fl == T_F64, signed, 0, 0),
                        rd,
                        ra,
                        if teb == 8 {
                            m::AIF_64
                        } else {
                            0u16
                        },
                    );
                }
            }
            self.emit_store(mf, rd, m::MEM_SP_SLOT, doff + (k * teb) as i32, teb as u8, is_float(tl), 0);
        }
        if in_vt {
            let dst = self.ensure_vreg(mf, i, tt);
            self.emit_load(mf, dst, m::MEM_SP_SLOT, doff, nb_t as u8, true, false, 0);
        }
    }

    // Load a 16B or 8B constant byte-index table for `tbl`/`tbx` into a fresh vreg.
    fn load_tbl_mask(self: &Self, cr: &mut place::Core, mf: &mut m::MirFn, w0: u64, w1: u64, q: bool) u32 {
        let tbl = mf.new_vreg(
            true,
            if q {
                16u8
            } else {
                8u8
            },
        );
        if q {
            let os = cr.const_sym("__sc_k.", [w0, w1]);
            let sidx = mf.add_sym(NONE, os, 0);
            let mut ld = m::minit(m::AI_LOAD_SYM, 16);
            ld.dst = tbl;
            ld.disp = sidx as i32;
            ld.fl = m::AIF_FP;
            self.push_ins(mf, ld);
        } else {
            self.emit_fmovi(mf, tbl, w0, 0, 8, false);
        }
        return tbl;
    }

    fn lower_tbl_lanes(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        ops: &[Value; 4],
    ) {
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let n = lanes(t.ty);
        let eb = nb / n;
        let dst = self.ensure_vreg(mf, i, t.ty);
        let mut acc = m::NO_REG;
        for o in 0..t.b {
            let mut w: [u64; 2] = [0, 0];
            for m_i in 0..n {
                let j = cr.b().pool[(t.c + 1 + m_i) as usize];
                for y in 0..eb {
                    let byte = if j / n == o {
                        (j % n * eb + y) as u64
                    } else {
                        0xFFu64
                    };
                    let at = m_i * eb + y;
                    w[(at / 8) as usize] |= byte << (at % 8 * 8) as u64;
                }
            }
            let ro = self.val_reg(cr, cfg, mf, ops[o as usize]);
            let tbl = self.load_tbl_mask(cr, mf, w[0], w[1], q);
            let out_v = if o + 1 == t.b {
                dst
            } else {
                mf.new_vreg(true, nb as u8)
            };
            if o == 0 {
                self.emit_raw2(mf, 0x0E000000u32 | a::on(q, 1u32 << 30), out_v, ro, tbl, m::AIF_FP);
            } else {
                // `tbx out_v(tied to acc), {ro}, tbl`
                self.emit_raw_tied(
                    mf,
                    0x0E001000u32 | a::on(q, 1u32 << 30),
                    m::RAW_RN | m::RAW_RM,
                    out_v,
                    acc,
                    ro,
                    tbl,
                    m::AIF_FP,
                );
            }
            acc = out_v;
        }
    }

    // Lower any 256-bit constant permutation (`nb == 32`, 1..3 sources) by splitting inputs and
    // outputs into 128-bit NEON halves and synthesizing each output half via `tbl`/`tbx`.
    fn lower_perm32(self: &mut Self, cr: &mut place::Core, mf: &mut m::MirFn, i: u32, t: Inst, ops: &[Value; 4]) {
        let b = cr.b();
        let n = lanes(t.ty);
        let hn = n / 2;
        let eb = 32 / n;
        let nh: u32 = t.b * 2;
        let mut need_h: [bool; 6] = [false; 6];
        for m_i in 0..n {
            let j = b.pool[(t.c + 1 + m_i) as usize];
            let hid = 2 * (j / n) + j % n / hn;
            if hid < nh {
                need_h[hid as usize] = true;
            }
        }
        let mut hv: [u32; 6] = [m::NO_REG; 6];
        for s in 0..nh as usize {
            if !need_h[s] {
                continue;
            }
            let soff = self.vslot[self.vx(ops[s / 2]) as usize];
            let r = mf.new_vreg(true, 16);
            self.emit_load(mf, r, m::MEM_SP_SLOT, soff + 16 * (s % 2) as i32, 16, true, false, 0);
            hv[s] = r;
        }
        let mut out_h: [u32; 2] = [m::NO_REG; 2];
        for oh in 0..2u32 {
            let base_l = oh * hn;
            let mut single_h: u32 = NONE;
            let mut is_ident = true;
            let mut used_h: [bool; 6] = [false; 6];
            for k in 0..hn {
                let j = b.pool[(t.c + 1 + base_l + k) as usize];
                let hid = 2 * (j / n) + j % n / hn;
                let in_h = j % hn;
                if hid < nh {
                    used_h[hid as usize] = true;
                }
                if single_h == NONE {
                    single_h = hid;
                } else if single_h != hid {
                    is_ident = false;
                }
                if in_h != k {
                    is_ident = false;
                }
            }
            if is_ident && single_h < nh && hv[single_h as usize] != m::NO_REG {
                out_h[oh as usize] = hv[single_h as usize];
                continue;
            }
            let mut acc = m::NO_REG;
            for s in 0..nh {
                if !used_h[s as usize] {
                    continue;
                }
                let mut w: [u64; 2] = [0, 0];
                for k in 0..hn {
                    let j = b.pool[(t.c + 1 + base_l + k) as usize];
                    let hid = 2 * (j / n) + j % n / hn;
                    let in_h = j % hn;
                    for y in 0..eb {
                        let byte = if hid == s {
                            (in_h * eb + y) as u64
                        } else {
                            0xFFu64
                        };
                        let at = k * eb + y;
                        w[(at / 8) as usize] |= byte << (at % 8 * 8) as u64;
                    }
                }
                let tbl = self.load_tbl_mask(cr, mf, w[0], w[1], true);
                let dv = mf.new_vreg(true, 16);
                if acc == m::NO_REG {
                    self.emit_raw2(mf, 0x4E000000u32, dv, hv[s as usize], tbl, m::AIF_FP);
                } else {
                    self.emit_raw_tied(
                        mf,
                        0x4E001000u32,
                        m::RAW_RN | m::RAW_RM,
                        dv,
                        acc,
                        hv[s as usize],
                        tbl,
                        m::AIF_FP,
                    );
                }
                acc = dv;
            }
            out_h[oh as usize] = acc;
        }
        let doff = self.ensure_slot(cr, i, t.ty);
        self.emit_store(mf, out_h[0], m::MEM_SP_SLOT, doff, 16, true, 0);
        self.emit_store(mf, out_h[1], m::MEM_SP_SLOT, doff + 16, 16, true, 0);
    }

    pub(module) fn lower_vop(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        let (code, sg) = gc::vop_unpack(cr, t, &mut ops, &mut tys);
        let simd = code >= core::OP_SIMD && code < core::OP_CMP_LANES;
        let sc: u8 = if simd {
            (code - core::OP_SIMD) as u8
        } else {
            0u8
        };
        let rule: u8 = if simd {
            core::simd_op(sc).rule
        } else {
            0u8
        };

        // 0. Deinterleaving load of 3-element struct (`cr.lv.ld3_field` -> `ld3 {v0.T, v1.T, v2.T}, [base]`).
        let ld3f = cr.lv.ld3_field(cr.b(), i);
        if ld3f != NONE && in_vreg(t.ty) {
            let l0 = cr.b().insts[cr.b().pool[t.a as usize] as usize];
            let ad = self.resolve_addr(cr, cfg, mf, l0.a, l0.c as i32, 16, false, false);
            let base_r = if ad.base == m::MEM_SP_SLOT || ad.base == m::MEM_ARG || ad.base == m::MEM_OUT || ad.disp != 0 {
                let p_v = mf.new_vreg(false, 8);
                self.emit_adroff(mf, p_v, ad.base, ad.disp, false);
                p_v
            } else {
                ad.base
            };
            let nb = type_bytes(t.ty, 8);
            let q = nb == 16;
            let sz_log2 = (nb / lanes(t.ty)).trailing_zeros() as u32;
            let mut ins = m::minit(m::AI_LD3, nb as u8);
            ins.base = base_r;
            ins.imm_idx = 0x0C404000u32 | a::on(q, 1u32 << 30) | sz_log2 << 10;
            ins.fl = m::AIF_VOLATILE | m::AIF_FP;
            self.push_ins(mf, ins);
            let dst = self.ensure_vreg(mf, i, t.ty);
            self.emit_copy(mf, dst, m::FP_BASE + ld3f, true, nb as u8);
            return;
        }

        // 1. Constant permutation (`lv::classify_perm`).
        let pp = lv::classify_perm(cr.b(), t);
        if pp.kind != lv::PK_NONE && type_bytes(t.ty, 8) == 32 {
            self.lower_perm32(cr, mf, i, t, &ops);
            return;
        }
        if pp.kind != lv::PK_NONE && in_vreg(t.ty) {
            let nb = type_bytes(t.ty, 8);
            let q = nb == 16;
            let eb = type_bytes(lane_type(t.ty), 8);
            let dst = self.ensure_vreg(mf, i, t.ty);
            if pp.kind == lv::PK_ID {
                let rx = self.val_reg(cr, cfg, mf, ops[pp.src as usize]);
                self.emit_copy(mf, dst, rx, true, nb as u8);
            } else if pp.kind == lv::PK_DUP {
                let rx = self.val_reg(cr, cfg, mf, ops[pp.src as usize]);
                let imm5 = eb | pp.arg << eb.trailing_zeros() as u32 + 1;
                self.emit_raw1(mf, 0x0E000400u32 | a::on(q, 1u32 << 30) | imm5 << 16, dst, rx, m::AIF_FP);
            } else if pp.kind == lv::PK_ROT {
                let rx = self.val_reg(cr, cfg, mf, ops[pp.src as usize]);
                let ry = if pp.src2 == pp.src {
                    rx
                } else {
                    self.val_reg(cr, cfg, mf, ops[pp.src2 as usize])
                };
                self.emit_raw2(mf, 0x2E000000u32 | a::on(q, 1u32 << 30) | pp.arg << 11, dst, rx, ry, m::AIF_FP);
            } else if pp.kind == lv::PK_REV {
                let mut src = self.val_reg(cr, cfg, mf, ops[pp.src as usize]);
                let do_rev8 = (pp.arg as u8 & lv::PERM_REV8) != 0;
                let do_swap8 = (pp.arg as u8 & lv::PERM_SWAP8) != 0;
                if do_rev8 {
                    let out_r = if do_swap8 {
                        mf.new_vreg(true, nb as u8)
                    } else {
                        dst
                    };
                    self.emit_raw1(mf, 0x0E200800u32 | a::on(q, 1u32 << 30) | vsize(eb) << 22, out_r, src, m::AIF_FP);
                    src = out_r;
                }
                if do_swap8 {
                    self.emit_raw2(mf, 0x6E000000u32 | 8u32 << 11, dst, src, src, m::AIF_FP);
                }
            } else if pp.kind == lv::PK_ZIP {
                let w: u32 = if pp.arg == lv::PZIP_LO {
                    0x0E003800u32
                } else if pp.arg == lv::PZIP_HI {
                    0x0E007800u32
                } else if pp.arg == lv::PUZP_LO {
                    0x0E001800u32
                } else {
                    0x0E005800u32
                };
                let rx = self.val_reg(cr, cfg, mf, ops[pp.src as usize]);
                let ry = self.val_reg(cr, cfg, mf, ops[pp.src2 as usize]);
                self.emit_raw2(mf, w | a::on(q, 1u32 << 30) | vsize(eb) << 22, dst, rx, ry, m::AIF_FP);
            } else if pp.kind == lv::PK_TBL1 {
                let n = lanes(t.ty);
                let mut w: [u64; 2] = [0, 0];
                for m_i in 0..n {
                    let j = cr.b().pool[(t.c + 1 + m_i) as usize] % n;
                    for y in 0..eb {
                        let at = m_i * eb + y;
                        w[(at / 8) as usize] |= (j * eb + y) as u64 << (at % 8 * 8) as u64;
                    }
                }
                let ro = self.val_reg(cr, cfg, mf, ops[pp.src as usize]);
                let tbl = self.load_tbl_mask(cr, mf, w[0], w[1], q);
                self.emit_raw2(mf, 0x0E000000u32 | a::on(q, 1u32 << 30), dst, ro, tbl, m::AIF_FP);
            } else {
                self.lower_tbl_lanes(cr, cfg, mf, i, t, &ops);
            }
            return;
        }

        // 2. Byte-table swizzle (`SIMD_SWIZZLE_ZERO` / `SIMD_SWIZZLE2_ZERO` on i8x8 / i8x16).
        if sc == core::SIMD_SWIZZLE_ZERO && t.b == 2 && t.c == VNONE && lane_type(t.ty) == T_I8 && in_vreg(t.ty) {
            let nb = type_bytes(t.ty, 8);
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rv = self.val_reg(cr, cfg, mf, ops[0]);
            let rx = self.val_reg(cr, cfg, mf, ops[1]);
            self.emit_raw2(mf, 0x0E000000u32 | a::on(nb == 16, 1u32 << 30), dst, rv, rx, m::AIF_FP);
            return;
        }
        if sc == core::SIMD_SWIZZLE2_ZERO && t.b == 3 && t.c == VNONE && lane_type(t.ty) == T_I8 && in_vreg(t.ty) {
            let nb = type_bytes(t.ty, 8);
            let dst = self.ensure_vreg(mf, i, t.ty);
            let ra = self.val_reg(cr, cfg, mf, ops[0]);
            let rb = self.val_reg(cr, cfg, mf, ops[1]);
            let rx = self.val_reg(cr, cfg, mf, ops[2]);
            if nb == 8 {
                let pair = mf.new_vreg(true, 16);
                self.emit_raw_tied(mf, 0x6E180400u32, m::RAW_RN, pair, ra, rb, m::NO_REG, m::AIF_FP);
                self.emit_raw2(mf, 0x0E000000u32, dst, pair, rx, m::AIF_FP);
            } else {
                let r0 = mf.new_vreg(true, 16);
                self.emit_raw2(mf, 0x4E000000u32, r0, ra, rx, m::AIF_FP);
                let c16 = mf.new_vreg(true, 16);
                self.emit_fmovi(mf, c16, 0x1010101010101010u64, 0x1010101010101010u64, 16, true);
                let i1 = mf.new_vreg(true, 16);
                self.emit_raw2(mf, a::v3op(true, a::V3_SUB, 0, 0, 0, 0), i1, rx, c16, m::AIF_FP);
                self.emit_raw_tied(mf, 0x4E001000u32, m::RAW_RN | m::RAW_RM, dst, r0, rb, i1, m::AIF_FP);
            }
            return;
        }

        // 3. Scalar-count vector shift (`OP_SHL_SCALAR`, `OP_SHR_SCALAR`).
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            let lt = lane_type(tys[0]);
            let lb = type_bits(lt, 8);
            let nb = type_bytes(t.ty, 8);
            let eb = type_bytes(lt, 8);
            let q = nb == 16;
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rv = self.val_reg(cr, cfg, mf, ops[0]);
            let cnt = self.val_reg(cr, cfg, mf, ops[1]);
            let masked = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::logic_imm(true, 0, 0, 0, a::logical_imm(lb - 1, true)), masked, cnt, m::AIF_64);
            let sh_gp = if code == core::OP_SHR_SCALAR {
                let neg = mf.new_vreg(false, 8);
                self.emit_raw(
                    mf,
                    a::addsub_reg(true, 1, false, 0, a::ZR, 0, 0, 0),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    neg,
                    masked,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64,
                );
                neg
            } else {
                masked
            };
            let sh_v = mf.new_vreg(true, nb as u8);
            self.emit_raw1(mf, 0x0E000C00u32 | a::on(q, 1u32 << 30) | eb << 16, sh_v, sh_gp, m::AIF_FP);
            let u = code == core::OP_SHL_SCALAR || !sg;
            let w = a::on(u, 0x20000000) | 0x0E204400u32 | a::on(q, 1u32 << 30) | vsize(eb) << 22;
            self.emit_raw2(mf, w, dst, rv, sh_v, m::AIF_FP);
            return;
        }

        // 4. Masked load/store through pointer (`SIMD_LOAD_MASKED_PTR`, `SIMD_STORE_MASKED_PTR`).
        if (sc == core::SIMD_LOAD_MASKED_PTR || sc == core::SIMD_STORE_MASKED_PTR) && t.b == 3 && in_vreg(tys[2]) {
            let store = sc == core::SIMD_STORE_MASKED_PTR;
            if (ops[1] & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[ops[1] as usize] {
                self.lower_masked_pred(cr, cfg, mf, i, store, &ops, &tys);
                return;
            }
            let vt = tys[2];
            let lt = lane_type(vt);
            let eb = type_bytes(lt, 8);
            let n = lanes(vt);
            let nb = type_bytes(vt, 8);
            let mut mc: u64 = 0;
            let known = cr.const_of(ops[1], &mut mc);
            let full: u64 = if n >= 64 {
                ~0u64
            } else {
                (1u64 << n as u64) - 1
            };
            if known {
                mc &= full;
                if mc == 0 {
                    if !store {
                        let dst = self.ensure_vreg(mf, i, t.ty);
                        let rv = self.val_reg(cr, cfg, mf, ops[2]);
                        self.emit_copy(mf, dst, rv, true, nb as u8);
                    }
                    return;
                }
                if mc == full {
                    let p = self.val_reg(cr, cfg, mf, ops[0]);
                    if store {
                        let rv = self.val_reg(cr, cfg, mf, ops[2]);
                        self.emit_store(mf, rv, p, 0, nb as u8, true, 0);
                    } else {
                        let dst = self.ensure_vreg(mf, i, t.ty);
                        self.emit_load(mf, dst, p, 0, nb as u8, true, false, 0);
                    }
                    return;
                }
                let ones = mc.count_ones() as u32;
                let pb = ones * eb;
                if mc == (1u64 << ones as u64) - 1 && (pb == 4 || pb == 8 || pb == 12) {
                    let p = self.val_reg(cr, cfg, mf, ops[0]);
                    let rv = self.val_reg(cr, cfg, mf, ops[2]);
                    if store {
                        if pb == 4 {
                            self.emit_store(mf, rv, p, 0, 4, true, 0);
                        } else {
                            self.emit_store(mf, rv, p, 0, 8, true, 0);
                            if pb == 12 {
                                let x = mf.new_vreg(false, 4);
                                let im32: u32 = (2 << 1 | 1) << 2;
                                self.emit_raw1(mf, 0x0E003C00u32 | im32 << 16, x, rv, 0);
                                self.emit_store(mf, x, p, 8, 4, false, 0);
                            }
                        }
                    } else {
                        let dst = self.ensure_vreg(mf, i, t.ty);
                        if pb == 4 {
                            self.emit_raw_tied(
                                mf,
                                0x0D408000u32,
                                m::RAW_RN,
                                dst,
                                rv,
                                p,
                                m::NO_REG,
                                m::AIF_FP | m::AIF_VOLATILE,
                            );
                        } else if pb == 8 {
                            self.emit_raw_tied(
                                mf,
                                0x0D408400u32,
                                m::RAW_RN,
                                dst,
                                rv,
                                p,
                                m::NO_REG,
                                m::AIF_FP | m::AIF_VOLATILE,
                            );
                        } else {
                            let mid = mf.new_vreg(true, nb as u8);
                            self.emit_raw_tied(
                                mf,
                                0x0D408400u32,
                                m::RAW_RN,
                                mid,
                                rv,
                                p,
                                m::NO_REG,
                                m::AIF_FP | m::AIF_VOLATILE,
                            );
                            let x = mf.new_vreg(false, 4);
                            self.emit_load(mf, x, p, 8, 4, false, false, 0);
                            let im32: u32 = (2 << 1 | 1) << 2;
                            self.emit_raw_tied(
                                mf,
                                0x4E001C00u32 | im32 << 16,
                                m::RAW_RN,
                                dst,
                                mid,
                                x,
                                m::NO_REG,
                                m::AIF_FP,
                            );
                        }
                    }
                    return;
                }
            }
            let p = self.val_reg(cr, cfg, mf, ops[0]);
            let act = self.val_reg(cr, cfg, mf, ops[1]);
            let rv = self.val_reg(cr, cfg, mf, ops[2]);
            let sub: u8 = store as u8 | vsize(eb) as u8 << 2 | if nb == 16 {
                64u8
            } else {
                0u8
            };
            let mut ins = m::minit(m::AI_MASKED_MEM, nb as u8);
            ins.sub = sub;
            ins.base = p;
            ins.src1 = act;
            ins.src0 = rv;
            ins.fl = m::AIF_VOLATILE | m::AIF_FP;
            if !store {
                let dst = self.ensure_vreg(mf, i, t.ty);
                ins.dst = dst;
                ins.fl |= m::AIF_TIED;
            }
            self.push_ins(mf, ins);
            return;
        }

        // 5. Unchecked gather (`SIMD_GATHER_UNCHECKED`).
        if sc == core::SIMD_GATHER_UNCHECKED && t.b == 4 && in_vreg(t.ty) {
            let vt = tys[3];
            let lt = lane_type(vt);
            let eb = type_bytes(lt, 8);
            let ib = type_bytes(lane_type(tys[1]), 8);
            let nb = type_bytes(vt, 8);
            let n = lanes(vt);
            let dst = self.ensure_vreg(mf, i, t.ty);
            let p = self.val_reg(cr, cfg, mf, ops[0]);
            let ri = self.val_reg(cr, cfg, mf, ops[1]);
            let rf = self.val_reg(cr, cfg, mf, ops[3]);
            let mut mc: u64 = 0;
            let all = mask_of(n);
            let act = if cr.const_of(ops[2], &mut mc) && (mc & all) == all {
                m::NO_REG
            } else {
                self.val_reg(cr, cfg, mf, ops[2])
            };
            let sub: u8 = 2u8 | vsize(eb) as u8 << 2 | vsize(ib) as u8 << 4 | if nb == 16 {
                64u8
            } else {
                0u8
            };
            let mut ins = m::minit(m::AI_MASKED_MEM, nb as u8);
            ins.sub = sub;
            ins.dst = dst;
            ins.src0 = rf;
            ins.src1 = act;
            ins.src2 = ri;
            ins.base = p;
            ins.fl = m::AIF_VOLATILE | m::AIF_FP | m::AIF_TIED;
            self.push_ins(mf, ins);
            return;
        }

        // 6. Reductions (`SR_REDUCE`).
        if rule == core::SR_REDUCE && in_vreg(tys[0]) {
            self.lower_vop_reduce(cr, cfg, mf, i, t, sc, sg, ops[0], tys[0]);
            return;
        }

        // 7. Lane rules (`SR_MASK`, `SR_CHOOSE`, `SR_BITCAST`, `SR_HALF`, `SR_CONCAT`, `SR_MASKED`, `SR_VEC`).
        let (_, vt, lt, eb, n, nb) = gc::vlanes_meta(t, sc, &tys);
        let q = nb == 16;
        let fl = is_float(lt);

        if rule == core::SR_MASK && n >= 2 && in_vreg(vt) {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, ops[0]);
            let mv = mf.new_vreg(true, nb as u8);
            let sz = (lt == T_F64) as u32;
            if sc >= core::SIMD_CMP_EQ && sc <= core::SIMD_CMP_GE {
                let ry = self.val_reg(cr, cfg, mf, ops[1]);
                let (w, swap) = neon_cmp(simd_cond(sc, sg, fl), lt);
                let (pa, pb) = if swap {
                    (ry, rx)
                } else {
                    (rx, ry)
                };
                if sc == core::SIMD_CMP_NE {
                    let t0 = mf.new_vreg(true, nb as u8);
                    self.emit_raw2(mf, w | a::on(q, 1u32 << 30), t0, pa, pb, m::AIF_FP);
                    self.emit_raw1(mf, a::v2op(q, a::V2_NOT, 0, 0, 0), mv, t0, m::AIF_FP);
                } else {
                    self.emit_raw2(mf, w | a::on(q, 1u32 << 30), mv, pa, pb, m::AIF_FP);
                }
            } else if sc == core::SIMD_IS_NAN {
                let t0 = mf.new_vreg(true, nb as u8);
                self.emit_raw2(mf, a::v3op(q, 0x1C, sz, 0, 0, 0), t0, rx, rx, m::AIF_FP);
                self.emit_raw1(mf, a::v2op(q, a::V2_NOT, 0, 0, 0), mv, t0, m::AIF_FP);
            } else if sc == core::SIMD_IS_SIGN_NEG {
                self.emit_raw1(mf, 0x0E20A800u32 | a::on(q, 1u32 << 30) | vsize(eb) << 22, mv, rx, m::AIF_FP);
            } else {
                let inf = mf.new_vreg(true, nb as u8);
                let ib: u64 = if sz != 0 {
                    0x7FF0000000000000u64
                } else {
                    0x7F8000007F800000u64
                };
                self.emit_vwords(mf, inf, ib, ib, q);
                if sc == core::SIMD_IS_FINITE {
                    self.emit_raw2(mf, a::v3op(q, 0x3D, 2 | sz, 0, 0, 0), mv, inf, rx, m::AIF_FP);
                } else {
                    self.emit_raw2(mf, a::v3op(q, 0x3D, sz, 0, 0, 0), mv, rx, inf, m::AIF_FP);
                }
            }
            self.emit_mask_bits(mf, dst, mv, eb, nb);
            self.clean[i as usize] = true;
            return;
        }

        if rule == core::SR_CHOOSE && n >= 2 && in_vreg(vt) {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rm = self.val_reg(cr, cfg, mf, ops[0]);
            let rx = self.val_reg(cr, cfg, mf, ops[1]);
            let ry = self.val_reg(cr, cfg, mf, ops[2]);
            let mv = mf.new_vreg(true, nb as u8);
            if eb == 1 && q {
                let m0 = mf.new_vreg(true, 16);
                let w0 = mf.new_vreg(true, 16);
                let m1 = mf.new_vreg(true, 16);
                self.emit_raw1(mf, 0x4E020C00u32, m0, rm, m::AIF_FP);
                self.emit_raw2(mf, 0x4E001800u32, w0, m0, m0, m::AIF_FP);
                self.emit_raw2(mf, 0x4E005800u32, m1, m0, m0, m::AIF_FP);
                self.emit_raw2(mf, 0x4EC03800u32, mv, w0, m1, m::AIF_FP);
            } else {
                self.emit_raw1(mf, 0x0E000C00u32 | a::on(q, 1u32 << 30) | eb << 16, mv, rm, m::AIF_FP);
            }
            let bits_v = mf.new_vreg(true, nb as u8);
            self.emit_lane_bits(mf, bits_v, eb, q);
            let tst = mf.new_vreg(true, nb as u8);
            self.emit_raw2(mf, a::v3op(q, 0x11, vsize(eb), 0, 0, 0), tst, mv, bits_v, m::AIF_FP);
            self.emit_raw_tied(
                mf,
                a::v3op(q, a::V3_EOR, 1, 0, 0, 0),
                m::RAW_RN | m::RAW_RM,
                dst,
                tst,
                rx,
                ry,
                m::AIF_FP,
            );
            return;
        }

        if sc == core::SIMD_ABS_DIFF && in_vreg(t.ty) && in_vreg(vt) && (eb < 8 || q) {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, ops[0]);
            let ry = self.val_reg(cr, cfg, mf, ops[1]);
            if eb < 8 {
                self.emit_raw2(
                    mf,
                    a::on(!sg, 0x20000000) | 0x0E207400u32 | a::on(q, 1u32 << 30) | vsize(eb) << 22,
                    dst,
                    rx,
                    ry,
                    m::AIF_FP,
                );
            } else {
                let msk = mf.new_vreg(true, 16);
                let d1 = mf.new_vreg(true, 16);
                let d2 = mf.new_vreg(true, 16);
                self.emit_raw2(
                    mf,
                    a::v3op(
                        true,
                        if sg {
                            0x06u32
                        } else {
                            0x26u32
                        },
                        3,
                        0,
                        0,
                        0,
                    ),
                    msk,
                    rx,
                    ry,
                    m::AIF_FP,
                );
                self.emit_raw2(mf, a::v3op(true, a::V3_SUB, 3, 0, 0, 0), d1, rx, ry, m::AIF_FP);
                self.emit_raw1(mf, a::v2op(true, a::V2_NEG, 3, 0, 0), d2, d1, m::AIF_FP);
                self.emit_raw_tied(mf, 0x6E601C00u32, m::RAW_RN | m::RAW_RM, dst, msk, d1, d2, m::AIF_FP);
            }
            return;
        }

        if !fl && eb == 8 && q && in_vreg(t.ty) && (sc == core::SIMD_WRAP_MUL || sc == core::SIMD_MIN || sc == core::SIMD_MAX) {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, ops[0]);
            let ry = self.val_reg(cr, cfg, mf, ops[1]);
            if sc == core::SIMD_WRAP_MUL {
                self.lower_mul64_reg(mf, dst, rx, ry);
            } else {
                let msk = mf.new_vreg(true, 16);
                self.emit_raw2(
                    mf,
                    a::v3op(
                        true,
                        if sg {
                            0x06u32
                        } else {
                            0x26u32
                        },
                        3,
                        0,
                        0,
                        0,
                    ),
                    msk,
                    rx,
                    ry,
                    m::AIF_FP,
                );
                let pick_t = if sc == core::SIMD_MAX {
                    rx
                } else {
                    ry
                };
                let pick_f = if sc == core::SIMD_MAX {
                    ry
                } else {
                    rx
                };
                self.emit_raw_tied(mf, 0x6E601C00u32, m::RAW_RN | m::RAW_RM, dst, msk, pick_t, pick_f, m::AIF_FP);
            }
            return;
        }

        if (sc == core::SIMD_POPCNT || sc == core::SIMD_CLZ || sc == core::SIMD_BSWAP) && in_vreg(t.ty) && vt == t.ty && bits_in_reg(
            sc,
            eb,
        ) {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, ops[0]);
            if sc == core::SIMD_CLZ {
                self.emit_raw1(mf, a::v2op(q, a::V2_CLZ, vsize(eb), 0, 0), dst, rx, m::AIF_FP);
            } else if sc == core::SIMD_BSWAP {
                let opc = if eb == 2 {
                    a::V2_REV16
                } else if eb == 4 {
                    a::V2_REV32
                } else {
                    a::V2_REV64
                };
                self.emit_raw1(mf, a::v2op(q, opc, 0, 0, 0), dst, rx, m::AIF_FP);
            } else {
                let mut cur = mf.new_vreg(true, nb as u8);
                self.emit_raw1(mf, a::v2op(q, a::V2_CNT, 0, 0, 0), cur, rx, m::AIF_FP);
                let mut s: u32 = 0;
                while 1u32 << s < eb {
                    let nxt = if 1u32 << s + 1 >= eb {
                        dst
                    } else {
                        mf.new_vreg(true, nb as u8)
                    };
                    self.emit_raw1(mf, a::v2op(q, a::V2_UADDLP, s, 0, 0), nxt, cur, m::AIF_FP);
                    cur = nxt;
                    s += 1;
                }
                if eb == 1 {
                    self.emit_copy(mf, dst, cur, true, nb as u8);
                }
            }
            return;
        }

        if rule == core::SR_BITCAST && in_vreg(t.ty) && in_vreg(vt) && type_bytes(t.ty, 8) == nb {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, ops[0]);
            self.emit_copy(mf, dst, rx, true, nb as u8);
            return;
        }

        if rule == core::SR_HALF && nb == 16 && type_bytes(t.ty, 8) == 8 {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, ops[0]);
            if sc == core::SIMD_HIGH_HALF {
                self.emit_raw2(mf, 0x6E000000u32 | 8u32 << 11, dst, rx, rx, m::AIF_FP);
            } else {
                self.emit_copy(mf, dst, rx, true, 8);
            }
            return;
        }

        if rule == core::SR_CONCAT && nb == 8 && type_bytes(t.ty, 8) == 16 {
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rx = self.val_reg(cr, cfg, mf, ops[0]);
            let ry = self.val_reg(cr, cfg, mf, ops[1]);
            self.emit_raw2(mf, 0x4EC03800u32, dst, rx, ry, m::AIF_FP);
            return;
        }

        if rule == core::SR_MASKED && in_vreg(t.ty) && n <= 4 {
            // `SIMD_COMPRESS` / `SIMD_EXPAND` via deduplicated 16B LUT + `tbx`.
            let comp = sc == core::SIMD_COMPRESS;
            let rows = 1u32 << n;
            let mut ws: [u64; 32] = [0; 32];
            for r in 0..rows {
                let mut row: [u8; 16] = [0xFF; 16];
                let mut pos: u32 = 0;
                for k in 0..n {
                    if (r >> k & 1) != 0 {
                        let dst_l = if comp {
                            pos
                        } else {
                            k
                        };
                        let src_l = if comp {
                            k
                        } else {
                            pos
                        };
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
            let tk = cr.const_sym("__sc_ce.", ws[0..(2 * rows) as usize]);
            let sidx = mf.add_sym(NONE, tk, 0);
            let tbl_base = mf.new_vreg(false, 8);
            let mut sa = m::minit(m::AI_SYMADDR, 8);
            sa.dst = tbl_base;
            sa.sub = m::SYM_RODATA;
            sa.disp = sidx as i32;
            sa.fl = m::AIF_64;
            self.push_ins(mf, sa);
            let rm = self.val_reg(cr, cfg, mf, ops[0]);
            let idx_gp = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::logic_imm(true, 0, 0, 0, a::logical_imm(rows - 1, true)), idx_gp, rm, m::AIF_64);
            let idx_v = mf.new_vreg(true, 16);
            let mut ld = m::minit(m::AI_LOAD_IX, 16);
            ld.dst = idx_v;
            ld.base = tbl_base;
            ld.idx = idx_gp;
            ld.sub = m::IX_LSLS;
            ld.fl = m::AIF_FP;
            self.push_ins(mf, ld);
            let rv = self.val_reg(cr, cfg, mf, ops[1]);
            let rf = self.val_reg(cr, cfg, mf, ops[2]);
            let dst = self.ensure_vreg(mf, i, t.ty);
            self.emit_raw_tied(
                mf,
                0x0E001000u32 | a::on(q, 1u32 << 30),
                m::RAW_RN | m::RAW_RM,
                dst,
                rf,
                rv,
                idx_v,
                m::AIF_FP,
            );
            return;
        }

        // Standard NEON `SR_VEC` op (`neon_of_simd`) for in-vreg or wide memory vectors.
        let mut un = false;
        let mut fma = false;
        let w = if rule == core::SR_VEC && nb >= 8 {
            neon_of_simd(sc, lt, sg, (t.aux & VOP_NUM) != 0, &mut un, &mut fma)
        } else {
            NONE
        };
        if w != NONE {
            if in_vreg(t.ty) {
                let dst = self.ensure_vreg(mf, i, t.ty);
                let wq = w | a::on(q, 1u32 << 30);
                if fma {
                    if sc == core::SIMD_FMA && is_float(lt) {
                        let sp_v = if (ops[1] & (VPARAM | VFLAG)) == 0 && cr.b().insts[ops[1] as usize].op == O_SPLAT {
                            ops[1]
                        } else if (ops[0] & (VPARAM | VFLAG)) == 0 && cr.b().insts[ops[0] as usize].op == O_SPLAT {
                            ops[0]
                        } else {
                            VNONE
                        };
                        if sp_v != VNONE {
                            let other = if sp_v == ops[1] {
                                ops[0]
                            } else {
                                ops[1]
                            };
                            let sp = cr.b().insts[sp_v as usize];
                            let mut rm = m::NO_REG;
                            let mut k: u32 = 0;
                            if (sp.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[sp.a as usize].op == O_VEXTRACT && in_vreg(
                                cr.vt(cr.b().insts[sp.a as usize].a),
                            ) {
                                let ex = cr.b().insts[sp.a as usize];
                                rm = self.val_reg(cr, cfg, mf, ex.a);
                                k = ex.aux;
                            } else {
                                rm = self.val_reg(cr, cfg, mf, sp.a);
                            }
                            let rn = self.val_reg(cr, cfg, mf, other);
                            let ra = self.val_reg(cr, cfg, mf, ops[2]);
                            let dbl = lt == T_F64;
                            let (h, l) = if dbl {
                                (k, 0u32)
                            } else {
                                (k >> 1, k & 1)
                            };
                            let we = 0x0F801000u32 | a::on(q, 1u32 << 30) | a::on(dbl, 1u32 << 22) | l << 21 | h << 11;
                            self.emit_raw_tied(mf, we, m::RAW_RN | m::RAW_RM, dst, ra, rn, rm, m::AIF_FP);
                            return;
                        }
                    }
                    let rx = self.val_reg(cr, cfg, mf, ops[0]);
                    let ry = self.val_reg(cr, cfg, mf, ops[1]);
                    let ra = self.val_reg(cr, cfg, mf, ops[2]);
                    self.emit_raw_tied(mf, wq, m::RAW_RN | m::RAW_RM, dst, ra, rx, ry, m::AIF_FP);
                } else if un {
                    let rx = self.val_reg(cr, cfg, mf, ops[0]);
                    self.emit_raw1(mf, wq, dst, rx, m::AIF_FP);
                } else {
                    let rx = self.val_reg(cr, cfg, mf, ops[0]);
                    let ry = self.val_reg(cr, cfg, mf, ops[1]);
                    self.emit_raw2(mf, wq, dst, rx, ry, m::AIF_FP);
                }
                return;
            }
            let doff = self.ensure_slot(cr, i, t.ty);
            if fma {
                self.emit_neon_mem_chunks(cr, mf, w, doff, ops[0], ops[1], ops[2], nb);
            } else if un {
                self.emit_neon_mem_chunks(cr, mf, w, doff, ops[0], VNONE, VNONE, nb);
            } else {
                self.emit_neon_mem_chunks(cr, mf, w, doff, ops[0], ops[1], VNONE, nb);
            }
            return;
        }
    }

    fn lower_vop_reduce(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        c: u8,
        sg: bool,
        v: Value,
        vt: u8,
    ) {
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let n = nb / eb;
        let q = nb == 16;
        let rx = self.val_reg(cr, cfg, mf, v);
        let dst = self.ensure_vreg(mf, i, t.ty);

        if c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR {
            if (c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_AND) && lane_mask(cr.b(), v, lv::MASK_DEPTH) {
                if eb <= 4 && n > 2 {
                    let red_v = mf.new_vreg(true, 8);
                    let base: u32 = ast::pick(c == core::SIMD_REDUCE_OR, 0x2E30A800u32, 0x2E31A800u32);
                    self.emit_raw1(mf, base | a::on(q, 1u32 << 30) | vsize(eb) << 22, red_v, rx, m::AIF_FP);
                    self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dst, red_v, 0);
                    self.clean[i as usize] = true;
                    return;
                }
                if n == 2 && eb == 4 {
                    let red_v = mf.new_vreg(true, 8);
                    let base: u32 = ast::pick(c == core::SIMD_REDUCE_OR, 0x2EA0A400u32, 0x2EA0AC00u32);
                    self.emit_raw2(mf, base, red_v, rx, rx, m::AIF_FP);
                    self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dst, red_v, 0);
                    self.clean[i as usize] = true;
                    return;
                }
                if c == core::SIMD_REDUCE_OR && n == 2 && eb == 8 {
                    let red_v = mf.new_vreg(true, 16);
                    self.emit_raw2(mf, 0x6EA0A400u32, red_v, rx, rx, m::AIF_FP);
                    self.emit_raw1(mf, a::fmov_gv(true, false, 0, 0), dst, red_v, m::AIF_64);
                    return;
                }
                if c == core::SIMD_REDUCE_AND && n == 2 && eb == 8 {
                    let red_v = mf.new_vreg(true, 8);
                    let w32 = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, 0x6EB1A800u32, red_v, rx, m::AIF_FP);
                    self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), w32, red_v, 0);
                    self.emit_raw1(mf, a::sxt(true, 0, 0, 32), dst, w32, m::AIF_64);
                    return;
                }
            }
            let mut lo = rx;
            if q {
                let hi = mf.new_vreg(true, 16);
                let cmb = mf.new_vreg(true, 8);
                self.emit_raw2(mf, 0x6E000000u32 | 8u32 << 11, hi, rx, rx, m::AIF_FP);
                let vop: u32 = if c == core::SIMD_REDUCE_AND {
                    0x0E201C00u32
                } else if c == core::SIMD_REDUCE_OR {
                    0x0EA01C00u32
                } else {
                    0x2E201C00u32
                };
                self.emit_raw2(mf, vop, cmb, hi, rx, m::AIF_FP);
                lo = cmb;
            }
            let mut cur = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::fmov_gv(true, false, 0, 0), cur, lo, m::AIF_64);
            let opc: u32 = if c == core::SIMD_REDUCE_AND {
                0
            } else if c == core::SIMD_REDUCE_OR {
                1
            } else {
                2
            };
            let mut w: u32 = 32;
            while w >= eb * 8 {
                let nxt = if w / 2 < eb * 8 {
                    dst
                } else {
                    mf.new_vreg(false, 8)
                };
                self.emit_raw2(mf, a::logic_reg(true, opc, false, 0, 0, 0, 1, w), nxt, cur, cur, m::AIF_64);
                cur = nxt;
                w /= 2;
            }
            if eb == 8 {
                self.emit_copy(mf, dst, cur, false, 8);
            }
            return;
        }

        if is_float(lt) {
            if c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE {
                let mut cur = rx;
                if n == 4 {
                    let hi = mf.new_vreg(true, 16);
                    let cmb = mf.new_vreg(true, 8);
                    self.emit_raw2(mf, 0x6E000000u32 | 8u32 << 11, hi, rx, rx, m::AIF_FP);
                    if c == core::SIMD_REDUCE_ADD_TREE {
                        self.emit_raw2(mf, 0x0E20D400u32, cmb, rx, hi, m::AIF_FP);
                    } else {
                        self.emit_raw2(mf, a::v3op(false, a::V3_FMUL, 0, 0, 0, 0), cmb, rx, hi, m::AIF_FP);
                    }
                    cur = cmb;
                }
                if c == core::SIMD_REDUCE_ADD_TREE {
                    self.emit_raw1(mf, 0x7E30D800u32 | (eb == 8) as u32 << 22, dst, cur, m::AIF_FP);
                } else {
                    let hi = mf.new_vreg(true, 16);
                    self.emit_raw2(mf, 0x6E000000u32 | eb << 11, hi, cur, cur, m::AIF_FP);
                    self.emit_raw2(mf, a::fp2(eb == 8, a::FP_MUL, 0, 0, 0), dst, cur, hi, m::AIF_FP);
                }
                return;
            }
            let num = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM;
            let min = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MINIMUM;
            let mut src = rx;
            if num {
                let qv = mf.new_vreg(true, nb as u8);
                self.emit_raw2(mf, a::v3op(q, 0x1E, (eb == 8) as u32, 0, 0, 0), qv, rx, rx, m::AIF_FP);
                src = qv;
            }
            let base: u32 = if n == 4 {
                ast::pick(num, ast::pick(min, 0x6EB0C800u32, 0x6E30C800), ast::pick(min, 0x6EB0F800u32, 0x6E30F800))
            } else {
                ast::pick(num, ast::pick(min, 0x7EB0C800u32, 0x7E30C800), ast::pick(min, 0x7EB0F800u32, 0x7E30F800)) | (eb == 8) as u32 << 22
            };
            self.emit_raw1(mf, base, dst, src, m::AIF_FP);
            return;
        }

        if n == 2 && eb == 8 && c != core::SIMD_REDUCE_ADD {
            let l0 = mf.new_vreg(false, 8);
            let l1 = mf.new_vreg(false, 8);
            self.emit_raw1(mf, 0x4E083C00u32, l0, rx, m::AIF_64);
            self.emit_raw1(mf, 0x4E183C00u32, l1, rx, m::AIF_64);
            self.emit_raw(
                mf,
                a::addsub_reg(true, 1, true, a::ZR, 0, 0, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                l0,
                l1,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            let cc = if c == core::SIMD_REDUCE_MAX {
                ast::pick(sg, a::GT, a::HI)
            } else {
                ast::pick(sg, a::LT, a::LO)
            };
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, cc), dst, l0, l1, m::AIF_64 | m::AIF_RFLAGS);
            return;
        }
        let red_v = mf.new_vreg(true, 8);
        if n == 2 && eb == 8 {
            self.emit_raw1(mf, 0x5EF1B800u32, red_v, rx, m::AIF_FP);
        } else if n == 2 {
            let pw: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E20BC00u32
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E20A400u32
            } else {
                a::on(!sg, 0x20000000) | 0x0E20AC00u32
            };
            self.emit_raw2(mf, pw | vsize(eb) << 22, red_v, rx, rx, m::AIF_FP);
        } else {
            let base: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E31B800u32
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E30A800u32
            } else {
                a::on(!sg, 0x20000000) | 0x0E31A800u32
            };
            self.emit_raw1(mf, base | a::on(q, 1u32 << 30) | vsize(eb) << 22, red_v, rx, m::AIF_FP);
        }
        self.emit_raw1(
            mf,
            a::on(eb == 8, 0x40000000) | 0x0E003C00u32 | eb << 16,
            dst,
            red_v,
            if eb == 8 {
                m::AIF_64
            } else {
                0u16
            },
        );
        self.clean[i as usize] = true;
    }
}
