// The arm64 instruction encoder: one function per instruction form, each returning the 32-bit word.
// Registers are numbers: x0 to x30 (31 is sp or the zero register, as the form reads it) and v0 to v31.
// `sf` selects the 64-bit form. Every immediate is the caller's to range-check (`*_fits` helpers).

import ast::ast as ast;
import target::a64tab as t;

/// Relocation kinds (`codegen::obj::ORel.kind`).
pub(package) const R_BRANCH26: u8 = 1; // B or BL to a symbol
pub(package) const R_PAGE21: u8 = 2; // ADRP of a symbol's page
pub(package) const R_PAGEOFF12: u8 = 3; // the low 12 bits of its address in an ADD or a load or store
pub(package) const R_GOT_PAGE21: u8 = 4; // ADRP of the page of a symbol's address slot
pub(package) const R_GOT_PAGEOFF12: u8 = 5; // the LDR of that slot
pub(package) const R_TLV_PAGE21: u8 = 6; // ADRP of the page of a thread-local variable's descriptor
pub(package) const R_TLV_PAGEOFF12: u8 = 7; // the LDR of the descriptor's address
pub(package) const R_ABS64: u8 = 8; // a 64-bit address in data
pub(package) const R_TLSDESC_PAGE21: u8 = 9; // ADRP of the page of a thread-local variable's ELF descriptor
pub(package) const R_TLSDESC_LD64: u8 = 10; // the LDR of the descriptor's function
pub(package) const R_TLSDESC_ADD: u8 = 11; // the ADD of the descriptor's page offset
pub(package) const R_TLSDESC_CALL: u8 = 12; // the BLR of the descriptor's function

/// The zero register (or sp in the forms that read it).
pub(package) const ZR: u32 = 31;
pub(package) const SP: u32 = 31;
pub(package) const FP: u32 = 29;
pub(package) const LR: u32 = 30;
pub(package) const IP0: u32 = 16;
pub(package) const IP1: u32 = 17;

/// Condition codes.
pub(package) const EQ: u32 = 0;
pub(package) const NE: u32 = 1;
pub(package) const HS: u32 = 2;
pub(package) const LO: u32 = 3;
pub(package) const MI: u32 = 4;
pub(package) const PL: u32 = 5;
pub(package) const VS: u32 = 6;
pub(package) const VC: u32 = 7;
pub(package) const HI: u32 = 8;
pub(package) const LS: u32 = 9;
pub(package) const GE: u32 = 10;
pub(package) const LT: u32 = 11;
pub(package) const GT: u32 = 12;
pub(package) const LE: u32 = 13;
pub(package) const AL: u32 = 14;

/// `ccmp` (`neg`: `ccmn`) of `rn` with register `rm` (`imm`: the immediate `rm`, below 32) when `cond`
/// holds, else the flags `nzcv`.
pub(package) const fn ccmp(sf: bool, neg: bool, imm: bool, rn: u32, rm: u32, nzcv: u32, cond: u32) u32 {
    return sfb(sf) | on(!neg, 0x40000000) | 0x3A400000 | rm << 16 | cond << 12 | on(imm, 0x800) | rn << 5 | nzcv;
}

/// CCMN (immediate): adds 5-bit unsigned `imm` to `rn` when `cond` holds, else sets `nzcv`.
pub(package) const fn ccmn_imm(sf: bool, rn: u32, imm: u32, nzcv: u32, cond: u32) u32 {
    return ccmp(sf, true, true, rn, imm, nzcv, cond);
}

/// The flags (N, Z, C, V as bits 3 to 0) that satisfy condition `c`.
pub(package) const fn nzcv_for(c: u32) u32 {
    return if c == EQ || c == LE {
        4u32
    } else if c == HS || c == HI {
        2u32
    } else if c == MI || c == LT {
        8u32
    } else if c == VS {
        1u32
    } else {
        0u32
    };
}

/// The condition that holds when `c` does not.
pub(package) const fn invert(c: u32) u32 {
    return c ^ 1;
}

const fn sfb(sf: bool) u32 {
    return on(sf, 0x80000000);
}

// `v` when `c`, else 0.
pub(package) const fn on(c: bool, v: u32) u32 {
    return ast::pick(c, v, 0);
}

// ---- Data processing, immediate ----

/// ADD, ADDS, SUB, SUBS (immediate): `op` 0 add, 1 sub; `s` sets the flags; `imm` 12 bits, shifted
/// left by 12 when `sh`.
pub(package) const fn addsub_imm(sf: bool, op: u32, s: bool, rd: u32, rn: u32, imm: u32, sh: bool) u32 {
    return sfb(sf) | op << 30 | on(s, 1u32 << 29) | 0x11000000 | on(sh, 1u32 << 22) | (imm & 0xFFF) << 10 | rn << 5 | rd;
}

pub(package) const fn add_imm(sf: bool, rd: u32, rn: u32, imm: u32) u32 {
    return addsub_imm(sf, 0, false, rd, rn, imm, false);
}

pub(package) const fn sub_imm(sf: bool, rd: u32, rn: u32, imm: u32) u32 {
    return addsub_imm(sf, 1, false, rd, rn, imm, false);
}

/// CMP (immediate).
pub(package) const fn cmp_imm(sf: bool, rn: u32, imm: u32) u32 {
    return addsub_imm(sf, 1, true, ZR, rn, imm, false);
}

/// CMN (immediate).
pub(package) const fn cmn_imm(sf: bool, rn: u32, imm: u32) u32 {
    return addsub_imm(sf, 0, true, ZR, rn, imm, false);
}

/// Logical (immediate): `opc` 0 AND, 1 ORR, 2 EOR, 3 ANDS; `nrs` the N:immr:imms field `logical_imm`
/// encodes.
pub(package) const fn logic_imm(sf: bool, opc: u32, rd: u32, rn: u32, nrs: u32) u32 {
    return sfb(sf) | opc << 29 | 0x12000000 | nrs << 10 | rn << 5 | rd;
}

/// MOVN, MOVZ, MOVK: `opc` 0, 2, 3; `hw` the 16-bit chunk the immediate lands in.
pub(package) const fn movw(sf: bool, opc: u32, rd: u32, imm16: u32, hw: u32) u32 {
    return sfb(sf) | opc << 29 | 0x12800000 | hw << 21 | (imm16 & 0xFFFF) << 5 | rd;
}

/// SBFM, BFM, UBFM: `opc` 0, 1, 2.
pub(package) const fn bitfield(sf: bool, opc: u32, rd: u32, rn: u32, immr: u32, imms: u32) u32 {
    let n = ast::pick(sf, 0x00400000u32, 0u32);
    return sfb(sf) | opc << 29 | 0x13000000 | n | immr << 16 | imms << 10 | rn << 5 | rd;
}

/// LSL (immediate) by `s`, below the width.
pub(package) const fn lsl_imm(sf: bool, rd: u32, rn: u32, s: u32) u32 {
    let w: u32 = ast::pick(sf, 64u32, 32u32);
    return bitfield(sf, 2, rd, rn, (w - s) % w, w - 1 - s);
}

/// EXTR: `rd` = the bits `lsb` up of the pair `rn:rm` (`rn << (w - lsb) | rm >> lsb`); ROR by `lsb` when
/// `rn` is `rm`.
pub(package) const fn extr(sf: bool, rd: u32, rn: u32, rm: u32, lsb: u32) u32 {
    return sfb(sf) | 0x13800000 | on(sf, 0x00400000) | rm << 16 | lsb << 10 | rn << 5 | rd;
}

/// LSR (immediate).
pub(package) const fn lsr_imm(sf: bool, rd: u32, rn: u32, s: u32) u32 {
    return bitfield(sf, 2, rd, rn, s, ast::pick(sf, 63u32, 31u32));
}

/// ASR (immediate).
pub(package) const fn asr_imm(sf: bool, rd: u32, rn: u32, s: u32) u32 {
    return bitfield(sf, 0, rd, rn, s, ast::pick(sf, 63u32, 31u32));
}

/// Sign-extend the low `bits` (8, 16, 32) of `rn` into `rd`.
pub(package) const fn sxt(sf: bool, rd: u32, rn: u32, bits: u32) u32 {
    return bitfield(sf, 0, rd, rn, 0, bits - 1);
}

/// Zero-extend the low `bits` (8, 16) of `rn` into `rd` (the 32-bit form clears the upper half).
pub(package) const fn uxt(rd: u32, rn: u32, bits: u32) u32 {
    return bitfield(false, 2, rd, rn, 0, bits - 1);
}

/// ADR (`page` false) or ADRP: the 21-bit signed offset in bytes or pages.
pub(package) const fn adr(page: bool, rd: u32, imm21: i32) u32 {
    let u = imm21 as u32;
    let op = ast::pick(page, 0x90000000u32, 0x10000000u32);
    return op | (u & 3) << 29 | (u >> 2 & 0x7FFFF) << 5 | rd;
}

// ---- Data processing, register ----

/// Logical (shifted register): `opc` 0 AND, 1 ORR, 2 EOR, 3 ANDS; `n` inverts `rm` (BIC, ORN, EON,
/// BICS); `shift` 0 LSL, 1 LSR, 2 ASR, 3 ROR.
pub(package) const fn logic_reg(sf: bool, opc: u32, n: bool, rd: u32, rn: u32, rm: u32, shift: u32, amt: u32) u32 {
    let nb = ast::pick(n, 0x00200000u32, 0u32);
    return sfb(sf) | opc << 29 | 0x0A000000 | shift << 22 | nb | rm << 16 | amt << 10 | rn << 5 | rd;
}

/// MOV (register): ORR from the zero register.
pub(package) const fn mov_reg(sf: bool, rd: u32, rm: u32) u32 {
    return logic_reg(sf, 1, false, rd, ZR, rm, 0, 0);
}

/// MOV to or from sp: ADD (immediate) of 0.
pub(package) const fn mov_sp(rd: u32, rn: u32) u32 {
    return add_imm(true, rd, rn, 0);
}

/// ADD, ADDS, SUB, SUBS (shifted register); register 31 is the zero register.
pub(package) const fn addsub_reg(sf: bool, op: u32, s: bool, rd: u32, rn: u32, rm: u32, shift: u32, amt: u32) u32 {
    return sfb(sf) | op << 30 | on(s, 1u32 << 29) | 0x0B000000 | shift << 22 | rm << 16 | amt << 10 | rn << 5 | rd;
}

/// ADD, ADDS, SUB, SUBS (extended register): `rn` may be sp; `opt` the extension of `rm` (0 UXTB to
/// 3 UXTX, 4 SXTB to 7 SXTX), shifted left by `amt` (0 to 4).
pub(package) const fn addsub_ext(sf: bool, op: u32, s: bool, rd: u32, rn: u32, rm: u32, opt: u32, amt: u32) u32 {
    return sfb(sf) | op << 30 | on(s, 1u32 << 29) | 0x0B200000 | rm << 16 | opt << 13 | amt << 10 | rn << 5 | rd;
}

/// ADC, ADCS, SBC, SBCS: `op` 0 add, 1 subtract.
pub(package) const fn adc(sf: bool, op: u32, s: bool, rd: u32, rn: u32, rm: u32) u32 {
    return sfb(sf) | op << 30 | on(s, 1u32 << 29) | 0x1A000000 | rm << 16 | rn << 5 | rd;
}

/// CSEL (`op` 0, `o2` 0), CSINC (0, 1), CSINV (1, 0), CSNEG (1, 1): `rd` = cond ? rn : f(rm).
pub(package) const fn csel(sf: bool, op: u32, o2: u32, rd: u32, rn: u32, rm: u32, cond: u32) u32 {
    return sfb(sf) | op << 30 | 0x1A800000 | rm << 16 | cond << 12 | o2 << 10 | rn << 5 | rd;
}

/// CSET: 1 when `cond` holds, else 0.
pub(package) const fn cset(sf: bool, rd: u32, cond: u32) u32 {
    return csel(sf, 0, 1, rd, ZR, ZR, invert(cond));
}

/// Two-source operations: `opc` 2 UDIV, 3 SDIV, 8 LSLV, 9 LSRV, 10 ASRV, 11 RORV, and FEAT_CSSC's 24
/// SMAX, 25 UMAX, 26 SMIN, 27 UMIN.
pub(package) const fn dp2(sf: bool, opc: u32, rd: u32, rn: u32, rm: u32) u32 {
    return sfb(sf) | 0x1AC00000 | rm << 16 | opc << 10 | rn << 5 | rd;
}

pub(package) const DP2_UDIV: u32 = 2;
pub(package) const DP2_SDIV: u32 = 3;
pub(package) const DP2_LSLV: u32 = 8;
pub(package) const DP2_LSRV: u32 = 9;
pub(package) const DP2_ASRV: u32 = 10;
pub(package) const DP2_RORV: u32 = 11;
pub(package) const DP2_SMAX: u32 = 24;
pub(package) const DP2_UMAX: u32 = 25;
pub(package) const DP2_SMIN: u32 = 26;
pub(package) const DP2_UMIN: u32 = 27;

/// FEAT_CSSC's minimum or maximum of a register and an 8-bit immediate: `opc` 0 SMAX, 1 UMAX, 2 SMIN,
/// 3 UMIN; `imm` signed for SMAX and SMIN, unsigned for the others (`minmax_imm_fits`).
pub(package) const fn minmax_imm(sf: bool, opc: u32, rd: u32, rn: u32, imm: i64) u32 {
    return sfb(sf) | 0x11C00000 | opc << 18 | (imm as u32 & 0xFF) << 10 | rn << 5 | rd;
}

/// Whether `imm` fits the immediate of `minmax_imm`'s `opc`.
pub(package) const fn minmax_imm_fits(opc: u32, imm: i64) bool {
    return if (opc & 1) == 0 {
        imm >= -128 && imm <= 127
    } else {
        imm >= 0 && imm <= 255
    };
}

/// One-source operations: `opc` 0 RBIT, 1 REV16, 2 REV (32) or REV32 (64), 3 REV (64), 4 CLZ, 5 CLS,
/// and FEAT_CSSC's 6 CTZ, 7 CNT, 8 ABS.
pub(package) const fn dp1(sf: bool, opc: u32, rd: u32, rn: u32) u32 {
    return sfb(sf) | 0x5AC00000 | opc << 10 | rn << 5 | rd;
}

pub(package) const DP1_RBIT: u32 = 0;
pub(package) const DP1_REV16: u32 = 1;
pub(package) const DP1_REV32: u32 = 2;
pub(package) const DP1_REV64: u32 = 3;
pub(package) const DP1_CLZ: u32 = 4;
pub(package) const DP1_CTZ: u32 = 6;
pub(package) const DP1_CNT: u32 = 7;
pub(package) const DP1_ABS: u32 = 8;

/// MADD (`sub` false) or MSUB: `rd` = ra +- rn * rm.
pub(package) const fn madd(sf: bool, sub: bool, rd: u32, rn: u32, rm: u32, ra: u32) u32 {
    let o = ast::pick(sub, 0x8000u32, 0u32);
    return sfb(sf) | 0x1B000000 | rm << 16 | o | ra << 10 | rn << 5 | rd;
}

pub(package) const fn mul(sf: bool, rd: u32, rn: u32, rm: u32) u32 {
    return madd(sf, false, rd, rn, rm, ZR);
}

/// SMADDL (`signed`) or UMADDL: `rd` = ra + the 64-bit product of two 32-bit registers.
pub(package) const fn maddl(signed: bool, rd: u32, rn: u32, rm: u32, ra: u32) u32 {
    let b = ast::pick(signed, 0x9B200000u32, 0x9BA00000u32);
    return b | rm << 16 | ra << 10 | rn << 5 | rd;
}

/// SMULL (`signed`) or UMULL: the 64-bit product of two 32-bit registers.
pub(package) const fn mull(signed: bool, rd: u32, rn: u32, rm: u32) u32 {
    return maddl(signed, rd, rn, rm, ZR);
}

/// SMULH (`signed`) or UMULH: the high 64 bits of the 128-bit product.
pub(package) const fn mulh(signed: bool, rd: u32, rn: u32, rm: u32) u32 {
    let b = ast::pick(signed, 0x9B400000u32, 0x9BC00000u32);
    return b | rm << 16 | ZR << 10 | rn << 5 | rd;
}

// ---- Loads and stores ----

// Memory access kinds: the size (0 byte to 3 doubleword, 4 quadword of a v register), the register
// file and the extension of a load.
pub(package) const M_B: u32 = 0; // LDRB / STRB
pub(package) const M_H: u32 = 1;
pub(package) const M_W: u32 = 2;
pub(package) const M_X: u32 = 3;
pub(package) const M_SB: u32 = 4; // LDRSB into x
pub(package) const M_SH: u32 = 5;
pub(package) const M_SW: u32 = 6;
pub(package) const M_VB: u32 = 7; // v register, byte
pub(package) const M_VH: u32 = 8;
pub(package) const M_VS: u32 = 9;
pub(package) const M_VD: u32 = 10;
pub(package) const M_VQ: u32 = 11;

/// `mov vd, vn` of a whole vector register (`orr vd, vn, vn`): its 16 bytes (`q`), else its low 8.
pub(package) const fn vmov(q: bool, d: u32, n: u32) u32 {
    return 0x0EA01C00 | on(q, 1u32 << 30) | n << 16 | n << 5 | d;
}

/// The log2 of the bytes access `m` moves.
pub(package) const fn msize(m: u32) u32 {
    if m <= M_X {
        return m;
    }
    if m <= M_SW {
        return m - M_SB;
    }
    return m - M_VB;
}

// The opcode bits of access `m` (`load`), with size, V and opc, for the unscaled form.
const fn mbits(m: u32, load: bool) u32 {
    let ld = ast::pick(load, 1u32, 0u32);
    if m <= M_X {
        return m << 30 | 0x38000000 | ld << 22;
    }
    if m <= M_SW {
        // opc 10: sign-extend into a 64-bit register.
        return m - M_SB << 30 | 0x38000000 | 2u32 << 22;
    }
    if m == M_VQ {
        return 0x3C000000 | (2u32 | ld) << 22;
    }
    return m - M_VB << 30 | 0x3C000000 | ld << 22;
}

/// LDR/STR (unsigned immediate): `off` in bytes, a multiple of the size below 4096 times it.
pub(package) const fn ldst_uimm(m: u32, load: bool, rt: u32, rn: u32, off: u32) u32 {
    return mbits(m, load) | 0x01000000 | off >> msize(m) << 10 | rn << 5 | rt;
}

/// LDUR/STUR: `off` in -256 to 255.
pub(package) const fn ldst_unscaled(m: u32, load: bool, rt: u32, rn: u32, off: i32) u32 {
    return mbits(m, load) | (off as u32 & 0x1FF) << 12 | rn << 5 | rt;
}

/// LDR/STR (immediate, post-index): the access at rn, then rn += `off` (-256 to 255).
pub(package) const fn ldst_post(m: u32, load: bool, rt: u32, rn: u32, off: i32) u32 {
    return ldst_unscaled(m, load, rt, rn, off) | 0x400;
}

/// LDR/STR (immediate, pre-index): rn += `off` (-256 to 255), then the access at rn.
pub(package) const fn ldst_pre(m: u32, load: bool, rt: u32, rn: u32, off: i32) u32 {
    return ldst_unscaled(m, load, rt, rn, off) | 0xC00;
}

/// LDR/STR (register): the address is rn + rm (64-bit), shifted by the size when `scaled`.
pub(package) const fn ldst_reg(m: u32, load: bool, rt: u32, rn: u32, rm: u32, scaled: bool) u32 {
    let s = ast::pick(scaled, 0x1000u32, 0u32);
    return mbits(m, load) | 0x00200800 | rm << 16 | 3u32 << 13 | s | rn << 5 | rt;
}

/// `ldst_reg` with index register `rm` extended by `opt`: 2 its low 32 bits zero-extended (`uxtw`), 6
/// sign-extended (`sxtw`), 3 as it is (`lsl`).
pub(package) const fn ldst_ext(m: u32, load: bool, rt: u32, rn: u32, rm: u32, scaled: bool, opt: u32) u32 {
    return ldst_reg(m, load, rt, rn, rm, scaled) & ~(7u32 << 13) | opt << 13;
}

/// Whether byte offset `off` fits access `m`'s unsigned scaled immediate.
pub(package) const fn uimm_fits(m: u32, off: i64) bool {
    let s = msize(m);
    return off >= 0 && (off & (1i64 << s as i64) - 1) == 0 && off >> s as i64 < 4096;
}

/// LDP/STP: `m` M_W, M_X, M_VS, M_VD or M_VQ; `mode` 1 post-index, 2 signed offset, 3 pre-index; `off` in
/// bytes, a multiple of the size within 7 signed bits of it.
pub(package) const fn ldstp(m: u32, load: bool, mode: u32, rt: u32, rt2: u32, rn: u32, off: i32) u32 {
    let ld = ast::pick(load, 0x00400000u32, 0u32);
    let base = if m == M_W {
        0x28000000u32
    } else if m == M_X {
        0xA8000000u32
    } else if m == M_VS {
        0x2C000000u32
    } else if m == M_VD {
        0x6C000000u32
    } else {
        0xAC000000u32
    };
    let imm = (off >> msize(m) as i32) as u32 & 0x7F;
    return base | mode << 23 | ld | imm << 15 | rt2 << 10 | rn << 5 | rt;
}

// ---- Branches ----

pub(package) const fn b(off: i32) u32 {
    return 0x14000000 | (off >> 2) as u32 & 0x3FFFFFF;
}

pub(package) const fn bl(off: i32) u32 {
    return 0x94000000 | (off >> 2) as u32 & 0x3FFFFFF;
}

pub(package) const fn bcond(cond: u32, off: i32) u32 {
    return 0x54000000 | ((off >> 2) as u32 & 0x7FFFF) << 5 | cond;
}

/// CBZ (`nz` false) or CBNZ.
pub(package) const fn cbz(sf: bool, nz: bool, rt: u32, off: i32) u32 {
    let o = ast::pick(nz, 0x35000000u32, 0x34000000u32);
    return sfb(sf) | o | ((off >> 2) as u32 & 0x7FFFF) << 5 | rt;
}

/// TBZ (`nz` false) or TBNZ on bit `bit`.
pub(package) const fn tbz(nz: bool, rt: u32, bit: u32, off: i32) u32 {
    let o = ast::pick(nz, 0x37000000u32, 0x36000000u32);
    return bit >> 5 << 31 | o | (bit & 31) << 19 | ((off >> 2) as u32 & 0x3FFF) << 5 | rt;
}

pub(package) const fn blr(rn: u32) u32 {
    return 0xD63F0000 | rn << 5;
}

/// ISB SY: the spin hint (`yield` is a no-op on Apple cores).
pub(package) const ISB: u32 = 0xD5033FDF;

/// MRS of CNTVCT_EL0, the virtual counter, into `rt`.
pub(package) const fn mrs_cntvct(rt: u32) u32 {
    return 0xD53BE040 | rt;
}

/// MRS of FPCR, the floating-point control register, into `rt`.
pub(package) const fn mrs_fpcr(rt: u32) u32 {
    return 0xD53B4400 | rt;
}

/// RDSVL `rd`, #1: the streaming vector length in bytes (SME).
pub(package) const fn rdsvl1(rd: u32) u32 {
    return 0x04BF5820 | rd;
}

/// MRS of TPIDR_EL0, the thread pointer, into `rt`.
pub(package) const fn mrs_tp(rt: u32) u32 {
    return 0xD53BD040 | rt;
}

/// MRS of TPIDRRO_EL0, the EL0 read-only thread pointer, into `rt`.
pub(package) const fn mrs_tpidrro(rt: u32) u32 {
    return 0xD53BD060 | rt;
}

/// PRFM `prfop`, [rn, #imm12*8]: software prefetch (`prfop`: 0=pldl1keep, 1=pldl1strm, 2=pldl2keep,
/// 4=pldl3keep, 16=pstl1keep, 17=pstl1strm).
pub(package) const fn prfm(prfop: u32, rn: u32, imm12: u32) u32 {
    return 0xF9800000 | (imm12 & 0xFFF) << 10 | (rn & 31) << 5 | prfop & 31;
}

pub(package) const RET: u32 = 0xD65F03C0;
pub(package) const NOP: u32 = 0xD503201F;
pub(package) const DMB_ISH: u32 = 0xD5033BBF;
pub(package) const DMB_ISHST: u32 = 0xD5033ABF;

pub(package) const fn brk(imm: u32) u32 {
    return 0xD4200000 | (imm & 0xFFFF) << 5;
}

/// Patch the displacement of branch `w` (B, BL, B.cond, CBZ, CBNZ, TBZ, TBNZ) to `off` bytes.
pub(package) const fn repatch(w: u32, off: i32) u32 {
    if (w & 0x7C000000) == 0x14000000 {
        return w & 0xFC000000 | (off >> 2) as u32 & 0x3FFFFFF;
    }
    if (w & 0x7E000000) == 0x36000000 {
        return w & 0xFFF8001F | ((off >> 2) as u32 & 0x3FFF) << 5;
    }
    return w & 0xFF00001F | ((off >> 2) as u32 & 0x7FFFF) << 5;
}

/// Whether a branch of `w`'s kind reaches `off` bytes.
pub(package) const fn reaches(w: u32, off: i64) bool {
    if (w & 0x7C000000) == 0x14000000 {
        return off >= -(1i64 << 27) && off < 1i64 << 27;
    }
    if (w & 0x7E000000) == 0x36000000 {
        return off >= -(1i64 << 15) && off < 1i64 << 15;
    }
    return off >= -(1i64 << 20) && off < 1i64 << 20;
}

// ---- Floating point and vector ----

// `d` selects double precision.
const fn ftype(d: bool) u32 {
    return ast::pick(d, 0x00400000u32, 0u32);
}

/// FMOV (register).
pub(package) const fn fmov(d: bool, rd: u32, rn: u32) u32 {
    return 0x1E204000 | ftype(d) | rn << 5 | rd;
}

/// FMOV between an x or w register and a v register: `to_v` moves into the v register.
pub(package) const fn fmov_gv(d: bool, to_v: bool, rd: u32, rn: u32) u32 {
    let base = ast::pick(d, 0x9E660000u32, 0x1E260000u32);
    let t = ast::pick(to_v, 0x10000u32, 0u32);
    return base | t | rn << 5 | rd;
}

/// Two-operand float arithmetic: `opc` 0 FMUL, 1 FDIV, 2 FADD, 3 FSUB, 4 FMAX, 5 FMIN, 6 FMAXNM,
/// 7 FMINNM.
pub(package) const fn fp2(d: bool, opc: u32, rd: u32, rn: u32, rm: u32) u32 {
    return 0x1E200800 | ftype(d) | rm << 16 | opc << 12 | rn << 5 | rd;
}

/// `fp2` on binary16 values (FEAT_FP16): FMUL, FDIV, FADD or FSUB of H registers.
pub(package) const fn fp2_h(opc: u32, rd: u32, rn: u32, rm: u32) u32 {
    return 0x1EE00800 | rm << 16 | opc << 12 | rn << 5 | rd;
}

pub(package) const FP_MUL: u32 = 0;
pub(package) const FP_DIV: u32 = 1;
pub(package) const FP_ADD: u32 = 2;
pub(package) const FP_SUB: u32 = 3;
pub(package) const FP_MAX: u32 = 4;
pub(package) const FP_MIN: u32 = 5;
pub(package) const FP_MAXNM: u32 = 6;
pub(package) const FP_MINNM: u32 = 7;

/// One-operand float operations: `opc` 1 FABS, 2 FNEG, 3 FSQRT, 8 FRINTN, 9 FRINTP, 10 FRINTM,
/// 11 FRINTZ, 12 FRINTA, 14 FRINTX, 15 FRINTI.
pub(package) const fn fp1(d: bool, opc: u32, rd: u32, rn: u32) u32 {
    return 0x1E204000 | ftype(d) | opc << 15 | rn << 5 | rd;
}

pub(package) const FP_ABS: u32 = 1;
pub(package) const FP_NEG: u32 = 2;
pub(package) const FP_SQRT: u32 = 3;
pub(package) const FP_RINTN: u32 = 8;
pub(package) const FP_RINTP: u32 = 9;
pub(package) const FP_RINTM: u32 = 10;
pub(package) const FP_RINTZ: u32 = 11;
pub(package) const FP_RINTA: u32 = 12;

/// FCVT between binary16 and single: half to single (`to_s`), or single to half (rounding to nearest even).
pub(package) const fn fcvt_h(to_s: bool, rd: u32, rn: u32) u32 {
    return if to_s {
        0x1EE24000 | rn << 5 | rd
    } else {
        0x1E23C000 | rn << 5 | rd
    };
}

/// FCVT: single to double (`to_d`) or double to single.
pub(package) const fn fcvt(to_d: bool, rd: u32, rn: u32) u32 {
    return if to_d {
        0x1E22C000 | rn << 5 | rd
    } else {
        0x1E624000 | rn << 5 | rd
    };
}

/// FCMP `rn`, `rm`.
pub(package) const fn fcmp(d: bool, rn: u32, rm: u32) u32 {
    return 0x1E202000 | ftype(d) | rm << 16 | rn << 5;
}

/// FCMP of `rn` with 0.0.
pub(package) const fn fcmp_zero(d: bool, rn: u32) u32 {
    return 0x1E202008 | ftype(d) | rn << 5;
}

/// FCSEL: `rd` = cond ? rn : rm.
pub(package) const fn fcsel(d: bool, rd: u32, rn: u32, rm: u32, cond: u32) u32 {
    return 0x1E200C00 | ftype(d) | rm << 16 | cond << 12 | rn << 5 | rd;
}

/// FMADD (`sub` false) or FMSUB: `rd` = ra +- rn * rm.
pub(package) const fn fmadd(d: bool, sub: bool, rd: u32, rn: u32, rm: u32, ra: u32) u32 {
    let o = ast::pick(sub, 0x8000u32, 0u32);
    return 0x1F000000 | ftype(d) | rm << 16 | o | ra << 10 | rn << 5 | rd;
}

/// SCVTF (`signed`) or UCVTF: integer register `rn` (64-bit when `sf`) to float `rd`.
pub(package) const fn cvtf(sf: bool, d: bool, signed: bool, rd: u32, rn: u32) u32 {
    let o = ast::pick(signed, 0x1E220000u32, 0x1E230000u32);
    return sfb(sf) | o | ftype(d) | rn << 5 | rd;
}

/// FCVTZS (`signed`) or FCVTZU: float `rn` to integer `rd` (64-bit when `sf`), toward zero, saturating,
/// NaN to 0.
pub(package) const fn fcvtz(sf: bool, d: bool, signed: bool, rd: u32, rn: u32) u32 {
    let o = ast::pick(signed, 0x1E380000u32, 0x1E390000u32);
    return sfb(sf) | o | ftype(d) | rn << 5 | rd;
}

/// Advanced SIMD three-same: lanes of `size` (0 bytes .. 3 doublewords; a float operation's `size` holds
/// its own bits), 16 bytes when `q`, else 8.
pub(package) const fn v3(q: bool, u: bool, size: u32, opcode: u32, rd: u32, rn: u32, rm: u32) u32 {
    return 0x0E200400 | on(q, 1u32 << 30) | on(u, 1u32 << 29) | size << 22 | rm << 16 | opcode << 11 | rn << 5 | rd;
}

/// Three-same operations as (U << 5 | opcode); the size field picks the lanes, or for AND/BIC/ORR/EOR the
/// operation (`V3_AND` with size 0, BIC 1, ORR 2; `V3_EOR` with size 0).
pub(package) const V3_ADD: u32 = 0x10;
pub(package) const V3_SUB: u32 = 0x30;
pub(package) const V3_MUL: u32 = 0x13;
pub(package) const V3_SMAX: u32 = 0x0C;
pub(package) const V3_UMAX: u32 = 0x2C;
pub(package) const V3_SMIN: u32 = 0x0D;
pub(package) const V3_UMIN: u32 = 0x2D;
pub(package) const V3_AND: u32 = 0x03;
pub(package) const V3_EOR: u32 = 0x23;
/// Float three-same (size bit 1 adds to the opcode below where marked; bit 0 is the double flag).
pub(package) const V3_FADD: u32 = 0x1A; // size 0|sz
pub(package) const V3_FSUB: u32 = 0x1A; // size 2|sz
pub(package) const V3_FMUL: u32 = 0x3B; // size 0|sz
pub(package) const V3_FDIV: u32 = 0x3F; // size 0|sz
pub(package) const V3_FMLA: u32 = 0x19; // size 0|sz
pub(package) const V3_FMAXNM: u32 = 0x18; // size 0|sz

/// A three-same operation `op` (`V3_*`).
pub(package) const fn v3op(q: bool, op: u32, size: u32, rd: u32, rn: u32, rm: u32) u32 {
    return v3(q, op >> 5 != 0, size, op & 31, rd, rn, rm);
}

/// Advanced SIMD two-register miscellaneous: as `v3` with (U << 5 | opcode) `op`.
pub(package) const fn v2op(q: bool, op: u32, size: u32, rd: u32, rn: u32) u32 {
    return 0x0E200800 | on(q, 1u32 << 30) | on(op >> 5 != 0, 1u32 << 29) | size << 22 | (op & 31) << 12 | rn << 5 | rd;
}

pub(package) const V2_NEG: u32 = 0x2B;
pub(package) const V2_ABS: u32 = 0x0B;
pub(package) const V2_NOT: u32 = 0x25; // size 0
pub(package) const V2_FNEG: u32 = 0x2F; // size 2|sz
pub(package) const V2_FABS: u32 = 0x0F; // size 2|sz
pub(package) const V2_FSQRT: u32 = 0x3F; // size 2|sz
pub(package) const V2_FRINTN: u32 = 0x18; // size 0|sz
pub(package) const V2_FRINTA: u32 = 0x38; // size 0|sz
pub(package) const V2_FRINTM: u32 = 0x19; // size 0|sz
pub(package) const V2_FRINTP: u32 = 0x18; // size 2|sz
pub(package) const V2_FRINTZ: u32 = 0x19; // size 2|sz
pub(package) const V2_CNT: u32 = 0x05; // size 0
pub(package) const V2_CLZ: u32 = 0x24;
pub(package) const V2_REV16: u32 = 0x01; // size 0
pub(package) const V2_REV32: u32 = 0x20; // size 0
pub(package) const V2_REV64: u32 = 0x00; // size 0
pub(package) const V2_UADDLP: u32 = 0x22; // size: the source lanes'

/// CNT (8 bytes): the population count of each byte.
pub(package) const fn cnt8b(rd: u32, rn: u32) u32 {
    return 0x0E205800 | rn << 5 | rd;
}

/// ADDV (8 bytes): the sum of the bytes into byte 0.
pub(package) const fn addv8b(rd: u32, rn: u32) u32 {
    return 0x0E31B800 | rn << 5 | rd;
}

// ---- Atomics ----

/// LDAR (`load`) or STLR of access size `size` (0 to 3).
pub(package) const fn ldar(size: u32, load: bool, rt: u32, rn: u32) u32 {
    let b = ast::pick(load, 0x08DFFC00u32, 0x089FFC00u32);
    return size << 30 | b | rn << 5 | rt;
}

/// LDXR (LDAXR with `a`, acquire) of `1 << size` bytes.
pub(package) const fn ldxr(size: u32, a: bool, rt: u32, rn: u32) u32 {
    return size << 30 | 0x085F7C00 | a as u32 << 15 | rn << 5 | rt;
}

/// STXR (STLXR with `r`, release) of `1 << size` bytes; `rs` the status, 0 when it stored.
pub(package) const fn stxr(size: u32, r: bool, rs: u32, rt: u32, rn: u32) u32 {
    return size << 30 | 0x08007C00 | r as u32 << 15 | rs << 16 | rn << 5 | rt;
}

/// LDAPR (FEAT_LRCPC) of `1 << size` bytes.
pub(package) const fn ldapr(size: u32, rt: u32, rn: u32) u32 {
    return size << 30 | 0x38BFC000 | rn << 5 | rt;
}

/// The LSE atomic memory operations: `opc` 0 LDADD, 1 LDCLR, 2 LDEOR, 3 LDSET, 8 SWP; `a` acquire,
/// `r` release.
pub(package) const fn lse(size: u32, opc: u32, a: bool, r: bool, rs: u32, rt: u32, rn: u32) u32 {
    let ab = ast::pick(a, 0x00800000u32, 0u32);
    let rb = ast::pick(r, 0x00400000u32, 0u32);
    return size << 30 | 0x38200000 | ab | rb | rs << 16 | opc >> 3 << 15 | (opc & 7) << 12 | rn << 5 | rt;
}

pub(package) const LSE_ADD: u32 = 0;
pub(package) const LSE_CLR: u32 = 1;
pub(package) const LSE_EOR: u32 = 2;
pub(package) const LSE_SET: u32 = 3;
pub(package) const LSE_SWP: u32 = 8;

/// CAS: compare `rs` with memory at `rn`, store `rt` when equal; `rs` receives the old value.
pub(package) const fn cas(size: u32, a: bool, r: bool, rs: u32, rt: u32, rn: u32) u32 {
    let ab = ast::pick(a, 0x00400000u32, 0u32);
    let rb = ast::pick(r, 0x8000u32, 0u32);
    return size << 30 | 0x08A07C00 | ab | rb | rs << 16 | rn << 5 | rt;
}

// ---- Immediates ----

/// The N:immr:imms field of 64-bit (`sf`) or 32-bit logical immediate `v`, or NONE (0xFFFFFFFF) when
/// `v` is no repeated rotated run of ones (all zeros and all ones are none).
pub(package) const fn logical_imm(v0: u64, sf: bool) u32 {
    let mut v = v0;
    if !sf {
        v &= 0xFFFFFFFF;
        v |= v << 32;
    }
    if v == 0 || v == 0xFFFFFFFFFFFFFFFFu64 {
        return 0xFFFFFFFF;
    }
    // The smallest element size whose copies make `v`.
    let mut size: u64 = 64;
    for _ in 0..5 {
        let half = size / 2;
        let mask = (1u64 << half) - 1;
        if (v & mask) != (v >> half & mask) {
            break;
        }
        size = half;
    }
    let mask = if size == 64 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        (1u64 << size) - 1
    };
    let e = v & mask;
    // A run of `ones` ones rotated right by `rot` within the element.
    let mut rot: u64 = 0;
    let mut ones: u64 = 0;
    if shifted_mask(e) {
        rot = e.trailing_zeros() as u64;
        ones = (~(e >> rot)).trailing_zeros() as u64;
    } else {
        let f = e | ~mask;
        if !shifted_mask(~f) {
            return 0xFFFFFFFF;
        }
        let clo = (~f).leading_zeros() as u64;
        rot = 64 - clo;
        ones = clo + (~f).trailing_zeros() as u64 - (64 - size);
    }
    let immr = size - rot & size - 1;
    let mut nimms = ~(size - 1) << 1;
    nimms |= ones - 1;
    let n = nimms >> 6 & 1 ^ 1;
    return (n << 12 | immr << 6 | nimms & 0x3F) as u32;
}

/// Decode a logical immediate `N:immr:imms` field (`nrs`, 13 bits) into `(ok, value)`.
pub(package) const fn logical_imm_value(nrs: u32, sf: bool) (bool, u64) {
    switch t::bitmask_value(nrs & 0x1FFF, sf) {
        Some(v) => {
            return (true, v);
        },
        None => {
            return (false, 0u64);
        },
    }
}

// Whether `v` is one contiguous run of ones (not empty).
const fn shifted_mask(v: u64) bool {
    if v == 0 {
        return false;
    }
    let x = v | v - 1;
    return (x & x.wrapping_add(1)) == 0;
}

// ---- The logical immediates, proved ----

// `logical_imm` reads a value as a run of ones in an element of 2 to 64 bits, rotated and repeated; the
// decoder (`t::bitmask_value`) builds the value from the field. The lemmas below prove that each field the
// encoder returns decodes to its value: the decoder over every run in every element size exhaustively
// (`run_decodes`), the encoder's element size, run and field for each size symbolically. `field_encodes`
// proves the converse: each field the decoder accepts has a value the encoder encodes again.

// The element of `size` bits (2 to 64) that holds a run of `ones` ones rotated left by `rot`.
const fn run_elem(size: u64, rot: u64, ones: u64) u64 {
    let run = (1u64 << ones) - 1;
    if rot == 0 {
        return run;
    }
    let mask = if size == 64 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        (1u64 << size) - 1
    };
    return (run << rot | run >> size - rot) & mask;
}

// Element `e` of `size` bits repeated over 64 bits.
const fn repeat(e: u64, size: u64) u64 {
    let mut v: u64 = 0;
    let mut at: u64 = 0;
    while at < 64 {
        v |= e << at;
        at += size;
    }
    return v;
}

// The field `logical_imm` makes of a run of `ones` ones rotated left by `rot` in elements of `size` bits.
const fn run_field(size: u64, rot: u64, ones: u64) u32 {
    let immr = size - rot & size - 1;
    let mut nimms = ~(size - 1) << 1;
    nimms |= ones - 1;
    let n = nimms >> 6 & 1 ^ 1;
    return (n << 12 | immr << 6 | nimms & 0x3F) as u32;
}

// Every run in every element size decodes to its elements repeated, in the 32-bit form too where the
// element fits it.
@prove_exhaustive
lemma run_decodes(x: bool, k: u64, rot: u64, ones: u64)
    requires k < 6 && rot < 64 && ones < 64
    requires 1 <= ones && ones < 2u64 << k && rot < 2u64 << k && (x || k < 5)
    ensures t::bitmask_value(run_field(2u64 << k, rot, ones), x) == Some(
        repeat(run_elem(2u64 << k, rot, ones), 2u64 << k) & t::wmask(x),
    )
{}

// Every field the decoder accepts holds a value the encoder encodes back to it.
@prove_exhaustive
lemma field_encodes(x: bool, nrs: u32)
    requires nrs < 8192
    ensures switch t::bitmask_value(nrs, x) {
        Some(v) => logical_imm(v, x) != 0xFFFFFFFF && t::bitmask_value(logical_imm(v, x), x) == Some(v),
        None => true,
    }
{}

// The mask of an element of `size` bits.
const fn elem_mask(size: u64) u64 {
    return if size == 64 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        (1u64 << size) - 1
    };
}

// A run shifted to bit 0 is a run of low ones.
lemma run_low(v: u64)
    requires shifted_mask(v)
    ensures (v >> v.trailing_zeros() as u64 & (v >> v.trailing_zeros() as u64).wrapping_add(1)) == 0
{}

// Low ones count the trailing zeros of their complement.
lemma low_ones(y: u64)
    requires (y & y.wrapping_add(1)) == 0 && y != 0xFFFFFFFFFFFFFFFFu64
    ensures y == (1u64 << (~y).trailing_zeros() as u64) - 1
{}

// The bits below the lowest one are zeros.
lemma shift_back(v: u64, rot: u64)
    requires v != 0 && rot == v.trailing_zeros() as u64
    ensures v == v >> rot << rot
{}

// A run that does not wrap: `ones` ones from its lowest one, `rot`.
lemma run_split(v: u64, rot: u64, ones: u64)
    requires shifted_mask(v) && v != 0xFFFFFFFFFFFFFFFFu64
    requires rot == v.trailing_zeros() as u64 && ones == (~(v >> rot)).trailing_zeros() as u64
    ensures v == (1u64 << ones) - 1 << rot && 1 <= ones && rot + ones <= 64
{
    run_low(v);
    low_ones(v >> rot);
    shift_back(v, rot);
}

// A run inside an element of `size` bits that is not all of it, as `run_elem` makes it.
lemma run_in(e: u64, size: u64, k: u64, rot: u64, ones: u64)
    requires k < 6 && size == 2u64 << k && e <= elem_mask(size) && e != elem_mask(size)
    requires e == (1u64 << ones) - 1 << rot && 1 <= ones && rot + ones <= 64 && ones < 64
    ensures rot < size && ones < size && run_elem(size, rot, ones) == e
{}

// The leading zeros of a run that does not wrap.
@prove_exhaustive
lemma run_top(zs: u64, zl: u64)
    requires zs < 64 && zl < 64 && 1 <= zl && zs + zl <= 64
    ensures ((1u64 << zl) - 1 << zs).leading_zeros() as u64 == 64 - zs - zl
{}

// The ones around a run of zeros of `zl` bits from bit `zs`, in an element of `size` bits, as `run_elem`
// makes them.
@prove_exhaustive
lemma wrap_elem(k: u64, zs: u64, zl: u64)
    requires k < 6 && zs < 64 && zl < 64 && 1 <= zs && 1 <= zl && zs + zl < 2u64 << k
    ensures run_elem(2u64 << k, zs + zl, (2u64 << k) - zl) == (elem_mask(2u64 << k) & ~((1u64 << zl) - 1 << zs))
{}

// A run that wraps: the zeros of the element `e` of `size` bits are one run; its ones start past them.
lemma wrap_in(e: u64, size: u64, k: u64)
    requires k < 6 && size == 2u64 << k && e <= elem_mask(size) && e != 0 && !shifted_mask(e)
    requires shifted_mask(~(e | ~elem_mask(size)))
    ensures 64 - (~(e | ~elem_mask(size))).leading_zeros() as u64 < size
    ensures (~(e | ~elem_mask(size))).leading_zeros() as u64 + (~(e | ~elem_mask(size))).trailing_zeros() as u64 >= 64 - size + 1
    ensures (~(e | ~elem_mask(size))).leading_zeros() as u64 + (~(e | ~elem_mask(size))).trailing_zeros() as u64 - (64 - size) < size
    ensures run_elem(
        size,
        64 - (~(e | ~elem_mask(size))).leading_zeros() as u64,
        (~(e | ~elem_mask(size))).leading_zeros() as u64 + (~(e | ~elem_mask(size))).trailing_zeros() as u64 - (64 - size),
    ) == e
{
    let z = ~(e | ~elem_mask(size));
    let zs = z.trailing_zeros() as u64;
    let zl = (~(z >> zs)).trailing_zeros() as u64;
    run_split(z, zs, zl);
    assert e == (elem_mask(size) & ~z) by {};
    assert zs >= 1 && zs + zl < size by {};
    run_top(zs, zl);
    wrap_elem(k, zs, zl);
}

// The 64-bit pattern of the 32-bit form of `v`: its low half twice.
const fn rep32(v: u64) u64 {
    return v & 0xFFFFFFFF | (v & 0xFFFFFFFF) << 32;
}

// The elements of 64 bits, the 64-bit form.
lemma sound_64_x(v: u64)
    requires v != 0 && v != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v, true) != 0xFFFFFFFF
    requires (v & 0xFFFFFFFF) != (v >> 32 & 0xFFFFFFFF)
    ensures t::bitmask_value(logical_imm(v, true), true) == Some(v & t::wmask(true))
{
    let e = v;
    assert v == repeat(e, 64) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 64, 5, rot, ones);
        assert logical_imm(v, true) == run_field(64, rot, ones) by {};
        run_decodes(true, 5, rot, ones);
    } else {
        wrap_in(e, 64, 5);
        let z = ~(e | ~elem_mask(64));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 64);
        assert logical_imm(v, true) == run_field(64, rot, ones) by {};
        run_decodes(true, 5, rot, ones);
    }
}

// The elements of 32 bits, the 64-bit form.
lemma sound_32_x(v: u64)
    requires v != 0 && v != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v, true) != 0xFFFFFFFF
    requires (v & 0xFFFFFFFF) == (v >> 32 & 0xFFFFFFFF) && (v & 0xFFFF) != (v >> 16 & 0xFFFF)
    ensures t::bitmask_value(logical_imm(v, true), true) == Some(v & t::wmask(true))
{
    let e = v & elem_mask(32);
    assert v == repeat(e, 32) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 32, 4, rot, ones);
        assert logical_imm(v, true) == run_field(32, rot, ones) by {};
        run_decodes(true, 4, rot, ones);
    } else {
        wrap_in(e, 32, 4);
        let z = ~(e | ~elem_mask(32));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 32);
        assert logical_imm(v, true) == run_field(32, rot, ones) by {};
        run_decodes(true, 4, rot, ones);
    }
}

// The elements of 32 bits, the 32-bit form.
lemma sound_32_w(v0: u64)
    requires rep32(v0) != 0 && rep32(v0) != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v0, false) != 0xFFFFFFFF
    requires (rep32(v0) & 0xFFFFFFFF) == (rep32(v0) >> 32 & 0xFFFFFFFF) && (rep32(v0) & 0xFFFF) != (rep32(v0) >> 16 & 0xFFFF)
    ensures t::bitmask_value(logical_imm(v0, false), false) == Some(v0 & t::wmask(false))
{
    assert (rep32(v0) & 0xFFFFFFFF) == (v0 & 0xFFFFFFFF) && t::wmask(false) == 0xFFFFFFFF by {};
    let e = rep32(v0) & elem_mask(32);
    assert rep32(v0) == repeat(e, 32) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 32, 4, rot, ones);
        assert logical_imm(v0, false) == run_field(32, rot, ones) by {};
        run_decodes(false, 4, rot, ones);
    } else {
        wrap_in(e, 32, 4);
        let z = ~(e | ~elem_mask(32));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 32);
        assert logical_imm(v0, false) == run_field(32, rot, ones) by {};
        run_decodes(false, 4, rot, ones);
    }
}

// The elements of 16 bits, the 64-bit form.
lemma sound_16_x(v: u64)
    requires v != 0 && v != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v, true) != 0xFFFFFFFF
    requires (v & 0xFFFFFFFF) == (v >> 32 & 0xFFFFFFFF) && (v & 0xFFFF) == (v >> 16 & 0xFFFF) && (v & 0xFF) != (v >> 8 & 0xFF)
    ensures t::bitmask_value(logical_imm(v, true), true) == Some(v & t::wmask(true))
{
    let e = v & elem_mask(16);
    assert v == repeat(e, 16) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 16, 3, rot, ones);
        assert logical_imm(v, true) == run_field(16, rot, ones) by {};
        run_decodes(true, 3, rot, ones);
    } else {
        wrap_in(e, 16, 3);
        let z = ~(e | ~elem_mask(16));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 16);
        assert logical_imm(v, true) == run_field(16, rot, ones) by {};
        run_decodes(true, 3, rot, ones);
    }
}

// The elements of 16 bits, the 32-bit form.
lemma sound_16_w(v0: u64)
    requires rep32(v0) != 0 && rep32(v0) != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v0, false) != 0xFFFFFFFF
    requires (rep32(v0) & 0xFFFFFFFF) == (rep32(v0) >> 32 & 0xFFFFFFFF) && (rep32(v0) & 0xFFFF) == (rep32(v0) >> 16 & 0xFFFF) && (rep32(
        v0,
    ) & 0xFF) != (rep32(v0) >> 8 & 0xFF)
    ensures t::bitmask_value(logical_imm(v0, false), false) == Some(v0 & t::wmask(false))
{
    assert (rep32(v0) & 0xFFFFFFFF) == (v0 & 0xFFFFFFFF) && t::wmask(false) == 0xFFFFFFFF by {};
    let e = rep32(v0) & elem_mask(16);
    assert rep32(v0) == repeat(e, 16) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 16, 3, rot, ones);
        assert logical_imm(v0, false) == run_field(16, rot, ones) by {};
        run_decodes(false, 3, rot, ones);
    } else {
        wrap_in(e, 16, 3);
        let z = ~(e | ~elem_mask(16));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 16);
        assert logical_imm(v0, false) == run_field(16, rot, ones) by {};
        run_decodes(false, 3, rot, ones);
    }
}

// The elements of 8 bits, the 64-bit form.
lemma sound_8_x(v: u64)
    requires v != 0 && v != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v, true) != 0xFFFFFFFF
    requires (v & 0xFFFFFFFF) == (v >> 32 & 0xFFFFFFFF) && (v & 0xFFFF) == (v >> 16 & 0xFFFF) && (v & 0xFF) == (v >> 8 & 0xFF) && (v & 0xF) != (v >> 4 & 0xF)
    ensures t::bitmask_value(logical_imm(v, true), true) == Some(v & t::wmask(true))
{
    let e = v & elem_mask(8);
    assert v == repeat(e, 8) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 8, 2, rot, ones);
        assert logical_imm(v, true) == run_field(8, rot, ones) by {};
        run_decodes(true, 2, rot, ones);
    } else {
        wrap_in(e, 8, 2);
        let z = ~(e | ~elem_mask(8));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 8);
        assert logical_imm(v, true) == run_field(8, rot, ones) by {};
        run_decodes(true, 2, rot, ones);
    }
}

// The elements of 8 bits, the 32-bit form.
lemma sound_8_w(v0: u64)
    requires rep32(v0) != 0 && rep32(v0) != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v0, false) != 0xFFFFFFFF
    requires (rep32(v0) & 0xFFFFFFFF) == (rep32(v0) >> 32 & 0xFFFFFFFF) && (rep32(v0) & 0xFFFF) == (rep32(v0) >> 16 & 0xFFFF) && (rep32(
        v0,
    ) & 0xFF) == (rep32(v0) >> 8 & 0xFF) && (rep32(v0) & 0xF) != (rep32(v0) >> 4 & 0xF)
    ensures t::bitmask_value(logical_imm(v0, false), false) == Some(v0 & t::wmask(false))
{
    assert (rep32(v0) & 0xFFFFFFFF) == (v0 & 0xFFFFFFFF) && t::wmask(false) == 0xFFFFFFFF by {};
    let e = rep32(v0) & elem_mask(8);
    assert rep32(v0) == repeat(e, 8) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 8, 2, rot, ones);
        assert logical_imm(v0, false) == run_field(8, rot, ones) by {};
        run_decodes(false, 2, rot, ones);
    } else {
        wrap_in(e, 8, 2);
        let z = ~(e | ~elem_mask(8));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 8);
        assert logical_imm(v0, false) == run_field(8, rot, ones) by {};
        run_decodes(false, 2, rot, ones);
    }
}

// The elements of 4 bits, the 64-bit form.
lemma sound_4_x(v: u64)
    requires v != 0 && v != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v, true) != 0xFFFFFFFF
    requires (v & 0xFFFFFFFF) == (v >> 32 & 0xFFFFFFFF) && (v & 0xFFFF) == (v >> 16 & 0xFFFF) && (v & 0xFF) == (v >> 8 & 0xFF) && (v & 0xF) == (v >> 4 & 0xF) && (v & 0x3) != (v >> 2 & 0x3)
    ensures t::bitmask_value(logical_imm(v, true), true) == Some(v & t::wmask(true))
{
    let e = v & elem_mask(4);
    assert v == repeat(e, 4) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 4, 1, rot, ones);
        assert logical_imm(v, true) == run_field(4, rot, ones) by {};
        run_decodes(true, 1, rot, ones);
    } else {
        wrap_in(e, 4, 1);
        let z = ~(e | ~elem_mask(4));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 4);
        assert logical_imm(v, true) == run_field(4, rot, ones) by {};
        run_decodes(true, 1, rot, ones);
    }
}

// The elements of 4 bits, the 32-bit form.
lemma sound_4_w(v0: u64)
    requires rep32(v0) != 0 && rep32(v0) != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v0, false) != 0xFFFFFFFF
    requires (rep32(v0) & 0xFFFFFFFF) == (rep32(v0) >> 32 & 0xFFFFFFFF) && (rep32(v0) & 0xFFFF) == (rep32(v0) >> 16 & 0xFFFF) && (rep32(
        v0,
    ) & 0xFF) == (rep32(v0) >> 8 & 0xFF) && (rep32(v0) & 0xF) == (rep32(v0) >> 4 & 0xF) && (rep32(v0) & 0x3) != (rep32(
        v0,
    ) >> 2 & 0x3)
    ensures t::bitmask_value(logical_imm(v0, false), false) == Some(v0 & t::wmask(false))
{
    assert (rep32(v0) & 0xFFFFFFFF) == (v0 & 0xFFFFFFFF) && t::wmask(false) == 0xFFFFFFFF by {};
    let e = rep32(v0) & elem_mask(4);
    assert rep32(v0) == repeat(e, 4) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 4, 1, rot, ones);
        assert logical_imm(v0, false) == run_field(4, rot, ones) by {};
        run_decodes(false, 1, rot, ones);
    } else {
        wrap_in(e, 4, 1);
        let z = ~(e | ~elem_mask(4));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 4);
        assert logical_imm(v0, false) == run_field(4, rot, ones) by {};
        run_decodes(false, 1, rot, ones);
    }
}

// The elements of 2 bits, the 64-bit form.
lemma sound_2_x(v: u64)
    requires v != 0 && v != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v, true) != 0xFFFFFFFF
    requires (v & 0xFFFFFFFF) == (v >> 32 & 0xFFFFFFFF) && (v & 0xFFFF) == (v >> 16 & 0xFFFF) && (v & 0xFF) == (v >> 8 & 0xFF) && (v & 0xF) == (v >> 4 & 0xF) && (v & 0x3) == (v >> 2 & 0x3)
    ensures t::bitmask_value(logical_imm(v, true), true) == Some(v & t::wmask(true))
{
    let e = v & elem_mask(2);
    assert v == repeat(e, 2) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 2, 0, rot, ones);
        assert logical_imm(v, true) == run_field(2, rot, ones) by {};
        run_decodes(true, 0, rot, ones);
    } else {
        wrap_in(e, 2, 0);
        let z = ~(e | ~elem_mask(2));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 2);
        assert logical_imm(v, true) == run_field(2, rot, ones) by {};
        run_decodes(true, 0, rot, ones);
    }
}

// The elements of 2 bits, the 32-bit form.
lemma sound_2_w(v0: u64)
    requires rep32(v0) != 0 && rep32(v0) != 0xFFFFFFFFFFFFFFFFu64 && logical_imm(v0, false) != 0xFFFFFFFF
    requires (rep32(v0) & 0xFFFFFFFF) == (rep32(v0) >> 32 & 0xFFFFFFFF) && (rep32(v0) & 0xFFFF) == (rep32(v0) >> 16 & 0xFFFF) && (rep32(
        v0,
    ) & 0xFF) == (rep32(v0) >> 8 & 0xFF) && (rep32(v0) & 0xF) == (rep32(v0) >> 4 & 0xF) && (rep32(v0) & 0x3) == (rep32(
        v0,
    ) >> 2 & 0x3)
    ensures t::bitmask_value(logical_imm(v0, false), false) == Some(v0 & t::wmask(false))
{
    assert (rep32(v0) & 0xFFFFFFFF) == (v0 & 0xFFFFFFFF) && t::wmask(false) == 0xFFFFFFFF by {};
    let e = rep32(v0) & elem_mask(2);
    assert rep32(v0) == repeat(e, 2) by {};
    if shifted_mask(e) {
        let rot = e.trailing_zeros() as u64;
        let ones = (~(e >> rot)).trailing_zeros() as u64;
        run_split(e, rot, ones);
        run_in(e, 2, 0, rot, ones);
        assert logical_imm(v0, false) == run_field(2, rot, ones) by {};
        run_decodes(false, 0, rot, ones);
    } else {
        wrap_in(e, 2, 0);
        let z = ~(e | ~elem_mask(2));
        let rot = 64 - z.leading_zeros() as u64;
        let ones = z.leading_zeros() as u64 + z.trailing_zeros() as u64 - (64 - 2);
        assert logical_imm(v0, false) == run_field(2, rot, ones) by {};
        run_decodes(false, 0, rot, ones);
    }
}

// The 64-bit form decodes to its value: by the element size the encoder finds.
lemma logical_imm_decodes_64(v0: u64)
    requires logical_imm(v0, true) != 0xFFFFFFFF
    ensures t::bitmask_value(logical_imm(v0, true), true) == Some(v0 & t::wmask(true))
{
    assert v0 != 0 && v0 != 0xFFFFFFFFFFFFFFFFu64 by {};
    if (v0 & 0xFFFFFFFF) != (v0 >> 32 & 0xFFFFFFFF) {
        sound_64_x(v0);
    } else if (v0 & 0xFFFF) != (v0 >> 16 & 0xFFFF) {
        sound_32_x(v0);
    } else if (v0 & 0xFF) != (v0 >> 8 & 0xFF) {
        sound_16_x(v0);
    } else if (v0 & 0xF) != (v0 >> 4 & 0xF) {
        sound_8_x(v0);
    } else if (v0 & 0x3) != (v0 >> 2 & 0x3) {
        sound_4_x(v0);
    } else {
        sound_2_x(v0);
    }
}

// The 32-bit form decodes to its low half: the encoder reads that half twice, whose elements are at most
// 32 bits.
lemma logical_imm_decodes_32(v0: u64)
    requires logical_imm(v0, false) != 0xFFFFFFFF
    ensures t::bitmask_value(logical_imm(v0, false), false) == Some(v0 & t::wmask(false))
{
    assert rep32(v0) != 0 && rep32(v0) != 0xFFFFFFFFFFFFFFFFu64 by {};
    assert (rep32(v0) & 0xFFFFFFFF) == (rep32(v0) >> 32 & 0xFFFFFFFF) by {};
    if (rep32(v0) & 0xFFFF) != (rep32(v0) >> 16 & 0xFFFF) {
        sound_32_w(v0);
    } else if (rep32(v0) & 0xFF) != (rep32(v0) >> 8 & 0xFF) {
        sound_16_w(v0);
    } else if (rep32(v0) & 0xF) != (rep32(v0) >> 4 & 0xF) {
        sound_8_w(v0);
    } else if (rep32(v0) & 0x3) != (rep32(v0) >> 2 & 0x3) {
        sound_4_w(v0);
    } else {
        sound_2_w(v0);
    }
}

// ---- The branch offsets, proved ----

// The signed value of the low `n` bits of `v` (1 to 63).
const fn sext(v: u64, n: u64) i64 {
    return (v << 64 - n) as i64 >> (64 - n) as i64;
}

// The byte offset a branch word holds, as the processor reads it: B and BL 26 bits, TBZ and TBNZ 14,
// B.cond, CBZ and CBNZ 19, each counted in words.
const fn branch_off(w: u32) i64 {
    if (w & 0x7C000000) == 0x14000000 {
        return sext(w & 0x3FFFFFF, 26) * 4;
    }
    if (w & 0x7E000000) == 0x36000000 {
        return sext(w >> 5 & 0x3FFF, 14) * 4;
    }
    return sext(w >> 5 & 0x7FFFF, 19) * 4;
}

lemma b_holds(off: i32)
    requires off % 4 == 0 && off >= -(1i32 << 27) && off < 1i32 << 27
    ensures branch_off(b(off)) == off as i64 && branch_off(bl(off)) == off as i64
    ensures (b(off) & 0xFC000000) == 0x14000000 && (bl(off) & 0xFC000000) == 0x94000000
{}

lemma bcond_holds(c: u32, off: i32)
    requires c < 16 && off % 4 == 0 && off >= -(1i32 << 20) && off < 1i32 << 20
    ensures branch_off(bcond(c, off)) == off as i64 && (bcond(c, off) & 0xFF00001F) == (0x54000000 | c)
{}

lemma cbz_holds(sf: bool, nz: bool, rt: u32, off: i32)
    requires rt < 32 && off % 4 == 0 && off >= -(1i32 << 20) && off < 1i32 << 20
    ensures branch_off(cbz(sf, nz, rt, off)) == off as i64 && (cbz(sf, nz, rt, off) & 0x1F) == rt
{}

lemma tbz_holds(nz: bool, rt: u32, bit: u32, off: i32)
    requires rt < 32 && bit < 64 && off % 4 == 0 && off >= -(1i32 << 15) && off < 1i32 << 15
    ensures branch_off(tbz(nz, rt, bit, off)) == off as i64
    ensures (tbz(nz, rt, bit, off) & 0x1F) == rt && (tbz(nz, rt, bit, off) >> 31 << 5 | tbz(nz, rt, bit, off) >> 19 & 31) == bit
{}

// `repatch` gives a branch the offset `reaches` admits and keeps its other fields: B and BL, TBZ and TBNZ,
// and the others (B.cond, CBZ, CBNZ).
lemma repatch_b(w: u32, off: i32)
    requires (w & 0x7C000000) == 0x14000000 && off % 4 == 0 && off >= -(1i32 << 27) && off < 1i32 << 27
    ensures branch_off(repatch(w, off)) == off as i64 && (repatch(w, off) & 0xFC000000) == (w & 0xFC000000)
{}

lemma repatch_tbz(w: u32, off: i32)
    requires (w & 0x7E000000) == 0x36000000 && off % 4 == 0 && off >= -(1i32 << 15) && off < 1i32 << 15
    ensures branch_off(repatch(w, off)) == off as i64 && (repatch(w, off) & 0xFFF8001F) == (w & 0xFFF8001F)
{
    assert (w & 0x7C000000) != 0x14000000 by {};
    let r = w & 0xFFF8001F | ((off >> 2) as u32 & 0x3FFF) << 5;
    assert repatch(w, off) == r by {};
    assert (r & 0x7C000000) != 0x14000000 && (r & 0x7E000000) == 0x36000000 by {};
}

lemma repatch_19(w: u32, off: i32)
    requires (w & 0x7C000000) != 0x14000000 && (w & 0x7E000000) != 0x36000000
    requires off % 4 == 0 && off >= -(1i32 << 20) && off < 1i32 << 20
    ensures branch_off(repatch(w, off)) == off as i64 && (repatch(w, off) & 0xFF00001F) == (w & 0xFF00001F)
{
    let r = w & 0xFF00001F | ((off >> 2) as u32 & 0x7FFFF) << 5;
    assert repatch(w, off) == r by {};
    assert (r & 0x7C000000) != 0x14000000 && (r & 0x7E000000) != 0x36000000 by {};
}

// `reaches` admits the offsets each class holds.
lemma reaches_holds(w: u32, off: i64)
    requires reaches(w, off)
    ensures (w & 0x7C000000) == 0x14000000 && off >= -(1i64 << 27) && off < 1i64 << 27 || (w & 0x7E000000) == 0x36000000 && off >= -(1i64 << 15) && off < 1i64 << 15 || (w & 0x7C000000) != 0x14000000 && (w & 0x7E000000) != 0x36000000 && off >= -(1i64 << 20) && off < 1i64 << 20
{}

// ADR and ADRP: the 21-bit immediate, its low two bits apart.
lemma adr_holds(page: bool, rd: u32, imm: i32)
    requires rd < 32 && imm >= -(1i32 << 20) && imm < 1i32 << 20
    ensures sext((adr(page, rd, imm) >> 5 & 0x7FFFF) << 2 | adr(page, rd, imm) >> 29 & 3, 21) == imm as i64
    ensures (adr(page, rd, imm) & 0x1F) == rd
{}

// ---- The wide moves, proved ----

// The register MOVZ (`opc` 2), MOVN (0) or MOVK (3) of halfword `imm` at `hw` leaves from `r`, in 64 bits or
// in the low 32 (`sf`), as the processor runs it.
const fn movw_run(sf: bool, opc: u32, r: u64, imm: u64, hw: u64) u64 {
    let m = if sf {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        0xFFFFFFFFu64
    };
    let at = (imm & 0xFFFF) << 16 * hw;
    if opc == 2 {
        return at & m;
    }
    if opc == 0 {
        return ~at & m;
    }
    return (r & ~(0xFFFFu64 << 16 * hw) | at) & m;
}

// The MOVZ, MOVN or MOVK word holds its register, halfword and shift where the processor reads them.
lemma movw_fields(sf: bool, opc: u32, rd: u32, imm: u32, hw: u32)
    requires (opc == 0 || opc == 2 || opc == 3) && rd < 32 && imm < 65536 && hw < 4 && (sf || hw < 2)
    ensures (movw(sf, opc, rd, imm, hw) & 0x1F) == rd && (movw(sf, opc, rd, imm, hw) >> 5 & 0xFFFF) == imm
    ensures (movw(sf, opc, rd, imm, hw) >> 21 & 3) == hw && (movw(sf, opc, rd, imm, hw) >> 29 & 3) == opc
    ensures (movw(sf, opc, rd, imm, hw) & 0x1F800000) == 0x12800000 && movw(sf, opc, rd, imm, hw) >> 31 == 1 == sf
{}

// `wide_chunk`: the halfword it names is all of the value, in 64 bits and in 32.
lemma wide_chunk_64(u: u64)
    requires t::wide_chunk(u, true) < 4
    ensures (u >> (16 * t::wide_chunk(u, true)) as u64 & 0xFFFF) << (16 * t::wide_chunk(u, true)) as u64 == u
{}

lemma wide_chunk_32(u: u64)
    requires t::wide_chunk(u, false) < 4
    ensures t::wide_chunk(u, false) < 2 && (u >> (16 * t::wide_chunk(u, false)) as u64 & 0xFFFF) << (16 * t::wide_chunk(
        u,
        false,
    )) as u64 == u
{}

// `mov_imm`: a MOVK sets its halfword and keeps the others.
lemma movk_sets(sf: bool, r: u64, v: u64, k: u64)
    requires k < 4 && (sf || k < 2)
    ensures (movw_run(sf, 3, r, v >> 16 * k & 0xFFFF, k) >> 16 * k & 0xFFFF) == (v >> 16 * k & 0xFFFF)
    ensures (movw_run(sf, 3, r, v >> 16 * k & 0xFFFF, k) & ~(0xFFFFu64 << 16 * k)) == (r & ~(0xFFFFu64 << 16 * k) & if sf {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        0xFFFFFFFFu64
    })
{}

// `mov_imm`: MOVZ of halfword `k` leaves the others 0, MOVN of its complement leaves them all ones: the
// halfwords the sequence skips (0, or 0xFFFF under MOVN) are the value's.
lemma movzn_base(sf: bool, v: u64, k: u64)
    requires k < 4 && (sf || k < 2)
    ensures movw_run(sf, 2, 0, v >> 16 * k & 0xFFFF, k) == ((v >> 16 * k & 0xFFFF) << 16 * k & if sf {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        0xFFFFFFFFu64
    })
    ensures movw_run(sf, 0, 0, ~(v >> 16 * k) & 0xFFFF, k) == ((~(0xFFFFu64 << 16 * k) | (v >> 16 * k & 0xFFFF) << 16 * k) & if sf {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        0xFFFFFFFFu64
    })
{}

// `mov_imm`: the ORR of `c`, `v` with halfword `k` replaced, and the MOVK of `v`'s halfword `k` give `v`.
lemma orr_movk(v: u64, c: u64, k: u64, j: u64)
    requires k < 4 && j < 4 && c == (v & ~(0xFFFFu64 << 16 * k) | (v >> 16 * j & 0xFFFF) << 16 * k)
    ensures movw_run(true, 3, c, v >> 16 * k & 0xFFFF, k) == v
{}

/// The 8-bit FMOV immediate of float bits `bits` (`d` double), or NONE when it has none.
pub(package) const fn fp_imm8(d: bool, bits: u64) u32 {
    if d {
        // aBbb bbbb bbcd efgh 0..0 (48 zero bits).
        if (bits & 0xFFFFFFFFFFFF) != 0 {
            return 0xFFFFFFFF;
        }
        let b6 = bits >> 54 & 0xFF;
        if b6 != 0x00 && b6 != 0xFF {
            return 0xFFFFFFFF;
        }
        let b62 = bits >> 62 & 1;
        if (b6 & 1) == b62 {
            return 0xFFFFFFFF;
        }
        return ((bits >> 63 & 1) << 7 | (b6 & 1) << 6 | bits >> 48 & 0x3F) as u32;
    }
    // aBbb bbbc defg h000 0..0 (19 zero bits).
    if (bits & 0x7FFFF) != 0 || bits >> 32 != 0 {
        return 0xFFFFFFFF;
    }
    let b5 = bits >> 25 & 0x1F;
    if b5 != 0 && b5 != 0x1F {
        return 0xFFFFFFFF;
    }
    let b30 = bits >> 30 & 1;
    if (b5 & 1) == b30 {
        return 0xFFFFFFFF;
    }
    return ((bits >> 31 & 1) << 7 | (b5 & 1) << 6 | bits >> 19 & 0x3F) as u32;
}

/// FMOV (immediate) of `imm8` (`fp_imm8`).
pub(package) const fn fmov_imm(d: bool, rd: u32, imm8: u32) u32 {
    return 0x1E201000 | ftype(d) | imm8 << 13 | rd;
}

/// SVE PTRUE `pd`.T (element size `sz`: 0 to 3 for bytes to doublewords) of pattern `pat` (`VL1` .. `VL8`
/// are 1 to 8, `VL16` 9, all 31).
pub(package) const fn sve_ptrue(sz: u32, pd: u32, pat: u32) u32 {
    return 0x2518E000 | sz << 22 | pat << 5 | pd;
}

/// SVE CMPNE `pd`.T, `pg`/z, `zn`.T, #`imm` (a signed 5-bit immediate).
pub(package) const fn sve_cmpne_imm(sz: u32, pd: u32, pg: u32, zn: u32, imm: i32) u32 {
    return 0x25008010 | sz << 22 | (imm as u32 & 31) << 16 | pg << 10 | zn << 5 | pd;
}

/// SVE LD1B, LD1H, LD1W or LD1D (`sz`) {`zt`.T}, `pg`/z, [`xn`]: the inactive elements 0.
pub(package) const fn sve_ld1(sz: u32, zt: u32, pg: u32, xn: u32) u32 {
    return 0xA400A000 | sz << 23 | sz << 21 | pg << 10 | xn << 5 | zt;
}

/// SVE ST1B, ST1H, ST1W or ST1D (`sz`) {`zt`.T}, `pg`, [`xn`]: the active elements alone.
/// SEL zd.T, pv, zn.T, zm.T (T of 1 << `sz` bytes): zn's elements where pv is set, else zm's.
pub(package) const fn sve_sel(sz: u32, zd: u32, pv: u32, zn: u32, zm: u32) u32 {
    return 0x0520C000 | sz << 22 | zm << 16 | pv << 10 | zn << 5 | zd;
}

pub(package) const fn sve_st1(sz: u32, zt: u32, pg: u32, xn: u32) u32 {
    return 0xE400E000 | sz << 23 | sz << 21 | pg << 10 | xn << 5 | zt;
}

// ---- The conditions, proved ----

// Whether condition `c` holds on the flags `f` (N, Z, C, V as bits 3 to 0), as the processor tests it (Arm
// ARM, ConditionHolds).
const fn cond_holds(c: u32, f: u32) bool {
    let n = (f & 8) != 0;
    let z = (f & 4) != 0;
    let cf = (f & 2) != 0;
    let v = (f & 1) != 0;
    let k = c >> 1;
    let t = if k == 0 {
        z
    } else if k == 1 {
        cf
    } else if k == 2 {
        n
    } else if k == 3 {
        v
    } else if k == 4 {
        cf && !z
    } else if k == 5 {
        n == v
    } else if k == 6 {
        n == v && !z
    } else {
        true
    };
    return t != ((c & 1) != 0 && c != 15);
}

// `invert`: the opposite of each condition but AL holds where it does not; `nzcv_for` gives flags on which
// the condition holds (`ccmp`'s flags when it skips the comparison).
@prove_exhaustive
lemma invert_holds(c: u32, f: u32)
    requires c < 16 && f < 16
    ensures c >= 14 || cond_holds(invert(c), f) == !cond_holds(c, f)
    ensures c >= 15 || cond_holds(c, nzcv_for(c))
{}

// ---- The register fields, proved ----

// Each encoder puts each register operand of 0 to 31 in its field of the Arm ARM's layout: Rd and Rt in
// bits 4:0, Rn in 9:5, Rm and Rs in 20:16, Ra and Rt2 in 14:10.

lemma ccmp_fields(sf: bool, neg: bool, imm: bool, rn: u32, rm: u32, nzcv: u32, cond: u32)
    requires rn < 32 && rm < 32 && nzcv < 16 && cond < 16
    ensures (ccmp(sf, neg, imm, rn, rm, nzcv, cond) >> 5 & 31) == rn
    ensures (ccmp(sf, neg, imm, rn, rm, nzcv, cond) >> 16 & 31) == rm
{}

lemma ccmn_imm_fields(sf: bool, rn: u32, imm: u32, nzcv: u32, cond: u32)
    requires rn < 32 && imm < 32 && nzcv < 16 && cond < 16
    ensures (ccmn_imm(sf, rn, imm, nzcv, cond) >> 5 & 31) == rn
    ensures (ccmn_imm(sf, rn, imm, nzcv, cond) >> 16 & 31) == imm
{}

lemma addsub_imm_fields(sf: bool, op: u32, s: bool, rd: u32, rn: u32, imm: u32, sh: bool)
    requires rd < 32 && rn < 32
    ensures (addsub_imm(sf, op, s, rd, rn, imm, sh) & 31) == rd
    ensures (addsub_imm(sf, op, s, rd, rn, imm, sh) >> 5 & 31) == rn
{}

lemma add_imm_fields(sf: bool, rd: u32, rn: u32, imm: u32)
    requires rd < 32 && rn < 32
    ensures (add_imm(sf, rd, rn, imm) & 31) == rd
    ensures (add_imm(sf, rd, rn, imm) >> 5 & 31) == rn
{}

lemma sub_imm_fields(sf: bool, rd: u32, rn: u32, imm: u32)
    requires rd < 32 && rn < 32
    ensures (sub_imm(sf, rd, rn, imm) & 31) == rd
    ensures (sub_imm(sf, rd, rn, imm) >> 5 & 31) == rn
{}

lemma cmp_imm_fields(sf: bool, rn: u32, imm: u32)
    requires rn < 32
    ensures (cmp_imm(sf, rn, imm) >> 5 & 31) == rn
{}

lemma cmn_imm_fields(sf: bool, rn: u32, imm: u32)
    requires rn < 32
    ensures (cmn_imm(sf, rn, imm) >> 5 & 31) == rn
{}

lemma logic_imm_fields(sf: bool, opc: u32, rd: u32, rn: u32, nrs: u32)
    requires rd < 32 && rn < 32
    ensures (logic_imm(sf, opc, rd, rn, nrs) & 31) == rd
    ensures (logic_imm(sf, opc, rd, rn, nrs) >> 5 & 31) == rn
{}

lemma bitfield_fields(sf: bool, opc: u32, rd: u32, rn: u32, immr: u32, imms: u32)
    requires rd < 32 && rn < 32
    ensures (bitfield(sf, opc, rd, rn, immr, imms) & 31) == rd
    ensures (bitfield(sf, opc, rd, rn, immr, imms) >> 5 & 31) == rn
{}

lemma lsl_imm_fields(sf: bool, rd: u32, rn: u32, s: u32)
    requires rd < 32 && rn < 32
    ensures (lsl_imm(sf, rd, rn, s) & 31) == rd
    ensures (lsl_imm(sf, rd, rn, s) >> 5 & 31) == rn
{}

lemma extr_fields(sf: bool, rd: u32, rn: u32, rm: u32, lsb: u32)
    requires rd < 32 && rn < 32 && rm < 32 && lsb < 64
    ensures (extr(sf, rd, rn, rm, lsb) & 31) == rd
    ensures (extr(sf, rd, rn, rm, lsb) >> 5 & 31) == rn
    ensures (extr(sf, rd, rn, rm, lsb) >> 16 & 31) == rm
{}

lemma lsr_imm_fields(sf: bool, rd: u32, rn: u32, s: u32)
    requires rd < 32 && rn < 32
    ensures (lsr_imm(sf, rd, rn, s) & 31) == rd
    ensures (lsr_imm(sf, rd, rn, s) >> 5 & 31) == rn
{}

lemma asr_imm_fields(sf: bool, rd: u32, rn: u32, s: u32)
    requires rd < 32 && rn < 32
    ensures (asr_imm(sf, rd, rn, s) & 31) == rd
    ensures (asr_imm(sf, rd, rn, s) >> 5 & 31) == rn
{}

lemma sxt_fields(sf: bool, rd: u32, rn: u32, bits: u32)
    requires rd < 32 && rn < 32
    ensures (sxt(sf, rd, rn, bits) & 31) == rd
    ensures (sxt(sf, rd, rn, bits) >> 5 & 31) == rn
{}

lemma uxt_fields(rd: u32, rn: u32, bits: u32)
    requires rd < 32 && rn < 32
    ensures (uxt(rd, rn, bits) & 31) == rd
    ensures (uxt(rd, rn, bits) >> 5 & 31) == rn
{}

lemma logic_reg_fields(sf: bool, opc: u32, n: bool, rd: u32, rn: u32, rm: u32, shift: u32, amt: u32)
    requires rd < 32 && rn < 32 && rm < 32 && shift < 4 && amt < 64
    ensures (logic_reg(sf, opc, n, rd, rn, rm, shift, amt) & 31) == rd
    ensures (logic_reg(sf, opc, n, rd, rn, rm, shift, amt) >> 5 & 31) == rn
    ensures (logic_reg(sf, opc, n, rd, rn, rm, shift, amt) >> 16 & 31) == rm
{}

lemma mov_reg_fields(sf: bool, rd: u32, rm: u32)
    requires rd < 32 && rm < 32
    ensures (mov_reg(sf, rd, rm) & 31) == rd
    ensures (mov_reg(sf, rd, rm) >> 16 & 31) == rm
{}

lemma mov_sp_fields(rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (mov_sp(rd, rn) & 31) == rd
    ensures (mov_sp(rd, rn) >> 5 & 31) == rn
{}

lemma addsub_reg_fields(sf: bool, op: u32, s: bool, rd: u32, rn: u32, rm: u32, shift: u32, amt: u32)
    requires rd < 32 && rn < 32 && rm < 32 && shift < 4 && amt < 64
    ensures (addsub_reg(sf, op, s, rd, rn, rm, shift, amt) & 31) == rd
    ensures (addsub_reg(sf, op, s, rd, rn, rm, shift, amt) >> 5 & 31) == rn
    ensures (addsub_reg(sf, op, s, rd, rn, rm, shift, amt) >> 16 & 31) == rm
{}

lemma addsub_ext_fields(sf: bool, op: u32, s: bool, rd: u32, rn: u32, rm: u32, opt: u32, amt: u32)
    requires rd < 32 && rn < 32 && rm < 32 && opt < 8 && amt < 8
    ensures (addsub_ext(sf, op, s, rd, rn, rm, opt, amt) & 31) == rd
    ensures (addsub_ext(sf, op, s, rd, rn, rm, opt, amt) >> 5 & 31) == rn
    ensures (addsub_ext(sf, op, s, rd, rn, rm, opt, amt) >> 16 & 31) == rm
{}

lemma adc_fields(sf: bool, op: u32, s: bool, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32
    ensures (adc(sf, op, s, rd, rn, rm) & 31) == rd
    ensures (adc(sf, op, s, rd, rn, rm) >> 5 & 31) == rn
    ensures (adc(sf, op, s, rd, rn, rm) >> 16 & 31) == rm
{}

lemma csel_fields(sf: bool, op: u32, o2: u32, rd: u32, rn: u32, rm: u32, cond: u32)
    requires rd < 32 && rn < 32 && rm < 32 && cond < 16 && o2 < 4 && op < 4
    ensures (csel(sf, op, o2, rd, rn, rm, cond) & 31) == rd
    ensures (csel(sf, op, o2, rd, rn, rm, cond) >> 5 & 31) == rn
    ensures (csel(sf, op, o2, rd, rn, rm, cond) >> 16 & 31) == rm
{}

lemma cset_fields(sf: bool, rd: u32, cond: u32)
    requires rd < 32
    ensures (cset(sf, rd, cond) & 31) == rd
{}

lemma dp2_fields(sf: bool, opc: u32, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32 && opc < 64
    ensures (dp2(sf, opc, rd, rn, rm) & 31) == rd
    ensures (dp2(sf, opc, rd, rn, rm) >> 5 & 31) == rn
    ensures (dp2(sf, opc, rd, rn, rm) >> 16 & 31) == rm
{}

lemma minmax_imm_fields(sf: bool, opc: u32, rd: u32, rn: u32, imm: i64)
    requires rd < 32 && rn < 32
    ensures (minmax_imm(sf, opc, rd, rn, imm) & 31) == rd
    ensures (minmax_imm(sf, opc, rd, rn, imm) >> 5 & 31) == rn
{}

lemma dp1_fields(sf: bool, opc: u32, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (dp1(sf, opc, rd, rn) & 31) == rd
    ensures (dp1(sf, opc, rd, rn) >> 5 & 31) == rn
{}

lemma madd_fields(sf: bool, sub: bool, rd: u32, rn: u32, rm: u32, ra: u32)
    requires rd < 32 && rn < 32 && rm < 32 && ra < 32
    ensures (madd(sf, sub, rd, rn, rm, ra) & 31) == rd
    ensures (madd(sf, sub, rd, rn, rm, ra) >> 5 & 31) == rn
    ensures (madd(sf, sub, rd, rn, rm, ra) >> 16 & 31) == rm
    ensures (madd(sf, sub, rd, rn, rm, ra) >> 10 & 31) == ra
{}

lemma mul_fields(sf: bool, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32
    ensures (mul(sf, rd, rn, rm) & 31) == rd
    ensures (mul(sf, rd, rn, rm) >> 5 & 31) == rn
    ensures (mul(sf, rd, rn, rm) >> 16 & 31) == rm
{}

lemma maddl_fields(signed: bool, rd: u32, rn: u32, rm: u32, ra: u32)
    requires rd < 32 && rn < 32 && rm < 32 && ra < 32
    ensures (maddl(signed, rd, rn, rm, ra) & 31) == rd
    ensures (maddl(signed, rd, rn, rm, ra) >> 5 & 31) == rn
    ensures (maddl(signed, rd, rn, rm, ra) >> 16 & 31) == rm
    ensures (maddl(signed, rd, rn, rm, ra) >> 10 & 31) == ra
{}

lemma mull_fields(signed: bool, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32
    ensures (mull(signed, rd, rn, rm) & 31) == rd
    ensures (mull(signed, rd, rn, rm) >> 5 & 31) == rn
    ensures (mull(signed, rd, rn, rm) >> 16 & 31) == rm
{}

lemma mulh_fields(signed: bool, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32
    ensures (mulh(signed, rd, rn, rm) & 31) == rd
    ensures (mulh(signed, rd, rn, rm) >> 5 & 31) == rn
    ensures (mulh(signed, rd, rn, rm) >> 16 & 31) == rm
{}

lemma vmov_fields(q: bool, d: u32, n: u32)
    requires d < 32 && n < 32
    ensures (vmov(q, d, n) & 31) == d
    ensures (vmov(q, d, n) >> 5 & 31) == n
{}

lemma ldst_uimm_fields(m: u32, load: bool, rt: u32, rn: u32, off: u32)
    requires rt < 32 && rn < 32 && msize(m) <= 4 && off >> msize(m) < 4096
    ensures (ldst_uimm(m, load, rt, rn, off) & 31) == rt
    ensures (ldst_uimm(m, load, rt, rn, off) >> 5 & 31) == rn
{}

lemma ldst_unscaled_fields(m: u32, load: bool, rt: u32, rn: u32, off: i32)
    requires rt < 32 && rn < 32
    ensures (ldst_unscaled(m, load, rt, rn, off) & 31) == rt
    ensures (ldst_unscaled(m, load, rt, rn, off) >> 5 & 31) == rn
{}

lemma ldst_post_fields(m: u32, load: bool, rt: u32, rn: u32, off: i32)
    requires rt < 32 && rn < 32
    ensures (ldst_post(m, load, rt, rn, off) & 31) == rt
    ensures (ldst_post(m, load, rt, rn, off) >> 5 & 31) == rn
{}

lemma ldst_reg_fields(m: u32, load: bool, rt: u32, rn: u32, rm: u32, scaled: bool)
    requires rt < 32 && rn < 32 && rm < 32
    ensures (ldst_reg(m, load, rt, rn, rm, scaled) & 31) == rt
    ensures (ldst_reg(m, load, rt, rn, rm, scaled) >> 5 & 31) == rn
    ensures (ldst_reg(m, load, rt, rn, rm, scaled) >> 16 & 31) == rm
{}

lemma ldst_ext_fields(m: u32, load: bool, rt: u32, rn: u32, rm: u32, scaled: bool, opt: u32)
    requires rt < 32 && rn < 32 && rm < 32 && opt < 8
    ensures (ldst_ext(m, load, rt, rn, rm, scaled, opt) & 31) == rt
    ensures (ldst_ext(m, load, rt, rn, rm, scaled, opt) >> 5 & 31) == rn
    ensures (ldst_ext(m, load, rt, rn, rm, scaled, opt) >> 16 & 31) == rm
{}

lemma ldstp_fields(m: u32, load: bool, mode: u32, rt: u32, rt2: u32, rn: u32, off: i32)
    requires rt < 32 && rt2 < 32 && rn < 32 && msize(m) <= 4 && mode < 4
    ensures (ldstp(m, load, mode, rt, rt2, rn, off) & 31) == rt
    ensures (ldstp(m, load, mode, rt, rt2, rn, off) >> 10 & 31) == rt2
    ensures (ldstp(m, load, mode, rt, rt2, rn, off) >> 5 & 31) == rn
{}

lemma blr_fields(rn: u32)
    requires rn < 32
    ensures (blr(rn) >> 5 & 31) == rn
{}

lemma mrs_cntvct_fields(rt: u32)
    requires rt < 32
    ensures (mrs_cntvct(rt) & 31) == rt
{}

lemma mrs_fpcr_fields(rt: u32)
    requires rt < 32
    ensures (mrs_fpcr(rt) & 31) == rt
{}

lemma rdsvl1_fields(rd: u32)
    requires rd < 32
    ensures (rdsvl1(rd) & 31) == rd
{}

lemma mrs_tp_fields(rt: u32)
    requires rt < 32
    ensures (mrs_tp(rt) & 31) == rt
{}

lemma fmov_fields(d: bool, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (fmov(d, rd, rn) & 31) == rd
    ensures (fmov(d, rd, rn) >> 5 & 31) == rn
{}

lemma fmov_gv_fields(d: bool, to_v: bool, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (fmov_gv(d, to_v, rd, rn) & 31) == rd
    ensures (fmov_gv(d, to_v, rd, rn) >> 5 & 31) == rn
{}

lemma fp2_fields(d: bool, opc: u32, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32 && opc < 16
    ensures (fp2(d, opc, rd, rn, rm) & 31) == rd
    ensures (fp2(d, opc, rd, rn, rm) >> 5 & 31) == rn
    ensures (fp2(d, opc, rd, rn, rm) >> 16 & 31) == rm
{}

lemma fp2_h_fields(opc: u32, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32 && opc < 16
    ensures (fp2_h(opc, rd, rn, rm) & 31) == rd
    ensures (fp2_h(opc, rd, rn, rm) >> 5 & 31) == rn
    ensures (fp2_h(opc, rd, rn, rm) >> 16 & 31) == rm
{}

lemma fp1_fields(d: bool, opc: u32, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (fp1(d, opc, rd, rn) & 31) == rd
    ensures (fp1(d, opc, rd, rn) >> 5 & 31) == rn
{}

lemma fcvt_h_fields(to_s: bool, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (fcvt_h(to_s, rd, rn) & 31) == rd
    ensures (fcvt_h(to_s, rd, rn) >> 5 & 31) == rn
{}

lemma fcvt_fields(to_d: bool, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (fcvt(to_d, rd, rn) & 31) == rd
    ensures (fcvt(to_d, rd, rn) >> 5 & 31) == rn
{}

lemma fcmp_fields(d: bool, rn: u32, rm: u32)
    requires rn < 32 && rm < 32
    ensures (fcmp(d, rn, rm) >> 5 & 31) == rn
    ensures (fcmp(d, rn, rm) >> 16 & 31) == rm
{}

lemma fcmp_zero_fields(d: bool, rn: u32)
    requires rn < 32
    ensures (fcmp_zero(d, rn) >> 5 & 31) == rn
{}

lemma fcsel_fields(d: bool, rd: u32, rn: u32, rm: u32, cond: u32)
    requires rd < 32 && rn < 32 && rm < 32 && cond < 16
    ensures (fcsel(d, rd, rn, rm, cond) & 31) == rd
    ensures (fcsel(d, rd, rn, rm, cond) >> 5 & 31) == rn
    ensures (fcsel(d, rd, rn, rm, cond) >> 16 & 31) == rm
{}

lemma fmadd_fields(d: bool, sub: bool, rd: u32, rn: u32, rm: u32, ra: u32)
    requires rd < 32 && rn < 32 && rm < 32 && ra < 32
    ensures (fmadd(d, sub, rd, rn, rm, ra) & 31) == rd
    ensures (fmadd(d, sub, rd, rn, rm, ra) >> 5 & 31) == rn
    ensures (fmadd(d, sub, rd, rn, rm, ra) >> 16 & 31) == rm
    ensures (fmadd(d, sub, rd, rn, rm, ra) >> 10 & 31) == ra
{}

lemma cvtf_fields(sf: bool, d: bool, signed: bool, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (cvtf(sf, d, signed, rd, rn) & 31) == rd
    ensures (cvtf(sf, d, signed, rd, rn) >> 5 & 31) == rn
{}

lemma fcvtz_fields(sf: bool, d: bool, signed: bool, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (fcvtz(sf, d, signed, rd, rn) & 31) == rd
    ensures (fcvtz(sf, d, signed, rd, rn) >> 5 & 31) == rn
{}

lemma v3_fields(q: bool, u: bool, size: u32, opcode: u32, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32 && opcode < 32 && size < 4
    ensures (v3(q, u, size, opcode, rd, rn, rm) & 31) == rd
    ensures (v3(q, u, size, opcode, rd, rn, rm) >> 5 & 31) == rn
    ensures (v3(q, u, size, opcode, rd, rn, rm) >> 16 & 31) == rm
{}

lemma v3op_fields(q: bool, op: u32, size: u32, rd: u32, rn: u32, rm: u32)
    requires rd < 32 && rn < 32 && rm < 32
    ensures (v3op(q, op, size, rd, rn, rm) & 31) == rd
    ensures (v3op(q, op, size, rd, rn, rm) >> 5 & 31) == rn
    ensures (v3op(q, op, size, rd, rn, rm) >> 16 & 31) == rm
{}

lemma v2op_fields(q: bool, op: u32, size: u32, rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (v2op(q, op, size, rd, rn) & 31) == rd
    ensures (v2op(q, op, size, rd, rn) >> 5 & 31) == rn
{}

lemma cnt8b_fields(rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (cnt8b(rd, rn) & 31) == rd
    ensures (cnt8b(rd, rn) >> 5 & 31) == rn
{}

lemma addv8b_fields(rd: u32, rn: u32)
    requires rd < 32 && rn < 32
    ensures (addv8b(rd, rn) & 31) == rd
    ensures (addv8b(rd, rn) >> 5 & 31) == rn
{}

lemma ldar_fields(size: u32, load: bool, rt: u32, rn: u32)
    requires rt < 32 && rn < 32
    ensures (ldar(size, load, rt, rn) & 31) == rt
    ensures (ldar(size, load, rt, rn) >> 5 & 31) == rn
{}

lemma ldxr_fields(size: u32, a: bool, rt: u32, rn: u32)
    requires rt < 32 && rn < 32
    ensures (ldxr(size, a, rt, rn) & 31) == rt
    ensures (ldxr(size, a, rt, rn) >> 5 & 31) == rn
{}

lemma stxr_fields(size: u32, r: bool, rs: u32, rt: u32, rn: u32)
    requires rs < 32 && rt < 32 && rn < 32
    ensures (stxr(size, r, rs, rt, rn) >> 16 & 31) == rs
    ensures (stxr(size, r, rs, rt, rn) & 31) == rt
    ensures (stxr(size, r, rs, rt, rn) >> 5 & 31) == rn
{}

lemma ldapr_fields(size: u32, rt: u32, rn: u32)
    requires rt < 32 && rn < 32
    ensures (ldapr(size, rt, rn) & 31) == rt
    ensures (ldapr(size, rt, rn) >> 5 & 31) == rn
{}

lemma lse_fields(size: u32, opc: u32, a: bool, r: bool, rs: u32, rt: u32, rn: u32)
    requires rs < 32 && rt < 32 && rn < 32 && opc < 16
    ensures (lse(size, opc, a, r, rs, rt, rn) >> 16 & 31) == rs
    ensures (lse(size, opc, a, r, rs, rt, rn) & 31) == rt
    ensures (lse(size, opc, a, r, rs, rt, rn) >> 5 & 31) == rn
{}

lemma cas_fields(size: u32, a: bool, r: bool, rs: u32, rt: u32, rn: u32)
    requires rs < 32 && rt < 32 && rn < 32
    ensures (cas(size, a, r, rs, rt, rn) >> 16 & 31) == rs
    ensures (cas(size, a, r, rs, rt, rn) & 31) == rt
    ensures (cas(size, a, r, rs, rt, rn) >> 5 & 31) == rn
{}

// `msize` and `uimm_fits`: access log2-size is 0..4, and any fitting offset is non-negative, aligned to
// `1 << msize(m)`, fits the 12-bit scaled field of `ldst_uimm`, and round-trips through `ldst_uimm`.
lemma uimm_fits_holds(m: u32, load: bool, rt: u32, rn: u32, off: i64)
    requires m <= M_VQ && rt < 32 && rn < 32
    ensures msize(m) <= 4
    ensures !uimm_fits(m, off) || off >= 0 && off >> msize(m) as i64 < 4096 && off >> msize(m) as i64 << msize(m) as i64 == off
    ensures !uimm_fits(m, off) || (ldst_uimm(m, load, rt, rn, off as u32) >> 10 & 0xFFF) as i64 << msize(m) as i64 == off
{
    let s = msize(m);
    if uimm_fits(m, off) {
        if s == 0 {
            assert off >> 0 << 0 == off by {};
        } else if s == 1 {
            assert (off & 1) == 0 && off >> 1 < 4096 by {};
            assert off >> 1 << 1 == off by {};
        } else if s == 2 {
            assert (off & 3) == 0 && off >> 2 < 4096 by {};
            assert off >> 2 << 2 == off by {};
        } else if s == 3 {
            assert (off & 7) == 0 && off >> 3 < 4096 by {};
            assert off >> 3 << 3 == off by {};
        } else {
            assert s == 4 && (off & 15) == 0 && off >> 4 < 4096 by {};
            assert off >> 4 << 4 == off by {};
        }
    }
}

// `minmax_imm_fits`: even opcodes (SMAX/SMIN) sign-extend 8 bits, odd opcodes (UMAX/UMIN) zero-extend 8 bits.
lemma minmax_imm_fits_holds(opc: u32, imm: i64)
    requires opc < 4 && minmax_imm_fits(opc, imm)
    ensures (opc & 1) != 0 || (((imm as u32 & 0xFF) as u8) as i8) as i64 == imm
    ensures (opc & 1) == 0 || (imm as u32 & 0xFF) as i64 == imm
{}

// `brk`: 16-bit immediate field round-trips cleanly.
lemma brk_fields(imm: u32)
    requires imm < 65536
    ensures (brk(imm) >> 5 & 0xFFFF) == imm
    ensures (brk(imm) & 0xFFE0001F) == 0xD4200000
{}

// Arm ARM `VFPExpandImm`: the exact IEEE-754 bits that `FMOV (immediate)` expands `imm8` into.
const fn fp_imm8_decode(d: bool, imm8: u32) u64 {
    let a = (imm8 >> 7 & 1) as u64;
    let b = (imm8 >> 6 & 1) as u64;
    let nb = b ^ 1;
    let rest = (imm8 & 0x3F) as u64;
    if d {
        let rep = ast::pick(b != 0, 0xFFu64, 0u64);
        return a << 63 | nb << 62 | rep << 54 | rest << 48;
    }
    let rep = ast::pick(b != 0, 0x1Fu64, 0u64);
    return a << 31 | nb << 30 | rep << 25 | rest << 19;
}

// `fp_imm8` soundness: whenever it succeeds, the 8-bit immediate expands back to the exact float bits.
lemma fp_imm8_sound(d: bool, bits: u64)
    ensures fp_imm8(d, bits) == 0xFFFFFFFF || fp_imm8(d, bits) < 256 && fp_imm8_decode(d, fp_imm8(d, bits)) == bits
{}

// `fp_imm8` completeness: every 8-bit immediate round-trips through `fp_imm8_decode` and `fp_imm8`.
@prove_exhaustive
lemma fp_imm8_complete(d: bool, imm8: u32)
    requires imm8 < 256
    ensures fp_imm8(d, fp_imm8_decode(d, imm8)) == imm8
{}

// `fmov_imm` and SVE encoders: all fields sit in disjoint bit ranges and decode back cleanly.
lemma fmov_imm_fields(d: bool, rd: u32, imm8: u32)
    requires rd < 32 && imm8 < 256
    ensures (fmov_imm(d, rd, imm8) & 31) == rd
    ensures (fmov_imm(d, rd, imm8) >> 13 & 0xFF) == imm8
    ensures (fmov_imm(d, rd, imm8) >> 22 & 3) == ast::pick(d, 1u32, 0u32)
{}

lemma sve_ptrue_fields(sz: u32, pd: u32, pat: u32)
    requires sz < 4 && pd < 16 && pat < 32
    ensures (sve_ptrue(sz, pd, pat) & 15) == pd
    ensures (sve_ptrue(sz, pd, pat) >> 5 & 31) == pat
    ensures (sve_ptrue(sz, pd, pat) >> 22 & 3) == sz
{}

lemma sve_cmpne_imm_fields(sz: u32, pd: u32, pg: u32, zn: u32, imm: i32)
    requires sz < 4 && pd < 16 && pg < 8 && zn < 32 && imm >= -16 && imm < 16
    ensures (sve_cmpne_imm(sz, pd, pg, zn, imm) & 15) == pd
    ensures (sve_cmpne_imm(sz, pd, pg, zn, imm) >> 5 & 31) == zn
    ensures (sve_cmpne_imm(sz, pd, pg, zn, imm) >> 10 & 7) == pg
    ensures sext(sve_cmpne_imm(sz, pd, pg, zn, imm) >> 16 & 31, 5) == imm as i64
    ensures (sve_cmpne_imm(sz, pd, pg, zn, imm) >> 22 & 3) == sz
{}

lemma sve_ld1_st1_fields(sz: u32, zt: u32, pg: u32, xn: u32)
    requires sz < 4 && zt < 32 && pg < 8 && xn < 32
    ensures (sve_ld1(sz, zt, pg, xn) & 31) == zt
    ensures (sve_ld1(sz, zt, pg, xn) >> 5 & 31) == xn
    ensures (sve_ld1(sz, zt, pg, xn) >> 10 & 7) == pg
    ensures (sve_ld1(sz, zt, pg, xn) >> 21 & 3) == sz && (sve_ld1(sz, zt, pg, xn) >> 23 & 3) == sz
    ensures (sve_st1(sz, zt, pg, xn) & 31) == zt
    ensures (sve_st1(sz, zt, pg, xn) >> 5 & 31) == xn
    ensures (sve_st1(sz, zt, pg, xn) >> 10 & 7) == pg
    ensures (sve_st1(sz, zt, pg, xn) >> 21 & 3) == sz && (sve_st1(sz, zt, pg, xn) >> 23 & 3) == sz
{}

lemma sve_sel_fields(sz: u32, zd: u32, pv: u32, zn: u32, zm: u32)
    requires sz < 4 && zd < 32 && pv < 16 && zn < 32 && zm < 32
    ensures (sve_sel(sz, zd, pv, zn, zm) & 31) == zd
    ensures (sve_sel(sz, zd, pv, zn, zm) >> 5 & 31) == zn
    ensures (sve_sel(sz, zd, pv, zn, zm) >> 10 & 15) == pv
    ensures (sve_sel(sz, zd, pv, zn, zm) >> 16 & 31) == zm
    ensures (sve_sel(sz, zd, pv, zn, zm) >> 22 & 3) == sz
{}

// Splitting a 24-bit `add`/`sub` immediate into `(m >> 12) << 12` plus `m & 0xFFF` fits two 12-bit
// `addsub_imm` instructions and computes the exact 32-bit and 64-bit sum/difference.
lemma addsub_24_split_holds(a: u64, m: u64)
    requires m < 1u64 << 24
    ensures m >> 12 < 4096 && (m & 0xFFF) < 4096
    ensures a.wrapping_add(m >> 12 << 12).wrapping_add(m & 0xFFF) == a.wrapping_add(m)
    ensures a.wrapping_sub(m >> 12 << 12).wrapping_sub(m & 0xFFF) == a.wrapping_sub(m)
    ensures (a as u32).wrapping_add((m >> 12 << 12) as u32).wrapping_add((m & 0xFFF) as u32) == (a as u32).wrapping_add(
        m as u32,
    )
    ensures (a as u32).wrapping_sub((m >> 12 << 12) as u32).wrapping_sub((m & 0xFFF) as u32) == (a as u32).wrapping_sub(
        m as u32,
    )
{}
