// Hardware SSE2/SSE4.1/AVX2/AVX-512 SIMD capability predicates and post-RA `MI_SIMD` emitter
// for `target::x64mir`. Predicates decide which vector LIR ops stay native vs scalar-lowered;
// `x64mir_isel` must declare the matching `CLOB_*` scratch masks with `MIF_EARLY_CLOB` in
// `MirSimd.clob` for every scratch register an `MS_*` emitter clobbers.
import lir::ir as *;
import codegen::live as lv;
import codegen::place as place;
import target::x64 as x;
import target::x64mir as m;
import ast::ast as ast;
import ir::core as core;

// Scratch registers caller-saved on both SysV and Win64 (reserved via `MirSimd.clob` + `MIF_EARLY_CLOB`).
pub(package) const SV0: u8 = 3;
pub(package) const SV1: u8 = 4;
pub(package) const SV2: u8 = 5;
pub(package) const SG0: u8 = x::R10;
pub(package) const SG1: u8 = x::R11;

pub(package) const CLOB_V1: u64 = 1u64 << (m::FP_BASE + SV0 as u32) as u64;
pub(package) const CLOB_V2: u64 = 1u64 << (m::FP_BASE + SV0 as u32) as u64 | 1u64 << (m::FP_BASE + SV1 as u32) as u64;
pub(package) const CLOB_V3: u64 = CLOB_V2 | 1u64 << (m::FP_BASE + SV2 as u32) as u64;
pub(package) const CLOB_G1: u64 = 1u64 << SG1 as u64;
pub(package) const CLOB_G2: u64 = 1u64 << SG0 as u64 | 1u64 << SG1 as u64;

pub(package) const fn in_reg_of(cpu: Cpu, t: u8) bool {
    return place::in_vreg(t) || is_vec(t) && (cpu.vector >= 32 && type_bytes(t, 8) == 32 || cpu.vector == 64 && type_bytes(
        t,
        8,
    ) == 64);
}

const fn padd(eb: u32) u32 {
    if eb == 1 {
        return 0x0FFC;
    }
    if eb == 2 {
        return 0x0FFD;
    }
    return ast::pick(eb == 4, 0x0FFE, 0x0FD4);
}

const fn psub(eb: u32) u32 {
    if eb == 1 {
        return 0x0FF8;
    }
    if eb == 2 {
        return 0x0FF9;
    }
    return ast::pick(eb == 4, 0x0FFA, 0x0FFB);
}

pub(package) const fn sse_of_op(op: u8, lt: u8, un: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let f = is_float(lt);
    let pd: u32 = ast::pick(lt == T_F64, 0x660000, 0);
    *un = op == O_NOT || op == O_NEG || op == O_FNEG || op == O_FSQRT;
    if op == O_FADD {
        return pd | 0x0F58;
    }
    if op == O_FSQRT {
        return pd | 0x0F51;
    }
    if op == O_FSUB {
        return pd | 0x0F5C;
    }
    if op == O_FMUL {
        return pd | 0x0F59;
    }
    if op == O_FDIV {
        return pd | 0x0F5E;
    }
    if op == O_FNEG {
        return pd | 0x0F57;
    }
    if f {
        return NONE;
    }
    if op == O_ADD {
        return 0x660000 | padd(eb);
    }
    if op == O_SUB || op == O_NEG {
        return 0x660000 | psub(eb);
    }
    if op == O_MUL && eb == 2 {
        return 0x66_0FD5;
    }
    if (op == O_MULHS || op == O_MULHU) && eb == 2 {
        return if op == O_MULHS {
            0x66_0FE5
        } else {
            0x66_0FE4
        };
    }
    if op == O_AND {
        return 0x66_0FDB;
    }
    if op == O_OR {
        return 0x66_0FEB;
    }
    if op == O_XOR || op == O_NOT {
        return 0x66_0FEF;
    }
    return NONE;
}

pub(package) const fn avx_of_op(op: u8, lt: u8) u32 {
    if op == O_MUL && type_bytes(lt, 8) == 4 && !is_float(lt) {
        return 0x660240;
    }
    let mut un = false;
    let s = sse_of_op(op, lt, &mut un);
    let fop = op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_FDIV || op == O_FNEG || op == O_FSQRT;
    return ast::pick(s == NONE || is_float(lt) != fop, NONE, s & 0xFF0000 | 0x100 | s & 0xFF);
}

pub(package) const fn evex_of_op(op: u8, lt: u8) u32 {
    let f = is_float(lt);
    let eb = type_bytes(lt, 8);
    if !f && op == O_NOT {
        return 0x660325;
    }
    if !f && op == O_MUL && eb == 8 {
        return 0x1660240;
    }
    let a = avx_of_op(op, lt);
    let bitwise = !f && (op == O_AND || op == O_OR || op == O_XOR);
    return ast::pick(a != NONE && eb == 8 && !bitwise, a | 0x1000000, a);
}

const fn pmin_code(sg: bool, lb: u32) (u32, u32) {
    return if lb == 16 && sg {
        (1, 0xEA)
    } else if lb == 8 && !sg {
        (1, 0xDA)
    } else if lb == 8 {
        (2, 0x38)
    } else if (lb == 32 || lb == 64) && sg {
        (2, 0x39)
    } else if lb == 16 {
        (2, 0x3A)
    } else {
        (2, 0x3B)
    };
}

const fn reduce_op(c: u8, lb: u32) u32 {
    if c == core::SIMD_REDUCE_AND {
        return 0x0FDB;
    }
    if c == core::SIMD_REDUCE_OR {
        return 0x0FEB;
    }
    if c == core::SIMD_REDUCE_XOR {
        return 0x0FEF;
    }
    if lb == 8 {
        return 0x0FFC;
    }
    if lb == 16 {
        return 0x0FFD;
    }
    return ast::pick(lb == 32, 0x0FFE, 0x0FD4);
}

pub(package) const fn shift_reg_of(cpu: Cpu, t: Inst) bool {
    let eb = type_bytes(lane_type(t.ty), 8);
    if !is_vec(t.ty) || !in_reg_of(cpu, t.ty) || t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR {
        return false;
    }
    if cpu.vector == 64 {
        return eb == 2 || eb == 4 || eb == 8;
    }
    return cpu.vector >= 32 && (eb == 4 || eb == 8) && !(t.op == O_ASHR && eb == 8) && type_bytes(t.ty, 8) <= 32;
}

pub(package) const fn vec_bin_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if !is_vec(t.ty) || !in_reg_of(cpu, t.ty) {
        return false;
    }
    let op = t.op;
    let lt = lane_type(t.ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(t.ty, 8);
    if op == O_SHL || op == O_LSHR || op == O_ASHR {
        if !is_float(lt) && eb >= 2 && !(op == O_ASHR && eb == 8) && lv::vec_shift_amount(b, t) != NONE {
            return nb <= 32 || cpu.vector == 64 && nb == 64;
        }
        return shift_reg_of(cpu, t);
    }
    let mut un = false;
    let w = sse_of_op(op, lt, &mut un);
    if nb <= 16 {
        if w != NONE {
            return true;
        }
        if op == O_MUL && eb == 4 && nb == 16 && !is_float(lt) {
            return true;
        }
        if (op == O_MULHS || op == O_MULHU) && eb == 4 && !is_float(lt) {
            return true;
        }
        return false;
    }
    if nb == 32 {
        return avx_of_op(op, lt) != NONE || (op == O_MULHS || op == O_MULHU) && eb == 4 && !is_float(lt);
    }
    if nb == 64 {
        return evex_of_op(op, lt) != NONE || (op == O_MULHS || op == O_MULHU) && eb == 4 && !is_float(lt);
    }
    return false;
}

pub(package) const fn conv_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let op = t.op;
    if !is_vec(t.ty) || op < O_SEXT || op > O_UITOFP {
        return false;
    }
    let ft = b.type_of(t.a);
    if !is_vec(ft) || !in_reg_of(cpu, t.ty) || !in_reg_of(cpu, ft) {
        return false;
    }
    let fl = lane_type(ft);
    let tl = lane_type(t.ty);
    let fb = type_bytes(fl, 8);
    let tb = type_bytes(tl, 8);
    let db = type_bytes(t.ty, 8);
    if op == O_SEXT || op == O_ZEXT {
        return is_int(fl) && tb > fb && (tb == 2 * fb || cpu.sse41 || db >= 32);
    }
    if op == O_TRUNC {
        return is_int(fl) && fb > tb && (fb == 2 * tb || cpu.vector == 64);
    }
    if op == O_FPEXT {
        return fl == T_F32 && tl == T_F64;
    }
    if op == O_FPTRUNC {
        return fl == T_F64 && tl == T_F32;
    }
    if op == O_SITOFP || op == O_UITOFP {
        return fl == T_I32 && (tl == T_F32 || tl == T_F64) || fl == T_I64 && (tl == T_F64 || tl == T_F32 && cpu.vector == 64);
    }
    if op == O_FPTOSI || op == O_FPTOUI {
        return (fl == T_F32 || fl == T_F64) && tl == T_I32 || fl == T_F64 && tl == T_I64 && cpu.vector == 64;
    }
    return false;
}

pub(package) const fn sumw_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if t.op != O_VSUMW {
        return false;
    }
    let nb = type_bytes(t.ty, 8);
    return type_bytes(lane_type(t.ty), 8) == 8 && type_bytes(lane_type(b.type_of(t.b)), 8) == 1 && nb >= 16 && in_reg_of(
        cpu,
        t.ty,
    );
}

pub(package) const fn mulw_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if t.op != O_VMULW {
        return false;
    }
    let nb = type_bytes(t.ty, 8);
    return type_bytes(lane_type(t.ty), 8) == 8 && nb >= 16 && in_reg_of(cpu, t.ty) && in_reg_of(cpu, b.type_of(t.a));
}

pub(package) const fn dot_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if t.op != O_VDOT || type_bytes(lane_type(t.ty), 8) != 4 {
        return false;
    }
    let nb = type_bytes(t.ty, 8);
    if nb < 16 || !in_reg_of(cpu, t.ty) {
        return false;
    }
    let eb = type_bytes(lane_type(b.type_of(t.b)), 8);
    if eb == 2 {
        return (t.aux & DOT_SIGNED) != 0;
    }
    return eb == 1 && (cpu.vtbl || cpu.vnni);
}

pub(package) const fn front_reg_of(cpu: Cpu, b: &Body, t: Inst) u32 {
    let code = (t.aux & VOP_CODE) as u32;
    let ld = code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32;
    if t.op != O_VOP || !ld && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 || t.b != 3 {
        return 0;
    }
    let vt = b.type_of(b.pool[(t.a + 2) as usize]);
    let mut km: u64 = 0;
    if !is_vec(vt) || !in_reg_of(cpu, vt) || type_bytes(vt, 8) != 16 && type_bytes(vt, 8) != 32 || !lv::const_of(
        b,
        b.pool[(t.a + 1) as usize],
        &mut km,
    ) {
        return 0;
    }
    let n = lanes(vt);
    let k = trunc_bits(km, n);
    let lead = (~k).trailing_zeros() as u32;
    let pb = lead * type_bytes(lane_type(vt), 8);
    return ast::pick(lead != 0 && lead < n && k >> lead as u64 == 0 && pb % 4 == 0, pb, 0u32);
}

pub(package) const fn gather_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code != core::OP_SIMD + core::SIMD_GATHER_UNCHECKED as u32 || t.b != 4 || cpu.vector < 32 || !is_vec(
        t.ty,
    ) {
        return false;
    }
    let it = b.type_of(b.pool[(t.a + 1) as usize]);
    let eb = type_bytes(lane_type(t.ty), 8);
    let nb = type_bytes(t.ty, 8);
    let n = lanes(t.ty);
    if eb != 4 && eb != 8 || nb < 16 || !in_reg_of(cpu, t.ty) || !is_vec(it) || lanes(it) != n || !in_reg_of(cpu, it) {
        return false;
    }
    let ib = type_bytes(lane_type(it), 8);
    return ib == 4 || ib == 8;
}

pub(package) const fn avx2_masked_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if cpu.vector != 32 || t.op != O_VOP || t.b != 3 {
        return false;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if code != core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 {
        return false;
    }
    let vt = b.type_of(b.pool[(t.a + 2) as usize]);
    if !is_vec(vt) || !in_reg_of(cpu, vt) {
        return false;
    }
    let nb = type_bytes(vt, 8);
    let eb = type_bytes(lane_type(vt), 8);
    return (nb == 16 || nb == 32) && (eb == 4 || eb == 8);
}

pub(package) const fn avx512_masked_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if cpu.vector != 64 || t.op != O_VOP || t.b != 3 {
        return false;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if code != core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 {
        return false;
    }
    let vt = b.type_of(b.pool[(t.a + 2) as usize]);
    return is_vec(vt) && in_reg_of(cpu, vt) && type_bytes(vt, 8) >= 16;
}

pub(package) const fn reduce_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code < core::OP_SIMD || code >= core::OP_CMP_LANES || t.b != 1 {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let vt = b.type_of(b.pool[t.a as usize]);
    let lt = lane_type(vt);
    let ints = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
    let kind = if is_float(lt) {
        (c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM) && t.ty == lt
    } else {
        ints && type_bits(t.ty, 8) == type_bits(lt, 8)
    };
    return kind && is_vec(vt) && type_bytes(vt, 8) >= 16 && in_reg_of(cpu, vt);
}

pub(package) const fn tbl_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let nb = type_bytes(t.ty, 8);
    let tb = b.pool[t.a as usize];
    let ix = b.pool[(t.a + 1) as usize];
    if !cpu.vtbl || b.type_of(tb) != t.ty || b.type_of(ix) != t.ty {
        return false;
    }
    if nb == 16 {
        return place::in_vreg(t.ty);
    }
    if nb < 16 || !in_reg_of(cpu, t.ty) || !small_bytes(b, ix) || (tb & (VPARAM | VFLAG)) != 0 || b.insts[tb as usize].op != O_WCONST {
        return false;
    }
    let w = b.insts[tb as usize].a as usize;
    for k in 2..nb as usize / 8 {
        if b.words[w + k] != b.words[w + k % 2] {
            return false;
        }
    }
    return true;
}

pub(package) const fn perm_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let pp = lv::classify_perm(b, t);
    if pp.kind == lv::PK_NONE {
        return false;
    }
    let nb = type_bytes(t.ty, 8);
    let eb = type_bytes(lane_type(t.ty), 8);
    if pp.kind == lv::PK_ID {
        return in_reg_of(cpu, t.ty);
    }
    if pp.kind == lv::PK_DUP {
        if nb >= 32 {
            return in_reg_of(cpu, t.ty);
        }
        return place::in_vreg(t.ty) && (eb == 4 || eb == 8 || eb == 2 && nb == 16 || cpu.vec_perm3 != 0);
    }
    if pp.kind == lv::PK_ROT {
        return place::in_vreg(t.ty) || (nb == 32 || nb == 64) && in_reg_of(cpu, t.ty);
    }
    if pp.kind == lv::PK_REV {
        return place::in_vreg(t.ty) && (eb >= 2 || cpu.vec_perm3 != 0);
    }
    if pp.kind == lv::PK_ZIP {
        if pp.arg == lv::PZIP_LO || pp.arg == lv::PZIP_HI {
            return in_reg_of(cpu, t.ty);
        }
        return in_reg_of(cpu, t.ty) && (nb >= 16 || eb == 4 || cpu.vec_perm3 != 0);
    }
    if pp.kind == lv::PK_TBL1 {
        if nb == 32 && in_reg_of(cpu, t.ty) {
            return true;
        }
        if nb == 64 && in_reg_of(cpu, t.ty) {
            return eb == 4 || eb == 8 || eb == 2 && cpu.vector == 64;
        }
        return place::in_vreg(t.ty) && (nb == 16 && eb == 4 || cpu.vec_perm3 != 0);
    }
    if pp.kind == lv::PK_TBL2 && nb == 32 && in_reg_of(cpu, t.ty) {
        return true;
    }
    return place::in_vreg(t.ty) && cpu.vec_perm3 != 0;
}

pub(package) const fn float_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || !is_vec(t.ty) || !is_float(lane_type(t.ty)) || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let nb = type_bytes(t.ty, 8);
    let round = c == core::SIMD_FLOOR || c == core::SIMD_CEIL || c == core::SIMD_TRUNC;
    let num = (c == core::SIMD_MIN || c == core::SIMD_MAX) && (t.aux & VOP_NUM) != 0;
    if !(c == core::SIMD_ABS || round && (cpu.sse41 || nb > 16) || c == core::SIMD_FMA && cpu.fma || num) || !(place::in_vreg(
        t.ty,
    ) || nb > 16 && in_reg_of(cpu, t.ty)) {
        return false;
    }
    for k in 0..t.b {
        if b.type_of(b.pool[(t.a + k) as usize]) != t.ty {
            return false;
        }
    }
    return true;
}

const fn swaps_bytes(t: Inst) bool {
    return t.op == O_VOP && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_BSWAP as u32 && t.b == 1 && t.c == VNONE && is_vec(
        t.ty,
    ) && is_int(lane_type(t.ty));
}

const fn looks_up_bytes(t: Inst) bool {
    return t.op == O_VOP && t.b == 2 && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32 && is_vec(
        t.ty,
    ) && lane_type(t.ty) == T_I8;
}

const fn permutes_lanes(t: Inst) bool {
    return t.op == O_VOP && t.b == 2 && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32 && (t.aux & VOP_UNCHECKED) != 0 && is_vec(
        t.ty,
    ) && type_bytes(t.ty, 8) == 32 && type_bytes(lane_type(t.ty), 8) == 4;
}

const fn counts_zeros(t: Inst) bool {
    return t.op == O_VOP && t.b == 1 && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_CLZ as u32 && is_vec(
        t.ty,
    ) && is_int(lane_type(t.ty));
}

const fn sse_of_simd(c: u8, lt: u8, sg: bool, un: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    *un = false;
    if is_float(lt) {
        if c == core::SIMD_SQRT {
            *un = true;
            if lt == T_F64 {
                return 0x66_0F51;
            }
            return 0x0F51;
        }
        return NONE;
    }
    if c == core::SIMD_WRAP_ADD {
        return 0x660000 | padd(eb);
    }
    if c == core::SIMD_WRAP_SUB {
        return 0x660000 | psub(eb);
    }
    if c == core::SIMD_WRAP_MUL && eb == 2 {
        return 0x66_0FD5;
    }
    if c == core::SIMD_MIN && eb == 2 && sg {
        return 0x66_0FEA;
    }
    if c == core::SIMD_MAX && eb == 2 && sg {
        return 0x66_0FEE;
    }
    if c == core::SIMD_MIN && eb == 1 && !sg {
        return 0x66_0FDA;
    }
    if c == core::SIMD_MAX && eb == 1 && !sg {
        return 0x66_0FDE;
    }
    if c == core::SIMD_WRAP_NEG {
        *un = true;
        return 0x660000 | psub(eb);
    }
    return NONE;
}

pub(package) const fn scatter_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if cpu.vector != 64 || t.op != O_VOP || code != core::OP_SIMD + core::SIMD_SCATTER as u32 || (t.aux & VOP_UNCHECKED) == 0 || t.b != 4 {
        return false;
    }
    let it = b.type_of(b.pool[(t.a + 1) as usize]);
    let vt = b.type_of(b.pool[(t.a + 3) as usize]);
    if !is_vec(vt) || !is_vec(it) || !in_reg_of(cpu, vt) || !in_reg_of(cpu, it) || lanes(vt) != lanes(it) {
        return false;
    }
    let eb = type_bytes(lane_type(vt), 8);
    let ib = type_bytes(lane_type(it), 8);
    return type_bytes(vt, 8) >= 16 && (eb == 4 || eb == 8) && (ib == 4 || ib == 8);
}

pub(package) const fn compress_expand_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || t.b != 3 || t.c != VNONE || code != core::OP_SIMD + core::SIMD_COMPRESS as u32 && code != core::OP_SIMD + core::SIMD_EXPAND as u32 {
        return false;
    }
    if !is_vec(t.ty) || !in_reg_of(cpu, t.ty) || b.type_of(b.pool[(t.a + 1) as usize]) != t.ty || b.type_of(
        b.pool[(t.a + 2) as usize],
    ) != t.ty {
        return false;
    }
    let eb = type_bytes(lane_type(t.ty), 8);
    let nb = type_bytes(t.ty, 8);
    let n = lanes(t.ty);
    return cpu.vector == 64 && nb >= 16 && (eb == 4 || eb == 8) || cpu.vtbl && (nb == 8 || nb == 16) && n <= 4;
}

const fn vop_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let rule = core::simd_op(c).rule;
    if rule == core::SR_HALF || rule == core::SR_CONCAT {
        let wt = ast::pick(rule == core::SR_HALF, b.type_of(b.pool[t.a as usize]), t.ty);
        let wb = type_bytes(wt, 8);
        return is_vec(wt) && (wb == 16 || wb == 32 && cpu.vector >= 32 || wb == 64 && cpu.vector == 64);
    }
    if rule != core::SR_MASK && rule != core::SR_CHOOSE {
        return front_reg_of(cpu, b, t) != 0 || gather_reg_of(cpu, b, t) || scatter_reg_of(cpu, b, t) || compress_expand_reg_of(
            cpu,
            b,
            t,
        ) || avx2_masked_reg_of(cpu, b, t) || avx512_masked_reg_of(cpu, b, t);
    }
    let vt = b.type_of(b.pool[(t.a + (rule == core::SR_CHOOSE) as u32) as usize]);
    if !is_vec(vt) || lanes(vt) < 2 || !in_reg_of(cpu, vt) {
        return false;
    }
    if rule == core::SR_CHOOSE {
        return true;
    }
    let lt = lane_type(vt);
    let fl = is_float(lt);
    let cmp = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE;
    let fclass = fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
    if place::in_vreg(vt) {
        return cmp && (fl || type_bytes(lt, 8) < 8 || cpu.vector == 64) || fclass;
    }
    return cmp || fclass;
}

const fn ext_reg_of(cpu: Cpu, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code != core::OP_SIMD + core::SIMD_MIN as u32 && code != core::OP_SIMD + core::SIMD_MAX as u32 || t.b != 2 {
        return false;
    }
    let lt = lane_type(t.ty);
    let nb = type_bytes(t.ty, 8);
    let eb = type_bytes(lt, 8);
    if !is_vec(t.ty) || !is_int(lt) {
        return false;
    }
    if eb == 8 {
        return cpu.vector >= 32 && (nb == 16 || nb == 32 || nb == 64 && cpu.vector == 64) && in_reg_of(cpu, t.ty);
    }
    return eb <= 4 && (nb == 16 && place::in_vreg(t.ty) || (nb == 32 && cpu.vector >= 32 || nb == 64 && cpu.vector == 64) && in_reg_of(
        cpu,
        t.ty,
    ));
}

const fn idiom_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if swaps_bytes(t) {
        let nb = type_bytes(t.ty, 8);
        return type_bytes(lane_type(t.ty), 8) >= 2 && (nb == 16 && place::in_vreg(t.ty) || nb > 16 && in_reg_of(
            cpu,
            t.ty,
        ));
    }
    if perm_reg_of(cpu, b, t) {
        return true;
    }
    if looks_up_bytes(t) {
        return tbl_reg_of(cpu, b, t);
    }
    if permutes_lanes(t) {
        return cpu.vector >= 32 && b.type_of(b.pool[t.a as usize]) == t.ty && b.type_of(b.pool[(t.a + 1) as usize]) == vec_type(
            T_I32,
            8,
        );
    }
    if counts_zeros(t) {
        let eb = type_bytes(lane_type(t.ty), 8);
        return (cpu.vec_bits & eb) != 0 && (place::in_vreg(t.ty) && type_bytes(t.ty, 8) == 16 || in_reg_of(cpu, t.ty) && type_bytes(
            t.ty,
            8,
        ) > 16);
    }
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || t.b != 2 || !is_vec(t.ty) || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    if c != core::SIMD_SAT_ADD && c != core::SIMD_SAT_SUB && c != core::SIMD_ABS_DIFF {
        return false;
    }
    let lt = lane_type(t.ty);
    let nb = type_bytes(t.ty, 8);
    return is_int(lt) && type_bytes(lt, 8) <= 2 && (nb == 16 && place::in_vreg(t.ty) || nb > 16 && in_reg_of(cpu, t.ty));
}

/// Return true when `O_VOP` instruction `t` lowers purely in registers without runtime helper calls.
pub(package) const fn vop_in_reg(cpu: Cpu, b: &Body, t: Inst) bool {
    return ext_reg_of(cpu, t) || idiom_reg_of(cpu, b, t) || float_reg_of(cpu, b, t) || vop_reg_of(cpu, b, t);
}

/// Return true when x86-64 keeps `O_VOP` or vector conversion `t` for native SSE/AVX/AVX-512 lowering instead of scalarizing in `codegen::vscalar`.
pub(package) const fn keeps_vop(cpu: Cpu, b: &Body, _i: u32, t: Inst) bool {
    if t.op != O_VOP {
        return conv_reg_of(cpu, b, t);
    }
    if vop_reg_of(cpu, b, t) || reduce_reg_of(cpu, b, t) || ext_reg_of(cpu, t) || idiom_reg_of(cpu, b, t) || float_reg_of(
        cpu,
        b,
        t,
    ) {
        return true;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if t.b == 0 || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    if (c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR) && t.b == 3 {
        let vt = b.type_of(b.pool[(t.a + 2) as usize]);
        if cpu.vector == 64 && is_vec(vt) && in_reg_of(cpu, vt) {
            return true;
        }
        let mut km: u64 = 0;
        return is_vec(vt) && type_bytes(vt, 8) <= 32 && lv::const_of(b, b.pool[(t.a + 1) as usize], &mut km);
    }
    let rule = core::simd_op(c).rule;
    if rule != core::SR_VEC {
        return false;
    }
    let vt = b.type_of(b.pool[t.a as usize]);
    let mut un = false;
    return is_vec(vt) && type_bytes(vt, 8) >= 8 && sse_of_simd(c, lane_type(vt), (t.aux & VOP_SIGNED) != 0, &mut un) != NONE;
}

fn reloc_rip(cr: &mut place::Core, c: &x::Code, kind: u8, sym: u32, addend: i64) {
    let at = c.rip_at;
    let end = c.len();
    cr.rels.push(place::CRel { at: at, kind: kind, sym: sym, addend: addend - (end - at) as i64 });
}

fn copy_vec(c: &mut x::Code, nb: u32, rd: u8, rs: u8) {
    if rd == rs {
        return;
    }
    if nb == 64 {
        c.evex_rr(0x66, 1, 0x6F, true, rd, 0, rs);
    } else if nb == 32 {
        c.vex_rr(0, 1, 0x28, false, true, rd, 0, rs);
    } else {
        c.vmov(rd, rs);
    }
}

fn splat64_reg(c: &mut x::Code, nb: u32, r: u8, val: u64) {
    c.mov_ri(SG1, val);
    if nb == 64 {
        c.evex_rr(0x66, 2, 0x7C, true, r, 0, SG1);
    } else if nb == 32 {
        c.vex_rr(0x66, 1, 0x6E, true, false, r, 0, SG1);
        c.vex_rr(0x66, 2, 0x59, false, true, r, 0, r);
    } else {
        c.movd_to_x(8, r, SG1);
        c.sse_rr(0x66, 0x0F6C, r, r);
    }
}

fn splat_imm(c: &mut x::Code, z512: bool, nb: u32, eb: u32, dst: u8, imm: u64) {
    c.mov_ri(SG1, imm);
    c.movd_to_x(eb, dst, SG1);
    if z512 {
        c.evex_r(0x66, 2, ast::pick(eb == 8, 0x59u32, 0x58u32), eb == 8, nb / 32, dst, 0, dst);
    } else if nb == 32 {
        c.vex_rr(0x66, 2, ast::pick(eb == 8, 0x59u32, 0x58u32), false, true, dst, 0, dst);
    } else if eb == 8 {
        c.sse_rr(0x66, 0x0F6C, dst, dst);
    } else {
        c.sse_rr(0x66, 0x0F70, dst, dst);
        c.byte(0);
    }
}

fn expand_bitmask_avx2(cr: &mut place::Core, c: &mut x::Code, nb: u32, eb: u32, mv: u8, wv: u8, rm: u8) {
    let ymm = nb == 32;
    c.movd_to_x(4, mv, rm);
    if eb == 1 {
        c.vex_rr(0x66, 2, 0x58, false, ymm, mv, 0, mv);
        let k = if ymm {
            cr.const_sym(
                "__sc_tab.",
                [0x0000000000000000u64, 0x0101010101010101, 0x0202020202020202, 0x0303030303030303],
            )
        } else {
            cr.const_sym("__sc_tab.", [0x0000000000000000u64, 0x0101010101010101])
        };
        c.vload(nb, wv, x::rip());
        reloc_rip(cr, c, x::R_PC32, k, 0);
        c.vex_rr(0x66, 2, 0x00, false, ymm, mv, mv, wv);
        let kb = if ymm {
            cr.const_sym(
                "__sc_tab.",
                [0x8040201008040201u64, 0x8040201008040201, 0x8040201008040201, 0x8040201008040201],
            )
        } else {
            cr.const_sym("__sc_tab.", [0x8040201008040201u64, 0x8040201008040201])
        };
        c.vload(nb, wv, x::rip());
        reloc_rip(cr, c, x::R_PC32, kb, 0);
        c.vex_rr(0x66, 1, 0xDB, false, ymm, mv, mv, wv);
        c.vex_rr(0x66, 1, 0x74, false, ymm, mv, mv, wv);
    } else if eb == 2 {
        c.vex_rr(0x66, 2, 0x79, false, ymm, mv, 0, mv);
        let kb = if ymm {
            cr.const_sym(
                "__sc_tab.",
                [0x0008000400020001u64, 0x0080004000200010, 0x0800040002000100, 0x8000400020001000],
            )
        } else {
            cr.const_sym("__sc_tab.", [0x0008000400020001u64, 0x0080004000200010])
        };
        c.vload(nb, wv, x::rip());
        reloc_rip(cr, c, x::R_PC32, kb, 0);
        c.vex_rr(0x66, 1, 0xDB, false, ymm, mv, mv, wv);
        c.vex_rr(0x66, 1, 0x75, false, ymm, mv, mv, wv);
    } else if eb == 4 {
        c.vex_rr(0x66, 2, 0x58, false, ymm, mv, 0, mv);
        let kb = if ymm {
            cr.const_sym(
                "__sc_tab.",
                [0x0000000200000001u64, 0x0000000800000004, 0x0000002000000010, 0x0000008000000040],
            )
        } else {
            cr.const_sym("__sc_tab.", [0x0000000200000001u64, 0x0000000800000004])
        };
        c.vload(nb, wv, x::rip());
        reloc_rip(cr, c, x::R_PC32, kb, 0);
        c.vex_rr(0x66, 1, 0xDB, false, ymm, mv, mv, wv);
        c.vex_rr(0x66, 1, 0x76, false, ymm, mv, mv, wv);
    } else {
        c.vex_rr(0x66, 2, 0x58, false, ymm, mv, 0, mv);
        let kb = if ymm {
            cr.const_sym(
                "__sc_tab.",
                [0x0000000100000001u64, 0x0000000200000002, 0x0000000400000004, 0x0000000800000008],
            )
        } else {
            cr.const_sym("__sc_tab.", [0x0000000100000001u64, 0x0000000200000002])
        };
        c.vload(nb, wv, x::rip());
        reloc_rip(cr, c, x::R_PC32, kb, 0);
        c.vex_rr(0x66, 1, 0xDB, false, ymm, mv, mv, wv);
        c.vex_rr(0x66, 1, 0x76, false, ymm, mv, mv, wv);
    }
}

fn op3(c: &mut x::Code, mm: u32, opc: u32, ew: bool, nb: u32, avx: bool, rd: u8, rx: u8, ry: u8, scratch: u8) {
    if nb == 64 {
        c.evex_rr(0x66, mm, opc, ew, rd, rx, ry);
        return;
    }
    if nb == 32 || avx {
        c.vex_rr(0x66, mm, opc, false, nb == 32, rd, rx, ry);
        return;
    }
    let op = if mm == 1 {
        0x0F00 | opc
    } else {
        0x0F3800 | opc
    };
    if rd == ry && rd != rx {
        c.vmov(scratch, rx);
        c.sse_rr(0x66, op, scratch, ry);
        c.vmov(rd, scratch);
        return;
    }
    if rd != rx {
        c.vmov(rd, rx);
    }
    c.sse_rr(0x66, op, rd, ry);
}

fn fop(c: &mut x::Code, nb: u32, avx: bool, dd: bool, opc: u32, rd: u8, rx: u8, ry: u8, scratch: u8) {
    let pfx = dd as u32 * 0x66;
    if nb == 64 {
        c.evex_rr(pfx, 1, opc, dd, rd, rx, ry);
        return;
    }
    if nb == 32 || avx {
        if opc != 0x28 || rd != ry {
            c.vex_rr(pfx, 1, opc, false, nb == 32, rd, rx, ry);
        }
        return;
    }
    if opc == 0x28 {
        if rd != ry {
            c.vmov(rd, ry);
        }
        return;
    }
    if rd == ry && rd != rx {
        c.vmov(scratch, rx);
        c.sse_rr(pfx, 0x0F00 | opc, scratch, ry);
        c.vmov(rd, scratch);
        return;
    }
    if rd != rx {
        c.vmov(rd, rx);
    }
    c.sse_rr(pfx, 0x0F00 | opc, rd, ry);
}

fn fop_cmp(c: &mut x::Code, nb: u32, avx: bool, dd: bool, imm: u32, rd: u8, rx: u8, ry: u8, scratch: u8) {
    if nb == 64 {
        c.evex_rr(dd as u32 * 0x66, 1, 0xC2, dd, 1, rx, ry);
        c.byte(imm);
        c.evex_rr(0xF3, 2, 0x38, dd, rd, 0, 1);
        return;
    }
    fop(c, nb, avx, dd, 0xC2, rd, rx, ry, scratch);
    c.byte(imm);
}

fn shuf(c: &mut x::Code, avx: bool, pfx: u32, dst: u8, src: u8, imm: u32) {
    if avx {
        c.vex_rr(pfx, 1, 0x70, false, false, dst, 0, src);
    } else {
        c.sse_rr(pfx, 0x0F70, dst, src);
    }
    c.byte(imm);
}

fn lane_op(c: &mut x::Code, avx: bool, op: u32, dst: u8, src: u8) {
    if avx {
        c.vex_rr(0x66, 1, op & 0xFF, false, false, dst, dst, src);
    } else {
        c.sse_rr(0x66, op, dst, src);
    }
}

fn vshr_w(c: &mut x::Code, nb: u32, sg: bool, r: u8, sh: u8) {
    let dg: u8 = ast::pick(sg, 4, 2);
    if nb == 64 {
        c.evex_rr(0x66, 1, 0x71, false, dg, r, r);
    } else if nb == 32 {
        c.vex_rr(0x66, 1, 0x71, false, true, dg, r, r);
    } else {
        c.sse_rr(0x66, 0x0F71, dg, r);
    }
    c.byte(sh);
}

fn lane_ext(
    c: &mut x::Code,
    cfg: &m::MirCfg,
    lo: bool,
    sg: bool,
    lb: u32,
    y: bool,
    dst: u8,
    a: u8,
    src: u8,
    t0: u8,
    t1: u8,
) {
    if cfg.avx {
        let (mm, base) = pmin_code(sg, lb);
        c.vex_rr(0x66, mm, base + ast::pick(lo, 0u32, 4), false, y, dst, a, src);
        return;
    }
    if dst != a {
        c.vmov(dst, a);
    }
    if cfg.cpu.sse41 && lb <= 32 && !(lb == 16 && sg || lb == 8 && !sg) {
        let base: u32 = if lb == 8 {
            0x38
        } else if lb == 32 && sg {
            0x39
        } else if lb == 16 {
            0x3A
        } else {
            0x3B
        };
        c.sse_rr(0x66, 0x0F3800 + base + (!lo) as u32 * 4, dst, src);
        return;
    }
    if lb == 16 && sg || lb == 8 && !sg {
        let op: u32 = if lb == 16 {
            if lo {
                0x0FEA
            } else {
                0x0FEE
            }
        } else if lo {
            0x0FDA
        } else {
            0x0FDE
        };
        c.sse_rr(0x66, op, dst, src);
        return;
    }
    if lb == 16 {
        if lo {
            c.vmov(t0, dst);
            c.sse_rr(0x66, 0x0FD9, t0, src);
            c.sse_rr(0x66, 0x0FF9, dst, t0);
        } else {
            c.sse_rr(0x66, 0x0FD9, dst, src);
            c.sse_rr(0x66, 0x0FFD, dst, src);
        }
        return;
    }
    let (hi, other) = if lo {
        (src, dst)
    } else {
        (dst, src)
    };
    let gt: u32 = ast::pick(lb == 8, 0x0F64, 0x0F66);
    if sg {
        c.vmov(t0, hi);
        c.sse_rr(0x66, gt, t0, other);
        c.sse_rr(0x66, 0x0FEF, dst, src);
        c.sse_rr(0x66, 0x0FDB, dst, t0);
        c.sse_rr(0x66, 0x0FEF, dst, src);
    } else if t0 != t1 {
        c.vmov(t0, hi);
        c.sse_rr(0x66, 0x0F76, t1, t1);
        c.sse_rr(0x66, 0x0F72, 6, t1);
        c.byte(31);
        c.sse_rr(0x66, 0x0FEF, t0, t1);
        c.sse_rr(0x66, 0x0FEF, t1, other);
        c.sse_rr(0x66, gt, t0, t1);
        c.sse_rr(0x66, 0x0FEF, dst, src);
        c.sse_rr(0x66, 0x0FDB, dst, t0);
        c.sse_rr(0x66, 0x0FEF, dst, src);
    } else if dst != src {
        c.sse_rr(0x66, 0x0F76, t0, t0);
        c.sse_rr(0x66, 0x0F72, 6, t0);
        c.byte(31);
        c.sse_rr(0x66, 0x0FEF, dst, t0);
        c.sse_rr(0x66, 0x0FEF, src, t0);
        c.vmov(t0, hi);
        c.sse_rr(0x66, gt, t0, other);
        c.sse_rr(0x66, 0x0FEF, dst, src);
        c.sse_rr(0x66, 0x0FDB, dst, t0);
        c.sse_rr(0x66, 0x0FEF, dst, src);
        c.sse_rr(0x66, 0x0F76, t0, t0);
        c.sse_rr(0x66, 0x0F72, 6, t0);
        c.byte(31);
        c.sse_rr(0x66, 0x0FEF, dst, t0);
        c.sse_rr(0x66, 0x0FEF, src, t0);
    }
}

fn lane_ext8(c: &mut x::Code, lo: bool, sg: bool, y: bool, dst: u8, a: u8, b: u8, s: u8, g: u8) {
    let mut xa = a;
    let mut zb = b;
    if !sg {
        c.vex_rr(0x66, 2, 0x29, false, y, s, s, s);
        c.vex_rr(0x66, 1, 0x73, false, y, 6, s, s);
        c.byte(63);
        c.vex_rr(0x66, 1, 0xEF, false, y, g, a, s);
        c.vex_rr(0x66, 1, 0xEF, false, y, s, b, s);
        xa = g;
        zb = s;
    }
    c.vex_rr(0x66, 2, 0x37, false, y, g, xa, zb);
    if lo {
        c.vex_rr(0x66, 3, 0x4C, false, y, dst, a, b);
    } else {
        c.vex_rr(0x66, 3, 0x4C, false, y, dst, b, a);
    }
    c.byte((g as u32 & 15) << 4);
}

fn emit_k_cmp(c: &mut x::Code, cc: u16, vt: u8, kreg: u8, rx: u8, ry: u8) {
    let lt = lane_type(vt);
    let eb = type_bytes(lt, 8);
    let ll = type_bytes(vt, 8) / 32;
    if is_float(lt) {
        let imm: u32 = if cc == C_OEQ {
            0
        } else if cc == C_OLT {
            1
        } else if cc == C_OLE {
            2
        } else if cc == C_OGT {
            0x0E
        } else if cc == C_OGE {
            0x0D
        } else {
            4
        };
        let d = lt == T_F64;
        c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, ll, kreg, rx, ry);
        c.byte(imm);
    } else {
        let imm: u32 = if cc == C_EQ {
            0
        } else if cc == C_NE {
            4
        } else if cc == C_SLT || cc == C_ULT {
            1
        } else if cc == C_SLE || cc == C_ULE {
            2
        } else if cc == C_SGE || cc == C_UGE {
            5
        } else {
            6
        };
        let opc = ast::pick(eb <= 2, 0x3Fu32, 0x1Fu32) - (cc >= C_ULT) as u32;
        c.evex_cmp_k(0x66, 3, opc, eb == 2 || eb == 8, ll, kreg, rx, ry);
        c.byte(imm);
    }
}

fn emit_k_cmp_mem(c: &mut x::Code, cc: u16, vt: u8, kreg: u8, rx: u8, mem: x::Mem) {
    let lt = lane_type(vt);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(vt, 8);
    let ll = nb / 32;
    if is_float(lt) {
        let imm: u32 = if cc == C_OEQ {
            0
        } else if cc == C_OLT {
            1
        } else if cc == C_OLE {
            2
        } else if cc == C_OGT {
            0x0E
        } else if cc == C_OGE {
            0x0D
        } else {
            4
        };
        let d = lt == T_F64;
        c.evex_cmp_km(d as u32 * 0x66, 1, 0xC2, d, ll, kreg, rx, mem, nb as i32);
        c.byte(imm);
    } else {
        let imm: u32 = if cc == C_EQ {
            0
        } else if cc == C_NE {
            4
        } else if cc == C_SLT || cc == C_ULT {
            1
        } else if cc == C_SLE || cc == C_ULE {
            2
        } else if cc == C_SGE || cc == C_UGE {
            5
        } else {
            6
        };
        let opc = ast::pick(eb <= 2, 0x3Fu32, 0x1Fu32) - (cc >= C_ULT) as u32;
        c.evex_cmp_km(0x66, 3, opc, eb == 2 || eb == 8, ll, kreg, rx, mem, nb as i32);
        c.byte(imm);
    }
}

fn emit_k1_cmp(c: &mut x::Code, cc: u16, vt: u8, rx: u8, ry: u8) {
    emit_k_cmp(c, cc, vt, 1, rx, ry);
}

fn emit_vcmp_reg(c: &mut x::Code, cfg: &m::MirCfg, cc: u16, vt: u8, rd: u8, rx0: u8, ry0: u8) {
    let lt = lane_type(vt);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(vt, 8);
    let fl = is_float(lt);
    if nb == 64 {
        emit_k_cmp(c, cc, vt, 2, rx0, ry0);
        let m_opc = ast::pick(eb <= 2, 0x28u32, 0x38u32);
        c.evex_rr(0xF3, 2, m_opc, eb == 2 || eb == 8, rd, 0, 2);
        return;
    }
    let swap = if fl {
        cc == C_OGT || cc == C_OGE
    } else {
        cc == C_SLT || cc == C_SGE || cc == C_ULT || cc == C_UGE
    };
    let (rx, ry) = if swap {
        (ry0, rx0)
    } else {
        (rx0, ry0)
    };
    let imm: u32 = if cc == C_OEQ {
        0
    } else if cc == C_OLT || cc == C_OGT {
        1
    } else if cc == C_OLE || cc == C_OGE {
        2
    } else {
        4
    };
    if cfg.avx {
        let l = nb == 32;
        if fl {
            c.vex_rr((lt == T_F64) as u32 * 0x66, 1, 0xC2, false, l, rd, rx, ry);
            c.byte(imm);
            return;
        }
        let sg = cc == C_SGE || cc == C_SLE;
        if eb < 8 && (sg || cc == C_UGE || cc == C_ULE) {
            let (em, eo) = pmin_code(sg, eb * 8);
            c.vex_rr(0x66, em, eo, false, l, SV0, rx, ry);
            c.vex_rr(0x66, 1, 0x74 + eb.trailing_zeros() as u32, false, l, rd, SV0, rx);
            return;
        }
        let eq = cc == C_EQ || cc == C_NE;
        let (mm, opc) = if eb == 8 {
            (2u32, ast::pick(eq, 0x29u32, 0x37u32))
        } else {
            (1u32, ast::pick(eq, 0x74u32, 0x64u32) + eb.trailing_zeros() as u32)
        };
        if cc >= C_ULT {
            let sb = if eb == 1 {
                0x8080808080808080u64
            } else if eb == 2 {
                0x8000800080008000u64
            } else if eb == 4 {
                0x8000000080000000u64
            } else {
                0x8000000000000000u64
            };
            let sv_s = if rd == SV0 {
                SV2
            } else {
                SV0
            };
            splat64_reg(c, nb, sv_s, sb);
            c.vex_rr(0x66, 1, 0xEF, false, l, rd, sv_s, rx);
            c.vex_rr(0x66, 1, 0xEF, false, l, sv_s, sv_s, ry);
            c.vex_rr(0x66, mm, opc, false, l, rd, rd, sv_s);
        } else {
            c.vex_rr(0x66, mm, opc, false, l, rd, rx, ry);
        }
        if cc == C_NE || cc == C_SGE || cc == C_SLE || cc == C_UGE || cc == C_ULE {
            c.vex_rr(0x66, 1, 0x76, false, l, SV1, SV1, SV1);
            c.vex_rr(0x66, 1, 0xEF, false, l, rd, rd, SV1);
        }
        return;
    }
    let mut r_y = ry;
    if rd == ry && rd != rx {
        c.vmov(SV2, ry);
        r_y = SV2;
    }
    if fl {
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.sse_rr((lt == T_F64) as u32 * 0x66, 0x0FC2, rd, r_y);
        c.byte(imm);
        return;
    }
    let sg = cc == C_SGE || cc == C_SLE;
    if eb < 8 && (sg || cc == C_UGE || cc == C_ULE) && (cfg.avx || cfg.cpu.sse41 || eb == 1 && !sg || eb == 2 && sg) {
        let mreg = if rd == rx {
            SV0
        } else {
            rd
        };
        if mreg != rx {
            c.vmov(mreg, rx);
        }
        lane_ext(c, cfg, true, sg, eb * 8, false, mreg, mreg, r_y, SV1, SV2);
        let other = ast::pick(rd == rx, mreg, rx);
        c.sse_rr(0x66, 0x0F74 + eb.trailing_zeros() as u32, rd, other);
        return;
    }
    let eq = cc == C_EQ || cc == C_NE;
    if eb == 8 {
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.sse_rr(0x66, 0x0F76, rd, r_y);
        c.sse_rr(0x66, 0x0F70, SV1, rd);
        c.byte(0xB1);
        c.sse_rr(0x66, 0x0FDB, rd, SV1);
    } else {
        let opc = 0x0F64 + eq as u32 * 0x10 + eb.trailing_zeros() as u32;
        if cc >= C_ULT {
            let sb = if eb == 1 {
                0x8080808080808080u64
            } else if eb == 2 {
                0x8000800080008000u64
            } else {
                0x8000000080000000u64
            };
            let sv_s = if rd == SV0 {
                SV2
            } else {
                SV0
            };
            splat64_reg(c, 16, sv_s, sb);
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.sse_rr(0x66, 0x0FEF, rd, sv_s);
            c.sse_rr(0x66, 0x0FEF, sv_s, r_y);
            c.sse_rr(0x66, opc, rd, sv_s);
        } else {
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.sse_rr(0x66, opc, rd, r_y);
        }
    }
    if cc == C_NE || cc == C_SGE || cc == C_SLE || cc == C_UGE || cc == C_ULE {
        c.sse_rr(0x66, 0x0F76, SV1, SV1);
        c.sse_rr(0x66, 0x0FEF, rd, SV1);
    }
}

// Emit a vector unary/binary arithmetic, shift, high-multiply, or `addsub` MIR
// instruction across SSE2/SSE4.1, AVX/AVX2, and AVX-512 (EVEX) widths.
// Expects physical XMM/YMM/ZMM registers encoded with `FP_BASE` bias; uses `SV0`/`SV1`
// as scratch registers and handles non-destructive vs. two-address SSE aliasing.
fn emit_vec_bin(ms: &m::MirSimd, ins: &m::MInst, cr: &mut place::Core, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let ry = if ins.src1 != m::NO_REG {
        (ins.src1 - m::FP_BASE) as u8
    } else {
        0u8
    };
    let op = (ms.aux & 0xFF) as u8;
    let lt = lane_type(ms.ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(ms.ty, 8);

    // Special `aux == 0x100` tag: interleaved `addsubps`/`addsubpd` idiom.
    if ms.aux == 0x100 {
        let pfx: u32 = ast::pick(lt == T_F64, 0x66u32, 0xF2u32);
        if cfg.avx || nb == 32 {
            c.vex_rr(pfx, 1, 0xD0, false, nb == 32, rd, rx, ry);
        } else {
            if rd == ry && rd != rx {
                c.vmov(SV0, ry);
                c.vmov(rd, rx);
                c.sse_rr(pfx, 0x0FD0, rd, SV0);
            } else {
                if rd != rx {
                    c.vmov(rd, rx);
                }
                c.sse_rr(pfx, 0x0FD0, rd, ry);
            }
        }
        return true;
    }
    if ms.aux == 0x101 || ms.aux == 0x102 {
        let pfx: u32 = ast::pick(ms.ty == T_F64, 0xF2u32, 0xF3u32);
        let opc: u32 = ast::pick(ms.aux == 0x101, 0x5Du32, 0x5Fu32);
        if cfg.avx {
            c.vex_rr(pfx, 1, opc, false, false, rd, rx, ry);
        } else {
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.sse_rr(pfx, 0x0F00 | opc, rd, ry);
        }
        return true;
    }
    if ms.aux == 0x103 {
        if nb == 64 {
            c.evex_rr(0x66, 1, 0xDF, false, rd, rx, ry);
        } else if cfg.avx || nb == 32 {
            c.vex_rr(0x66, 1, 0xDF, false, nb == 32, rd, rx, ry);
        } else {
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.sse_rr(0x66, 0x0FDF, rd, ry);
        }
        return true;
    }
    if (ms.aux & 0x400) != 0 {
        let w = evex_of_op(op, lt);
        if w == NONE {
            return false;
        }
        c.evex_k_rr(w >> 16 & 0xFF, w >> 8 & 0xFF, w & 0xFF, w >> 24 != 0, nb / 32, rd, rx, ry, 1, false);
        return true;
    }
    if op == O_FNEG {
        let dd = lt == T_F64;
        let pfx = dd as u32 * 0x66;
        let wv = ast::pick(dd, 0x8000000000000000u64, 0x8000000080000000u64);
        let mut ws = Vector::<u64>::new();
        for _ in 0..(nb / 8).max(2) {
            ws.push(wv);
        }
        let k = cr.const_sym("__sc_tab.", &ws);
        if nb == 64 {
            c.evex_rm(pfx, 1, 0x57, dd, 2, rd, rx, x::rip(), 64);
        } else if nb == 32 || cfg.avx {
            c.vex_rm(pfx, 1, 0x57, false, nb == 32, rd, rx, x::rip());
        } else {
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.rm(pfx, 0x0F57, false, rd, x::rip(), false);
        }
        reloc_rip(cr, c, x::R_PC32, k, 0);
        return true;
    }

    // Immediate and per-lane variable shifts (`psll`/`psrl`/`psra`, `vpsllv`..).
    if op == O_SHL || op == O_LSHR || op == O_ASHR {
        if ms.imm0 != NONE as u64 {
            if op == O_ASHR && eb == 8 {
                c.evex_r(0x66, 1, 0x72, true, nb / 32, 4, rd, rx);
                c.byte(ms.imm0 as u32 & 0xFF);
                return true;
            }
            let opc: u32 = if eb == 2 {
                0x71
            } else if eb == 4 {
                0x72
            } else {
                0x73
            };
            let dg: u8 = if op == O_SHL {
                6
            } else if op == O_LSHR {
                2
            } else {
                4
            };
            if nb == 64 {
                c.evex_rr(0x66, 1, opc, eb == 8, dg, rd, rx);
            } else if cfg.avx || nb == 32 {
                c.vex_rr(0x66, 1, opc, false, nb == 32, dg, rd, rx);
            } else {
                if rd != rx {
                    c.vmov(rd, rx);
                }
                c.sse_rr(0x66, 0x0F00 | opc, dg, rd);
            }
            c.byte(ms.imm0 as u32 & 0xFF);
            return true;
        }
        if eb == 2 {
            let opc: u32 = if op == O_SHL {
                0x12
            } else if op == O_LSHR {
                0x10
            } else {
                0x11
            };
            c.evex_r(0x66, 2, opc, true, nb / 32, rd, rx, ry);
            return true;
        }
        let opc: u32 = if op == O_SHL {
            0x47
        } else if op == O_LSHR {
            0x45
        } else {
            0x46
        };
        if nb == 64 || op == O_ASHR && eb == 8 || cfg.cpu.vector == 64 && (rd | rx | ry) >= 16 {
            c.evex_r(0x66, 2, opc, eb == 8, nb / 32, rd, rx, ry);
        } else {
            c.vex_rr(0x66, 2, opc, eb == 8, nb == 32, rd, rx, ry);
        }
        return true;
    }

    if (op == O_MULHS || op == O_MULHU) && eb == 4 && !is_float(lt) {
        let sg = op == O_MULHS;
        if nb == 64 {
            let (mm, opc) = if sg {
                (2u32, 0x28u32)
            } else {
                (1u32, 0xF4u32)
            };
            c.evex_rr(0x66, mm, opc, true, SV0, rx, ry);
            c.evex_rr(0x66, 1, 0x73, true, 2, SV0, SV0);
            c.byte(32);
            c.evex_rr(0x66, 1, 0x73, true, 2, SV1, rx);
            c.byte(32);
            c.evex_rr(0x66, 1, 0x73, true, 2, SV2, ry);
            c.byte(32);
            c.evex_rr(0x66, mm, opc, true, SV1, SV1, SV2);
            splat64_reg(c, 64, SV2, 0xFFFFFFFF00000000);
            c.evex_rr(0x66, 1, 0xDB, true, SV1, SV1, SV2);
            c.evex_rr(0x66, 1, 0xEB, true, rd, SV1, SV0);
            return true;
        }
        if cfg.avx {
            let l = nb == 32;
            let (mm, opc) = if sg {
                (2u32, 0x28u32)
            } else {
                (1u32, 0xF4u32)
            };
            c.vex_rr(0x66, mm, opc, false, l, SV0, rx, ry);
            c.vex_rr(0x66, 1, 0x73, false, l, 2, SV0, SV0);
            c.byte(32);
            c.vex_rr(0x66, 1, 0x73, false, l, 2, SV1, rx);
            c.byte(32);
            c.vex_rr(0x66, 1, 0x73, false, l, 2, SV2, ry);
            c.byte(32);
            c.vex_rr(0x66, mm, opc, false, l, SV1, SV1, SV2);
            c.vex_rr(0x66, 3, 0x02, false, l, rd, SV0, SV1);
            c.byte(0xAA);
            return true;
        }
        let sse41 = cfg.cpu.sse41;
        let smul = sg && sse41;
        let mo = ast::pick(smul, 0x0F3828u32, 0x0FF4);
        c.sse_rr(0x66, 0x0F70, SV1, rx);
        c.byte(0xF5);
        c.sse_rr(0x66, 0x0F70, SV2, ry);
        c.byte(0xF5);
        c.sse_rr(0x66, mo, SV1, SV2);
        c.vmov(rd, rx);
        c.sse_rr(0x66, mo, rd, ry);
        if sse41 {
            c.sse_rr(0x66, 0x0F70, rd, rd);
            c.byte(0xF5);
            c.sse_rr(0x66, 0x0F3A0E, rd, SV1);
            c.byte(0xCC);
        } else {
            c.sse_rr(0x66, 0x0F70, rd, rd);
            c.byte(0xED);
            c.sse_rr(0x66, 0x0F70, SV1, SV1);
            c.byte(0xED);
            c.sse_rr(0x66, 0x0F62, rd, SV1);
        }
        if sg && !smul {
            c.vmov(SV0, rx);
            c.sse_rr(0x66, 0x0F72, 4, SV0);
            c.byte(31);
            c.sse_rr(0x66, 0x0FDB, SV0, ry);
            c.sse_rr(0x66, 0x0FFA, rd, SV0);
            c.vmov(SV0, ry);
            c.sse_rr(0x66, 0x0F72, 4, SV0);
            c.byte(31);
            c.sse_rr(0x66, 0x0FDB, SV0, rx);
            c.sse_rr(0x66, 0x0FFA, rd, SV0);
        }
        return true;
    }

    // 32-bit integer lane multiply on 128-bit SSE2 (emulated via two `pmuludq`
    // pairs when SSE4.1 `pmulld` is unavailable).
    if op == O_MUL && eb == 4 && nb == 16 && !is_float(lt) {
        if cfg.avx {
            c.vex_rr(0x66, 2, 0x40, false, false, rd, rx, ry);
            return true;
        }
        if cfg.cpu.sse41 {
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.sse_rr(0x66, 0x0F3840, rd, ry);
            return true;
        }
        c.sse_rr(0x66, 0x0F70, SV0, rx);
        c.byte(0xF5);
        let ry_hi = if (ms.aux & 0x200) != 0 {
            ry
        } else {
            c.sse_rr(0x66, 0x0F70, SV1, ry);
            c.byte(0xF5);
            SV1
        };
        c.sse_rr(0x66, 0x0FF4, SV0, ry_hi);
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.sse_rr(0x66, 0x0FF4, rd, ry);
        c.sse_rr(0x66, 0x0F70, rd, rd);
        c.byte(0xE8);
        c.sse_rr(0x66, 0x0F70, SV0, SV0);
        c.byte(0xE8);
        c.sse_rr(0x66, 0x0F62, rd, SV0);
        return true;
    }

    // Table-driven generic unary/binary dispatch by vector width (512-bit EVEX,
    // 256-bit VEX, then 128-bit VEX/SSE with two-address operand tie handling).
    if nb == 64 {
        let w = evex_of_op(op, lt);
        if w == NONE {
            return false;
        }
        let ew = w >> 24 != 0;
        let pfx = w >> 16 & 0xFF;
        let mm = w >> 8 & 0xFF;
        let opc = w & 0xFF;
        if ins.src1 == m::NO_REG {
            if op == O_NEG {
                c.evex_rr(0x66, 1, 0xEF, false, SV0, SV0, SV0);
                c.evex_rr(pfx, mm, opc, ew, rd, SV0, rx);
            } else if op == O_NOT {
                c.evex_rr(0x66, 3, 0x25, eb == 8, rd, rx, rx);
                c.byte(0x33);
            } else if op == O_FSQRT {
                c.evex_rr(pfx, mm, opc, ew, rd, 0, rx);
            } else {
                splat64_reg(c, 64, SV0, ast::pick(lt == T_F64, 0x8000000000000000u64, 0x8000000080000000u64));
                c.evex_rr(pfx, mm, opc, ew, rd, rx, SV0);
            }
            return true;
        }
        c.evex_rr(pfx, mm, opc, ew, rd, rx, ry);
        return true;
    }

    if nb == 32 {
        let w = avx_of_op(op, lt);
        if w == NONE {
            return false;
        }
        let pfx = w >> 16;
        let mm = w >> 8 & 0xFF;
        let opc = w & 0xFF;
        if ins.src1 == m::NO_REG {
            if op == O_NEG {
                c.vex_rr(0x66, 1, 0xEF, false, true, SV0, SV0, SV0);
                c.vex_rr(pfx, mm, opc, false, true, rd, SV0, rx);
            } else if op == O_NOT {
                c.vex_rr(0x66, 1, 0x76, false, true, SV0, SV0, SV0);
                c.vex_rr(pfx, mm, opc, false, true, rd, rx, SV0);
            } else if op == O_FSQRT {
                c.vex_rr(pfx, mm, opc, false, true, rd, 0, rx);
            } else {
                splat64_reg(c, 32, SV0, ast::pick(lt == T_F64, 0x8000000000000000u64, 0x8000000080000000u64));
                c.vex_rr(pfx, mm, opc, false, true, rd, rx, SV0);
            }
            return true;
        }
        c.vex_rr(pfx, mm, opc, false, true, rd, rx, ry);
        return true;
    }

    let mut un = false;
    let w = sse_of_op(op, lt, &mut un);
    if w == NONE {
        return false;
    }
    let pfx = w >> 16;
    let opc = w & 0xFFFF;
    if op == O_NEG {
        c.sse_rr(0x66, 0x0FEF, rd, rd);
        c.sse_rr(pfx, opc, rd, rx);
        return true;
    }
    if op == O_NOT || op == O_FNEG {
        if op == O_NOT {
            c.sse_rr(0x66, 0x0F76, SV0, SV0);
        } else {
            splat64_reg(c, 16, SV0, ast::pick(lt == T_F64, 0x8000000000000000u64, 0x8000000080000000u64));
        }
        if cfg.avx {
            c.vex_rr(pfx, 1, opc & 0xFF, false, false, rd, rx, SV0);
        } else {
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.sse_rr(pfx, opc, rd, SV0);
        }
        return true;
    }
    if op == O_FSQRT {
        if cfg.avx {
            c.vex_rr(pfx, 1, opc & 0xFF, false, false, rd, 0, rx);
        } else {
            c.sse_rr(pfx, opc, rd, rx);
        }
        return true;
    }
    if cfg.avx {
        c.vex_rr(pfx, 1, opc & 0xFF, false, false, rd, rx, ry);
        return true;
    }
    if rd == ry && rd != rx {
        let comm = op == O_ADD || op == O_MUL || op == O_FADD || op == O_FMUL || op == O_AND || op == O_OR || op == O_XOR;
        if comm {
            c.sse_rr(pfx, opc, rd, rx);
        } else {
            c.vmov(SV0, ry);
            c.vmov(rd, rx);
            c.sse_rr(pfx, opc, rd, SV0);
        }
        return true;
    }
    if rd != rx {
        c.vmov(rd, rx);
    }
    c.sse_rr(pfx, opc, rd, ry);
    return true;
}

fn emit_vsel(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src1 - m::FP_BASE) as u8;
    let ry = (ins.base - m::FP_BASE) as u8;
    let nb = type_bytes(ms.ty, 8);
    let lt = lane_type(ms.ty);
    if (ms.aux & 2) != 0 && (nb == 64 || nb == 32 || nb == 16) {
        let eb = type_bytes(lt, 8);
        let ll = nb / 32;
        let (op, w) = if is_float(lt) {
            (0x65u32, lt == T_F64)
        } else if eb <= 2 {
            (0x66u32, eb == 2)
        } else {
            (0x64u32, eb == 8)
        };
        c.evex_k_rr(0x66, 2, op, w, ll, rd, ry, rx, 1, false);
        return true;
    }
    if (ms.aux & 4) != 0 && (nb == 16 || nb == 32) {
        if (rd | rx | ry) < 16 {
            c.vex_rr(0x66, 3, 0x02, false, nb == 32, rd, ry, rx);
            c.byte(ms.imm0 as u32);
            return true;
        }
        c.mov_ri(SG1, ms.imm0);
        c.kmov_kr(nb / 4, 1, SG1);
        c.evex_k_rr(0x66, 2, 0x64, false, nb / 32, rd, ry, rx, 1, false);
        return true;
    }
    let rm = (ins.src0 - m::FP_BASE) as u8;
    if nb == 64 || cfg.cpu.vector == 64 && (rd | rx | ry | rm) >= 16 {
        copy_vec(c, nb, rd, rm);
        c.evex_k_rr(0x66, 3, 0x25, true, nb / 32, rd, rx, ry, 0, false);
        c.byte(0xCA);
        return true;
    }
    let is_lmask = (ms.aux & 1) != 0;
    if (nb == 32 || cfg.avx) && is_lmask {
        let opc: u32 = ast::pick(lt == T_F32, 0x4Au32, ast::pick(lt == T_F64, 0x4Bu32, 0x4Cu32));
        c.vex_rr(0x66, 3, opc, false, nb == 32, rd, ry, rx);
        c.byte((rm as u32 & 15) << 4);
        return true;
    }
    if nb == 32 || cfg.avx {
        c.vex_rr(0x66, 1, 0xEF, false, nb == 32, SV0, rx, ry);
        c.vex_rr(0x66, 1, 0xDB, false, nb == 32, SV0, SV0, rm);
        c.vex_rr(0x66, 1, 0xEF, false, nb == 32, rd, ry, SV0);
        return true;
    }
    c.vmov(SV0, rx);
    c.sse_rr(0x66, 0x0FEF, SV0, ry);
    c.sse_rr(0x66, 0x0FDB, SV0, rm);
    if rd != ry {
        c.vmov(rd, ry);
    }
    c.sse_rr(0x66, 0x0FEF, rd, SV0);
    return true;
}

fn emit_splat(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let lt = lane_type(ms.ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(ms.ty, 8);
    let fl = is_float(lt);
    if nb == 64 {
        if fl {
            c.evex_rr(0x66, 2, 0x18 + (lt == T_F64) as u32, lt == T_F64, rd, 0, (ins.src0 - m::FP_BASE) as u8);
        } else {
            let ops: [u32; 4] = [0x7A, 0x7B, 0x7C, 0x7C];
            c.evex_rr(0x66, 2, ops[eb.trailing_zeros()], eb == 8, rd, 0, ins.src0 as u8);
        }
        return true;
    }
    if cfg.cpu.vector == 64 && !fl {
        let gops: [u32; 4] = [0x7A, 0x7B, 0x7C, 0x7C];
        c.evex_r(0x66, 2, gops[eb.trailing_zeros()], eb == 8, nb / 32, rd, 0, ins.src0 as u8);
        return true;
    }
    if nb == 32 {
        if fl {
            c.vex_rr(0x66, 2, 0x18 + (lt == T_F64) as u32, false, true, rd, 0, (ins.src0 - m::FP_BASE) as u8);
        } else {
            let ops: [u32; 4] = [0x78, 0x79, 0x58, 0x59];
            c.vex_rr(0x66, 1, 0x6E, eb == 8, false, rd, 0, ins.src0 as u8);
            c.vex_rr(0x66, 2, ops[eb.trailing_zeros()], false, true, rd, 0, rd);
        }
        return true;
    }
    if fl {
        let rs = (ins.src0 - m::FP_BASE) as u8;
        if cfg.cpu.vector >= 32 {
            if eb == 4 {
                c.vex_rr(0x66, 2, 0x18, false, false, rd, 0, rs);
            } else {
                c.vex_rr(0xF2, 1, 0x12, false, false, rd, 0, rs);
            }
            return true;
        }
        if rd != rs {
            c.vmov(rd, rs);
        }
        if eb == 8 {
            c.sse_rr(0x66, 0x0F14, rd, rd);
        } else {
            c.sse_rr(0, 0x0FC6, rd, rd);
            c.byte(0);
        }
        return true;
    }
    if cfg.cpu.vector >= 32 {
        let ops: [u32; 4] = [0x78, 0x79, 0x58, 0x59];
        c.vex_rr(0x66, 1, 0x6E, eb == 8, false, rd, 0, ins.src0 as u8);
        c.vex_rr(0x66, 2, ops[eb.trailing_zeros()], false, false, rd, 0, rd);
        return true;
    }
    c.movd_to_x(ast::pick(eb == 8, 8u32, 4u32), rd, ins.src0 as u8);
    if eb == 8 {
        c.sse_rr(0x66, 0x0F6C, rd, rd);
        return true;
    }
    if eb == 1 {
        c.sse_rr(0x66, 0x0F60, rd, rd);
    }
    if eb <= 2 {
        c.sse_rr(0xF2, 0x0F70, rd, rd);
        c.byte(0);
    }
    c.sse_rr(0x66, 0x0F70, rd, rd);
    c.byte(0);
    return true;
}

fn vlane_insert16(c: &mut x::Code, cfg: &m::MirCfg, rd: u8, rs: u8, lt: u8, eb: u32, k: u32) bool {
    if is_float(lt) {
        if lt == T_F32 && k == 0 {
            c.sse_rr(0xF3, 0x0F10, rd, rs);
            return true;
        }
        if lt == T_F32 && cfg.cpu.sse41 {
            c.sse_rr(0x66, 0x0F3A21, rd, rs);
            c.byte((k << 4) as u8);
            return true;
        }
        if lt == T_F64 {
            if k == 0 {
                c.sse_rr(0xF2, 0x0F10, rd, rs);
            } else {
                c.sse_rr(0x66, 0x0F14, rd, rs);
            }
            return true;
        }
        return false;
    }
    if eb == 1 {
        c.rr(0x66, 0x0F3A20, false, rd, rs, false);
    } else if eb == 2 {
        c.rr(0x66, 0x0FC4, false, rd, rs, false);
    } else if eb == 4 {
        c.rr(0x66, 0x0F3A22, false, rd, rs, false);
    } else {
        c.rr(0x66, 0x0F3A22, true, rd, rs, false);
    }
    c.byte(k & 0xFF);
    return true;
}

fn emit_vinsert(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let ra = (ins.src0 - m::FP_BASE) as u8;
    let k = ms.aux;
    let lt = lane_type(ms.ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(ms.ty, 8);
    let fl = is_float(lt);
    let mut rs = if fl {
        (ins.src1 - m::FP_BASE) as u8
    } else {
        ins.src1 as u8
    };
    if nb > 16 {
        copy_vec(c, nb, rd, ra);
        let chunk = k * eb / 16;
        let lk = k - chunk * (16 / eb);
        if chunk == 0 {
            if nb == 64 {
                c.evex_r(0x66, 1, 0x6F, true, 0, SV0, 0, rd);
            } else {
                c.vmov(SV0, rd);
            }
        } else if nb == 32 {
            c.vex_rr(0x66, 3, 0x39, false, true, rd, 0, SV0);
            c.byte(chunk as u8);
        } else {
            c.evex_mr_reg(0x66, 3, 0x39, false, 2, rd, 0, SV0, 0, false);
            c.byte(chunk as u8);
        }
        if fl && rs >= 16 {
            c.evex_r(0x66, 1, 0x6F, true, 0, SV1, 0, rs);
            rs = SV1;
        }
        if !vlane_insert16(c, cfg, SV0, rs, lt, eb, lk) {
            return false;
        }
        if nb == 32 {
            c.vex_rr(0x66, 3, 0x38, false, true, rd, rd, SV0);
            c.byte(chunk as u8);
        } else {
            c.evex_r(0x66, 3, 0x38, false, 2, rd, rd, SV0);
            c.byte(chunk as u8);
        }
        return true;
    }
    if rd != ra {
        c.vmov(rd, ra);
    }
    return vlane_insert16(c, cfg, rd, rs, lt, eb, k);
}

fn emit_vextract(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let mut rv = (ins.src0 - m::FP_BASE) as u8;
    let nb = type_bytes(ms.src_ty, 8);
    if is_vec(ms.ty) {
        let rd = (ins.dst - m::FP_BASE) as u8;
        let fl = is_float(lane_type(ms.src_ty));
        let opc: u32 = ast::pick(fl, 0x19u32, 0x39u32);
        let chunk = ms.aux as u8;
        if nb == 32 {
            c.vex_rr(0x66, 3, opc, false, true, rv, 0, rd);
            c.byte(chunk);
            return true;
        }
        if nb == 64 {
            c.evex_mr_reg(0x66, 3, opc, false, 2, rv, 0, rd, 0, false);
            c.byte(chunk);
            return true;
        }
        return false;
    }
    let lt = ms.ty;
    let eb = type_bytes(lt, 8);
    let mut k = ms.aux;
    let fl = is_float(lt);
    if nb > 16 {
        let chunk = k * eb / 16;
        k -= chunk * (16 / eb);
        if chunk != 0 {
            let opc: u32 = ast::pick(fl, 0x19u32, 0x39u32);
            if nb == 32 {
                c.vex_rr(0x66, 3, opc, false, true, rv, 0, SV0);
                c.byte(chunk as u8);
            } else {
                c.evex_mr_reg(0x66, 3, opc, false, 2, rv, 0, SV0, 0, false);
                c.byte(chunk as u8);
            }
            rv = SV0;
        } else if nb == 64 && rv >= 16 {
            c.evex_r(0x66, 1, 0x6F, true, 0, SV0, 0, rv);
            rv = SV0;
        }
    }
    if fl {
        let rd = (ins.dst - m::FP_BASE) as u8;
        let out = ast::pick(rd >= 16, SV0, rd);
        if k == 0 {
            if out != rv {
                c.vmov(out, rv);
            }
        } else {
            let imm = if eb == 8 {
                2 * k | 2 * k + 1 << 2
            } else {
                k
            };
            shuf(c, cfg.avx, 0x66, out, rv, imm);
        }
        if rd >= 16 {
            c.evex_r(0x66, 1, 0x6F, true, 0, rd, 0, out);
        }
        return true;
    }
    let rd = ins.dst as u8;
    if eb == 2 {
        c.rr(0x66, 0x0FC5, false, rd, rv, false);
        c.byte(k & 0xFF);
        return true;
    }
    if eb == 1 && cfg.cpu.sse41 {
        c.rr(0x66, 0x0F3A14, false, rv, rd, false);
        c.byte(k & 0xFF);
        return true;
    }
    if k == 0 && (eb == 4 || eb == 8) {
        c.movd_from_x(eb, rd, rv);
        return true;
    }
    if cfg.cpu.sse41 && (eb == 4 || eb == 8) {
        c.rr(0x66, 0x0F3A16, eb == 8, rv, rd, false);
        c.byte(k & 0xFF);
        return true;
    }
    let imm = if eb == 8 {
        2 * k | 2 * k + 1 << 2
    } else {
        k
    };
    shuf(c, cfg.avx, 0x66, SV0, rv, imm);
    c.movd_from_x(eb, rd, SV0);
    return true;
}

fn emit_vzip(ms: &m::MirSimd, ins: &m::MInst, cr: &mut place::Core, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let ry = (ins.src1 - m::FP_BASE) as u8;
    let eb = type_bytes(lane_type(ms.ty), 8);
    let nb = type_bytes(ms.ty, 8);
    let hi = ms.aux != 0;
    let mut opc: u32 = 0x6C;
    if eb < 8 {
        opc = 0x60 + eb.trailing_zeros() as u32;
    }
    if hi && nb != 8 {
        opc += ast::pick(eb == 8, 1u32, 8u32);
    }
    if nb == 64 {
        let tab = if hi {
            cr.const_sym("__sc_tab.", [4u64, 4, 5, 5, 6, 6, 7, 7])
        } else {
            cr.const_sym("__sc_tab.", [0u64, 0, 1, 1, 2, 2, 3, 3])
        };
        c.vload(64, SV1, x::rip());
        reloc_rip(cr, c, x::R_PC32, tab, 0);
        c.evex_rr(0x66, 2, 0x36, true, SV0, SV1, ry);
        c.evex_rr(0x66, 2, 0x36, true, rd, SV1, rx);
        let lopc: u32 = if eb < 8 {
            0x60 + eb.trailing_zeros() as u32
        } else {
            0x6C
        };
        c.evex_rr(0x66, 1, lopc, eb == 8, rd, rd, SV0);
        return true;
    }
    if nb == 32 {
        c.vex_rr(0x66, 3, 0x00, true, true, SV0, 0, ry);
        c.byte(0xD8);
        c.vex_rr(0x66, 3, 0x00, true, true, rd, 0, rx);
        c.byte(0xD8);
        c.vex_rr(0x66, 1, opc, false, true, rd, rd, SV0);
        return true;
    }
    if cfg.avx && nb == 16 {
        c.vex_rr(0x66, 1, opc, false, false, rd, rx, ry);
        return true;
    }
    op3(c, 1, opc, false, 16, false, rd, rx, ry, SV0);
    if hi && nb == 8 {
        c.sse_rr(0x66, 0x0F73, 3, rd);
        c.byte(8);
    }
    return true;
}

fn emit_vunzip(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let ry = (ins.src1 - m::FP_BASE) as u8;
    let eb = type_bytes(lane_type(ms.ty), 8);
    let nb = type_bytes(ms.ty, 8);
    let odd = (ms.aux & 1) != 0;
    let mask_v = (ms.aux & 2) != 0;
    let sel: u32 = ast::pick(odd, 0xDD, 0x88);
    if nb == 64 {
        if eb == 4 {
            c.evex_rr(0, 1, 0xC6, false, rd, rx, ry);
            c.byte(sel);
        } else if eb == 8 {
            c.evex_rr(0x66, 1, 0x6C + odd as u32, true, rd, rx, ry);
        } else {
            let sh: u32 = ast::pick(eb == 1, 0x71, 0x72);
            for (r, a) in [(rd, rx), (SV0, ry)] {
                if odd {
                    c.evex_rr(0x66, 1, sh, false, 4, r, a);
                } else {
                    c.evex_rr(0x66, 1, sh, false, 6, r, a);
                    c.byte(eb * 8);
                    c.evex_rr(0x66, 1, sh, false, 4, r, r);
                }
                c.byte(eb * 8);
            }
            c.evex_rr(0x66, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, rd, rd, SV0);
        }
        c.evex_rr(0x66, 3, 0x00, true, rd, 0, rd);
        c.byte(0xD8);
        c.evex_rr(0x66, 3, 0x43, true, rd, rd, rd);
        c.byte(0xD8);
        return true;
    }
    if nb == 32 {
        if eb == 4 {
            c.vex_rr(0, 1, 0xC6, false, true, rd, rx, ry);
            c.byte(sel);
        } else if eb == 8 {
            c.vex_rr(0x66, 1, 0x6C + odd as u32, false, true, rd, rx, ry);
        } else if mask_v {
            c.vex_rr(0x66, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, true, rd, rx, ry);
        } else {
            let sh: u32 = ast::pick(eb == 1, 0x71, 0x72);
            for (r, a) in [(SV0, ry), (rd, rx)] {
                if odd {
                    c.vex_rr(0x66, 1, sh, false, true, 4, r, a);
                } else {
                    c.vex_rr(0x66, 1, sh, false, true, 6, r, a);
                    c.byte(eb * 8);
                    c.vex_rr(0x66, 1, sh, false, true, 4, r, r);
                }
                c.byte(eb * 8);
            }
            c.vex_rr(0x66, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, true, rd, rd, SV0);
        }
        c.vex_rr(0x66, 3, 0x00, true, true, rd, 0, rd);
        c.byte(0xD8);
        return true;
    }
    if eb >= 4 {
        if cfg.avx {
            if eb == 4 {
                c.vex_rr(0, 1, 0xC6, false, false, rd, rx, ry);
                c.byte(sel);
            } else {
                c.vex_rr(0x66, 1, 0x6C + odd as u32, false, false, rd, rx, ry);
            }
            return true;
        }
        if rd == ry && rd != rx {
            c.vmov(SV0, ry);
            c.vmov(rd, rx);
            if eb == 4 {
                c.sse_rr(0, 0x0FC6, rd, SV0);
                c.byte(sel);
            } else {
                c.sse_rr(0x66, 0x0F6C + odd as u32, rd, SV0);
            }
            return true;
        }
        if rd != rx {
            c.vmov(rd, rx);
        }
        if eb == 4 {
            c.sse_rr(0, 0x0FC6, rd, ry);
            c.byte(sel);
        } else {
            c.sse_rr(0x66, 0x0F6C + odd as u32, rd, ry);
        }
        return true;
    }
    if mask_v {
        op3(c, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, 16, cfg.avx, rd, rx, ry, SV0);
        return true;
    }
    if cfg.avx {
        let sh: u32 = ast::pick(eb == 1, 0x71, 0x72);
        for (r, a) in [(SV0, ry), (rd, rx)] {
            if odd {
                c.vex_rr(0x66, 1, sh, false, false, 4, r, a);
            } else {
                c.vex_rr(0x66, 1, sh, false, false, 6, r, a);
                c.byte(eb * 8);
                c.vex_rr(0x66, 1, sh, false, false, 4, r, r);
            }
            c.byte(eb * 8);
        }
        c.vex_rr(0x66, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, false, rd, rd, SV0);
        return true;
    }
    let sh: u32 = ast::pick(eb == 1, 0x0F71, 0x0F72);
    c.vmov(SV0, ry);
    if rd != rx {
        c.vmov(rd, rx);
    }
    for r in [rd, SV0] {
        if !odd {
            c.sse_rr(0x66, sh, 6, r);
            c.byte(eb * 8);
        }
        c.sse_rr(0x66, sh, 4, r);
        c.byte(eb * 8);
    }
    c.sse_rr(0x66, ast::pick(eb == 1, 0x0F63u32, 0x0F6Bu32), rd, SV0);
    return true;
}

fn emit_vconv_zmm(c: &mut x::Code, op: u8, cv_aux: u16, fb: u32, tb: u32, sb: u32, db: u32, rd: u8, rx: u8) {
    if op == O_SEXT || op == O_ZEXT {
        let base: u32 = if fb == 1 {
            0x20 + tb.trailing_zeros() as u32 - 1
        } else if fb == 2 {
            0x23 + tb.trailing_zeros() as u32 - 2
        } else {
            0x25
        };
        let z: u32 = ast::pick(op == O_ZEXT, 0x10, 0);
        c.evex_r(0x66, 2, base + z, false, db / 32, rd, 0, rx);
        return;
    }
    if op == O_TRUNC {
        let opc: u32 = if fb == 2 {
            0x30
        } else if fb == 4 {
            ast::pick(tb == 1, 0x31u32, 0x33u32)
        } else if tb == 1 {
            0x32
        } else if tb == 2 {
            0x34
        } else {
            0x35
        };
        c.evex_mr_reg(0xF3, 2, opc, false, sb / 32, rx, 0, rd, 0, false);
        return;
    }
    if op == O_FPEXT {
        c.evex_r(0, 1, 0x5A, false, db / 32, rd, 0, rx);
        return;
    }
    if op == O_FPTRUNC {
        c.evex_r(0x66, 1, 0x5A, true, sb / 32, rd, 0, rx);
        return;
    }
    if op == O_SITOFP {
        if fb == 4 && tb == 4 {
            c.evex_r(0, 1, 0x5B, false, db / 32, rd, 0, rx);
        } else if fb == 8 && tb == 4 {
            c.evex_r(0, 1, 0x5B, true, sb / 32, rd, 0, rx);
        } else {
            c.evex_r(0xF3, 1, 0xE6, fb == 8, db / 32, rd, 0, rx);
        }
        return;
    }
    if op == O_UITOFP {
        let pfx: u32 = ast::pick(tb == 4, 0xF2u32, 0xF3u32);
        let ll = ast::pick(fb == 8 && tb == 4, sb / 32, db / 32);
        c.evex_r(pfx, 1, 0x7A, fb == 8, ll, rd, 0, rx);
        return;
    }
    let sll = sb / 32;
    let dll = db / 32;
    let d = fb == 8;
    if op == O_FPTOSI {
        let (pfx, opc, w) = if fb == 4 {
            (0xF3u32, 0x5Bu32, false)
        } else if tb == 4 {
            (0x66u32, 0xE6u32, true)
        } else {
            (0x66u32, 0x7Au32, true)
        };
        if cv_aux == CV_UNCHECKED {
            c.evex_r(pfx, 1, opc, w, sll, rd, 0, rx);
            return;
        }
        c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, sll, 1, rx, rx);
        c.byte(7);
        c.evex_k_rr(pfx, 1, opc, w, sll, rd, 0, rx, 1, true);
        let bound = if tb == 8 {
            0x43E0000000000000u64
        } else if d {
            0x41E0000000000000u64
        } else {
            0x4F000000u64
        };
        splat_imm(c, true, sb.max(16), fb, SV0, bound);
        c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, sll, 1, rx, SV0);
        c.byte(0x0D);
        splat_imm(c, true, db.max(16), tb, SV0, ast::pick(tb == 8, 0x7FFFFFFFFFFFFFFFu64, 0x7FFFFFFFu64));
        c.evex_k_rr(0x66, 1, 0x6F, tb == 8, dll, rd, 0, SV0, 1, false);
        return;
    }
    let pfx: u32 = ast::pick(tb == 8, 0x66u32, 0u32);
    let cvt_ll = ast::pick(!d && tb == 8, dll, sll);
    if cv_aux == CV_UNCHECKED {
        c.evex_r(pfx, 1, 0x78, d, cvt_ll, rd, 0, rx);
        return;
    }
    c.evex_r(0x66, 1, 0xEF, false, sll, SV0, SV0, SV0);
    c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, sll, 1, rx, SV0);
    c.byte(0x0D);
    c.evex_k_rr(pfx, 1, 0x78, d, cvt_ll, rd, 0, rx, 1, true);
    let bound = if tb == 8 && d {
        0x43F0000000000000u64
    } else if tb == 8 {
        0x5F800000u64
    } else if d {
        0x41F0000000000000u64
    } else {
        0x4F800000u64
    };
    splat_imm(c, true, sb.max(16), fb, SV0, bound);
    c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, sll, 1, rx, SV0);
    c.byte(0x0D);
    splat_imm(c, true, db.max(16), tb, SV0, ast::pick(tb == 8, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFu64));
    c.evex_k_rr(0x66, 1, 0x6F, tb == 8, dll, rd, 0, SV0, 1, false);
}

// Emit elementwise vector conversions (`sext`, `zext`, `trunc`, int<->float,
// `fpext`, `fptrunc`, and saturating/checked float-to-int clamps) across
// AVX-512, AVX2 (256-bit), and SSE2/SSE4.1 (128-bit). `ms.aux` packs the op,
// conversion flags (`CV_UNCHECKED`), mask-truncation hint (`bit 24`), and
// two-source pack-to-i8 idiom (`bit 25`).
fn emit_vconv(ms: &m::MirSimd, ins: &m::MInst, cr: &mut place::Core, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    // Bit 25: fused 2x32-bit -> i8 pack with cross-lane `vpermd` fixup.
    if (ms.aux >> 25 & 1) != 0 {
        let ry = (ins.src1 - m::FP_BASE) as u8;
        c.vex_rr(0x66, 1, 0x6B, false, true, SV0, rx, ry);
        c.vex_rr(0x66, 1, 0x63, false, true, SV0, SV0, SV0);
        let k = cr.const_sym("__sc_tab.", [0x00000004_00000000u64, 0x00000005_00000001u64, 0u64, 0u64]);
        c.vload(32, SV1, x::rip());
        reloc_rip(cr, c, x::R_PC32, k, 0);
        c.vex_rr(0x66, 2, 0x36, false, true, rd, SV1, SV0);
        return true;
    }
    let op = (ms.aux & 0xFF) as u8;
    let cv_aux = (ms.aux >> 8 & 0xFFFF) as u16;
    let is_lmask = (ms.aux >> 24 & 1) != 0;
    let fb = type_bytes(lane_type(ms.src_ty), 8);
    let tb = type_bytes(lane_type(ms.ty), 8);
    let sb = type_bytes(ms.src_ty, 8);
    let db = type_bytes(ms.ty, 8);
    if cfg.cpu.vector == 64 {
        emit_vconv_zmm(c, op, cv_aux, fb, tb, sb, db, rd, rx);
        return true;
    }
    let lg = fb.trailing_zeros() as u32;
    // 256-bit AVX/AVX2 conversion sequences (crossing 128-bit lanes via `vpermq`/`vextracti128`).
    if db == 32 || sb == 32 {
        if op == O_SEXT || op == O_ZEXT {
            let z: u32 = ast::pick(op == O_ZEXT, 0x10, 0);
            let w: u32 = if fb == 1 {
                0x20 + tb.trailing_zeros() as u32 - 1
            } else if fb == 2 {
                0x23 + tb.trailing_zeros() as u32 - 2
            } else {
                0x25
            };
            c.vex_rr(0x66, 2, w + z, false, true, rd, 0, rx);
        } else if op == O_TRUNC {
            if fb == 8 {
                c.vex_rr(0x66, 1, 0x70, false, true, rd, 0, rx);
                c.byte(0x08);
            } else if is_lmask {
                c.vex_rr(0x66, 1, ast::pick(fb == 2, 0x63u32, 0x6Bu32), false, true, rd, rx, rx);
            } else {
                let sh: u32 = ast::pick(fb == 2, 0x71, 0x72);
                c.vex_rr(0x66, 1, sh, false, true, 6, rd, rx);
                c.byte(tb * 8);
                c.vex_rr(0x66, 1, sh, false, true, 4, rd, rd);
                c.byte(tb * 8);
                c.vex_rr(0x66, 1, ast::pick(fb == 2, 0x63u32, 0x6Bu32), false, true, rd, rd, rd);
            }
            c.vex_rr(0x66, 3, 0x00, true, true, rd, 0, rd);
            c.byte(0x08);
        } else if op == O_SITOFP && fb == 4 && tb == 4 {
            c.vex_rr(0, 1, 0x5B, false, true, rd, 0, rx);
        } else if op == O_SITOFP && fb == 4 && tb == 8 {
            c.vex_rr(0xF3, 1, 0xE6, false, true, rd, 0, rx);
        } else if op == O_UITOFP && fb == 4 && tb == 4 {
            c.vex_rr(0x66, 1, 0x72, false, true, 6, SV0, rx);
            c.byte(16);
            c.vex_rr(0x66, 1, 0x72, false, true, 2, SV0, SV0);
            c.byte(16);
            c.vex_rr(0x66, 1, 0x72, false, true, 2, SV1, rx);
            c.byte(16);
            c.vex_rr(0, 1, 0x5B, false, true, rd, 0, SV1);
            splat_imm(c, false, 32, 4, SV1, 0x47800000);
            c.vex_rr(0, 1, 0x59, false, true, rd, rd, SV1);
            c.vex_rr(0, 1, 0x5B, false, true, SV0, 0, SV0);
            c.vex_rr(0, 1, 0x58, false, true, rd, rd, SV0);
        } else if op == O_UITOFP && fb == 4 && tb == 8 {
            c.vex_rr(0x66, 2, 0x35, false, true, rd, 0, rx);
            splat_imm(c, false, 32, 8, SV0, 0x4330000000000000);
            c.vex_rr(0x66, 1, 0xEB, false, true, rd, rd, SV0);
            c.vex_rr(0x66, 1, 0x5C, false, true, rd, rd, SV0);
        } else if (op == O_SITOFP || op == O_UITOFP) && fb == 8 && tb == 8 {
            let mut src = rx;
            if op == O_SITOFP {
                splat_imm(c, false, 32, 8, SV1, 0x8000000000000000);
                c.vex_rr(0x66, 1, 0xEF, false, true, rd, rx, SV1);
                src = rd;
            }
            splat_imm(c, false, 32, 8, SV1, 0x00000000FFFFFFFF);
            c.vex_rr(0x66, 1, 0xDB, false, true, SV0, src, SV1);
            c.vex_rr(0x66, 1, 0x73, false, true, 2, rd, src);
            c.byte(32);
            splat_imm(c, false, 32, 8, SV1, 0x4330000000000000);
            c.vex_rr(0x66, 1, 0xEB, false, true, SV0, SV0, SV1);
            splat_imm(c, false, 32, 8, SV1, 0x4530000000000000);
            c.vex_rr(0x66, 1, 0xEB, false, true, rd, rd, SV1);
            splat_imm(c, false, 32, 8, SV1, ast::pick(op == O_SITOFP, 0x4530000080100000u64, 0x4530000000100000u64));
            c.vex_rr(0x66, 1, 0x5C, false, true, rd, rd, SV1);
            c.vex_rr(0x66, 1, 0x58, false, true, rd, rd, SV0);
        } else if op == O_FPEXT {
            c.vex_rr(0, 1, 0x5A, false, true, rd, 0, rx);
        } else if op == O_FPTRUNC {
            c.vex_rr(0x66, 1, 0x5A, false, true, rd, 0, rx);
        } else if op == O_FPTOSI && fb == 4 {
            c.vex_rr(0xF3, 1, 0x5B, false, true, rd, 0, rx);
            if cv_aux != CV_UNCHECKED {
                splat_imm(c, false, 32, 4, SV0, 0x4F000000);
                c.vex_rr(0, 1, 0xC2, false, true, SV0, SV0, rx);
                c.byte(2);
                c.vex_rr(0, 1, 0x57, false, true, rd, rd, SV0);
                c.vex_rr(0, 1, 0xC2, false, true, SV0, rx, rx);
                c.byte(7);
                c.vex_rr(0, 1, 0x54, false, true, rd, rd, SV0);
            }
        } else if op == O_FPTOSI && fb == 8 {
            if cv_aux == CV_UNCHECKED {
                c.vex_rr(0x66, 1, 0xE6, false, true, rd, 0, rx);
            } else {
                c.vex_rr(0x66, 1, 0xC2, false, true, SV0, rx, rx);
                c.byte(7);
                c.vex_rr(0x66, 1, 0x54, false, true, SV1, rx, SV0);
                splat_imm(c, false, 32, 8, SV0, 0xC1E0000000000000);
                c.vex_rr(0x66, 1, 0x5F, false, true, SV1, SV1, SV0);
                splat_imm(c, false, 32, 8, SV0, 0x41DFFFFFFFC00000);
                c.vex_rr(0x66, 1, 0x5D, false, true, SV1, SV1, SV0);
                c.vex_rr(0x66, 1, 0xE6, false, true, rd, 0, SV1);
            }
        } else if op == O_FPTOUI && fb == 4 {
            if cv_aux == CV_UNCHECKED {
                splat_imm(c, false, 32, 4, SV0, 0x4F000000);
                c.vex_rr(0, 1, 0xC2, false, true, SV1, SV0, rx);
                c.byte(2);
                c.vex_rr(0, 1, 0x54, false, true, SV0, SV0, SV1);
                c.vex_rr(0, 1, 0x5C, false, true, SV2, rx, SV0);
                c.vex_rr(0xF3, 1, 0x5B, false, true, rd, 0, SV2);
                c.vex_rr(0x66, 1, 0x72, false, true, 6, SV1, SV1);
                c.byte(31);
                c.vex_rr(0x66, 1, 0xEF, false, true, rd, rd, SV1);
            } else {
                c.vex_rr(0x66, 1, 0xEF, false, true, SV0, SV0, SV0);
                c.vex_rr(0, 1, 0x5F, false, true, SV1, rx, SV0);
                splat_imm(c, false, 32, 4, SV0, 0x4F000000);
                c.vex_rr(0, 1, 0xC2, false, true, SV2, SV0, SV1);
                c.byte(2);
                c.vex_rr(0, 1, 0x54, false, true, SV0, SV0, SV2);
                c.vex_rr(0, 1, 0x5C, false, true, SV0, SV1, SV0);
                c.vex_rr(0xF3, 1, 0x5B, false, true, rd, 0, SV0);
                c.vex_rr(0x66, 1, 0x72, false, true, 6, SV2, SV2);
                c.byte(31);
                c.vex_rr(0x66, 1, 0xEF, false, true, rd, rd, SV2);
                splat_imm(c, false, 32, 4, SV0, 0x4F800000);
                c.vex_rr(0, 1, 0xC2, false, true, SV0, SV0, SV1);
                c.byte(2);
                c.vex_rr(0x66, 1, 0xEB, false, true, rd, rd, SV0);
            }
        } else {
            let mut src = rx;
            if cv_aux != CV_UNCHECKED {
                c.vex_rr(0x66, 1, 0xEF, false, true, SV0, SV0, SV0);
                c.vex_rr(0x66, 1, 0x5F, false, true, SV2, rx, SV0);
                splat_imm(c, false, 32, 8, SV0, 0x41EFFFFFFFE00000);
                c.vex_rr(0x66, 1, 0x5D, false, true, SV2, SV2, SV0);
                src = SV2;
            }
            splat_imm(c, false, 32, 8, SV0, 0x41E0000000000000);
            c.vex_rr(0x66, 1, 0xC2, false, true, SV1, SV0, src);
            c.byte(2);
            c.vex_rr(0x66, 1, 0x54, false, true, SV0, SV0, SV1);
            c.vex_rr(0x66, 1, 0x5C, false, true, SV2, src, SV0);
            c.vex_rr(0x66, 1, 0xE6, false, true, rd, 0, SV2);
            c.vex_rr(0x66, 1, 0x70, false, true, SV1, 0, SV1);
            c.byte(0x08);
            c.vex_rr(0x66, 3, 0x00, true, true, SV1, 0, SV1);
            c.byte(0x08);
            c.vex_rr(0x66, 1, 0x72, false, false, 6, SV1, SV1);
            c.byte(31);
            c.vex_rr(0x66, 1, 0xEF, false, false, rd, rd, SV1);
        }
        return true;
    }
    // 128-bit SSE2/SSE4.1 conversion sequences (fall back to unpack/shift emulation
    // when SSE4.1 `pmovsx`/`pmovzx` is absent).
    if op == O_SEXT && tb == 2 * fb && is_lmask {
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.sse_rr(0x66, 0x0F60 + lg, rd, rd);
    } else if (op == O_SEXT || op == O_ZEXT) && cfg.cpu.sse41 {
        let base: u32 = if fb == 1 {
            0x20 + tb.trailing_zeros() as u32 - 1
        } else if fb == 2 {
            0x23 + tb.trailing_zeros() as u32 - 2
        } else {
            0x25
        };
        let z: u32 = ast::pick(op == O_ZEXT, 0x10, 0);
        c.sse_rr(0x66, 0x0F3800 + base + z, rd, rx);
    } else if op == O_SEXT || op == O_ZEXT {
        c.sse_rr(0x66, 0x0FEF, SV0, SV0);
        if op == O_SEXT {
            c.sse_rr(0x66, 0x0F64 + lg, SV0, rx);
        }
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.sse_rr(0x66, 0x0F60 + lg, rd, SV0);
    } else if op == O_TRUNC && fb == 8 {
        c.sse_rr(0x66, 0x0F70, rd, rx);
        c.byte(0x08);
    } else if op == O_TRUNC && is_lmask {
        op3(c, 1, ast::pick(tb == 1, 0x63u32, 0x6Bu32), false, 16, cfg.avx, rd, rx, rx, SV0);
    } else if op == O_TRUNC {
        let sh: u32 = ast::pick(fb == 2, 0x0F71, 0x0F72);
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.sse_rr(0x66, sh, 6, rd);
        c.byte(tb * 8);
        c.sse_rr(0x66, sh, 4, rd);
        c.byte(tb * 8);
        c.sse_rr(0x66, ast::pick(fb == 2, 0x0F63u32, 0x0F6Bu32), rd, rd);
    } else if op == O_SITOFP && fb == 4 && tb == 4 {
        c.sse_rr(0, 0x0F5B, rd, rx);
    } else if op == O_SITOFP && fb == 4 && tb == 8 {
        c.sse_rr(0xF3, 0x0FE6, rd, rx);
    } else if op == O_UITOFP && fb == 4 && tb == 4 {
        c.vmov(SV0, rx);
        c.sse_rr(0x66, 0x0F72, 6, SV0);
        c.byte(16);
        c.sse_rr(0x66, 0x0F72, 2, SV0);
        c.byte(16);
        c.vmov(SV1, rx);
        c.sse_rr(0x66, 0x0F72, 2, SV1);
        c.byte(16);
        c.sse_rr(0, 0x0F5B, rd, SV1);
        splat_imm(c, false, 16, 4, SV1, 0x47800000);
        c.sse_rr(0, 0x0F59, rd, SV1);
        c.sse_rr(0, 0x0F5B, SV0, SV0);
        c.sse_rr(0, 0x0F58, rd, SV0);
    } else if op == O_UITOFP && fb == 4 && tb == 8 {
        if cfg.cpu.sse41 {
            c.sse_rr(0x66, 0x0F3835, rd, rx);
        } else {
            c.sse_rr(0x66, 0x0FEF, SV0, SV0);
            c.vmov(rd, rx);
            c.sse_rr(0x66, 0x0F62, rd, SV0);
        }
        splat_imm(c, false, 16, 8, SV0, 0x4330000000000000);
        c.sse_rr(0x66, 0x0FEB, rd, SV0);
        c.sse_rr(0x66, 0x0F5C, rd, SV0);
    } else if (op == O_SITOFP || op == O_UITOFP) && fb == 8 && tb == 8 {
        c.vmov(rd, rx);
        if op == O_SITOFP {
            splat_imm(c, false, 16, 8, SV1, 0x8000000000000000);
            c.sse_rr(0x66, 0x0FEF, rd, SV1);
        }
        c.vmov(SV0, rd);
        c.sse_rr(0x66, 0x0F73, 2, rd);
        c.byte(32);
        splat_imm(c, false, 16, 8, SV1, 0x00000000FFFFFFFF);
        c.sse_rr(0x66, 0x0FDB, SV0, SV1);
        splat_imm(c, false, 16, 8, SV1, 0x4330000000000000);
        c.sse_rr(0x66, 0x0FEB, SV0, SV1);
        splat_imm(c, false, 16, 8, SV1, 0x4530000000000000);
        c.sse_rr(0x66, 0x0FEB, rd, SV1);
        splat_imm(c, false, 16, 8, SV1, ast::pick(op == O_SITOFP, 0x4530000080100000u64, 0x4530000000100000u64));
        c.sse_rr(0x66, 0x0F5C, rd, SV1);
        c.sse_rr(0x66, 0x0F58, rd, SV0);
    } else if op == O_FPEXT {
        c.sse_rr(0, 0x0F5A, rd, rx);
    } else if op == O_FPTRUNC {
        c.sse_rr(0x66, 0x0F5A, rd, rx);
    } else if op == O_FPTOSI && fb == 4 {
        c.sse_rr(0xF3, 0x0F5B, rd, rx);
        if cv_aux != CV_UNCHECKED {
            splat_imm(c, false, 16, 4, SV0, 0x4F000000);
            c.sse_rr(0, 0x0FC2, SV0, rx);
            c.byte(2);
            c.sse_rr(0x66, 0x0FEF, rd, SV0);
            c.vmov(SV0, rx);
            c.sse_rr(0, 0x0FC2, SV0, SV0);
            c.byte(7);
            c.sse_rr(0x66, 0x0FDB, rd, SV0);
        }
    } else if op == O_FPTOSI && fb == 8 {
        if cv_aux == CV_UNCHECKED {
            c.sse_rr(0x66, 0x0FE6, rd, rx);
        } else {
            c.vmov(SV0, rx);
            c.sse_rr(0x66, 0x0FC2, SV0, rx);
            c.byte(7);
            c.vmov(SV1, rx);
            c.sse_rr(0x66, 0x0F54, SV1, SV0);
            splat_imm(c, false, 16, 8, SV0, 0xC1E0000000000000);
            c.sse_rr(0x66, 0x0F5F, SV1, SV0);
            splat_imm(c, false, 16, 8, SV0, 0x41DFFFFFFFC00000);
            c.sse_rr(0x66, 0x0F5D, SV1, SV0);
            c.sse_rr(0x66, 0x0FE6, rd, SV1);
        }
    } else if op == O_FPTOUI && fb == 4 {
        if cv_aux == CV_UNCHECKED {
            splat_imm(c, false, 16, 4, SV0, 0x4F000000);
            c.vmov(SV1, SV0);
            c.sse_rr(0, 0x0FC2, SV1, rx);
            c.byte(2);
            c.sse_rr(0, 0x0F54, SV0, SV1);
            c.vmov(SV2, rx);
            c.sse_rr(0, 0x0F5C, SV2, SV0);
            c.sse_rr(0xF3, 0x0F5B, rd, SV2);
            c.sse_rr(0x66, 0x0F72, 6, SV1);
            c.byte(31);
            c.sse_rr(0x66, 0x0FEF, rd, SV1);
        } else {
            c.sse_rr(0x66, 0x0FEF, SV0, SV0);
            c.vmov(SV1, rx);
            c.sse_rr(0, 0x0F5F, SV1, SV0);
            splat_imm(c, false, 16, 4, SV0, 0x4F000000);
            c.vmov(SV2, SV0);
            c.sse_rr(0, 0x0FC2, SV2, SV1);
            c.byte(2);
            c.sse_rr(0, 0x0F54, SV0, SV2);
            c.vmov(rd, SV1);
            c.sse_rr(0, 0x0F5C, rd, SV0);
            c.sse_rr(0xF3, 0x0F5B, rd, rd);
            c.sse_rr(0x66, 0x0F72, 6, SV2);
            c.byte(31);
            c.sse_rr(0x66, 0x0FEF, rd, SV2);
            splat_imm(c, false, 16, 4, SV0, 0x4F800000);
            c.sse_rr(0, 0x0FC2, SV0, SV1);
            c.byte(2);
            c.sse_rr(0x66, 0x0FEB, rd, SV0);
        }
    } else {
        c.vmov(SV2, rx);
        if cv_aux != CV_UNCHECKED {
            c.sse_rr(0x66, 0x0FEF, SV0, SV0);
            c.sse_rr(0x66, 0x0F5F, SV2, SV0);
            splat_imm(c, false, 16, 8, SV0, 0x41EFFFFFFFE00000);
            c.sse_rr(0x66, 0x0F5D, SV2, SV0);
        }
        splat_imm(c, false, 16, 8, SV0, 0x41E0000000000000);
        c.vmov(SV1, SV0);
        c.sse_rr(0x66, 0x0FC2, SV1, SV2);
        c.byte(2);
        c.sse_rr(0x66, 0x0F54, SV0, SV1);
        c.sse_rr(0x66, 0x0F5C, SV2, SV0);
        c.sse_rr(0x66, 0x0FE6, rd, SV2);
        c.sse_rr(0x66, 0x0F70, SV1, SV1);
        c.byte(0x08);
        c.sse_rr(0x66, 0x0F72, 6, SV1);
        c.byte(31);
        c.sse_rr(0x66, 0x0FEF, rd, SV1);
    }
    return true;
}

fn emit_vsumw(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let nb = type_bytes(ms.ty, 8);
    let zero_acc = (ms.aux & 1) != 0;
    let has_diff = (ms.aux & 2) != 0;
    if has_diff {
        let rx = (ins.src1 - m::FP_BASE) as u8;
        let ry = (ins.base - m::FP_BASE) as u8;
        let rs = ast::pick(zero_acc, rd, SV0);
        op3(c, 1, 0xF6, false, nb, cfg.avx, rs, rx, ry, SV1);
        if !zero_acc {
            let ra = (ins.src0 - m::FP_BASE) as u8;
            op3(c, 1, 0xD4, true, nb, cfg.avx, rd, ra, SV0, SV1);
        }
        return true;
    }
    let rb = (ins.src1 - m::FP_BASE) as u8;
    if ins.base == m::NO_REG {
        if zero_acc {
            if rd == rb {
                c.sse_rr(0x66, 0x0FEF, SV0, SV0);
                c.sse_rr(0x66, 0x0FF6, SV0, rb);
                c.sse_rr(0, 0x0F28, rd, SV0);
            } else {
                c.sse_rr(0x66, 0x0FEF, rd, rd);
                c.sse_rr(0x66, 0x0FF6, rd, rb);
            }
            return true;
        }
        let ra = (ins.src0 - m::FP_BASE) as u8;
        let tmp = ast::pick(ra == SV0, SV1, SV0);
        let scr = ast::pick(ra == SV0, SV0, SV1);
        c.sse_rr(0x66, 0x0FEF, tmp, tmp);
        c.sse_rr(0x66, 0x0FF6, tmp, rb);
        op3(c, 1, 0xD4, true, nb, false, rd, ra, tmp, scr);
        return true;
    }
    let rz = (ins.base - m::FP_BASE) as u8;
    if zero_acc {
        op3(c, 1, 0xF6, false, nb, cfg.avx, rd, rz, rb, SV0);
        return true;
    }
    let ra = (ins.src0 - m::FP_BASE) as u8;
    let tmp = ast::pick(ra == SV0, SV1, SV0);
    let scr = ast::pick(ra == SV0, SV0, SV1);
    op3(c, 1, 0xF6, false, nb, cfg.avx, tmp, rz, rb, scr);
    op3(c, 1, 0xD4, true, nb, cfg.avx, rd, ra, tmp, scr);
    return true;
}

fn emit_vmulw(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let ry = (ins.src1 - m::FP_BASE) as u8;
    let nb = type_bytes(ms.ty, 8);
    let sg = (ms.aux & MULW_SIGNED as u32) != 0;
    let hi = (ms.aux & MULW_HIGH as u32) != 0;
    for k in 0..2usize {
        let src = ast::pick(k == 0, rx, ry);
        let dst = ast::pick(k == 0, SV0, SV1);
        if nb == 16 {
            c.sse_rr(0x66, 0x0F70, dst, src);
            c.byte(ast::pick(hi, 0xFAu32, 0x50u32));
            continue;
        }
        let mut from = src;
        if hi && nb == 32 {
            c.vex_rr(0x66, 3, 0x39, false, true, src, 0, dst);
            c.byte(1);
            from = dst;
        } else if hi {
            c.evex_rr(0x66, 3, 0x3B, true, src, 0, dst);
            c.byte(1);
            from = dst;
        }
        if nb == 32 {
            c.vex_rr(0x66, 2, 0x35, false, true, dst, 0, from);
        } else {
            c.evex_rr(0x66, 2, 0x35, false, dst, 0, from);
        }
    }
    op3(c, ast::pick(sg, 2u32, 1u32), ast::pick(sg, 0x28u32, 0xF4u32), true, nb, cfg.avx, rd, SV0, SV1, SV2);
    return true;
}

fn emit_vdot(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let ra = if ins.src0 != m::NO_REG {
        (ins.src0 - m::FP_BASE) as u8
    } else {
        0u8
    };
    let rb = (ins.src1 - m::FP_BASE) as u8;
    let rc = (ins.base - m::FP_BASE) as u8;
    let nb = type_bytes(ms.ty, 8);
    let eb = type_bytes(lane_type(ms.src_ty), 8);
    let sg = (ms.aux & 1) != 0;
    let zero_acc = (ms.aux & 2) != 0;
    let mode = ms.aux >> 8 & 3;
    if eb == 2 {
        if zero_acc {
            op3(c, 1, 0xF5, false, nb, cfg.avx, rd, rb, rc, SV0);
        } else {
            op3(c, 1, 0xF5, false, nb, cfg.avx, SV0, rb, rc, SV1);
            op3(c, 1, 0xFE, false, nb, cfg.avx, rd, ra, SV0, SV1);
        }
        return true;
    }
    if mode == 1 {
        copy_vec(c, nb, rd, ra);
        c.evex_r(0x66, 2, 0x50, false, nb / 32, rd, rb, rc);
        return true;
    }
    if mode == 2 {
        op3(c, 2, 0x04, false, nb, cfg.avx, SV0, rb, rc, SV2);
        if nb == 64 {
            c.vones(64, SV1);
        } else {
            op3(c, 1, 0x75, false, nb, cfg.avx, SV1, SV1, SV1, SV2);
        }
        vshr_w(c, nb, false, SV1, 15);
        if zero_acc {
            op3(c, 1, 0xF5, false, nb, cfg.avx, rd, SV0, SV1, SV2);
        } else {
            op3(c, 1, 0xF5, false, nb, cfg.avx, SV0, SV0, SV1, SV2);
            op3(c, 1, 0xFE, false, nb, cfg.avx, rd, ra, SV0, SV2);
        }
        return true;
    }
    op3(c, 1, 0x60, false, nb, cfg.avx, SV0, rb, rb, SV2);
    vshr_w(c, nb, sg, SV0, 8);
    op3(c, 1, 0x60, false, nb, cfg.avx, SV1, rc, rc, SV2);
    vshr_w(c, nb, sg, SV1, 8);
    op3(c, 1, 0xF5, false, nb, cfg.avx, SV0, SV0, SV1, SV2);
    op3(c, 1, 0x68, false, nb, cfg.avx, SV1, rb, rb, SV2);
    vshr_w(c, nb, sg, SV1, 8);
    op3(c, 1, 0x68, false, nb, cfg.avx, SV2, rc, rc, SV1);
    vshr_w(c, nb, sg, SV2, 8);
    op3(c, 1, 0xF5, false, nb, cfg.avx, SV1, SV1, SV2, SV0);
    if nb <= 32 {
        op3(c, 2, 0x02, false, nb, cfg.avx, SV0, SV0, SV1, SV2);
    } else {
        c.evex_rr(0, 1, 0xC6, false, SV2, SV0, SV1);
        c.byte(0x88);
        c.evex_rr(0, 1, 0xC6, false, SV0, SV0, SV1);
        c.byte(0xDD);
        op3(c, 1, 0xFE, false, nb, cfg.avx, SV0, SV0, SV2, SV1);
    }
    if zero_acc {
        copy_vec(c, nb, rd, SV0);
    } else {
        op3(c, 1, 0xFE, false, nb, cfg.avx, rd, ra, SV0, SV2);
    }
    return true;
}

fn emit_vop_mask(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = ins.dst as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let ry = if ins.src1 != m::NO_REG {
        (ins.src1 - m::FP_BASE) as u8
    } else {
        0u8
    };
    let cc = (ms.aux & 0xFF) as u8;
    let sg = (ms.aux >> 8 & 1) != 0;
    let vt = ms.src_ty;
    let lt = lane_type(vt);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(vt, 8);
    let fl = is_float(lt);
    if cfg.cpu.vector == 64 {
        let n = lanes(vt);
        let ll = nb / 32;
        if cc >= core::SIMD_CMP_EQ && cc <= core::SIMD_CMP_GE {
            emit_k1_cmp(c, simd_cond(cc, sg, fl), vt, rx, ry);
        } else {
            let d = lt == T_F64;
            if cc == core::SIMD_IS_SIGN_NEG {
                c.evex_cmp_k(0xF3, 2, 0x39, d, ll, 1, 0, rx);
            } else if cc == core::SIMD_IS_NAN {
                c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, ll, 1, rx, rx);
                c.byte(3);
            } else {
                let (ab, ib) = if d {
                    (0x7FFFFFFFFFFFFFFFu64, 0x7FF0000000000000u64)
                } else {
                    (0x7FFFFFFFu64, 0x7F800000u64)
                };
                splat_imm(c, true, nb.max(16), eb, SV0, ab);
                c.evex_r(0x66, 1, 0xDB, d, ll, SV1, rx, SV0);
                splat_imm(c, true, nb.max(16), eb, SV0, ib);
                c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, ll, 1, SV1, SV0);
                c.byte(ast::pick(cc == core::SIMD_IS_FINITE, 1u32, 0u32));
            }
        }
        c.kmov_rk(n, rd, 1);
        if nb < 16 {
            c.alu_ri(x::AND, 4, rd, ((1u32 << n) - 1) as i32);
        }
        return true;
    }
    if nb == 32 {
        let pd = (lt == T_F64) as u32 * 0x66;
        let mreg = if cc >= core::SIMD_CMP_EQ && cc <= core::SIMD_CMP_GE {
            emit_vcmp_reg(c, cfg, simd_cond(cc, sg, fl), vt, SV0, rx, ry);
            SV0
        } else if cc == core::SIMD_IS_SIGN_NEG {
            rx
        } else if cc == core::SIMD_IS_NAN {
            c.vex_rr(pd, 1, 0xC2, false, true, SV0, rx, rx);
            c.byte(3);
            SV0
        } else {
            let (ab, ib) = if pd != 0 {
                (0x7FFFFFFFFFFFFFFFu64, 0x7FF0000000000000u64)
            } else {
                (0x7FFFFFFFu64, 0x7F800000u64)
            };
            splat_imm(c, false, 32, eb, SV1, ab);
            c.vex_rr(pd, 1, 0x54, false, true, SV0, rx, SV1);
            splat_imm(c, false, 32, eb, SV1, ib);
            c.vex_rr(pd, 1, 0xC2, false, true, SV0, SV0, SV1);
            c.byte(ast::pick(cc == core::SIMD_IS_FINITE, 1u32, 0u32));
            SV0
        };
        if eb == 2 {
            c.vex_rr(0x66, 3, 0x39, false, true, mreg, 0, SV1);
            c.byte(1);
            c.vex_rr(0x66, 1, 0x63, false, false, SV0, mreg, SV1);
            c.vex_rr(0x66, 1, 0xD7, false, false, rd, 0, SV0);
        } else if eb == 1 {
            c.vex_rr(0x66, 1, 0xD7, false, true, rd, 0, mreg);
        } else {
            c.vex_rr(ast::pick(eb == 8, 0x66u32, 0u32), 1, 0x50, false, true, rd, 0, mreg);
        }
        return true;
    }
    let pd = (lt == T_F64) as u32 * 0x66;
    let mut mreg = SV0;
    if cc == core::SIMD_IS_SIGN_NEG {
        mreg = rx;
    } else if cc >= core::SIMD_CMP_EQ && cc <= core::SIMD_CMP_GE {
        emit_vcmp_reg(c, cfg, simd_cond(cc, sg, fl), vt, SV0, rx, ry);
    } else if cc == core::SIMD_IS_NAN {
        c.vmov(SV0, rx);
        c.sse_rr(pd, 0x0FC2, SV0, rx);
        c.byte(3);
    } else {
        let (ab, ib) = if pd != 0 {
            (0x7FFFFFFFFFFFFFFFu64, 0x7FF0000000000000u64)
        } else {
            (0x7FFFFFFF7FFFFFFFu64, 0x7F8000007F800000u64)
        };
        c.vmov(SV0, rx);
        splat64_reg(c, 16, SV1, ab);
        c.sse_rr(0, 0x0F54, SV0, SV1);
        splat64_reg(c, 16, SV1, ib);
        c.sse_rr(pd, 0x0FC2, SV0, SV1);
        c.byte(ast::pick(cc == core::SIMD_IS_FINITE, 1u32, 0u32));
    }
    if eb == 2 {
        c.vmov(SV1, mreg);
        c.sse_rr(0x66, 0x0F63, SV1, SV1);
        c.rr(0x66, 0x0FD7, false, rd, SV1, false);
    } else if eb == 1 {
        c.rr(0x66, 0x0FD7, false, rd, mreg, false);
    } else {
        c.rr(ast::pick(eb == 8, 0x66u32, 0u32), 0x0F50, false, rd, mreg, false);
    }
    let n = nb / eb;
    let all = if eb == 2 {
        8u32
    } else {
        16 / eb
    };
    if n < all {
        c.alu_ri(x::AND, 4, rd, ((1u32 << n) - 1) as i32);
    }
    return true;
}

fn emit_vop_choose(ms: &m::MirSimd, ins: &m::MInst, cr: &mut place::Core, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rm = ins.src0 as u8;
    let rx = (ins.src1 - m::FP_BASE) as u8;
    let ry = (ins.base - m::FP_BASE) as u8;
    let nb = type_bytes(ms.ty, 8);
    let eb = type_bytes(lane_type(ms.ty), 8);
    if cfg.cpu.vector == 64 {
        c.kmov_kr(lanes(ms.ty), 1, rm);
        let opc: u32 = ast::pick(eb <= 2, 0x66u32, 0x64u32);
        c.evex_k_rr(0x66, 2, opc, eb == 2 || eb == 8, nb / 32, rd, ry, rx, 1, false);
        return true;
    }
    if nb == 32 {
        expand_bitmask_avx2(cr, c, 32, eb, SV0, SV1, rm);
        c.vex_rr(0x66, 1, 0xEF, false, true, SV1, rx, ry);
        c.vex_rr(0x66, 1, 0xDB, false, true, SV1, SV1, SV0);
        c.vex_rr(0x66, 1, 0xEF, false, true, rd, SV1, ry);
        return true;
    }
    c.movd_to_x(4, SV0, rm);
    if eb == 1 {
        c.sse_rr(0x66, 0x0F60, SV0, SV0);
        c.sse_rr(0x66, 0x0F61, SV0, SV0);
        c.sse_rr(0x66, 0x0F70, SV0, SV0);
        c.byte(0x50);
    } else if eb == 2 {
        c.sse_rr(0xF2, 0x0F70, SV0, SV0);
        c.byte(0);
        c.sse_rr(0x66, 0x0F70, SV0, SV0);
        c.byte(0);
    } else {
        c.sse_rr(0x66, 0x0F70, SV0, SV0);
        c.byte(0);
    }
    let (w0, w1) = if eb == 8 {
        (1u64, 2u64)
    } else if eb == 4 {
        (0x0000000200000001u64, 0x0000000800000004u64)
    } else if eb == 2 {
        (0x0008000400020001u64, 0x0080004000200010u64)
    } else {
        (0x8040201008040201u64, 0x8040201008040201u64)
    };
    c.mov_ri(SG1, w0);
    c.movd_to_x(8, SV1, SG1);
    c.mov_ri(SG1, w1);
    c.movd_to_x(8, SV2, SG1);
    c.sse_rr(0x66, 0x0F6C, SV1, SV2);
    c.sse_rr(0x66, 0x0FDB, SV0, SV1);
    let k = if eb == 8 {
        2u32
    } else {
        eb.trailing_zeros() as u32
    };
    c.sse_rr(0x66, 0x0F74 + k, SV0, SV1);
    if eb == 8 {
        c.sse_rr(0x66, 0x0F70, SV0, SV0);
        c.byte(0xA0);
    }
    c.vmov(SV1, rx);
    c.sse_rr(0x66, 0x0FEF, SV1, ry);
    c.sse_rr(0x66, 0x0FDB, SV1, SV0);
    if rd != ry {
        c.vmov(rd, ry);
    }
    c.sse_rr(0x66, 0x0FEF, rd, SV1);
    return true;
}

// Emit IEEE-754 `minNum`/`maxNum` into `SV0` from `rx` and `SV1` (`nb` in {16, 32}),
// preserving `rx` when `rx != SV0` and handling NaNs (non-NaN wins) and `-0.0` vs `+0.0`.
fn emit_fminmax_num(c: &mut x::Code, nb: u32, cfg: &m::MirCfg, dd: bool, is_min: bool, rx: u8) {
    let pfx = dd as u32 * 0x66;
    let opc = ast::pick(is_min, 0x5Du32, 0x5Fu32);
    if cfg.avx {
        let ymm = nb == 32;
        c.vex_rr(pfx, 1, opc, false, ymm, SV2, rx, SV1);
        c.vex_rr(pfx, 1, opc, false, ymm, SV1, SV1, rx);
        c.vex_rr(pfx, 1, 0xC2, false, ymm, SV0, SV2, SV2);
        c.byte(3);
        c.vex_rr(0x66, 3, 0x4A + dd as u32, false, ymm, SV0, SV2, SV1);
        c.byte(SV0 << 4);
        c.vex_rr(pfx, 1, 0xC2, false, ymm, SV2, SV1, SV1);
        c.byte(ast::pick(is_min, 7u32, 3));
        c.vex_rr(pfx, 1, ast::pick(is_min, 0x54u32, 0x56), false, ymm, SV1, SV1, SV2);
        c.vex_rr(pfx, 1, ast::pick(is_min, 0x56u32, 0x54), false, ymm, SV0, SV0, SV1);
        return;
    }
    c.vmov(SV2, rx);
    c.sse_rr(pfx, 0x0F00 | opc, SV2, SV1);
    c.sse_rr(pfx, 0x0F00 | opc, SV1, rx);
    c.vmov(SV0, SV2);
    c.sse_rr(pfx, 0x0FC2, SV0, SV0);
    c.byte(7);
    c.sse_rr(pfx, 0x0F54, SV2, SV0);
    c.sse_rr(pfx, 0x0F55, SV0, SV1);
    c.sse_rr(pfx, 0x0F56, SV0, SV2);
    c.vmov(SV2, SV1);
    if is_min {
        c.sse_rr(pfx, 0x0FC2, SV2, SV2);
        c.byte(7);
        c.sse_rr(pfx, 0x0F54, SV1, SV2);
        c.sse_rr(pfx, 0x0F56, SV0, SV1);
    } else {
        c.sse_rr(pfx, 0x0FC2, SV2, SV2);
        c.byte(3);
        c.sse_rr(pfx, 0x0F56, SV1, SV2);
        c.sse_rr(pfx, 0x0F54, SV0, SV1);
    }
}

fn emit_vop_reduce(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let mut cur = (ins.src0 - m::FP_BASE) as u8;
    let cc = (ms.aux & 0xFF) as u8;
    let sg = (ms.aux >> 8 & 1) != 0;
    let vt = ms.src_ty;
    let lt = lane_type(vt);
    let lb = type_bits(lt, 8);
    let mut nb = type_bytes(vt, 8);
    let ext = cc == core::SIMD_REDUCE_MIN || cc == core::SIMD_REDUCE_MAX;
    let lo = cc == core::SIMD_REDUCE_MIN;
    let is_fminmax = cc == core::SIMD_REDUCE_MIN_NUM || cc == core::SIMD_REDUCE_MAX_NUM;
    let is_fmin = cc == core::SIMD_REDUCE_MIN_NUM;
    while nb > 16 {
        if nb == 64 {
            c.evex_rr(0x66, 3, ast::pick(is_float(lt), 0x1Bu32, 0x3Bu32), true, cur, 0, SV1);
        } else {
            let ext_op = ast::pick(is_float(lt) || cfg.cpu.vector < 32, 0x19u32, 0x39u32);
            c.vex_rr(0x66, 3, ext_op, false, true, cur, 0, SV1);
        }
        c.byte(1);
        nb /= 2;
        if is_fminmax {
            emit_fminmax_num(c, nb, cfg, lt == T_F64, is_fmin, cur);
        } else if is_float(lt) {
            fop(c, nb, cfg.avx, lt == T_F64, 0x58, SV0, cur, SV1, SV2);
        } else if ext && lb == 64 {
            if cfg.cpu.vector == 64 {
                let op = ast::pick(sg, 0x39u32, 0x3Bu32) + ast::pick(lo, 0u32, 4u32);
                c.evex_rr(0x66, 2, op, true, SV0, cur, SV1);
            } else {
                lane_ext8(c, lo, sg, nb == 32, SV0, cur, SV1, SV2, SV0);
            }
        } else if ext {
            lane_ext(c, cfg, lo, sg, lb, nb == 32, SV0, cur, SV1, SV2, SV2);
        } else {
            c.vex_rr(0x66, 1, reduce_op(cc, lb) & 0xFF, false, nb == 32, SV0, cur, SV1);
        }
        cur = SV0;
    }
    if is_float(lt) {
        let dd = lt == T_F64;
        let rd = (ins.dst - m::FP_BASE) as u8;
        shuf(c, cfg.avx, 0x66, SV1, cur, 0x4E);
        if is_fminmax {
            emit_fminmax_num(c, 16, cfg, dd, is_fmin, cur);
            if !dd {
                shuf(c, cfg.avx, 0x66, SV1, SV0, 0x55);
                emit_fminmax_num(c, 16, cfg, false, is_fmin, SV0);
            }
            if rd != SV0 {
                c.vmov(rd, SV0);
            }
            return true;
        }
        fop(c, 16, cfg.avx, dd, 0x58, SV2, cur, SV1, SV0);
        if !dd {
            shuf(c, cfg.avx, 0x66, SV1, SV2, 0x55);
            fop(c, 16, cfg.avx, dd, 0x58, SV2, SV2, SV1, SV0);
        }
        if rd != SV2 {
            c.vmov(rd, SV2);
        }
        return true;
    }
    let rd = ins.dst as u8;
    if ext && lb == 64 {
        c.movd_from_x(8, rd, cur);
        shuf(c, cfg.avx, 0x66, SV1, cur, 0x4E);
        c.movd_from_x(8, SG0, SV1);
        c.alu_rr(x::CMP, 8, SG0, rd);
        let below = ast::pick(sg, x::CC_L, x::CC_B);
        let above = ast::pick(sg, x::CC_G, x::CC_A);
        c.cmov(ast::pick(lo, below, above), 8, rd, SG0);
        return true;
    }
    if lb == 8 && (cc == core::SIMD_REDUCE_ADD || cc == core::SIMD_REDUCE_ADD_TREE) {
        lane_op(c, cfg.avx, 0x0FEF, SV1, SV1);
        lane_op(c, cfg.avx, 0x0FF6, SV1, cur);
        shuf(c, cfg.avx, 0x66, SV0, SV1, 0x4E);
        lane_op(c, cfg.avx, 0x0FFE, SV0, SV1);
        c.movd_from_x(4, rd, SV0);
        return true;
    }
    let op = reduce_op(cc, lb);
    if ext {
        shuf(c, cfg.avx, 0x66, SV1, cur, 0x4E);
        lane_ext(c, cfg, lo, sg, lb, false, SV0, SV1, cur, SV2, SV2);
    } else if cfg.avx {
        shuf(c, cfg.avx, 0x66, SV1, cur, 0x4E);
        c.vex_rr(0x66, 1, op & 0xFF, false, false, SV0, SV1, cur);
    } else if cur != SV0 {
        shuf(c, cfg.avx, 0x66, SV0, cur, 0x4E);
        c.sse_rr(0x66, op, SV0, cur);
    } else {
        shuf(c, cfg.avx, 0x66, SV1, cur, 0x4E);
        c.vmov(SV0, SV1);
        c.sse_rr(0x66, op, SV0, cur);
    }
    if lb <= 32 {
        shuf(c, cfg.avx, 0x66, SV1, SV0, 0xB1);
        if ext {
            lane_ext(c, cfg, lo, sg, lb, false, SV0, SV0, SV1, SV2, SV2);
        } else {
            lane_op(c, cfg.avx, op, SV0, SV1);
        }
    }
    if lb <= 16 {
        shuf(c, cfg.avx, 0xF2, SV1, SV0, 0xB1);
        if ext {
            lane_ext(c, cfg, lo, sg, lb, false, SV0, SV0, SV1, SV2, SV2);
        } else {
            lane_op(c, cfg.avx, op, SV0, SV1);
        }
    }
    if lb == 8 {
        if cfg.avx {
            c.vex_rr(0x66, 1, 0x71, false, false, 2, SV1, SV0);
        } else {
            c.vmov(SV1, SV0);
            c.sse_rr(0x66, 0x0F71, 2, SV1);
        }
        c.byte(8);
        if ext {
            lane_ext(c, cfg, lo, sg, lb, false, SV0, SV0, SV1, SV2, SV2);
        } else {
            lane_op(c, cfg.avx, op, SV0, SV1);
        }
    }
    c.movd_from_x(ast::pick(lb == 64, 8u32, 4), rd, SV0);
    return true;
}

fn emit_vop_half(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let cc = (ms.aux & 0xFF) as u8;
    let wt = ast::pick(cc == core::SIMD_CONCAT, ms.ty, ms.src_ty);
    let wb = type_bytes(wt, 8);
    if cc == core::SIMD_CONCAT {
        let ry = (ins.src1 - m::FP_BASE) as u8;
        if wb == 64 {
            c.evex_rr(0x66, 3, 0x3A, true, rd, rx, ry);
            c.byte(1);
        } else if wb == 32 {
            c.vex_rr(0x66, 3, 0x18, false, true, rd, rx, ry);
            c.byte(1);
        } else if cfg.avx {
            c.vex_rr(0x66, 1, 0x6C, false, false, rd, rx, ry);
        } else {
            op3(c, 1, 0x6C, false, 16, false, rd, rx, ry, SV0);
        }
        return true;
    }
    if wb == 64 {
        if cc == core::SIMD_HIGH_HALF {
            c.evex_mr_reg(0x66, 3, 0x3B, true, 2, rx, 0, rd, 0, false);
            c.byte(1);
        } else {
            copy_vec(c, 32, rd, rx);
        }
    } else if wb == 32 {
        if cc == core::SIMD_HIGH_HALF {
            c.vex_rr(0x66, 3, 0x19, false, true, rx, 0, rd);
            c.byte(1);
        } else {
            copy_vec(c, 16, rd, rx);
        }
    } else if cc == core::SIMD_HIGH_HALF {
        shuf(c, cfg.avx, 0x66, rd, rx, 0xEE);
    } else {
        copy_vec(c, 16, rd, rx);
    }
    return true;
}

// Emit recognized SIMD idiom intrinsics selected by `sub_k = (ms.aux >> 16) & 0xFF`:
// 1=byte-swap, 2=AVX-512 `vplzcnt`, 3=AVX2 `vpermd`, 4=in-lane byte lookup,
// 5=general permute/rotate/reverse/table, 6=integer min/max, 7=saturating add/sub
// and absolute difference, 8=float abs/round/FMA/min/max, 9=matrix transpose.
fn emit_vop_idiom(
    mf: &m::MirFn,
    ms: &m::MirSimd,
    ins: &m::MInst,
    cr: &mut place::Core,
    c: &mut x::Code,
    cfg: &m::MirCfg,
) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let ry = if ins.src1 != m::NO_REG {
        (ins.src1 - m::FP_BASE) as u8
    } else {
        0u8
    };
    let cc = (ms.aux & 0xFF) as u8;
    let sg = (ms.aux >> 8 & 1) != 0;
    let sub_k = ms.aux >> 16 & 0xFF;
    let lt = lane_type(ms.ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(ms.ty, 8);

    // Idiom 1: per-lane byte-swap via `pshufb` table or SSE2 shuffle+shift fallback.
    if sub_k == 1 {
        if nb >= 32 || cfg.cpu.vtbl {
            let (w0, w1) = if eb == 2 {
                (0x0607040502030001u64, 0x0E0F0C0D0A0B0809u64)
            } else if eb == 4 {
                (0x0405060700010203u64, 0x0C0D0E0F08090A0Bu64)
            } else {
                (0x0001020304050607u64, 0x08090A0B0C0D0E0Fu64)
            };
            let k = if nb == 64 {
                cr.const_sym("__sc_tab.", [w0, w1, w0, w1, w0, w1, w0, w1])
            } else if nb == 32 {
                cr.const_sym("__sc_tab.", [w0, w1, w0, w1])
            } else {
                cr.const_sym("__sc_tab.", [w0, w1])
            };
            c.vload(nb, SV0, x::rip());
            reloc_rip(cr, c, x::R_PC32, k, 0);
            op3(c, 2, 0x00, false, nb, cfg.avx, rd, rx, SV0, SV1);
            return true;
        }
        if eb == 2 {
            if rd != rx {
                c.vmov(rd, rx);
            }
        } else {
            let imm = ast::pick(eb == 4, 0xB1u8, 0x1B);
            c.sse_rr(0xF2, 0x0F70, rd, rx);
            c.byte(imm);
            c.sse_rr(0xF3, 0x0F70, rd, rd);
            c.byte(imm);
        }
        c.vmov(SV0, rd);
        c.sse_rr(0x66, 0x0F71, 6, rd);
        c.byte(8);
        c.sse_rr(0x66, 0x0F71, 2, SV0);
        c.byte(8);
        c.sse_rr(0x66, 0x0FEB, rd, SV0);
        return true;
    }
    if sub_k == 2 {
        let ll = ast::pick(nb == 16, 0u32, ast::pick(nb == 32, 1u32, 2u32));
        c.evex_r(0x66, 2, 0x44, eb == 8, ll, rd, 0, rx);
        return true;
    }
    if sub_k == 3 {
        c.vex_rr(0x66, 2, 0x36, false, true, rd, ry, rx);
        return true;
    }
    if sub_k == 4 {
        let small = sg;
        let mut ri = ry;
        if !small {
            c.mov_ri(SG1, 0x70707070);
            c.movd_to_x(4, SV0, SG1);
            c.sse_rr(0x66, 0x0F70, SV0, SV0);
            c.byte(0);
            c.sse_rr(0x66, 0x0FDC, SV0, ry);
            ri = SV0;
        }
        op3(c, 2, 0x00, false, nb, cfg.avx, rd, rx, ri, SV1);
        return true;
    }
    if sub_k == 5 {
        let pk = (ms.aux >> 24 & 0xFF) as u8;
        let parg = ms.imm0 as u32;
        if pk == lv::PK_DUP && ms.w_len == 0 {
            if nb >= 32 {
                let boff = parg * eb;
                let q = boff / 16;
                let rem = boff % 16;
                let bcop: u32 = if eb == 1 {
                    0x78
                } else if eb == 2 {
                    0x79
                } else if eb == 4 {
                    0x58
                } else {
                    0x59
                };
                if nb == 64 {
                    if q != 0 {
                        c.evex_mr_reg(0x66, 3, 0x39, false, 2, rx, 0, SV0, 0, false);
                        c.byte(q as u8);
                    } else {
                        c.evex_r(0x66, 1, 0x6F, true, 0, SV0, 0, rx);
                    }
                    if rem != 0 {
                        c.evex_r(0x66, 1, 0x73, false, 0, 3, SV0, SV0);
                        c.byte(rem as u8);
                    }
                    c.evex_r(0x66, 2, bcop, eb == 8, 2, rd, 0, SV0);
                } else {
                    if q != 0 {
                        c.vex_rr(0x66, 3, 0x39, false, true, rx, 0, SV0);
                        c.byte(1);
                    } else {
                        c.vmov(SV0, rx);
                    }
                    if rem != 0 {
                        c.vex_rr(0x66, 1, 0x73, false, false, 3, SV0, SV0);
                        c.byte(rem as u8);
                    }
                    c.vex_rr(0x66, 2, bcop, false, true, rd, 0, SV0);
                }
                return true;
            }
            if eb == 4 || eb == 8 {
                c.sse_rr(0x66, 0x0F70, rd, rx);
                c.byte(ast::pick(eb == 4, (parg * 0x55) as u8, (parg * 0xAA + 0x44) as u8));
            } else if eb == 2 && nb == 16 {
                let hi = parg >= 4;
                let k = parg - ast::pick(hi, 4u32, 0u32);
                c.sse_rr(ast::pick(hi, 0xF3u8, 0xF2u8), 0x0F70, rd, rx);
                c.byte((k * 0x55) as u8);
                c.sse_rr(0x66, 0x0F70, rd, rd);
                c.byte(ast::pick(hi, 0xAAu8, 0x00u8));
            }
            return true;
        }
        if pk == lv::PK_ROT {
            let sb = parg;
            let ry_v = if ins.src1 == m::NO_REG {
                rx
            } else {
                ry
            };
            if nb == 64 {
                if sb % 4 == 0 {
                    c.evex_rr(0x66, 3, 0x03, false, rd, ry_v, rx);
                    c.byte((sb / 4) as u8);
                } else {
                    let q = sb / 16;
                    let r = sb % 16;
                    let lo = if q == 0 {
                        rx
                    } else {
                        c.evex_rr(0x66, 3, 0x03, false, SV0, ry_v, rx);
                        c.byte((q * 4) as u8);
                        SV0
                    };
                    let hi = if q == 3 {
                        ry_v
                    } else {
                        c.evex_rr(0x66, 3, 0x03, false, SV1, ry_v, rx);
                        c.byte(((q + 1) * 4) as u8);
                        SV1
                    };
                    c.evex_rr(0x66, 3, 0x0F, false, rd, hi, lo);
                    c.byte(r as u8);
                }
                return true;
            }
            if nb == 32 {
                c.vex_rr(0x66, 3, 0x46, false, true, SV0, rx, ry_v);
                c.byte(0x21);
                if sb <= 16 {
                    c.vex_rr(0x66, 3, 0x0F, false, true, rd, SV0, rx);
                    c.byte(sb as u8);
                } else {
                    c.vex_rr(0x66, 3, 0x0F, false, true, rd, ry_v, SV0);
                    c.byte((sb - 16) as u8);
                }
                return true;
            }
            c.vmov(SV0, ry_v);
            if nb == 16 && cfg.cpu.sse41 {
                c.sse_rr(0x66, 0x0F3A0F, SV0, rx);
                c.byte(sb as u8);
            } else {
                c.vmov(SV1, rx);
                if nb == 16 {
                    c.sse_rr(0x66, 0x0F73, 7, SV0);
                    c.byte((16 - sb) as u8);
                    c.sse_rr(0x66, 0x0F73, 3, SV1);
                    c.byte(sb as u8);
                } else {
                    c.sse_rr(0x66, 0x0F73, 6, SV0);
                    c.byte((8 * (8 - sb)) as u8);
                    c.sse_rr(0x66, 0x0F73, 2, SV1);
                    c.byte((8 * sb) as u8);
                }
                c.sse_rr(0x66, 0x0FEB, SV0, SV1);
            }
            if rd != SV0 {
                c.vmov(rd, SV0);
            }
            return true;
        }
        if pk == lv::PK_REV && ms.w_len == 0 {
            let f = parg as u8;
            let mut src = rx;
            if eb == 2 && (f & lv::PERM_REV8) != 0 {
                c.sse_rr(0xF2, 0x0F70, rd, src);
                c.byte(0x1B);
                c.sse_rr(0xF3, 0x0F70, rd, rd);
                c.byte(0x1B);
                if (f & lv::PERM_SWAP8) == 0 {
                    return true;
                }
                src = rd;
            }
            c.sse_rr(0x66, 0x0F70, rd, src);
            c.byte(
                if eb == 4 && f == lv::PERM_REV8 {
                    0xB1u8
                } else if eb == 4 && f != lv::PERM_SWAP8 {
                    0x1Bu8
                } else {
                    0x4Eu8
                },
            );
            return true;
        }
        if pk == lv::PK_TBL2 && nb == 32 && eb == 8 {
            let imm_a = (ms.imm0 & 0xFF) as u8;
            let imm_b = (ms.imm0 >> 8 & 0xFF) as u8;
            let imm_c = (ms.imm0 >> 16 & 0xFF) as u8;
            let bmask_b = (ms.imm0 >> 24 & 0xFF) as u8;
            let bmask_c = (ms.imm0 >> 32 & 0xFF) as u8;
            let nsrc = (ms.imm0 >> 40 & 3) as u32;
            let id_fl = (ms.imm0 >> 48 & 7) as u32;
            let ra = if (id_fl & 1) != 0 {
                rx
            } else {
                c.vex_rr(0x66, 3, 0x00, true, true, SV0, 0, rx);
                c.byte(imm_a);
                SV0
            };
            let rb = if (id_fl & 2) != 0 {
                ry
            } else {
                c.vex_rr(0x66, 3, 0x00, true, true, SV1, 0, ry);
                c.byte(imm_b);
                SV1
            };
            c.vex_rr(0x66, 3, 0x02, false, true, rd, ra, rb);
            c.byte(bmask_b);
            if nsrc == 3 && bmask_c != 0 {
                let rz = (ins.base - m::FP_BASE) as u8;
                let rc = if (id_fl & 4) != 0 {
                    rz
                } else {
                    c.vex_rr(0x66, 3, 0x00, true, true, SV1, 0, rz);
                    c.byte(imm_c);
                    SV1
                };
                c.vex_rr(0x66, 3, 0x02, false, true, rd, rd, rc);
                c.byte(bmask_c);
            }
            return true;
        }
        if pk == lv::PK_TBL2 && nb == 32 && eb == 4 {
            let wl = ms.w_lo as usize;
            let bmask_b = (ms.imm0 & 0xFF) as u8;
            let bmask_c = (ms.imm0 >> 8 & 0xFF) as u8;
            let id_fl = (ms.imm0 >> 16 & 7) as u32;
            let nsrc = (ms.imm0 >> 24 & 3) as u32;
            let ra = if (id_fl & 1) != 0 {
                rx
            } else {
                let k0 = cr.const_sym(
                    "__sc_tab.",
                    [
                        mf.imm_pool[wl] as u64,
                        mf.imm_pool[wl + 1] as u64,
                        mf.imm_pool[wl + 2] as u64,
                        mf.imm_pool[wl + 3] as u64,
                    ],
                );
                c.vload(32, SV0, x::rip());
                reloc_rip(cr, c, x::R_PC32, k0, 0);
                c.vex_rr(0x66, 2, 0x36, false, true, SV0, SV0, rx);
                SV0
            };
            let rb = if (id_fl & 2) != 0 {
                ry
            } else {
                let k1 = cr.const_sym(
                    "__sc_tab.",
                    [
                        mf.imm_pool[wl + 4] as u64,
                        mf.imm_pool[wl + 5] as u64,
                        mf.imm_pool[wl + 6] as u64,
                        mf.imm_pool[wl + 7] as u64,
                    ],
                );
                c.vload(32, SV1, x::rip());
                reloc_rip(cr, c, x::R_PC32, k1, 0);
                c.vex_rr(0x66, 2, 0x36, false, true, SV1, SV1, ry);
                SV1
            };
            c.vex_rr(0x66, 3, 0x02, false, true, rd, ra, rb);
            c.byte(bmask_b);
            if nsrc == 3 && bmask_c != 0 {
                let rz = (ins.base - m::FP_BASE) as u8;
                let rc = if (id_fl & 4) != 0 {
                    rz
                } else {
                    let k2 = cr.const_sym(
                        "__sc_tab.",
                        [
                            mf.imm_pool[wl + 8] as u64,
                            mf.imm_pool[wl + 9] as u64,
                            mf.imm_pool[wl + 10] as u64,
                            mf.imm_pool[wl + 11] as u64,
                        ],
                    );
                    c.vload(32, SV1, x::rip());
                    reloc_rip(cr, c, x::R_PC32, k2, 0);
                    c.vex_rr(0x66, 2, 0x36, false, true, SV1, SV1, rz);
                    SV1
                };
                c.vex_rr(0x66, 3, 0x02, false, true, rd, rd, rc);
                c.byte(bmask_c);
            }
            return true;
        }
        if nb == 32 && eb <= 2 && (pk == lv::PK_TBL2 || pk == lv::PK_TBL1 && !(eb == 2 && cfg.cpu.vector == 64)) {
            let mut cur = ms.w_lo as usize;
            let active = (ms.imm0 & 0xFF) as u32;
            let nsrc = (ms.imm0 >> 8 & 3) as u32;
            let rz = if nsrc == 3 {
                (ins.base - m::FP_BASE) as u8
            } else {
                0u8
            };
            let srcs: [u8; 3] = [rx, ry, rz];
            let mut has_acc = false;
            for o in 0..nsrc {
                let rs = srcs[o as usize];
                if (active & 1u32 << 2 * o) != 0 {
                    let k = cr.const_sym(
                        "__sc_tab.",
                        [
                            mf.imm_pool[cur] as u64,
                            mf.imm_pool[cur + 1] as u64,
                            mf.imm_pool[cur + 2] as u64,
                            mf.imm_pool[cur + 3] as u64,
                        ],
                    );
                    cur += 4;
                    c.vload(32, SV0, x::rip());
                    reloc_rip(cr, c, x::R_PC32, k, 0);
                    if !has_acc {
                        c.vex_rr(0x66, 2, 0x00, false, true, rd, rs, SV0);
                        has_acc = true;
                    } else {
                        c.vex_rr(0x66, 2, 0x00, false, true, SV0, rs, SV0);
                        c.vex_rr(0x66, 1, 0xEB, false, true, rd, rd, SV0);
                    }
                }
                if (active & 1u32 << 2 * o + 1) != 0 {
                    c.vex_rr(0x66, 3, 0x46, false, true, SV1, rs, rs);
                    c.byte(0x01);
                    let k = cr.const_sym(
                        "__sc_tab.",
                        [
                            mf.imm_pool[cur] as u64,
                            mf.imm_pool[cur + 1] as u64,
                            mf.imm_pool[cur + 2] as u64,
                            mf.imm_pool[cur + 3] as u64,
                        ],
                    );
                    cur += 4;
                    c.vload(32, SV0, x::rip());
                    reloc_rip(cr, c, x::R_PC32, k, 0);
                    if !has_acc {
                        c.vex_rr(0x66, 2, 0x00, false, true, rd, SV1, SV0);
                        has_acc = true;
                    } else {
                        c.vex_rr(0x66, 2, 0x00, false, true, SV0, SV1, SV0);
                        c.vex_rr(0x66, 1, 0xEB, false, true, rd, rd, SV0);
                    }
                }
            }
            return true;
        }
        if pk == lv::PK_TBL1 && ms.w_len == 0 {
            if nb == 32 && eb == 8 {
                c.vex_rr(0x66, 3, 0x00, true, true, rd, 0, rx);
                c.byte(parg as u8);
                return true;
            }
            c.sse_rr(0x66, 0x0F70, rd, rx);
            c.byte(parg as u8);
            return true;
        }
        if pk == lv::PK_TBL1 && nb >= 32 {
            let wl = ms.w_lo as usize;
            let mut w: [u64; 8] = [0, 0, 0, 0, 0, 0, 0, 0];
            for wi in 0..ms.w_len as usize {
                w[wi] = mf.imm_pool[wl + wi] as u64;
            }
            let k = cr.const_sym("__sc_tab.", w[0..ms.w_len as usize]);
            c.vload(nb, SV0, x::rip());
            reloc_rip(cr, c, x::R_PC32, k, 0);
            if eb == 2 {
                c.evex_r(0x66, 2, 0x8D, true, nb / 32, rd, SV0, rx);
            } else if nb == 64 {
                c.evex_rr(0x66, 2, 0x36, eb == 8, rd, SV0, rx);
            } else {
                c.vex_rr(0x66, 2, 0x36, false, true, rd, SV0, rx);
            }
            return true;
        }
        let wl = ms.w_lo as usize;
        if ms.w_len == 2 {
            let k = cr.const_sym("__sc_tab.", [mf.imm_pool[wl] as u64, mf.imm_pool[wl + 1] as u64]);
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.rm(0x66, 0x0F3800, false, rd, x::rip(), false);
            reloc_rip(cr, c, x::R_PC32, k, 0);
            return true;
        }
        if ms.w_len == 4 || ms.w_len == 6 {
            let k0 = cr.const_sym("__sc_tab.", [mf.imm_pool[wl] as u64, mf.imm_pool[wl + 1] as u64]);
            let k1 = cr.const_sym("__sc_tab.", [mf.imm_pool[wl + 2] as u64, mf.imm_pool[wl + 3] as u64]);
            c.vmov(SV0, rx);
            c.rm(0x66, 0x0F3800, false, SV0, x::rip(), false);
            reloc_rip(cr, c, x::R_PC32, k0, 0);
            c.vmov(SV1, ry);
            c.rm(0x66, 0x0F3800, false, SV1, x::rip(), false);
            reloc_rip(cr, c, x::R_PC32, k1, 0);
            c.sse_rr(0x66, 0x0FEB, SV0, SV1);
            if ms.w_len == 6 {
                let rz = (ins.base - m::FP_BASE) as u8;
                let k2 = cr.const_sym("__sc_tab.", [mf.imm_pool[wl + 4] as u64, mf.imm_pool[wl + 5] as u64]);
                c.vmov(SV1, rz);
                c.rm(0x66, 0x0F3800, false, SV1, x::rip(), false);
                reloc_rip(cr, c, x::R_PC32, k2, 0);
                c.sse_rr(0x66, 0x0FEB, SV0, SV1);
            }
            if rd != SV0 {
                c.vmov(rd, SV0);
            }
            return true;
        }
        return false;
    }
    // Idiom 6: signed/unsigned integer lane min/max.
    if sub_k == 6 {
        let lo = cc == core::SIMD_MIN;
        let lb = eb * 8;
        if cfg.cpu.vector == 64 && (nb == 64 || lb == 64 || (rd | rx | ry) >= 16) {
            let (mm, base) = pmin_code(sg, lb);
            c.evex_k_rr(0x66, mm, base + ast::pick(lo, 0u32, 4u32), lb == 64, nb / 32, rd, rx, ry, 0, false);
            return true;
        }
        if cfg.avx && lb == 64 {
            lane_ext8(c, lo, sg, nb == 32, rd, rx, ry, SV0, SV1);
            return true;
        }
        lane_ext(c, cfg, lo, sg, lb, nb == 32, rd, rx, ry, SV0, SV1);
        return true;
    }
    // Idiom 7: saturating add/sub (`padds`/`paddus`/`psubs`/`psubus`) and abs-diff.
    if sub_k == 7 {
        let wb = (eb == 2) as u32;
        if cc == core::SIMD_SAT_ADD || cc == core::SIMD_SAT_SUB {
            let base: u32 = if cc == core::SIMD_SAT_ADD && sg {
                0xEC
            } else if cc == core::SIMD_SAT_ADD {
                0xDC
            } else if sg {
                0xE8
            } else {
                0xD8
            };
            op3(c, 1, base + wb, false, nb, cfg.avx, rd, rx, ry, SV0);
            return true;
        }
        if !sg {
            op3(c, 1, 0xD8 + wb, false, nb, cfg.avx, SV0, rx, ry, SV2);
            op3(c, 1, 0xD8 + wb, false, nb, cfg.avx, SV1, ry, rx, SV2);
            op3(c, 1, 0xEB, false, nb, cfg.avx, rd, SV0, SV1, SV2);
            return true;
        }
        if wb == 1 || nb > 16 || cfg.cpu.sse41 {
            if wb == 1 {
                op3(c, 1, 0xEE, false, nb, cfg.avx, SV0, rx, ry, SV2);
                op3(c, 1, 0xEA, false, nb, cfg.avx, SV1, rx, ry, SV2);
            } else {
                op3(c, 2, 0x3C, false, nb, cfg.avx, SV0, rx, ry, SV2);
                op3(c, 2, 0x38, false, nb, cfg.avx, SV1, rx, ry, SV2);
            }
        } else {
            op3(c, 1, 0x64, false, nb, cfg.avx, SV1, ry, rx, SV2);
            op3(c, 1, 0xF8, false, nb, cfg.avx, SV0, rx, ry, SV2);
            op3(c, 1, 0xEF, false, nb, cfg.avx, SV0, SV0, SV1, SV2);
        }
        op3(c, 1, 0xF8 + wb, false, nb, cfg.avx, rd, SV0, SV1, SV2);
        return true;
    }
    // Idiom 8: floating-point abs, floor/ceil/trunc, FMA, and IEEE/numeric min/max.
    if sub_k == 8 {
        let dd = lt == T_F64;
        let pfx = dd as u32 * 0x66;
        if cc == core::SIMD_ABS {
            let mut ws = Vector::<u64>::new();
            for _ in 0..(nb / 8).max(2) {
                ws.push(ast::pick(dd, 0x7FFFFFFFFFFFFFFFu64, 0x7FFFFFFF7FFFFFFFu64));
            }
            let k = cr.const_sym("__sc_tab.", &ws);
            if nb <= 16 {
                if rd != rx {
                    c.vmov(rd, rx);
                }
                c.rm(pfx, 0x0F54, false, rd, x::rip(), false);
                reloc_rip(cr, c, x::R_PC32, k, 0);
                return true;
            }
            c.vload(nb, SV0, x::rip());
            reloc_rip(cr, c, x::R_PC32, k, 0);
            fop(c, nb, cfg.avx, dd, 0x54, rd, rx, SV0, SV1);
            return true;
        }
        if cc == core::SIMD_FLOOR || cc == core::SIMD_CEIL || cc == core::SIMD_TRUNC {
            let imm: u32 = if cc == core::SIMD_FLOOR {
                9
            } else if cc == core::SIMD_CEIL {
                10
            } else {
                11
            };
            if nb <= 16 && !cfg.avx {
                c.sse_rr(0x66, 0x0F3A08 + dd as u32, rd, rx);
            } else if nb <= 32 {
                c.vex_rr(0x66, 3, 0x08 + dd as u32, false, nb == 32, rd, 0, rx);
            } else {
                c.evex_rr(0x66, 3, 0x08 + dd as u32, dd, rd, 0, rx);
            }
            c.byte(imm);
            return true;
        }
        if cc == core::SIMD_FMA {
            emit_fma_vec(c, nb, dd, rd, rx, ry, (ins.base - m::FP_BASE) as u8);
            return true;
        }
        let lo = cc == core::SIMD_MIN;
        let vop_num = (ms.aux >> 24 & 1) != 0;
        let vop_first = (ms.aux >> 25 & 1) != 0;
        if vop_num {
            fop(c, nb, cfg.avx, dd, ast::pick(lo, 0x5Du32, 0x5Fu32), SV1, ry, rx, SV2);
            fop_cmp(c, nb, cfg.avx, dd, ast::pick(lo, 0u32, 4u32), SV0, rx, ry, SV2);
            fop(c, nb, cfg.avx, dd, ast::pick(lo, 0x54u32, 0x56u32), SV0, SV0, ry, SV2);
            fop(c, nb, cfg.avx, dd, ast::pick(lo, 0x56u32, 0x54u32), rd, SV0, SV1, SV2);
            return true;
        }
        let (rp, rq) = if vop_first {
            (ry, rx)
        } else {
            (rx, ry)
        };
        fop_cmp(c, nb, cfg.avx, dd, ast::pick(lo, 0u32, 4u32), SV0, rq, rp, SV2);
        fop(c, nb, cfg.avx, dd, ast::pick(lo, 0x54u32, 0x56u32), SV0, SV0, rq, SV2);
        fop(c, nb, cfg.avx, dd, ast::pick(lo, 0x5Du32, 0x5Fu32), SV1, rq, rp, SV2);
        fop(c, nb, cfg.avx, dd, ast::pick(lo, 0x56u32, 0x54u32), SV1, SV1, SV0, SV2);
        if nb <= 32 && cfg.avx {
            fop_cmp(c, nb, true, dd, 3, SV0, rp, rp, SV2);
            c.vex_rr(0x66, 3, 0x4A + dd as u32, false, nb == 32, rd, SV1, rq);
            c.byte((SV0 as u32 & 15) << 4);
        } else if nb <= 16 && cfg.cpu.sse41 {
            fop_cmp(c, nb, false, dd, 3, 0, rp, rp, SV2);
            if rd != SV1 {
                c.vmov(rd, SV1);
            }
            c.sse_rr(0x66, 0x0F3814 + dd as u32, rd, rq);
        } else {
            fop_cmp(c, nb, cfg.avx, dd, 3, SV0, rp, rp, SV2);
            fop(c, nb, cfg.avx, dd, 0x57, SV1, SV1, rq, SV2);
            fop(c, nb, cfg.avx, dd, 0x55, SV0, SV0, SV1, SV2);
            fop(c, nb, cfg.avx, dd, 0x57, rd, SV0, rq, SV2);
        }
        return true;
    }
    if sub_k == 9 {
        let comp = cc == core::SIMD_COMPRESS;
        let rm = ins.base as u8;
        let n = lanes(ms.ty);
        if cfg.cpu.vector == 64 && nb >= 16 && (eb == 4 || eb == 8) {
            c.kmov_kr(n, 1, rm);
            let mut rv = rx;
            if rd == rv && rd != ry {
                copy_vec(c, nb, SV0, rv);
                rv = SV0;
            }
            copy_vec(c, nb, rd, ry);
            let ll = nb / 32;
            if comp {
                c.evex_mr_reg(0x66, 2, 0x8B, eb == 8, ll, rv, 0, rd, 1, false);
            } else {
                c.evex_k_rr(0x66, 2, 0x89, eb == 8, ll, rd, 0, rv, 1, false);
            }
            return true;
        }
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
        let tk = cr.const_sym("__sc_ce.", ws[0..(2 * rows) as usize]);
        c.mov_rr(8, SG0, rm);
        c.alu_ri(x::AND, 4, SG0, (rows - 1) as i32);
        c.shift_ri(x::SHL, 4, SG0, 4);
        c.lea(SG1, x::rip());
        reloc_rip(cr, c, x::R_PC32, tk, 0);
        c.vload(16, SV0, x::ix(SG1, SG0, 0, 0));
        if cfg.avx {
            c.vex_rr(0x66, 2, 0x00, false, false, SV1, rx, SV0);
            c.vex_rr(0x66, 3, 0x4C, false, false, rd, SV1, ry);
            c.byte(SV0 << 4);
            return true;
        }
        copy_vec(c, nb, SV1, rx);
        c.sse_rr(0x66, 0x0F3800, SV1, SV0);
        c.sse_rr(0x66, 0x0FEF, SV2, SV2);
        c.sse_rr(0x66, 0x0F64, SV2, SV0);
        c.sse_rr(0x66, 0x0FDB, SV2, ry);
        c.sse_rr(0x66, 0x0FEB, SV1, SV2);
        copy_vec(c, nb, rd, SV1);
        return true;
    }
    return false;
}

fn lead_load(c: &mut x::Code, dst: u8, tmp: u8, base: u8, off: i32, m: u32) {
    c.vload(ast::pick(m == 12, 8u32, m), dst, x::at(base, off));
    if m == 12 {
        c.vload(4, tmp, x::at(base, off + 8));
        c.sse_rr(0x66, 0x0F6C, dst, tmp);
    }
}

// Emit masked vector memory operations selected by `mode = ms.aux & 0xFF`:
// 0/1=AVX-512 EVEX masked load/store via `k1`, 2/3=leading-prefix partial load/store
// (4/8/12/16..28 bytes), 4=AVX2/AVX-512 VSIB gather, 5/6=AVX2 `vpmaskmov` load/store,
// 7=AVX-512 VSIB scatter. Uses `SG0`/`SV0`/`SV1` as scratch registers.
fn emit_vop_masked_mem(ms: &m::MirSimd, ins: &m::MInst, cr: &mut place::Core, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let mode = ms.aux & 0xFF;
    let r0 = ins.src0 as u8;
    // Modes 5/6: AVX2 `vpmaskmovd`/`vpmaskmovq` with scalar bitmask expansion.
    if mode == 5 || mode == 6 {
        let store = mode == 6;
        let vt = if store {
            ms.src_ty
        } else {
            ms.ty
        };
        let nb = type_bytes(vt, 8);
        let eb = type_bytes(lane_type(vt), 8);
        let ymm = nb == 32;
        let rm = ins.src1 as u8;
        expand_bitmask_avx2(cr, c, nb, eb, SV0, SV1, rm);
        if store {
            let rv = (ins.base - m::FP_BASE) as u8;
            c.vex_mr(0x66, 2, 0x8E, eb == 8, ymm, rv, SV0, x::at(r0, 0));
            return true;
        }
        let rd = (ins.dst - m::FP_BASE) as u8;
        let zfb = (ms.aux >> 8 & 1) != 0;
        c.vex_rm(0x66, 2, 0x8C, eb == 8, ymm, rd, SV0, x::at(r0, 0));
        if !zfb {
            let rf = (ins.base - m::FP_BASE) as u8;
            c.vex_rr(0x66, 1, 0xDF, false, ymm, SV1, SV0, rf);
            c.vex_rr(0x66, 1, 0xEB, false, ymm, rd, rd, SV1);
        }
        return true;
    }
    // Modes 0/1: AVX-512 opmask-predicated load/store (`k1` loaded unless already live).
    if mode == 0 || mode == 1 {
        let vt = if mode == 0 {
            ms.ty
        } else {
            ms.src_ty
        };
        let eb = type_bytes(lane_type(vt), 8);
        let ll = type_bytes(vt, 8) / 32;
        if (ms.aux >> 9 & 1) == 0 {
            let rm = ins.src1 as u8;
            c.kmov_kr(lanes(vt), 1, rm);
        }
        if mode == 1 {
            let rv = (ins.base - m::FP_BASE) as u8;
            c.evex_mk(eb, true, ll, rv, x::at(r0, 0), 1, false);
            return true;
        }
        let rd = (ins.dst - m::FP_BASE) as u8;
        let zero_fb = (ms.aux >> 8 & 1) != 0;
        if zero_fb {
            c.evex_mk(eb, false, ll, rd, x::at(r0, 0), 1, true);
        } else {
            let rf = (ins.base - m::FP_BASE) as u8;
            copy_vec(c, type_bytes(vt, 8), rd, rf);
            c.evex_mk(eb, false, ll, rd, x::at(r0, 0), 1, false);
        }
        return true;
    }
    // Modes 2/3: constant leading-prefix load/store split into 16/8/4-byte accesses.
    if mode == 2 {
        let pb = ms.aux >> 8 & 0xFF;
        let nb = type_bytes(ms.ty, 8);
        let rd = (ins.dst - m::FP_BASE) as u8;
        let rf = (ins.base - m::FP_BASE) as u8;
        if cfg.avx {
            if pb > 16 {
                lead_load(c, SV1, SV0, r0, 16, pb - 16);
                c.vload(16, SV0, x::at(r0, 0));
                c.vex_rr(0x66, 3, 0x18, false, true, SV0, SV0, SV1);
                c.byte(1);
            } else {
                lead_load(c, SV0, SV1, r0, 0, pb);
            }
            c.vex_rr(0x66, 3, 0x0C, false, nb == 32, rd, SV0, rf);
            c.byte((1u32 << nb / 4) - (1u32 << pb / 4));
            return true;
        }
        if pb == 12 {
            c.vmov(SV1, rf);
            lead_load(c, rd, SV0, r0, 0, pb);
            c.sse_rr(0, 0x0FC6, SV1, rd);
            c.byte(0xAF);
            c.sse_rr(0, 0x0FC6, rd, SV1);
            c.byte(0x24);
            return true;
        }
        lead_load(c, SV0, SV1, r0, 0, pb);
        if rd != rf {
            c.vmov(rd, rf);
        }
        c.sse_rr(ast::pick(pb == 4, 0xF3u32, 0xF2u32), 0x0F10, rd, SV0);
        return true;
    }
    if mode == 3 {
        let pb = ms.aux >> 8 & 0xFF;
        let rv = (ins.base - m::FP_BASE) as u8;
        let mut src = rv;
        let mut off: i32 = 0;
        let mut mv = pb;
        if pb > 16 {
            c.vstore(16, rv, x::at(r0, 0));
            c.vex_rr(0x66, 3, 0x19, false, true, rv, 0, SV1);
            c.byte(1);
            src = SV1;
            off = 16;
            mv = pb - 16;
        }
        c.vstore(ast::pick(mv == 12, 8u32, mv), src, x::at(r0, off));
        if mv == 12 {
            shuf(c, cfg.avx, 0x66, SV1, src, 2);
            c.vstore(4, SV1, x::at(r0, off + 8));
        }
        return true;
    }
    // Modes 4/7: VSIB indexed gather (AVX2/AVX-512) and scatter (AVX-512); biases
    // unsigned 32-bit indices because VSIB sign-extends dword indices.
    if mode == 4 {
        let rd = (ins.dst - m::FP_BASE) as u8;
        let ri = (ins.src1 - m::FP_BASE) as u8;
        let lt = lane_type(ms.ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ms.ty, 8);
        let n = lanes(ms.ty);
        let it = ms.src_ty;
        let ib = type_bytes(lane_type(it), 8);
        let inb = type_bytes(it, 8);
        let all_ones = (ms.aux >> 8 & 1) != 0;
        let zfb = (ms.aux >> 9 & 1) != 0;
        c.load(8, false, SG0, x::at(r0, 0));
        let scale = ast::pick(eb == 8, 3u8, 2u8);
        let opc = ast::pick(is_float(lt), 0x92u32, 0x90) + (ib == 8) as u32;
        if cfg.cpu.vector == 64 {
            let ll = nb.max(inb) / 32;
            let rm = ins.base as u8;
            c.kmov_kr(n, 1, rm);
            let mut ix = ri;
            if ib == 4 {
                bias_u32_vsib_idx(c, inb, ri, scale);
                ix = SV0;
            } else if ri == 4 || ri == rd {
                copy_vec(c, inb, SV0, ri);
                ix = SV0;
            }
            if zfb {
                c.evex_r(0x66, 1, 0xEF, false, nb / 32, rd, rd, rd);
            } else {
                copy_vec(c, nb, rd, (ins.idx - m::FP_BASE) as u8);
            }
            c.evex_vsib_k(opc, eb == 8, ll, rd, SG0, ix, scale, 1, true);
            return true;
        }
        let l = nb.max(inb) == 32;
        if all_ones {
            c.vex_rr(0x66, 1, 0x76, false, nb == 32, SV1, SV1, SV1);
            c.vex_rr(0x66, 1, 0xEF, false, false, rd, rd, rd);
        } else {
            let rm = ins.base as u8;
            expand_bitmask_avx2(cr, c, nb, eb, SV1, SV2, rm);
            if zfb {
                c.vex_rr(0x66, 1, 0xEF, false, false, rd, rd, rd);
            } else {
                copy_vec(c, nb, rd, (ins.idx - m::FP_BASE) as u8);
            }
        }
        if ib == 4 {
            let il = inb == 32;
            c.vex_rr(0x66, 1, 0x76, false, il, SV0, SV0, SV0);
            c.vex_rr(0x66, 1, 0x72, false, il, 6, SV0, SV0);
            c.byte(31);
            c.vex_rr(0x66, 1, 0xEF, false, il, SV0, SV0, ri);
            c.mov_ri(SG1, 1u64 << (31 + scale as u32) as u64);
            c.alu_rr(x::ADD, 8, SG0, SG1);
        } else {
            copy_vec(c, inb, SV0, ri);
        }
        c.vex_rm(0x66, 2, opc, eb == 8, l, rd, SV1, x::ix(SG0, SV0, scale, 0));
        return true;
    }
    if mode == 7 {
        let vt = ms.src_ty2;
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let n = lanes(vt);
        let it = ms.src_ty;
        let ib = type_bytes(lane_type(it), 8);
        let inb = type_bytes(it, 8);
        c.load(8, false, SG0, x::at(r0, 0));
        let rm = ins.base as u8;
        c.kmov_kr(n, 1, rm);
        let ri = (ins.src1 - m::FP_BASE) as u8;
        let rv = (ins.idx - m::FP_BASE) as u8;
        let scale = ast::pick(eb == 8, 3u8, 2u8);
        let opc = ast::pick(is_float(lt), 0xA2u32, 0xA0) + (ib == 8) as u32;
        let ll = nb.max(inb) / 32;
        let mut ix = ri;
        if ib == 4 {
            bias_u32_vsib_idx(c, inb, ri, scale);
            ix = SV0;
        } else if ri == 4 {
            copy_vec(c, inb, SV0, ri);
            ix = SV0;
        }
        c.evex_vsib_k(opc, eb == 8, ll, rv, SG0, ix, scale, 1, false);
        return true;
    }
    return false;
}

fn bias_u32_vsib_idx(c: &mut x::Code, inb: u32, ri: u8, scale: u8) {
    splat_imm(c, true, inb.max(16), 4, SV0, 0x80000000);
    c.evex_r(0x66, 1, 0xEF, false, inb / 32, SV0, SV0, ri);
    c.mov_ri(SG1, 1u64 << (31 + scale as u32) as u64);
    c.alu_rr(x::ADD, 8, SG0, SG1);
}

fn emit_fma_vec(c: &mut x::Code, nb: u32, dd: bool, rd: u8, rx: u8, ry: u8, rz: u8) {
    let (opc, v, rm) = if rd == rz {
        (0xB8u32, rx, ry)
    } else if rd == rx {
        (0xA8u32, ry, rz)
    } else if rd == ry {
        (0xA8u32, rx, rz)
    } else {
        copy_vec(c, nb, rd, rz);
        (0xB8u32, rx, ry)
    };
    if nb == 64 {
        c.evex_rr(0x66, 2, opc, dd, rd, v, rm);
    } else {
        c.vex_rr(0x66, 2, opc, dd, nb == 32, rd, v, rm);
    }
}

fn resolve_simd_mem(mf: &m::MirFn, ms: &m::MirSimd, ins: &m::MInst, cr: &mut place::Core, cfg: &m::MirCfg) (
    bool,
    x::Mem,
    bool,
    u8,
    u32,
    i32
) {
    if ins.base == m::MEM_CONST {
        let wl = ms.w_lo as usize;
        let wn = ms.w_len as usize;
        if wn == 0 || wl + wn > mf.imm_pool.len() {
            return (false, x::rip(), false, 0, 0, 0);
        }
        let mut ws = Vector::<u64>::with_capacity(wn);
        for k in 0..wn {
            ws.push(mf.imm_pool[wl + k] as u64);
        }
        let sym = cr.const_sym("__sc_tab.", &ws);
        return (true, x::rip(), true, x::R_PC32, sym, 0);
    }
    if ins.base == m::MEM_RIP {
        if ins.disp < 0 || ins.disp as usize >= mf.syms.len() || cr.bp == null || cr.pkg == null {
            return (false, x::rip(), false, 0, 0, 0);
        }
        let msym = mf.syms[ins.disp as usize];
        let os = cr.osym_of(msym.lir_sym);
        let rk = ast::pick(msym.is_got, x::R_REX_GOTPCRELX, x::R_PC32);
        return (true, x::rip(), true, rk, os, msym.addend);
    }
    if ins.base == m::MEM_RSP || ins.base == m::MEM_FB {
        let br: u8 = ast::pick(ins.base == m::MEM_RSP, x::RSP, cfg.fb);
        if ins.idx == m::NO_REG {
            return (true, x::at(br, ins.disp), false, 0, 0, 0);
        }
        if ins.idx >= 16 || ins.idx == x::RSP as u32 {
            return (false, x::at(x::RSP, 0), false, 0, 0, 0);
        }
        return (true, x::ix(br, ins.idx as u8, ins.scale, ins.disp), false, 0, 0, 0);
    }
    if ins.base < 16 {
        let idx = if ins.idx == m::NO_REG {
            x::NOREG
        } else if ins.idx < 16 {
            ins.idx as u8
        } else {
            return (false, x::at(x::RSP, 0), false, 0, 0, 0);
        };
        return (true, x::ix(ins.base as u8, idx, ins.scale, ins.disp), false, 0, 0, 0);
    }
    return (false, x::at(x::RSP, 0), false, 0, 0, 0);
}

fn emit_vec_bin_mem(
    mf: &m::MirFn,
    ms: &m::MirSimd,
    ins: &m::MInst,
    cr: &mut place::Core,
    c: &mut x::Code,
    cfg: &m::MirCfg,
) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let op = (ms.aux & 0xFF) as u8;
    let lt = lane_type(ms.ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(ms.ty, 8);
    let (ok, mem, has_rel, rkind, rsym, radd) = resolve_simd_mem(mf, ms, ins, cr, cfg);
    if !ok {
        return false;
    }
    if nb == 64 {
        let w = evex_of_op(op, lt);
        if w == NONE {
            return false;
        }
        c.evex_rm(w >> 16 & 0xFF, w >> 8 & 0xFF, w & 0xFF, w >> 24 != 0, 2, rd, rx, mem, 64);
    } else if nb == 32 || cfg.avx {
        let w = avx_of_op(op, lt);
        if w == NONE {
            return false;
        }
        c.vex_rm(w >> 16, w >> 8 & 0xFF, w & 0xFF, false, nb == 32, rd, rx, mem);
    } else if op == O_MUL && eb == 4 && !is_float(lt) && cfg.cpu.sse41 {
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.rm(0x66, 0x0F3840, false, rd, mem, false);
    } else {
        let mut un = false;
        let w = sse_of_op(op, lt, &mut un);
        if w == NONE || un {
            return false;
        }
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.rm(w >> 16, w & 0xFFFF, false, rd, mem, false);
    }
    if has_rel {
        reloc_rip(cr, c, rkind, rsym, radd);
    }
    return true;
}

fn emit_vcmp_mem(mf: &m::MirFn, ms: &m::MirSimd, ins: &m::MInst, cr: &mut place::Core, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let cc = (ms.aux & 0xFFFF) as u16;
    let lt = lane_type(ms.src_ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(ms.src_ty, 8);
    let (ok, mem, has_rel, rkind, rsym, radd) = resolve_simd_mem(mf, ms, ins, cr, cfg);
    if !ok {
        return false;
    }
    if nb == 64 {
        emit_k_cmp_mem(c, cc, ms.src_ty, 2, rx, mem);
        if has_rel {
            reloc_rip(cr, c, rkind, rsym, radd);
        }
        let m_opc = ast::pick(eb <= 2, 0x28u32, 0x38u32);
        c.evex_rr(0xF3, 2, m_opc, eb == 2 || eb == 8, rd, 0, 2);
        return true;
    }
    if !is_float(lt) {
        if cc != C_EQ && cc != C_SGT || nb > 32 {
            return false;
        }
        let (mm, opc) = if eb == 8 {
            if !(cfg.avx || nb == 32) {
                return false;
            }
            (2u32, ast::pick(cc == C_EQ, 0x29u32, 0x37u32))
        } else {
            (1u32, ast::pick(cc == C_EQ, 0x74u32, 0x64u32) + eb.trailing_zeros() as u32)
        };
        if cfg.avx || nb == 32 {
            c.vex_rm(0x66, mm, opc, false, nb == 32, rd, rx, mem);
        } else {
            if rd != rx {
                c.vmov(rd, rx);
            }
            c.rm(0x66, 0x0F00 | opc, false, rd, mem, false);
        }
        if has_rel {
            reloc_rip(cr, c, rkind, rsym, radd);
        }
        return true;
    }
    if nb > 32 {
        return false;
    }
    let imm: u32 = if cc == C_OEQ {
        0
    } else if cc == C_OLT {
        1
    } else if cc == C_OLE {
        2
    } else if cc == C_OGT {
        if !(cfg.avx || nb == 32) {
            return false;
        }
        0x0E
    } else if cc == C_OGE {
        if !(cfg.avx || nb == 32) {
            return false;
        }
        0x0D
    } else {
        4
    };
    let pfx: u32 = (lt == T_F64) as u32 * 0x66;
    if cfg.avx || nb == 32 {
        c.vex_rm(pfx, 1, 0xC2, false, nb == 32, rd, rx, mem);
    } else {
        if rd != rx {
            c.vmov(rd, rx);
        }
        c.rm(pfx, 0x0FC2, false, rd, mem, false);
    }
    c.byte(imm);
    if has_rel {
        reloc_rip(cr, c, rkind, rsym, radd);
    }
    return true;
}

fn emit_ptest(ms: &m::MirSimd, ins: &m::MInst, c: &mut x::Code, cfg: &m::MirCfg) bool {
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let nb = type_bytes(ms.src_ty, 8);
    if nb == 32 || cfg.avx {
        c.vex_rr(0x66, 2, 0x17, false, nb == 32, rx, 0, rx);
    } else {
        c.sse_rr(0x66, 0x0F3817, rx, rx);
    }
    return true;
}

fn emit_splat_mem(
    mf: &m::MirFn,
    ms: &m::MirSimd,
    ins: &m::MInst,
    cr: &mut place::Core,
    c: &mut x::Code,
    cfg: &m::MirCfg,
) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let lt = lane_type(ms.ty);
    let nb = type_bytes(ms.ty, 8);
    let dd = lt == T_F64;
    let (ok, mem, has_rel, rkind, rsym, radd) = resolve_simd_mem(mf, ms, ins, cr, cfg);
    if !ok || !is_float(lt) {
        return false;
    }
    if nb == 64 {
        c.evex_rm(0x66, 2, 0x18 + dd as u32, dd, 2, rd, 0, mem, ast::pick(dd, 8i32, 4i32));
    } else if nb == 32 {
        c.vex_rm(0x66, 2, 0x18 + dd as u32, false, true, rd, 0, mem);
    } else {
        return false;
    }
    if has_rel {
        reloc_rip(cr, c, rkind, rsym, radd);
    }
    return true;
}

fn emit_vec_bin_bcst(
    mf: &m::MirFn,
    ms: &m::MirSimd,
    ins: &m::MInst,
    cr: &mut place::Core,
    c: &mut x::Code,
    cfg: &m::MirCfg,
) bool {
    let rd = (ins.dst - m::FP_BASE) as u8;
    let rx = (ins.src0 - m::FP_BASE) as u8;
    let op = (ms.aux & 0xFF) as u8;
    let lt = lane_type(ms.ty);
    let eb = type_bytes(lt, 8);
    let nb = type_bytes(ms.ty, 8);
    let w = evex_of_op(op, lt);
    if w == NONE || nb != 64 {
        return false;
    }
    let (ok, mem, has_rel, rkind, rsym, radd) = resolve_simd_mem(mf, ms, ins, cr, cfg);
    if !ok {
        return false;
    }
    c.evex_rm_bcst(w >> 16 & 0xFF, w >> 8 & 0xFF, w & 0xFF, w >> 24 != 0, 2, rd, rx, mem, eb as i32);
    if has_rel {
        reloc_rip(cr, c, rkind, rsym, radd);
    }
    return true;
}

/// Emit one post-RA `MI_SIMD` instruction (`mf.simds[ins.imm_idx]`) into `c`; return false if the sub-kind is unsupported.
pub(package) fn emit_simd(mf: &m::MirFn, ins: &m::MInst, cr: &mut place::Core, c: &mut x::Code, cfg: &m::MirCfg) bool {
    if ins.imm_idx as usize >= mf.simds.len() {
        return false;
    }
    let ms = &mf.simds[ins.imm_idx as usize];
    return switch ms.kind {
        m::MS_VEC_BIN => emit_vec_bin(ms, ins, cr, c, cfg),
        m::MS_VEC_BIN_MEM => emit_vec_bin_mem(mf, ms, ins, cr, c, cfg),
        m::MS_PTEST => emit_ptest(ms, ins, c, cfg),
        m::MS_VCMP_MEM => emit_vcmp_mem(mf, ms, ins, cr, c, cfg),
        m::MS_SPLAT_MEM => emit_splat_mem(mf, ms, ins, cr, c, cfg),
        m::MS_VEC_BIN_BCST => emit_vec_bin_bcst(mf, ms, ins, cr, c, cfg),
        m::MS_K1_CMP => {
            let rx = (ins.src0 - m::FP_BASE) as u8;
            let ry = (ins.src1 - m::FP_BASE) as u8;
            emit_k1_cmp(c, (ms.aux & 0xFFFF) as u16, ms.src_ty, rx, ry);
            true
        },
        m::MS_VEC_FMA => {
            let rd = (ins.dst - m::FP_BASE) as u8;
            let s0 = (ins.src0 - m::FP_BASE) as u8;
            let s1 = (ins.src1 - m::FP_BASE) as u8;
            let sb = (ins.base - m::FP_BASE) as u8;
            let (ra, rb, rc) = if ms.aux == 1 {
                (s1, sb, s0)
            } else if ms.aux == 3 {
                (s1, s0, sb)
            } else {
                (s0, s1, sb)
            };
            emit_fma_vec(c, type_bytes(ms.ty, 8), lane_type(ms.ty) == T_F64, rd, ra, rb, rc);
            true
        },
        m::MS_VCMP => {
            let rd = (ins.dst - m::FP_BASE) as u8;
            let rx = (ins.src0 - m::FP_BASE) as u8;
            let ry = (ins.src1 - m::FP_BASE) as u8;
            emit_vcmp_reg(c, cfg, ms.aux as u16, ms.src_ty, rd, rx, ry);
            true
        },
        m::MS_VSEL => emit_vsel(ms, ins, c, cfg),
        m::MS_SPLAT => emit_splat(ms, ins, c, cfg),
        m::MS_VINSERT => emit_vinsert(ms, ins, c, cfg),
        m::MS_VEXTRACT => emit_vextract(ms, ins, c, cfg),
        m::MS_VZIP => emit_vzip(ms, ins, cr, c, cfg),
        m::MS_VUNZIP => emit_vunzip(ms, ins, c, cfg),
        m::MS_VCONV => emit_vconv(ms, ins, cr, c, cfg),
        m::MS_VSUMW => emit_vsumw(ms, ins, c, cfg),
        m::MS_VMULW => emit_vmulw(ms, ins, c, cfg),
        m::MS_VDOT => emit_vdot(ms, ins, c, cfg),
        m::MS_VOP_MASK => emit_vop_mask(ms, ins, c, cfg),
        m::MS_VOP_CHOOSE => emit_vop_choose(ms, ins, cr, c, cfg),
        m::MS_VOP_REDUCE => emit_vop_reduce(ms, ins, c, cfg),
        m::MS_VOP_HALF => emit_vop_half(ms, ins, c, cfg),
        m::MS_VOP_IDIOM => emit_vop_idiom(mf, ms, ins, cr, c, cfg),
        m::MS_VOP_MASKED_MEM => emit_vop_masked_mem(ms, ins, cr, c, cfg),
        _ => false,
    };
}
