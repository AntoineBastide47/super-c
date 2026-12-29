// AArch64 virtual-register MIR instruction selection: lowers LIR functions into `a64vmir::MFunc`
// blocks and virtual-register instructions ahead of greedy register allocation and encoding.

import lir::ir as *;
import lir::ir as ir;
import ir::core as core;
import codegen::abi as ab;
import target::aapcs64 as cc;
import codegen::greedy_ra as gra;
import codegen::live as lv;
import codegen::obj as ob;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import target::a64 as a;
import target::a64vmir as m;
import target::table as tgt;
import target::assembler as asmr;
import lir::verify as lver;
import ast::ast as ast;
import lir::switches as sws;

// Rewrite `bsl <mask>, <yes>, <no>` into `bif <yes>, <no>, <mask>` (`k == 1`) or `bit <no>, <yes>, <mask>` (`k == 2`).
fn a64_select_form(tx: str, k: u32) String {
    let ops = tx.slice(4, tx.len());
    let c1 = ops.find(", ") as usize;
    let rest = ops.slice(c1 + 2, ops.len());
    let c2 = rest.find(", ") as usize;
    let mask = ops.slice(0, c1);
    let yes = rest.slice(0, c2);
    let no = rest.slice(c2 + 2, rest.len());
    let mut s = String::new();
    if k == 1 {
        s.push_str("bif ");
        s.push_str(yes);
        s.push_str(", ");
        s.push_str(no);
    } else {
        s.push_str("bit ");
        s.push_str(no);
        s.push_str(", ");
        s.push_str(yes);
    }
    s.push_str(", ");
    s.push_str(mask);
    return s;
}

// Parse a comma-separated vector-register operand (`v<n>.<arr>`) -> `(reg_num, suffix_start)`.
const fn parse_vreg_op(op: str) (u32, usize) {
    if op.len() < 4 || op.byte_at(0) != b'v' {
        return (NONE, 0);
    }
    let dot = op.find(".");
    if dot < 2 {
        return (NONE, 0);
    }
    let r = switch op.slice(1, dot as usize).parse_u32() {
        Some(x) => x,
        None => 99u32,
    };
    if r > 31 {
        return (NONE, 0);
    }
    return (r, dot as usize);
}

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

// Whether an instruction of a loop reads narrow parameter `v` zero-extended.
const fn loop_zext(cr: &place::Core, v: Value) bool {
    let b = cr.b();
    for k in 0..b.blocks.len() {
        if cr.lv.inner[k] == NONE {
            continue;
        }
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            let op = t.op;
            let reads = t.a == v || t.b == v && (op == O_ICMP || op == O_UDIV || op == O_UREM);
            if reads && (op == O_ICMP && (t.aux <= C_NE || t.aux >= C_ULT && t.aux <= C_UGE) || op == O_ZEXT || op == O_LSHR && t.a == v || op == O_UDIV || op == O_UREM) {
                return true;
            }
        }
    }
    return false;
}

const fn bit(r: u32) u64 {
    return 1u64 << r as u64;
}

const fn in_vreg(ty: u8) bool {
    if !is_vec(ty) {
        return false;
    }
    let nb = type_bytes(ty, 8);
    return nb == 8 || nb == 16;
}

const fn is_fp_ty(ty: u8) bool {
    return is_float(ty) || in_vreg(ty);
}

const fn is_mem_ty(ty: u8) bool {
    return is_vec(ty) && !in_vreg(ty);
}

const fn mask_of(bits: u32) u64 {
    return if bits >= 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1
    };
}

const fn sign_ext_imm(v: u64, bits: u32) i64 {
    if bits >= 64 {
        return v as i64;
    }
    let s = (64 - bits) as u64;
    return (v << s) as i64 >> s as i64;
}

const fn imm_fits_1inst(v0: u64, sf: bool) bool {
    let v = if sf {
        v0
    } else {
        v0 & 0xFFFFFFFFu64
    };
    let nh: u32 = if sf {
        4
    } else {
        2
    };
    let mut nz: u32 = 0;
    let mut nf: u32 = 0;
    for i in 0..nh {
        let h = v >> (i * 16) as u64 & 0xFFFFu64;
        if h != 0 {
            nz += 1;
        }
        if h != 0xFFFFu64 {
            nf += 1;
        }
    }
    return nz <= 1 || nf <= 1 || a::logical_imm(v, sf) != 0xFFFFFFFFu32;
}

const fn is_noret_name(nm: str) bool {
    return nm == "abort" || nm == "__stack_chk_fail" || nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail";
}

const fn a64_clobber_reg(s: str) u32 {
    if s.len() < 2 {
        return NONE;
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
        return NONE;
    }
    let c = s.byte_at(0);
    if c == b'x' || c == b'w' {
        return n;
    }
    if c == b'v' || c == b'd' || c == b's' || c == b'q' || c == b'b' || c == b'h' || c == b'z' {
        return m::FP_BASE + n;
    }
    return NONE;
}

const fn a64_cond(c: u16) u32 {
    return switch c {
        ir::C_EQ => a::EQ,
        ir::C_NE => a::NE,
        ir::C_SLT => a::LT,
        ir::C_SLE => a::LE,
        ir::C_SGT => a::GT,
        ir::C_SGE => a::GE,
        ir::C_ULT => a::LO,
        ir::C_ULE => a::LS,
        ir::C_UGT => a::HI,
        ir::C_UGE => a::HS,
        _ => a::AL,
    };
}

const fn a64_fcond(c: u16) u32 {
    return switch c {
        ir::C_OEQ => a::EQ,
        ir::C_ONE => a::NE,
        ir::C_OLT => a::MI,
        ir::C_OLE => a::LS,
        ir::C_OGT => a::GT,
        ir::C_OGE => a::GE,
        ir::C_UNO => a::VS,
        ir::C_UEQ => a::EQ,
        ir::C_UNE => a::NE,
        ir::C_ULT => a::LT,
        ir::C_ULE => a::LE,
        ir::C_UGT => a::HI,
        ir::C_UGE => a::PL,
        _ => a::AL,
    };
}

const fn swap_icmp(c: u16) u16 {
    return switch c {
        ir::C_SLT => C_SGT,
        ir::C_SLE => C_SGE,
        ir::C_SGT => C_SLT,
        ir::C_SGE => C_SLE,
        ir::C_ULT => C_UGT,
        ir::C_ULE => C_UGE,
        ir::C_UGT => C_ULT,
        ir::C_UGE => C_ULE,
        _ => c,
    };
}

// Immediate add/sub fit check for 12-bit unshifted or 12-bit << 12.
const fn addsub_imm_enc(v: u64) (bool, u32, bool) {
    if v < 4096 {
        return (true, v as u32, false);
    }
    if (v & 0xFFF) == 0 && v >> 12 < 4096 {
        return (true, (v >> 12) as u32, true);
    }
    return (false, 0u32, false);
}

const fn imm_insts_count(v0: u64, sf: bool) u32 {
    let v = if sf {
        v0
    } else {
        v0 & 0xFFFFFFFF
    };
    let nh: u32 = if sf {
        4
    } else {
        2
    };
    let mut zeros: u32 = 0;
    let mut ones: u32 = 0;
    for k in 0..nh {
        let h = v >> (16 * k) as u64 & 0xFFFF;
        if h == 0 {
            zeros += 1;
        } else if h == 0xFFFF {
            ones += 1;
        }
    }
    let best = if zeros > ones {
        zeros
    } else {
        ones
    };
    if best >= nh - 1 {
        return 1;
    }
    if a::logical_imm(v, sf) != NONE {
        return 1;
    }
    if sf && nh - best >= 3 {
        for k in 0..4u32 {
            for j in 0..4u32 {
                if j != k {
                    let c = v & ~(0xFFFFu64 << (16 * k) as u64) | (v >> (16 * j) as u64 & 0xFFFF) << (16 * k) as u64;
                    if a::logical_imm(c, true) != NONE {
                        return 2;
                    }
                }
            }
        }
    }
    return nh - best;
}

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

// Deferred edge-copy / switch split block appended after lowering the main LIR blocks.
struct EdgeBlock {
    succ0: u32,
    succ1: u32,
    freq: u32,
    loop_depth: u16,
    flags: u16,
    insts: Vector<m::MInst>,
}

// Addressing mode extracted from a LIR pointer operand.
struct Addr {
    kind: u8, // 0=base+disp, 1=base+idx(ext/scale), 2=sym_direct
    base: u32, // GP vreg, or MEM_SP_SLOT / MEM_ARG / MEM_OUT
    idx: u32, // GP vreg (for kind==1)
    disp: i32, // byte offset (kind==0) or mf.syms idx (kind==2)
    sub: u8, // AI_LOAD_IX sub (0=lsl0,1=lslS,2=uxtw0,3=uxtwS,4=sxtw0,5=sxtwS)
}

// Per-function instruction selection state mapping LIR values to virtual registers and stack slots.
struct Isel {
    vmap: Vector<u32>,
    vmap_hi: Vector<u32>,
    flag_map: Vector<u32>,
    vslot: Vector<i32>,
    clean: Vector<bool>,
    folded: Vector<bool>,
    zext_vreg: Vector<u32>,
    zext_blk: Vector<u32>,
    sym_vreg: Vector<u32>,
    sym_blk: Vector<u32>,
    agg_part_base: Vector<u32>,
    agg_part_cnt: Vector<u8>,
    agg_part_off: Vector<u16>,
    agg_part_sz: Vector<u8>,
    agg_part_fp: Vector<bool>,
    agg_part_vreg: Vector<u32>,
    ref_vreg: Vector<u32>,
    salias_ptr: Vector<u32>,
    salias_x: Vector<u32>,
    shared_mem: Vector<bool>,
    ret_load: u32,
    into_store: u32,
    blk_to_mir: Vector<u32>,
    edge_blks: Vector<EdgeBlock>,
    sret_vreg: u32,
    tail_ret: u32,
    cur_line: u32,
    cur_mblk: u32,
    in_warm: bool,
    entry_called: bool,
    entry_has_preds: bool,
    has_ret_stores: bool,
    ret_part_vreg: [u32; 4],
    pv: Value,
    psz: u32,
    pc: u16,
    pa: Value,
    pb: Value,
    live_cmp: u32,
    live_cmp_cc: u32,
    live_cmp_at: u32,
    live_cmp_mblk: u32,
    ni: u32,
}

extend Isel {
    fn new(ni: u32, np: u32, nb: u32, nslots: usize) Self {
        let nv = (ni + np) as usize;
        let mut s = Self {
            vmap: Vector::<u32>::new(),
            vmap_hi: Vector::<u32>::new(),
            flag_map: Vector::<u32>::new(),
            vslot: Vector::<i32>::new(),
            clean: Vector::<bool>::new(),
            folded: Vector::<bool>::new(),
            zext_vreg: Vector::<u32>::new(),
            zext_blk: Vector::<u32>::new(),
            sym_vreg: Vector::<u32>::new(),
            sym_blk: Vector::<u32>::new(),
            agg_part_base: Vector::<u32>::new(),
            agg_part_cnt: Vector::<u8>::new(),
            agg_part_off: Vector::<u16>::new(),
            agg_part_sz: Vector::<u8>::new(),
            agg_part_fp: Vector::<bool>::new(),
            agg_part_vreg: Vector::<u32>::new(),
            ref_vreg: Vector::<u32>::new(),
            salias_ptr: Vector::<u32>::new(),
            salias_x: Vector::<u32>::new(),
            shared_mem: Vector::<bool>::new(),
            ret_load: NONE,
            into_store: NONE,
            blk_to_mir: Vector::<u32>::new(),
            edge_blks: Vector::<EdgeBlock>::new(),
            sret_vreg: m::NO_REG,
            tail_ret: NONE,
            cur_line: 0,
            cur_mblk: 0,
            in_warm: true,
            entry_called: false,
            entry_has_preds: false,
            has_ret_stores: false,
            ret_part_vreg: [m::NO_REG; 4],
            pv: VNONE,
            psz: 0,
            pc: 0,
            pa: VNONE,
            pb: VNONE,
            live_cmp: NONE,
            live_cmp_cc: 0,
            live_cmp_at: 0,
            live_cmp_mblk: m::NONE_BLK,
            ni: ni,
        };
        fill(&mut s.vmap, nv, m::NO_REG);
        fill(&mut s.vmap_hi, nv, m::NO_REG);
        fill(&mut s.flag_map, ni as usize, m::NO_REG);
        fill(&mut s.vslot, nv, -1i32);
        fill(&mut s.clean, nv, false);
        fill(&mut s.folded, ni as usize, false);
        fill(&mut s.zext_vreg, nv, m::NO_REG);
        fill(&mut s.zext_blk, nv, m::NONE_BLK);
        fill(&mut s.sym_vreg, ni as usize, m::NO_REG);
        fill(&mut s.sym_blk, ni as usize, m::NONE_BLK);
        fill(&mut s.agg_part_base, nv, NONE);
        fill(&mut s.agg_part_cnt, nv, 0u8);
        fill(&mut s.ref_vreg, nv, m::NO_REG);
        fill(&mut s.salias_ptr, nslots, m::NO_REG);
        fill(&mut s.salias_x, nslots, NONE);
        fill(&mut s.shared_mem, nv, false);
        fill(&mut s.blk_to_mir, nb as usize, m::NONE_BLK);
        return s;
    }

    const fn vx(self: &Self, v: Value) u32 {
        return if (v & VPARAM) != 0 {
            self.ni + (v & ~VPARAM)
        } else {
            v & ~(VPARAM | VFLAG)
        };
    }

    fn ensure_vreg(self: &mut Self, mf: &mut m::MirFn, x: u32, ty: u8) u32 {
        if self.vmap[x as usize] == m::NO_REG {
            let fp = is_fp_ty(ty);
            let sz: u8 = if in_vreg(ty) {
                type_bytes(ty, 8) as u8
            } else {
                8u8
            };
            self.vmap[x as usize] = mf.new_vreg(fp, sz);
        }
        return self.vmap[x as usize];
    }

    fn ensure_i128(self: &mut Self, mf: &mut m::MirFn, x: u32) (u32, u32) {
        if self.vmap[x as usize] == m::NO_REG {
            self.vmap[x as usize] = mf.new_vreg(false, 8);
            self.vmap_hi[x as usize] = mf.new_vreg(false, 8);
        }
        return (self.vmap[x as usize], self.vmap_hi[x as usize]);
    }

    fn ensure_slot(self: &mut Self, cr: &mut place::Core, x: u32, ty: u8) i32 {
        if self.vslot[x as usize] < 0 {
            let sz = type_bytes(ty, 8);
            let al = type_align(ty, 8);
            self.vslot[x as usize] = cr.slot_alloc(
                sz,
                if al < 16 {
                    16
                } else {
                    al
                },
            ) as i32;
        }
        return self.vslot[x as usize];
    }

    fn push_ins(self: &Self, mf: &mut m::MirFn, mut ins: m::MInst) u32 {
        ins.line_idx = self.cur_line;
        let idx = mf.insts.len() as u32;
        mf.insts.push(ins);
        return idx;
    }

    fn emit_copy(self: &Self, mf: &mut m::MirFn, dst: u32, src: u32, fp: bool, sz: u8) u32 {
        let mut ins = m::minit(m::AI_COPY, sz);
        ins.dst = dst;
        ins.src0 = src;
        if fp {
            ins.fl |= m::AIF_FP;
        }
        return self.push_ins(mf, ins);
    }

    fn emit_movi(self: &Self, mf: &mut m::MirFn, dst: u32, val: u64, sf: bool, remat: bool) u32 {
        let mut ins = m::minit(
            m::AI_MOVI,
            if sf {
                8u8
            } else {
                4u8
            },
        );
        ins.dst = dst;
        ins.imm_idx = mf.add_imm(val as i64);
        if sf {
            ins.fl |= m::AIF_64;
        }
        if remat {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
        return idx;
    }

    fn emit_fmovi(self: &Self, mf: &mut m::MirFn, dst: u32, w0: u64, w1: u64, sz: u8, remat: bool) u32 {
        let mut ins = m::minit(m::AI_FMOVI, sz);
        ins.dst = dst;
        ins.fl |= m::AIF_FP;
        let idx_imm = mf.add_imm(w0 as i64);
        if sz == 16 {
            let _ = mf.add_imm(w1 as i64);
        }
        ins.imm_idx = idx_imm;
        if remat {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
        return idx;
    }

    fn emit_adroff(self: &Self, mf: &mut m::MirFn, dst: u32, base: u32, disp: i32, remat: bool) u32 {
        let mut ins = m::minit(m::AI_ADROFF, 8);
        ins.dst = dst;
        ins.base = base;
        ins.disp = disp;
        ins.fl |= m::AIF_64;
        if remat && base >= m::MEM_OUT {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && base >= m::MEM_OUT && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
        return idx;
    }

    fn emit_raw(
        self: &Self,
        mf: &mut m::MirFn,
        word: u32,
        raw_fl: u8,
        dst: u32,
        src0: u32,
        src1: u32,
        src2: u32,
        fl: u16,
    ) u32 {
        let mut ins = m::minit(m::AI_RAW, 8);
        ins.sub = raw_fl;
        ins.imm_idx = word;
        ins.dst = dst;
        ins.src0 = src0;
        ins.src1 = src1;
        ins.src2 = src2;
        ins.fl = fl;
        return self.push_ins(mf, ins);
    }

    fn emit_raw1(self: &Self, mf: &mut m::MirFn, word: u32, dst: u32, src0: u32, fl: u16) u32 {
        return self.emit_raw(mf, word, m::RAW_RD | m::RAW_RN, dst, src0, m::NO_REG, m::NO_REG, fl);
    }

    fn emit_raw2(self: &Self, mf: &mut m::MirFn, word: u32, dst: u32, src0: u32, src1: u32, fl: u16) u32 {
        return self.emit_raw(mf, word, m::RAW_RD | m::RAW_RN | m::RAW_RM, dst, src0, src1, m::NO_REG, fl);
    }

    fn emit_raw3(self: &Self, mf: &mut m::MirFn, word: u32, dst: u32, src0: u32, src1: u32, src2: u32, fl: u16) u32 {
        return self.emit_raw(mf, word, m::RAW_RD | m::RAW_RN | m::RAW_RM | m::RAW_RA, dst, src0, src1, src2, fl);
    }

    fn emit_raw_tied(
        self: &Self,
        mf: &mut m::MirFn,
        word: u32,
        raw_fl: u8,
        dst: u32,
        tied_in: u32,
        rn: u32,
        rm: u32,
        fl: u16,
    ) u32 {
        return self.emit_raw(mf, word, raw_fl | m::RAW_RD_TIED, dst, tied_in, rn, rm, fl | m::AIF_TIED);
    }

    fn emit_load(
        self: &Self,
        mf: &mut m::MirFn,
        dst: u32,
        base: u32,
        disp: i32,
        sz: u8,
        fp: bool,
        signed: bool,
        fl: u16,
    ) u32 {
        let mut ins = m::minit(m::AI_LOAD, sz);
        ins.dst = dst;
        ins.base = base;
        ins.disp = disp;
        ins.fl = fl | if fp {
            m::AIF_FP
        } else {
            0u16
        } | if signed {
            m::AIF_SIGNED
        } else {
            0u16
        };
        return self.push_ins(mf, ins);
    }

    fn emit_store(self: &Self, mf: &mut m::MirFn, src: u32, base: u32, disp: i32, sz: u8, fp: bool, fl: u16) u32 {
        let mut ins = m::minit(m::AI_STORE, sz);
        ins.src0 = src;
        ins.base = base;
        ins.disp = disp;
        ins.fl = fl | if fp {
            m::AIF_FP
        } else {
            0u16
        };
        return self.push_ins(mf, ins);
    }

    fn emit_store_part(self: &Self, mf: &mut m::MirFn, pr: u32, base: u32, disp: i32, pa: ab::Part) {
        if pa.v || pa.size == 1 || pa.size == 2 || pa.size == 4 || pa.size == 8 || pa.size == 16 {
            self.emit_store(mf, pr, base, disp, pa.size, pa.v, 0);
            return;
        }
        let n: u32 = pa.size;
        let mut at: u32 = 0;
        let mut cur = pr;
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step: u32 = if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            self.emit_store(mf, cur, base, disp + at as i32, step as u8, false, 0);
            at += step;
            if at < n {
                let nxt = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::lsr_imm(true, 0, 0, 8 * step), nxt, cur, m::AIF_64);
                cur = nxt;
            }
        }
    }

    fn emit_load_part(self: &Self, mf: &mut m::MirFn, pr: u32, base: u32, disp: i32, pa: ab::Part) {
        if pa.v || pa.size == 1 || pa.size == 2 || pa.size == 4 || pa.size == 8 || pa.size == 16 {
            self.emit_load(mf, pr, base, disp, pa.size, pa.v, false, 0);
            return;
        }
        let n: u32 = pa.size;
        let mut at: u32 = 0;
        let mut acc = m::NO_REG;
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step: u32 = if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            let piece = mf.new_vreg(false, 8);
            self.emit_load(mf, piece, base, disp + at as i32, step as u8, false, false, 0);
            if at == 0 {
                acc = piece;
            } else {
                let nxt = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 8 * at), nxt, acc, piece, m::AIF_64);
                acc = nxt;
            }
            at += step;
        }
        self.emit_copy(mf, pr, acc, false, 8);
    }

    fn emit_copy_slots(self: &Self, mf: &mut m::MirFn, dst_base: u32, doff: i32, src_base: u32, soff: i32, len: u32) u32 {
        let mut ins = m::minit(m::AI_MEM_COPY_SLOTS, 8);
        ins.base = dst_base;
        ins.src0 = src_base;
        ins.disp = len as i32;
        let packed = (doff as u32) as u64 | (soff as u32) as u64 << 32;
        ins.imm_idx = mf.add_imm(packed as i64);
        return self.push_ins(mf, ins);
    }

    // Read a LIR scalar / in-vreg value into a virtual register (materializing folded constants/addrs on demand).
    fn val_reg(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value) u32 {
        return self.val_reg_impl(cr, cfg, mf, v, true);
    }

    fn val_reg_impl(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        allow_cache: bool,
    ) u32 {
        if v == VNONE {
            return m::NO_REG;
        }
        if (v & VFLAG) != 0 {
            let fi = (v & ~VFLAG) as usize;
            if self.flag_map[fi] == m::NO_REG {
                self.flag_map[fi] = mf.new_vreg(false, 8);
            }
            return self.flag_map[fi];
        }
        let x = self.vx(v);
        if self.vmap[x as usize] != m::NO_REG && ((v & (VPARAM | VFLAG)) != 0 || !self.folded[x as usize]) {
            return self.vmap[x as usize];
        }
        // Materialize on-demand (e.g. a folded constant, slotaddr, or symaddr).
        let b = cr.b();
        if (v & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[x as usize];
            if t.op == O_ICONST {
                if allow_cache && self.sym_blk[x as usize] == self.cur_mblk && self.sym_vreg[x as usize] != m::NO_REG {
                    return self.sym_vreg[x as usize];
                }
                let d = mf.new_vreg(false, 8);
                let u = t.b as u64 << 32 | t.a as u64;
                let sf = type_bytes(t.ty, 8) == 8;
                self.emit_movi(mf, d, u & mask_of(type_bits(t.ty, 8)), sf, true);
                if allow_cache {
                    self.sym_vreg[x as usize] = d;
                    self.sym_blk[x as usize] = self.cur_mblk;
                }
                return d;
            }
            if t.op == O_FCONST {
                let d = mf.new_vreg(true, 8);
                let u = t.b as u64 << 32 | t.a as u64;
                let sz = type_bytes(t.ty, 8) as u8;
                self.emit_fmovi(mf, d, u, 0, sz, true);
                return d;
            }
            if t.op == O_SLOTADDR {
                let s = t.a as usize;
                if s < self.salias_ptr.len() && self.salias_ptr[s] != m::NO_REG {
                    return self.salias_ptr[s];
                }
                let d = mf.new_vreg(false, 8);
                let off = cr.slot_off[s] as i32;
                self.emit_adroff(mf, d, m::MEM_SP_SLOT, off, true);
                return d;
            }
            if t.op == O_SYMADDR {
                if allow_cache && self.sym_blk[x as usize] == self.cur_mblk && self.sym_vreg[x as usize] != m::NO_REG {
                    return self.sym_vreg[x as usize];
                }
                let d = mf.new_vreg(false, 8);
                self.emit_symaddr_into(cr, cfg, mf, d, t.a, t.b as i32);
                if allow_cache {
                    self.sym_vreg[x as usize] = d;
                    self.sym_blk[x as usize] = self.cur_mblk;
                }
                return d;
            }
            if t.op == O_WCONST && in_vreg(t.ty) {
                let d = mf.new_vreg(true, type_bytes(t.ty, 8) as u8);
                let (w0, w1) = self.wconst_words(b, t);
                self.emit_fmovi(mf, d, w0, w1, type_bytes(t.ty, 8) as u8, true);
                return d;
            }
        }
        return self.ensure_vreg(mf, x, cr.vt(v));
    }

    // Read a LIR `i128` value as `(v_lo, v_hi)`.
    fn val_i128(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, v: Value) (u32, u32) {
        let x = self.vx(v);
        if (v & (VPARAM | VFLAG)) == 0 && self.folded[x as usize] {
            let t = cr.b().insts[x as usize];
            if t.op == O_ICONST {
                let lo_val = t.b as u64 << 32 | t.a as u64;
                let hi_val = if lo_val as i64 < 0 {
                    ~0u64
                } else {
                    0u64
                };
                let vlo = mf.new_vreg(false, 8);
                let vhi = mf.new_vreg(false, 8);
                self.emit_movi(mf, vlo, lo_val, true, true);
                self.emit_movi(mf, vhi, hi_val, true, true);
                return (vlo, vhi);
            }
            if t.op == O_WCONST {
                let (lo_val, hi_val) = self.wconst_words(cr.b(), t);
                let vlo = mf.new_vreg(false, 8);
                let vhi = mf.new_vreg(false, 8);
                self.emit_movi(mf, vlo, lo_val, true, true);
                self.emit_movi(mf, vhi, hi_val, true, true);
                return (vlo, vhi);
            }
        }
        return self.ensure_i128(mf, x);
    }

    const fn wconst_words(self: &Self, b: &Body, t: Inst) (u64, u64) {
        let nb = type_bytes(t.ty, 8);
        let base = t.a as usize;
        let w0: u64 = if base < b.words.len() {
            b.words[base]
        } else {
            0u64
        };
        let w1: u64 = if nb >= 16 && base + 1 < b.words.len() {
            b.words[base + 1]
        } else {
            0u64
        };
        return (w0, w1);
    }

    // Emit a 32->64 zero-extending move (`mov wD, wS`) unless `src_val` is already zero-extended to 64 bits.
    fn emit_zext32_to_64(self: &Self, cr: &place::Core, mf: &mut m::MirFn, dst: u32, src_val: Value, rn: u32) {
        if type_bits(cr.vt(src_val), 8) <= 32 && (cr.is_clean_z(src_val, true) || (src_val & (VPARAM | VFLAG)) == 0 && self.clean[src_val as usize]) {
            self.emit_copy(mf, dst, rn, false, 8);
            return;
        }
        let id = self.emit_copy(mf, dst, rn, false, 4);
        mf.insts.index_mut(id as usize).fl |= m::AIF_NO_COALESCE;
    }

    // Ensure narrow integer (`i1`, `i8`, `i16`) is zero-extended in a 32-bit GP register.
    fn val_zext(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value, ty: u8) u32 {
        let r = self.val_reg(cr, cfg, mf, v);
        let bits = type_bits(ty, 8);
        if bits >= 32 {
            return r;
        }
        let x = self.vx(v) as usize;
        if self.clean[x] || cr.is_clean_z(v, false) || cr.arrived_ext(v, false) {
            return r;
        }
        if (self.zext_blk[x] == self.cur_mblk || self.zext_blk[x] == 0) && self.zext_vreg[x] != m::NO_REG {
            return self.zext_vreg[x];
        }
        let d = mf.new_vreg(false, 8);
        if bits == 1 {
            self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), d, r, 0);
        } else {
            self.emit_raw1(mf, a::uxt(0, 0, bits), d, r, 0);
        }
        self.zext_vreg[x] = d;
        self.zext_blk[x] = self.cur_mblk;
        return d;
    }

    // Ensure narrow integer (`i1`, `i8`, `i16`) is sign-extended to 32 (or 64 if `sf`) bits.
    fn val_sext(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value, ty: u8, sf: bool) u32 {
        let r = self.val_reg(cr, cfg, mf, v);
        let bits = type_bits(ty, 8);
        if bits >= 64 || !sf && (bits >= 32 || cr.arrived_ext(v, true)) {
            return r;
        }
        let d = mf.new_vreg(false, 8);
        self.emit_raw1(
            mf,
            a::sxt(sf, 0, 0, bits),
            d,
            r,
            if sf {
                m::AIF_64
            } else {
                0u16
            },
        );
        return d;
    }

    fn emit_symaddr_into(
        self: &Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        dst: u32,
        lir_sym: u32,
        addend: i32,
    ) {
        let p = cr.p();
        let b = cr.b();
        let ps = p.syms[b.syms[lir_sym as usize] as usize];
        let sub: u8 = if ps.kind == SK_TLS {
            if cfg.elf {
                m::SYM_TLSDESC_ELF
            } else {
                m::SYM_TLV_MACHO
            }
        } else if ps.ext || cfg.elf && p.pic && ps.linkage == SL_GLOBAL {
            m::SYM_GOT
        } else {
            m::SYM_DIRECT
        };
        let sidx = mf.add_sym(lir_sym, NONE, addend);
        let mut ins = m::minit(m::AI_SYMADDR, 8);
        ins.dst = dst;
        ins.sub = sub;
        ins.disp = sidx as i32;
        ins.fl = m::AIF_64;
        let remat = sub != m::SYM_TLSDESC_ELF && sub != m::SYM_TLV_MACHO;
        if remat {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
    }

    // Resolve a LIR memory address (`v + extra_off`) into an ARM64 addressing mode (`Addr`).
    fn resolve_addr(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        extra_off: i32,
        acc_bytes: u32,
        allow_sym: bool,
        allow_ix: bool,
    ) Addr {
        let b = cr.b();
        let mut cur = v;
        let mut off: i64 = extra_off;
        // Chase constant `O_PTRADD` chains (bounded).
        let mut hops: u32 = 0;
        while (cur & (VPARAM | VFLAG)) == 0 && hops < 8 {
            let t = b.insts[cur as usize];
            if t.op == O_PTRADD {
                let mut delta: i64 = t.c as i32;
                let mut ok = t.b == VNONE;
                if !ok {
                    let mut k: u64 = 0;
                    if cr.const_of(t.b, &mut k) {
                        let scale = scale_of(t) as i64;
                        delta = delta.wrapping_add((k as i64).wrapping_mul(scale));
                        ok = true;
                    }
                }
                if ok {
                    let next = off.wrapping_add(delta);
                    if next >= -0x7FFFFFF0i64 && next <= 0x7FFFFFF0i64 {
                        off = next;
                        cur = t.a;
                        hops += 1;
                        continue;
                    }
                }
            }
            break;
        }
        // Check stack-allocated aggregate entry parameter / in-reg aggregate return slot -> direct `[sp, #slot_off + off]`.
        if (cur & VPARAM) != 0 {
            let x = self.vx(cur) as usize;
            if self.vslot[x] >= 0 && cr.xty(x as u32) == T_PTR {
                let total = self.vslot[x] as i64 + off;
                if total >= -0x7FFFFFF0i64 && total <= 0x7FFFFFF0i64 {
                    return Addr { kind: 0, base: m::MEM_SP_SLOT, idx: m::NO_REG, disp: total as i32, sub: 0 };
                }
            }
        }
        // Check `O_SLOTADDR` -> aliased caller pointer or direct `[sp, #slot_off + off]`.
        if (cur & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[cur as usize];
            if t.op == O_SLOTADDR {
                let s = t.a as usize;
                if s < self.salias_ptr.len() && self.salias_ptr[s] != m::NO_REG {
                    return Addr { kind: 0, base: self.salias_ptr[s], idx: m::NO_REG, disp: off as i32, sub: 0 };
                }
                let total = cr.slot_off[s] as i64 + off;
                if total >= -0x7FFFFFF0i64 && total <= 0x7FFFFFF0i64 {
                    return Addr { kind: 0, base: m::MEM_SP_SLOT, idx: m::NO_REG, disp: total as i32, sub: 0 };
                }
            }
            // Check direct local `O_SYMADDR` -> `AI_LOAD_SYM`/`AI_STORE_SYM` (`adrp + ldr/str [pageoff]`).
            if allow_sym && t.op == O_SYMADDR && acc_bytes != 0 {
                let p = cr.p();
                let sy = b.syms[t.a as usize];
                let ps = p.syms[sy as usize];
                let direct = ps.kind == SK_DATA && !ps.ext && !(cfg.elf && p.pic && ps.linkage == SL_GLOBAL) && (acc_bytes == 1 || p.defines(
                    sy,
                ));
                let total_add = (t.b as i32) as i64 + off;
                let sym_al_ok = acc_bytes == 1 || 1u32 << p.data_align(sy) >= acc_bytes;
                let al_ok = sym_al_ok && (total_add & acc_bytes as i64 - 1) == 0;
                let range_ok = total_add >= 0 && (cfg.elf || total_add <= 0x7FFFFFi64);
                if direct && al_ok && range_ok {
                    let sidx = mf.add_sym(t.a, NONE, total_add as i32);
                    return Addr { kind: 2, base: m::NO_REG, idx: m::NO_REG, disp: sidx as i32, sub: 0 };
                }
            }
            // Check scaled/extended `O_PTRADD` -> `AI_LOAD_IX`/`AI_STORE_IX` (`[base, idx, lsl/uxtw/sxtw #s]`).
            let sc = if t.op == O_PTRADD {
                scale_of(t)
            } else {
                0u32
            };
            if allow_ix && t.op == O_PTRADD && t.b != VNONE && off + (t.c as i32) as i64 == 0 && (sc == 1 || sc == acc_bytes) {
                let scaled = sc != 1 && acc_bytes > 1;
                let mut ix_v = t.b;
                let mut opt_sub: u8 = if scaled {
                    1u8
                } else {
                    0u8
                };
                if (ix_v & (VPARAM | VFLAG)) == 0 {
                    let it = b.insts[ix_v as usize];
                    if it.op == O_ZEXT && cr.vt(it.a) == T_I32 {
                        ix_v = it.a;
                        opt_sub = if scaled {
                            3u8
                        } else {
                            2u8
                        };
                    } else if it.op == O_SEXT && cr.vt(it.a) == T_I32 {
                        ix_v = it.a;
                        opt_sub = if scaled {
                            5u8
                        } else {
                            4u8
                        };
                    }
                }
                let br = if (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SLOTADDR && cr.slot_off[b.insts[t.a as usize].a as usize] == 0 {
                    m::MEM_SP_SLOT
                } else {
                    self.val_reg(cr, cfg, mf, t.a)
                };
                let ir = self.val_reg(cr, cfg, mf, ix_v);
                return Addr { kind: 1, base: br, idx: ir, disp: 0, sub: opt_sub };
            }
        }
        let br = self.val_reg(cr, cfg, mf, cur);
        return Addr { kind: 0, base: br, idx: m::NO_REG, disp: off as i32, sub: 0 };
    }

    // ---- Entry block: canary, DIT, variadic save area, sret, ABI params ----

    fn lower_entry(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) {
        let b = cr.b();
        if cr.canary >= 0 {
            let mut ins = m::minit(m::AI_CANARY_ST, 8);
            ins.disp = cr.canary as i32;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
        }
        if cfg.dit_slot >= 0 {
            let mut ins = m::minit(m::AI_DIT_ON, 8);
            ins.disp = cfg.dit_slot as i32;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
        }
        if cfg.va_save != NONE {
            for r in cr.self_lay.named_gp as u32..8 {
                mf.entry_mask |= bit(r);
                self.emit_store(mf, r, m::MEM_SP_SLOT, (cfg.va_save + 8 * r) as i32, 8, false, 0);
            }
            for r in cr.self_lay.named_vr as u32..8 {
                mf.entry_mask |= bit(m::FP_BASE + r);
                self.emit_store(mf, m::FP_BASE + r, m::MEM_SP_SLOT, (cfg.va_save + 64 + 16 * r) as i32, 16, true, 0);
            }
        }
        if cr.self_lay.ret.kind == ab::L_SRET {
            mf.entry_mask |= bit(8);
            self.sret_vreg = mf.new_vreg(false, 8);
            self.emit_copy(mf, self.sret_vreg, 8, false, 8);
        }
        let np = b.pool[b.sig as usize];
        let rt = b.pool[b.sig as usize + 2];
        let e0 = b.blocks[0].param_start;
        let arg_base: i32 = if cfg.sp_args {
            0
        } else {
            16
        };

        for k in 0..np {
            let x = self.ni + e0 + k;
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let ty = cr.xty(x);
            let loc = cr.self_lay.locs[k as usize];

            if loc.kind == ab::L_REG {
                if agg {
                    // Keep register-passed aggregate params directly in virtual registers when every use is a
                    // non-volatile aligned load of one of its arrival parts (zero stack frame / zero spills).
                    let pv = VPARAM | e0 + k;
                    let mut all_part_loads = loc.n > 0;
                    if all_part_loads {
                        for j in 0..b.insts.len() {
                            let u = b.insts[j];
                            if u.op == O_LOAD && u.a == pv {
                                let lsz = type_bytes(u.ty, 8);
                                let lfp = is_fp_ty(u.ty);
                                let loff = u.c as i32;
                                if (u.aux & MEM_VOLATILE) != 0 || is_mem_ty(u.ty) || u.ty == T_I128 || loff < 0 {
                                    all_part_loads = false;
                                    break;
                                }
                                let mut matched = false;
                                for q in 0..loc.n as u32 {
                                    let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                                    let po = pa.off as i32;
                                    let ps = pa.size as i32;
                                    if loff >= po && loff + lsz as i32 <= po + ps && pa.v == lfp && (!lfp || loff == po && lsz == pa.size as u32) {
                                        matched = true;
                                        break;
                                    }
                                }
                                if !matched {
                                    all_part_loads = false;
                                    break;
                                }
                                continue;
                            }
                            if u.a == pv || u.b == pv || u.c == pv || is_terminator(u.op) || u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM || u.op == O_SYS || u.op == O_VOP {
                                let mut us = Vector::<Value>::new();
                                lver::uses_edges(b, u, &mut us);
                                for ui in 0..us.len() {
                                    if us[ui] == pv {
                                        all_part_loads = false;
                                        break;
                                    }
                                }
                                if !all_part_loads {
                                    break;
                                }
                            }
                        }
                    }
                    if all_part_loads {
                        let base_idx = self.agg_part_vreg.len() as u32;
                        self.agg_part_base[x as usize] = base_idx;
                        self.agg_part_cnt[x as usize] = loc.n;
                        for q in 0..loc.n as u32 {
                            let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            mf.entry_mask |= bit(pr);
                            let sz: u8 = if pa.v {
                                pa.size
                            } else if pa.size == 8 {
                                8u8
                            } else {
                                4u8
                            };
                            let vr = mf.new_vreg(
                                pa.v,
                                if pa.v {
                                    sz
                                } else {
                                    8u8
                                },
                            );
                            self.emit_copy(mf, vr, pr, pa.v, sz);
                            self.agg_part_off.push(pa.off as u16);
                            self.agg_part_sz.push(pa.size);
                            self.agg_part_fp.push(pa.v);
                            self.agg_part_vreg.push(vr);
                        }
                    } else {
                        let (agg_sz, _) = ab::size_align(b, pt, cr.ptr);
                        let off = cr.slot_alloc(agg_sz, 16) as i32;
                        self.vslot[x as usize] = off;
                        for q in 0..loc.n as u32 {
                            let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            mf.entry_mask |= bit(pr);
                            self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        }
                        let vr = self.ensure_vreg(mf, x, T_PTR);
                        self.emit_adroff(mf, vr, m::MEM_SP_SLOT, off, true);
                    }
                } else if ty == T_I128 {
                    let (vlo, vhi) = self.ensure_i128(mf, x);
                    let pa0 = cr.self_lay.parts[loc.p0 as usize];
                    let pa1 = cr.self_lay.parts[loc.p0 as usize + 1];
                    mf.entry_mask |= bit(pa0.reg) | bit(pa1.reg);
                    self.emit_copy(mf, vlo, pa0.reg, false, 8);
                    self.emit_copy(mf, vhi, pa1.reg, false, 8);
                } else if is_mem_ty(ty) {
                    let off = self.ensure_slot(cr, x, ty);
                    for q in 0..loc.n as u32 {
                        let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        mf.entry_mask |= bit(pr);
                        self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                    }
                } else if is_vec(ty) && (loc.n > 1 || !cr.self_lay.parts[loc.p0 as usize].v) {
                    // `SC_SIMD_SCALAR=1` (`cr.vregs == 0`) passes <=16B vectors in GP regs (`x0..x1`).
                    let nb = type_bytes(ty, 8);
                    let off = cr.slot_alloc(nb, 16) as i32;
                    for q in 0..loc.n as u32 {
                        let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        mf.entry_mask |= bit(pr);
                        self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                    }
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_load(mf, vr, m::MEM_SP_SLOT, off, nb as u8, true, false, 0);
                } else {
                    let pa = cr.self_lay.parts[loc.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    mf.entry_mask |= bit(pr);
                    let vr = self.ensure_vreg(mf, x, ty);
                    let sz: u8 = if pa.v {
                        if in_vreg(ty) {
                            type_bytes(ty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(ty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    if !pa.v && (ty == T_I8 || ty == T_I16) && (pt & SIG_SEXT) == 0 && loop_zext(cr, VPARAM | e0 + k) {
                        self.emit_raw1(mf, a::uxt(0, 0, type_bits(ty, 8)), vr, pr, 0);
                        self.clean[x as usize] = true;
                    } else {
                        self.emit_copy(mf, vr, pr, pa.v, sz);
                        if cfg.apple && (ty == T_I8 || ty == T_I16) && (pt & SIG_SEXT) == 0 {
                            self.clean[x as usize] = true;
                        }
                    }
                }
            } else if loc.kind == ab::L_REF_REG {
                let pa = cr.self_lay.parts[loc.p0 as usize];
                let pr = pa.reg as u32;
                mf.entry_mask |= bit(pr);
                if agg {
                    let vr = self.ensure_vreg(mf, x, T_PTR);
                    self.emit_copy(mf, vr, pr, false, 8);
                } else if is_mem_ty(ty) {
                    let ptr_v = mf.new_vreg(false, 8);
                    self.emit_copy(mf, ptr_v, pr, false, 8);
                    if cr.stored_only(x) {
                        self.ref_vreg[x as usize] = ptr_v;
                        let sa = cr.slot_alias(x);
                        if sa != NONE && sa as usize < self.salias_ptr.len() && self.salias_ptr[sa as usize] == m::NO_REG {
                            self.salias_ptr[sa as usize] = ptr_v;
                            self.salias_x[sa as usize] = x;
                        }
                    } else {
                        let off = self.ensure_slot(cr, x, ty);
                        self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, ptr_v, 0, type_bytes(ty, 8));
                    }
                } else if is_fp_ty(ty) {
                    let ptr_v = mf.new_vreg(false, 8);
                    self.emit_copy(mf, ptr_v, pr, false, 8);
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_load(mf, vr, ptr_v, 0, type_bytes(ty, 8) as u8, true, false, 0);
                } else {
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_copy(mf, vr, pr, false, 8);
                }
            } else if loc.kind == ab::L_STACK {
                let aoff = arg_base + loc.off as i32;
                if agg {
                    let vr = self.ensure_vreg(mf, x, T_PTR);
                    self.emit_adroff(mf, vr, m::MEM_ARG, aoff, true);
                } else if ty == T_I128 {
                    let (vlo, vhi) = self.ensure_i128(mf, x);
                    self.emit_load(mf, vlo, m::MEM_ARG, aoff, 8, false, false, 0);
                    self.emit_load(mf, vhi, m::MEM_ARG, aoff + 8, 8, false, false, 0);
                } else if is_mem_ty(ty) {
                    let off = self.ensure_slot(cr, x, ty);
                    self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, m::MEM_ARG, aoff, type_bytes(ty, 8));
                } else {
                    let vr = self.ensure_vreg(mf, x, ty);
                    let sz = type_bytes(ty, 8) as u8;
                    self.emit_load(mf, vr, m::MEM_ARG, aoff, sz, is_fp_ty(ty), false, 0);
                    if !is_fp_ty(ty) && sz < 4 {
                        self.clean[x as usize] = true;
                    }
                }
            } else if loc.kind == ab::L_REF_STACK {
                let aoff = arg_base + loc.off as i32;
                if agg {
                    let vr = self.ensure_vreg(mf, x, T_PTR);
                    self.emit_load(mf, vr, m::MEM_ARG, aoff, 8, false, false, 0);
                } else if is_mem_ty(ty) {
                    let ptr_v = mf.new_vreg(false, 8);
                    self.emit_load(mf, ptr_v, m::MEM_ARG, aoff, 8, false, false, 0);
                    let off = self.ensure_slot(cr, x, ty);
                    self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, ptr_v, 0, type_bytes(ty, 8));
                } else {
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_load(mf, vr, m::MEM_ARG, aoff, type_bytes(ty, 8) as u8, is_fp_ty(ty), false, 0);
                }
            }
        }

        // Hidden return aggregate parameter `VPARAM | e0 + np` when `(rt & AGG) != 0`.
        if (rt & AGG) != 0 {
            let rx = self.ni + e0 + np;
            if cr.self_lay.ret.kind == ab::L_SRET {
                let vr = self.ensure_vreg(mf, rx, T_PTR);
                self.emit_copy(mf, vr, self.sret_vreg, false, 8);
            } else if !self.has_ret_stores {
                let vr = self.ensure_vreg(mf, rx, T_PTR);
                let (agg_sz, _) = ab::size_align(b, rt, cr.ptr);
                let off = cr.slot_alloc(agg_sz, 16) as i32;
                self.vslot[rx as usize] = off;
                self.emit_adroff(mf, vr, m::MEM_SP_SLOT, off, true);
            }
        } else if cr.self_lay.ret.kind == ab::L_SRET && self.sret_vreg != m::NO_REG {
            let (rs, rl) = cr.result_slot();
            if rs != NONE && rs as usize < self.salias_ptr.len() && self.salias_ptr[rs as usize] == m::NO_REG && is_mem_ty(
                b.insts[rl as usize].ty,
            ) {
                self.salias_ptr[rs as usize] = self.sret_vreg;
                self.salias_x[rs as usize] = place::SLOT_RET;
                self.ret_load = rl;
            }
        }
    }

    // ---- Scalar integer ALU, shifts, multiplies, divides, overflow, bit ops ----

    const fn ext_use_opt(self: &Self, cr: &place::Core, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return 0;
        }
        let x = cr.b().insts[v as usize];
        if x.op != O_ZEXT && x.op != O_SEXT || x.ty != T_I64 || cr.vt(x.a) != T_I32 {
            return 0;
        }
        if !cr.lv.pfold[v as usize] && cr.lv.count[v as usize] != 1 {
            return 0;
        }
        return if x.op == O_ZEXT {
            2u32
        } else {
            6u32
        };
    }

    const fn is_bool_val(self: &Self, cr: &place::Core, v: Value, depth: u32) bool {
        let b = cr.b();
        if v == VNONE {
            return false;
        }
        if (v & VFLAG) != 0 {
            return true;
        }
        if (v & VPARAM) != 0 {
            let p = (v & ~VPARAM) as usize;
            return p < cr.lv.bool_p.len() && cr.lv.bool_p[p];
        }
        let t = b.insts[v as usize];
        if t.op == O_ICMP || t.op == O_FCMP {
            return true;
        }
        if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & SIG_BOOL) != 0 {
            return true;
        }
        if t.op == O_ICONST {
            let u = t.b as u64 << 32 | t.a as u64;
            return u == 0 || u == 1;
        }
        if depth == 0 || !is_int(t.ty) {
            return false;
        }
        if t.op == O_AND {
            return self.is_bool_val(cr, t.a, depth - 1) || self.is_bool_val(cr, t.b, depth - 1);
        }
        if t.op == O_OR || t.op == O_XOR {
            let mut kv: u64 = 0;
            return self.is_bool_val(cr, t.a, depth - 1) && (self.is_bool_val(cr, t.b, depth - 1) || t.op == O_XOR && cr.const_of(
                t.b,
                &mut kv,
            ) && kv == 1);
        }
        if t.op == O_SELECT {
            return self.is_bool_val(cr, t.b, depth - 1) && self.is_bool_val(cr, t.c, depth - 1);
        }
        return (t.op == O_ZEXT || t.op == O_TRUNC) && self.is_bool_val(cr, t.a, depth - 1);
    }

    const fn can_mul_const_val(sf: bool, mval: u64) bool {
        if mval == 0 {
            return true;
        }
        let sh_lim: u32 = if sf {
            64
        } else {
            32
        };
        let s = mval.trailing_zeros() as u32;
        let odd = mval >> s as u64;
        if odd == 1 && s < sh_lim {
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a_sh = (odd - 1).trailing_zeros() as u32;
            return a_sh < sh_lim && s < sh_lim;
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a_sh = (odd + 1).trailing_zeros() as u32;
            return a_sh + s < sh_lim;
        }
        return false;
    }

    fn try_lower_mul_add_const(
        self: &mut Self,
        mf: &mut m::MirFn,
        sf: bool,
        is_sub: bool,
        dst: u32,
        rb: u32,
        rn: u32,
        mval: u64,
    ) bool {
        if mval == 0 {
            self.emit_copy(
                mf,
                dst,
                rb,
                false,
                if sf {
                    8u8
                } else {
                    4u8
                },
            );
            return true;
        }
        let sh_lim: u32 = if sf {
            64
        } else {
            32
        };
        let s = mval.trailing_zeros() as u32;
        let odd = mval >> s as u64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        if odd == 1 && s < sh_lim {
            self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, 0, s), dst, rb, rn, fl64);
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a_sh = (odd - 1).trailing_zeros() as u32;
            if a_sh < sh_lim && s < sh_lim {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, 0, a_sh), tmp, rn, rn, fl64);
                self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, 0, s), dst, rb, tmp, fl64);
                return true;
            }
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a_sh = (odd + 1).trailing_zeros() as u32;
            if a_sh + s < sh_lim {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(
                    mf,
                    a::addsub_reg(
                        sf,
                        if is_sub {
                            0u32
                        } else {
                            1u32
                        },
                        false,
                        0,
                        0,
                        0,
                        0,
                        s,
                    ),
                    tmp,
                    rb,
                    rn,
                    fl64,
                );
                self.emit_raw2(
                    mf,
                    a::addsub_reg(
                        sf,
                        if is_sub {
                            1u32
                        } else {
                            0u32
                        },
                        false,
                        0,
                        0,
                        0,
                        0,
                        a_sh + s,
                    ),
                    dst,
                    tmp,
                    rn,
                    fl64,
                );
                return true;
            }
        }
        return false;
    }

    fn lower_carry_adc(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let b = cr.b();
        let sub = t.op == O_SUB || t.op == O_SUBO;
        let sf = type_bits(t.ty, 8) == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let sets = cr.lv.carry[i as usize] == lv::CARRY_ADCS;
        let dst = self.ensure_vreg(mf, i, t.ty);
        let w = lv::adc_word(b, &cr.lv.carry, i);
        let fl = fl64 | m::AIF_RFLAGS | if sets {
            m::AIF_WFLAGS
        } else {
            0u16
        };
        if w != VNONE {
            let mut kz: u64 = 1;
            if cr.const_of(w, &mut kz) && (kz & mask_of(type_bits(t.ty, 8))) == 0 {
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, a::ZR, a::ZR),
                    m::RAW_RD,
                    dst,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else {
                let ra = self.val_reg(cr, cfg, mf, w);
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, 0, a::ZR),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            }
        } else {
            let h = if (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.carry[t.a as usize] == lv::CARRY_PART && b.insts[t.a as usize].op != O_ZEXT {
                t.a
            } else {
                t.b
            };
            let s = b.insts[h as usize];
            let mut ka: u64 = 1;
            let mut kb: u64 = 1;
            let az = cr.const_of(s.a, &mut ka) && (ka & mask_of(type_bits(t.ty, 8))) == 0;
            let bz = cr.const_of(s.b, &mut kb) && (kb & mask_of(type_bits(t.ty, 8))) == 0;
            if az && bz {
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, a::ZR, a::ZR),
                    m::RAW_RD,
                    dst,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else if az {
                let rb = self.val_reg(cr, cfg, mf, s.b);
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, a::ZR, 0),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    dst,
                    rb,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else if bz {
                let ra = self.val_reg(cr, cfg, mf, s.a);
                self.emit_raw(
                    mf,
                    a::adc(sf, sub as u32, sets, 0, 0, a::ZR),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl,
                );
            } else {
                let ra = self.val_reg(cr, cfg, mf, s.a);
                let rb = self.val_reg(cr, cfg, mf, s.b);
                self.emit_raw2(mf, a::adc(sf, sub as u32, sets, 0, 0, 0), dst, ra, rb, fl);
            }
        }
        if sets && i + 1 < self.ni && cr.lv.carry[i as usize + 1] != lv::CARRY_PART {
            let f = cr.lv.flag_of[i as usize];
            if f != NONE && cr.lv.uses[f as usize] != 0 {
                if self.flag_map[i as usize] == m::NO_REG {
                    self.flag_map[i as usize] = mf.new_vreg(false, 8);
                }
                let cc = if sub {
                    a::LO
                } else {
                    a::HS
                };
                self.emit_raw(
                    mf,
                    a::cset(false, 0, cc),
                    m::RAW_RD,
                    self.flag_map[i as usize],
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        }
    }

    fn lower_int_bin(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        if ty == T_I128 {
            self.lower_i128_bin(cr, cfg, mf, i, t);
            return;
        }
        let op = t.op;
        if cr.lv.conj[i as usize] != 0 {
            let dst = self.ensure_vreg(mf, i, ty);
            let cc = self.emit_conj_flags(cr, cfg, mf, i);
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.clean[i as usize] = true;
            return;
        }
        let jp = cr.lv.join_part(cr.b(), i);
        if jp != VNONE {
            let y = if t.a == jp {
                t.b
            } else {
                t.a
            };
            let ry = self.val_reg(cr, cfg, mf, y);
            let cc = if cr.lv.conj[jp as usize] != 0 {
                self.emit_conj_flags(cr, cfg, mf, jp)
            } else {
                self.emit_icmp_flags(cr, cfg, mf, cr.b().insts[jp as usize])
            };
            let dst = self.ensure_vreg(mf, i, ty);
            if op == O_AND {
                self.emit_raw(
                    mf,
                    a::csel(false, 0, 0, 0, 0, a::ZR, cc),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ry,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            } else {
                self.emit_raw(
                    mf,
                    a::csel(false, 0, 1, 0, 0, a::ZR, a::invert(cc)),
                    m::RAW_RD | m::RAW_RN,
                    dst,
                    ry,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
            if self.clean[self.vx(y) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let dst = self.ensure_vreg(mf, i, ty);

        // Rotation (`lv::rotate_of` -> `extr`/`rorv`/narrow rotate).
        if (op == O_OR || op == O_XOR || op == O_ADD) && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 {
            let rot = lv::rotate_of(cr.b(), i);
            if rot.x != VNONE {
                if bits < 32 {
                    let xz = self.val_zext(cr, cfg, mf, rot.x, ty);
                    if rot.amt == VNONE {
                        let tmp = mf.new_vreg(false, 8);
                        self.emit_raw1(mf, a::lsr_imm(false, 0, 0, bits - rot.k), tmp, xz, 0);
                        self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, rot.k), dst, tmp, xz, 0);
                    } else {
                        let rn = self.val_reg(cr, cfg, mf, lv::rot_amount(cr.b(), &cr.lv.pfold, rot));
                        let rep0 = mf.new_vreg(false, 8);
                        self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, bits), rep0, xz, xz, 0);
                        let rep = if bits == 8 {
                            let rep1 = mf.new_vreg(false, 8);
                            self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, 16), rep1, rep0, rep0, 0);
                            rep1
                        } else {
                            rep0
                        };
                        if rot.right {
                            self.emit_raw2(mf, a::dp2(false, a::DP2_RORV, 0, 0, 0), dst, rep, rn, 0);
                        } else {
                            let neg = mf.new_vreg(false, 8);
                            self.emit_raw(
                                mf,
                                a::addsub_reg(false, 1, false, 0, a::ZR, 0, 0, 0),
                                m::RAW_RD | m::RAW_RM_AS_RN,
                                neg,
                                rn,
                                m::NO_REG,
                                m::NO_REG,
                                0,
                            );
                            self.emit_raw2(mf, a::dp2(false, a::DP2_RORV, 0, 0, 0), dst, rep, neg, 0);
                        }
                    }
                    return;
                }
                let ra = self.val_reg(cr, cfg, mf, rot.x);
                if rot.amt == VNONE {
                    let ry = self.val_reg(cr, cfg, mf, rot.y);
                    self.emit_raw2(mf, a::extr(sf, 0, 0, 0, (bits - rot.k) % bits), dst, ra, ry, fl64);
                    return;
                }
                let rn = self.val_reg(cr, cfg, mf, lv::rot_amount(cr.b(), &cr.lv.pfold, rot));
                if rot.right {
                    self.emit_raw2(mf, a::dp2(sf, a::DP2_RORV, 0, 0, 0), dst, ra, rn, fl64);
                } else {
                    let neg = mf.new_vreg(false, 8);
                    self.emit_raw(
                        mf,
                        a::addsub_reg(sf, 1, false, 0, a::ZR, 0, 0, 0),
                        m::RAW_RD | m::RAW_RM_AS_RN,
                        neg,
                        rn,
                        m::NO_REG,
                        m::NO_REG,
                        fl64,
                    );
                    self.emit_raw2(mf, a::dp2(sf, a::DP2_RORV, 0, 0, 0), dst, ra, neg, fl64);
                }
                return;
            }
        }

        // Bitfield insert (`lv::bfi_of` -> `bfi`).
        if op == O_OR && bits >= 32 && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[t.a as usize] && cr.lv.pfold[t.b as usize] {
            let f = lv::bfi_of(cr.b(), t);
            if f.x != VNONE {
                let rx = self.val_reg(cr, cfg, mf, f.x);
                let rv = self.val_reg(cr, cfg, mf, f.v);
                self.emit_raw_tied(
                    mf,
                    a::bitfield(sf, 1, 0, 0, (bits - f.s) % bits, f.w - 1),
                    m::RAW_RN,
                    dst,
                    rx,
                    rv,
                    m::NO_REG,
                    fl64,
                );
                return;
            }
        }

        // `add` / `sub`
        if op == O_ADD || op == O_SUB {
            let is_sub = op == O_SUB;
            // Fold `a +/- (x * y)` -> strength-reduced shift-add or `madd` / `msub`.
            let (mul_side, other) = if !is_sub && self.is_fold_mul(cr, i, t.a, ty) {
                (t.a, t.b)
            } else if self.is_fold_mul(cr, i, t.b, ty) {
                (t.b, t.a)
            } else {
                (VNONE, VNONE)
            };
            if mul_side != VNONE {
                let mt = cr.b().insts[mul_side as usize];
                let mut km: u64 = 0;
                let kmb = cr.const_of(mt.b, &mut km);
                let kma = !kmb && cr.const_of(mt.a, &mut km);
                if kmb || kma {
                    let cv = km & mask_of(bits);
                    if cv >= 3 && Isel::can_mul_const_val(sf, cv) {
                        let ra = self.val_reg(cr, cfg, mf, other);
                        let rn = self.val_reg(
                            cr,
                            cfg,
                            mf,
                            if kmb {
                                mt.a
                            } else {
                                mt.b
                            },
                        );
                        if self.try_lower_mul_add_const(mf, sf, is_sub, dst, ra, rn, cv) {
                            return;
                        }
                    }
                }
                let rn = self.val_reg(cr, cfg, mf, mt.a);
                let rm = self.val_reg(cr, cfg, mf, mt.b);
                let ra = self.val_reg(cr, cfg, mf, other);
                self.emit_raw3(mf, a::madd(sf, is_sub, 0, 0, 0, 0), dst, rn, rm, ra, fl64);
                return;
            }
            // Fold `a +/- zext/sext(w)` -> `add/sub xd, xn, wm, uxtw/sxtw`.
            if sf {
                let xb = self.ext_use_opt(cr, t.b);
                if xb != 0 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.b as usize].a);
                    self.emit_raw2(
                        mf,
                        a::addsub_ext(true, is_sub as u32, false, 0, 0, 0, xb, 0),
                        dst,
                        rn,
                        rm,
                        m::AIF_64,
                    );
                    return;
                }
                if !is_sub {
                    let xa = self.ext_use_opt(cr, t.a);
                    if xa != 0 {
                        let rn = self.val_reg(cr, cfg, mf, t.b);
                        let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.a as usize].a);
                        self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, xa, 0), dst, rn, rm, m::AIF_64);
                        return;
                    }
                }
            }
            // Immediate operand on RHS (or LHS for commutative `add`).
            let mut kv: u64 = 0;
            if cr.const_of(t.b, &mut kv) {
                let km = kv & mask_of(bits);
                let sv = sign_ext_imm(kv, bits);
                if sv > -(1i64 << 24) && sv < 1i64 << 24 {
                    let mag = if sv < 0 {
                        -sv
                    } else {
                        sv
                    } as u64;
                    let sub_eff = is_sub != sv < 0;
                    let (ok, imm12, sh) = addsub_imm_enc(mag);
                    if ok {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_raw1(mf, a::addsub_imm(sf, sub_eff as u32, false, 0, 0, imm12, sh), dst, rn, fl64);
                        return;
                    }
                    // 24-bit non-aligned constant past 16 bits: two `addsub_imm` (`lsl #12` + imm12).
                    if mag >= 65536 && a::logical_imm(mag, sf) == NONE && a::logical_imm(kv, sf) == NONE {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        let mid = mf.new_vreg(false, 8);
                        self.emit_raw1(
                            mf,
                            a::addsub_imm(sf, sub_eff as u32, false, 0, 0, (mag >> 12) as u32, true),
                            mid,
                            rn,
                            fl64,
                        );
                        self.emit_raw1(
                            mf,
                            a::addsub_imm(sf, sub_eff as u32, false, 0, 0, (mag & 0xFFF) as u32, false),
                            dst,
                            mid,
                            fl64,
                        );
                        return;
                    }
                }
                // Top bit of width added or subtracted flips it: `eor` of that bit, no constant move.
                if km == 1u64 << (bits - 1) as u64 {
                    let nrs = a::logical_imm(km, sf);
                    if nrs != NONE {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_raw1(mf, a::logic_imm(sf, 2, 0, 0, nrs), dst, rn, fl64);
                        return;
                    }
                }
            } else if !is_sub && cr.const_of(t.a, &mut kv) {
                let km = kv & mask_of(bits);
                let (ok, imm12, sh) = addsub_imm_enc(km);
                if ok {
                    let rn = self.val_reg(cr, cfg, mf, t.b);
                    self.emit_raw1(mf, a::addsub_imm(sf, 0, false, 0, 0, imm12, sh), dst, rn, fl64);
                    return;
                }
            } else if is_sub && cr.const_of(t.a, &mut kv) && (kv & mask_of(bits)) == 0 {
                let rm = self.val_reg(cr, cfg, mf, t.b);
                self.emit_raw(
                    mf,
                    a::addsub_reg(sf, 1, false, 0, a::ZR, 0, 0, 0),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    dst,
                    rm,
                    m::NO_REG,
                    m::NO_REG,
                    fl64,
                );
                return;
            }
            // Shifted RHS (`a +/- (b << k)` / `lsr` / `asr`).
            let (sh_ok, sh_kind, sh_amt, sh_base) = self.match_shift_imm(cr, i, t.b, bits);
            if sh_ok {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, sh_base);
                self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, sh_kind, sh_amt), dst, rn, rm, fl64);
                return;
            }
            if !is_sub {
                let (sh_ok2, sh_kind2, sh_amt2, sh_base2) = self.match_shift_imm(cr, i, t.a, bits);
                if sh_ok2 {
                    let rn = self.val_reg(cr, cfg, mf, t.b);
                    let rm = self.val_reg(cr, cfg, mf, sh_base2);
                    self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, sh_kind2, sh_amt2), dst, rn, rm, fl64);
                    return;
                }
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw2(mf, a::addsub_reg(sf, is_sub as u32, false, 0, 0, 0, 0, 0), dst, rn, rm, fl64);
            return;
        }

        // `and` / `or` / `xor`
        if op == O_AND || op == O_OR || op == O_XOR {
            let opc: u32 = if op == O_AND {
                0
            } else if op == O_OR {
                1
            } else {
                2
            };
            // Fold `a op ~b` -> `bic` / `orn` / `eon`.
            let (not_v, other_v) = if self.is_fold_not(cr, i, t.b, ty) {
                (t.b, t.a)
            } else if self.is_fold_not(cr, i, t.a, ty) {
                (t.a, t.b)
            } else {
                (VNONE, VNONE)
            };
            if not_v != VNONE {
                let nt = cr.b().insts[not_v as usize];
                let rn = self.val_reg(cr, cfg, mf, other_v);
                let rm = self.val_reg(cr, cfg, mf, nt.a);
                self.emit_raw2(mf, a::logic_reg(sf, opc, true, 0, 0, 0, 0, 0), dst, rn, rm, fl64);
                return;
            }
            // Fold `(a >> s) & mask` -> `ubfx` when `mask == (1 << w) - 1`.
            if op == O_AND {
                let mut km: u64 = 0;
                if cr.const_of(t.b, &mut km) {
                    let mm = km & mask_of(
                        if sf {
                            64
                        } else {
                            32
                        },
                    );
                    if mm != 0 && (mm & mm + 1) == 0 && (t.a & (VPARAM | VFLAG)) == 0 {
                        let st = cr.b().insts[t.a as usize];
                        let mut sh: u64 = 0;
                        if (st.op == O_LSHR || st.op == O_ASHR) && type_bits(st.ty, 8) == bits && cr.const_of(
                            st.b,
                            &mut sh,
                        ) {
                            let width = mm.count_ones() as u32;
                            let lsb = sh as u32 & bits - 1;
                            if lsb + width <= bits && width > 0 && width < bits {
                                let rn = if bits < 32 {
                                    self.val_zext(cr, cfg, mf, st.a, ty)
                                } else {
                                    self.val_reg(cr, cfg, mf, st.a)
                                };
                                self.emit_raw1(mf, a::bitfield(sf, 2, 0, 0, lsb, lsb + width - 1), dst, rn, fl64);
                                self.clean[i as usize] = true;
                                return;
                            }
                        }
                    }
                }
            }
            // Fold `x & 0xFFFFFFFF` (64-bit) -> 32-bit `mov w` (or copy if clean).
            if op == O_AND && sf {
                let mut km: u64 = 0;
                if cr.const_of(t.b, &mut km) && km == 0xFFFFFFFFu64 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                    return;
                }
            }
            // Logical immediate encoding (`and`/`orr`/`eor` imm).
            let mut kv: u64 = 0;
            let (imm_v, reg_v) = if cr.const_of(t.b, &mut kv) {
                (t.b, t.a)
            } else if cr.const_of(t.a, &mut kv) {
                (t.a, t.b)
            } else {
                (VNONE, VNONE)
            };
            if imm_v != VNONE {
                let km = kv & mask_of(
                    if sf {
                        64
                    } else {
                        32
                    },
                );
                let nrs = a::logical_imm(km, sf);
                if nrs != NONE {
                    let rn = self.val_reg(cr, cfg, mf, reg_v);
                    self.emit_raw1(mf, a::logic_imm(sf, opc, 0, 0, nrs), dst, rn, fl64);
                    if bits < 32 && (km & ~mask_of(bits)) == 0 && (op == O_AND || self.clean[self.vx(reg_v) as usize]) {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
            // Shifted operand.
            let (sh_ok, sh_kind, sh_amt, sh_base) = self.match_shift_imm(cr, i, t.b, bits);
            if sh_ok {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, sh_base);
                self.emit_raw2(mf, a::logic_reg(sf, opc, false, 0, 0, 0, sh_kind, sh_amt), dst, rn, rm, fl64);
                return;
            }
            let (sh_ok2, sh_kind2, sh_amt2, sh_base2) = self.match_shift_imm(cr, i, t.a, bits);
            if sh_ok2 {
                let rn = self.val_reg(cr, cfg, mf, t.b);
                let rm = self.val_reg(cr, cfg, mf, sh_base2);
                self.emit_raw2(mf, a::logic_reg(sf, opc, false, 0, 0, 0, sh_kind2, sh_amt2), dst, rn, rm, fl64);
                return;
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw2(mf, a::logic_reg(sf, opc, false, 0, 0, 0, 0, 0), dst, rn, rm, fl64);
            if op == O_AND && bits < 32 && (self.clean[self.vx(t.a) as usize] || self.clean[self.vx(t.b) as usize]) {
                self.clean[i as usize] = true;
            } else if bits < 32 && self.clean[self.vx(t.a) as usize] && self.clean[self.vx(t.b) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }

        // `mul`
        if op == O_MUL {
            // Widening 32x32->64 multiply (`smull` / `umull`).
            if sf && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 {
                let ta = cr.b().insts[t.a as usize];
                let tb = cr.b().insts[t.b as usize];
                if (ta.op == O_SEXT || ta.op == O_ZEXT) && ta.op == tb.op && cr.vt(ta.a) == T_I32 && cr.vt(tb.a) == T_I32 {
                    let rn = self.val_reg(cr, cfg, mf, ta.a);
                    let rm = self.val_reg(cr, cfg, mf, tb.a);
                    self.emit_raw2(mf, a::mull(ta.op == O_SEXT, 0, 0, 0), dst, rn, rm, m::AIF_64);
                    return;
                }
            }
            // Strength-reduce small constant multipliers (`2^s`, `(2^a + 1)*2^s`, `(2^a - 1)*2^s`).
            let mut kv: u64 = 0;
            let (cv, rv) = if cr.const_of(t.b, &mut kv) {
                (t.b, t.a)
            } else if cr.const_of(t.a, &mut kv) {
                (t.a, t.b)
            } else {
                (VNONE, VNONE)
            };
            if cv != VNONE && self.try_lower_mul_const(
                cr,
                cfg,
                mf,
                dst,
                rv,
                kv & mask_of(
                    if sf {
                        64
                    } else {
                        32
                    },
                ),
                sf,
            ) {
                return;
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw2(mf, a::mul(sf, 0, 0, 0), dst, rn, rm, fl64);
            return;
        }

        // `mulhu` / `mulhs`
        if op == O_MULHU || op == O_MULHS {
            let signed = op == O_MULHS;
            if sf {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, t.b);
                self.emit_raw2(mf, a::mulh(signed, 0, 0, 0), dst, rn, rm, m::AIF_64);
            } else if bits == 32 {
                let rn = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, t.b);
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mull(signed, 0, 0, 0), tmp, rn, rm, m::AIF_64);
                self.emit_raw1(mf, a::lsr_imm(true, 0, 0, 32), dst, tmp, m::AIF_64);
            } else {
                let rn = if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                };
                let rm = if signed {
                    self.val_sext(cr, cfg, mf, t.b, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.b, ty)
                };
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mul(false, 0, 0, 0), tmp, rn, rm, 0);
                self.emit_raw1(mf, a::lsr_imm(false, 0, 0, bits), dst, tmp, 0);
            }
            return;
        }

        // `sdiv` / `udiv` / `srem` / `urem`
        if op == O_SDIV || op == O_UDIV || op == O_SREM || op == O_UREM {
            let signed = op == O_SDIV || op == O_SREM;
            let is_rem = op == O_SREM || op == O_UREM;
            let rn = if bits < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            let rm = if bits < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.b, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.b, ty)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.b)
            };
            let opc: u32 = if signed {
                a::DP2_SDIV
            } else {
                a::DP2_UDIV
            };
            if !is_rem {
                self.emit_raw2(mf, a::dp2(sf, opc, 0, 0, 0), dst, rn, rm, fl64);
                if !signed && bits < 32 {
                    self.clean[i as usize] = true;
                }
            } else {
                let q = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::dp2(sf, opc, 0, 0, 0), q, rn, rm, fl64);
                self.emit_raw3(mf, a::madd(sf, true, 0, 0, 0, 0), dst, q, rm, rn, fl64);
                if !signed && bits < 32 {
                    self.clean[i as usize] = true;
                }
            }
            return;
        }

        // `shl` / `lshr` / `ashr`
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            // Fold `(x << l) >> k` -> `ubfx` / `sbfx`.
            if (op == O_LSHR || op == O_ASHR) && bits >= 32 && (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[t.a as usize] && cr.b().insts[t.a as usize].op == O_SHL {
                let s = cr.b().insts[t.a as usize];
                let mut l: u64 = 0;
                let mut k: u64 = 0;
                if cr.const_of(s.b, &mut l) && cr.const_of(t.b, &mut k) && k >= l && k < bits as u64 {
                    let rn = self.val_reg(cr, cfg, mf, s.a);
                    self.emit_raw1(
                        mf,
                        a::bitfield(
                            sf,
                            if op == O_ASHR {
                                0u32
                            } else {
                                2u32
                            },
                            0,
                            0,
                            (k - l) as u32,
                            bits - 1 - l as u32,
                        ),
                        dst,
                        rn,
                        fl64,
                    );
                    if op == O_LSHR {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
            let mut kv: u64 = 0;
            if cr.const_of(t.b, &mut kv) {
                let sh = kv as u32 & bits - 1;
                let src_a = if op == O_SHL {
                    lv::shl_source(cr.b(), &cr.lv.pfold, t.a)
                } else {
                    t.a
                };
                let rn = if op == O_LSHR && bits < 32 {
                    self.val_zext(cr, cfg, mf, src_a, ty)
                } else if op == O_ASHR && bits < 32 {
                    self.val_sext(cr, cfg, mf, src_a, ty, false)
                } else {
                    self.val_reg(cr, cfg, mf, src_a)
                };
                if sh == 0 {
                    self.emit_copy(
                        mf,
                        dst,
                        rn,
                        false,
                        if sf {
                            8u8
                        } else {
                            4u8
                        },
                    );
                    return;
                }
                if op == O_SHL {
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, sh), dst, rn, fl64);
                } else if bits < 32 {
                    let r_raw = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_raw1(
                        mf,
                        a::bitfield(
                            false,
                            if op == O_LSHR {
                                2u32
                            } else {
                                0u32
                            },
                            0,
                            0,
                            sh,
                            bits - 1,
                        ),
                        dst,
                        r_raw,
                        0,
                    );
                    if op == O_LSHR {
                        self.clean[i as usize] = true;
                    }
                } else if op == O_LSHR {
                    self.emit_raw1(mf, a::lsr_imm(sf, 0, 0, sh), dst, rn, fl64);
                } else {
                    self.emit_raw1(mf, a::asr_imm(sf, 0, 0, sh), dst, rn, fl64);
                }
                return;
            }
            let rn = if op == O_LSHR && bits < 32 {
                self.val_zext(cr, cfg, mf, t.a, ty)
            } else if op == O_ASHR && bits < 32 {
                self.val_sext(cr, cfg, mf, t.a, ty, false)
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            let amt_v = lv::shift_amount(cr.b(), &cr.lv.pfold, t.b);
            let mut rm = self.val_reg(cr, cfg, mf, amt_v);
            if bits < 32 {
                let masked = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(bits - 1, false)), masked, rm, 0);
                rm = masked;
            }
            let opc: u32 = if op == O_SHL {
                a::DP2_LSLV
            } else if op == O_LSHR {
                a::DP2_LSRV
            } else {
                a::DP2_ASRV
            };
            self.emit_raw2(mf, a::dp2(sf, opc, 0, 0, 0), dst, rn, rm, fl64);
            if op == O_LSHR && bits < 32 {
                self.clean[i as usize] = true;
            }
            return;
        }
    }

    const fn is_fold_mul(self: &Self, cr: &place::Core, user_i: u32, v: Value, ty: u8) bool {
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let x = v as usize;
        let t = cr.b().insts[x];
        if t.op != O_MUL || t.ty != ty {
            return false;
        }
        return cr.lv.pfold[x] || cr.lv.count[x] == 1 && cr.lv.def_blk[x] == cr.lv.def_blk[user_i as usize];
    }

    const fn is_fold_not(self: &Self, cr: &place::Core, user_i: u32, v: Value, ty: u8) bool {
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let x = v as usize;
        let t = cr.b().insts[x];
        if t.op != O_NOT || t.ty != ty {
            return false;
        }
        return cr.lv.pfold[x] || cr.lv.count[x] == 1 && cr.lv.def_blk[x] == cr.lv.def_blk[user_i as usize];
    }

    const fn match_shift_imm(self: &Self, cr: &place::Core, user_i: u32, v: Value, bits: u32) (bool, u32, u32, Value) {
        if bits < 32 || (v & (VPARAM | VFLAG)) != 0 {
            return (false, 0u32, 0u32, VNONE);
        }
        let x = v as usize;
        if !cr.lv.pfold[x] && !(cr.lv.count[x] == 1 && cr.lv.def_blk[x] == cr.lv.def_blk[user_i as usize]) {
            return (false, 0u32, 0u32, VNONE);
        }
        let t = cr.b().insts[x];
        if t.op != O_SHL && t.op != O_LSHR && t.op != O_ASHR || type_bits(t.ty, 8) != bits {
            return (false, 0u32, 0u32, VNONE);
        }
        let mut kv: u64 = 0;
        if !cr.const_of(t.b, &mut kv) {
            return (false, 0u32, 0u32, VNONE);
        }
        let sh = kv as u32 & bits - 1;
        let kind: u32 = if t.op == O_SHL {
            0
        } else if t.op == O_LSHR {
            1
        } else {
            2
        };
        return (true, kind, sh, t.a);
    }

    fn try_lower_mul_const(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        dst: u32,
        rv: Value,
        mval: u64,
        sf: bool,
    ) bool {
        if mval == 0 {
            self.emit_movi(mf, dst, 0, sf, false);
            return true;
        }
        let sh_lim: u32 = if sf {
            64
        } else {
            32
        };
        let s = mval.trailing_zeros() as u32;
        let odd = mval >> s as u64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        if odd == 1 && s < sh_lim {
            let rn = self.val_reg(cr, cfg, mf, rv);
            if s == 0 {
                self.emit_copy(
                    mf,
                    dst,
                    rn,
                    false,
                    if sf {
                        8u8
                    } else {
                        4u8
                    },
                );
            } else {
                self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, rn, fl64);
            }
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a_sh = (odd - 1).trailing_zeros() as u32;
            if a_sh < sh_lim && s < sh_lim {
                let rn = self.val_reg(cr, cfg, mf, rv);
                if s == 0 {
                    self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, 0, a_sh), dst, rn, rn, fl64);
                } else {
                    let tmp = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, a::addsub_reg(sf, 0, false, 0, 0, 0, 0, a_sh), tmp, rn, rn, fl64);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, tmp, fl64);
                }
                return true;
            }
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a_sh = (odd + 1).trailing_zeros() as u32;
            if a_sh + s < sh_lim {
                let rn = self.val_reg(cr, cfg, mf, rv);
                if s == 0 {
                    let shv = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, a_sh), shv, rn, fl64);
                    self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), dst, shv, rn, fl64);
                } else {
                    let shv = mf.new_vreg(false, 8);
                    let tmp = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, a_sh), shv, rn, fl64);
                    self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), tmp, shv, rn, fl64);
                    self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, tmp, fl64);
                }
                return true;
            }
        }
        return false;
    }

    fn lower_int_un(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        if ty == T_I128 {
            self.lower_i128_un(cr, cfg, mf, i, t);
            return;
        }
        let op = t.op;
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let dst = self.ensure_vreg(mf, i, ty);

        if op == O_NEG {
            let rm = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::addsub_reg(sf, 1, false, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dst,
                rm,
                m::NO_REG,
                m::NO_REG,
                fl64,
            );
            return;
        }
        if op == O_NOT {
            let rm = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::logic_reg(sf, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dst,
                rm,
                m::NO_REG,
                m::NO_REG,
                fl64,
            );
            return;
        }
        if op == O_CLZ {
            let rn = if bits < 32 {
                self.val_zext(cr, cfg, mf, t.a, ty)
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            if bits < 32 {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::dp1(false, a::DP1_CLZ, 0, 0), tmp, rn, 0);
                self.emit_raw1(mf, a::sub_imm(false, 0, 0, 32 - bits), dst, tmp, 0);
            } else {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CLZ, 0, 0), dst, rn, fl64);
            }
            self.clean[i as usize] = true;
            return;
        }
        if op == O_CTZ {
            let mut rn = self.val_reg(cr, cfg, mf, t.a);
            if cfg.cpu.cssc {
                if bits < 32 {
                    let or_v = mf.new_vreg(false, 8);
                    let nrs = a::logical_imm(1u64 << bits as u64, false);
                    self.emit_raw1(mf, a::logic_imm(false, 1, 0, 0, nrs), or_v, rn, 0);
                    rn = or_v;
                }
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CTZ, 0, 0), dst, rn, fl64);
                self.clean[i as usize] = true;
                return;
            }
            let rev = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(sf, a::DP1_RBIT, 0, 0), rev, rn, fl64);
            if bits < 32 {
                let mask_bit = 1u64 << (31 - bits) as u64;
                let or_v = mf.new_vreg(false, 8);
                let nrs = a::logical_imm(mask_bit, false);
                self.emit_raw1(mf, a::logic_imm(false, 1, 0, 0, nrs), or_v, rev, 0);
                self.emit_raw1(mf, a::dp1(false, a::DP1_CLZ, 0, 0), dst, or_v, 0);
            } else {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CLZ, 0, 0), dst, rev, fl64);
            }
            self.clean[i as usize] = true;
            return;
        }
        if op == O_POPCNT {
            let rn = if bits < 32 {
                self.val_zext(cr, cfg, mf, t.a, ty)
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            if cfg.cpu.cssc {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_CNT, 0, 0), dst, rn, fl64);
                self.clean[i as usize] = true;
                return;
            }
            let vf0 = mf.new_vreg(true, 8);
            let vf1 = mf.new_vreg(true, 8);
            let vf2 = mf.new_vreg(true, 8);
            // `fmov s, w` zeroes bits [63:32] of the d-register in one instruction.
            self.emit_raw1(mf, a::fmov_gv(sf, true, 0, 0), vf0, rn, m::AIF_FP);
            self.emit_raw1(mf, a::cnt8b(0, 0), vf1, vf0, m::AIF_FP);
            self.emit_raw1(mf, a::addv8b(0, 0), vf2, vf1, m::AIF_FP);
            self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dst, vf2, 0);
            self.clean[i as usize] = true;
            return;
        }
        if op == O_BSWAP {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if bits == 64 {
                self.emit_raw1(mf, a::dp1(true, a::DP1_REV64, 0, 0), dst, rn, m::AIF_64);
            } else if bits == 32 {
                self.emit_raw1(mf, a::dp1(false, a::DP1_REV32, 0, 0), dst, rn, 0);
            } else if bits == 16 {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::dp1(false, a::DP1_REV16, 0, 0), tmp, rn, 0);
                self.emit_raw1(mf, a::uxt(0, 0, 16), dst, tmp, 0);
                self.clean[i as usize] = true;
            } else {
                self.emit_copy(mf, dst, rn, false, 4);
            }
            return;
        }
        if op == O_BITREV {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if bits >= 32 {
                self.emit_raw1(mf, a::dp1(sf, a::DP1_RBIT, 0, 0), dst, rn, fl64);
            } else {
                let tmp = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::dp1(false, a::DP1_RBIT, 0, 0), tmp, rn, 0);
                self.emit_raw1(mf, a::lsr_imm(false, 0, 0, 32 - bits), dst, tmp, 0);
                self.clean[i as usize] = true;
            }
            return;
        }
    }

    // ---- Overflow arithmetic (`O_ADDO`, `O_SUBO`, `O_MULO`) ----
    // Result value is `i`; overflow flag is `i | VFLAG` (stored in `flag_map[i]`).
    fn lower_ovf(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let signed = t.aux == OV_SIGNED;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let keep_carry = cr.lv.carry[i as usize] == lv::CARRY_LO;
        let f_idx = cr.lv.flag_of[i as usize];
        let need_flag = !keep_carry && (f_idx == NONE || cr.lv.uses[f_idx as usize] != 0);
        if need_flag && self.flag_map[i as usize] == m::NO_REG {
            self.flag_map[i as usize] = mf.new_vreg(false, 8);
        }
        let flag_v = if need_flag {
            self.flag_map[i as usize]
        } else {
            m::NO_REG
        };

        if ty == T_I128 {
            if self.flag_map[i as usize] == m::NO_REG {
                self.flag_map[i as usize] = mf.new_vreg(false, 8);
            }
            self.lower_i128_ovf(cr, cfg, mf, i, t, self.flag_map[i as usize]);
            return;
        }
        let dst = self.ensure_vreg(mf, i, ty);
        let need_res = cr.lv.uses[self.vx(i) as usize] != 0;

        if t.op == O_ADDO || t.op == O_SUBO {
            let is_sub = t.op == O_SUBO;
            if bits >= 32 {
                let mut kv: u64 = 0;
                if cr.const_of(t.b, &mut kv) && kv < 4096 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_raw1(
                        mf,
                        a::addsub_imm(sf, is_sub as u32, true, 0, 0, kv as u32, false),
                        dst,
                        rn,
                        fl64 | m::AIF_WFLAGS,
                    );
                } else {
                    let mut kz: u64 = 1;
                    let az = cr.const_of(t.a, &mut kz) && (kz & mask_of(bits)) == 0;
                    let rm = self.val_reg(cr, cfg, mf, t.b);
                    if az {
                        self.emit_raw(
                            mf,
                            a::addsub_reg(sf, is_sub as u32, true, 0, a::ZR, 0, 0, 0),
                            m::RAW_RD | m::RAW_RM_AS_RN,
                            dst,
                            rm,
                            m::NO_REG,
                            m::NO_REG,
                            fl64 | m::AIF_WFLAGS,
                        );
                    } else {
                        let rn = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_raw2(
                            mf,
                            a::addsub_reg(sf, is_sub as u32, true, 0, 0, 0, 0, 0),
                            dst,
                            rn,
                            rm,
                            fl64 | m::AIF_WFLAGS,
                        );
                    }
                }
                if flag_v != m::NO_REG {
                    let cc = if signed {
                        a::VS
                    } else if is_sub {
                        a::LO
                    } else {
                        a::HS
                    };
                    self.emit_raw(
                        mf,
                        a::cset(false, 0, cc),
                        m::RAW_RD,
                        flag_v,
                        m::NO_REG,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_RFLAGS,
                    );
                }
            } else {
                let rn = if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                };
                let rm = if signed {
                    self.val_sext(cr, cfg, mf, t.b, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.b, ty)
                };
                self.emit_raw2(mf, a::addsub_reg(false, is_sub as u32, false, 0, 0, 0, 0, 0), dst, rn, rm, 0);
                if flag_v != m::NO_REG {
                    let opt = if signed {
                        4u32
                    } else {
                        0u32
                    } + if bits == 16 {
                        1u32
                    } else {
                        0u32
                    };
                    self.emit_raw(
                        mf,
                        a::addsub_ext(false, 1, true, a::ZR, 0, 0, opt, 0),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        m::NO_REG,
                        dst,
                        dst,
                        m::NO_REG,
                        m::AIF_WFLAGS,
                    );
                    self.emit_raw(
                        mf,
                        a::cset(false, 0, a::NE),
                        m::RAW_RD,
                        flag_v,
                        m::NO_REG,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_RFLAGS,
                    );
                }
            }
            return;
        }

        // `O_MULO`: constant multiplier fast paths (avoids `umulh` and preserves overflow flags).
        if bits >= 32 {
            let mut k: u64 = 0;
            let kb = cr.const_of(t.b, &mut k);
            let ka = !kb && cr.const_of(t.a, &mut k);
            if kb || ka {
                let va = if kb {
                    t.a
                } else {
                    t.b
                };
                let ra = self.val_reg(cr, cfg, mf, va);
                let max_u = mask_of(bits);
                let mval = k & max_u;
                if mval == 0 {
                    if need_res {
                        self.emit_movi(mf, dst, 0, sf, false);
                    }
                    if flag_v != m::NO_REG {
                        self.emit_movi(mf, flag_v, 0, false, false);
                    }
                    return;
                }
                if mval == 1 {
                    if need_res {
                        self.emit_copy(
                            mf,
                            dst,
                            ra,
                            false,
                            if sf {
                                8u8
                            } else {
                                4u8
                            },
                        );
                    }
                    if flag_v != m::NO_REG {
                        self.emit_movi(mf, flag_v, 0, false, false);
                    }
                    return;
                }
                if !signed {
                    if mval == 2 {
                        self.emit_raw2(mf, a::addsub_reg(sf, 0, true, 0, 0, 0, 0, 0), dst, ra, ra, fl64 | m::AIF_WFLAGS);
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::HS),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    if (mval & mval - 1) == 0 {
                        let s = mval.trailing_zeros() as u32;
                        let top = ~(max_u >> s as u64) & max_u;
                        let li = a::logical_imm(top, sf);
                        if need_res {
                            self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), dst, ra, fl64);
                        }
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::logic_imm(sf, 3, a::ZR, 0, li),
                                m::RAW_RN | m::RAW_NO_WR,
                                m::NO_REG,
                                ra,
                                m::NO_REG,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::NE),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    let limit = max_u / mval;
                    if limit < 4096 || imm_insts_count(limit, sf) <= 2 {
                        if need_res {
                            if !self.try_lower_mul_const(cr, cfg, mf, dst, va, mval, sf) {
                                let mr = mf.new_vreg(false, 8);
                                self.emit_movi(mf, mr, mval, sf, false);
                                self.emit_raw2(mf, a::mul(sf, 0, 0, 0), dst, ra, mr, fl64);
                            }
                        }
                        if flag_v != m::NO_REG {
                            if limit < 4096 {
                                self.emit_raw(
                                    mf,
                                    a::cmp_imm(sf, 0, limit as u32),
                                    m::RAW_RN | m::RAW_NO_WR,
                                    m::NO_REG,
                                    ra,
                                    m::NO_REG,
                                    m::NO_REG,
                                    fl64 | m::AIF_WFLAGS,
                                );
                            } else {
                                let lr = mf.new_vreg(false, 8);
                                self.emit_movi(mf, lr, limit, sf, false);
                                self.emit_raw(
                                    mf,
                                    a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0),
                                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                                    m::NO_REG,
                                    ra,
                                    lr,
                                    m::NO_REG,
                                    fl64 | m::AIF_WFLAGS,
                                );
                            }
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::HI),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                } else {
                    if mval == max_u {
                        self.emit_raw(
                            mf,
                            a::addsub_reg(sf, 1, true, 0, a::ZR, 0, 0, 0),
                            m::RAW_RD | m::RAW_RM_AS_RN,
                            dst,
                            ra,
                            m::NO_REG,
                            m::NO_REG,
                            fl64 | m::AIF_WFLAGS,
                        );
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::VS),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    if mval == 2 {
                        self.emit_raw2(mf, a::addsub_reg(sf, 0, true, 0, 0, 0, 0, 0), dst, ra, ra, fl64 | m::AIF_WFLAGS);
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::VS),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                    if (mval & mval - 1) == 0 && mval < 1u64 << (bits - 1) as u64 {
                        let s = mval.trailing_zeros() as u32;
                        let shv = if need_res {
                            dst
                        } else {
                            mf.new_vreg(false, 8)
                        };
                        self.emit_raw1(mf, a::lsl_imm(sf, 0, 0, s), shv, ra, fl64);
                        if flag_v != m::NO_REG {
                            self.emit_raw(
                                mf,
                                a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 2, s),
                                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                                m::NO_REG,
                                ra,
                                shv,
                                m::NO_REG,
                                fl64 | m::AIF_WFLAGS,
                            );
                            self.emit_raw(
                                mf,
                                a::cset(false, 0, a::NE),
                                m::RAW_RD,
                                flag_v,
                                m::NO_REG,
                                m::NO_REG,
                                m::NO_REG,
                                m::AIF_RFLAGS,
                            );
                        }
                        return;
                    }
                }
            }
        }

        // General `O_MULO`.
        if bits == 64 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            if need_res || signed {
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), dst, rn, rm, m::AIF_64);
            }
            if flag_v != m::NO_REG {
                let hi = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mulh(signed, 0, 0, 0), hi, rn, rm, m::AIF_64);
                if signed {
                    self.emit_raw(
                        mf,
                        a::addsub_reg(true, 1, true, a::ZR, 0, 0, 2, 63),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        m::NO_REG,
                        hi,
                        dst,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                } else {
                    self.emit_raw(
                        mf,
                        a::cmp_imm(true, 0, 0),
                        m::RAW_RN | m::RAW_NO_WR,
                        m::NO_REG,
                        hi,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                }
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        } else if bits == 32 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            let prod = mf.new_vreg(false, 8);
            self.emit_raw2(mf, a::mull(signed, 0, 0, 0), prod, rn, rm, m::AIF_64);
            self.emit_copy(mf, dst, prod, false, 4);
            if flag_v != m::NO_REG {
                if signed {
                    self.emit_raw(
                        mf,
                        a::addsub_ext(true, 1, true, a::ZR, 0, 0, 6, 0),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        m::NO_REG,
                        prod,
                        dst,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                } else {
                    self.emit_raw(
                        mf,
                        a::addsub_reg(true, 1, true, a::ZR, a::ZR, 0, 1, 32),
                        m::RAW_RM_AS_RN | m::RAW_NO_WR,
                        m::NO_REG,
                        prod,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_WFLAGS,
                    );
                }
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        } else {
            let rn = if signed {
                self.val_sext(cr, cfg, mf, t.a, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, t.a, ty)
            };
            let rm = if signed {
                self.val_sext(cr, cfg, mf, t.b, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, t.b, ty)
            };
            self.emit_raw2(mf, a::mul(false, 0, 0, 0), dst, rn, rm, 0);
            if flag_v != m::NO_REG {
                let opt = if signed {
                    4u32
                } else {
                    0u32
                } + if bits == 16 {
                    1u32
                } else {
                    0u32
                };
                self.emit_raw(
                    mf,
                    a::addsub_ext(false, 1, true, a::ZR, 0, 0, opt, 0),
                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                    m::NO_REG,
                    dst,
                    dst,
                    m::NO_REG,
                    m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        }
    }

    // ---- 128-bit integer (`T_I128`) register-pair `(v_lo, v_hi)` lowering ----

    fn emit_libcall_i128(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        sym_name: str,
        arg_mask: u64,
        ret_mask: u64,
    ) {
        let os = cr.obj().sym(sym_name);
        mf.has_call = true;
        let clob: u64 = self.default_call_clob(cfg) | arg_mask | ret_mask;
        let ci = mf.calls.len() as u32;
        mf.calls.push(
            m::MirCall {
                lir_sym: NONE,
                obj_sym: os,
                arg_mask: arg_mask,
                ret_mask: ret_mask,
                clob_mask: clob,
                is_indirect: false,
                is_noret: false,
                is_term_noret: false,
                is_pm: false,
                is_const_thunk: false,
                is_tick: false,
                got_ind: false,
                pkg_sym: NONE,
            },
        );
        let mut ins = m::minit(m::AI_CALL, 8);
        ins.imm_idx = ci;
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
        if self.cur_mblk == 0 {
            self.entry_called = true;
        }
    }

    fn lower_i128_bin(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let (dlo, dhi) = self.ensure_i128(mf, i);
        let (wl, wh) = lv::pair_join(cr.b(), &cr.lv.pfold, i);
        if wl != VNONE {
            let rl = self.val_reg(cr, cfg, mf, wl);
            let rh = self.val_reg(cr, cfg, mf, wh);
            self.emit_copy(mf, dlo, rl, false, 8);
            self.emit_copy(mf, dhi, rh, false, 8);
            return;
        }
        let (alo, ahi) = self.val_i128(cr, mf, t.a);
        let (blo, bhi) = self.val_i128(cr, mf, t.b);
        let op = t.op;
        if op == O_ADD {
            self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 0, false, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS);
            return;
        }
        if op == O_SUB {
            self.emit_raw2(mf, a::addsub_reg(true, 1, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 1, false, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS);
            return;
        }
        if op == O_MUL {
            let t0 = mf.new_vreg(false, 8);
            let t1 = mf.new_vreg(false, 8);
            self.emit_raw2(mf, a::mul(true, 0, 0, 0), dlo, alo, blo, m::AIF_64);
            self.emit_raw2(mf, a::mulh(false, 0, 0, 0), t0, alo, blo, m::AIF_64);
            self.emit_raw3(mf, a::madd(true, false, 0, 0, 0, 0), t1, alo, bhi, t0, m::AIF_64);
            self.emit_raw3(mf, a::madd(true, false, 0, 0, 0, 0), dhi, ahi, blo, t1, m::AIF_64);
            return;
        }
        if op == O_AND || op == O_OR || op == O_XOR {
            let opc: u32 = if op == O_AND {
                0
            } else if op == O_OR {
                1
            } else {
                2
            };
            self.emit_raw2(mf, a::logic_reg(true, opc, false, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64);
            self.emit_raw2(mf, a::logic_reg(true, opc, false, 0, 0, 0, 0, 0), dhi, ahi, bhi, m::AIF_64);
            return;
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            let mut kv: u64 = 0;
            let mut has_const = cr.const_of(t.b, &mut kv);
            if !has_const && (t.b & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.b as usize].op == O_WCONST {
                let (w0, _) = self.wconst_words(cr.b(), cr.b().insts[t.b as usize]);
                kv = w0;
                has_const = true;
            }
            if has_const {
                let sh = kv as u32 & 127;
                if sh == 0 {
                    self.emit_copy(mf, dlo, alo, false, 8);
                    self.emit_copy(mf, dhi, ahi, false, 8);
                } else if op == O_SHL {
                    if sh < 64 {
                        self.emit_raw1(mf, a::lsl_imm(true, 0, 0, sh), dlo, alo, m::AIF_64);
                        self.emit_raw2(mf, a::extr(true, 0, 0, 0, 64 - sh), dhi, ahi, alo, m::AIF_64);
                    } else if sh == 64 {
                        self.emit_movi(mf, dlo, 0, true, false);
                        self.emit_copy(mf, dhi, alo, false, 8);
                    } else {
                        self.emit_movi(mf, dlo, 0, true, false);
                        self.emit_raw1(mf, a::lsl_imm(true, 0, 0, sh - 64), dhi, alo, m::AIF_64);
                    }
                } else if op == O_LSHR {
                    if sh < 64 {
                        self.emit_raw2(mf, a::extr(true, 0, 0, 0, sh), dlo, ahi, alo, m::AIF_64);
                        self.emit_raw1(mf, a::lsr_imm(true, 0, 0, sh), dhi, ahi, m::AIF_64);
                    } else if sh == 64 {
                        self.emit_copy(mf, dlo, ahi, false, 8);
                        self.emit_movi(mf, dhi, 0, true, false);
                    } else {
                        self.emit_raw1(mf, a::lsr_imm(true, 0, 0, sh - 64), dlo, ahi, m::AIF_64);
                        self.emit_movi(mf, dhi, 0, true, false);
                    }
                } else {
                    if sh < 64 {
                        self.emit_raw2(mf, a::extr(true, 0, 0, 0, sh), dlo, ahi, alo, m::AIF_64);
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, sh), dhi, ahi, m::AIF_64);
                    } else if sh == 64 {
                        self.emit_copy(mf, dlo, ahi, false, 8);
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), dhi, ahi, m::AIF_64);
                    } else {
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, sh - 64), dlo, ahi, m::AIF_64);
                        self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), dhi, ahi, m::AIF_64);
                    }
                }
                return;
            }
            // Variable 128-bit shift using `(x >> 1) >> (~s & 63)` branchless identity.
            let sh = blo;
            let not_s = mf.new_vreg(false, 8);
            self.emit_raw(
                mf,
                a::logic_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                not_s,
                sh,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64,
            );
            if op == O_SHL {
                let lo_s = mf.new_vreg(false, 8);
                let hi_s = mf.new_vreg(false, 8);
                let lo1 = mf.new_vreg(false, 8);
                let carry = mf.new_vreg(false, 8);
                let hi_lt = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSLV, 0, 0, 0), lo_s, alo, sh, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSLV, 0, 0, 0), hi_s, ahi, sh, m::AIF_64);
                self.emit_raw1(mf, a::lsr_imm(true, 0, 0, 1), lo1, alo, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSRV, 0, 0, 0), carry, lo1, not_s, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), hi_lt, hi_s, carry, m::AIF_64);
                self.emit_raw(
                    mf,
                    a::logic_imm(true, 3, a::ZR, 0, a::logical_imm(64u64, true)),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    sh,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::csel(true, 0, 0, 0, a::ZR, 0, a::NE),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    dlo,
                    lo_s,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::NE), dhi, lo_s, hi_lt, m::AIF_64 | m::AIF_RFLAGS);
            } else {
                let is_ar = op == O_ASHR;
                let hi_op: u32 = if is_ar {
                    a::DP2_ASRV
                } else {
                    a::DP2_LSRV
                };
                let lo_s = mf.new_vreg(false, 8);
                let hi_s = mf.new_vreg(false, 8);
                let hi1 = mf.new_vreg(false, 8);
                let carry = mf.new_vreg(false, 8);
                let lo_lt = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSRV, 0, 0, 0), lo_s, alo, sh, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, hi_op, 0, 0, 0), hi_s, ahi, sh, m::AIF_64);
                self.emit_raw1(mf, a::lsl_imm(true, 0, 0, 1), hi1, ahi, m::AIF_64);
                self.emit_raw2(mf, a::dp2(true, a::DP2_LSLV, 0, 0, 0), carry, hi1, not_s, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), lo_lt, lo_s, carry, m::AIF_64);
                let hi_ge = if is_ar {
                    let sgn = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), sgn, ahi, m::AIF_64);
                    sgn
                } else {
                    m::NO_REG
                };
                self.emit_raw(
                    mf,
                    a::logic_imm(true, 3, a::ZR, 0, a::logical_imm(64u64, true)),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    sh,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::NE), dlo, hi_s, lo_lt, m::AIF_64 | m::AIF_RFLAGS);
                if is_ar {
                    self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::NE), dhi, hi_ge, hi_s, m::AIF_64 | m::AIF_RFLAGS);
                } else {
                    self.emit_raw(
                        mf,
                        a::csel(true, 0, 0, 0, a::ZR, 0, a::NE),
                        m::RAW_RD | m::RAW_RM_AS_RN,
                        dhi,
                        hi_s,
                        m::NO_REG,
                        m::NO_REG,
                        m::AIF_64 | m::AIF_RFLAGS,
                    );
                }
            }
            return;
        }
        if op == O_SDIV || op == O_UDIV || op == O_SREM || op == O_UREM {
            self.emit_copy(mf, 0, alo, false, 8);
            self.emit_copy(mf, 1, ahi, false, 8);
            self.emit_copy(mf, 2, blo, false, 8);
            self.emit_copy(mf, 3, bhi, false, 8);
            self.emit_libcall_i128(cr, cfg, mf, place::rt128_arith(op), 0xFu64, 0x3u64);
            self.emit_copy(mf, dlo, 0, false, 8);
            self.emit_copy(mf, dhi, 1, false, 8);
            return;
        }
    }

    fn lower_i128_un(self: &mut Self, cr: &mut place::Core, _cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let (dlo, dhi) = self.ensure_i128(mf, i);
        let (alo, ahi) = self.val_i128(cr, mf, t.a);
        let op = t.op;
        if op == O_NEG {
            self.emit_raw(
                mf,
                a::addsub_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dlo,
                alo,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw(
                mf,
                a::adc(true, 1, false, 0, a::ZR, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dhi,
                ahi,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_RFLAGS,
            );
        } else if op == O_NOT {
            self.emit_raw(
                mf,
                a::logic_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dlo,
                alo,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64,
            );
            self.emit_raw(
                mf,
                a::logic_reg(true, 1, true, 0, a::ZR, 0, 0, 0),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dhi,
                ahi,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64,
            );
        } else if op == O_BSWAP {
            self.emit_raw1(mf, a::dp1(true, a::DP1_REV64, 0, 0), dlo, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_REV64, 0, 0), dhi, alo, m::AIF_64);
        } else if op == O_BITREV {
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), dlo, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), dhi, alo, m::AIF_64);
        } else if op == O_CLZ {
            let cl_hi = mf.new_vreg(false, 8);
            let cl_lo = mf.new_vreg(false, 8);
            let cl_lo64 = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), cl_hi, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), cl_lo, alo, m::AIF_64);
            self.emit_raw1(mf, a::add_imm(true, 0, 0, 64), cl_lo64, cl_lo, m::AIF_64);
            self.emit_raw(
                mf,
                a::cmp_imm(true, 0, 0),
                m::RAW_RN | m::RAW_NO_WR,
                m::NO_REG,
                ahi,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::EQ), dlo, cl_lo64, cl_hi, m::AIF_64 | m::AIF_RFLAGS);
            self.emit_movi(mf, dhi, 0, true, false);
        } else if op == O_CTZ {
            let rlo = mf.new_vreg(false, 8);
            let rhi = mf.new_vreg(false, 8);
            let ct_lo = mf.new_vreg(false, 8);
            let ct_hi = mf.new_vreg(false, 8);
            let ct_hi64 = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), rlo, alo, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), rhi, ahi, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), ct_lo, rlo, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), ct_hi, rhi, m::AIF_64);
            self.emit_raw1(mf, a::add_imm(true, 0, 0, 64), ct_hi64, ct_hi, m::AIF_64);
            self.emit_raw(
                mf,
                a::cmp_imm(true, 0, 0),
                m::RAW_RN | m::RAW_NO_WR,
                m::NO_REG,
                alo,
                m::NO_REG,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, a::EQ), dlo, ct_hi64, ct_lo, m::AIF_64 | m::AIF_RFLAGS);
            self.emit_movi(mf, dhi, 0, true, false);
        } else if op == O_POPCNT {
            let v0 = mf.new_vreg(true, 16);
            let v1 = mf.new_vreg(true, 16);
            let v2 = mf.new_vreg(true, 16);
            let v3 = mf.new_vreg(true, 8);
            self.emit_raw1(mf, a::fmov_gv(true, true, 0, 0), v0, alo, m::AIF_FP);
            self.emit_raw_tied(mf, 0x4E181C00u32, m::RAW_RN, v1, v0, ahi, m::NO_REG, m::AIF_FP); // ins v.d[1], x
            self.emit_raw1(mf, a::v2op(true, a::V2_CNT, 0, 0, 0), v2, v1, m::AIF_FP);
            self.emit_raw1(mf, 0x4E31B800u32, v3, v2, m::AIF_FP); // addv b, v.16b
            self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dlo, v3, 0);
            self.emit_movi(mf, dhi, 0, true, false);
        }
    }

    fn lower_i128_ovf(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        flag_v: u32,
    ) {
        let (dlo, dhi) = self.ensure_i128(mf, i);
        let (alo, ahi) = self.val_i128(cr, mf, t.a);
        let (blo, bhi) = self.val_i128(cr, mf, t.b);
        let signed = t.aux == OV_SIGNED;
        if t.op == O_ADDO {
            self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 0, true, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS | m::AIF_WFLAGS);
            let cc = if signed {
                a::VS
            } else {
                a::HS
            };
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, flag_v, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
        } else if t.op == O_SUBO {
            self.emit_raw2(mf, a::addsub_reg(true, 1, true, 0, 0, 0, 0, 0), dlo, alo, blo, m::AIF_64 | m::AIF_WFLAGS);
            self.emit_raw2(mf, a::adc(true, 1, true, 0, 0, 0), dhi, ahi, bhi, m::AIF_64 | m::AIF_RFLAGS | m::AIF_WFLAGS);
            let cc = if signed {
                a::VS
            } else {
                a::LO
            };
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, flag_v, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
        } else {
            // `O_MULO` for i128: exact 128-bit multiply + overflow check.
            if !signed {
                // Unsigned: overflow iff (ahi != 0 && bhi != 0) || umulh(alo, bhi) != 0 || umulh(ahi, blo) != 0
                // || umulh(alo, blo) + alo*bhi + ahi*blo overflows 64 bits.
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), dlo, alo, blo, m::AIF_64);
                let h0 = mf.new_vreg(false, 8);
                let p1 = mf.new_vreg(false, 8);
                let h1 = mf.new_vreg(false, 8);
                let p2 = mf.new_vreg(false, 8);
                let h2 = mf.new_vreg(false, 8);
                let s1 = mf.new_vreg(false, 8);
                let c1 = mf.new_vreg(false, 8);
                let c2 = mf.new_vreg(false, 8);
                let hh = mf.new_vreg(false, 8);
                let ov1 = mf.new_vreg(false, 8);
                let ov2 = mf.new_vreg(false, 8);
                let ov3 = mf.new_vreg(false, 8);
                let ov4 = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::mulh(false, 0, 0, 0), h0, alo, blo, m::AIF_64);
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), p1, alo, bhi, m::AIF_64);
                self.emit_raw2(mf, a::mulh(false, 0, 0, 0), h1, alo, bhi, m::AIF_64);
                self.emit_raw2(mf, a::mul(true, 0, 0, 0), p2, ahi, blo, m::AIF_64);
                self.emit_raw2(mf, a::mulh(false, 0, 0, 0), h2, ahi, blo, m::AIF_64);
                self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), s1, h0, p1, m::AIF_64 | m::AIF_WFLAGS);
                self.emit_raw(
                    mf,
                    a::cset(true, 0, a::HS),
                    m::RAW_RD,
                    c1,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                self.emit_raw2(mf, a::addsub_reg(true, 0, true, 0, 0, 0, 0, 0), dhi, s1, p2, m::AIF_64 | m::AIF_WFLAGS);
                self.emit_raw(
                    mf,
                    a::cset(true, 0, a::HS),
                    m::RAW_RD,
                    c2,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                // hh = (ahi != 0 && bhi != 0)
                self.emit_raw(
                    mf,
                    a::cmp_imm(true, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ahi,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::csel(true, 0, 0, 0, 0, a::ZR, a::NE),
                    m::RAW_RD | m::RAW_RN,
                    hh,
                    bhi,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_RFLAGS,
                );
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov1, h1, h2, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov2, c1, c2, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov3, ov1, ov2, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 0), ov4, ov3, hh, m::AIF_64);
                self.emit_raw(
                    mf,
                    a::cmp_imm(true, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ov4,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            } else {
                // Signed i128 overflow multiply via `__muloti4(a, b, &ov)`.
                let ov_slot = cr.slot_alloc(4, 4) as i32;
                let ov_ptr = mf.new_vreg(false, 8);
                self.emit_adroff(mf, ov_ptr, m::MEM_SP_SLOT, ov_slot, false);
                self.emit_copy(mf, 0, alo, false, 8);
                self.emit_copy(mf, 1, ahi, false, 8);
                self.emit_copy(mf, 2, blo, false, 8);
                self.emit_copy(mf, 3, bhi, false, 8);
                self.emit_copy(mf, 4, ov_ptr, false, 8);
                self.emit_libcall_i128(cr, cfg, mf, "__muloti4", 0x1Fu64, 0x3u64);
                self.emit_copy(mf, dlo, 0, false, 8);
                self.emit_copy(mf, dhi, 1, false, 8);
                let ov_raw = mf.new_vreg(false, 8);
                self.emit_load(mf, ov_raw, m::MEM_SP_SLOT, ov_slot, 4, false, false, 0);
                self.emit_raw(
                    mf,
                    a::cmp_imm(false, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ov_raw,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_WFLAGS,
                );
                self.emit_raw(
                    mf,
                    a::cset(false, 0, a::NE),
                    m::RAW_RD,
                    flag_v,
                    m::NO_REG,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_RFLAGS,
                );
            }
        }
    }

    // ---- Floating-point scalar & half-precision ----

    fn lower_fp_op(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        let d = ty == T_F64;
        let dst = self.ensure_vreg(mf, i, ty);
        if t.op == O_FADD && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 {
            let ea = cr.b().insts[t.a as usize];
            let eb = cr.b().insts[t.b as usize];
            if ea.op == O_VEXTRACT && eb.op == O_VEXTRACT && ea.a == eb.a && ea.aux + eb.aux == 1 && ea.aux != eb.aux && in_vreg(
                cr.vt(ea.a),
            ) && cr.lv.count[t.a as usize] == 1 && cr.lv.count[t.b as usize] == 1 {
                let rv = self.val_reg(cr, cfg, mf, ea.a);
                self.emit_raw1(mf, 0x7E30D800u32 | a::on(d, 1u32 << 22), dst, rv, m::AIF_FP);
                return;
            }
        }
        if t.op == O_FNEG {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fp1(d, a::FP_NEG, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if t.op == O_FSQRT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fp1(d, a::FP_SQRT, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if t.op == O_FMA {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let rm = self.val_reg(cr, cfg, mf, t.b);
            let ra = self.val_reg(cr, cfg, mf, t.c);
            self.emit_raw3(mf, a::fmadd(d, false, 0, 0, 0, 0), dst, rn, rm, ra, m::AIF_FP);
            return;
        }
        let rn = self.val_reg(cr, cfg, mf, t.a);
        let rm = self.val_reg(cr, cfg, mf, t.b);
        let opc: u32 = switch t.op {
            ir::O_FADD => a::FP_ADD,
            ir::O_FSUB => a::FP_SUB,
            ir::O_FMUL => a::FP_MUL,
            _ => a::FP_DIV,
        };
        self.emit_raw2(mf, a::fp2(d, opc, 0, 0, 0), dst, rn, rm, m::AIF_FP);
    }

    fn lower_half_conv(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let dst = self.ensure_vreg(mf, i, t.ty);
        if t.op == O_HTOF {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let vh = mf.new_vreg(true, 8);
            self.emit_raw1(mf, a::fmov_gv(false, true, 0, 0), vh, rn, m::AIF_FP);
            self.emit_raw1(mf, a::fcvt_h(true, 0, 0), dst, vh, m::AIF_FP);
        } else {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let vh = mf.new_vreg(true, 8);
            self.emit_raw1(mf, a::fcvt_h(false, 0, 0), vh, rn, m::AIF_FP);
            self.emit_raw1(mf, a::fmov_gv(false, false, 0, 0), dst, vh, 0);
            self.clean[i as usize] = true;
        }
    }

    // ---- Scalar conversions (`O_SEXT`..`O_INTTOPTR`) ----

    fn lower_conv(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let op = t.op;
        let ft = cr.vt(t.a);
        let tt = t.ty;
        if is_vec(tt) || is_vec(ft) {
            self.lower_vec_conv(cr, cfg, mf, i, t);
            return;
        }
        // Handle `T_I128` source or destination conversions.
        if tt == T_I128 || ft == T_I128 {
            self.lower_i128_conv(cr, cfg, mf, i, t, ft, tt);
            return;
        }
        let dst = self.ensure_vreg(mf, i, tt);
        let fb = type_bits(ft, 8);
        let tb = type_bits(tt, 8);

        if op == O_PTRTOINT || op == O_INTTOPTR {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb == 64 && fb == 64 {
                self.emit_copy(mf, dst, rn, false, 8);
            } else if fb < 64 && tb == 64 {
                let z = self.val_zext(cr, cfg, mf, t.a, ft);
                self.emit_zext32_to_64(cr, mf, dst, t.a, z);
            } else {
                self.emit_copy(
                    mf,
                    dst,
                    rn,
                    false,
                    if tb == 64 {
                        8u8
                    } else {
                        4u8
                    },
                );
            }
            return;
        }
        if op == O_BITCAST {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let ff = is_float(ft);
            let tf = is_float(tt);
            if ff == tf {
                let sz: u8 = if type_bytes(tt, 8) == 8 {
                    8u8
                } else {
                    4u8
                };
                self.emit_copy(mf, dst, rn, tf, sz);
            } else {
                let d = type_bytes(tt, 8) == 8;
                self.emit_raw1(
                    mf,
                    a::fmov_gv(d, tf, 0, 0),
                    dst,
                    rn,
                    if tf {
                        m::AIF_FP
                    } else {
                        0u16
                    },
                );
            }
            return;
        }
        if op == O_TRUNC {
            if cr.lv.xtrunc[i as usize] {
                if (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[t.a as usize] {
                    let s = cr.b().insts[t.a as usize];
                    let mut sh: u64 = 0;
                    if s.op == O_LSHR && cr.const_of(s.b, &mut sh) {
                        let rn = self.val_reg(cr, cfg, mf, s.a);
                        let sf = fb == 64;
                        self.emit_raw1(
                            mf,
                            a::bitfield(sf, 2, 0, 0, sh as u32, sh as u32 + tb - 1),
                            dst,
                            rn,
                            if sf {
                                m::AIF_64
                            } else {
                                0u16
                            },
                        );
                        self.clean[i as usize] = true;
                        return;
                    }
                }
                let rn = self.val_reg(cr, cfg, mf, t.a);
                if tb < 32 {
                    self.emit_raw1(mf, a::uxt(0, 0, tb), dst, rn, 0);
                } else {
                    self.emit_copy(mf, dst, rn, false, 4);
                }
                self.clean[i as usize] = true;
                return;
            }
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb == 32 {
                self.emit_copy(mf, dst, rn, false, 8);
            } else if tb == 1 {
                self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), dst, rn, 0);
                self.clean[i as usize] = true;
            } else {
                self.emit_copy(mf, dst, rn, false, 4);
            }
            return;
        }
        if op == O_ZEXT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let ax = self.vx(t.a) as usize;
            let cz64 = cr.is_clean_z(t.a, true);
            let cz32 = tb <= 32 && cr.is_clean_z(t.a, false);
            if cz64 {
                self.emit_copy(
                    mf,
                    dst,
                    rn,
                    false,
                    if tb == 64 {
                        8u8
                    } else {
                        4u8
                    },
                );
                self.clean[i as usize] = true;
                return;
            }
            if cz32 || tb == 32 && cr.arrived_ext(t.a, false) {
                self.emit_copy(mf, dst, rn, false, 4);
                if cz32 {
                    self.clean[i as usize] = true;
                }
                return;
            }
            if fb == 32 && tb == 64 {
                self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                self.clean[i as usize] = true;
                return;
            }
            if fb < 32 && (self.zext_blk[ax] == self.cur_mblk || self.zext_blk[ax] == 0) && self.zext_vreg[ax] != m::NO_REG {
                self.emit_copy(
                    mf,
                    dst,
                    self.zext_vreg[ax],
                    false,
                    if tb == 64 {
                        8u8
                    } else {
                        4u8
                    },
                );
                self.clean[i as usize] = true;
                return;
            }
            if fb == 1 {
                if self.clean[ax] {
                    if tb == 64 {
                        self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                    } else {
                        self.emit_copy(mf, dst, rn, false, 4);
                    }
                } else {
                    self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), dst, rn, 0);
                    self.zext_vreg[ax] = dst;
                    self.zext_blk[ax] = self.cur_mblk;
                }
            } else if self.clean[ax] {
                if tb == 64 {
                    self.emit_zext32_to_64(cr, mf, dst, t.a, rn);
                } else {
                    self.emit_copy(mf, dst, rn, false, 4);
                }
            } else {
                self.emit_raw1(mf, a::uxt(0, 0, fb), dst, rn, 0);
                self.zext_vreg[ax] = dst;
                self.zext_blk[ax] = self.cur_mblk;
            }
            self.clean[i as usize] = true;
            return;
        }
        if op == O_SEXT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb == 32 && cr.arrived_ext(t.a, true) {
                self.emit_copy(mf, dst, rn, false, 4);
                return;
            }
            let sf = tb == 64;
            self.emit_raw1(
                mf,
                a::sxt(sf, 0, 0, fb),
                dst,
                rn,
                if sf {
                    m::AIF_64
                } else {
                    0u16
                },
            );
            return;
        }
        if op == O_FPEXT {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fcvt(true, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if op == O_FPTRUNC {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            self.emit_raw1(mf, a::fcvt(false, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if op == O_SITOFP || op == O_UITOFP {
            let signed = op == O_SITOFP;
            let d = tt == T_F64;
            let sf = fb == 64;
            let rn = if fb < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.a, ft, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ft)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            self.emit_raw1(mf, a::cvtf(sf, d, signed, 0, 0), dst, rn, m::AIF_FP);
            return;
        }
        if op == O_FPTOSI || op == O_FPTOUI {
            let signed = op == O_FPTOSI;
            let d = ft == T_F64;
            let sf = tb == 64;
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if tb < 32 && t.aux != CV_UNCHECKED {
                let raw = mf.new_vreg(false, 4);
                self.emit_raw1(mf, a::fcvtz(false, d, signed, 0, 0), raw, rn, 0);
                self.emit_clamp_lane(mf, dst, raw, tb, signed);
            } else {
                self.emit_raw1(
                    mf,
                    a::fcvtz(sf, d, signed, 0, 0),
                    dst,
                    rn,
                    if sf {
                        m::AIF_64
                    } else {
                        0u16
                    },
                );
            }
            return;
        }
    }

    fn emit_clamp_lane(self: &Self, mf: &mut m::MirFn, dst: u32, src: u32, tb: u32, signed: bool) {
        let hi: u64 = if signed {
            (1u64 << (tb - 1) as u64) - 1
        } else {
            (1u64 << tb as u64) - 1
        };
        let r_hi = mf.new_vreg(false, 4);
        self.emit_movi(mf, r_hi, hi, false, false);
        self.emit_raw(
            mf,
            a::addsub_reg(false, 1, true, a::ZR, 0, 0, 0, 0),
            m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
            m::NO_REG,
            src,
            r_hi,
            m::NO_REG,
            m::AIF_WFLAGS,
        );
        let mid = if signed {
            mf.new_vreg(false, 4)
        } else {
            dst
        };
        self.emit_raw2(
            mf,
            a::csel(
                false,
                0,
                0,
                0,
                0,
                0,
                if signed {
                    a::GT
                } else {
                    a::HI
                },
            ),
            mid,
            r_hi,
            src,
            m::AIF_RFLAGS,
        );
        if signed {
            let r_lo = mf.new_vreg(false, 4);
            self.emit_movi(mf, r_lo, ~hi & 0xFFFFFFFFu64, false, false);
            self.emit_raw(
                mf,
                a::addsub_reg(false, 1, true, a::ZR, 0, 0, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                mid,
                r_lo,
                m::NO_REG,
                m::AIF_WFLAGS,
            );
            self.emit_raw2(mf, a::csel(false, 0, 0, 0, 0, 0, a::LT), dst, r_lo, mid, m::AIF_RFLAGS);
        }
    }

    fn lower_i128_conv(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        ft: u8,
        tt: u8,
    ) {
        let op = t.op;
        if op == O_TRUNC && ft == T_I128 {
            let (alo, _ahi) = self.val_i128(cr, mf, t.a);
            let dst = self.ensure_vreg(mf, i, tt);
            let tb = type_bits(tt, 8);
            if tb == 64 {
                self.emit_copy(mf, dst, alo, false, 8);
            } else if tb == 1 {
                self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), dst, alo, 0);
                self.clean[i as usize] = true;
            } else {
                self.emit_copy(mf, dst, alo, false, 4);
            }
            return;
        }
        if (op == O_ZEXT || op == O_SEXT) && tt == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let fb = type_bits(ft, 8);
            if op == O_ZEXT {
                if fb == 64 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_copy(mf, dlo, rn, false, 8);
                } else {
                    let rn = self.val_zext(cr, cfg, mf, t.a, ft);
                    self.emit_copy(mf, dlo, rn, false, 4);
                }
                self.emit_movi(mf, dhi, 0, true, false);
            } else {
                if fb == 64 {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_copy(mf, dlo, rn, false, 8);
                } else {
                    let rn = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_raw1(mf, a::sxt(true, 0, 0, fb), dlo, rn, m::AIF_64);
                }
                self.emit_raw1(mf, a::asr_imm(true, 0, 0, 63), dhi, dlo, m::AIF_64);
            }
            return;
        }
        if (op == O_SITOFP || op == O_UITOFP) && ft == T_I128 {
            let (alo, ahi) = self.val_i128(cr, mf, t.a);
            let dst = self.ensure_vreg(mf, i, tt);
            let d = tt == T_F64;
            self.emit_copy(mf, 0, alo, false, 8);
            self.emit_copy(mf, 1, ahi, false, 8);
            self.emit_libcall_i128(cr, cfg, mf, place::rt128_conv(op, ft, tt), 0x3u64, bit(m::FP_BASE));
            self.emit_copy(
                mf,
                dst,
                m::FP_BASE,
                true,
                if d {
                    8u8
                } else {
                    4u8
                },
            );
            return;
        }
        if (op == O_FPTOSI || op == O_FPTOUI) && tt == T_I128 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let fd = ft == T_F64;
            self.emit_copy(
                mf,
                m::FP_BASE,
                rn,
                true,
                if fd {
                    8u8
                } else {
                    4u8
                },
            );
            self.emit_libcall_i128(cr, cfg, mf, place::rt128_conv(op, ft, tt), bit(m::FP_BASE), 0x3u64);
            self.emit_copy(mf, dlo, 0, false, 8);
            self.emit_copy(mf, dhi, 1, false, 8);
            return;
        }
        if op == O_BITCAST {
            if ft == T_I128 && tt == T_I128 {
                let (alo, ahi) = self.val_i128(cr, mf, t.a);
                let (dlo, dhi) = self.ensure_i128(mf, i);
                self.emit_copy(mf, dlo, alo, false, 8);
                self.emit_copy(mf, dhi, ahi, false, 8);
            }
        }
    }

    // ---- Memory operations (`O_PTRADD`, `O_LOAD`, `O_STORE`, `O_MEMCPY`, `O_MEMSET`, atomics) ----

    fn lower_ptradd(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let dst = self.ensure_vreg(mf, i, T_PTR);
        let scale = scale_of(t) as u64;
        let c_off = (t.c as i32) as i64;
        let mut kv: u64 = 0;
        let is_const = t.b == VNONE || cr.const_of(t.b, &mut kv);
        if is_const {
            let delta = if t.b == VNONE {
                c_off
            } else {
                c_off.wrapping_add((kv as i64).wrapping_mul(scale as i64))
            };
            if (t.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.a as usize].op == O_SLOTADDR {
                let st = cr.b().insts[t.a as usize];
                let tot = cr.slot_off[st.a as usize] as i64 + delta;
                if tot >= -0x7FFFFFF0i64 && tot <= 0x7FFFFFF0i64 {
                    self.emit_adroff(mf, dst, m::MEM_SP_SLOT, tot as i32, true);
                    return;
                }
            }
            let base = self.val_reg(cr, cfg, mf, t.a);
            if delta == 0 {
                self.emit_copy(mf, dst, base, false, 8);
                return;
            }
            if delta >= -0x7FFFFFF0i64 && delta <= 0x7FFFFFF0i64 {
                self.emit_adroff(mf, dst, base, delta as i32, false);
                return;
            }
            let off_r = mf.new_vreg(false, 8);
            self.emit_movi(mf, off_r, delta as u64, true, false);
            self.emit_raw2(mf, a::addsub_reg(true, 0, false, 0, 0, 0, 0, 0), dst, base, off_r, m::AIF_64);
            return;
        }
        let is_pow2 = scale != 0 && (scale & scale - 1) == 0;
        let sh = if is_pow2 {
            scale.trailing_zeros() as u32
        } else {
            99u32
        };
        // Direct `add xD, sp, xM, uxtx/uxtw/sxtw #sh` when base is `O_SLOTADDR` at offset 0.
        if (t.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.a as usize].op == O_SLOTADDR {
            let s = cr.b().insts[t.a as usize].a as usize;
            if (s >= self.salias_ptr.len() || self.salias_ptr[s] == m::NO_REG) && cr.slot_off[s] == 0 && is_pow2 && sh <= 4 {
                let mid = if c_off != 0 {
                    mf.new_vreg(false, 8)
                } else {
                    dst
                };
                let mut ix_v = t.b;
                let mut opt_ext: u32 = 3; // uxtx
                if (ix_v & (VPARAM | VFLAG)) == 0 {
                    let bt = cr.b().insts[ix_v as usize];
                    if (bt.op == O_ZEXT || bt.op == O_SEXT) && cr.vt(bt.a) == T_I32 {
                        ix_v = bt.a;
                        opt_ext = if bt.op == O_ZEXT {
                            2
                        } else {
                            6
                        };
                    }
                }
                let ix = if opt_ext == 3 && type_bits(cr.vt(ix_v), 8) < 64 {
                    self.val_sext(cr, cfg, mf, ix_v, cr.vt(ix_v), true)
                } else {
                    self.val_reg(cr, cfg, mf, ix_v)
                };
                let id = self.emit_raw(
                    mf,
                    a::addsub_ext(true, 0, false, 0, a::SP, 0, opt_ext, sh),
                    m::RAW_RD | m::RAW_RM_AS_RN,
                    mid,
                    ix,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64,
                );
                mf.insts.index_mut(id as usize).base = m::MEM_SP_SLOT;
                if c_off != 0 {
                    self.emit_adroff(mf, dst, mid, t.c as i32, false);
                }
                return;
            }
        }
        let base = self.val_reg(cr, cfg, mf, t.a);
        let mid = if c_off != 0 {
            mf.new_vreg(false, 8)
        } else {
            dst
        };
        let mut done = false;
        if (t.b & (VPARAM | VFLAG)) == 0 {
            let bt = cr.b().insts[t.b as usize];
            if (bt.op == O_ZEXT || bt.op == O_SEXT) && cr.vt(bt.a) == T_I32 {
                let ix = self.val_reg(cr, cfg, mf, bt.a);
                let opt: u32 = if bt.op == O_ZEXT {
                    2
                } else {
                    6
                };
                if is_pow2 && sh <= 4 {
                    self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, opt, sh), mid, base, ix, m::AIF_64);
                    done = true;
                } else if cfg.opt_tail && scale <= 24 && scale.count_ones() == 2 {
                    let s1 = scale.trailing_zeros() as u32;
                    let s2 = (scale & scale - 1).trailing_zeros() as u32;
                    let t0 = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, opt, s1), t0, base, ix, m::AIF_64);
                    self.emit_raw2(mf, a::addsub_ext(true, 0, false, 0, 0, 0, opt, s2), mid, t0, ix, m::AIF_64);
                    done = true;
                } else if !is_pow2 && scale <= 0xFFFFFFFFu64 {
                    let sr = mf.new_vreg(false, 8);
                    self.emit_movi(mf, sr, scale, false, false);
                    self.emit_raw3(mf, a::maddl(bt.op == O_SEXT, 0, 0, 0, 0), mid, ix, sr, base, m::AIF_64);
                    done = true;
                }
            }
        }
        if !done {
            let ity = cr.vt(t.b);
            let ib = type_bits(ity, 8);
            let ix = if ib < 64 {
                self.val_sext(cr, cfg, mf, t.b, ity, true)
            } else {
                self.val_reg(cr, cfg, mf, t.b)
            };
            if scale == 1 {
                self.emit_raw2(mf, a::addsub_reg(true, 0, false, 0, 0, 0, 0, 0), mid, base, ix, m::AIF_64);
            } else if is_pow2 && sh < 64 {
                self.emit_raw2(mf, a::addsub_reg(true, 0, false, 0, 0, 0, 0, sh), mid, base, ix, m::AIF_64);
            } else if !self.try_lower_mul_add_const(mf, true, false, mid, base, ix, scale) {
                let sr = mf.new_vreg(false, 8);
                self.emit_movi(mf, sr, scale, true, false);
                self.emit_raw3(mf, a::madd(true, false, 0, 0, 0, 0), mid, ix, sr, base, m::AIF_64);
            }
        }
        if c_off != 0 {
            self.emit_adroff(mf, dst, mid, t.c as i32, false);
        }
    }

    // Whether a recent store (within 16 instructions, hopping up to 4 single-predecessor or hot loop-latch
    // blocks) wrote part of `[lo, lo + pair_size)` off `addr` without writing the exact same full range.
    const fn store_fwd_hazard(self: &Self, cr: &place::Core, i: u32, addr: Value, lo: i64, pair_size: i64) bool {
        let b = cr.b();
        let hi = lo + pair_size;
        let half = pair_size / 2;
        let start_bi = cr.lv.def_blk[i as usize];
        let mut bi = start_bi;
        let mut cur = i;
        let mut stop_at = b.blocks[bi as usize].start;
        let mut wrapped = false;
        let mut budget: u32 = 16;
        for _ in 0..4u32 {
            let bk = b.blocks[bi as usize];
            while cur > stop_at {
                cur -= 1;
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                let s = b.insts[cur as usize];
                if s.op == O_STORE {
                    if s.a == addr {
                        let slo = (s.c as i32) as i64;
                        let ssz = type_bytes(cr.vt(s.b), cr.ptr) as i64;
                        if slo < hi && lo < slo + ssz {
                            if slo == lo && ssz == pair_size {
                                return false;
                            }
                            if ssz == half && (slo == lo || slo == lo + half) {
                                let want = if slo == lo {
                                    lo + half
                                } else {
                                    lo
                                };
                                let mut exact_pair = false;
                                if cur > bk.start {
                                    let p = b.insts[(cur - 1) as usize];
                                    if p.op == O_STORE && p.a == addr && (p.c as i32) as i64 == want && type_bytes(
                                        cr.vt(p.b),
                                        cr.ptr,
                                    ) as i64 == half {
                                        exact_pair = true;
                                    }
                                }
                                if !exact_pair && cur + 1 < bk.start + bk.len {
                                    let n = b.insts[(cur + 1) as usize];
                                    if n.op == O_STORE && n.a == addr && (n.c as i32) as i64 == want && type_bytes(
                                        cr.vt(n.b),
                                        cr.ptr,
                                    ) as i64 == half {
                                        exact_pair = true;
                                    }
                                }
                                if exact_pair {
                                    return false;
                                }
                            }
                            return true;
                        }
                    }
                    continue;
                }
                if s.op == O_CALL || s.op == O_CALLIND || s.op == O_MEMCPY || s.op == O_MEMSET || s.op == O_ASM || s.op == O_FENCE {
                    return false;
                }
            }
            if wrapped || budget == 0 || (bi + 1) as usize >= cr.lv.pat.len() {
                return false;
            }
            let p0 = cr.lv.pat[bi as usize];
            let p1 = cr.lv.pat[(bi + 1) as usize];
            let mut prev = NONE;
            if p1 - p0 == 1 {
                prev = cr.lv.preds[p0 as usize];
            } else if bi as usize < cr.lv.inner.len() && cr.lv.inner[bi as usize] == bi {
                let mut nl: u32 = 0;
                for q in p0..p1 {
                    let pr = cr.lv.preds[q as usize];
                    if (b.blocks[pr as usize].flags & BLOCK_RARE) != 0 {
                        continue;
                    }
                    let mut l = cr.lv.inner[pr as usize];
                    let mut inside = false;
                    for _ in 0..b.blocks.len() {
                        if l == NONE {
                            break;
                        }
                        if l == bi {
                            inside = true;
                            break;
                        }
                        l = cr.lv.parent[l as usize];
                    }
                    if inside {
                        prev = pr;
                        nl += 1;
                    }
                }
                if nl != 1 {
                    prev = NONE;
                }
            }
            if prev == NONE {
                return false;
            }
            bi = prev;
            let pbk = b.blocks[bi as usize];
            cur = if pbk.len != 0 {
                pbk.start + pbk.len - 1
            } else {
                pbk.start
            };
            if bi == start_bi {
                wrapped = true;
                stop_at = i + 1;
            } else {
                stop_at = pbk.start;
            }
        }
        return false;
    }

    fn lower_load(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        let vol = (t.aux & MEM_VOLATILE) != 0;
        let mut fl: u16 = if vol {
            m::AIF_VOLATILE | m::AIF_NO_LDP
        } else {
            0u16
        };
        let disp = t.c as i32;

        if ty == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 8, false, false);
            if !vol {
                let mut ins = m::minit(m::AI_LDP, 8);
                ins.dst = dlo;
                ins.dst2 = dhi;
                ins.base = ad.base;
                ins.disp = ad.disp;
                ins.fl = m::AIF_64;
                self.push_ins(mf, ins);
            } else {
                self.emit_load(mf, dlo, ad.base, ad.disp, 8, false, false, fl);
                self.emit_load(mf, dhi, ad.base, ad.disp + 8, 8, false, false, fl);
            }
            return;
        }
        if is_mem_ty(ty) {
            if i == self.ret_load {
                return;
            }
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 16, false, false);
            if ad.base == m::MEM_SP_SLOT && cr.load_in_place(i, ad.disp) {
                self.vslot[i as usize] = ad.disp;
                self.shared_mem[i as usize] = true;
                return;
            }
            let off = self.ensure_slot(cr, i, ty);
            self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, ad.base, ad.disp, type_bytes(ty, 8));
            return;
        }

        // Direct virtual-register read from an unspilled `L_REG` aggregate entry parameter.
        if !vol && (t.a & VPARAM) != 0 {
            let ax = self.vx(t.a) as usize;
            let pcnt = self.agg_part_cnt[ax];
            if pcnt != 0 {
                let pbase = self.agg_part_base[ax] as usize;
                let sz = type_bytes(ty, 8) as u8;
                let fp = is_fp_ty(ty);
                let dst = self.ensure_vreg(mf, i, ty);
                for q in 0..pcnt as usize {
                    let po = self.agg_part_off[pbase + q] as i32;
                    let ps = self.agg_part_sz[pbase + q] as i32;
                    if disp >= po && disp + sz as i32 <= po + ps && self.agg_part_fp[pbase + q] == fp {
                        let pvr = self.agg_part_vreg[pbase + q];
                        if disp == po && sz == ps as u8 {
                            self.emit_copy(
                                mf,
                                dst,
                                pvr,
                                fp,
                                if fp {
                                    sz
                                } else if sz == 8 {
                                    8u8
                                } else {
                                    4u8
                                },
                            );
                        } else if !fp {
                            let b_off = ((disp - po) * 8) as u32;
                            let b_wid = sz as u32 * 8;
                            self.emit_raw1(
                                mf,
                                a::bitfield(ps == 8, 2, 0, 0, b_off, b_off + b_wid - 1),
                                dst,
                                pvr,
                                if ps == 8 {
                                    m::AIF_64
                                } else {
                                    0u16
                                },
                            );
                        }
                        if !fp && sz <= 4 {
                            self.clean[i as usize] = true;
                        }
                        return;
                    }
                }
            }
        }

        let sz = type_bytes(ty, 8) as u8;
        let fp = is_fp_ty(ty);
        let dst = self.ensure_vreg(mf, i, ty);
        let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, sz, !vol, !vol);
        if ad.kind == 2 {
            let mut ins = m::minit(m::AI_LOAD_SYM, sz);
            ins.dst = dst;
            ins.disp = ad.disp;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else if ad.kind == 1 {
            let mut ins = m::minit(m::AI_LOAD_IX, sz);
            ins.dst = dst;
            ins.base = ad.base;
            ins.idx = ad.idx;
            ins.sub = ad.sub;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else {
            if !vol && (sz == 4 || sz == 8 || sz == 16) {
                let s64 = sz as i64;
                if self.store_fwd_hazard(cr, i, t.a, disp, 2 * s64) || self.store_fwd_hazard(
                    cr,
                    i,
                    t.a,
                    disp as i64 - s64,
                    2 * s64,
                ) {
                    fl |= m::AIF_NO_LDP;
                }
            }
            self.emit_load(mf, dst, ad.base, ad.disp, sz, fp, false, fl);
        }
        if !fp && sz <= 4 {
            self.clean[i as usize] = true;
        }
    }

    fn try_relay_agg_arg(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        v: Value,
        loc: ab::ALoc,
        arg_mask: &mut u64,
    ) bool {
        let b = cr.b();
        if cr.lv.relay.len() == 0 || (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_SLOTADDR {
            return false;
        }
        let s = b.insts[v as usize].a;
        let (rlo, rhi) = cr.lv.relayed_of(i);
        let mut relayed = false;
        for rq_i in rlo..rhi {
            let rq = cr.lv.relayed[rq_i as usize];
            let st = b.insts[(rq & 0xFFFFFFFF) as usize];
            if b.insts[st.a as usize].a != s {
                continue;
            }
            let pq = place::arg_part(b, &cr.lay, cr.ptr, loc, st);
            if pq == NONE {
                continue;
            }
            relayed = true;
            let pa = cr.lay.parts[(loc.p0 + pq) as usize];
            let pr = if pa.v {
                m::FP_BASE + pa.reg as u32
            } else {
                pa.reg as u32
            };
            let sty = cr.vt(st.b);
            let sbytes = type_bytes(sty, 8);
            let sv = if !pa.v && sbytes < 4 {
                self.val_zext(cr, cfg, mf, st.b, sty)
            } else {
                self.val_reg(cr, cfg, mf, st.b)
            };
            let sz: u8 = if pa.v {
                pa.size
            } else if sbytes == 8 {
                8u8
            } else {
                4u8
            };
            self.emit_copy(mf, pr, sv, pa.v, sz);
            *arg_mask |= bit(pr);
        }
        return relayed;
    }

    fn lower_store(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        bk: Block,
        i: u32,
        t: Inst,
    ) u32 {
        if i == self.into_store {
            return 0;
        }
        if i as usize < cr.lv.relay.len() && cr.lv.relay[i as usize] != NONE {
            return 0;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && cr.b().insts[t.a as usize].op == O_SLOTADDR {
            let s = cr.b().insts[t.a as usize].a as usize;
            if s < self.salias_x.len() && self.salias_x[s] != NONE && self.salias_x[s] != place::SLOT_RET && self.salias_x[s] == self.vx(
                t.b,
            ) {
                return 0;
            }
        }
        let ty = cr.vt(t.b);
        if self.has_ret_stores && i as usize < cr.rstore.len() && cr.rstore[i as usize] != 0 {
            let q = cr.rstore[i as usize] - 1;
            let pa = cr.self_lay.parts[(cr.self_lay.ret.p0 + q) as usize];
            let sv = self.val_reg(cr, cfg, mf, t.b);
            if is_fp_ty(ty) && !pa.v {
                let dv = mf.new_vreg(false, 8);
                self.emit_raw1(
                    mf,
                    a::fmov_gv(type_bytes(ty, 8) == 8, false, 0, 0),
                    dv,
                    sv,
                    if type_bytes(ty, 8) == 8 {
                        m::AIF_64
                    } else {
                        0u16
                    },
                );
                self.ret_part_vreg[q as usize] = dv;
            } else {
                self.ret_part_vreg[q as usize] = sv;
            }
            return 0;
        }
        let vol = (t.aux & MEM_VOLATILE) != 0;
        let fl: u16 = if vol {
            m::AIF_VOLATILE | m::AIF_NO_LDP
        } else {
            0u16
        };
        let disp = t.c as i32;

        // Coalesce runs of 4*q consecutive 8-byte zero stores into `movi v31.2d, #0` + `stp q31, q31`.
        let mut zk: u64 = 1;
        if ty == T_I64 && !vol && cr.const_of(t.b, &mut zk) && zk == 0 {
            let b = cr.b();
            let end = bk.start + bk.len;
            let mut cnt: u32 = 1;
            let base_off = t.c as i32;
            while i + cnt < end {
                let u = b.insts[(i + cnt) as usize];
                let mut uk: u64 = 1;
                if u.op != O_STORE || u.a != t.a || u.aux != t.aux || cr.vt(u.b) != T_I64 || !cr.const_of(u.b, &mut uk) || uk != 0 || u.c as i32 != base_off + 8 * cnt as i32 {
                    break;
                }
                cnt += 1;
            }
            let quads = cnt / 4;
            if quads != 0 {
                let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 16, false, false);
                if ad.disp % 16 == 0 {
                    let near = ad.disp >= -1024 && ad.disp + 32 * (quads as i32 - 1) <= 1008;
                    if near || quads >= 2 && ad.disp >= 0 && ad.disp < 4096 {
                        let packed: i64 = ((ad.disp as u32) as u64) as i64;
                        let mut ins = m::minit(m::AI_MEMSET, 8);
                        ins.base = ad.base;
                        ins.disp = (32 * quads) as i32;
                        ins.imm_idx = mf.add_imm(packed);
                        ins.sub = if (t.aux & MEM_NONTEMPORAL) != 0 {
                            1u8
                        } else {
                            0u8
                        };
                        self.push_ins(mf, ins);
                        return 4 * quads - 1;
                    }
                }
            }
        }

        if ty == T_I128 {
            let (slo, shi) = self.val_i128(cr, mf, t.b);
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 8, false, false);
            if !vol {
                let mut ins = m::minit(m::AI_STP, 8);
                ins.src0 = slo;
                ins.src1 = shi;
                ins.base = ad.base;
                ins.disp = ad.disp;
                ins.fl = m::AIF_64;
                self.push_ins(mf, ins);
            } else {
                self.emit_store(mf, slo, ad.base, ad.disp, 8, false, fl);
                self.emit_store(mf, shi, ad.base, ad.disp + 8, 8, false, fl);
            }
            return 0;
        }
        if is_mem_ty(ty) {
            let sx = self.vx(t.b);
            let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, 16, false, false);
            if self.ref_vreg[sx as usize] != m::NO_REG {
                self.emit_copy_slots(mf, ad.base, ad.disp, self.ref_vreg[sx as usize], 0, type_bytes(ty, 8));
            } else {
                let soff = self.vslot[sx as usize];
                self.emit_copy_slots(mf, ad.base, ad.disp, m::MEM_SP_SLOT, soff, type_bytes(ty, 8));
            }
            return 0;
        }

        let sz = type_bytes(ty, 8) as u8;
        let fp = is_fp_ty(ty);
        let mut zk0: u64 = 1;
        let src = if !fp && cr.const_of(t.b, &mut zk0) && (zk0 & mask_of(type_bits(ty, 8))) == 0 {
            a::ZR
        } else {
            self.val_reg(cr, cfg, mf, t.b)
        };
        let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, sz, !vol, !vol);
        if ad.kind == 2 {
            let mut ins = m::minit(m::AI_STORE_SYM, sz);
            ins.src0 = src;
            ins.disp = ad.disp;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else if ad.kind == 1 {
            let mut ins = m::minit(m::AI_STORE_IX, sz);
            ins.src0 = src;
            ins.base = ad.base;
            ins.idx = ad.idx;
            ins.sub = ad.sub;
            ins.fl = fl | if fp {
                m::AIF_FP
            } else {
                0u16
            };
            self.push_ins(mf, ins);
        } else {
            self.emit_store(mf, src, ad.base, ad.disp, sz, fp, fl);
        }
        return 0;
    }

    fn make_mem_fast_stub(self: &Self, cr: &mut place::Core, cfg: &m::MirCfg, kind: usize, name: str) u32 {
        let sname = switch kind {
            0 => "__sc_out.mset0",
            1 => "__sc_out.mset",
            2 => "__sc_out.mcpy",
            _ => "__sc_out.mmov",
        };
        let o = cr.obj();
        let esym = o.sym(sname);
        if o.syms[esym as usize].sec != ob::NOSEC {
            return esym;
        }
        let mut ws = Vector::<u32>::new();
        let b_zero = ws.len() as u32;
        ws.push(a::cbz(true, false, 2, 0));
        let lim: u32 = if kind <= 1 {
            256u32
        } else if kind == 3 {
            64u32
        } else {
            256u32
        };
        ws.push(a::cmp_imm(true, 2, lim));
        let b_slow = ws.len() as u32;
        ws.push(a::bcond(a::HI, 0));
        if kind <= 1 {
            if kind == 0 {
                ws.push(0x6F00E41F); // movi v31.2d, #0
            } else {
                ws.push(0x4E010C00 | 1u32 << 5 | 31); // dup v31.16b, w1
            }
            ws.push(a::addsub_reg(true, 0, false, a::IP1, 0, 2, 0, 0));
            ws.push(a::cmp_imm(true, 2, 16));
            let b_lt16 = ws.len() as u32;
            ws.push(a::bcond(a::LO, 0));
            ws.push(a::cmp_imm(true, 2, 32));
            let b_gt32 = ws.len() as u32;
            ws.push(a::bcond(a::HI, 0));
            ws.push(a::ldst_uimm(a::M_VQ, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP1, -16));
            ws.push(a::RET);
            ws[b_gt32 as usize] = a::repatch(ws[b_gt32 as usize], ((ws.len() as u32 - b_gt32) * 4) as i32);
            ws.push(a::cmp_imm(true, 2, 64));
            let b_gt64 = ws.len() as u32;
            ws.push(a::bcond(a::HI, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, 0, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, -32));
            ws.push(a::RET);
            ws[b_gt64 as usize] = a::repatch(ws[b_gt64 as usize], ((ws.len() as u32 - b_gt64) * 4) as i32);
            ws.push(a::sub_imm(true, a::IP1, a::IP1, 64));
            let loop_at = ws.len() as u32;
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, 0, 32));
            ws.push(a::ldstp(a::M_VQ, false, 1, 31, 31, 0, 64));
            ws.push(a::addsub_reg(true, 1, true, a::ZR, 0, a::IP1, 0, 0));
            ws.push(a::bcond(a::LO, ((loop_at as i64 - ws.len() as i64) * 4) as i32));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, 32));
            ws.push(a::RET);
            ws[b_lt16 as usize] = a::repatch(ws[b_lt16 as usize], ((ws.len() as u32 - b_lt16) * 4) as i32);
            let b_lt8 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 3, 0));
            ws.push(a::ldst_uimm(a::M_VD, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VD, false, 31, a::IP1, -8));
            ws.push(a::RET);
            ws[b_lt8 as usize] = a::repatch(ws[b_lt8 as usize], ((ws.len() as u32 - b_lt8) * 4) as i32);
            let b_lt4 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 2, 0));
            ws.push(a::ldst_uimm(a::M_VS, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VS, false, 31, a::IP1, -4));
            ws.push(a::RET);
            ws[b_lt4 as usize] = a::repatch(ws[b_lt4 as usize], ((ws.len() as u32 - b_lt4) * 4) as i32);
            let b_lt2 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 1, 0));
            ws.push(a::ldst_uimm(a::M_VH, false, 31, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VH, false, 31, a::IP1, -2));
            ws.push(a::RET);
            ws[b_lt2 as usize] = a::repatch(ws[b_lt2 as usize], ((ws.len() as u32 - b_lt2) * 4) as i32);
            ws.push(a::ldst_uimm(a::M_VB, false, 31, 0, 0));
        } else {
            let overlap = kind == 3;
            ws.push(a::addsub_reg(true, 0, false, a::IP0, 0, 2, 0, 0));
            ws.push(a::addsub_reg(true, 0, false, a::IP1, 1, 2, 0, 0));
            ws.push(a::cmp_imm(true, 2, 16));
            let b_lt16 = ws.len() as u32;
            ws.push(a::bcond(a::LO, 0));
            ws.push(a::cmp_imm(true, 2, 32));
            let b_gt32 = ws.len() as u32;
            ws.push(a::bcond(a::HI, 0));
            ws.push(a::ldst_uimm(a::M_VQ, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VQ, true, 31, a::IP1, -16));
            ws.push(a::ldst_uimm(a::M_VQ, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP0, -16));
            ws.push(a::RET);
            ws[b_gt32 as usize] = a::repatch(ws[b_gt32 as usize], ((ws.len() as u32 - b_gt32) * 4) as i32);
            let mut b_gt64 = NONE;
            if !overlap {
                ws.push(a::cmp_imm(true, 2, 64));
                b_gt64 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
            }
            ws.push(a::ldstp(a::M_VQ, true, 2, 28, 29, 1, 0));
            ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, a::IP1, -32));
            ws.push(a::ldstp(a::M_VQ, false, 2, 28, 29, 0, 0));
            ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, a::IP0, -32));
            ws.push(a::RET);
            if !overlap {
                ws[b_gt64 as usize] = a::repatch(ws[b_gt64 as usize], ((ws.len() as u32 - b_gt64) * 4) as i32);
                ws.push(a::sub_imm(true, a::IP0, a::IP0, 64));
                ws.push(a::sub_imm(true, a::IP1, a::IP1, 64));
                let loop_at = ws.len() as u32;
                ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, 1, 32));
                ws.push(a::ldstp(a::M_VQ, true, 1, 28, 29, 1, 64));
                ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, 0, 32));
                ws.push(a::ldstp(a::M_VQ, false, 1, 28, 29, 0, 64));
                ws.push(a::addsub_reg(true, 1, true, a::ZR, 0, a::IP0, 0, 0));
                ws.push(a::bcond(a::LO, ((loop_at as i64 - ws.len() as i64) * 4) as i32));
                ws.push(a::ldstp(a::M_VQ, true, 2, 28, 29, a::IP1, 0));
                ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, a::IP1, 32));
                ws.push(a::ldstp(a::M_VQ, false, 2, 28, 29, a::IP0, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, a::IP0, 32));
                ws.push(a::RET);
            }
            ws[b_lt16 as usize] = a::repatch(ws[b_lt16 as usize], ((ws.len() as u32 - b_lt16) * 4) as i32);
            let b_lt8 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 3, 0));
            ws.push(a::ldst_uimm(a::M_VD, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VD, true, 31, a::IP1, -8));
            ws.push(a::ldst_uimm(a::M_VD, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VD, false, 31, a::IP0, -8));
            ws.push(a::RET);
            ws[b_lt8 as usize] = a::repatch(ws[b_lt8 as usize], ((ws.len() as u32 - b_lt8) * 4) as i32);
            let b_lt4 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 2, 0));
            ws.push(a::ldst_uimm(a::M_VS, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VS, true, 31, a::IP1, -4));
            ws.push(a::ldst_uimm(a::M_VS, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VS, false, 31, a::IP0, -4));
            ws.push(a::RET);
            ws[b_lt4 as usize] = a::repatch(ws[b_lt4 as usize], ((ws.len() as u32 - b_lt4) * 4) as i32);
            let b_lt2 = ws.len() as u32;
            ws.push(a::tbz(false, 2, 1, 0));
            ws.push(a::ldst_uimm(a::M_VH, true, 30, 1, 0));
            ws.push(a::ldst_unscaled(a::M_VH, true, 31, a::IP1, -2));
            ws.push(a::ldst_uimm(a::M_VH, false, 30, 0, 0));
            ws.push(a::ldst_unscaled(a::M_VH, false, 31, a::IP0, -2));
            ws.push(a::RET);
            ws[b_lt2 as usize] = a::repatch(ws[b_lt2 as usize], ((ws.len() as u32 - b_lt2) * 4) as i32);
            ws.push(a::ldst_uimm(a::M_VB, true, 30, 1, 0));
            ws.push(a::ldst_uimm(a::M_VB, false, 30, 0, 0));
        }
        ws[b_zero as usize] = a::repatch(ws[b_zero as usize], ((ws.len() as u32 - b_zero) * 4) as i32);
        ws.push(a::RET);
        let slow_at = ws.len() as u32;
        ws[b_slow as usize] = a::repatch(ws[b_slow as usize], ((slow_at - b_slow) * 4) as i32);
        let mut slow_rel = slow_at;
        if kind == 0 {
            let r_hi: u8 = ast::pick(cfg.elf, 18u8, 16u8);
            ws.push(a::ldstp(a::M_X, false, 3, 29, 30, a::SP, -144));
            ws.push(a::ldstp(a::M_X, false, 2, 1, 2, a::SP, 16));
            ws.push(a::ldstp(a::M_X, false, 2, 3, 4, a::SP, 32));
            ws.push(a::ldstp(a::M_X, false, 2, 5, 6, a::SP, 48));
            ws.push(a::ldstp(a::M_X, false, 2, 7, 8, a::SP, 64));
            ws.push(a::ldstp(a::M_X, false, 2, 9, 10, a::SP, 80));
            ws.push(a::ldstp(a::M_X, false, 2, 11, 12, a::SP, 96));
            ws.push(a::ldstp(a::M_X, false, 2, 13, 14, a::SP, 112));
            ws.push(a::ldstp(a::M_X, false, 2, 15, r_hi, a::SP, 128));
            ws.push(a::mov_reg(false, 1, a::ZR));
            slow_rel = ws.len() as u32;
            ws.push(a::bl(0));
            ws.push(a::ldstp(a::M_X, true, 2, 15, r_hi, a::SP, 128));
            ws.push(a::ldstp(a::M_X, true, 2, 13, 14, a::SP, 112));
            ws.push(a::ldstp(a::M_X, true, 2, 11, 12, a::SP, 96));
            ws.push(a::ldstp(a::M_X, true, 2, 9, 10, a::SP, 80));
            ws.push(a::ldstp(a::M_X, true, 2, 7, 8, a::SP, 64));
            ws.push(a::ldstp(a::M_X, true, 2, 5, 6, a::SP, 48));
            ws.push(a::ldstp(a::M_X, true, 2, 3, 4, a::SP, 32));
            ws.push(a::ldstp(a::M_X, true, 2, 1, 2, a::SP, 16));
            ws.push(a::ldstp(a::M_X, true, 1, 29, 30, a::SP, 144));
            ws.push(a::RET);
        } else {
            ws.push(a::b(0));
        }
        let ext = o.sym(name);
        let sz = (ws.len() * 4) as u32;
        let at = o.define(esym, ob::S_TEXT, 4, sz, ob::SF_FUNC);
        o.put_words(ob::S_TEXT, &ws);
        o.reloc(ob::S_TEXT, a::R_BRANCH26, at as u32 + slow_rel * 4, ext, 0);
        self.emit_thunk_frame(o, cfg, esym, sz);
        return esym;
    }

    fn lower_memcpy_memset(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let mut n: u64 = 0;
        let is_const_n = cr.const_of(t.c, &mut n);
        let is_set = t.op == O_MEMSET;
        let overlap = t.op == O_MEMCPY && t.aux == MEM_OVERLAP;
        if is_const_n && n == 0 {
            return;
        }
        let inline_lim = if overlap {
            place::MEM_INLINE
        } else {
            256u64
        };
        if is_const_n && n <= inline_lim {
            let da = self.resolve_addr(cr, cfg, mf, t.a, 0, 8, false, false);
            if is_set {
                let mut kb: u64 = 0;
                let cbyte: u32 = if cr.const_of(t.b, &mut kb) {
                    (kb & 0xFF) as u32
                } else {
                    0x100u32
                };
                let packed: i64 = ((da.disp as u32) as u64 | cbyte as u64 << 32) as i64;
                let mut ins = m::minit(m::AI_MEMSET, 8);
                ins.base = da.base;
                ins.disp = n as i32;
                ins.imm_idx = mf.add_imm(packed);
                if cbyte == 0x100u32 {
                    ins.src0 = self.val_reg(cr, cfg, mf, t.b);
                }
                self.push_ins(mf, ins);
                return;
            }
            let sa = self.resolve_addr(cr, cfg, mf, t.b, 0, 8, false, false);
            if !overlap || n <= 16 && (n & n - 1) == 0 {
                self.emit_copy_slots(mf, da.base, da.disp, sa.base, sa.disp, n as u32);
                return;
            }
            // Overlapping inline copy (<= 128B): load all chunks into vregs first, then store all.
            let mut regs = Vector::<(u32, u8, bool, u32)>::new();
            let mut at: u32 = 0;
            while at as u64 < n {
                let left = n as u32 - at;
                let step: u8 = if left >= 16 {
                    16
                } else if left >= 8 {
                    8
                } else if left >= 4 {
                    4
                } else if left >= 2 {
                    2
                } else {
                    1
                };
                let fp = step == 16;
                let r = mf.new_vreg(fp, step);
                self.emit_load(mf, r, sa.base, sa.disp + at as i32, step, fp, false, 0);
                regs.push((r, step, fp, at));
                at += step;
            }
            for q in 0..regs.len() {
                let (r, step, fp, off) = regs[q];
                self.emit_store(mf, r, da.base, da.disp + off as i32, step, fp, 0);
            }
            return;
        }
        let name = gc::mem_block_name(t, overlap);
        if !cfg.pm && cr.mem_tail(i, t) {
            let r0 = self.val_reg(cr, cfg, mf, t.a);
            let r1 = self.val_reg(cr, cfg, mf, t.b);
            let r2 = self.val_reg(cr, cfg, mf, t.c);
            self.emit_copy(mf, 0, r0, false, 8);
            self.emit_copy(
                mf,
                1,
                r1,
                false,
                if is_set {
                    4u8
                } else {
                    8u8
                },
            );
            self.emit_copy(mf, 2, r2, false, 8);
            let os = cr.obj().sym(name);
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: os,
                    arg_mask: 0x7u64,
                    ret_mask: 0,
                    clob_mask: self.default_call_clob(cfg),
                    is_indirect: false,
                    is_noret: false,
                    is_term_noret: false,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: false,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_TAILCALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            self.tail_ret = i + 1;
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return;
        }
        if !is_const_n && !cr.rare(i) {
            let mut kb: u64 = 0;
            let kind: usize = if is_set {
                if cr.const_of(t.b, &mut kb) && (kb & 0xFF) == 0 {
                    0usize
                } else {
                    1usize
                }
            } else {
                if overlap {
                    3usize
                } else {
                    2usize
                }
            };
            let esym = self.make_mem_fast_stub(cr, cfg, kind, name);
            let r0 = self.val_reg(cr, cfg, mf, t.a);
            let r2 = self.val_reg(cr, cfg, mf, t.c);
            let argm: u64 = if kind == 0 {
                self.emit_copy(mf, 0, r0, false, 8);
                self.emit_copy(mf, 2, r2, false, 8);
                bit(0) | bit(2)
            } else {
                let r1 = self.val_reg(cr, cfg, mf, t.b);
                self.emit_copy(mf, 0, r0, false, 8);
                self.emit_copy(
                    mf,
                    1,
                    r1,
                    false,
                    if is_set {
                        4u8
                    } else {
                        8u8
                    },
                );
                self.emit_copy(mf, 2, r2, false, 8);
                0x7u64
            };
            let clob: u64 = if kind == 0 {
                bit(0) | bit(a::IP0) | bit(a::IP1) | bit(a::LR) | 0xFFFF_00FFu64 << 32
            } else {
                self.default_call_clob(cfg)
            };
            mf.has_call = true;
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: esym,
                    arg_mask: argm,
                    ret_mask: 0,
                    clob_mask: clob,
                    is_indirect: false,
                    is_noret: false,
                    is_term_noret: false,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: false,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_CALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            if self.cur_mblk == 0 {
                self.entry_called = true;
            }
            return;
        }
        // Call `memcpy` / `memset` / `memmove`.
        let r0 = self.val_reg(cr, cfg, mf, t.a);
        let r1 = self.val_reg(cr, cfg, mf, t.b);
        let r2 = self.val_reg(cr, cfg, mf, t.c);
        self.emit_copy(mf, 0, r0, false, 8);
        self.emit_copy(
            mf,
            1,
            r1,
            false,
            if is_set {
                4u8
            } else {
                8u8
            },
        );
        self.emit_copy(mf, 2, r2, false, 8);
        self.emit_libcall_i128(cr, cfg, mf, name, 0x7u64, 0x1u64);
    }

    fn lower_atomic(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let op = t.op;
        if op == O_FENCE {
            let mut ins = m::minit(m::AI_FENCE, 8);
            ins.sub = (t.aux & 7) as u8;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return;
        }
        let ty = if op == O_ALOAD || op == O_ARMW {
            t.ty
        } else {
            cr.vt(t.b)
        };
        let bytes = type_bytes(ty, 8) as u8;
        let ord = (t.aux & 7) as u8;
        let ord_fail = (t.aux >> 3 & 7) as u8;
        let rmw_op = (t.aux >> 4) as u8;
        let ai = mf.atomics.len() as u32;
        mf.atomics.push(
            m::MirAtomic { op: op, rmw_op: rmw_op, ord: ord, ord_fail: ord_fail, bytes: bytes, has_lse: cfg.cpu.lse },
        );
        let mut ins = m::minit(m::AI_ATOMIC, bytes);
        ins.imm_idx = ai;
        ins.fl = m::AIF_VOLATILE;
        let disp: i32 = if op == O_ACAS {
            0i32
        } else {
            t.c as i32
        };
        let ad = self.resolve_addr(cr, cfg, mf, t.a, disp, bytes, false, false);
        ins.base = ad.base;
        ins.disp = ad.disp;
        if op == O_ALOAD {
            ins.dst = self.ensure_vreg(mf, i, t.ty);
            if bytes < 4 {
                self.clean[i as usize] = true;
            }
        } else if op == O_ASTORE {
            ins.src0 = self.val_reg(cr, cfg, mf, t.b);
        } else if op == O_ARMW {
            ins.dst = self.ensure_vreg(mf, i, t.ty);
            ins.src0 = self.val_reg(cr, cfg, mf, t.b);
            ins.fl |= m::AIF_EARLY_CLOB;
            if bytes < 4 {
                self.clean[i as usize] = true;
            }
        } else if op == O_ACAS {
            ins.dst = self.ensure_vreg(mf, i, T_I8);
            ins.src0 = self.val_reg(cr, cfg, mf, t.b);
            ins.src1 = self.val_reg(cr, cfg, mf, t.c);
            ins.fl |= m::AIF_EARLY_CLOB;
            self.clean[i as usize] = true;
        }
        self.push_ins(mf, ins);
    }

    // ---- Comparisons, flags, `O_SELECT`, `O_BR`, `O_JMP`, parallel phi copies, `O_SWITCH` ----

    // Emit comparison flags for `O_ICMP` `t` and return the AArch64 condition code `cc`.
    fn emit_icmp_flags(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) u32 {
        let ty = cr.vt(t.a);
        let cond = t.aux;
        if ty == T_I128 {
            let (alo, ahi) = self.val_i128(cr, mf, t.a);
            let (blo, bhi) = self.val_i128(cr, mf, t.b);
            if cond == C_EQ || cond == C_NE {
                let x0 = mf.new_vreg(false, 8);
                let x1 = mf.new_vreg(false, 8);
                let or = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::logic_reg(true, 2, false, 0, 0, 0, 0, 0), x0, alo, blo, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 2, false, 0, 0, 0, 0, 0), x1, ahi, bhi, m::AIF_64);
                self.emit_raw(
                    mf,
                    a::logic_reg(true, 1, false, 0, 0, 0, 0, 0),
                    m::RAW_RD | m::RAW_RN | m::RAW_RM,
                    or,
                    x0,
                    x1,
                    m::NO_REG,
                    m::AIF_64,
                );
                self.emit_raw(
                    mf,
                    a::cmp_imm(true, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    or,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                return if cond == C_EQ {
                    a::EQ
                } else {
                    a::NE
                };
            }
            // Ordered 128-bit compare via `subs xzr, lo1, lo2; sbcs xzr, hi1, hi2`.
            let swap = cond == C_SGT || cond == C_SLE || cond == C_UGT || cond == C_ULE;
            let (l1, h1, l2, h2) = if swap {
                (blo, bhi, alo, ahi)
            } else {
                (alo, ahi, blo, bhi)
            };
            self.emit_raw(
                mf,
                a::addsub_reg(true, 1, true, a::ZR, 0, 0, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                l1,
                l2,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw(
                mf,
                a::adc(true, 1, true, a::ZR, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                h1,
                h2,
                m::NO_REG,
                m::AIF_64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
            );
            return switch cond {
                ir::C_SLT | ir::C_SGT => a::LT,
                ir::C_SGE | ir::C_SLE => a::GE,
                ir::C_ULT | ir::C_UGT => a::LO,
                _ => a::HS,
            };
        }

        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let signed = cond >= C_SLT && cond <= C_SGE;

        // Folded `CARRY_JOIN` compared against 0: carry flag is already live in NZCV.
        let mut kv: u64 = 0;
        if (cond == C_EQ || cond == C_NE) && cr.const_of(t.b, &mut kv) && (kv & mask_of(bits)) == 0 && (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.carry[t.a as usize] == lv::CARRY_JOIN && self.folded[t.a as usize] {
            let (l, eq) = lv::join_link(cr.b(), t.a);
            let sub = cr.b().insts[l as usize].op == O_SUBO;
            let cc = if sub != eq {
                a::LO
            } else {
                a::HS
            };
            return if cond == C_EQ {
                a::invert(cc)
            } else {
                cc
            };
        }
        // Fold `reduce_or(16B vec) ==/!= 0` -> `umaxp.4s` + `fmov` + `cmp #0` (`mask.any()`).
        if (cond == C_EQ || cond == C_NE) && cr.const_of(t.b, &mut kv) && (kv & mask_of(bits)) == 0 && (t.a & (VPARAM | VFLAG)) == 0 {
            let at = cr.b().insts[t.a as usize];
            if at.op == O_VOP && cr.lv.pfold[t.a as usize] {
                let v = cr.b().pool[at.a as usize];
                if in_vreg(cr.vt(v)) && type_bytes(cr.vt(v), 8) == 16 {
                    let rv = self.val_reg(cr, cfg, mf, v);
                    let tv = mf.new_vreg(true, 16);
                    let gp = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, 0x6EA0A400u32, tv, rv, rv, m::AIF_FP);
                    self.emit_raw1(mf, a::fmov_gv(true, false, 0, 0), gp, tv, m::AIF_64);
                    self.emit_cmp_raw(mf, a::cmp_imm(true, 0, 0), m::RAW_RN | m::RAW_NO_WR, gp, m::NO_REG, m::AIF_64);
                    return a64_cond(cond);
                }
            }
            if at.op == O_AND && at.ty == ty {
                let mut km: u64 = 0;
                if cr.const_of(at.b, &mut km) {
                    let mask = km & mask_of(bits);
                    let nrs = a::logical_imm(mask, sf);
                    if nrs != NONE {
                        let rn = self.val_reg(cr, cfg, mf, at.a);
                        self.emit_cmp_raw(
                            mf,
                            a::logic_imm(sf, 3, a::ZR, 0, nrs),
                            m::RAW_RN | m::RAW_NO_WR,
                            rn,
                            m::NO_REG,
                            fl64,
                        );
                        return a64_cond(cond);
                    }
                }
                if bits >= 32 {
                    let rn = self.val_reg(cr, cfg, mf, at.a);
                    let rm = self.val_reg(cr, cfg, mf, at.b);
                    self.emit_cmp_raw(
                        mf,
                        a::logic_reg(sf, 3, false, a::ZR, 0, 0, 0, 0),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        rn,
                        rm,
                        fl64,
                    );
                    return a64_cond(cond);
                }
            }
        }

        // Folded 32->64 extension in compare (`cmp x, w, uxtw/sxtw`).
        if sf {
            let xb = self.ext_use_opt(cr, t.b);
            if xb != 0 {
                let ra = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.b as usize].a);
                self.emit_cmp_raw(
                    mf,
                    a::addsub_ext(true, 1, true, a::ZR, 0, 0, xb, 0),
                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                    ra,
                    rm,
                    m::AIF_64,
                );
                return a64_cond(cond);
            }
            let xa = self.ext_use_opt(cr, t.a);
            if xa != 0 {
                let rb = self.val_reg(cr, cfg, mf, t.b);
                let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.a as usize].a);
                self.emit_cmp_raw(
                    mf,
                    a::addsub_ext(true, 1, true, a::ZR, 0, 0, xa, 0),
                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                    rb,
                    rm,
                    m::AIF_64,
                );
                return a64_cond(swap_icmp(cond));
            }
        }

        // Narrow equality with 0: `cmp #0` (or producer flag-upgrade) when clean, `tst #1` for bools, else `tst #mask`.
        if bits < 32 && (cond == C_EQ || cond == C_NE) && cr.const_of(t.b, &mut kv) && (kv & mask_of(bits)) == 0 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if self.clean[self.vx(t.a) as usize] || cr.is_clean_z(t.a, false) || cr.arrived_ext(t.a, false) {
                let fc = self.try_upgrade_set_flags(mf, rn, false, cond);
                if fc != NONE {
                    return fc;
                }
                self.emit_cmp_raw(mf, a::cmp_imm(false, 0, 0), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, 0);
                return a64_cond(cond);
            }
            let mask = if bits == 8 && self.is_bool_val(cr, t.a, 4) {
                1u64
            } else {
                mask_of(bits)
            };
            self.emit_cmp_raw(
                mf,
                a::logic_imm(false, 3, a::ZR, 0, a::logical_imm(mask, false)),
                m::RAW_RN | m::RAW_NO_WR,
                rn,
                m::NO_REG,
                0,
            );
            return a64_cond(cond);
        }

        // Immediate RHS compare (`cmp` / `cmn` / power-of-two `tst`).
        if cr.const_of(t.b, &mut kv) {
            let rn = if bits < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            let sv = if signed {
                sign_ext_imm(kv, bits)
            } else {
                (kv & mask_of(bits)) as i64
            };
            if sv == 0 {
                let fc = self.try_upgrade_set_flags(mf, rn, sf, cond);
                if fc != NONE {
                    return fc;
                }
            }
            if sv >= 0 && sv < 4096 {
                self.emit_cmp_raw(mf, a::cmp_imm(sf, 0, sv as u32), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, fl64);
                return a64_cond(cond);
            }
            if sv < 0 && sv > -4096 {
                self.emit_cmp_raw(mf, a::cmn_imm(sf, 0, (-sv) as u32), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, fl64);
                return a64_cond(cond);
            }
            let neg = 0u64.wrapping_sub(kv) & mask_of(bits);
            if !signed && bits >= 32 && neg != 0 && neg < 4096 {
                self.emit_cmp_raw(mf, a::cmn_imm(sf, 0, neg as u32), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, fl64);
                return a64_cond(cond);
            }
            // Power-of-two unsigned bound: `x >= 2^j` / `x < 2^j` via `tst x, #~(2^j - 1)`.
            let m = mask_of(bits);
            let lo = if cond == C_UGT || cond == C_ULE {
                kv & m
            } else {
                (kv & m).wrapping_sub(1)
            };
            if (cond == C_UGT || cond == C_ULE || cond == C_UGE || cond == C_ULT) && (kv & m) >= 4096 && lo < m && (lo & lo + 1) == 0 {
                let nrs = a::logical_imm(m & ~lo, sf);
                if nrs != NONE {
                    self.emit_cmp_raw(
                        mf,
                        a::logic_imm(sf, 3, a::ZR, 0, nrs),
                        m::RAW_RN | m::RAW_NO_WR,
                        rn,
                        m::NO_REG,
                        fl64,
                    );
                    return a64_cond(
                        if cond == C_UGT || cond == C_UGE {
                            C_NE
                        } else {
                            C_EQ
                        },
                    );
                }
            }
            if sv > 0 && sv < 16777216 && (sv & 0xFFF) == 0 {
                self.emit_cmp_raw(
                    mf,
                    a::addsub_imm(sf, 1, true, a::ZR, 0, (sv >> 12) as u32, true),
                    m::RAW_RN | m::RAW_NO_WR,
                    rn,
                    m::NO_REG,
                    fl64,
                );
                return a64_cond(cond);
            }
            if sv < 0 && sv > -16777216 && (-sv & 0xFFF) == 0 {
                self.emit_cmp_raw(
                    mf,
                    a::addsub_imm(sf, 0, true, a::ZR, 0, (-sv >> 12) as u32, true),
                    m::RAW_RN | m::RAW_NO_WR,
                    rn,
                    m::NO_REG,
                    fl64,
                );
                return a64_cond(cond);
            }
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_cmp_raw(
                mf,
                a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                rn,
                rm,
                fl64,
            );
            return a64_cond(cond);
        }

        let rn = if bits < 32 {
            if signed {
                self.val_sext(cr, cfg, mf, t.a, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, t.a, ty)
            }
        } else {
            self.val_reg(cr, cfg, mf, t.a)
        };
        let rm = if bits < 32 {
            if signed {
                self.val_sext(cr, cfg, mf, t.b, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, t.b, ty)
            }
        } else {
            self.val_reg(cr, cfg, mf, t.b)
        };
        // Check if an earlier `sub rd, rn, rm` (or `sub rd, rm, rn`) in the same block can be upgraded to `subs`,
        // or if the exact same `cmp rn, rm` / `cmp rm, rn` is already live in NZCV!
        if bits >= 32 {
            let sub_cc = self.try_upgrade_sub_flags(mf, rn, rm, sf, cond);
            if sub_cc != NONE {
                return sub_cc;
            }
        }
        let cmp_w = a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0);
        let swapped = self.emit_cmp_raw_swap(mf, cmp_w, m::RAW_RN | m::RAW_RM | m::RAW_NO_WR, rn, rm, fl64);
        return a64_cond(
            if swapped {
                swap_icmp(cond)
            } else {
                cond
            },
        );
    }

    const fn is_flag_clobber(ins: &m::MInst) bool {
        if (ins.fl & m::AIF_WFLAGS) != 0 {
            return true;
        }
        let op = ins.op;
        return op == m::AI_CALL || op == m::AI_TAILCALL || op == m::AI_ASM || op == m::AI_INTRIN || op == m::AI_ATOMIC || op == m::AI_MEMSET || op == m::AI_MEMCPY || op == m::AI_MEM_COPY_SLOTS || op == m::AI_VAARG || op == m::AI_DIT_ON || op == m::AI_DIT_OFF || op == m::AI_CANARY_CHK || op == m::AI_MASKED_MEM || op == m::AI_SYMADDR && (ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF);
    }

    // Emit a flag-setting `AI_RAW` comparison/test, skipping emission if the most recent flag-writer in
    // the current MIR block already executed the exact same comparison on the same SSA vregs.
    fn emit_cmp_raw(self: &Self, mf: &mut m::MirFn, word: u32, raw_fl: u8, rn: u32, rm: u32, fl: u16) {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let writes_r = !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) && (ins.dst != m::NO_REG && (ins.dst == rn || ins.dst == rm) || ins.dst2 != m::NO_REG && (ins.dst2 == rn || ins.dst2 == rm));
            if Isel::is_flag_clobber(&ins) {
                if ins.op == m::AI_RAW && ins.sub == raw_fl && ins.imm_idx == word && ins.src0 == rn && ins.src1 == rm {
                    return;
                }
                break;
            }
            if writes_r {
                break;
            }
        }
        self.emit_raw(mf, word, raw_fl, m::NO_REG, rn, rm, m::NO_REG, fl | m::AIF_WFLAGS);
    }

    // Like `emit_cmp_raw`, also reusing `cmp rm, rn` (returning `true` if mirrored).
    fn emit_cmp_raw_swap(self: &Self, mf: &mut m::MirFn, word: u32, raw_fl: u8, rn: u32, rm: u32, fl: u16) bool {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let writes_r = !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) && (ins.dst != m::NO_REG && (ins.dst == rn || ins.dst == rm) || ins.dst2 != m::NO_REG && (ins.dst2 == rn || ins.dst2 == rm));
            if Isel::is_flag_clobber(&ins) {
                if ins.op == m::AI_RAW && ins.sub == raw_fl && ins.imm_idx == word {
                    if ins.src0 == rn && ins.src1 == rm {
                        return false;
                    }
                    if ins.src0 == rm && ins.src1 == rn {
                        return true;
                    }
                }
                break;
            }
            if writes_r {
                break;
            }
        }
        self.emit_raw(mf, word, raw_fl, m::NO_REG, rn, rm, m::NO_REG, fl | m::AIF_WFLAGS);
        return false;
    }

    // Upgrade a preceding `add`/`sub`/`and`/`bic` producing `r` in the current block to set NZCV flags (`S=1`).
    fn try_upgrade_set_flags(self: &Self, mf: &mut m::MirFn, r: u32, sf: bool, c: u16) u32 {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if Isel::is_flag_clobber(&ins) || (ins.fl & m::AIF_RFLAGS) != 0 {
                return NONE;
            }
            if ins.op == m::AI_RAW && ins.dst == r && (ins.sub & m::RAW_RD) != 0 && (ins.sub & m::RAW_NO_WR) == 0 {
                let w = ins.imm_idx;
                if w >> 31 != 0 != sf {
                    return NONE;
                }
                let arith = (w & 0x3F200000) == 0x0B000000 || (w & 0x3F800000) == 0x11000000;
                let logic = (w & 0x7F000000) == 0x0A000000 || (w & 0x7F800000) == 0x12000000;
                if !arith && !logic {
                    return NONE;
                }
                let cc = if c == C_EQ || c == C_NE {
                    a64_cond(c)
                } else if c == C_SLT {
                    a::MI
                } else if c == C_SGE {
                    a::PL
                } else if logic && (c == C_SGT || c == C_SLE) {
                    a64_cond(c)
                } else {
                    return NONE;
                };
                if arith {
                    mf.insts.index_mut(idx).imm_idx = w | 1u32 << 29;
                } else {
                    mf.insts.index_mut(idx).imm_idx = w | 3u32 << 29;
                }
                mf.insts.index_mut(idx).fl |= m::AIF_WFLAGS;
                return cc;
            }
        }
        return NONE;
    }

    // Upgrade a preceding `sub rd, rn, rm` (or `sub rd, rm, rn`) in the current block to `subs` and reuse NZCV.
    fn try_upgrade_sub_flags(self: &Self, mf: &mut m::MirFn, rn: u32, rm: u32, sf: bool, c: u16) u32 {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let sub_pat = a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0) & 0xFFE0FC00;
        let subs_pat = a::addsub_reg(sf, 1, true, 0, 0, 0, 0, 0) & 0xFFE0FC00;
        let mut saw_rflags = false;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_RAW && (ins.sub & (m::RAW_RN | m::RAW_RM)) == (m::RAW_RN | m::RAW_RM) {
                let msk = ins.imm_idx & 0xFFE0FC00;
                if msk == subs_pat && (ins.fl & m::AIF_WFLAGS) != 0 {
                    if ins.src0 == rn && ins.src1 == rm {
                        return a64_cond(c);
                    }
                    if ins.src0 == rm && ins.src1 == rn {
                        return a64_cond(swap_icmp(c));
                    }
                    return NONE;
                }
                if !saw_rflags && msk == sub_pat && (ins.fl & m::AIF_WFLAGS) == 0 {
                    if ins.src0 == rn && ins.src1 == rm {
                        mf.insts.index_mut(idx).imm_idx |= 1u32 << 29;
                        mf.insts.index_mut(idx).fl |= m::AIF_WFLAGS;
                        return a64_cond(c);
                    }
                    if ins.src0 == rm && ins.src1 == rn {
                        mf.insts.index_mut(idx).imm_idx |= 1u32 << 29;
                        mf.insts.index_mut(idx).fl |= m::AIF_WFLAGS;
                        return a64_cond(swap_icmp(c));
                    }
                }
            }
            if Isel::is_flag_clobber(&ins) {
                return NONE;
            }
            if (ins.fl & m::AIF_RFLAGS) != 0 {
                saw_rflags = true;
            }
            if !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) && (ins.dst == rn || ins.dst2 == rn || ins.dst == rm || ins.dst2 == rm) {
                return NONE;
            }
        }
        return NONE;
    }

    // Conjunction / disjunction chain (`cr.lv.conj[v] != 0`) via `ccmp` / `ccmn`.
    fn emit_conj_flags(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value) u32 {
        let b = cr.b();
        let t = b.insts[v as usize];
        let b_leaf = cr.lv.conj[t.b as usize] == 0;
        let b_tst = (t.b & (VPARAM | VFLAG)) == 0 && {
            let x = b.insts[t.b as usize];
            (x.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[x.a as usize] && b.insts[x.a as usize].op == O_AND
        };
        let (first, leaf) = if b_leaf && !b_tst {
            (t.a, t.b)
        } else {
            (t.b, t.a)
        };
        let c1 = if cr.lv.conj[first as usize] != 0 {
            self.emit_conj_flags(cr, cfg, mf, first)
        } else {
            self.emit_icmp_flags(cr, cfg, mf, b.insts[first as usize])
        };
        let l = b.insts[leaf as usize];
        let c = l.aux;
        let ty = cr.vt(l.a);
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let signed = c >= C_SLT && c <= C_SGE;
        let ra = if bits < 32 {
            if signed {
                self.val_sext(cr, cfg, mf, l.a, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, l.a, ty)
            }
        } else {
            self.val_reg(cr, cfg, mf, l.a)
        };
        let lc = a64_cond(c);
        let and = t.op == O_AND;
        let run = if and {
            c1
        } else {
            a::invert(c1)
        };
        let nzcv = if and {
            a::nzcv_for(a::invert(lc))
        } else {
            a::nzcv_for(lc)
        };
        let mut k: u64 = 0;
        if cr.const_of(l.b, &mut k) {
            let kv: i64 = if signed {
                sign_ext_imm(k, bits)
            } else {
                (k & mask_of(bits)) as i64
            };
            if kv >= 0 && kv < 32 {
                self.emit_raw(
                    mf,
                    a::ccmp(sf, false, true, 0, kv as u32, nzcv, run),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
                );
                return lc;
            }
            if kv < 0 && kv > -32 {
                self.emit_raw(
                    mf,
                    a::ccmn_imm(sf, 0, (-kv) as u32, nzcv, run),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
                );
                return lc;
            }
            let neg = 0u64.wrapping_sub(k) & mask_of(bits);
            if !signed && bits >= 32 && neg != 0 && neg < 32 {
                self.emit_raw(
                    mf,
                    a::ccmn_imm(sf, 0, neg as u32, nzcv, run),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
                );
                return lc;
            }
        }
        let rb = if bits < 32 {
            if signed {
                self.val_sext(cr, cfg, mf, l.b, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, l.b, ty)
            }
        } else {
            self.val_reg(cr, cfg, mf, l.b)
        };
        self.emit_raw(
            mf,
            a::ccmp(sf, false, false, 0, 0, nzcv, run),
            m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
            m::NO_REG,
            ra,
            rb,
            m::NO_REG,
            fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
        );
        return lc;
    }

    // Emit FP comparison flags for `O_FCMP` `t`. Returns `(cc, extra_mode)` where:
    // `extra_mode == 0`: single condition `cc` is exact
    // `extra_mode == 1`: `ONE` (`MI || GT` = `NE && VC`, handled via `ccmp` or two-branch)
    // `extra_mode == 2`: `UEQ` (`EQ || VS`)
    fn emit_fcmp_flags(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) (u32, u8) {
        let ty = cr.vt(t.a);
        let d = ty == T_F64;
        let rn = self.val_reg(cr, cfg, mf, t.a);
        // Check zero RHS for `fcmp rn, #0.0`.
        let mut is_zero = false;
        if (t.b & (VPARAM | VFLAG)) == 0 {
            let bt = cr.b().insts[t.b as usize];
            if bt.op == O_FCONST {
                let bits = bt.b as u64 << 32 | bt.a as u64;
                is_zero = if d {
                    bits << 1 == 0
                } else {
                    (bits & 0x7FFFFFFF) == 0
                };
            }
        }
        if is_zero {
            self.emit_raw(
                mf,
                a::fcmp_zero(d, 0),
                m::RAW_RN | m::RAW_NO_WR,
                m::NO_REG,
                rn,
                m::NO_REG,
                m::NO_REG,
                m::AIF_FP | m::AIF_WFLAGS,
            );
        } else {
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw(
                mf,
                a::fcmp(d, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                rn,
                rm,
                m::NO_REG,
                m::AIF_FP | m::AIF_WFLAGS,
            );
        }
        if t.aux == C_ONE {
            return (a::NE, 1u8);
        }
        if t.aux == C_UEQ {
            return (a::EQ, 2u8);
        }
        return (a64_fcond(t.aux), 0u8);
    }

    const fn set_live_cmp(self: &mut Self, mf: &m::MirFn, cond_v: u32, cc: u32) {
        self.live_cmp = cond_v;
        self.live_cmp_cc = cc;
        self.live_cmp_at = mf.insts.len() as u32;
        self.live_cmp_mblk = self.cur_mblk;
    }

    const fn live_cmp_valid(self: &mut Self, mf: &m::MirFn, cond_v: Value) bool {
        if self.live_cmp == NONE || (cond_v & (VPARAM | VFLAG)) != 0 || self.live_cmp != cond_v || self.live_cmp_mblk != self.cur_mblk {
            return false;
        }
        let n = mf.insts.len() as u32;
        if self.live_cmp_at > n {
            self.live_cmp = NONE;
            return false;
        }
        for k in self.live_cmp_at..n {
            let ins = mf.insts[k as usize];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if Isel::is_flag_clobber(&ins) {
                self.live_cmp = NONE;
                return false;
            }
        }
        self.live_cmp_at = n;
        return true;
    }

    fn lower_icmp(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let dst = self.ensure_vreg(mf, i, T_I8);
        let cc = self.emit_icmp_flags(cr, cfg, mf, t);
        self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
        self.clean[i as usize] = true;
        self.set_live_cmp(mf, i, cc);
    }

    fn lower_fcmp(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let dst = self.ensure_vreg(mf, i, T_I8);
        let (cc, mode) = self.emit_fcmp_flags(cr, cfg, mf, t);
        if mode == 0 {
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.set_live_cmp(mf, i, cc);
        } else if mode == 1 {
            // `ONE` = `NE && VC` (ordered and not equal = `MI || GT`).
            let t0 = mf.new_vreg(false, 8);
            let t1 = mf.new_vreg(false, 8);
            self.emit_raw(mf, a::cset(false, 0, a::MI), m::RAW_RD, t0, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw(mf, a::cset(false, 0, a::GT), m::RAW_RD, t1, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, 0), dst, t0, t1, 0);
        } else {
            // `UEQ` = `EQ || VS`.
            let t0 = mf.new_vreg(false, 8);
            let t1 = mf.new_vreg(false, 8);
            self.emit_raw(mf, a::cset(false, 0, a::EQ), m::RAW_RD, t0, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw(mf, a::cset(false, 0, a::VS), m::RAW_RD, t1, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, 0), dst, t0, t1, 0);
        }
        self.clean[i as usize] = true;
    }

    // Emit condition flags for a boolean SSA value `cond_v` (reusing live NZCV or folding `O_ICMP`/`O_FCMP`/`conj`).
    fn emit_cond_flags(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, cond_v: Value) u32 {
        if self.live_cmp_valid(mf, cond_v) {
            return self.live_cmp_cc;
        }
        if (cond_v & (VPARAM | VFLAG)) == 0 {
            if cr.lv.conj[cond_v as usize] != 0 && (self.folded[cond_v as usize] || cr.lv.pfold[cond_v as usize]) {
                let cc = self.emit_conj_flags(cr, cfg, mf, cond_v);
                self.set_live_cmp(mf, cond_v, cc);
                return cc;
            }
            if self.folded[cond_v as usize] {
                if cr.lv.carry[cond_v as usize] == lv::CARRY_JOIN {
                    let (l, eq) = lv::join_link(cr.b(), cond_v);
                    let sub = cr.b().insts[l as usize].op == O_SUBO;
                    return if sub != eq {
                        a::LO
                    } else {
                        a::HS
                    };
                }
                let ct = cr.b().insts[cond_v as usize];
                if ct.op == O_ICMP {
                    let cc = self.emit_icmp_flags(cr, cfg, mf, ct);
                    self.set_live_cmp(mf, cond_v, cc);
                    return cc;
                }
                if ct.op == O_FCMP {
                    let (cc, mode) = self.emit_fcmp_flags(cr, cfg, mf, ct);
                    if mode == 0 {
                        self.set_live_cmp(mf, cond_v, cc);
                        return cc;
                    }
                }
            }
        }
        let r = self.val_reg(cr, cfg, mf, cond_v);
        if (cond_v & VFLAG) != 0 {
            self.emit_cmp_raw(
                mf,
                a::addsub_imm(false, 1, true, a::ZR, 0, 0, false),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
            return a::NE;
        }
        let cty = cr.vt(cond_v);
        let bits = type_bits(cty, 8);
        if bits == 64 {
            let fc = self.try_upgrade_set_flags(mf, r, true, C_NE);
            if fc != NONE {
                return fc;
            }
            self.emit_cmp_raw(
                mf,
                a::addsub_imm(true, 1, true, a::ZR, 0, 0, false),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                m::AIF_64,
            );
        } else if bits == 32 || self.clean[self.vx(cond_v) as usize] || cr.arrived_ext(cond_v, false) {
            let fc = self.try_upgrade_set_flags(mf, r, false, C_NE);
            if fc != NONE {
                return fc;
            }
            self.emit_cmp_raw(
                mf,
                a::addsub_imm(false, 1, true, a::ZR, 0, 0, false),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
        } else if bits == 16 {
            self.emit_cmp_raw(
                mf,
                a::logic_imm(false, 3, a::ZR, 0, a::logical_imm(0xFFFFu64, false)),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
        } else {
            let mask = if self.is_bool_val(cr, cond_v, 4) {
                1u64
            } else {
                0xFFu64
            };
            self.emit_cmp_raw(
                mf,
                a::logic_imm(false, 3, a::ZR, 0, a::logical_imm(mask, false)),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
        }
        return a::NE;
    }

    const fn same_sign_of(self: &Self, cr: &place::Core, y: Value, x: Value) bool {
        if (y & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let s = cr.b().insts[y as usize];
        if s.op != O_SELECT || s.c != x || (s.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let q = cr.b().insts[s.a as usize];
        let bits = type_bits(s.ty, 8);
        let mut kv: u64 = 0;
        let mut kq: u64 = 0;
        if q.op != O_ICMP || q.a != x || !cr.const_of(s.b, &mut kv) || !cr.const_of(q.b, &mut kq) {
            return false;
        }
        let kvs = sign_ext_imm(kv, bits);
        let kqs = sign_ext_imm(kq, bits);
        return kvs >= 0 && (q.aux == C_SGT && kqs >= -1 || q.aux == C_SGE && kqs >= 0);
    }

    const fn match_max_zero(self: &Self, cr: &place::Core, t: Inst) Value {
        let bits = type_bits(t.ty, 8);
        if !is_int(t.ty) || bits != 32 && bits != 64 || (t.a & (VPARAM | VFLAG)) != 0 || cr.lv.conj[t.a as usize] != 0 {
            return VNONE;
        }
        let c = cr.b().insts[t.a as usize];
        let mut z: u64 = 1;
        if c.op != O_ICMP || !cr.const_of(c.b, &mut z) || z != 0 || cr.vt(c.a) != t.ty {
            return VNONE;
        }
        let mut k: u64 = 1;
        let low = (c.aux == C_SLT || c.aux == C_SLE) && cr.const_of(t.b, &mut k) && k == 0;
        let high = (c.aux == C_SGT || c.aux == C_SGE) && cr.const_of(t.c, &mut k) && k == 0;
        let y = if low {
            t.c
        } else if high {
            t.b
        } else {
            return VNONE;
        };
        return if y == c.a || self.same_sign_of(cr, y, c.a) {
            y
        } else {
            VNONE
        };
    }

    fn lower_select(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ty = t.ty;
        if ty == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let (tlo, thi) = self.val_i128(cr, mf, t.b);
            let (flo, fhi) = self.val_i128(cr, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, cc), dlo, tlo, flo, m::AIF_64 | m::AIF_RFLAGS);
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, cc), dhi, thi, fhi, m::AIF_64 | m::AIF_RFLAGS);
            return;
        }
        if is_vec(ty) {
            self.lower_vec_select(cr, cfg, mf, i, t);
            return;
        }
        let dst = self.ensure_vreg(mf, i, ty);
        if is_float(ty) {
            let d = ty == T_F64;
            let rn = self.val_reg(cr, cfg, mf, t.b);
            let rm = self.val_reg(cr, cfg, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw2(mf, a::fcsel(d, 0, 0, 0, cc), dst, rn, rm, m::AIF_FP | m::AIF_RFLAGS);
            return;
        }
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        // `max(x, 0)` -> `bic rd, x, x, asr #(bits - 1)`, no comparison.
        let mz = self.match_max_zero(cr, t);
        if mz != VNONE {
            let rx = self.val_reg(cr, cfg, mf, mz);
            self.emit_raw2(mf, a::logic_reg(sf, 0, true, 0, 0, 0, 2, bits - 1), dst, rx, rx, fl64);
            return;
        }
        // FEAT_CSSC `smin`/`smax`/`umin`/`umax` and `abs`.
        if cfg.cpu.cssc && is_int(ty) && bits <= 64 && (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.conj[t.a as usize] == 0 {
            let c = cr.b().insts[t.a as usize];
            if c.op == O_ICMP && c.aux >= C_SLT && c.aux <= C_UGE && cr.vt(c.a) == ty {
                let direct = t.b == c.a && t.c == c.b;
                if direct || t.b == c.b && t.c == c.a {
                    let less = c.aux == C_SLT || c.aux == C_SLE || c.aux == C_ULT || c.aux == C_ULE;
                    let signed = c.aux >= C_SLT && c.aux <= C_SGE;
                    let opc = if less == direct {
                        2u32
                    } else {
                        0u32
                    } | if signed {
                        0u32
                    } else {
                        1u32
                    };
                    let rn = if bits < 32 {
                        if signed {
                            self.val_sext(cr, cfg, mf, c.a, ty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, c.a, ty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, c.a)
                    };
                    let mut k: u64 = 0;
                    let kv: i64 = if !cr.const_of(c.b, &mut k) {
                        256
                    } else if signed {
                        sign_ext_imm(k, bits)
                    } else {
                        (k & mask_of(bits)) as i64
                    };
                    if a::minmax_imm_fits(opc, kv) {
                        self.emit_raw1(mf, a::minmax_imm(sf, opc, 0, 0, kv), dst, rn, fl64);
                    } else {
                        let rm = if bits < 32 {
                            if signed {
                                self.val_sext(cr, cfg, mf, c.b, ty, false)
                            } else {
                                self.val_zext(cr, cfg, mf, c.b, ty)
                            }
                        } else {
                            self.val_reg(cr, cfg, mf, c.b)
                        };
                        self.emit_raw2(mf, a::dp2(sf, a::DP2_SMAX + opc, 0, 0, 0), dst, rn, rm, fl64);
                    }
                    if bits == 32 || bits < 32 && !signed {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
            let mut z: u64 = 1;
            if c.op == O_ICMP && cr.const_of(c.b, &mut z) && z == 0 && cr.vt(c.a) == ty && (c.aux == C_SLT || c.aux == C_SLE || c.aux == C_SGT || c.aux == C_SGE) {
                let below = c.aux == C_SLT || c.aux == C_SLE;
                let (neg, x) = if below {
                    (t.b, t.c)
                } else {
                    (t.c, t.b)
                };
                let (kind, base) = lv::cs_base(cr.b(), neg);
                if x == c.a && kind == lv::CS_NEG && base == x {
                    let rn = if bits < 32 {
                        self.val_sext(cr, cfg, mf, x, ty, false)
                    } else {
                        self.val_reg(cr, cfg, mf, x)
                    };
                    self.emit_raw1(mf, a::dp1(sf, a::DP1_ABS, 0, 0), dst, rn, fl64);
                    if bits == 32 {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
        }

        // Pre-check `csinc`/`csinv`/`csneg` BEFORE emitting condition flags so operand materialization cannot clobber NZCV.
        let b = cr.b();
        let fb = (t.b & (VPARAM | VFLAG)) == 0 && (cr.lv.pfold[t.b as usize] || lv::neg_sub(b, t.b, t.c));
        let fc = (t.c & (VPARAM | VFLAG)) == 0 && (cr.lv.pfold[t.c as usize] || lv::neg_sub(b, t.c, t.b));
        if fb || fc {
            let (side, x, inv_cc) = if fb {
                (t.b, t.c, true)
            } else {
                (t.c, t.b, false)
            };
            let (kind, base) = if lv::neg_sub(b, side, x) {
                (lv::CS_NEG, x)
            } else {
                lv::cs_base(b, side)
            };
            if kind != 0 {
                let mut kz: u64 = 1;
                let xz = cr.const_of(x, &mut kz) && (kz & mask_of(bits)) == 0;
                let rx = if xz {
                    m::NO_REG
                } else {
                    self.val_reg(cr, cfg, mf, x)
                };
                let rm = if base == x {
                    rx
                } else {
                    self.val_reg(cr, cfg, mf, base)
                };
                let cc0 = self.emit_cond_flags(cr, cfg, mf, t.a);
                let cond = if inv_cc {
                    a::invert(cc0)
                } else {
                    cc0
                };
                let (op, o2) = if kind == lv::CS_INC {
                    (0u32, 1u32)
                } else if kind == lv::CS_NOT {
                    (1u32, 0u32)
                } else {
                    (1u32, 1u32)
                };
                if xz && rm == m::NO_REG {
                    self.emit_raw(
                        mf,
                        a::csel(sf, op, o2, 0, a::ZR, a::ZR, cond),
                        m::RAW_RD,
                        dst,
                        m::NO_REG,
                        m::NO_REG,
                        m::NO_REG,
                        fl64 | m::AIF_RFLAGS,
                    );
                } else if xz {
                    self.emit_raw(
                        mf,
                        a::csel(sf, op, o2, 0, a::ZR, 0, cond),
                        m::RAW_RD | m::RAW_RM_AS_RN,
                        dst,
                        rm,
                        m::NO_REG,
                        m::NO_REG,
                        fl64 | m::AIF_RFLAGS,
                    );
                } else {
                    self.emit_raw2(mf, a::csel(sf, op, o2, 0, 0, 0, cond), dst, rx, rm, fl64 | m::AIF_RFLAGS);
                }
                return;
            }
        }
        // Check constant 0 / 1 / all-ones sides for `csinc`/`csinv`/`csel ... zr`.
        let msk = mask_of(bits);
        let mut kb: u64 = 0;
        let mut kc: u64 = 0;
        let hb = cr.const_of(t.b, &mut kb);
        let hc = cr.const_of(t.c, &mut kc);
        let bz = hb && (kb & msk) == 0;
        let cz = hc && (kc & msk) == 0;
        let b1 = hb && (kb & msk) == 1;
        let c1 = hc && (kc & msk) == 1;
        let bm1 = hb && (kb & msk) == msk && bits >= 32;
        let cm1 = hc && (kc & msk) == msk && bits >= 32;
        if (b1 || bm1) && !cz {
            let rx = self.val_reg(cr, cfg, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            let (op, o2) = if b1 {
                (0u32, 1u32)
            } else {
                (1u32, 0u32)
            };
            self.emit_raw(
                mf,
                a::csel(sf, op, o2, 0, 0, a::ZR, a::invert(cc)),
                m::RAW_RD | m::RAW_RN,
                dst,
                rx,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            return;
        }
        if (c1 || cm1) && !bz {
            let rx = self.val_reg(cr, cfg, mf, t.b);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            let (op, o2) = if c1 {
                (0u32, 1u32)
            } else {
                (1u32, 0u32)
            };
            self.emit_raw(
                mf,
                a::csel(sf, op, o2, 0, 0, a::ZR, cc),
                m::RAW_RD | m::RAW_RN,
                dst,
                rx,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            return;
        }
        if bz && cz {
            self.emit_movi(mf, dst, 0, sf, false);
            self.clean[i as usize] = true;
            return;
        }
        if bz {
            let rm = self.val_reg(cr, cfg, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::csel(sf, 0, 0, 0, a::ZR, 0, cc),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dst,
                rm,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            if bits == 32 || bits < 32 && self.clean[self.vx(t.c) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }
        if cz {
            let rn = self.val_reg(cr, cfg, mf, t.b);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::csel(sf, 0, 0, 0, 0, a::ZR, cc),
                m::RAW_RD | m::RAW_RN,
                dst,
                rn,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            if bits == 32 || bits < 32 && self.clean[self.vx(t.b) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }
        let rn = self.val_reg(cr, cfg, mf, t.b);
        let rm = self.val_reg(cr, cfg, mf, t.c);
        let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
        self.emit_raw2(mf, a::csel(sf, 0, 0, 0, 0, 0, cc), dst, rn, rm, fl64 | m::AIF_RFLAGS);
        if bits == 32 || bits < 32 && self.clean[self.vx(t.b) as usize] && self.clean[self.vx(t.c) as usize] {
            self.clean[i as usize] = true;
        }
    }

    // Build parallel copies for LIR edge `ed` (`b.edge_target(ed)`, `b.edge_nargs(ed)`, `b.edge_arg(ed, k)`).
    fn build_edge_copies(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        ed: u32,
        out: &mut Vector<m::MInst>,
    ) {
        let b = cr.b();
        let np = b.edge_nargs(ed);
        if np == 0 {
            return;
        }
        let to_lir_blk = b.edge_target(ed);
        let tbk = b.blocks[to_lir_blk as usize];
        // Collect scalar/vreg copies (dst, src, fp, sz) and handle wide-vector slot copies directly.
        let mut dsts = Vector::<u32>::new();
        let mut srcs = Vector::<u32>::new();
        let mut fps = Vector::<bool>::new();
        let mut szs = Vector::<u8>::new();
        let mut z_dsts = Vector::<u32>::new();
        let mut z_szs = Vector::<u8>::new();
        let mut imm_dsts = Vector::<u32>::new();
        let mut imm_vals = Vector::<u64>::new();
        let mut imm_szs = Vector::<u8>::new();

        for k in 0..np {
            let px = self.ni + tbk.param_start + k;
            let ty = b.params[(tbk.param_start + k) as usize];
            let av = b.edge_arg(ed, k);
            if is_mem_ty(ty) {
                let doff = self.ensure_slot(cr, px, ty);
                let ax = self.vx(av);
                let soff = self.vslot[ax as usize];
                if doff != soff {
                    let mut ins = m::minit(m::AI_MEM_COPY_SLOTS, 8);
                    ins.base = m::MEM_SP_SLOT;
                    ins.src0 = m::MEM_SP_SLOT;
                    ins.disp = type_bytes(ty, 8) as i32;
                    let packed = (doff as u32) as u64 | (soff as u32) as u64 << 32;
                    ins.imm_idx = mf.add_imm(packed as i64);
                    ins.line_idx = self.cur_line;
                    out.push(ins);
                }
                continue;
            }
            if ty == T_I128 {
                let (dlo, dhi) = self.ensure_i128(mf, px);
                let (slo, shi) = self.val_i128_into(cr, mf, av, out);
                if dlo != slo {
                    dsts.push(dlo);
                    srcs.push(slo);
                    fps.push(false);
                    szs.push(8);
                }
                if dhi != shi {
                    dsts.push(dhi);
                    srcs.push(shi);
                    fps.push(false);
                    szs.push(8);
                }
                continue;
            }
            let dv = self.ensure_vreg(mf, px, ty);
            if is_vec(ty) && in_vreg(ty) && (av & (VPARAM | VFLAG)) == 0 && b.insts[av as usize].op == O_WCONST {
                let (w0, w1) = self.wconst_words(b, b.insts[av as usize]);
                if w0 == 0 && w1 == 0 {
                    z_dsts.push(dv);
                    z_szs.push(type_bytes(ty, 8) as u8);
                    continue;
                }
            }
            if !is_fp_ty(ty) && ty != T_I128 && (av & (VPARAM | VFLAG)) == 0 && b.insts[av as usize].op == O_ICONST {
                let mut kv: u64 = 0;
                if cr.const_of(av, &mut kv) {
                    let bts = type_bits(ty, 8);
                    let m = kv & mask_of(bts);
                    if self.folded[av as usize] || imm_fits_1inst(m, bts == 64) {
                        imm_dsts.push(dv);
                        imm_vals.push(m);
                        imm_szs.push(
                            if bts == 64 {
                                8u8
                            } else {
                                4u8
                            },
                        );
                        continue;
                    }
                }
            }
            let sv = self.val_reg_into(cr, cfg, mf, av, out);
            if dv != sv {
                let fp = is_fp_ty(ty);
                let sz: u8 = if in_vreg(ty) {
                    type_bytes(ty, 8) as u8
                } else if fp {
                    type_bytes(ty, 8) as u8
                } else if type_bytes(ty, 8) == 8 {
                    8u8
                } else {
                    4u8
                };
                dsts.push(dv);
                srcs.push(sv);
                fps.push(fp);
                szs.push(sz);
            }
        }

        // Cycle-safe parallel copy sequentialization.
        let nc = dsts.len();
        if nc != 0 {
            let mut done = Vector::<bool>::new();
            done.resize_default(nc);
            let mut rem = nc;
            while rem > 0 {
                let mut progressed = false;
                for k in 0..nc {
                    if done[k] {
                        continue;
                    }
                    let d = dsts[k];
                    let mut blocked = false;
                    for j in 0..nc {
                        if !done[j] && j != k && srcs[j] == d {
                            blocked = true;
                            break;
                        }
                    }
                    if !blocked {
                        let mut cp = m::minit(m::AI_COPY, szs[k]);
                        cp.dst = d;
                        cp.src0 = srcs[k];
                        if fps[k] {
                            cp.fl |= m::AIF_FP;
                        }
                        cp.line_idx = self.cur_line;
                        out.push(cp);
                        done[k] = true;
                        rem -= 1;
                        progressed = true;
                    }
                }
                if !progressed {
                    for k in 0..nc {
                        if !done[k] {
                            let tmp = mf.new_vreg(
                                fps[k],
                                if szs[k] == 16 {
                                    16u8
                                } else {
                                    8u8
                                },
                            );
                            let orig = srcs[k];
                            let mut cp = m::minit(m::AI_COPY, szs[k]);
                            cp.dst = tmp;
                            cp.src0 = orig;
                            if fps[k] {
                                cp.fl |= m::AIF_FP;
                            }
                            cp.line_idx = self.cur_line;
                            out.push(cp);
                            for j in 0..nc {
                                if !done[j] && srcs[j] == orig {
                                    srcs[j] = tmp;
                                }
                            }
                            break;
                        }
                    }
                }
            }
        }
        // Rematerialize zero vector edge arguments directly into their destination vregs (`movi.16b #0`).
        for k in 0..z_dsts.len() {
            let mut ins = m::minit(m::AI_FMOVI, z_szs[k]);
            ins.dst = z_dsts[k];
            ins.fl = m::AIF_FP;
            let idx = mf.add_imm(0);
            if z_szs[k] == 16 {
                let _ = mf.add_imm(0);
            }
            ins.imm_idx = idx;
            ins.line_idx = self.cur_line;
            out.push(ins);
        }
        // Rematerialize folded integer constant edge arguments directly into their destination vregs (`mov #imm`).
        for k in 0..imm_dsts.len() {
            let mut ins = m::minit(m::AI_MOVI, imm_szs[k]);
            ins.dst = imm_dsts[k];
            if imm_szs[k] == 8 {
                ins.fl = m::AIF_64;
            }
            ins.imm_idx = mf.add_imm(imm_vals[k] as i64);
            ins.line_idx = self.cur_line;
            out.push(ins);
        }
    }

    // Helper: like `val_reg` but appends any on-demand materialization into `out` (for edge blocks).
    fn val_reg_into(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        out: &mut Vector<m::MInst>,
    ) u32 {
        let start = mf.insts.len();
        let r = self.val_reg_impl(cr, cfg, mf, v, false);
        while mf.insts.len() > start {
            let ins = mf.insts[start];
            // Move newly appended materialization instructions into `out` (in order).
            out.push(ins);
            let _ = mf.insts.remove(start);
        }
        return r;
    }

    fn val_i128_into(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, v: Value, out: &mut Vector<m::MInst>) (
        u32,
        u32
    ) {
        let start = mf.insts.len();
        let (lo, hi) = self.val_i128(cr, mf, v);
        while mf.insts.len() > start {
            out.push(mf.insts[start]);
            let _ = mf.insts.remove(start);
        }
        return (lo, hi);
    }

    fn lower_jmp(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let ed = t.a;
        let to_lir = cr.b().edge_target(ed);
        let to_mir = self.blk_to_mir[to_lir as usize];
        let mut copies = Vector::<m::MInst>::new();
        self.build_edge_copies(cr, cfg, mf, ed, &mut copies);
        for k in 0..copies.len() {
            mf.insts.push(copies[k]);
        }
        let mut j = m::minit(m::AI_JMP, 8);
        j.disp = to_mir as i32;
        self.push_ins(mf, j);
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = to_mir;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
    }

    // Allocate a critical-edge split block holding `copies` and jumping to `to_mir`, deduplicating identical stubs.
    fn alloc_edge_blk(self: &mut Self, mf: &m::MirFn, from_mblk: u32, to_mir: u32, mut copies: Vector<m::MInst>) u32 {
        let fbk = mf.blocks[from_mblk as usize];
        let tfl: u16 = if to_mir as usize < mf.blocks.len() {
            mf.blocks[to_mir as usize].flags
        } else {
            0u16
        };
        let fl = fbk.flags | tfl & m::MBF_AFTER;
        // Share an existing edge stub when target, shrink-wrap region, and pure constant/copy moves match identically
        // (e.g. two branches zero-initializing the same block parameter before jumping to the same target).
        if copies.len() == 2 && copies[0].op == m::AI_MOVI && copies[1].op == m::AI_COPY && (copies[1].fl & m::AIF_FP) == 0 && copies[1].src0 == copies[0].dst {
            // Normalize `AI_MOVI tmp, #k; AI_COPY dst, tmp` into a single `AI_MOVI dst, #k` so identical stubs match.
            let mut m0 = copies[0];
            m0.dst = copies[1].dst;
            m0.sz = copies[1].sz;
            copies[0] = m0;
            let _ = copies.remove(1);
        }
        let mut jp = m::minit(m::AI_JMP, 8);
        jp.disp = to_mir as i32;
        jp.line_idx = self.cur_line;
        copies.push(jp);
        for ei in 0..self.edge_blks.len() {
            let eb = &self.edge_blks[ei];
            if eb.succ0 != to_mir || eb.flags != fl || eb.insts.len() != copies.len() {
                continue;
            }
            let mut same = true;
            for k in 0..copies.len() {
                let a_i = eb.insts[k];
                let b_i = copies[k];
                if a_i.op != b_i.op || a_i.sub != b_i.sub || a_i.sz != b_i.sz || a_i.dst != b_i.dst || a_i.dst2 != b_i.dst2 || a_i.src0 != b_i.src0 || a_i.src1 != b_i.src1 || a_i.src2 != b_i.src2 || a_i.base != b_i.base || a_i.idx != b_i.idx || a_i.disp != b_i.disp || (a_i.fl & ~m::AIF_REMAT) != (b_i.fl & ~m::AIF_REMAT) {
                    same = false;
                    break;
                }
                if a_i.op == m::AI_MOVI || a_i.op == m::AI_MEM_COPY_SLOTS {
                    if a_i.imm_idx != b_i.imm_idx && (a_i.imm_idx == m::NO_REG || b_i.imm_idx == m::NO_REG || mf.imm_pool[a_i.imm_idx as usize] != mf.imm_pool[b_i.imm_idx as usize]) {
                        same = false;
                        break;
                    }
                } else if a_i.op == m::AI_FMOVI {
                    if a_i.imm_idx != b_i.imm_idx && (a_i.imm_idx == m::NO_REG || b_i.imm_idx == m::NO_REG || mf.imm_pool[a_i.imm_idx as usize] != mf.imm_pool[b_i.imm_idx as usize] || a_i.sz == 16 && mf.imm_pool[a_i.imm_idx as usize + 1] != mf.imm_pool[b_i.imm_idx as usize + 1]) {
                        same = false;
                        break;
                    }
                } else if a_i.imm_idx != b_i.imm_idx {
                    same = false;
                    break;
                }
            }
            if same {
                return mf.blocks.len() as u32 + ei as u32;
            }
        }
        let eb_id = mf.blocks.len() as u32 + self.edge_blks.len() as u32;
        self.edge_blks.push(
            EdgeBlock {
                succ0: to_mir,
                succ1: m::NONE_BLK,
                freq: if fbk.freq > 1 {
                    fbk.freq / 2
                } else {
                    1u32
                },
                loop_depth: fbk.loop_depth,
                flags: fl,
                insts: copies,
            },
        );
        return eb_id;
    }

    const fn is_pure_edge_copy(ins: m::MInst) bool {
        return (ins.op == m::AI_COPY || ins.op == m::AI_MOVI || ins.op == m::AI_FMOVI) && ins.dst != m::NO_REG && m::is_vreg(
            ins.dst,
        );
    }

    const fn same_pure_copy(mf: &m::MirFn, a: m::MInst, b: m::MInst) bool {
        if !Isel::is_pure_edge_copy(a) || a.op != b.op || a.sub != b.sub || a.sz != b.sz || a.dst != b.dst || a.src0 != b.src0 || (a.fl & ~m::AIF_REMAT) != (b.fl & ~m::AIF_REMAT) {
            return false;
        }
        if a.op == m::AI_MOVI {
            return a.imm_idx == b.imm_idx || a.imm_idx != m::NO_REG && b.imm_idx != m::NO_REG && mf.imm_pool[a.imm_idx as usize] == mf.imm_pool[b.imm_idx as usize];
        }
        if a.op == m::AI_FMOVI {
            return a.imm_idx == b.imm_idx || a.imm_idx != m::NO_REG && b.imm_idx != m::NO_REG && mf.imm_pool[a.imm_idx as usize] == mf.imm_pool[b.imm_idx as usize] && (a.sz != 16 || mf.imm_pool[a.imm_idx as usize + 1] == mf.imm_pool[b.imm_idx as usize + 1]);
        }
        return true;
    }

    const fn copy_touches_reg(ins: m::MInst, reg: u32) bool {
        return ins.dst == reg || ins.dst2 == reg || ins.src0 == reg || ins.src1 == reg || ins.src2 == reg || ins.base == reg || ins.idx == reg;
    }

    const fn can_hoist_edge(
        self: &Self,
        cr: &place::Core,
        mf: &m::MirFn,
        tgt: u32,
        other_tgt: u32,
        copies: &Vector<m::MInst>,
        other: &Vector<m::MInst>,
    ) bool {
        if mf.blocks[self.cur_mblk as usize].loop_depth != 0 || copies.len() == 0 || copies.len() > 2 || tgt == other_tgt || tgt <= self.cur_mblk || tgt as usize >= mf.blocks.len() || mf.blocks[tgt as usize].loop_depth != 0 || (mf.blocks[tgt as usize].flags & m::MBF_AFTER) != (mf.blocks[self.cur_mblk as usize].flags & m::MBF_AFTER) {
            return false;
        }
        let orig_lir = mf.blocks[tgt as usize].lir_blk;
        if orig_lir == NONE || orig_lir as usize >= cr.lv.rare.len() || cr.lv.rare[orig_lir as usize] {
            return false;
        }
        for k in 0..copies.len() {
            let tc = copies[k];
            if !Isel::is_pure_edge_copy(tc) {
                return false;
            }
            for j in 0..other.len() {
                if Isel::copy_touches_reg(other[j], tc.dst) {
                    return false;
                }
            }
        }
        return true;
    }

    fn lower_br(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let t_ed = t.b;
        let f_ed = t.c;
        let t_lir = b.edge_target(t_ed);
        let f_lir = b.edge_target(f_ed);
        let mut t_copies = Vector::<m::MInst>::new();
        let mut f_copies = Vector::<m::MInst>::new();
        self.build_edge_copies(cr, cfg, mf, t_ed, &mut t_copies);
        self.build_edge_copies(cr, cfg, mf, f_ed, &mut f_copies);

        let mut t_tgt = self.blk_to_mir[t_lir as usize];
        let mut f_tgt = self.blk_to_mir[f_lir as usize];
        let next_mblk = self.cur_mblk + 1;

        // If the false target is the fallthrough block, keep it as fallthrough.
        // If true target is the fallthrough block (and false isn't), invert the branch so true becomes
        // the fallthrough (`emit` inlines any single-pred edge block right before fallthrough with zero `b` jumps).
        let mut invert = false;
        if t_tgt == next_mblk && f_tgt != next_mblk && (f_copies.len() == 0 || t_copies.len() > 0) {
            invert = true;
            let tmp_t = t_tgt;
            t_tgt = f_tgt;
            f_tgt = tmp_t;
            let tmp_c = t_copies;
            t_copies = f_copies;
            f_copies = tmp_c;
        }
        // Factor identical pure copies common to both branch edges above the branch when their destination
        // is not referenced by any other copy on either edge.
        if t_copies.len() > 0 && f_copies.len() > 0 {
            let mut ti: usize = 0;
            while ti < t_copies.len() {
                let tc = t_copies[ti];
                if !Isel::is_pure_edge_copy(tc) {
                    ti += 1;
                    continue;
                }
                let mut fi: usize = f_copies.len();
                for j in 0..f_copies.len() {
                    if Isel::same_pure_copy(mf, tc, f_copies[j]) {
                        fi = j;
                        break;
                    }
                }
                if fi >= f_copies.len() {
                    ti += 1;
                    continue;
                }
                let mut safe = true;
                for j in 0..t_copies.len() {
                    if j != ti && Isel::copy_touches_reg(t_copies[j], tc.dst) {
                        safe = false;
                        break;
                    }
                }
                if safe {
                    for j in 0..f_copies.len() {
                        if j != fi && Isel::copy_touches_reg(f_copies[j], tc.dst) {
                            safe = false;
                            break;
                        }
                    }
                }
                if safe {
                    mf.insts.push(tc);
                    let _ = t_copies.remove(ti);
                    let _ = f_copies.remove(fi);
                } else {
                    ti += 1;
                }
            }
        }
        // Collapse `AI_MOVI tmp, #k; AI_COPY dst, tmp` pairs before checking the hoist cap.
        if t_copies.len() == 2 && t_copies[0].op == m::AI_MOVI && t_copies[1].op == m::AI_COPY && (t_copies[1].fl & m::AIF_FP) == 0 && t_copies[1].src0 == t_copies[0].dst {
            let mut m0 = t_copies[0];
            m0.dst = t_copies[1].dst;
            m0.sz = t_copies[1].sz;
            t_copies[0] = m0;
            let _ = t_copies.remove(1);
        }
        // When a non-fallthrough edge has <= 2 pure moves to a strictly-forward non-rare, non-loop
        // target in the same shrink-wrap region whose destinations do not collide with the other
        // edge's copies, hoist those moves before the branch to eliminate an out-of-line stub and
        // its unconditional jump (`T` cannot dominate `F`, so `T`'s params are dead along `F`).
        if self.can_hoist_edge(cr, mf, t_tgt, f_tgt, &t_copies, &f_copies) {
            for k in 0..t_copies.len() {
                mf.insts.push(t_copies[k]);
            }
            t_copies.truncate(0);
        }
        if f_tgt != next_mblk && self.can_hoist_edge(cr, mf, f_tgt, t_tgt, &f_copies, &t_copies) {
            for k in 0..f_copies.len() {
                mf.insts.push(f_copies[k]);
            }
            f_copies.truncate(0);
        }
        // Any remaining non-empty copies on either edge go in a split edge block so every MIR block
        // remains strictly single-exit (no instructions between conditional branch and jump).
        if t_copies.len() != 0 {
            t_tgt = self.alloc_edge_blk(mf, self.cur_mblk, t_tgt, t_copies);
        }
        if f_copies.len() != 0 {
            f_tgt = self.alloc_edge_blk(mf, self.cur_mblk, f_tgt, f_copies);
        }

        // Check `cbz`/`cbnz`/`tbz`/`tbnz` patterns on `t.a`.
        let mut emitted = false;
        if (t.a & (VPARAM | VFLAG)) == 0 && self.folded[t.a as usize] {
            let ct = b.insts[t.a as usize];
            if ct.op == O_ICMP && (ct.aux == C_EQ || ct.aux == C_NE) {
                let cty = cr.vt(ct.a);
                let mut kv: u64 = 0;
                if cty != T_I128 && cr.const_of(ct.b, &mut kv) && (kv & mask_of(type_bits(cty, 8))) == 0 {
                    let is_eq = ct.aux == C_EQ != invert;
                    // Check `(x & (1 << bit)) ==/!= 0` -> `tbz` / `tbnz`.
                    if (ct.a & (VPARAM | VFLAG)) == 0 {
                        let at = b.insts[ct.a as usize];
                        let mut km: u64 = 0;
                        if at.op == O_AND && at.ty == cty && cr.const_of(at.b, &mut km) {
                            let mask = km & mask_of(type_bits(cty, 8));
                            if mask != 0 && (mask & mask - 1) == 0 {
                                let bit_i = mask.trailing_zeros() as u8;
                                let r = self.val_reg(cr, cfg, mf, at.a);
                                let mut br = m::minit(m::AI_TBZ, 8);
                                br.src0 = r;
                                br.sub = bit_i;
                                br.imm_idx = if is_eq {
                                    0u32
                                } else {
                                    1u32
                                };
                                br.disp = t_tgt as i32;
                                self.push_ins(mf, br);
                                emitted = true;
                            }
                        }
                    }
                    if !emitted && !((ct.a & (VPARAM | VFLAG)) == 0 && cr.lv.carry[ct.a as usize] == lv::CARRY_JOIN && self.folded[ct.a as usize]) && !((ct.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[ct.a as usize] && b.insts[ct.a as usize].op == O_VOP) && (type_bits(
                        cty,
                        8,
                    ) >= 32 || self.clean[self.vx(ct.a) as usize] || cr.is_clean_z(ct.a, false) || cr.arrived_ext(
                        ct.a,
                        false,
                    )) {
                        let r = self.val_reg(cr, cfg, mf, ct.a);
                        let sf = type_bits(cty, 8) == 64;
                        let mut br = m::minit(
                            m::AI_CBZ,
                            if sf {
                                8u8
                            } else {
                                4u8
                            },
                        );
                        br.src0 = r;
                        br.sub = if is_eq {
                            0u8
                        } else {
                            1u8
                        };
                        br.disp = t_tgt as i32;
                        if sf {
                            br.fl |= m::AIF_64;
                        }
                        self.push_ins(mf, br);
                        emitted = true;
                    }
                }
            } else if ct.op == O_ICMP && (ct.aux == C_SLT || ct.aux == C_SGE) {
                let cty = cr.vt(ct.a);
                let cb = type_bits(cty, 8);
                let mut kv: u64 = 0;
                if (cb == 32 || cb == 64) && cr.const_of(ct.b, &mut kv) && (kv & mask_of(cb)) == 0 {
                    let is_ge = ct.aux == C_SGE != invert;
                    let r = self.val_reg(cr, cfg, mf, ct.a);
                    let mut br = m::minit(m::AI_TBZ, 8);
                    br.src0 = r;
                    br.sub = (cb - 1) as u8;
                    br.imm_idx = if is_ge {
                        0u32
                    } else {
                        1u32
                    };
                    br.disp = t_tgt as i32;
                    self.push_ins(mf, br);
                    emitted = true;
                }
            }
        }
        if !emitted {
            let live_ok = self.live_cmp_valid(mf, t.a);
            let is_folded_cmp = (t.a & (VPARAM | VFLAG)) == 0 && (live_ok || self.folded[t.a as usize] || cr.lv.conj[t.a as usize] != 0) && (b.insts[t.a as usize].op == O_ICMP || b.insts[t.a as usize].op == O_FCMP || cr.lv.conj[t.a as usize] != 0 || cr.lv.carry[t.a as usize] == lv::CARRY_JOIN);
            if !is_folded_cmp {
                let cbits = if (t.a & VFLAG) != 0 {
                    8u32
                } else {
                    type_bits(cr.vt(t.a), 8)
                };
                let is_call_bool = cbits == 8 && (t.a & (VPARAM | VFLAG)) == 0 && (b.insts[t.a as usize].op == O_CALL || b.insts[t.a as usize].op == O_CALLIND) && (b.pool[b.insts[t.a as usize].b as usize + 2] & SIG_BOOL) != 0;
                if is_call_bool {
                    let r = self.val_reg(cr, cfg, mf, t.a);
                    let mut br = m::minit(m::AI_TBZ, 8);
                    br.src0 = r;
                    br.sub = 0;
                    br.imm_idx = if invert {
                        0u32
                    } else {
                        1u32
                    };
                    br.disp = t_tgt as i32;
                    self.push_ins(mf, br);
                    emitted = true;
                } else if cbits == 64 || cbits == 32 || (t.a & VFLAG) != 0 || self.clean[self.vx(t.a) as usize] || cr.is_clean_z(
                    t.a,
                    false,
                ) || cr.arrived_ext(t.a, false) {
                    let r = self.val_reg(cr, cfg, mf, t.a);
                    let sf = cbits == 64;
                    let mut br = m::minit(
                        m::AI_CBZ,
                        if sf {
                            8u8
                        } else {
                            4u8
                        },
                    );
                    br.src0 = r;
                    br.sub = if invert {
                        0u8
                    } else {
                        1u8
                    };
                    br.disp = t_tgt as i32;
                    if sf {
                        br.fl |= m::AIF_64;
                    }
                    self.push_ins(mf, br);
                    emitted = true;
                } else if cbits == 8 && self.is_bool_val(cr, t.a, 4) {
                    let r = self.val_reg(cr, cfg, mf, t.a);
                    let mut br = m::minit(m::AI_TBZ, 8);
                    br.src0 = r;
                    br.sub = 0;
                    br.imm_idx = if invert {
                        0u32
                    } else {
                        1u32
                    };
                    br.disp = t_tgt as i32;
                    self.push_ins(mf, br);
                    emitted = true;
                }
            }
        }
        if !emitted {
            let mut cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            if invert {
                cc = a::invert(cc);
            }
            let mut br = m::minit(m::AI_BCC, 8);
            br.sub = cc as u8;
            br.disp = t_tgt as i32;
            br.fl = m::AIF_RFLAGS;
            self.push_ins(mf, br);
        }
        let mut jmp = m::minit(m::AI_JMP, 8);
        jmp.disp = f_tgt as i32;
        self.push_ins(mf, jmp);
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = t_tgt;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = f_tgt;
    }

    fn lower_switch(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let n = t.aux as u32;
        let def_ed = b.switch_edge(t, n);
        let mut def_mir = self.blk_to_mir[b.edge_target(def_ed) as usize];
        let mut def_copies = Vector::<m::MInst>::new();
        self.build_edge_copies(cr, cfg, mf, def_ed, &mut def_copies);
        if n == 0 {
            for k in 0..def_copies.len() {
                mf.insts.push(def_copies[k]);
            }
            let mut j = m::minit(m::AI_JMP, 8);
            j.disp = def_mir as i32;
            self.push_ins(mf, j);
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = def_mir;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return;
        }
        if def_copies.len() != 0 {
            def_mir = self.alloc_edge_blk(mf, self.cur_mblk, def_mir, def_copies);
        }
        let ty = cr.vt(t.a);
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let val = if bits < 32 {
            self.val_zext(cr, cfg, mf, t.a, ty)
        } else {
            self.val_reg(cr, cfg, mf, t.a)
        };
        // Fast path 1: constant-column lookup table (`sws::switch_lookup`).
        let mut lk = sws::Lookup::new();
        if sws::switch_lookup(b, t, bits, cr.ptr, false, &mut lk) {
            let to_lir = b.edge_target(b.switch_edge(t, 0));
            let tb = b.blocks[to_lir as usize];
            let ni = b.insts.len() as u32;
            let mut lk_ok = true;
            for q in 0..tb.param_len as u32 {
                let pty = cr.xty(ni + tb.param_start + q);
                if pty == T_I128 || is_mem_ty(pty) {
                    lk_ok = false;
                    break;
                }
            }
            if lk_ok {
                let to_mir = self.blk_to_mir[to_lir as usize];
                let direct = lk.min == 0 && tb.param_len == 1;
                let ix = if direct {
                    val
                } else if lk.min == 0 {
                    val
                } else {
                    let mut d = mf.new_vreg(false, 8);
                    let (ok, imm12, sh) = addsub_imm_enc(lk.min);
                    if ok {
                        self.emit_raw1(mf, a::addsub_imm(sf, 1, false, 0, 0, imm12, sh), d, val, fl64);
                    } else {
                        let mr = mf.new_vreg(false, 8);
                        self.emit_movi(mf, mr, lk.min, sf, false);
                        self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), d, val, mr, fl64);
                    }
                    if bits < 32 && lk.min + lk.span as u64 > 1u64 << bits as u64 {
                        let w = mf.new_vreg(false, 8);
                        self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, bits - 1), w, d, 0);
                        d = w;
                    }
                    d
                };
                let ext_sub: u8 = if bits == 64 || !direct && lk.min != 0 {
                    1u8 // IX_LSLS (UXTX scaled)
                } else {
                    3u8 // IX_UXTWS (UXTW scaled)
                };
                let need_bound = !sws::default_unreachable(b, t);
                let need_holes = lk.holes != 0;
                // Build the load+jump continuation block if guarded by a conditional branch.
                let k_sym = gc::table_sym(cr, &lk);
                let mut load_insts = Vector::<m::MInst>::new();
                let mut sym_i = m::minit(m::AI_SYMADDR, 8);
                sym_i.sub = m::SYM_DIRECT;
                sym_i.dst = a::IP0;
                sym_i.disp = mf.add_sym(NONE, k_sym, 0) as i32;
                sym_i.line_idx = self.cur_line;
                load_insts.push(sym_i);
                let mut cur_off: u32 = 0;
                for q in 0..tb.param_len as u32 {
                    let px = ni + tb.param_start + q;
                    let pty = cr.xty(px);
                    let off = lk.off[q as usize];
                    if off != cur_off {
                        let mut ao = m::minit(m::AI_ADROFF, 8);
                        ao.dst = a::IP0;
                        ao.base = a::IP0;
                        ao.disp = (off - cur_off) as i32;
                        ao.line_idx = self.cur_line;
                        load_insts.push(ao);
                        cur_off = off;
                    }
                    let dst_v = self.ensure_vreg(mf, px, pty);
                    let pbytes = type_bytes(pty, 8) as u8;
                    let mut ld = m::minit(m::AI_LOAD_IX, pbytes);
                    ld.dst = dst_v;
                    ld.base = a::IP0;
                    ld.idx = ix;
                    ld.sub = ext_sub;
                    if is_fp_ty(pty) {
                        ld.fl |= m::AIF_FP;
                    }
                    ld.line_idx = self.cur_line;
                    load_insts.push(ld);
                }
                if !need_bound && !need_holes {
                    for k in 0..load_insts.len() {
                        mf.insts.push(load_insts[k]);
                    }
                    let mut j = m::minit(m::AI_JMP, 8);
                    j.disp = to_mir as i32;
                    self.push_ins(mf, j);
                    mf.blocks.index_mut(self.cur_mblk as usize).succ0 = to_mir;
                    mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
                    return;
                }
                let load_blk = self.alloc_edge_blk(mf, self.cur_mblk, to_mir, load_insts);
                let mut next_after_bound = load_blk;
                if need_holes {
                    let mut h_insts = Vector::<m::MInst>::new();
                    let mut mv = m::minit(m::AI_MOVI, 8);
                    mv.dst = a::IP0;
                    mv.imm_idx = mf.add_imm(lk.holes as i64);
                    mv.fl = m::AIF_64;
                    mv.line_idx = self.cur_line;
                    h_insts.push(mv);
                    let mut ls = m::minit(m::AI_RAW, 8);
                    ls.sub = m::RAW_RD | m::RAW_RN | m::RAW_RM;
                    ls.imm_idx = a::dp2(true, a::DP2_LSRV, 0, 0, 0);
                    ls.dst = a::IP0;
                    ls.src0 = a::IP0;
                    ls.src1 = ix;
                    ls.fl = m::AIF_64;
                    ls.line_idx = self.cur_line;
                    h_insts.push(ls);
                    let mut tbz = m::minit(m::AI_TBZ, 8);
                    tbz.src0 = a::IP0;
                    tbz.sub = 0;
                    tbz.imm_idx = 1u32;
                    tbz.disp = def_mir as i32;
                    tbz.line_idx = self.cur_line;
                    h_insts.push(tbz);
                    let mut hj = m::minit(m::AI_JMP, 8);
                    hj.disp = load_blk as i32;
                    hj.line_idx = self.cur_line;
                    h_insts.push(hj);
                    if !need_bound {
                        for k in 0..h_insts.len() {
                            mf.insts.push(h_insts[k]);
                        }
                        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = def_mir;
                        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = load_blk;
                        return;
                    }
                    let hb_id = mf.blocks.len() as u32 + self.edge_blks.len() as u32;
                    let fbk = mf.blocks[self.cur_mblk as usize];
                    self.edge_blks.push(
                        EdgeBlock {
                            succ0: def_mir,
                            succ1: load_blk,
                            freq: fbk.freq,
                            loop_depth: fbk.loop_depth,
                            flags: fbk.flags,
                            insts: h_insts,
                        },
                    );
                    next_after_bound = hb_id;
                }
                let (ok, imm12, sh) = addsub_imm_enc(lk.span - 1);
                if ok {
                    let mut c = m::minit(m::AI_RAW, 8);
                    c.sub = m::RAW_RN | m::RAW_NO_WR;
                    c.imm_idx = a::addsub_imm(sf, 1, true, a::ZR, 0, imm12, sh);
                    c.src0 = ix;
                    c.fl = fl64 | m::AIF_WFLAGS;
                    self.push_ins(mf, c);
                } else {
                    let kr = mf.new_vreg(false, 8);
                    self.emit_movi(mf, kr, lk.span - 1, sf, false);
                    let mut c = m::minit(m::AI_RAW, 8);
                    c.sub = m::RAW_RN | m::RAW_RM | m::RAW_NO_WR;
                    c.imm_idx = a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0);
                    c.src0 = ix;
                    c.src1 = kr;
                    c.fl = fl64 | m::AIF_WFLAGS;
                    self.push_ins(mf, c);
                }
                let mut br = m::minit(m::AI_BCC, 8);
                br.sub = a::HI as u8;
                br.disp = def_mir as i32;
                br.fl = m::AIF_RFLAGS;
                self.push_ins(mf, br);
                let mut j = m::minit(m::AI_JMP, 8);
                j.disp = next_after_bound as i32;
                self.push_ins(mf, j);
                mf.blocks.index_mut(self.cur_mblk as usize).succ0 = def_mir;
                mf.blocks.index_mut(self.cur_mblk as usize).succ1 = next_after_bound;
                return;
            }
        }
        // Fast path 2: dense jump table via `gc::jump_table_plan` (skips bound test when `cover != 0`).
        let mut jt_es = Vector::<u32>::new();
        let (jt_ok, jt_min, jt_span, jt_cover) = gc::jump_table_plan(b, t, bits, &mut jt_es);
        if jt_ok {
            let ix = if jt_min == 0 {
                val
            } else {
                let mut d = mf.new_vreg(false, 8);
                let (ok, imm12, sh) = addsub_imm_enc(jt_min);
                if ok {
                    self.emit_raw1(mf, a::addsub_imm(sf, 1, false, 0, 0, imm12, sh), d, val, fl64);
                } else {
                    let mr = mf.new_vreg(false, 8);
                    self.emit_movi(mf, mr, jt_min, sf, false);
                    self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), d, val, mr, fl64);
                }
                if bits < 32 && jt_min + jt_span as u64 > 1u64 << bits as u64 {
                    let w = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, bits - 1), w, d, 0);
                    d = w;
                }
                d
            };
            // Deduplicate edge blocks per LIR edge so multiple slots targeting the same edge share one stub.
            let mut seen_e = Vector::<u32>::new();
            let mut seen_b = Vector::<u32>::new();
            let tgt_off = mf.jt_targets.len() as u32;
            for x in 0..jt_span as usize {
                let e = jt_es[x];
                let mut tb = def_mir;
                if e != def_ed {
                    let mut found = m::NONE_BLK;
                    for si in 0..seen_e.len() {
                        if seen_e[si] == e {
                            found = seen_b[si];
                            break;
                        }
                    }
                    if found != m::NONE_BLK {
                        tb = found;
                    } else {
                        let mut t_m = self.blk_to_mir[b.edge_target(e) as usize];
                        let mut e_copies = Vector::<m::MInst>::new();
                        self.build_edge_copies(cr, cfg, mf, e, &mut e_copies);
                        if e_copies.len() != 0 {
                            t_m = self.alloc_edge_blk(mf, self.cur_mblk, t_m, e_copies);
                        }
                        seen_e.push(e);
                        seen_b.push(t_m);
                        tb = t_m;
                    }
                }
                mf.jt_targets.push(tb);
            }
            let jt_def = if jt_cover != 0 {
                m::NONE_BLK
            } else {
                def_mir
            };
            let ji = mf.jtbls.len() as u32;
            mf.jtbls.push(m::MirJtbl { lo_val: jt_min as i64, tgt_off: tgt_off, tgt_len: jt_span, def_blk: jt_def });
            let mut ins = m::minit(
                m::AI_JTBL,
                if sf {
                    8u8
                } else {
                    4u8
                },
            );
            ins.src0 = ix;
            ins.imm_idx = ji;
            ins.fl = fl64;
            self.push_ins(mf, ins);
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = jt_def;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return;
        }
        let mut vals = Vector::<u64>::with_capacity(n as usize);
        let mut tgts = Vector::<u32>::with_capacity(n as usize);
        for k in 0..n {
            let e = b.switch_edge(t, k);
            let kv = b.words[(t.b + k) as usize] & mask_of(bits);
            let mut tb = self.blk_to_mir[b.edge_target(e) as usize];
            let mut e_copies = Vector::<m::MInst>::new();
            self.build_edge_copies(cr, cfg, mf, e, &mut e_copies);
            if e_copies.len() != 0 {
                tb = self.alloc_edge_blk(mf, self.cur_mblk, tb, e_copies);
            }
            vals.push(kv);
            tgts.push(tb);
        }
        // Sparse switch: chain of `cmp` + `b.eq` (using split blocks so every MIR block has <= 2 succs).
        for k in 0..n as usize {
            let kv = vals[k];
            let target = tgts[k];
            let next_b = if k + 1 == n as usize {
                def_mir
            } else if k == 0 {
                mf.blocks.len() as u32 + self.edge_blks.len() as u32
            } else {
                mf.blocks.len() as u32 + self.edge_blks.len() as u32 + 1
            };
            let mut case_insts = Vector::<m::MInst>::new();
            let (ok, imm12, sh) = addsub_imm_enc(kv);
            if ok {
                let mut c = m::minit(m::AI_RAW, 8);
                c.sub = m::RAW_RN | m::RAW_NO_WR;
                c.imm_idx = a::addsub_imm(sf, 1, true, a::ZR, 0, imm12, sh);
                c.src0 = val;
                c.fl = fl64 | m::AIF_WFLAGS;
                c.line_idx = self.cur_line;
                case_insts.push(c);
            } else {
                let kr = mf.new_vreg(false, 8);
                let mut mv = m::minit(
                    m::AI_MOVI,
                    if sf {
                        8u8
                    } else {
                        4u8
                    },
                );
                mv.dst = kr;
                mv.imm_idx = mf.add_imm(kv as i64);
                mv.fl = fl64;
                mv.line_idx = self.cur_line;
                case_insts.push(mv);
                let mut c = m::minit(m::AI_RAW, 8);
                c.sub = m::RAW_RN | m::RAW_RM | m::RAW_NO_WR;
                c.imm_idx = a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0);
                c.src0 = val;
                c.src1 = kr;
                c.fl = fl64 | m::AIF_WFLAGS;
                c.line_idx = self.cur_line;
                case_insts.push(c);
            }
            let mut br = m::minit(m::AI_BCC, 8);
            br.sub = a::EQ as u8;
            br.disp = target as i32;
            br.fl = m::AIF_RFLAGS;
            br.line_idx = self.cur_line;
            case_insts.push(br);
            let mut jp = m::minit(m::AI_JMP, 8);
            jp.disp = next_b as i32;
            jp.line_idx = self.cur_line;
            case_insts.push(jp);

            if k == 0 {
                for j in 0..case_insts.len() {
                    mf.insts.push(case_insts[j]);
                }
                mf.blocks.index_mut(self.cur_mblk as usize).succ0 = target;
                mf.blocks.index_mut(self.cur_mblk as usize).succ1 = next_b;
            } else {
                let fbk = mf.blocks[self.cur_mblk as usize];
                self.edge_blks.push(
                    EdgeBlock {
                        succ0: target,
                        succ1: next_b,
                        freq: if fbk.freq > 1 {
                            fbk.freq / 2
                        } else {
                            1u32
                        },
                        loop_depth: fbk.loop_depth,
                        flags: fbk.flags,
                        insts: case_insts,
                    },
                );
            }
        }
    }

    // ---- Calls, tail calls, returns, panics, inline asm, sys, va_start/va_arg ----

    const fn cold_text_name(self: &Self, cfg: &m::MirCfg) str<'static> {
        return if cfg.apple {
            "__TEXT,__text_cold"
        } else {
            ".text.unlikely"
        };
    }

    fn emit_thunk_frame(self: &Self, o: &mut ob::Obj, cfg: &m::MirCfg, sym: u32, size: u32) {
        if cfg.elf {
            let at = o.cfi.len() as u32;
            o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: at, cfi_len: 0, compact: 0, off: 0 });
        } else {
            o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
    }

    fn make_panic_thunk(self: &Self, cr: &mut place::Core, cfg: &m::MirCfg, text: str) u32 {
        let os = cr.cstr(text);
        let nm = format("__sc_pk.{}", os);
        let cold = self.cold_text_name(cfg);
        let k = cr.obj().sym(&nm);
        if cr.obj().syms[k as usize].sec != ob::NOSEC {
            return k;
        }
        let sec = cr.cold_sec(cold);
        let o = cr.obj();
        let at = o.define(k, sec, 2, 12, ob::SF_FUNC);
        let ps = o.sym("__sc_panic");
        let ws: [u32; 3] = [a::adr(true, 0, 0), a::add_imm(true, 0, 0, 0), a::b(0)];
        o.put_words(sec, ws);
        o.reloc(sec, a::R_PAGE21, at as u32, os, 0);
        o.reloc(sec, a::R_PAGEOFF12, at as u32 + 4, os, 0);
        o.reloc(sec, a::R_BRANCH26, at as u32 + 8, ps, 0);
        self.emit_thunk_frame(o, cfg, k, 12);
        return k;
    }

    fn make_const_thunk(self: &Self, cr: &mut place::Core, cfg: &m::MirCfg, t: Inst, nm: &String) u32 {
        let have = cr.obj().sym(nm.as_str());
        if cr.obj().syms[have as usize].sec != ob::NOSEC {
            return have;
        }
        let b = cr.b();
        let np = b.pool[t.b as usize];
        let callee = cr.osym_of(t.a);
        let mut ws = Vector::<u32>::new();
        let mut rl = Vector::<place::CRel>::new();
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize] as u8;
            let v = b.pool[(t.c + k) as usize];
            let mut u: u64 = 0;
            if cr.const_of(v, &mut u) {
                let x = u & mask_of(type_bits(pt, 8));
                ws.push(a::movw(true, 2, k, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, k, part as u32, h));
                    }
                }
                continue;
            }
            let st = b.insts[v as usize];
            let os = cr.osym_of(st.a);
            let add = (st.b as i32) as i64;
            if !cfg.elf && (add < -0x800000 || add > 0x7FFFFF) {
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: 0 });
                ws.push(a::adr(true, k, 0));
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: 0 });
                ws.push(a::add_imm(true, k, k, 0));
                let x = add as u64;
                ws.push(a::movw(true, 2, a::IP1, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, a::IP1, part as u32, h));
                    }
                }
                ws.push(a::addsub_ext(true, 0, false, k, k, a::IP1, 3, 0));
            } else {
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: add });
                ws.push(a::adr(true, k, 0));
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: add });
                ws.push(a::add_imm(true, k, k, 0));
            }
        }
        rl.push(place::CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: callee, addend: 0 });
        ws.push(a::b(0));
        let sec = cr.cold_sec(self.cold_text_name(cfg));
        let o = cr.obj();
        let size = 4 * ws.len() as u32;
        let at = o.define(have, sec, 2, size, ob::SF_FUNC);
        o.put_words(sec, &ws);
        for q in 0..rl.len() {
            o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
        }
        self.emit_thunk_frame(o, cfg, have, size);
        return have;
    }

    // Lookup IPRA clobber mask for instruction `i` in `cr.lv.clob_*`, or `~0u64` if unavailable.
    const fn lookup_ipra(self: &Self, cr: &place::Core, lir_blk: u32, i: u32) u64 {
        let ord_pos = cr.lv.pos[lir_blk as usize];
        if ord_pos == NONE || ord_pos as usize >= cr.lv.clob_at.len() {
            return ~0u64;
        }
        let lo = cr.lv.clob_at[ord_pos as usize] as usize;
        let hi = if ord_pos as usize + 1 < cr.lv.clob_at.len() {
            cr.lv.clob_at[ord_pos as usize + 1] as usize
        } else {
            cr.lv.clob_inst.len()
        };
        for k in lo..hi {
            if cr.lv.clob_inst[k] == i {
                return cr.lv.clob_mask[k];
            }
        }
        return ~0u64;
    }

    const fn default_call_clob(self: &Self, cfg: &m::MirCfg) u64 {
        let gp_c: u64 = 0xFFFFu64 | if cfg.elf && !cfg.apple {
            bit(18)
        } else {
            0u64
        } | bit(16) | bit(17) | bit(30);
        // Caller-saved FP: v0..v7 (32..39) and v16..v31 (48..63). v8..v15 (40..47) preserve low 64 bits.
        let fp_c: u64 = 0x00FFu64 << 32 | 0xFFFFu64 << 48;
        return gp_c | fp_c;
    }

    const fn pm_call_clob(self: &Self, cfg: &m::MirCfg) u64 {
        // `preserve_most` preserves x2..x15 and x19..x28, v8..v15; clobbers x0, x1, x16, x17, x18 (ELF), x30, v0..v7, v16..v31.
        let gp_c: u64 = 0x3u64 | bit(16) | bit(17) | bit(30) | if cfg.elf && !cfg.apple {
            bit(18)
        } else {
            0u64
        };
        let fp_c: u64 = 0x00FFu64 << 32 | 0xFFFFu64 << 48;
        return gp_c | fp_c;
    }

    // Check if call `i` (`t`) in `bk` is eligible for a sibling tail call.
    const fn is_sib_tail(self: &Self, cr: &place::Core, cfg: &m::MirCfg, bk: Block, i: u32, t: Inst) bool {
        if !cfg.tail_ok || cfg.pm || i + 1 != bk.start + bk.len - 1 {
            return false;
        }
        let b = cr.b();
        let r = b.insts[(i + 1) as usize];
        if r.op != O_RET {
            return false;
        }
        let sig = t.b;
        let rt = b.pool[sig as usize + 2];
        let self_rt = b.pool[b.sig as usize + 2];
        if ((rt ^ self_rt) & ~SIG_BOOL) != 0 {
            return false;
        }
        if cr.lay.unknown || cr.lay.ret.kind != cr.self_lay.ret.kind {
            return false;
        }
        if (rt & AGG) != 0 {
            if cr.lay.ret.kind != ab::L_SRET || r.a != VNONE {
                return false;
            }
            let np = b.pool[sig as usize];
            let self_np = b.pool[b.sig as usize];
            let self_sret = VPARAM | b.blocks[0].param_start + self_np;
            if b.pool[(t.c + np) as usize] != self_sret {
                return false;
            }
        } else {
            if cr.lay.ret.kind == ab::L_SRET {
                return false;
            }
            if !(r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE) {
                return false;
            }
        }
        if cr.lay.stack_bytes != 0 {
            return false;
        }
        // Reject if any argument is passed by ref to a local stack slot.
        for k in 0..cr.lay.locs.len() {
            let kd = cr.lay.locs[k].kind;
            if kd == ab::L_STACK || kd == ab::L_REF_REG || kd == ab::L_REF_STACK {
                return false;
            }
        }
        if t.op == O_CALL && cr.intrinsic(t.a).len() != 0 {
            return false;
        }
        return true;
    }

    fn lower_call(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        lir_blk: u32,
        bk: Block,
        i: u32,
        t: Inst,
    ) bool {
        let b = cr.b();
        let p = cr.p();
        let sig = t.b;
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];

        // 1. Cold constant-argument thunk (`__sc_ct.*`, gated on `cfg.opt_tail` inside `place::const_call_key`).
        if t.op == O_CALL && cr.intrinsic(t.a).len() == 0 {
            let mut key = String::new();
            if place::const_call_key(cr, i, t, 8, cfg.elf && p.pic, &mut key) {
                let th = self.make_const_thunk(cr, cfg, t, &key);
                let csym = b.syms[t.a as usize];
                let is_pm = place::preserve_most(p, csym, b.pool[sig as usize + 1]);
                let ipra = self.lookup_ipra(cr, lir_blk, i);
                let mut clob = if is_pm {
                    self.pm_call_clob(cfg)
                } else if ipra != ~0u64 {
                    ipra | bit(30) | bit(16) | bit(17)
                } else {
                    self.default_call_clob(cfg)
                };
                // Thunk writes x0..x(np-1) before branching.
                let argm = if np == 0 {
                    0u64
                } else {
                    (1u64 << np as u64) - 1
                };
                clob |= argm;
                let known_nr = is_noret_name(p.spell(p.syms[csym as usize].name));
                let is_nr = !cr.cret[i as usize] || known_nr;
                let term_nr = known_nr || i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE;
                mf.has_call = true;
                let ci = mf.calls.len() as u32;
                mf.calls.push(
                    m::MirCall {
                        lir_sym: NONE,
                        obj_sym: th,
                        arg_mask: 0,
                        ret_mask: 0,
                        clob_mask: clob,
                        is_indirect: false,
                        is_noret: is_nr,
                        is_term_noret: term_nr,
                        is_pm: is_pm,
                        is_const_thunk: !is_nr,
                        is_tick: false,
                        got_ind: false,
                        pkg_sym: csym,
                    },
                );
                let mut ins = m::minit(m::AI_CALL, 8);
                ins.imm_idx = ci;
                ins.fl = m::AIF_VOLATILE;
                self.push_ins(mf, ins);
                if self.cur_mblk == 0 {
                    self.entry_called = true;
                }
                return true;
            }
        }

        // 2. Safepoint tick thunk (`TK_PRE`, `TK_BOTH`).
        if t.op == O_CALL && cr.tick[i as usize] != 0 {
            let both = cr.tick[i as usize] == place::TK_BOTH;
            let sym = if both {
                place::TK_BOTH_SYM
            } else {
                place::TK_PRE_SYM
            };
            let th = cr.obj().sym(sym);
            let clob = bit(16) | bit(17) | bit(30);
            let rmask = if both {
                bit(16) | bit(17)
            } else {
                bit(16)
            };
            mf.has_call = true;
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: th,
                    arg_mask: 0,
                    ret_mask: rmask,
                    clob_mask: clob,
                    is_indirect: false,
                    is_noret: false,
                    is_term_noret: false,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: true,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_CALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            if cr.lv.count[i as usize] != 0 {
                let d = self.ensure_vreg(mf, i, t.ty);
                self.emit_copy(
                    mf,
                    d,
                    if both {
                        a::IP1
                    } else {
                        a::IP0
                    },
                    false,
                    4,
                );
                self.clean[i as usize] = true;
            }
            if both && i + 1 < self.ni && cr.lv.count[(i + 1) as usize] != 0 {
                let d2 = self.ensure_vreg(mf, i + 1, b.insts[(i + 1) as usize].ty);
                self.emit_copy(mf, d2, a::IP0, false, 4);
                self.clean[(i + 1) as usize] = true;
            }
            if self.cur_mblk == 0 {
                self.entry_called = true;
            }
            return true;
        }

        // Classify ABI call layout.
        let sc_wide = t.op == O_CALL && place::sc_wide_ret(p, b.syms[t.a as usize], b.pool[sig as usize + 1]);
        // 3. `@intrinsic` inline assembly template.
        let tpl = if t.op == O_CALL {
            cr.intrinsic(t.a)
        } else {
            ""
        };
        if tpl.len() != 0 {
            let gp: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            ab::intrinsic_layout(b, sig, cr.ptr, gp[0..8], gp[0..2], &mut cr.lay);
            if cr.lay.unknown {
                return cr.refuse("an intrinsic passes an aggregate whose layout is unknown");
            }
            let mut text = String::new();
            if !gc::call_expand(cr, t, tpl, &mut text) {
                return false;
            }
            // Fast path: lower single-instruction NEON vector intrinsics directly to virtual-register
            // `AI_RAW` / `AI_RAW_TIED` so `greedy_ra` allocates their registers with zero `mov v, v` copies
            // and picks `bif`/`bit` for `bsl` when the mask stays live.
            if text.as_str().find("\n") < 0 && np >= 1 && np <= 3 && cr.lay.ret.kind == ab::L_REG && cr.lay.ret.n == 1 && cr.lay.parts[cr.lay.ret.p0 as usize].v && in_vreg(
                t.ty,
            ) {
                let mut all_vreg = true;
                let mut arg_regs: [u32; 3] = [NONE; 3];
                let mut arg_vals: [Value; 3] = [VNONE; 3];
                for k in 0..np as usize {
                    let loc = cr.lay.locs[k];
                    let v = b.pool[(t.c + k as u32) as usize];
                    if (v & VFLAG) != 0 || loc.kind != ab::L_REG || loc.n != 1 || !cr.lay.parts[loc.p0 as usize].v || !in_vreg(
                        cr.vt(v),
                    ) {
                        all_vreg = false;
                        break;
                    }
                    arg_regs[k] = cr.lay.parts[loc.p0 as usize].reg;
                    arg_vals[k] = v;
                }
                if all_vreg {
                    let mut vtext = String::from(&text);
                    let is_bsl = np == 3 && vtext.starts_with("bsl ");
                    if is_bsl {
                        let x0 = self.vx(arg_vals[0]) as usize;
                        let x1 = self.vx(arg_vals[1]) as usize;
                        let x2 = self.vx(arg_vals[2]) as usize;
                        if x0 != x1 && x0 != x2 && x1 != x2 {
                            let c0 = cr.lv.uses[x0];
                            let c1 = cr.lv.uses[x1];
                            let c2 = cr.lv.uses[x2];
                            let mut sel: u32 = 0;
                            if c0 > 1 && c1 == 1 {
                                sel = 1;
                            } else if c0 > 1 && c2 == 1 {
                                sel = 2;
                            } else if c1 == 1 && (arg_vals[0] & VPARAM) == 0 && b.insts[x0].op != O_CALL {
                                sel = 1;
                            } else if c2 == 1 && c0 > 1 {
                                sel = 2;
                            }
                            if sel != 0 {
                                vtext = a64_select_form(&vtext, sel);
                            }
                        }
                    }
                    // Parse `<mnem> <op0>, <op1>[, <op2>]` and verify register fields by dual assembly.
                    let vt = vtext.as_str();
                    let sp = vt.find(" ");
                    if sp > 0 {
                        let mnem = vt.slice(0, sp as usize);
                        let ops_s = vt.slice(sp as usize + 1, vt.len());
                        let mut op_reg: [u32; 3] = [NONE; 3];
                        let mut op_suf: [str; 3] = [""; 3];
                        let mut nops: usize = 0;
                        let mut pos: usize = 0;
                        let mut ops_ok = true;
                        while pos < ops_s.len() && nops < 3 {
                            let rem = ops_s.slice(pos, ops_s.len());
                            let cm = rem.find(", ");
                            let piece = if cm >= 0 {
                                rem.slice(0, cm as usize)
                            } else {
                                rem
                            };
                            let (rn, ds) = parse_vreg_op(piece);
                            if rn == NONE {
                                ops_ok = false;
                                break;
                            }
                            op_reg[nops] = rn;
                            op_suf[nops] = piece.slice(ds, piece.len());
                            nops += 1;
                            if cm < 0 {
                                pos = ops_s.len();
                            } else {
                                pos += cm as usize + 2;
                            }
                        }
                        if ops_ok && (nops == 2 && (np == 1 || np == 2) || nops == 3 && (np == 2 || np == 3)) {
                            let mut probe_s = String::from(mnem);
                            probe_s.push_str(" v10");
                            probe_s.push_str(op_suf[0]);
                            probe_s.push_str(", v11");
                            probe_s.push_str(op_suf[1]);
                            if nops == 3 {
                                probe_s.push_str(", v12");
                                probe_s.push_str(op_suf[2]);
                            }
                            let mut w0 = Vector::<u32>::new();
                            let mut wp = Vector::<u32>::new();
                            let mut r0 = Vector::<asmr::InlRel>::new();
                            let mut rp = Vector::<asmr::InlRel>::new();
                            let mut e0 = String::new();
                            let mut ep = String::new();
                            let ok0 = asmr::Asm::inline_a64(&vtext, cfg.apple, &mut w0, &mut r0, &mut e0);
                            let okp = asmr::Asm::inline_a64(&probe_s, cfg.apple, &mut wp, &mut rp, &mut ep);
                            if ok0 && okp && w0.len() == 1 && wp.len() == 1 && r0.len() == 0 && rp.len() == 0 {
                                let pword = wp[0];
                                let oword = w0[0];
                                let rd_p = pword & 31;
                                let rn_p = pword >> 5 & 31;
                                let rm_p = pword >> 16 & 31;
                                // Map each operand register number back to its LIR argument index.
                                let mut op_arg: [u32; 3] = [NONE; 3];
                                let mut map_ok = true;
                                for oi in 0..nops {
                                    let mut found = NONE;
                                    for ak in 0..np as usize {
                                        if arg_regs[ak] == op_reg[oi] {
                                            found = ak as u32;
                                            break;
                                        }
                                    }
                                    if found == NONE && oi > 0 {
                                        map_ok = false;
                                        break;
                                    }
                                    op_arg[oi] = found;
                                }
                                if map_ok && nops == 2 && rd_p == 10 && rn_p == 11 {
                                    let mask_f = 31u32 | 31u32 << 5;
                                    if (pword & ~mask_f) == (oword & ~mask_f) {
                                        let dst = self.ensure_vreg(mf, i, t.ty);
                                        let v_rn = self.val_reg(cr, cfg, mf, arg_vals[op_arg[1] as usize]);
                                        if np == 2 && op_arg[0] != NONE && op_arg[0] != op_arg[1] {
                                            let v_td = self.val_reg(cr, cfg, mf, arg_vals[op_arg[0] as usize]);
                                            self.emit_raw_tied(
                                                mf,
                                                pword & ~mask_f,
                                                m::RAW_RN,
                                                dst,
                                                v_td,
                                                v_rn,
                                                m::NO_REG,
                                                m::AIF_FP,
                                            );
                                        } else if np == 1 {
                                            self.emit_raw1(mf, pword & ~mask_f, dst, v_rn, m::AIF_FP);
                                        } else {
                                            map_ok = false;
                                        }
                                        if map_ok {
                                            return true;
                                        }
                                    }
                                } else if map_ok && nops == 3 && rd_p == 10 && rn_p == 11 && rm_p == 12 {
                                    let mask_f = 31u32 | 31u32 << 5 | 31u32 << 16;
                                    if (pword & ~mask_f) == (oword & ~mask_f) {
                                        let dst = self.ensure_vreg(mf, i, t.ty);
                                        let v_rn = self.val_reg(cr, cfg, mf, arg_vals[op_arg[1] as usize]);
                                        let v_rm = self.val_reg(cr, cfg, mf, arg_vals[op_arg[2] as usize]);
                                        let tied = np == 3 && op_arg[0] != NONE;
                                        if tied {
                                            let v_td = self.val_reg(cr, cfg, mf, arg_vals[op_arg[0] as usize]);
                                            self.emit_raw_tied(
                                                mf,
                                                pword & ~mask_f,
                                                m::RAW_RN | m::RAW_RM,
                                                dst,
                                                v_td,
                                                v_rn,
                                                v_rm,
                                                m::AIF_FP,
                                            );
                                        } else {
                                            self.emit_raw2(mf, pword & ~mask_f, dst, v_rn, v_rm, m::AIF_FP);
                                        }
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut arg_mask: u64 = 0;
            let mut ret_mask: u64 = 0;
            let mut clob: u64 = 0;
            for k in 0..np {
                let loc = cr.lay.locs[k as usize];
                let v = b.pool[(t.c + k) as usize];
                let pt = b.pool[(sig + 3 + k) as usize];
                let agg = (pt & AGG) != 0;
                let vty = cr.vt(v);
                if loc.kind == ab::L_REG {
                    if agg {
                        let mut rmask: u64 = 0;
                        if self.try_relay_agg_arg(cr, cfg, mf, i, v, loc, &mut rmask) {
                            arg_mask |= rmask;
                        } else {
                            let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                            for q in 0..loc.n as u32 {
                                let pa = cr.lay.parts[(loc.p0 + q) as usize];
                                let pr = if pa.v {
                                    m::FP_BASE + pa.reg as u32
                                } else {
                                    pa.reg as u32
                                };
                                self.emit_load_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                                arg_mask |= bit(pr);
                            }
                        }
                    } else if vty == T_I128 && loc.n == 2 {
                        let (vlo, vhi) = self.val_i128(cr, mf, v);
                        let pa0 = cr.lay.parts[loc.p0 as usize];
                        let pa1 = cr.lay.parts[loc.p0 as usize + 1];
                        self.emit_copy(mf, pa0.reg, vlo, false, 8);
                        self.emit_copy(mf, pa1.reg, vhi, false, 8);
                        arg_mask |= bit(pa0.reg) | bit(pa1.reg);
                    } else if is_mem_ty(vty) {
                        let soff = self.vslot[self.vx(v) as usize];
                        for q in 0..loc.n as u32 {
                            let pa = cr.lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            self.emit_load_part(mf, pr, m::MEM_SP_SLOT, soff + pa.off as i32, pa);
                            arg_mask |= bit(pr);
                        }
                    } else {
                        let pa = cr.lay.parts[loc.p0 as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let vr = self.val_reg(cr, cfg, mf, v);
                        let sz: u8 = if pa.v {
                            if in_vreg(vty) {
                                type_bytes(vty, 8) as u8
                            } else {
                                pa.size
                            }
                        } else if type_bytes(vty, 8) == 8 {
                            8u8
                        } else {
                            4u8
                        };
                        self.emit_copy(mf, pr, vr, pa.v, sz);
                        arg_mask |= bit(pr);
                    }
                }
            }
            let na = cr.lay.nargs();
            for q in 0..cr.lay.parts.len() {
                let pa = cr.lay.parts[q];
                if pa.v || q >= na {
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    clob |= bit(pr);
                }
            }
            // Scan template for register names written/clobbered.
            let tx = text.as_str();
            let mut j: usize = 0;
            while j < tx.len() {
                let st = j;
                while j < tx.len() {
                    let ch = tx.byte_at(j);
                    if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                        break;
                    }
                    j += 1;
                }
                if j > st {
                    let r = a64_clobber_reg(tx.slice(st, j));
                    if r != NONE {
                        clob |= bit(r);
                    }
                } else {
                    j += 1;
                }
            }
            if cr.lay.ret.kind == ab::L_REG {
                for q in 0..cr.lay.ret.n as u32 {
                    let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    ret_mask |= bit(pr);
                    clob |= bit(pr);
                }
            }
            let toff = mf.asm_text.len() as u32;
            mf.asm_text.push_str(&text);
            let ii = mf.intrins.len() as u32;
            mf.intrins.push(
                m::MirIntrin {
                    text_off: toff,
                    text_len: text.len() as u32,
                    arg_mask: arg_mask,
                    ret_mask: ret_mask,
                    clob_mask: clob,
                },
            );
            let mut ins = m::minit(m::AI_INTRIN, 8);
            ins.imm_idx = ii;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            if cr.lay.ret.kind == ab::L_REG {
                if (rt & AGG) != 0 {
                    if i as usize < cr.rload.len() && cr.rload[i as usize] != 0 {
                        let rl = cr.lay.ret;
                        for k in 1..cr.rload[i as usize] + 1 {
                            let j = i + k;
                            let lt = b.insts[j as usize];
                            let pq = place::result_part(&cr.lay, cr.ptr, lt);
                            let pa = cr.lay.parts[(rl.p0 + pq) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            let d = self.ensure_vreg(mf, j, lt.ty);
                            if is_fp_ty(lt.ty) && !pa.v {
                                self.emit_raw1(mf, a::fmov_gv(type_bytes(lt.ty, 8) == 8, true, 0, 0), d, pr, m::AIF_FP);
                            } else {
                                let sz: u8 = if pa.v {
                                    if in_vreg(lt.ty) {
                                        type_bytes(lt.ty, 8) as u8
                                    } else {
                                        pa.size
                                    }
                                } else if type_bytes(lt.ty, 8) == 8 {
                                    8u8
                                } else {
                                    4u8
                                };
                                self.emit_copy(mf, d, pr, pa.v, sz);
                            }
                            self.folded[j as usize] = true;
                        }
                    } else {
                        let dp = b.pool[(t.c + np) as usize];
                        let ad = self.resolve_addr(cr, cfg, mf, dp, 0, 8, false, false);
                        for q in 0..cr.lay.ret.n as u32 {
                            let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            self.emit_store_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                        }
                    }
                } else if t.ty == T_I128 && cr.lay.ret.n == 2 {
                    let (dlo, dhi) = self.ensure_i128(mf, i);
                    let pa0 = cr.lay.parts[cr.lay.ret.p0 as usize];
                    let pa1 = cr.lay.parts[cr.lay.ret.p0 as usize + 1];
                    self.emit_copy(mf, dlo, pa0.reg, false, 8);
                    self.emit_copy(mf, dhi, pa1.reg, false, 8);
                } else if is_mem_ty(t.ty) {
                    let off = self.ensure_slot(cr, i, t.ty);
                    for q in 0..cr.lay.ret.n as u32 {
                        let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                    }
                } else if t.ty != T_NONE && cr.lv.count[i as usize] != 0 {
                    let pa = cr.lay.parts[cr.lay.ret.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let d = self.ensure_vreg(mf, i, t.ty);
                    let sz: u8 = if pa.v {
                        if in_vreg(t.ty) {
                            type_bytes(t.ty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(t.ty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_copy(mf, d, pr, pa.v, sz);
                }
            }
            return true;
        }

        cc::classify(b, sig, cr.ptr, cfg.apple, cr.vregs, sc_wide, &mut cr.lay);
        if cr.lay.unknown {
            return cr.refuse("a call passes an aggregate whose C class is unknown");
        }

        // 4. Normal or sibling-tail call (`O_CALL` / `O_CALLIND`).
        let is_tail = self.is_sib_tail(cr, cfg, bk, i, t);
        if !is_tail && b.tail_call && gc::is_lir_tail_ret(b, bk, i, t) {
            return cr.refuse(
                if t.op == O_CALLIND {
                    "indirect tail call in '@tail_call' function cannot lower to a sibling jump"
                } else {
                    "tail call in '@tail_call' function cannot lower to a sibling jump"
                },
            );
        }

        // First: materialize stack arguments and by-ref copies (before touching ABI argument regs!).
        let mut ref_slots = Vector::<i32>::new();
        fill(&mut ref_slots, np as usize, -1i32);
        for k in 0..np {
            let loc = cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = cr.vt(v);
            if loc.kind == ab::L_STACK {
                if agg {
                    let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                    self.emit_copy_slots(mf, m::MEM_OUT, loc.off as i32, ad.base, ad.disp, loc.size);
                } else if vty == T_I128 {
                    let (vlo, vhi) = self.val_i128(cr, mf, v);
                    self.emit_store(mf, vlo, m::MEM_OUT, loc.off as i32, 8, false, 0);
                    self.emit_store(mf, vhi, m::MEM_OUT, loc.off as i32 + 8, 8, false, 0);
                } else if is_mem_ty(vty) {
                    let soff = self.vslot[self.vx(v) as usize];
                    self.emit_copy_slots(mf, m::MEM_OUT, loc.off as i32, m::MEM_SP_SLOT, soff, loc.size);
                } else {
                    let r = if !is_fp_ty(vty) && (vty == T_I8 || vty == T_I16) {
                        if (pt & SIG_SEXT) != 0 {
                            self.val_sext(cr, cfg, mf, v, vty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, v, vty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, v)
                    };
                    let sz: u8 = if is_fp_ty(vty) {
                        type_bytes(vty, 8) as u8
                    } else if cfg.apple && loc.size < 4 {
                        loc.size as u8
                    } else if type_bytes(vty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_store(mf, r, m::MEM_OUT, loc.off as i32, sz, is_fp_ty(vty), 0);
                }
            } else if loc.kind == ab::L_REF_STACK || loc.kind == ab::L_REF_REG {
                // Check whether a wide-vector argument can lend its own stack home directly (no caller copy).
                let mut lend_off: i32 = -1;
                if !agg && is_mem_ty(vty) && loc.kind == ab::L_REF_REG {
                    let vx = self.vx(v) as usize;
                    let soff = self.vslot[vx];
                    if soff >= 0 && cr.lv.pos[lir_blk as usize] != NONE && cr.lv.end[vx] == cr.lv.pos[lir_blk as usize] && !cr.lv.reads_after(
                        b,
                        lir_blk,
                        i,
                        vx as u32,
                    ) {
                        let mut cnt: u32 = 0;
                        for q in 0..np {
                            if b.pool[(t.c + q) as usize] == v {
                                cnt += 1;
                            }
                        }
                        if cnt == 1 {
                            let mut ok_lend = !self.shared_mem[vx];
                            if !ok_lend && (v & (VPARAM | VFLAG)) == 0 {
                                let lt = b.insts[v as usize];
                                if lt.op == O_LOAD && lt.c == 0 && (lt.a & (VPARAM | VFLAG)) == 0 && b.insts[lt.a as usize].op == O_SLOTADDR {
                                    let ls = b.insts[lt.a as usize].a as usize;
                                    if ls < cr.lv.slot_end.len() && cr.lv.slot_end[ls] == i && cr.slot_off[ls] as i32 == soff {
                                        ok_lend = true;
                                    }
                                }
                            }
                            if ok_lend {
                                lend_off = soff;
                            }
                        }
                    }
                }
                if lend_off >= 0 {
                    ref_slots[k as usize] = lend_off;
                } else {
                    // AAPCS64 passes large aggregates / wide vectors by hidden copy in caller's frame.
                    let (cpy_sz, _) = ab::size_align(b, pt, cr.ptr);
                    let cpy = cr.slot_alloc(cpy_sz, 16) as i32;
                    if agg {
                        let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                        self.emit_copy_slots(mf, m::MEM_SP_SLOT, cpy, ad.base, ad.disp, cpy_sz);
                    } else if is_mem_ty(vty) {
                        let vx = self.vx(v) as usize;
                        if self.ref_vreg[vx] != m::NO_REG {
                            self.emit_copy_slots(mf, m::MEM_SP_SLOT, cpy, self.ref_vreg[vx], 0, cpy_sz);
                        } else {
                            let soff = self.vslot[vx];
                            self.emit_copy_slots(mf, m::MEM_SP_SLOT, cpy, m::MEM_SP_SLOT, soff, cpy_sz);
                        }
                    }
                    if loc.kind == ab::L_REF_STACK {
                        let ptr_v = mf.new_vreg(false, 8);
                        self.emit_adroff(mf, ptr_v, m::MEM_SP_SLOT, cpy, false);
                        self.emit_store(mf, ptr_v, m::MEM_OUT, loc.off as i32, 8, false, 0);
                    } else {
                        ref_slots[k as usize] = cpy;
                    }
                }
            }
        }

        // Prepare sret pointer if returning via `L_SRET` (`x8`).
        let mut sret_ptr_v = m::NO_REG;
        let mut sret_local_slot: i32 = -1;
        if cr.lay.ret.kind == ab::L_SRET {
            if (rt & AGG) != 0 {
                // Caller passed destination pointer as the extra pool operand at `t.c + np`.
                sret_ptr_v = self.val_reg(cr, cfg, mf, b.pool[(t.c + np) as usize]);
            } else {
                let (rj, rs) = cr.result_into(i);
                if rs != NONE && rs as usize < self.salias_ptr.len() && self.salias_ptr[rs as usize] == m::NO_REG {
                    self.into_store = rj;
                    sret_local_slot = cr.slot_off[rs as usize] as i32;
                    self.vslot[i as usize] = sret_local_slot;
                    self.shared_mem[i as usize] = true;
                } else {
                    sret_local_slot = self.ensure_slot(cr, i, t.ty);
                }
                sret_ptr_v = mf.new_vreg(false, 8);
                self.emit_adroff(mf, sret_ptr_v, m::MEM_SP_SLOT, sret_local_slot, false);
            }
        }

        // Prepare indirect target pointer vreg BEFORE populating physical arg regs (avoids clobbering!).
        let target_v = if t.op == O_CALLIND {
            self.val_reg(cr, cfg, mf, t.a)
        } else {
            m::NO_REG
        };

        // Now load/copy all register arguments into physical ABI registers.
        let mut arg_mask: u64 = 0;
        if sret_ptr_v != m::NO_REG {
            self.emit_copy(mf, 8, sret_ptr_v, false, 8);
            arg_mask |= bit(8);
        }
        for k in 0..np {
            let loc = cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = cr.vt(v);
            if loc.kind == ab::L_REF_REG {
                let pa = cr.lay.parts[loc.p0 as usize];
                let pr = pa.reg as u32;
                self.emit_adroff(mf, pr, m::MEM_SP_SLOT, ref_slots[k as usize], false);
                arg_mask |= bit(pr);
            } else if loc.kind == ab::L_REG {
                if agg {
                    let mut rmask: u64 = 0;
                    if self.try_relay_agg_arg(cr, cfg, mf, i, v, loc, &mut rmask) {
                        arg_mask |= rmask;
                    } else {
                        let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                        for q in 0..loc.n as u32 {
                            let pa = cr.lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            self.emit_load_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                            arg_mask |= bit(pr);
                        }
                    }
                } else if vty == T_I128 {
                    let (vlo, vhi) = self.val_i128(cr, mf, v);
                    let pa0 = cr.lay.parts[loc.p0 as usize];
                    let pa1 = cr.lay.parts[loc.p0 as usize + 1];
                    self.emit_copy(mf, pa0.reg, vlo, false, 8);
                    self.emit_copy(mf, pa1.reg, vhi, false, 8);
                    arg_mask |= bit(pa0.reg) | bit(pa1.reg);
                } else if is_mem_ty(vty) {
                    let soff = self.vslot[self.vx(v) as usize];
                    for q in 0..loc.n as u32 {
                        let pa = cr.lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, soff + pa.off as i32, pa);
                        arg_mask |= bit(pr);
                    }
                } else if is_vec(vty) && (loc.n > 1 || !cr.lay.parts[loc.p0 as usize].v) {
                    let nb = type_bytes(vty, 8);
                    let off = cr.slot_alloc(nb, 16) as i32;
                    let vr = self.val_reg(cr, cfg, mf, v);
                    self.emit_store(mf, vr, m::MEM_SP_SLOT, off, nb as u8, true, 0);
                    for q in 0..loc.n as u32 {
                        let pa = cr.lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        arg_mask |= bit(pr);
                    }
                } else {
                    let pa = cr.lay.parts[loc.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let vr = if !pa.v && (vty == T_I8 || vty == T_I16) {
                        if (pt & SIG_SEXT) != 0 {
                            self.val_sext(cr, cfg, mf, v, vty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, v, vty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, v)
                    };
                    let sz: u8 = if pa.v {
                        if in_vreg(vty) {
                            type_bytes(vty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(vty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_copy(mf, pr, vr, pa.v, sz);
                    arg_mask |= bit(pr);
                }
            }
        }

        // Compute return mask and exact clobber mask (IPRA / preserve_most / ABI).
        let mut ret_mask: u64 = 0;
        if cr.lay.ret.kind == ab::L_REG {
            for q in 0..cr.lay.ret.n as u32 {
                let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                ret_mask |= bit(
                    if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg
                    },
                );
            }
        }
        let is_ind = t.op == O_CALLIND;
        let mut is_pm = false;
        let mut is_nr = false;
        let mut term_nr = false;
        let mut got_ind = false;
        let mut pkg_sym = NONE;
        let mut clob = self.default_call_clob(cfg);
        if !is_ind {
            pkg_sym = b.syms[t.a as usize];
            let ps = p.syms[pkg_sym as usize];
            is_pm = place::preserve_most(p, pkg_sym, b.pool[sig as usize + 1]);
            let ipra = self.lookup_ipra(cr, lir_blk, i);
            if is_pm {
                clob = self.pm_call_clob(cfg);
            } else if ipra != ~0u64 {
                clob = ipra | bit(30) | bit(16) | bit(17);
            }
            let known_nr = is_noret_name(p.spell(ps.name));
            is_nr = !cr.cret[i as usize] || known_nr;
            term_nr = known_nr || i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE;
            got_ind = cfg.elf && p.no_plt && ps.ext;
        }
        clob |= ret_mask;

        let ci = mf.calls.len() as u32;
        mf.calls.push(
            m::MirCall {
                lir_sym: if is_ind {
                    NONE
                } else {
                    t.a
                },
                obj_sym: NONE,
                arg_mask: arg_mask,
                ret_mask: ret_mask,
                clob_mask: clob,
                is_indirect: is_ind,
                is_noret: is_nr,
                is_term_noret: term_nr,
                is_pm: is_pm,
                is_const_thunk: false,
                is_tick: false,
                got_ind: got_ind,
                pkg_sym: pkg_sym,
            },
        );

        if is_tail {
            let mut ins = m::minit(m::AI_TAILCALL, 8);
            ins.imm_idx = ci;
            if is_ind {
                ins.src0 = target_v;
            }
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            self.tail_ret = i + 1;
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return true;
        }

        mf.has_call = true;
        let mut ins = m::minit(m::AI_CALL, 8);
        ins.imm_idx = ci;
        if is_ind {
            ins.src0 = target_v;
        }
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
        if self.cur_mblk == 0 {
            self.entry_called = true;
        }

        // Capture return value from physical return registers.
        if cr.lay.ret.kind == ab::L_REG {
            if (rt & AGG) != 0 {
                if i as usize < cr.rload.len() && cr.rload[i as usize] != 0 {
                    let rl = cr.lay.ret;
                    for k in 1..cr.rload[i as usize] + 1 {
                        let j = i + k;
                        let lt = b.insts[j as usize];
                        let pq = place::result_part(&cr.lay, cr.ptr, lt);
                        let pa = cr.lay.parts[(rl.p0 + pq) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let d = self.ensure_vreg(mf, j, lt.ty);
                        if is_fp_ty(lt.ty) && !pa.v {
                            self.emit_raw1(mf, a::fmov_gv(type_bytes(lt.ty, 8) == 8, true, 0, 0), d, pr, m::AIF_FP);
                        } else {
                            let sz: u8 = if pa.v {
                                if in_vreg(lt.ty) {
                                    type_bytes(lt.ty, 8) as u8
                                } else {
                                    pa.size
                                }
                            } else if type_bytes(lt.ty, 8) == 8 {
                                8u8
                            } else {
                                4u8
                            };
                            self.emit_copy(mf, d, pr, pa.v, sz);
                        }
                        self.folded[j as usize] = true;
                    }
                } else {
                    // Store returned aggregate parts into caller's destination slot (`b.pool[t.c + np]`).
                    let dp = b.pool[(t.c + np) as usize];
                    let ad = self.resolve_addr(cr, cfg, mf, dp, 0, 8, false, false);
                    for q in 0..cr.lay.ret.n as u32 {
                        let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_store_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                    }
                }
            } else if t.ty == T_I128 {
                let (dlo, dhi) = self.ensure_i128(mf, i);
                let pa0 = cr.lay.parts[cr.lay.ret.p0 as usize];
                let pa1 = cr.lay.parts[cr.lay.ret.p0 as usize + 1];
                self.emit_copy(mf, dlo, pa0.reg, false, 8);
                self.emit_copy(mf, dhi, pa1.reg, false, 8);
            } else if is_mem_ty(t.ty) {
                let off = self.ensure_slot(cr, i, t.ty);
                for q in 0..cr.lay.ret.n as u32 {
                    let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                }
            } else if is_vec(t.ty) && t.ty != T_NONE && cr.lv.count[i as usize] != 0 && (cr.lay.ret.n > 1 || !cr.lay.parts[cr.lay.ret.p0 as usize].v) {
                let nb = type_bytes(t.ty, 8);
                let off = cr.slot_alloc(nb, 16) as i32;
                for q in 0..cr.lay.ret.n as u32 {
                    let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                }
                let d = self.ensure_vreg(mf, i, t.ty);
                self.emit_load(mf, d, m::MEM_SP_SLOT, off, nb as u8, true, false, 0);
            } else if t.ty != T_NONE && cr.lv.count[i as usize] != 0 {
                let pa = cr.lay.parts[cr.lay.ret.p0 as usize];
                let pr = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                let d = self.ensure_vreg(mf, i, t.ty);
                let sz: u8 = if pa.v {
                    if in_vreg(t.ty) {
                        type_bytes(t.ty, 8) as u8
                    } else {
                        pa.size
                    }
                } else if type_bytes(t.ty, 8) == 8 {
                    8u8
                } else {
                    4u8
                };
                self.emit_copy(mf, d, pr, pa.v, sz);
                if cfg.apple && !pa.v && (t.ty == T_I8 || t.ty == T_I16) && (rt & SIG_SEXT) == 0 {
                    self.clean[i as usize] = true;
                }
            }
        }
        return true;
    }

    fn lower_ret(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        if i == self.tail_ret {
            return;
        }
        let b = cr.b();
        let rl = cr.self_lay.ret;
        let rt = b.pool[b.sig as usize + 2];
        let np = b.pool[b.sig as usize];
        let mut rmask: u64 = 0;

        if rl.kind == ab::L_REG {
            if (rt & AGG) != 0 {
                if self.has_ret_stores {
                    for q in 0..rl.n as u32 {
                        let rv = self.ret_part_vreg[q as usize];
                        if rv != m::NO_REG {
                            let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            let sz: u8 = if pa.v {
                                pa.size
                            } else if pa.size == 8 {
                                8u8
                            } else {
                                4u8
                            };
                            self.emit_copy(mf, pr, rv, pa.v, sz);
                            rmask |= bit(pr);
                        }
                    }
                } else {
                    let rx = self.ni + b.blocks[0].param_start + np;
                    let off = self.vslot[rx as usize];
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        rmask |= bit(pr);
                    }
                }
            } else if t.a != VNONE {
                let ty = cr.vt(t.a);
                if ty == T_I128 {
                    let (vlo, vhi) = self.val_i128(cr, mf, t.a);
                    let pa0 = cr.self_lay.parts[rl.p0 as usize];
                    let pa1 = cr.self_lay.parts[rl.p0 as usize + 1];
                    self.emit_copy(mf, pa0.reg, vlo, false, 8);
                    self.emit_copy(mf, pa1.reg, vhi, false, 8);
                    rmask |= bit(pa0.reg) | bit(pa1.reg);
                } else if is_mem_ty(ty) {
                    let soff = self.vslot[self.vx(t.a) as usize];
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, soff + pa.off as i32, pa);
                        rmask |= bit(pr);
                    }
                } else if is_vec(ty) && (rl.n > 1 || !cr.self_lay.parts[rl.p0 as usize].v) {
                    let nb = type_bytes(ty, 8);
                    let off = cr.slot_alloc(nb, 16) as i32;
                    let vr = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_store(mf, vr, m::MEM_SP_SLOT, off, nb as u8, true, 0);
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        rmask |= bit(pr);
                    }
                } else {
                    let pa = cr.self_lay.parts[rl.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let vr = if !pa.v && (ty == T_I8 || ty == T_I16) {
                        if (rt & SIG_SEXT) != 0 {
                            self.val_sext(cr, cfg, mf, t.a, ty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, t.a, ty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, t.a)
                    };
                    let sz: u8 = if pa.v {
                        if in_vreg(ty) {
                            type_bytes(ty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(ty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_copy(mf, pr, vr, pa.v, sz);
                    rmask |= bit(pr);
                }
            }
        } else if rl.kind == ab::L_SRET && (rt & AGG) == 0 && t.a != VNONE {
            let ty = cr.vt(t.a);
            if t.a == self.ret_load {
                // Already written directly into `self.sret_vreg` via `SLOT_RET` alias.
            } else if is_mem_ty(ty) {
                let sx = self.vx(t.a) as usize;
                if self.ref_vreg[sx] != m::NO_REG {
                    self.emit_copy_slots(mf, self.sret_vreg, 0, self.ref_vreg[sx], 0, type_bytes(ty, 8));
                } else {
                    let soff = self.vslot[sx];
                    self.emit_copy_slots(mf, self.sret_vreg, 0, m::MEM_SP_SLOT, soff, type_bytes(ty, 8));
                }
            } else if ty == T_I128 {
                let (vlo, vhi) = self.val_i128(cr, mf, t.a);
                self.emit_store(mf, vlo, self.sret_vreg, 0, 8, false, 0);
                self.emit_store(mf, vhi, self.sret_vreg, 8, 8, false, 0);
            } else {
                let vr = self.val_reg(cr, cfg, mf, t.a);
                self.emit_store(mf, vr, self.sret_vreg, 0, type_bytes(ty, 8) as u8, is_fp_ty(ty), 0);
            }
        }

        mf.ret_mask |= rmask;
        let mut ret_ins = m::minit(m::AI_RET, 8);
        ret_ins.imm_idx = mf.add_imm(rmask as i64);
        self.push_ins(mf, ret_ins);
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
    }

    fn lower_panic(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let p = cr.p();
        let msg = p.spell(p.msgs[b.msgs[t.a as usize] as usize]);
        mf.has_call = true;
        if t.b == VNONE {
            let th = self.make_panic_thunk(cr, cfg, msg);
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: th,
                    arg_mask: 0,
                    ret_mask: 0,
                    clob_mask: self.default_call_clob(cfg),
                    is_indirect: false,
                    is_noret: true,
                    is_term_noret: true,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: false,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_CALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
        } else {
            // SIMD lane panic: `x0 = ctz64(mask)`, `x1 = msg`, call `__sc_lane_panic`.
            let rm = self.val_reg(cr, cfg, mf, t.b);
            let rev = mf.new_vreg(false, 8);
            let lane = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), rev, rm, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), lane, rev, m::AIF_64);
            self.emit_copy(mf, 0, lane, false, 8);
            let msg_os = cr.cstr(msg);
            let sidx = mf.add_sym(NONE, msg_os, 0);
            let mut sa = m::minit(m::AI_SYMADDR, 8);
            sa.dst = 1;
            sa.sub = m::SYM_RODATA;
            sa.disp = sidx as i32;
            sa.fl = m::AIF_64;
            self.push_ins(mf, sa);
            let ps = cr.obj().sym("__sc_lane_panic");
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: ps,
                    arg_mask: 0x3u64,
                    ret_mask: 0,
                    clob_mask: self.default_call_clob(cfg),
                    is_indirect: false,
                    is_noret: true,
                    is_term_noret: true,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: false,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_CALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
        }
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
    }

    // Inline assembly (`O_ASM`):
    // Fast virtual-register path when `<= 2` outputs and `<= 4` inputs and no named physical reg constraints:
    // binds operands directly to virtual registers on `AI_ASM` so `greedy_ra` allocates straight into `x0..x28`
    // and `v0..v31` (critical for NEON `pmull`/`crc32` loops). Falls back cleanly to physical regs otherwise.
    fn lower_asm(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) bool {
        let b = cr.b();
        let p = cr.p();
        let r = t.c;
        let no = asm_nout(b, r);
        let n = no + asm_nin(b, r);
        let mut clob: u64 = 0;
        for k in 0..asm_nclob(b, r) {
            let creg = a64_clobber_reg(p.spell(p.msgs[b.msgs[asm_clob(b, r, k) as usize] as usize]));
            if creg != NONE {
                clob |= bit(creg);
            }
        }
        let mut cls = Vector::<u8>::with_capacity(n as usize);
        let mut reg = Vector::<u32>::with_capacity(n as usize);
        let mut tys = Vector::<u8>::with_capacity(n as usize);
        let mut imm = Vector::<i64>::with_capacity(n as usize);
        let mut plus = Vector::<bool>::with_capacity(n as usize);
        let mut ties = Vector::<u32>::with_capacity(n as usize);
        let mut early = Vector::<bool>::with_capacity(n as usize);
        let mut any_named = false;
        let mut n_out_reg: u32 = 0;
        let mut n_in_reg: u32 = 0;

        for k in 0..n {
            let con_id = if k < no {
                asm_out_con(b, r, k)
            } else {
                asm_in_con(b, r, k - no)
            };
            let con = p.spell(p.msgs[b.msgs[con_id as usize] as usize]);
            let v = b.pool[(t.a + k) as usize];
            let ty = if k < no {
                asm_out_ty(b, r, k)
            } else {
                b.type_of(v)
            };
            let mut c: u8 = 0xFF;
            let mut rg: u32 = NONE;
            let mut pl = false;
            let mut ec = false;
            let mut tie: u32 = NONE;
            for j in 0..con.len() {
                let ch = con.byte_at(j);
                if ch == b'+' {
                    pl = true;
                } else if ch == b'&' {
                    ec = true;
                } else if ch == b'r' || ch == b'g' {
                    c = gc::AK_GP;
                } else if ch == b'w' || ch == b'x' || ch == b'v' {
                    c = gc::AK_FP;
                } else if ch == b'm' || ch == b'Q' || ch == b'o' {
                    c = gc::AK_MEM;
                } else if ch == b'i' || ch == b'n' || ch == b'I' || ch == b'K' || ch == b'L' {
                    c = gc::AK_IMM;
                } else if ch >= b'0' && ch <= b'9' && k >= no {
                    tie = ch - b'0';
                }
            }
            if tie != NONE {
                if tie >= no || cls[tie as usize] == gc::AK_MEM {
                    return cr.refuse("an asm input matches no register output");
                }
                c = cls[tie as usize];
                rg = reg[tie as usize];
            }
            if c == 0xFF {
                return cr.refuse("an asm constraint this generator does not take");
            }
            if c == gc::AK_FP && !is_fp_ty(ty) || k < no && c == gc::AK_IMM || c == gc::AK_GP && is_fp_ty(ty) {
                return cr.refuse("an asm operand of the wrong class for its type");
            }
            let mut kv: u64 = 0;
            if c == gc::AK_IMM && !lv::const_of(b, v, &mut kv) {
                return cr.refuse("an asm immediate operand of no constant value");
            }
            if rg != NONE {
                any_named = true;
            }
            if c != gc::AK_IMM {
                if k < no && c != gc::AK_MEM {
                    n_out_reg += 1;
                    if pl {
                        n_in_reg += 1;
                    }
                } else if k < no && c == gc::AK_MEM {
                    n_in_reg += 1;
                } else if tie == NONE {
                    n_in_reg += 1;
                }
            }
            cls.push(c);
            reg.push(rg);
            tys.push(ty);
            imm.push(kv as i64);
            plus.push(pl);
            ties.push(tie);
            early.push(ec);
        }

        // Check if we can use the direct virtual-register fast path (no tied multi-out ambiguity, <=2 out, <=4 in).
        let mut n_tied: u32 = 0;
        let mut tied_ok = true;
        for k in 0..n as usize {
            if plus[k] || ties[k] != NONE {
                n_tied += 1;
                if n_tied > 1 || ties[k] != NONE && ties[k] != 0 || plus[k] && k != 0 {
                    tied_ok = false;
                }
            }
        }
        let use_vreg = !any_named && tied_ok && n_out_reg <= 2 && n_in_reg <= 4 && clob == 0;

        let tpl = p.spell(p.msgs[b.msgs[asm_template(b, r) as usize] as usize]);
        let text_off = mf.asm_text.len() as u32;
        mf.asm_text.push_str(tpl);
        let op_off = mf.asm_ops.len() as u32;

        if use_vreg {
            let mut ins = m::minit(m::AI_ASM, 8);
            ins.fl = m::AIF_VOLATILE;
            let mut out_vregs = Vector::<u32>::new();
            fill(&mut out_vregs, no as usize, m::NO_REG);
            let mut w_idx: u32 = 0;
            let mut r_idx: u32 = 0;
            let mut any_ec = false;

            // Pre-allocate output vregs & prepare tied input if any.
            let mut tied_in_v = m::NO_REG;
            for k in 0..n as usize {
                if ties[k] == 0 {
                    tied_in_v = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                }
            }
            if no > 0 && plus[0] && cls[0] != gc::AK_MEM {
                let pv = self.val_reg(cr, cfg, mf, b.pool[t.a as usize]);
                tied_in_v = mf.new_vreg(
                    cls[0] == gc::AK_FP,
                    if in_vreg(tys[0]) {
                        type_bytes(tys[0], 8) as u8
                    } else {
                        8u8
                    },
                );
                self.emit_load(mf, tied_in_v, pv, 0, type_bytes(tys[0], 8) as u8, cls[0] == gc::AK_FP, false, 0);
            }

            // Build `asm_ops` in LIR operand order `0..n`.
            let mut op_v = Vector::<u32>::new();
            fill(&mut op_v, n as usize, m::NO_REG);
            for k in 0..no as usize {
                let c = cls[k];
                if c == gc::AK_MEM {
                    let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                    op_v[k] = pv;
                    if r_idx == 0 {
                        ins.src0 = pv;
                    } else if r_idx == 1 {
                        ins.src1 = pv;
                    } else if r_idx == 2 {
                        ins.src2 = pv;
                    } else {
                        ins.base = pv;
                    }
                    r_idx += 1;
                    mf.asm_ops.push(
                        m::MirAsmOp { kind: 4, cls: c, reg: pv, ty: tys[k], mod_ch: 0, early_clob: false, imm: 0 },
                    );
                } else {
                    let is_fp = c == gc::AK_FP;
                    let vsz: u8 = if in_vreg(tys[k]) {
                        type_bytes(tys[k], 8) as u8
                    } else {
                        8u8
                    };
                    let dv = mf.new_vreg(is_fp, vsz);
                    out_vregs[k] = dv;
                    op_v[k] = dv;
                    if early[k] {
                        any_ec = true;
                    }
                    let is_inout = k == 0 && tied_in_v != m::NO_REG;
                    if w_idx == 0 {
                        ins.dst = dv;
                    } else {
                        ins.dst2 = dv;
                    }
                    w_idx += 1;
                    if is_inout {
                        ins.src0 = tied_in_v;
                        ins.fl |= m::AIF_TIED;
                        r_idx += 1;
                    }
                    mf.asm_ops.push(
                        m::MirAsmOp {
                            kind: if is_inout {
                                2u8
                            } else {
                                1u8
                            },
                            cls: c,
                            reg: dv,
                            ty: tys[k],
                            mod_ch: 0,
                            early_clob: early[k],
                            imm: 0,
                        },
                    );
                }
            }
            for k in no as usize..n as usize {
                let c = cls[k];
                let v = b.pool[(t.a + k as u32) as usize];
                if c == gc::AK_IMM {
                    mf.asm_ops.push(
                        m::MirAsmOp {
                            kind: 3,
                            cls: c,
                            reg: m::NO_REG,
                            ty: tys[k],
                            mod_ch: 0,
                            early_clob: false,
                            imm: imm[k],
                        },
                    );
                } else if ties[k] != NONE {
                    // Shares output 0's register (`apply_ra` already rewrites kind==2 output 0, mark as fixed/copy? Wait: emit_asm needs `reg`!).
                    // Mark kind=0? No, emit_asm reads `ao.reg` for each operand! Let's bind it to `ins.dst` via a post-loop check OR just keep tied input's `reg` equal to output 0?
                    // Better: in `apply_ra`, `ao.kind == 5` (tied-to-out0) copies `ins.dst`! Even simpler: push `kind: 0` with `reg: out_vregs[0]`? No, `apply_ra` would consume `r_idx`.
                    // Instead, keep tied-input in `use_vreg` only when `ties[k] == NONE` (plus `+` works cleanly since no extra input operand!).
                    mf.asm_ops.push(
                        m::MirAsmOp {
                            kind: 3,
                            cls: c,
                            reg: m::NO_REG,
                            ty: tys[k],
                            mod_ch: 0,
                            early_clob: false,
                            imm: 0,
                        },
                    );
                } else if c == gc::AK_MEM {
                    let sl = cr.slot_alloc(16, 16) as i32;
                    let sv = self.val_reg(cr, cfg, mf, v);
                    self.emit_store(mf, sv, m::MEM_SP_SLOT, sl, type_bytes(tys[k], 8) as u8, is_fp_ty(tys[k]), 0);
                    let pv = mf.new_vreg(false, 8);
                    self.emit_adroff(mf, pv, m::MEM_SP_SLOT, sl, false);
                    if r_idx == 0 {
                        ins.src0 = pv;
                    } else if r_idx == 1 {
                        ins.src1 = pv;
                    } else if r_idx == 2 {
                        ins.src2 = pv;
                    } else {
                        ins.base = pv;
                    }
                    r_idx += 1;
                    mf.asm_ops.push(
                        m::MirAsmOp { kind: 4, cls: c, reg: pv, ty: tys[k], mod_ch: 0, early_clob: false, imm: 0 },
                    );
                } else {
                    let sv = self.val_reg(cr, cfg, mf, v);
                    if r_idx == 0 {
                        ins.src0 = sv;
                    } else if r_idx == 1 {
                        ins.src1 = sv;
                    } else if r_idx == 2 {
                        ins.src2 = sv;
                    } else {
                        ins.base = sv;
                    }
                    r_idx += 1;
                    mf.asm_ops.push(
                        m::MirAsmOp { kind: 0, cls: c, reg: sv, ty: tys[k], mod_ch: 0, early_clob: false, imm: 0 },
                    );
                }
            }
            // Wait: if `ties[k] != NONE` was present, fall through to physical path below instead!
            let mut has_tie = false;
            for k in no as usize..n as usize {
                if ties[k] != NONE {
                    has_tie = true;
                }
            }
            if !has_tie {
                if any_ec {
                    ins.fl |= m::AIF_EARLY_CLOB;
                }
                let ai = mf.asms.len() as u32;
                mf.asms.push(
                    m::MirAsm {
                        inst_id: i,
                        nout: no,
                        text_off: text_off,
                        text_len: tpl.len() as u32,
                        op_off: op_off,
                        op_len: n,
                        clob_mask: clob,
                        volatile: true,
                        goto_off: 0,
                        goto_len: 0,
                    },
                );
                ins.imm_idx = ai;
                self.push_ins(mf, ins);
                // Store outputs back to their destination addresses (`b.pool[t.a + k]` is pointer to output `k`).
                for k in 0..no as usize {
                    if cls[k] != gc::AK_MEM {
                        let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                        self.emit_store(mf, out_vregs[k], pv, 0, type_bytes(tys[k], 8) as u8, cls[k] == gc::AK_FP, 0);
                    }
                }
                return true;
            }
            // Roll back `asm_ops` if `has_tie` and use physical-reg allocation below.
            mf.asm_ops.truncate(op_off as usize);
        }

        // General physical-register path (handles tied inputs `"0"`, clobbers, >2 outs, >4 ins).
        let gp_pool: u64 = 0xFFFFu64;
        let fp_pool: u64 = 0x00FFu64 << 32 | 0x3FFFu64 << 48; // v0..v7, v16..v29
        let mut taken: u64 = clob;
        for k in 0..n as usize {
            let c = cls[k];
            if ties[k] != NONE {
                reg[k] = reg[ties[k] as usize];
                continue;
            }
            if c == gc::AK_IMM {
                continue;
            }
            if reg[k] != NONE {
                taken |= bit(reg[k]);
                continue;
            }
            let free = if c == gc::AK_FP {
                fp_pool
            } else {
                gp_pool
            } & ~taken;
            if free == 0 {
                return cr.refuse("an asm with more register operands than the free registers");
            }
            let rg = free.trailing_zeros() as u32;
            taken |= bit(rg);
            reg[k] = rg;
        }
        // Materialize all inputs into their assigned physical regs.
        let mut in_mask: u64 = 0;
        let mut out_mask: u64 = 0;
        for k in 0..n as usize {
            let c = cls[k];
            let v = b.pool[(t.a + k as u32) as usize];
            if k < no as usize {
                if c == gc::AK_MEM {
                    let pv = self.val_reg(cr, cfg, mf, v);
                    self.emit_copy(mf, reg[k], pv, false, 8);
                    in_mask |= bit(reg[k]);
                } else {
                    out_mask |= bit(reg[k]);
                    if plus[k] {
                        let pv = self.val_reg(cr, cfg, mf, v);
                        self.emit_load(mf, reg[k], pv, 0, type_bytes(tys[k], 8) as u8, c == gc::AK_FP, false, 0);
                        in_mask |= bit(reg[k]);
                    }
                }
            } else if c == gc::AK_MEM {
                let sl = cr.slot_alloc(16, 16) as i32;
                let sv = self.val_reg(cr, cfg, mf, v);
                self.emit_store(mf, sv, m::MEM_SP_SLOT, sl, type_bytes(tys[k], 8) as u8, is_fp_ty(tys[k]), 0);
                self.emit_adroff(mf, reg[k], m::MEM_SP_SLOT, sl, false);
                in_mask |= bit(reg[k]);
            } else if c != gc::AK_IMM {
                let sv = self.val_reg(cr, cfg, mf, v);
                let sz: u8 = if c == gc::AK_FP {
                    if in_vreg(tys[k]) {
                        type_bytes(tys[k], 8) as u8
                    } else {
                        type_bytes(tys[k], 8) as u8
                    }
                } else {
                    8u8
                };
                self.emit_copy(mf, reg[k], sv, c == gc::AK_FP, sz);
                in_mask |= bit(reg[k]);
            }
        }
        for k in 0..n as usize {
            let c = cls[k];
            let kd: u8 = if c == gc::AK_IMM {
                3u8
            } else if c == gc::AK_MEM {
                4u8
            } else if k < no as usize {
                if plus[k] {
                    2u8
                } else {
                    1u8
                }
            } else {
                0u8
            };
            mf.asm_ops.push(
                m::MirAsmOp { kind: kd, cls: c, reg: reg[k], ty: tys[k], mod_ch: 0, early_clob: early[k], imm: imm[k] },
            );
        }
        let ai = mf.asms.len() as u32;
        mf.asms.push(
            m::MirAsm {
                inst_id: i,
                nout: no,
                text_off: text_off,
                text_len: tpl.len() as u32,
                op_off: op_off,
                op_len: n,
                clob_mask: clob | in_mask | out_mask,
                volatile: true,
                goto_off: 0,
                goto_len: 0,
            },
        );
        let mut ins = m::minit(m::AI_ASM, 8);
        ins.imm_idx = ai;
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
        for k in 0..no as usize {
            if cls[k] != gc::AK_MEM {
                let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                self.emit_store(mf, reg[k], pv, 0, type_bytes(tys[k], 8) as u8, cls[k] == gc::AK_FP, 0);
            }
        }
        return true;
    }

    fn lower_sys(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) bool {
        let s = t.aux;
        if s == SYS_BARRIER || s == SYS_KEEP {
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return true;
        }
        if s == SYS_SPIN || s == SYS_SFENCE {
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return true;
        }
        if sys_is_prefetch(s) || s == SYS_FPSAVE {
            let ra = self.val_reg(cr, cfg, mf, t.a);
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.src0 = ra;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return true;
        }
        if s == SYS_SVE || s == SYS_CYCLES || s == SYS_SVL || s == SYS_TPIDRRO {
            let d = self.ensure_vreg(mf, i, t.ty);
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.dst = d;
            ins.fl = m::AIF_VOLATILE | m::AIF_64;
            self.push_ins(mf, ins);
            if s == SYS_SVE {
                self.clean[i as usize] = true;
            }
            return true;
        }
        return cr.refuse("a system operation of another processor");
    }

    fn lower_retaddr(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, i: u32) {
        let d = self.ensure_vreg(mf, i, T_PTR);
        let mut ins = m::minit(m::AI_RETADDR, 8);
        ins.dst = d;
        // Entry block before any call can read `x30` directly; otherwise read `[x29, #8]`.
        ins.sub = if self.cur_mblk == 0 && !self.entry_called && cr.lv.npred[0] == 0 {
            0u8
        } else {
            1u8
        };
        ins.fl = m::AIF_64;
        self.push_ins(mf, ins);
    }

    fn lower_vastart(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let ra = self.val_reg(cr, cfg, mf, t.a);
        let mut ins = m::minit(m::AI_VASTART, 8);
        ins.base = ra;
        ins.disp = (16 + (cr.self_lay.named_bytes + 7 & ~7u32)) as i32;
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
    }

    fn lower_vaarg(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let ra = self.val_reg(cr, cfg, mf, t.a);
        let ty = t.ty;
        let sz = type_bytes(ty, 8);
        let al = type_align(ty, 8);
        let (vr, n, es, _byref) = cc::va_place(cr.b(), ty, 8, cr.vregs);
        let is_hfa = vr && n > 1;
        let needs_slot = ty == T_I128 || is_mem_ty(ty) || is_hfa;
        let ret_slot = if needs_slot {
            if is_mem_ty(ty) {
                self.ensure_slot(cr, i, ty)
            } else {
                cr.slot_alloc(
                    sz,
                    if al < 16 {
                        16
                    } else {
                        al
                    },
                ) as i32
            }
        } else {
            -1i32
        };
        let vi = mf.vaargs.len() as u32;
        mf.vaargs.push(
            m::MirVaArg {
                bytes: sz,
                align: al,
                is_fp: is_fp_ty(ty),
                is_hfa: is_hfa,
                hfa_n: n as u8,
                hfa_sz: es as u8,
                ret_slot: ret_slot,
            },
        );
        let mut ins = m::minit(m::AI_VAARG, sz as u8);
        ins.base = ra;
        ins.imm_idx = vi;
        ins.fl = m::AIF_VOLATILE | if is_fp_ty(ty) {
            m::AIF_FP
        } else {
            0u16
        };
        if ret_slot < 0 {
            ins.dst = self.ensure_vreg(mf, i, ty);
        }
        self.push_ins(mf, ins);
        if ty == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            self.emit_load(mf, dlo, m::MEM_SP_SLOT, ret_slot, 8, false, false, 0);
            self.emit_load(mf, dhi, m::MEM_SP_SLOT, ret_slot + 8, 8, false, false, 0);
        } else if is_hfa && !is_mem_ty(ty) {
            let d = self.ensure_vreg(mf, i, ty);
            self.emit_load(mf, d, m::MEM_SP_SLOT, ret_slot, sz as u8, is_fp_ty(ty), false, 0);
        }
    }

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

    fn lower_wconst(self: &mut Self, cr: &mut place::Core, mf: &mut m::MirFn, i: u32, t: Inst) {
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

    fn lower_splat(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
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

    fn lower_vec_arith(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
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

        // `O_LSHR` / `O_ASHR` on vectors -> negate shift count + `ushl`/`sshl` (or `ushr`/`sshr` imm).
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

    fn lower_vcmp(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        let vt = cr.vt(t.a);
        let lt = lane_type(vt);
        let nb = type_bytes(vt, 8);
        let q = nb == 16;
        let (w, swap) = neon_cmp(t.aux, lt);
        let neg = t.aux == C_NE || t.aux == C_UNE;
        if in_vreg(vt) {
            let dst = self.ensure_vreg(mf, i, t.ty);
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

    fn lower_vsel(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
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

    fn lower_vec_select(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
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

    fn lower_vextract_vinsert(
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

    fn lower_vunzip_vzip(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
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

    fn lower_vmulw_vsumw_vdot(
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

    fn lower_vec_conv(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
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

    fn lower_vop(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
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

        // 2. Byte-table swizzle (`SIMD_SWIZZLE_ZERO` on i8x8 / i8x16).
        if sc == core::SIMD_SWIZZLE_ZERO && t.b == 2 && t.c == VNONE && lane_type(t.ty) == T_I8 && in_vreg(t.ty) {
            let nb = type_bytes(t.ty, 8);
            let dst = self.ensure_vreg(mf, i, t.ty);
            let rv = self.val_reg(cr, cfg, mf, ops[0]);
            let rx = self.val_reg(cr, cfg, mf, ops[1]);
            self.emit_raw2(mf, 0x0E000000u32 | a::on(nb == 16, 1u32 << 30), dst, rv, rx, m::AIF_FP);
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
            if c == core::SIMD_REDUCE_AND && n > 2 && eb <= 4 && (v & (VPARAM | VFLAG)) == 0 && cr.b().insts[v as usize].op == O_VCMP {
                let red_v = mf.new_vreg(true, 8);
                self.emit_raw1(mf, 0x2E31A800u32 | a::on(q, 1u32 << 30) | vsize(eb) << 22, red_v, rx, m::AIF_FP);
                self.emit_raw1(mf, 0x0E003C00u32 | eb << 16, dst, red_v, 0);
                self.clean[i as usize] = true;
                return;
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

    // ---- Folding analysis pass (marks single-use foldables before block lowering) ----

    fn mark_folds(self: &mut Self, cr: &place::Core) {
        let b = cr.b();
        let ni = b.insts.len();
        let nb = b.blocks.len();
        // Compute per-block loop depth and per-instruction use block + max use loop depth.
        let mut blk_depth = Vector::<u16>::new();
        blk_depth.resize_default(nb);
        for lb in 0..nb {
            let mut d: u16 = 0;
            let mut lh = cr.lv.inner[lb];
            for _ in 0..nb {
                if lh == NONE {
                    break;
                }
                d += 1;
                lh = cr.lv.parent[lh as usize];
            }
            blk_depth[lb] = d;
        }
        let mut use_blk = Vector::<u32>::new();
        let mut max_udepth = Vector::<u16>::new();
        fill(&mut use_blk, ni, NONE);
        max_udepth.resize_default(ni);
        let mut us = Vector::<Value>::new();
        for lb in 0..nb {
            let bk = b.blocks[lb];
            let ld = blk_depth[lb];
            for j in bk.start..bk.start + bk.len {
                lver::uses_edges(b, b.insts[j as usize], &mut us);
                for ui in 0..us.len() {
                    let v = us[ui];
                    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < ni {
                        let vi = v as usize;
                        if use_blk[vi] == NONE {
                            use_blk[vi] = lb as u32;
                        } else if use_blk[vi] != lb as u32 {
                            use_blk[vi] = 0xFFFFFFFEu32;
                        }
                        if ld > max_udepth[vi] {
                            max_udepth[vi] = ld;
                        }
                    }
                }
            }
        }
        // Mark pure rematerializable leaves (`O_ICONST`, `O_FCONST`, `O_SLOTADDR`, `O_SYMADDR`, `O_WCONST`)
        // that materialize on demand at their uses instead of cluttering entry / warm blocks.
        for i in 0..ni {
            let t = b.insts[i];
            if cr.lv.count[i] == 0 && (t.op == O_ICONST || t.op == O_FCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR || t.op == O_WCONST) {
                self.folded[i] = true;
                continue;
            }
            if t.op == O_VCMP && cr.lv.pfold[i] {
                self.folded[i] = true;
                continue;
            }
            let db = cr.lv.def_blk[i] as usize;
            let dd = if db < nb {
                blk_depth[db]
            } else {
                0u16
            };
            // Sink 1-instruction `O_ICONST` to its use block when not used in a deeper loop.
            if t.op == O_ICONST && t.ty != T_I128 && max_udepth[i] <= dd {
                let u = t.b as u64 << 32 | t.a as u64;
                let sf = type_bytes(t.ty, 8) == 8;
                if imm_insts_count(u & mask_of(type_bits(t.ty, 8)), sf) == 1 {
                    self.folded[i] = true;
                    continue;
                }
            }
            // Sink `O_SLOTADDR` at offset 0 (or single-inst add) when not used in a deeper loop.
            if t.op == O_SLOTADDR && max_udepth[i] <= dd && cr.slot_off[t.a as usize] < 4096 {
                self.folded[i] = true;
                continue;
            }
            // Sink `O_SYMADDR` when every use lies in a single later block at <= loop depth.
            if t.op == O_SYMADDR && use_blk[i] < nb as u32 && use_blk[i] as usize != db && blk_depth[use_blk[i] as usize] <= dd {
                self.folded[i] = true;
                continue;
            }
            // Single-use `O_ICMP` / `O_FCMP` / `conj` in the same block consumed directly by `O_BR`, `O_SELECT`, or parent `conj` / `join_part`.
            if (t.op == O_ICMP || t.op == O_FCMP || cr.lv.conj[i] != 0) && cr.lv.count[i] == 1 {
                let blk_i = cr.lv.def_blk[i];
                let bk = b.blocks[blk_i as usize];
                for j in i as u32 + 1..bk.start + bk.len {
                    let u = b.insts[j as usize];
                    if u.op == O_BR && u.a == i as u32 || u.op == O_SELECT && u.a == i as u32 || cr.lv.conj[j as usize] != 0 && (u.a == i as u32 || u.b == i as u32) || cr.lv.join_part(
                        b,
                        j,
                    ) == i as u32 {
                        if t.op == O_FCMP && (t.aux == C_ONE || t.aux == C_UEQ) {
                            break;
                        }
                        self.folded[i] = true;
                        break;
                    }
                    if u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM {
                        break;
                    }
                }
            }
            // Multi-use `O_ICMP` / single-flag `O_FCMP` in the same block whose every use is a
            // direct condition consumer (`cr.lv.pfold[i]`) with no intervening call/asm/sys:
            // emit the comparison once at the first consumer and share live NZCV across the rest.
            if (t.op == O_ICMP || t.op == O_FCMP) && cr.lv.pfold[i] && cr.lv.count[i] >= 2 && use_blk[i] == cr.lv.def_blk[i] {
                let mut can_multi = !(t.op == O_FCMP && (t.aux == C_ONE || t.aux == C_UEQ));
                if t.op == O_ICMP && (t.a & (VPARAM | VFLAG)) == 0 {
                    if cr.lv.carry[t.a as usize] == lv::CARRY_JOIN || cr.lv.pfold[t.a as usize] && b.insts[t.a as usize].op == O_VOP {
                        can_multi = false;
                    }
                }
                if can_multi {
                    let blk_i = cr.lv.def_blk[i];
                    let bk = b.blocks[blk_i as usize];
                    let mut seen: u32 = 0;
                    for j in i as u32 + 1..bk.start + bk.len {
                        let u = b.insts[j as usize];
                        if (u.op == O_BR || u.op == O_SELECT) && u.a == i as u32 {
                            seen += 1;
                            if seen == cr.lv.count[i] {
                                break;
                            }
                            continue;
                        }
                        if u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM || u.op == O_SYS {
                            can_multi = false;
                            break;
                        }
                    }
                    if can_multi && seen == cr.lv.count[i] {
                        self.folded[i] = true;
                    }
                }
            }
        }
        // Fold single-use `CARRY_JOIN` directly into a following `O_BR`/`O_SELECT` or folded `O_ICMP eq/ne 0`
        // when no intervening instruction can clobber NZCV flags.
        for i in 0..ni {
            if cr.lv.carry[i] != lv::CARRY_JOIN || cr.lv.count[i] != 1 {
                continue;
            }
            let blk_i = cr.lv.def_blk[i];
            let bk = b.blocks[blk_i as usize];
            for j in i as u32 + 1..bk.start + bk.len {
                let u = b.insts[j as usize];
                if (u.op == O_BR || u.op == O_SELECT) && u.a == i as u32 {
                    self.folded[i] = true;
                    break;
                }
                let mut kv: u64 = 1;
                if u.op == O_ICMP && self.folded[j as usize] && cr.lv.count[j as usize] == 1 && (u.aux == C_EQ || u.aux == C_NE) && u.a == i as u32 && cr.const_of(
                    u.b,
                    &mut kv,
                ) && (kv & mask_of(type_bits(cr.vt(u.a), 8))) == 0 {
                    self.folded[i] = true;
                    break;
                }
                if u.op != O_ICONST && u.op != O_FCONST && u.op != O_WCONST && u.op != O_SLOTADDR && u.op != O_LOAD && u.op != O_STORE && u.op != O_PTRADD {
                    break;
                }
            }
        }
    }

    fn lower_block(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, lir_blk: u32, mblk: u32) bool {
        let b = cr.b();
        let bk = b.blocks[lir_blk as usize];
        self.cur_mblk = mblk;
        self.in_warm = (mf.blocks[mblk as usize].flags & m::MBF_AFTER) == 0;
        self.ret_part_vreg = [m::NO_REG; 4];
        self.pv = VNONE;
        self.pa = VNONE;
        self.live_cmp = NONE;
        let lo = mf.insts.len() as u32;
        mf.blocks.index_mut(mblk as usize).lo = lo;

        if lir_blk == 0 && !self.entry_has_preds {
            self.lower_entry(cr, cfg, mf);
        }

        let mut i = bk.start;
        let end = bk.start + bk.len;
        while i < end {
            if i as usize < b.locs.len() {
                self.cur_line = b.locs[i as usize];
            } else {
                self.cur_line = 0;
            }
            let t = b.insts[i as usize];
            if self.folded[i as usize] {
                i += 1;
                continue;
            }
            let ck = cr.lv.carry[i as usize];
            if ck == lv::CARRY_PART {
                i += 1;
                continue;
            }
            if ck == lv::CARRY_ADC || ck == lv::CARRY_ADCS {
                self.lower_carry_adc(cr, cfg, mf, i, t);
                i += 1;
                continue;
            }
            if ck == lv::CARRY_JOIN {
                let (l, eq) = lv::join_link(b, i);
                let sub = b.insts[l as usize].op == O_SUBO;
                let dst = self.ensure_vreg(mf, i, t.ty);
                let cc = if sub != eq {
                    a::LO
                } else {
                    a::HS
                };
                self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
                self.clean[i as usize] = true;
                i += 1;
                continue;
            }
            let op = t.op;
            switch op {
                ir::O_ICONST => {
                    if t.ty == T_I128 {
                        let lo_val = t.b as u64 << 32 | t.a as u64;
                        let hi_val = if lo_val as i64 < 0 {
                            ~0u64
                        } else {
                            0u64
                        };
                        let (dlo, dhi) = self.ensure_i128(mf, i);
                        self.emit_movi(mf, dlo, lo_val, true, true);
                        self.emit_movi(mf, dhi, hi_val, true, true);
                    } else {
                        let d = self.ensure_vreg(mf, i, t.ty);
                        let u = t.b as u64 << 32 | t.a as u64;
                        let sf = type_bytes(t.ty, 8) == 8;
                        self.emit_movi(mf, d, u & mask_of(type_bits(t.ty, 8)), sf, true);
                        self.clean[i as usize] = true;
                    }
                },
                ir::O_FCONST => {
                    let d = self.ensure_vreg(mf, i, t.ty);
                    let u = t.b as u64 << 32 | t.a as u64;
                    self.emit_fmovi(mf, d, u, 0, type_bytes(t.ty, 8) as u8, true);
                },
                ir::O_WCONST => {
                    self.lower_wconst(cr, mf, i, t);
                },
                ir::O_SLOTADDR => {
                    let d = self.ensure_vreg(mf, i, T_PTR);
                    let off = cr.slot_off[t.a as usize] as i32;
                    self.emit_adroff(mf, d, m::MEM_SP_SLOT, off, true);
                },
                ir::O_SYMADDR => {
                    let d = self.ensure_vreg(mf, i, T_PTR);
                    self.emit_symaddr_into(cr, cfg, mf, d, t.a, t.b as i32);
                },
                ir::O_ADD | ir::O_SUB | ir::O_MUL | ir::O_SDIV | ir::O_UDIV | ir::O_SREM | ir::O_UREM | ir::O_AND | ir::O_OR | ir::O_XOR | ir::O_SHL | ir::O_LSHR | ir::O_ASHR | ir::O_MULHU | ir::O_MULHS => {
                    if is_vec(t.ty) {
                        self.lower_vec_arith(cr, cfg, mf, i, t);
                    } else {
                        let before_n = mf.insts.len();
                        self.lower_int_bin(cr, cfg, mf, i, t);
                        if type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                            let last = mf.insts[mf.insts.len() - 1];
                            if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                                self.clean[i as usize] = true;
                            }
                        }
                    }
                },
                ir::O_NEG | ir::O_NOT => {
                    if is_vec(t.ty) {
                        self.lower_vec_arith(cr, cfg, mf, i, t);
                    } else {
                        let before_n = mf.insts.len();
                        self.lower_int_un(cr, cfg, mf, i, t);
                        if type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                            let last = mf.insts[mf.insts.len() - 1];
                            if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                                self.clean[i as usize] = true;
                            }
                        }
                    }
                },
                ir::O_CLZ | ir::O_CTZ | ir::O_POPCNT | ir::O_BSWAP | ir::O_BITREV => {
                    let before_n = mf.insts.len();
                    self.lower_int_un(cr, cfg, mf, i, t);
                    if type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                        let last = mf.insts[mf.insts.len() - 1];
                        if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                            self.clean[i as usize] = true;
                        }
                    }
                },
                ir::O_ADDO | ir::O_SUBO | ir::O_MULO => {
                    self.lower_ovf(cr, cfg, mf, i, t);
                },
                ir::O_FADD | ir::O_FSUB | ir::O_FMUL | ir::O_FDIV | ir::O_FNEG | ir::O_FSQRT | ir::O_FMA => {
                    if is_vec(t.ty) {
                        self.lower_vec_arith(cr, cfg, mf, i, t);
                    } else {
                        self.lower_fp_op(cr, cfg, mf, i, t);
                    }
                },
                ir::O_HTOF | ir::O_FTOH => {
                    self.lower_half_conv(cr, cfg, mf, i, t);
                },
                ir::O_SEXT | ir::O_ZEXT | ir::O_TRUNC | ir::O_FPEXT | ir::O_FPTRUNC | ir::O_FPTOSI | ir::O_FPTOUI | ir::O_SITOFP | ir::O_UITOFP | ir::O_BITCAST | ir::O_PTRTOINT | ir::O_INTTOPTR => {
                    self.lower_conv(cr, cfg, mf, i, t);
                },
                ir::O_PTRADD => {
                    self.lower_ptradd(cr, cfg, mf, i, t);
                },
                ir::O_LOAD => {
                    self.lower_load(cr, cfg, mf, i, t);
                },
                ir::O_STORE => {
                    i += self.lower_store(cr, cfg, mf, bk, i, t);
                },
                ir::O_MEMCPY | ir::O_MEMSET => {
                    self.lower_memcpy_memset(cr, cfg, mf, i, t);
                    self.pv = VNONE;
                    self.pa = VNONE;
                },
                ir::O_ALOAD | ir::O_ASTORE | ir::O_ARMW | ir::O_ACAS | ir::O_FENCE => {
                    self.lower_atomic(cr, cfg, mf, i, t);
                },
                ir::O_ICMP => {
                    self.lower_icmp(cr, cfg, mf, i, t);
                },
                ir::O_FCMP => {
                    self.lower_fcmp(cr, cfg, mf, i, t);
                },
                ir::O_SELECT => {
                    let before_n = mf.insts.len();
                    self.lower_select(cr, cfg, mf, i, t);
                    if !is_vec(t.ty) && !is_float(t.ty) && type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                        let last = mf.insts[mf.insts.len() - 1];
                        if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                            self.clean[i as usize] = true;
                        }
                    }
                },
                ir::O_CALL | ir::O_CALLIND => {
                    let is_both_tick = op == O_CALL && cr.tick[i as usize] == place::TK_BOTH;
                    if !self.lower_call(cr, cfg, mf, lir_blk, bk, i, t) {
                        return false;
                    }
                    self.pv = VNONE;
                    self.pa = VNONE;
                    if is_both_tick {
                        i += 1;
                    }
                },
                ir::O_RET => {
                    self.lower_ret(cr, cfg, mf, i, t);
                },
                ir::O_JMP => {
                    self.lower_jmp(cr, cfg, mf, t);
                },
                ir::O_BR => {
                    self.lower_br(cr, cfg, mf, t);
                },
                ir::O_SWITCH => {
                    self.lower_switch(cr, cfg, mf, t);
                },
                ir::O_PANIC => {
                    self.lower_panic(cr, cfg, mf, t);
                },
                ir::O_UNREACHABLE => {
                    let mut omit = false;
                    if i > bk.start {
                        let prev = b.insts[i as usize - 1];
                        if prev.op == O_CALL && cr.intrinsic(prev.a).len() == 0 || prev.op == O_CALLIND {
                            omit = true;
                        }
                    }
                    if !omit {
                        self.push_ins(mf, m::minit(m::AI_TRAP, 8));
                    }
                    mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
                    mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
                },
                ir::O_ASM => {
                    if !self.lower_asm(cr, cfg, mf, i, t) {
                        return false;
                    }
                    self.pv = VNONE;
                    self.pa = VNONE;
                },
                ir::O_SYS => {
                    if !self.lower_sys(cr, cfg, mf, i, t) {
                        return false;
                    }
                    self.pv = VNONE;
                    self.pa = VNONE;
                },
                ir::O_RETADDR => {
                    self.lower_retaddr(cr, mf, i);
                },
                ir::O_VASTART => {
                    self.lower_vastart(cr, cfg, mf, t);
                },
                ir::O_VAARG => {
                    self.lower_vaarg(cr, cfg, mf, i, t);
                },
                ir::O_VAEND => {},
                ir::O_SPLAT => {
                    self.lower_splat(cr, cfg, mf, i, t);
                },
                ir::O_VCMP => {
                    self.lower_vcmp(cr, cfg, mf, i, t);
                },
                ir::O_VSEL => {
                    self.lower_vsel(cr, cfg, mf, i, t);
                },
                ir::O_VUNZIP | ir::O_VZIPLO | ir::O_VZIPHI => {
                    self.lower_vunzip_vzip(cr, cfg, mf, i, t);
                },
                ir::O_VEXTRACT | ir::O_VINSERT => {
                    self.lower_vextract_vinsert(cr, cfg, mf, i, t);
                },
                ir::O_VMULW | ir::O_VSUMW | ir::O_VDOT => {
                    self.lower_vmulw_vsumw_vdot(cr, cfg, mf, i, t);
                },
                ir::O_VOP => {
                    self.lower_vop(cr, cfg, mf, i, t);
                },
                ir::O_SECRET | ir::O_PUBLIC => {
                    // Identity barrier: pass through value unchanged.
                    let ty = t.ty;
                    if ty == T_I128 {
                        let (alo, ahi) = self.val_i128(cr, mf, t.a);
                        let (dlo, dhi) = self.ensure_i128(mf, i);
                        self.emit_copy(mf, dlo, alo, false, 8);
                        self.emit_copy(mf, dhi, ahi, false, 8);
                    } else if is_mem_ty(ty) {
                        self.vslot[i as usize] = self.vslot[self.vx(t.a) as usize];
                    } else {
                        let d = self.ensure_vreg(mf, i, ty);
                        let s = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_copy(
                            mf,
                            d,
                            s,
                            is_fp_ty(ty),
                            if in_vreg(ty) {
                                type_bytes(ty, 8) as u8
                            } else {
                                8u8
                            },
                        );
                    }
                },
                ir::O_ASSUME => {},
                _ => {
                    cr.err.format_into("a64vmir_isel: unhandled LIR op {}", op);
                    return false;
                },
            }
            i += 1;
        }
        mf.blocks.index_mut(mblk as usize).hi = mf.insts.len() as u32;
        return true;
    }
}

// ============================================================================
// Public Entry Points: `lower`, `pre_ra_opt`, `build_ra_func`
// ============================================================================

/// Lower the current LIR function in `cr` into virtual-register ARM64 MIR `mf`.
pub(package) fn lower(cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) bool {
    mf.clear();
    let b = cr.b();
    let ni = b.insts.len() as u32;
    let np = b.params.len() as u32;
    let nb_lir = b.blocks.len() as u32;
    let nq = cr.lv.order.len();
    let mut isel = Isel::new(ni, np, nb_lir, b.slots.len());
    isel.has_ret_stores = cr.ret_stores(false);
    cr.plan_clean_z(true);
    isel.entry_has_preds = cr.lv.pat.len() > 1 && cr.lv.pat[1] > cr.lv.pat[0];
    let blk_off: u32 = if isel.entry_has_preds {
        1u32
    } else {
        0u32
    };

    if isel.entry_has_preds {
        let f0 = if cr.lv.freq.len() > 0 {
            (cr.lv.freq[0] >> 10).min(0xFFFFFFFFu64).max(1) as u32
        } else {
            1u32
        };
        mf.blocks.push(
            m::MBlock { lo: 0, hi: 0, succ0: 1, succ1: m::NONE_BLK, freq: f0, loop_depth: 0, flags: 0, lir_blk: NONE },
        );
    }

    // Pre-create MIR blocks in `cr.lv.order` layout order (preserving exact `cr.lv.after` flags).
    for p in 0..nq {
        let lb = cr.lv.order[p];
        isel.blk_to_mir[lb as usize] = p as u32 + blk_off;
        let f64_w = if lb as usize < cr.lv.freq.len() {
            cr.lv.freq[lb as usize]
        } else {
            1u64
        };
        let freq = (f64_w >> 10).min(0xFFFFFFFFu64).max(1) as u32;
        let mut depth: u16 = 0;
        let mut lh = cr.lv.inner[lb as usize];
        for _ in 0..nb_lir {
            if lh == NONE {
                break;
            }
            depth += 1;
            lh = cr.lv.parent[lh as usize];
        }
        let fl: u16 = if cr.shrink && lb as usize < cr.lv.after.len() && cr.lv.after[lb as usize] {
            m::MBF_AFTER
        } else {
            0u16
        };
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: 0,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                freq: freq,
                loop_depth: depth,
                flags: fl,
                lir_blk: lb,
            },
        );
    }

    // Mark single-use foldable comparisons and dead leaves.
    isel.mark_folds(cr);

    // Pre-allocate vregs/slots for all non-entry block parameters so forward/backward edge copies see them.
    for p in 1..nq {
        let lb = cr.lv.order[p];
        let bk = b.blocks[lb as usize];
        for k in 0..bk.param_len {
            let px = ni + bk.param_start + k;
            let ty = b.params[(bk.param_start + k) as usize];
            if ty == T_I128 {
                let _ = isel.ensure_i128(mf, px);
            } else if is_mem_ty(ty) {
                let _ = isel.ensure_slot(cr, px, ty);
            } else {
                let _ = isel.ensure_vreg(mf, px, ty);
            }
        }
    }

    if isel.entry_has_preds {
        isel.cur_mblk = 0;
        isel.in_warm = true;
        mf.blocks.index_mut(0).lo = mf.insts.len() as u32;
        isel.lower_entry(cr, cfg, mf);
        mf.blocks.index_mut(0).hi = mf.insts.len() as u32;
    }

    // Lower each ordered block.
    for p in 0..nq {
        let lb = cr.lv.order[p];
        if !isel.lower_block(cr, cfg, mf, lb, p as u32 + blk_off) {
            return false;
        }
    }

    // Append deferred critical-edge / sparse-switch split blocks.
    for ei in 0..isel.edge_blks.len() {
        let lo = mf.insts.len() as u32;
        let eb = &isel.edge_blks[ei];
        for k in 0..eb.insts.len() {
            mf.insts.push(eb.insts[k]);
        }
        let hi = mf.insts.len() as u32;
        mf.blocks.push(
            m::MBlock {
                lo: lo,
                hi: hi,
                succ0: eb.succ0,
                succ1: eb.succ1,
                freq: eb.freq,
                loop_depth: eb.loop_depth,
                flags: eb.flags,
                lir_blk: NONE,
            },
        );
    }

    // When shrink-wrapping is active, reorder `mf.blocks` so all warm blocks (including warm
    // edge trampolines) precede all `MBF_AFTER` blocks, then split warm-defined vregs crossing
    // into `MBF_AFTER` so `after` blocks can freely allocate CSRs (`x19..x28`, `v8..v15`) while
    // warm blocks remain CSR- and spill-free.
    if cr.shrink {
        // Keep small pure exit blocks (`AI_RET`/`AI_TAILCALL`, no vreg defs) targeted by any warm
        // block in the warm region so `split_shrink_warm_after` clones an `after` copy for `after`
        // predecessors and the warm path exits/tail-calls with zero frame.
        let nb0 = mf.blocks.len();
        let mut warm_pred = Vector::<bool>::new();
        warm_pred.resize_default(nb0);
        for b_i in 0..nb0 {
            if (mf.blocks[b_i].flags & m::MBF_AFTER) != 0 {
                continue;
            }
            let s0 = mf.blocks[b_i].succ0 as usize;
            let s1 = mf.blocks[b_i].succ1 as usize;
            if s0 < nb0 {
                warm_pred[s0] = true;
            }
            if s1 < nb0 {
                warm_pred[s1] = true;
            }
        }
        for b_i in 1..nb0 {
            let bk = mf.blocks[b_i];
            if (bk.flags & m::MBF_AFTER) == 0 || !warm_pred[b_i] || bk.succ0 != m::NONE_BLK || bk.succ1 != m::NONE_BLK || bk.hi < bk.lo || bk.hi - bk.lo > 8 {
                continue;
            }
            let mut has_exit = false;
            let mut has_vdef = false;
            for ci in bk.lo as usize..bk.hi as usize {
                let cins = mf.insts[ci];
                if (cins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                if m::is_vreg(cins.dst) && !(cins.op == m::AI_RAW && (cins.sub & m::RAW_NO_WR) != 0) || m::is_vreg(
                    cins.dst2,
                ) {
                    has_vdef = true;
                }
                if cins.op == m::AI_RET || cins.op == m::AI_TAILCALL {
                    has_exit = true;
                }
            }
            if has_exit && !has_vdef {
                mf.blocks.index_mut(b_i).flags &= ~m::MBF_AFTER;
            }
        }
        partition_shrink_blocks(mf);
        split_shrink_warm_after(mf);
    }

    // Populate `vreg_no_csr` for:
    // 1. 128-bit vector vregs when the function has calls (AAPCS64 `v8..v15` only preserve low 64 bits!).
    // 2. Warm-region vregs when shrink-wrapping is active (`cr.shrink`).
    let nv = mf.nvregs as usize;
    if nv > 0 {
        if mf.has_call {
            for v in 0..nv {
                if mf.vreg_fp[v] && mf.vreg_size[v] == 16 {
                    mf.vreg_no_csr[v] = true;
                }
            }
        }
        if cr.shrink {
            for bi in 0..mf.blocks.len() {
                let bk = mf.blocks[bi];
                if (bk.flags & m::MBF_AFTER) != 0 {
                    continue;
                }
                for ii in bk.lo as usize..bk.hi as usize {
                    let ins = mf.insts[ii];
                    if (ins.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    if m::is_vreg(ins.dst) {
                        mf.vreg_no_csr[(ins.dst - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.dst2) {
                        mf.vreg_no_csr[(ins.dst2 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.src0) {
                        mf.vreg_no_csr[(ins.src0 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.src1) {
                        mf.vreg_no_csr[(ins.src1 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.src2) {
                        mf.vreg_no_csr[(ins.src2 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.base) {
                        mf.vreg_no_csr[(ins.base - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.idx) {
                        mf.vreg_no_csr[(ins.idx - m::VREG_BASE) as usize] = true;
                    }
                }
            }
        }
    }
    return true;
}

const fn rebuild_vreg_defs(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    for v in 0..nv {
        mf.vreg_def[v] = m::NO_REG;
    }
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            let v = (ins.dst - m::VREG_BASE) as usize;
            if v < nv && mf.vreg_def[v] == m::NO_REG {
                mf.vreg_def[v] = i as u32;
            }
        }
        if m::is_vreg(ins.dst2) {
            let v = (ins.dst2 - m::VREG_BASE) as usize;
            if v < nv && mf.vreg_def[v] == m::NO_REG {
                mf.vreg_def[v] = i as u32;
            }
        }
    }
}

fn partition_shrink_blocks(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let mut seen_after = false;
    let mut need_reorder = false;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            seen_after = true;
        } else if seen_after {
            need_reorder = true;
            break;
        }
    }
    if !need_reorder {
        return;
    }
    let mut order = Vector::<u32>::with_capacity(nb);
    let mut remap = Vector::<u32>::new();
    fill(&mut remap, nb, m::NONE_BLK);
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    let mut new_blocks = Vector::<m::MBlock>::with_capacity(nb);
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len());
    for ni in 0..nb {
        let ob = mf.blocks[order[ni] as usize];
        let lo = new_insts.len() as u32;
        for i in ob.lo as usize..ob.hi as usize {
            let mut ins = mf.insts[i];
            if ins.op == m::AI_JMP || ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ {
                if ins.disp >= 0 && ins.disp as usize < nb {
                    ins.disp = remap[ins.disp as usize] as i32;
                }
            }
            new_insts.push(ins);
        }
        let hi = new_insts.len() as u32;
        let s0 = if ob.succ0 as usize < nb {
            remap[ob.succ0 as usize]
        } else {
            ob.succ0
        };
        let s1 = if ob.succ1 as usize < nb {
            remap[ob.succ1 as usize]
        } else {
            ob.succ1
        };
        new_blocks.push(
            m::MBlock {
                lo: lo,
                hi: hi,
                succ0: s0,
                succ1: s1,
                lir_blk: ob.lir_blk,
                freq: ob.freq,
                loop_depth: ob.loop_depth,
                flags: ob.flags,
            },
        );
    }
    for q in 0..mf.jtbls.len() {
        let d = mf.jtbls[q].def_blk;
        if d as usize < nb {
            mf.jtbls.index_mut(q).def_blk = remap[d as usize];
        }
    }
    for k in 0..mf.jt_targets.len() {
        let t = mf.jt_targets[k];
        if t as usize < nb {
            mf.jt_targets[k] = remap[t as usize];
        }
    }
    mf.blocks = new_blocks;
    mf.insts = new_insts;
    rebuild_vreg_defs(mf);
}

fn split_shrink_warm_after(mf: &mut m::MirFn) {
    let mut nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    if nb < 2 || nv == 0 {
        return;
    }
    let mut first_after: usize = nb;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            first_after = b;
            break;
        }
    }
    if first_after == 0 || first_after >= nb {
        return;
    }
    let mut is_entry = Vector::<bool>::new();
    let mut has_after_pred = Vector::<bool>::new();
    fill(&mut is_entry, nb, false);
    fill(&mut has_after_pred, nb, false);
    // Clone small pure warm exit blocks (e.g. tail-call or return blocks targeted from `after`) into `after`
    // so `after` never jumps back into warm code (keeping the warm path 100% frame-free and CSR-free).
    let mut clone_of = Vector::<u32>::new();
    fill(&mut clone_of, first_after, m::NONE_BLK);
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        let tgts: [u32; 2] = [s0, s1];
        for ti in 0..2usize {
            let t = tgts[ti];
            if t == m::NONE_BLK || t as usize >= first_after {
                continue;
            }
            if clone_of[t as usize] == m::NONE_BLK {
                let tbk = mf.blocks[t as usize];
                if tbk.succ0 != m::NONE_BLK || tbk.succ1 != m::NONE_BLK || tbk.hi < tbk.lo || tbk.hi - tbk.lo > 8 {
                    return;
                }
                let mut can_clone = false;
                let mut has_vreg_def = false;
                for ci in tbk.lo as usize..tbk.hi as usize {
                    let cins = mf.insts[ci];
                    if (cins.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    if m::is_vreg(cins.dst) && !(cins.op == m::AI_RAW && (cins.sub & m::RAW_NO_WR) != 0) || m::is_vreg(
                        cins.dst2,
                    ) {
                        has_vreg_def = true;
                    }
                    if cins.op == m::AI_RET || cins.op == m::AI_TAILCALL {
                        can_clone = true;
                    }
                }
                if !can_clone || has_vreg_def {
                    return;
                }
                let clo = mf.insts.len() as u32;
                for ci in tbk.lo as usize..tbk.hi as usize {
                    mf.insts.push(mf.insts[ci]);
                }
                let chi = mf.insts.len() as u32;
                let cidx = mf.blocks.len() as u32;
                mf.blocks.push(
                    m::MBlock {
                        lo: clo,
                        hi: chi,
                        succ0: m::NONE_BLK,
                        succ1: m::NONE_BLK,
                        freq: mf.blocks[b].freq,
                        loop_depth: 0,
                        flags: m::MBF_AFTER,
                        lir_blk: m::NONE_BLK,
                    },
                );
                clone_of[t as usize] = cidx;
                has_after_pred.push(false);
                is_entry.push(false);
            }
            let cidx = clone_of[t as usize];
            if ti == 0 {
                mf.blocks.index_mut(b).succ0 = cidx;
            } else {
                mf.blocks.index_mut(b).succ1 = cidx;
            }
            let blo = mf.blocks[b].lo as usize;
            let bhi = mf.blocks[b].hi as usize;
            for bi in blo..bhi {
                let bins = mf.insts[bi];
                if (bins.fl & m::AIF_DEAD) == 0 && (bins.op == m::AI_JMP || bins.op == m::AI_BCC || bins.op == m::AI_CBZ || bins.op == m::AI_TBZ) && bins.disp == t as i32 {
                    mf.insts.index_mut(bi).disp = cidx as i32;
                }
            }
        }
    }
    nb = mf.blocks.len();
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK {
            if s0 as usize < first_after {
                return;
            }
            has_after_pred[s0 as usize] = true;
        }
        if s1 != m::NONE_BLK {
            if s1 as usize < first_after {
                return;
            }
            has_after_pred[s1 as usize] = true;
        }
    }
    for b in 0..first_after {
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK && s0 as usize >= first_after {
            is_entry[s0 as usize] = true;
        }
        if s1 != m::NONE_BLK && s1 as usize >= first_after {
            is_entry[s1 as usize] = true;
        }
    }
    let mut jtbl_blk = Vector::<u32>::new();
    let mut blk_jtbl = Vector::<u32>::new();
    fill(&mut jtbl_blk, mf.jtbls.len(), m::NONE_BLK);
    fill(&mut blk_jtbl, nb, m::NONE_BLK);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut bi = bk.hi as usize;
        while bi > bk.lo as usize {
            bi -= 1;
            let ins = mf.insts[bi];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                jtbl_blk[ins.imm_idx as usize] = b as u32;
                blk_jtbl[b] = ins.imm_idx;
            }
            break;
        }
    }
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb == m::NONE_BLK {
            continue;
        }
        let jt = mf.jtbls[q];
        let in_warm = jb as usize < first_after;
        if jt.def_blk != m::NONE_BLK {
            let d = jt.def_blk as usize;
            if in_warm {
                if d >= first_after {
                    is_entry[d] = true;
                }
            } else if d < first_after {
                return;
            } else {
                has_after_pred[d] = true;
            }
        }
        for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if in_warm {
                if t >= first_after {
                    is_entry[t] = true;
                }
            } else if t < first_after {
                return;
            } else {
                has_after_pred[t] = true;
            }
        }
    }
    let mut def_warm = Vector::<bool>::new();
    let mut def_warm_non0 = Vector::<bool>::new();
    let mut def_after = Vector::<bool>::new();
    let mut use_after = Vector::<bool>::new();
    fill(&mut def_warm, nv, false);
    fill(&mut def_warm_non0, nv, false);
    fill(&mut def_after, nv, false);
    fill(&mut use_after, nv, false);
    for b in 0..nb {
        let is_a = b >= first_after;
        let bk = mf.blocks[b];
        let mut saw_br = false;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ) && (b != 0 || ins.disp >= 0 && ins.disp as usize >= first_after) {
                saw_br = true;
            }
            if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if is_a {
                    def_after[dv] = true;
                } else {
                    def_warm[dv] = true;
                    if b != 0 || saw_br {
                        def_warm_non0[dv] = true;
                    }
                }
            }
            if m::is_vreg(ins.dst2) {
                let dv = (ins.dst2 - m::VREG_BASE) as usize;
                if is_a {
                    def_after[dv] = true;
                } else {
                    def_warm[dv] = true;
                    if b != 0 || saw_br {
                        def_warm_non0[dv] = true;
                    }
                }
            }
            if is_a {
                if m::is_vreg(ins.src0) {
                    use_after[(ins.src0 - m::VREG_BASE) as usize] = true;
                }
                if m::is_vreg(ins.src1) {
                    use_after[(ins.src1 - m::VREG_BASE) as usize] = true;
                }
                if m::is_vreg(ins.src2) {
                    use_after[(ins.src2 - m::VREG_BASE) as usize] = true;
                }
                if m::is_vreg(ins.base) {
                    use_after[(ins.base - m::VREG_BASE) as usize] = true;
                }
                if m::is_vreg(ins.idx) {
                    use_after[(ins.idx - m::VREG_BASE) as usize] = true;
                }
            }
        }
    }
    let mut warm_has_jtbl = false;
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb != m::NONE_BLK && jb as usize < first_after {
            warm_has_jtbl = true;
            break;
        }
    }
    let mut n_gp: usize = 0;
    let mut n_fp: usize = 0;
    let mut split_id = Vector::<u8>::new();
    fill(&mut split_id, nv, 255u8);
    let mut split_vregs = Vector::<u32>::new();
    for v in 0..nv {
        if def_warm[v] && (!def_after[v] || !warm_has_jtbl && !def_warm_non0[v]) && use_after[v] && !mf.vreg_remat[v] {
            if split_vregs.len() >= 32 {
                return;
            }
            split_id[v] = split_vregs.len() as u8;
            split_vregs.push(v as u32);
            if mf.vreg_fp[v] {
                n_fp += 1;
            } else {
                n_gp += 1;
            }
        }
    }
    if n_gp > 14 || n_fp > 22 {
        return;
    }
    if n_gp + n_fp == 0 {
        mf.shrink_split = true;
        return;
    }
    // Compute exact per-block live-in bitmask of split vregs across `after` blocks.
    let mut use_m = Vector::<u32>::new();
    let mut def_all = Vector::<u32>::new();
    let mut def_pre_br = Vector::<u32>::new();
    let mut br_tgt = Vector::<u32>::new();
    let mut in_mask = Vector::<u32>::new();
    fill(&mut use_m, nb, 0u32);
    fill(&mut def_all, nb, 0u32);
    fill(&mut def_pre_br, nb, 0u32);
    fill(&mut br_tgt, nb, m::NONE_BLK);
    fill(&mut in_mask, nb, 0u32);
    for b in first_after..nb {
        let bk = mf.blocks[b];
        let mut um: u32 = 0;
        let mut dm: u32 = 0;
        let mut dpre: u32 = 0;
        let mut jt: u32 = m::NONE_BLK;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let rds: [u32; 5] = [ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for k in 0..5usize {
                if m::is_vreg(rds[k]) {
                    let sid = split_id[(rds[k] - m::VREG_BASE) as usize];
                    if sid != 255u8 && (dm & 1u32 << sid) == 0 {
                        um |= 1u32 << sid;
                    }
                }
            }
            if (ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ) && jt == m::NONE_BLK {
                jt = ins.disp as u32;
                dpre = dm;
            }
            if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let sid = split_id[(ins.dst - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    dm |= 1u32 << sid;
                }
            }
            if m::is_vreg(ins.dst2) {
                let sid = split_id[(ins.dst2 - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    dm |= 1u32 << sid;
                }
            }
        }
        if jt == m::NONE_BLK {
            dpre = dm;
        }
        use_m[b] = um;
        def_all[b] = dm;
        def_pre_br[b] = dpre;
        br_tgt[b] = jt;
        in_mask[b] = um;
    }
    for _iter in 0..nb + 1 {
        let mut chg = false;
        let mut b = nb;
        while b > first_after {
            b -= 1;
            let s0 = mf.blocks[b].succ0;
            let s1 = mf.blocks[b].succ1;
            let mut out_live: u32 = 0;
            if s0 != m::NONE_BLK && s0 as usize >= first_after {
                let kill = if s0 == br_tgt[b] {
                    def_pre_br[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s0 as usize] & ~kill;
            }
            if s1 != m::NONE_BLK && s1 as usize >= first_after {
                let kill = if s1 == br_tgt[b] {
                    def_pre_br[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s1 as usize] & ~kill;
            }
            if blk_jtbl[b] != m::NONE_BLK {
                let jt = mf.jtbls[blk_jtbl[b] as usize];
                let mut jt_live: u32 = 0;
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize >= first_after {
                    jt_live |= in_mask[jt.def_blk as usize];
                }
                for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t >= first_after {
                        jt_live |= in_mask[t];
                    }
                }
                out_live |= jt_live & ~def_all[b];
            }
            let ni_m = use_m[b] | out_live;
            if ni_m != in_mask[b] {
                in_mask[b] = ni_m;
                chg = true;
            }
        }
        if !chg {
            break;
        }
    }
    // Only split warm vregs that actually live across a call/clobber in `after` (values only used
    // before any call in `after`, e.g. `sub w0, w0, #1; bl f`, stay in their arrival register with zero copy).
    let mut crosses_call: u32 = 0;
    for b in first_after..nb {
        let bk = mf.blocks[b];
        let mut live_m: u32 = 0;
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK && s0 as usize >= first_after {
            live_m |= in_mask[s0 as usize];
        }
        if s1 != m::NONE_BLK && s1 as usize >= first_after {
            live_m |= in_mask[s1 as usize];
        }
        if blk_jtbl[b] != m::NONE_BLK {
            let jt = mf.jtbls[blk_jtbl[b] as usize];
            if jt.def_blk != m::NONE_BLK && jt.def_blk as usize >= first_after {
                live_m |= in_mask[jt.def_blk as usize];
            }
            for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                let t = mf.jt_targets[k as usize] as usize;
                if t >= first_after {
                    live_m |= in_mask[t];
                }
            }
        }
        let mut i = bk.hi as usize;
        while i > bk.lo as usize {
            i -= 1;
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let op = ins.op;
            if op == m::AI_CALL || op == m::AI_INTRIN || op == m::AI_ASM || op == m::AI_MEMCPY || op == m::AI_MEMSET || op == m::AI_MEM_COPY_SLOTS || op == m::AI_VAARG || op == m::AI_ATOMIC || op == m::AI_SYS || op == m::AI_SYMADDR && (ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF) {
                crosses_call |= live_m;
            }
            if m::is_vreg(ins.dst) && !(op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let sid = split_id[(ins.dst - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    live_m &= ~(1u32 << sid);
                }
            }
            if m::is_vreg(ins.dst2) {
                let sid = split_id[(ins.dst2 - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    live_m &= ~(1u32 << sid);
                }
            }
            let rds: [u32; 5] = [ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for k in 0..5usize {
                if m::is_vreg(rds[k]) {
                    let sid = split_id[(rds[k] - m::VREG_BASE) as usize];
                    if sid != 255u8 {
                        live_m |= 1u32 << sid;
                    }
                }
            }
        }
    }
    for b in first_after..nb {
        in_mask[b] &= crosses_call;
    }
    let mut place_mask = Vector::<u32>::new();
    fill(&mut place_mask, nb, 0u32);
    let mut n_place: usize = 0;
    let mut pre_of = Vector::<u32>::new();
    fill(&mut pre_of, nb, m::NONE_BLK);
    let mut need_pre = false;
    for b in first_after..nb {
        if is_entry[b] && in_mask[b] != 0 {
            if has_after_pred[b] {
                need_pre = true;
            } else {
                place_mask[b] = in_mask[b];
            }
            n_place += 1;
        }
    }
    if n_place == 0 {
        mf.shrink_split = true;
        return;
    }
    let mut wb_jmp = Vector::<u32>::new();
    fill(&mut wb_jmp, first_after, m::NONE_BLK);
    if need_pre {
        for b in first_after..nb {
            if is_entry[b] && in_mask[b] != 0 && has_after_pred[b] {
                let p_lo = mf.insts.len() as u32;
                let mut jmp = m::minit(m::AI_JMP, 8);
                jmp.disp = b as i32;
                mf.insts.push(jmp);
                let p_hi = mf.insts.len() as u32;
                let pidx = mf.blocks.len() as u32;
                mf.blocks.push(
                    m::MBlock {
                        lo: p_lo,
                        hi: p_hi,
                        succ0: b as u32,
                        succ1: m::NONE_BLK,
                        lir_blk: m::NONE_BLK,
                        freq: mf.blocks[b].freq,
                        loop_depth: 0,
                        flags: m::MBF_AFTER,
                    },
                );
                place_mask.push(in_mask[b]);
                pre_of[b] = pidx;
            }
        }
        for wb in 0..first_after {
            let s0 = mf.blocks[wb].succ0;
            let s1 = mf.blocks[wb].succ1;
            if s0 != m::NONE_BLK && s0 as usize < pre_of.len() && pre_of[s0 as usize] != m::NONE_BLK {
                let np = pre_of[s0 as usize];
                mf.blocks.index_mut(wb).succ0 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::AIF_DEAD) == 0 && (bins.op == m::AI_JMP || bins.op == m::AI_BCC || bins.op == m::AI_CBZ || bins.op == m::AI_TBZ) && bins.disp == s0 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s0 as usize {
                    wb_jmp[wb] = np;
                }
            }
            if s1 != m::NONE_BLK && s1 as usize < pre_of.len() && pre_of[s1 as usize] != m::NONE_BLK {
                let np = pre_of[s1 as usize];
                mf.blocks.index_mut(wb).succ1 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::AIF_DEAD) == 0 && (bins.op == m::AI_JMP || bins.op == m::AI_BCC || bins.op == m::AI_CBZ || bins.op == m::AI_TBZ) && bins.disp == s1 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s1 as usize {
                    wb_jmp[wb] = np;
                }
            }
        }
        for q in 0..mf.jtbls.len() {
            let jb = jtbl_blk[q];
            if jb != m::NONE_BLK && jb as usize < first_after {
                let jt = mf.jtbls[q];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < pre_of.len() && pre_of[jt.def_blk as usize] != m::NONE_BLK {
                    mf.jtbls.index_mut(q).def_blk = pre_of[jt.def_blk as usize];
                }
                for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t < pre_of.len() && pre_of[t] != m::NONE_BLK {
                        mf.jt_targets[k as usize] = pre_of[t];
                    }
                }
            }
        }
        nb = mf.blocks.len();
    }
    let mut split_map = Vector::<u32>::new();
    fill(&mut split_map, nv, m::NO_REG);
    let mut splits = Vector::<(u32, u32)>::new();
    for s in 0..split_vregs.len() {
        let v = split_vregs[s] as usize;
        if (crosses_call & 1u32 << s as u32) == 0 {
            splits.push((m::NO_REG, m::NO_REG));
            continue;
        }
        let vc = mf.new_vreg(mf.vreg_fp[v], mf.vreg_size[v]);
        split_map[v] = vc;
        splits.push((m::VREG_BASE + v as u32, vc));
    }
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + splits.len() * n_place);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let new_lo = new_insts.len() as u32;
        if place_mask[b] != 0 {
            let pm = place_mask[b];
            let line0 = if bk.lo < bk.hi {
                mf.insts[bk.lo as usize].line_idx
            } else {
                0u32
            };
            for s in 0..splits.len() {
                if (pm & 1u32 << s as u32) == 0 {
                    continue;
                }
                let (vw, vc) = splits[s];
                let vi = (vw - m::VREG_BASE) as usize;
                let fp = mf.vreg_fp[vi];
                let csz = if fp {
                    mf.vreg_size[vi]
                } else {
                    8u8
                };
                let mut cp = m::minit(m::AI_COPY, csz);
                cp.dst = vc;
                cp.src0 = vw;
                cp.line_idx = line0;
                cp.fl = if fp {
                    m::AIF_FP
                } else {
                    0u16
                } | m::AIF_NO_COALESCE;
                new_insts.push(cp);
            }
        }
        let is_a = b >= first_after;
        for i in bk.lo as usize..bk.hi as usize {
            let mut ins = mf.insts[i];
            if is_a && (ins.fl & m::AIF_DEAD) == 0 {
                if m::is_vreg(ins.dst) && (ins.dst - m::VREG_BASE) as usize < nv && split_map[(ins.dst - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.dst = split_map[(ins.dst - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.dst2) && (ins.dst2 - m::VREG_BASE) as usize < nv && split_map[(ins.dst2 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.dst2 = split_map[(ins.dst2 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && split_map[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src0 = split_map[(ins.src0 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.src1) && (ins.src1 - m::VREG_BASE) as usize < nv && split_map[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src1 = split_map[(ins.src1 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.src2) && (ins.src2 - m::VREG_BASE) as usize < nv && split_map[(ins.src2 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src2 = split_map[(ins.src2 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.base) && (ins.base - m::VREG_BASE) as usize < nv && split_map[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.base = split_map[(ins.base - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.idx) && (ins.idx - m::VREG_BASE) as usize < nv && split_map[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.idx = split_map[(ins.idx - m::VREG_BASE) as usize];
                }
            }
            new_insts.push(ins);
        }
        if b < first_after && wb_jmp[b] != m::NONE_BLK {
            let mut jmp = m::minit(m::AI_JMP, 8);
            jmp.disp = wb_jmp[b] as i32;
            new_insts.push(jmp);
        }
        let new_hi = new_insts.len() as u32;
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = new_hi;
    }
    mf.insts = new_insts;
    mf.shrink_split = true;
    rebuild_vreg_defs(mf);
}

/// Pre-RA virtual-register cleanup (dead pure instruction elimination + trivial vreg-to-vreg copy prop).
pub(package) fn pre_ra_opt(mf: &mut m::MirFn, _cfg: &m::MirCfg) {
    let nv = mf.nvregs as usize;
    if nv == 0 || mf.insts.len() == 0 {
        return;
    }
    // Count defs and uses of each vreg.
    let mut defs = Vector::<u32>::new();
    let mut uses = Vector::<u32>::new();
    let mut alias = Vector::<u32>::new();
    defs.resize_default(nv);
    uses.resize_default(nv);
    fill(&mut alias, nv, m::NO_REG);

    let ni = mf.insts.len();
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            defs[(ins.dst - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.dst2) {
            defs[(ins.dst2 - m::VREG_BASE) as usize] += 1;
        }
    }
    // Identify single-def vreg <- single-def vreg full-width copies (`AI_COPY`, same reg class, same size).
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 || ins.op != m::AI_COPY || (ins.fl & m::AIF_NO_COALESCE) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && m::is_vreg(ins.src0) && ins.dst != ins.src0 {
            let dv = (ins.dst - m::VREG_BASE) as usize;
            let sv = (ins.src0 - m::VREG_BASE) as usize;
            let full_w = (ins.fl & m::AIF_FP) != 0 || ins.sz == 8;
            if full_w && defs[dv] == 1 && defs[sv] == 1 && mf.vreg_fp[dv] == mf.vreg_fp[sv] && mf.vreg_size[dv] == mf.vreg_size[sv] && mf.vreg_no_csr[dv] == mf.vreg_no_csr[sv] {
                alias[dv] = ins.src0;
                mf.insts.index_mut(i).fl |= m::AIF_DEAD;
            }
        }
    }
    // Resolve transitive alias chains (bounded).
    for v in 0..nv {
        let mut r = alias[v];
        let mut steps: u32 = 0;
        while m::is_vreg(r) && steps < 16 {
            let nxt = alias[(r - m::VREG_BASE) as usize];
            if nxt == m::NO_REG || nxt == m::VREG_BASE + v as u32 {
                break;
            }
            r = nxt;
            steps += 1;
        }
        alias[v] = r;
    }
    // Rewrite reads through `alias` and count uses.
    for i in 0..ni {
        let mut ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        let mut chg = false;
        if m::is_vreg(ins.src0) && alias[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src0 = alias[(ins.src0 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.src1) && alias[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src1 = alias[(ins.src1 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.src2) && alias[(ins.src2 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src2 = alias[(ins.src2 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.base) && alias[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
            ins.base = alias[(ins.base - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.idx) && alias[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
            ins.idx = alias[(ins.idx - m::VREG_BASE) as usize];
            chg = true;
        }
        if chg {
            mf.insts[i] = ins;
            // Also keep `AI_ASM` operand table in sync if rewritten.
            if ins.op == m::AI_ASM && ins.imm_idx as usize < mf.asms.len() {
                let ma = mf.asms[ins.imm_idx as usize];
                for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
                    let ao = mf.asm_ops[oi];
                    if (ao.kind == 0 || ao.kind == 4) && m::is_vreg(ao.reg) && alias[(ao.reg - m::VREG_BASE) as usize] != m::NO_REG {
                        mf.asm_ops.index_mut(oi).reg = alias[(ao.reg - m::VREG_BASE) as usize];
                    }
                }
            }
        }
        if m::is_vreg(ins.src0) {
            uses[(ins.src0 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.src1) {
            uses[(ins.src1 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.src2) {
            uses[(ins.src2 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.base) {
            uses[(ins.base - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.idx) {
            uses[(ins.idx - m::VREG_BASE) as usize] += 1;
        }
    }
    // Single backward pass: kill pure instructions whose single vreg dst has 0 uses.
    let mut i = ni;
    while i > 0 {
        i -= 1;
        let ins = mf.insts[i];
        if (ins.fl & (m::AIF_DEAD | m::AIF_VOLATILE | m::AIF_WFLAGS)) != 0 {
            continue;
        }
        let pure = ins.op == m::AI_COPY || ins.op == m::AI_MOVI || ins.op == m::AI_FMOVI || ins.op == m::AI_ADROFF || ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF || ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) == 0;
        if pure && m::is_vreg(ins.dst) && ins.dst2 == m::NO_REG && uses[(ins.dst - m::VREG_BASE) as usize] == 0 {
            mf.insts.index_mut(i).fl |= m::AIF_DEAD;
            if m::is_vreg(ins.src0) && uses[(ins.src0 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src0 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.src1) && uses[(ins.src1 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src1 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.src2) && uses[(ins.src2 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src2 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.base) && uses[(ins.base - m::VREG_BASE) as usize] > 0 {
                uses[(ins.base - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.idx) && uses[(ins.idx - m::VREG_BASE) as usize] > 0 {
                uses[(ins.idx - m::VREG_BASE) as usize] -= 1;
            }
        }
    }
    // Pair adjacent non-volatile `AI_LOAD`s (same base/size/class, disp +/- sz, no intervening memory write
    // or base overwrite) into a single `AI_LDP` before RA so both dsts interfere and RA picks valid regs.
    for b in 0..mf.blocks.len() {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let a_ins = mf.insts[i];
            if (a_ins.fl & (m::AIF_DEAD | m::AIF_VOLATILE | m::AIF_NO_LDP | m::AIF_SIGNED)) != 0 || a_ins.op != m::AI_LOAD {
                continue;
            }
            if a_ins.sz != 4 && a_ins.sz != 8 && a_ins.sz != 16 {
                continue;
            }
            if a_ins.base == m::MEM_ARG || a_ins.base == m::MEM_OUT || a_ins.base == m::NO_REG {
                continue;
            }
            if !m::is_vreg(a_ins.dst) || defs[(a_ins.dst - m::VREG_BASE) as usize] != 1 || uses[(a_ins.dst - m::VREG_BASE) as usize] == 0 {
                continue;
            }
            let sz_i = a_ins.sz as i32;
            let lim = (i + 24).min(hi);
            for j in i + 1..lim {
                let b_ins = mf.insts[j];
                if (b_ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                if b_ins.op == m::AI_LOAD && (b_ins.fl & (m::AIF_VOLATILE | m::AIF_NO_LDP | m::AIF_SIGNED)) == 0 && b_ins.base == a_ins.base && b_ins.sz == a_ins.sz && (b_ins.fl & m::AIF_FP) == (a_ins.fl & m::AIF_FP) && m::is_vreg(
                    b_ins.dst,
                ) && defs[(b_ins.dst - m::VREG_BASE) as usize] == 1 && uses[(b_ins.dst - m::VREG_BASE) as usize] > 0 && b_ins.dst != a_ins.dst && b_ins.dst != a_ins.base && a_ins.dst != a_ins.base && (b_ins.disp == a_ins.disp + sz_i || b_ins.disp == a_ins.disp - sz_i) {
                    let lo_d = if a_ins.disp < b_ins.disp {
                        a_ins.disp
                    } else {
                        b_ins.disp
                    };
                    let range_ok = lo_d % sz_i == 0 && lo_d >= -64 * sz_i && lo_d <= 63 * sz_i && (a_ins.base != m::MEM_SP_SLOT || lo_d >= 0);
                    if range_ok {
                        let mut safe = true;
                        for k in i + 1..j {
                            let mid = mf.insts[k];
                            if (mid.fl & m::AIF_DEAD) != 0 {
                                continue;
                            }
                            if mid.dst == b_ins.dst || mid.dst2 == b_ins.dst || mid.src0 == b_ins.dst || mid.src1 == b_ins.dst || mid.src2 == b_ins.dst || mid.base == b_ins.dst || mid.idx == b_ins.dst {
                                safe = false;
                                break;
                            }
                            if mid.dst == a_ins.dst || mid.dst2 == a_ins.dst {
                                safe = false;
                                break;
                            }
                        }
                        if safe {
                            let mut ldp = m::minit(m::AI_LDP, a_ins.sz);
                            ldp.base = a_ins.base;
                            ldp.disp = lo_d;
                            ldp.fl = a_ins.fl & (m::AIF_FP | m::AIF_64) | if (a_ins.fl & m::AIF_FP) == 0 && a_ins.sz == 8 {
                                m::AIF_64
                            } else {
                                0u16
                            };
                            ldp.line_idx = a_ins.line_idx;
                            if a_ins.disp < b_ins.disp {
                                ldp.dst = a_ins.dst;
                                ldp.dst2 = b_ins.dst;
                            } else {
                                ldp.dst = b_ins.dst;
                                ldp.dst2 = a_ins.dst;
                            }
                            mf.insts[i] = ldp;
                            mf.insts.index_mut(j).fl |= m::AIF_DEAD;
                            break;
                        }
                    }
                }
                let opj = b_ins.op;
                if opj == m::AI_STORE || opj == m::AI_STP || opj == m::AI_STORE_IX || opj == m::AI_STORE_SYM || opj == m::AI_MEMCPY || opj == m::AI_MEMSET || opj == m::AI_MEM_COPY_SLOTS || opj == m::AI_CALL || opj == m::AI_TAILCALL || opj == m::AI_ASM || opj == m::AI_INTRIN || opj == m::AI_ATOMIC || opj == m::AI_SYS || opj == m::AI_VASTART || opj == m::AI_VAARG || opj == m::AI_CANARY_ST || opj == m::AI_DIT_ON || opj == m::AI_JMP || opj == m::AI_BCC || opj == m::AI_CBZ || opj == m::AI_TBZ || opj == m::AI_JTBL || opj == m::AI_RET || opj == m::AI_TRAP {
                    break;
                }
                if b_ins.dst == a_ins.base && !(opj == m::AI_RAW && (b_ins.sub & m::RAW_NO_WR) != 0) || b_ins.dst2 == a_ins.base {
                    break;
                }
            }
        }
    }
    rebuild_vreg_defs(mf);
}

// ============================================================================
// Exact `RaFunc` Extraction for 64-Register `greedy_ra` (`build_ra_func`)
// ============================================================================

const fn push_rd(ri: &mut gra::RaInst, r: u32) {
    if m::is_reg_op(r) && ri.nrd < 4 {
        ri.rd[ri.nrd as usize] = r;
        ri.nrd += 1;
    }
}

const fn push_wr(ri: &mut gra::RaInst, r: u32) {
    if m::is_reg_op(r) && ri.nwr < 2 {
        ri.wr[ri.nwr as usize] = r;
        ri.nwr += 1;
    }
}

/// Populate `ra` (`gra::RaFunc`) from `mf` using the exact canonical operand slot order
/// matched by `a64vmir_emit::apply_ra`:
///   wr: `[dst (if is_reg_op && !(AI_RAW && RAW_NO_WR)), dst2 (if is_reg_op)]`
///   rd: `[src0, src1, src2, base, idx]` (each if `is_reg_op`)
pub(package) fn build_ra_func(mf: &m::MirFn, ra: &mut gra::RaFunc) {
    ra.clear();
    ra.nvregs = mf.nvregs;
    ra.vreg_fp.extend_copy(&mf.vreg_fp);
    ra.vreg_remat.extend_copy(&mf.vreg_remat);
    ra.vreg_def.extend_copy(&mf.vreg_def);
    ra.vreg_size.extend_copy(&mf.vreg_size);
    ra.vreg_no_csr.extend_copy(&mf.vreg_no_csr);

    let nb = mf.blocks.len();
    for bi in 0..nb {
        let bk = mf.blocks[bi];
        ra.blocks.push(
            gra::RaBlock {
                lo: bk.lo,
                hi: bk.hi,
                succ0: bk.succ0,
                succ1: bk.succ1,
                freq: bk.freq,
                loop_depth: bk.loop_depth,
                flags: bk.flags,
            },
        );
    }

    let ni = mf.insts.len();
    for i in 0..ni {
        let ins = mf.insts[i];
        let mut ri = gra::RaInst {
            rd: [gra::NO_REG; 4],
            wr: [gra::NO_REG; 2],
            nrd: 0,
            nwr: 0,
            fold_idx: -1,
            fl: 0,
            clob: 0,
            fix_rd: 0,
            fix_wr: 0,
        };
        if (ins.fl & m::AIF_DEAD) != 0 {
            ri.fl |= gra::RAF_DEAD;
            ra.insts.push(ri);
            continue;
        }
        if (ins.fl & m::AIF_TIED) != 0 {
            ri.fl |= gra::RAF_TIED;
        }
        if (ins.fl & m::AIF_FP) != 0 {
            ri.fl |= gra::RAF_FP;
        }
        if (ins.fl & m::AIF_REMAT) != 0 {
            ri.fl |= gra::RAF_REMAT;
        }
        if (ins.fl & m::AIF_VOLATILE) != 0 {
            ri.fl |= gra::RAF_VOLATILE;
        }
        if (ins.fl & m::AIF_WFLAGS) != 0 {
            ri.fl |= gra::RAF_WFLAGS;
        }
        if (ins.fl & m::AIF_RFLAGS) != 0 {
            ri.fl |= gra::RAF_RFLAGS;
        }
        if (ins.fl & m::AIF_NO_COALESCE) != 0 {
            ri.fl |= gra::RAF_NO_COALESCE;
        }
        if (ins.fl & m::AIF_EARLY_CLOB) != 0 {
            ri.fl |= gra::RAF_EARLY_CLOB;
        }

        // Canonical operand slots (exact match with `a64vmir_emit::apply_ra`).
        if m::is_reg_op(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            push_wr(&mut ri, ins.dst);
        }
        if m::is_reg_op(ins.dst2) {
            push_wr(&mut ri, ins.dst2);
        }
        push_rd(&mut ri, ins.src0);
        push_rd(&mut ri, ins.src1);
        push_rd(&mut ri, ins.src2);
        push_rd(&mut ri, ins.base);
        push_rd(&mut ri, ins.idx);

        // Opcode-specific flags, fixed masks, and clobbers.
        switch ins.op {
            m::AI_COPY => {
                if (ins.fl & m::AIF_NO_COALESCE) == 0 {
                    ri.fl |= gra::RAF_COPY;
                }
            },
            m::AI_JMP | m::AI_BCC | m::AI_CBZ | m::AI_TBZ | m::AI_TRAP => {
                ri.fl |= gra::RAF_BRANCH;
            },
            m::AI_JTBL => {
                ri.fl |= gra::RAF_BRANCH;
                ri.clob |= bit(a::IP0) | bit(a::IP1);
            },
            m::AI_CALL | m::AI_TAILCALL => {
                ri.fl |= gra::RAF_CALL;
                if ins.op == m::AI_TAILCALL {
                    ri.fl |= gra::RAF_BRANCH;
                }
                let mc = mf.calls[ins.imm_idx as usize];
                ri.fix_rd = mc.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mc.ret_mask & gra::PHYS_MASK;
                ri.clob = mc.clob_mask | mc.arg_mask | mc.ret_mask;
            },
            m::AI_RET => {
                ri.fl |= gra::RAF_BRANCH;
                let rm = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize < mf.imm_pool.len() {
                    mf.imm_pool[ins.imm_idx as usize] as u64
                } else {
                    mf.ret_mask
                };
                ri.fix_rd = rm & gra::PHYS_MASK;
                ri.clob = rm;
            },
            m::AI_SYMADDR => {
                if ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF {
                    ri.clob |= bit(0) | bit(a::IP0) | bit(a::IP1) | bit(a::LR);
                }
            },
            m::AI_MEMCPY | m::AI_MEMSET | m::AI_MEM_COPY_SLOTS | m::AI_VAARG => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob |= bit(a::IP0) | bit(a::IP1) | bit(m::FP_BASE + 30) | bit(m::FP_BASE + 31);
            },
            m::AI_LD3 => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.fix_wr |= bit(m::FP_BASE) | bit(m::FP_BASE + 1) | bit(m::FP_BASE + 2);
                ri.clob |= ri.fix_wr;
            },
            m::AI_INTRIN => {
                ri.fl |= gra::RAF_VOLATILE;
                let mi = mf.intrins[ins.imm_idx as usize];
                ri.fix_rd = mi.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mi.ret_mask & gra::PHYS_MASK;
                ri.clob = mi.clob_mask | mi.arg_mask | mi.ret_mask;
            },
            m::AI_ASM => {
                ri.fl |= gra::RAF_VOLATILE;
                let ma = mf.asms[ins.imm_idx as usize];
                let mut frd: u64 = 0;
                let mut fwr: u64 = 0;
                for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
                    let ao = mf.asm_ops[oi];
                    if m::is_phys(ao.reg) {
                        if ao.kind == 0 || ao.kind == 2 || ao.kind == 4 {
                            frd |= bit(ao.reg);
                        }
                        if ao.kind == 1 || ao.kind == 2 {
                            fwr |= bit(ao.reg);
                        }
                    }
                }
                ri.fix_rd = frd;
                ri.fix_wr = fwr;
                ri.clob = ma.clob_mask | frd | fwr;
            },
            m::AI_ATOMIC | m::AI_FENCE | m::AI_SYS | m::AI_VASTART | m::AI_CANARY_ST | m::AI_CANARY_CHK | m::AI_DIT_ON | m::AI_DIT_OFF | m::AI_MASKED_MEM => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob |= bit(a::IP0) | bit(a::IP1);
            },
            _ => {},
        }
        ra.insts.push(ri);
    }

    // Export jump-table extra successors so `greedy_ra` liveness sees all switch targets.
    if mf.jtbls.len() != 0 {
        ra.extra_succ_off.reserve(nb);
        ra.extra_succ_len.reserve(nb);
        let mut seen = Vector::<bool>::new();
        seen.resize_default(nb);
        for bi in 0..nb {
            let off = ra.extra_succs.len() as u32;
            let bk = mf.blocks[bi];
            if bk.hi > bk.lo {
                let last = mf.insts[bk.hi as usize - 1];
                if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                    let jt = mf.jtbls[last.imm_idx as usize];
                    let tlo = jt.tgt_off as usize;
                    let thi = tlo + jt.tgt_len as usize;
                    for k in tlo..thi {
                        let tg = mf.jt_targets[k];
                        if tg != m::NONE_BLK && tg as usize < nb && !seen[tg as usize] {
                            seen[tg as usize] = true;
                            ra.extra_succs.push(tg);
                        }
                    }
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && !seen[jt.def_blk as usize] {
                        seen[jt.def_blk as usize] = true;
                        ra.extra_succs.push(jt.def_blk);
                    }
                    for k in off as usize..ra.extra_succs.len() {
                        seen[ra.extra_succs[k] as usize] = false;
                    }
                }
            }
            let len = ra.extra_succs.len() as u32 - off;
            ra.extra_succ_off.push(off);
            ra.extra_succ_len.push(len);
        }
    }
}
