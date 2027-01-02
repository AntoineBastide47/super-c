// Machine-level LIR data model shared by lowering, optimizer passes, verifier, text codecs, and
// native backends. Represents SSA with block parameters (no phis), machine scalar/vector types,
// dense 16-byte instructions, and flat u32/u64 pools above the C ABI. Bodies reference package
// symbols and messages indirectly through body-local tables so moving a body rewrites only those.
import ast::ast as ast;
import ir::core as core;
import utils::names as nm;

/// SSA value handle: instruction index, `VFLAG | i` for a checked op's `i8` overflow flag,
/// `VPARAM | k` for block parameter `k`, or `VNONE` for absent operands.
pub(package) type Value = u32;
pub(package) const VNONE: Value = 0xFFFFFFFF;
pub(package) const VPARAM: Value = 0x80000000;
pub(package) const VFLAG: Value = 0x40000000;

/// Machine type tag: untyped integers (sign is on the opcode), target-width `T_PTR`, or vectors
/// encoded as `T_VEC | (elem << 3) | log2(lanes)` for 2..=64 lanes.
pub(package) const T_NONE: u8 = 0;
pub(package) const T_I8: u8 = 1;
pub(package) const T_I16: u8 = 2;
pub(package) const T_I32: u8 = 3;
pub(package) const T_I64: u8 = 4;
pub(package) const T_I128: u8 = 5;
pub(package) const T_F32: u8 = 6;
pub(package) const T_F64: u8 = 7;
pub(package) const T_PTR: u8 = 8;
pub(package) const T_VEC: u8 = 0x40;
pub(package) const ELEM_F32: u8 = 4;
pub(package) const ELEM_F64: u8 = 5;

pub(package) const fn vec_type(t: u8, lanes: u32) u8 {
    let e = if t == T_F32 {
        ELEM_F32
    } else if t == T_F64 {
        ELEM_F64
    } else {
        t - T_I8
    };
    return T_VEC | e << 3 | lanes.trailing_zeros() as u8;
}

pub(package) const fn is_vec(t: u8) bool {
    return (t & T_VEC) != 0;
}

pub(package) const fn is_int(t: u8) bool {
    return t >= T_I8 && t <= T_I128;
}

pub(package) const fn is_float(t: u8) bool {
    return t == T_F32 || t == T_F64;
}

pub(package) const fn float_like(t: u8) bool {
    return is_float(t) || is_vec(t) && is_float(lane_type(t));
}

pub(package) const fn lanes(t: u8) u32 {
    return 1u32 << (t & 7) as u32;
}

pub(package) const fn lane_type(t: u8) u8 {
    let e = t >> 3 & 7;
    if e == ELEM_F32 {
        return T_F32;
    }
    if e == ELEM_F64 {
        return T_F64;
    }
    return T_I8 + e;
}

pub(package) fn splat_words(b: &mut Body, vt: u8, x: u64) (u32, u32) {
    let lb = type_bits(lane_type(vt), 8);
    let n = lanes(vt);
    let nw = (n * lb + 63) / 64;
    let w = b.words.len() as u32;
    b.words.resize_default(b.words.len() + nw as usize);
    let mut lv = x;
    if lb < 64 {
        lv &= (1u64 << lb as u64) - 1;
    }
    for k in 0..n {
        let bit = (k * lb) as u64;
        let at = (w as u64 + bit / 64) as usize;
        b.words[at] = b.words[at] | lv << bit % 64;
    }
    return (w, nw);
}

@inline
pub(package) const fn splat_of(b: &Body, v: Value) Option<u64> {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let t = b.insts[v as usize];
    if !is_vec(t.ty) || !is_int(lane_type(t.ty)) {
        return None;
    }
    let lb = type_bits(lane_type(t.ty), 8) as u64;
    let lm = if lb == 64 {
        ~0u64
    } else {
        (1u64 << lb) - 1
    };
    if t.op == O_SPLAT {
        let c = t.a;
        if c == VNONE || (c & (VPARAM | VFLAG)) != 0 || b.insts[c as usize].op != O_ICONST {
            return None;
        }
        return Some((b.insts[c as usize].b as u64 << 32 | b.insts[c as usize].a as u64) & lm);
    }
    if t.op != O_WCONST {
        return None;
    }
    let x = b.words[t.a as usize] & lm;
    for q in 1..lanes(t.ty) as u64 {
        let bit = q * lb;
        if (b.words[t.a as usize + (bit / 64) as usize] >> bit % 64 & lm) != x {
            return None;
        }
    }
    return Some(x);
}

@inline
pub(package) const fn type_align(t: u8, ptr: u32) u32 {
    let n = type_bytes(t, ptr);
    return ast::pick(is_vec(t) && n > 16, 16, n);
}

@always_inline
pub(package) const fn type_bytes(t: u8, ptr: u32) u32 {
    if t < T_PTR {
        return (0x0804100804020100u64 >> (t as u64 << 3) & 0xFF) as u32;
    }
    if t == T_PTR {
        return ptr;
    }
    let e = (t >> 3 & 7) as u32;
    let lane = if e >= ELEM_F32 as u32 {
        e - 2
    } else {
        e
    };
    return 1u32 << lane + (t & 7) as u32;
}

@always_inline
pub(package) const fn type_bits(t: u8, ptr: u32) u32 {
    return type_bytes(t, ptr) * 8;
}

pub(package) const F_NONE: u8 = 0;
pub(package) const F_IMM: u8 = 1;
pub(package) const F_WIDE: u8 = 2;
pub(package) const F_SYM: u8 = 3;
pub(package) const F_SLOT: u8 = 4;
pub(package) const F_UN: u8 = 5;
pub(package) const F_BIN: u8 = 6;
pub(package) const F_CMP: u8 = 7;
pub(package) const F_TRI: u8 = 8;
pub(package) const F_PTRADD: u8 = 9;
pub(package) const F_LOAD: u8 = 10;
pub(package) const F_STORE: u8 = 11;
pub(package) const F_CALL: u8 = 12;
pub(package) const F_CALLIND: u8 = 13;
pub(package) const F_VOP: u8 = 14;
pub(package) const F_JMP: u8 = 15;
pub(package) const F_BR: u8 = 16;
pub(package) const F_SWITCH: u8 = 17;
pub(package) const F_RET: u8 = 18;
pub(package) const F_PANIC: u8 = 19;
pub(package) const F_OVF: u8 = 20;
pub(package) const F_ASM: u8 = 21;
pub(package) const F_SYS: u8 = 22;

pub(package) const O_ICONST: u8 = 1;
pub(package) const O_FCONST: u8 = 2;
pub(package) const O_WCONST: u8 = 3;
pub(package) const O_SYMADDR: u8 = 4;
pub(package) const O_SLOTADDR: u8 = 5;
pub(package) const O_ADD: u8 = 6;
pub(package) const O_SUB: u8 = 7;
pub(package) const O_MUL: u8 = 8;
pub(package) const O_SDIV: u8 = 9;
pub(package) const O_UDIV: u8 = 10;
pub(package) const O_SREM: u8 = 11;
pub(package) const O_UREM: u8 = 12;
pub(package) const O_AND: u8 = 13;
pub(package) const O_OR: u8 = 14;
pub(package) const O_XOR: u8 = 15;
pub(package) const O_SHL: u8 = 16;
pub(package) const O_LSHR: u8 = 17;
pub(package) const O_ASHR: u8 = 18;
pub(package) const O_NEG: u8 = 19;
pub(package) const O_NOT: u8 = 20;
pub(package) const O_ADDO: u8 = 21;
pub(package) const O_SUBO: u8 = 22;
pub(package) const O_MULO: u8 = 23;
pub(package) const O_ICMP: u8 = 24;
pub(package) const O_FCMP: u8 = 25;
pub(package) const O_FADD: u8 = 26;
pub(package) const O_FSUB: u8 = 27;
pub(package) const O_FMUL: u8 = 28;
pub(package) const O_FDIV: u8 = 29;
pub(package) const O_FNEG: u8 = 30;
pub(package) const O_SEXT: u8 = 31;
pub(package) const O_ZEXT: u8 = 32;
pub(package) const O_TRUNC: u8 = 33;
pub(package) const O_FPEXT: u8 = 34;
pub(package) const O_FPTRUNC: u8 = 35;
pub(package) const O_FPTOSI: u8 = 36;
pub(package) const O_FPTOUI: u8 = 37;
pub(package) const O_SITOFP: u8 = 38;
pub(package) const O_UITOFP: u8 = 39;
pub(package) const O_BITCAST: u8 = 40;
pub(package) const O_PTRTOINT: u8 = 41;
pub(package) const O_INTTOPTR: u8 = 42;
pub(package) const O_PTRADD: u8 = 43;
pub(package) const O_LOAD: u8 = 44;
pub(package) const O_STORE: u8 = 45;
pub(package) const O_MEMCPY: u8 = 46;
pub(package) const O_MEMSET: u8 = 47;
pub(package) const O_ALOAD: u8 = 48;
pub(package) const O_ASTORE: u8 = 49;
pub(package) const O_ARMW: u8 = 50;
pub(package) const O_ACAS: u8 = 51;
pub(package) const O_FENCE: u8 = 52;
pub(package) const O_SELECT: u8 = 53;
pub(package) const O_RETADDR: u8 = 54;
pub(package) const O_CALL: u8 = 55;
pub(package) const O_CALLIND: u8 = 56;
pub(package) const O_VOP: u8 = 57;
pub(package) const O_VASTART: u8 = 58;
pub(package) const O_VAARG: u8 = 59;
pub(package) const O_VAEND: u8 = 60;
pub(package) const O_JMP: u8 = 61;
pub(package) const O_BR: u8 = 62;
pub(package) const O_SWITCH: u8 = 63;
pub(package) const O_RET: u8 = 64;
pub(package) const O_PANIC: u8 = 65;
pub(package) const O_UNREACHABLE: u8 = 66;
pub(package) const O_CLZ: u8 = 67;
pub(package) const O_CTZ: u8 = 68;
pub(package) const O_POPCNT: u8 = 69;
pub(package) const O_ASM: u8 = 70;
pub(package) const O_FMA: u8 = 71;
pub(package) const O_SYS: u8 = 72;
pub(package) const O_MULHU: u8 = 73;
pub(package) const O_SPLAT: u8 = 74;
pub(package) const O_VCMP: u8 = 75;
pub(package) const O_VSEL: u8 = 76;
pub(package) const O_VUNZIP: u8 = 77;
pub(package) const O_HTOF: u8 = 78;
pub(package) const O_FTOH: u8 = 79;
pub(package) const O_FSQRT: u8 = 80;
pub(package) const O_VZIPLO: u8 = 81;
pub(package) const O_VZIPHI: u8 = 82;
pub(package) const O_VEXTRACT: u8 = 83;
pub(package) const O_VINSERT: u8 = 84;
pub(package) const O_MULHS: u8 = 85;
pub(package) const O_BSWAP: u8 = 86;
pub(package) const O_BITREV: u8 = 87;
pub(package) const O_VSUMW: u8 = 88;
pub(package) const O_VMULW: u8 = 89;
pub(package) const O_SECRET: u8 = 90;
pub(package) const O_PUBLIC: u8 = 91;
pub(package) const O_VDOT: u8 = 92;
pub(package) const O_ASSUME: u8 = 93;
pub(package) const OP_COUNT: u8 = 94;

/// Static opcode descriptor returned by [`op_info`]: textual mnemonic and operand form (`F_*`).
pub(package) struct OpInfo {
    pub(package) name: str<'static>,
    pub(package) form: u8,
}

const OPS_BASE: [OpInfo; 94] = [
    OpInfo { name: "", form: F_NONE },
    OpInfo { name: "iconst", form: F_IMM },
    OpInfo { name: "fconst", form: F_IMM },
    OpInfo { name: "wconst", form: F_WIDE },
    OpInfo { name: "symaddr", form: F_SYM },
    OpInfo { name: "slotaddr", form: F_SLOT },
    OpInfo { name: "add", form: F_BIN },
    OpInfo { name: "sub", form: F_BIN },
    OpInfo { name: "mul", form: F_BIN },
    OpInfo { name: "sdiv", form: F_BIN },
    OpInfo { name: "udiv", form: F_BIN },
    OpInfo { name: "srem", form: F_BIN },
    OpInfo { name: "urem", form: F_BIN },
    OpInfo { name: "and", form: F_BIN },
    OpInfo { name: "or", form: F_BIN },
    OpInfo { name: "xor", form: F_BIN },
    OpInfo { name: "shl", form: F_BIN },
    OpInfo { name: "lshr", form: F_BIN },
    OpInfo { name: "ashr", form: F_BIN },
    OpInfo { name: "neg", form: F_UN },
    OpInfo { name: "not", form: F_UN },
    OpInfo { name: "addo", form: F_OVF },
    OpInfo { name: "subo", form: F_OVF },
    OpInfo { name: "mulo", form: F_OVF },
    OpInfo { name: "icmp", form: F_CMP },
    OpInfo { name: "fcmp", form: F_CMP },
    OpInfo { name: "fadd", form: F_BIN },
    OpInfo { name: "fsub", form: F_BIN },
    OpInfo { name: "fmul", form: F_BIN },
    OpInfo { name: "fdiv", form: F_BIN },
    OpInfo { name: "fneg", form: F_UN },
    OpInfo { name: "sext", form: F_UN },
    OpInfo { name: "zext", form: F_UN },
    OpInfo { name: "trunc", form: F_UN },
    OpInfo { name: "fpext", form: F_UN },
    OpInfo { name: "fptrunc", form: F_UN },
    OpInfo { name: "fptosi", form: F_UN },
    OpInfo { name: "fptoui", form: F_UN },
    OpInfo { name: "sitofp", form: F_UN },
    OpInfo { name: "uitofp", form: F_UN },
    OpInfo { name: "bitcast", form: F_UN },
    OpInfo { name: "ptrtoint", form: F_UN },
    OpInfo { name: "inttoptr", form: F_UN },
    OpInfo { name: "ptradd", form: F_PTRADD },
    OpInfo { name: "load", form: F_LOAD },
    OpInfo { name: "store", form: F_STORE },
    OpInfo { name: "memcpy", form: F_TRI },
    OpInfo { name: "memset", form: F_TRI },
    OpInfo { name: "aload", form: F_LOAD },
    OpInfo { name: "astore", form: F_STORE },
    OpInfo { name: "armw", form: F_STORE },
    OpInfo { name: "acas", form: F_TRI },
    OpInfo { name: "fence", form: F_NONE },
    OpInfo { name: "select", form: F_TRI },
    OpInfo { name: "retaddr", form: F_NONE },
    OpInfo { name: "call", form: F_CALL },
    OpInfo { name: "call.ind", form: F_CALLIND },
    OpInfo { name: "vop", form: F_VOP },
    OpInfo { name: "vastart", form: F_UN },
    OpInfo { name: "vaarg", form: F_UN },
    OpInfo { name: "vaend", form: F_UN },
    OpInfo { name: "jmp", form: F_JMP },
    OpInfo { name: "br", form: F_BR },
    OpInfo { name: "switch", form: F_SWITCH },
    OpInfo { name: "ret", form: F_RET },
    OpInfo { name: "panic", form: F_PANIC },
    OpInfo { name: "unreachable", form: F_NONE },
    OpInfo { name: "clz", form: F_UN },
    OpInfo { name: "ctz", form: F_UN },
    OpInfo { name: "popcnt", form: F_UN },
    OpInfo { name: "asm", form: F_ASM },
    OpInfo { name: "fma", form: F_TRI },
    OpInfo { name: "sys", form: F_SYS },
    OpInfo { name: "mulhu", form: F_BIN },
    OpInfo { name: "splat", form: F_UN },
    OpInfo { name: "vcmp", form: F_CMP },
    OpInfo { name: "vsel", form: F_TRI },
    OpInfo { name: "vunzip", form: F_BIN },
    OpInfo { name: "htof", form: F_UN },
    OpInfo { name: "ftoh", form: F_UN },
    OpInfo { name: "fsqrt", form: F_UN },
    OpInfo { name: "vziplo", form: F_BIN },
    OpInfo { name: "vziphi", form: F_BIN },
    OpInfo { name: "vextract", form: F_UN },
    OpInfo { name: "vinsert", form: F_BIN },
    OpInfo { name: "mulhs", form: F_BIN },
    OpInfo { name: "bswap", form: F_UN },
    OpInfo { name: "bitrev", form: F_UN },
    OpInfo { name: "vsumw", form: F_BIN },
    OpInfo { name: "vmulw", form: F_BIN },
    OpInfo { name: "secret", form: F_UN },
    OpInfo { name: "public", form: F_UN },
    OpInfo { name: "vdot", form: F_TRI },
    OpInfo { name: "assume", form: F_UN },
];

const fn ops_table() [OpInfo; 256] {
    let mut t = [OpInfo { name: "", form: F_NONE }; 256];
    let base: []OpInfo = OPS_BASE;
    for i in 0..base.len() {
        t[i] = base[i];
    }
    return t;
}

pub(package) const OPS: [OpInfo; 256] = ops_table();

const fn op_forms_table() [u8; 256] {
    let mut t = [F_NONE; 256];
    let base: []OpInfo = OPS_BASE;
    for i in 0..base.len() {
        t[i] = base[i].form;
    }
    return t;
}

pub(package) const OP_FORMS: [u8; 256] = op_forms_table();

pub(package) const fn small_bytes(b: &Body, v: Value) bool {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_AND {
        return false;
    }
    let t = b.insts[v as usize];
    let k = splat_of(b, t.b).or(splat_of(b, t.a));
    return k.is_some() && k.unwrap() < 16;
}

pub(package) fn lane_mask(b: &Body, v: Value, depth: u32) bool {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_VCMP {
        return true;
    }
    if depth == 0 {
        return false;
    }
    if (t.op == O_SEXT || t.op == O_TRUNC || t.op == O_NOT) && is_vec(t.ty) {
        return lane_mask(b, t.a, depth - 1);
    }
    if t.op == O_VUNZIP && is_vec(t.ty) {
        return lane_mask(b, t.a, depth - 1) && lane_mask(b, t.b, depth - 1);
    }
    if t.op == O_BITCAST && is_vec(t.ty) && is_int(lane_type(t.ty)) {
        let st = b.type_of(t.a);
        if is_vec(st) && is_int(lane_type(st)) && type_bytes(lane_type(st), 8) % type_bytes(lane_type(t.ty), 8) == 0 && lane_mask(
            b,
            t.a,
            depth - 1,
        ) {
            return true;
        }
    }
    if t.op == O_BITCAST && is_vec(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
        let z = b.insts[t.a as usize];
        return (z.op == O_VZIPLO || z.op == O_VZIPHI) && z.a == z.b && is_vec(z.ty) && type_bytes(lane_type(t.ty), 8) == 2 * type_bytes(
            lane_type(z.ty),
            8,
        ) && lane_mask(b, z.a, depth - 1);
    }
    return (t.op == O_AND || t.op == O_OR || t.op == O_XOR) && lane_mask(b, t.a, depth - 1) && lane_mask(
        b,
        t.b,
        depth - 1,
    );
}

pub(package) const fn bits_mask(b: &Body, v: Value) Value {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return VNONE;
    }
    let t = b.insts[v as usize];
    if t.op != O_VOP || t.b != 1 || (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_REDUCE_ADD as u32 {
        return VNONE;
    }
    let a = b.pool[t.a as usize];
    if (a & (VPARAM | VFLAG)) != 0 || b.insts[a as usize].op != O_AND {
        return VNONE;
    }
    let at = b.insts[a as usize];
    let wt = at.ty;
    let n = lanes(wt);
    let w = type_bytes(lane_type(wt), 8);
    let mut words: [u64; 8] = [0; 8];
    if n * w % 8 != 0 || !vec_words(b, at.b, wt, &mut words) || !lane_mask(b, at.a, 4) {
        return VNONE;
    }
    let per = 8 / w;
    for qw in 0..n * w / 8 {
        let mut word: u64 = 0;
        for l in 0..per {
            word |= 1u64 << (qw * per + l) as u64 << (8 * w * l) as u64;
        }
        if words[qw as usize] != word {
            return VNONE;
        }
    }
    return at.a;
}

pub(package) const fn vec_words(b: &Body, v0: Value, vt: u8, out: &mut [u64; 8]) bool {
    let nb = type_bytes(vt, 8);
    let nw = nb / 8;
    let mut v = v0;
    for _ in 0..4u32 {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let t0 = b.insts[v as usize];
        if t0.op == O_BITCAST && is_vec(b.type_of(t0.a)) && type_bytes(b.type_of(t0.a), 8) == nb {
            v = t0.a;
            continue;
        }
        break;
    }
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_WCONST && t.b == nw {
        for q in 0..nw {
            out[q as usize] = b.words[(t.a + q) as usize];
        }
        return true;
    }
    if t.op != O_SPLAT || !is_vec(t.ty) || type_bytes(t.ty, 8) != nb {
        return false;
    }
    let mut cv: u64 = 0;
    if let Some(c) = int_bits(b, t.a) {
        cv = c;
    } else {
        if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_FCONST {
            let fa = b.insts[t.a as usize];
            cv = fa.b as u64 << 32 | fa.a as u64;
        } else {
            return false;
        }
    }
    let bits = 8 * type_bytes(lane_type(t.ty), 8);
    let mut w: u64 = 0;
    for l in 0..64 / bits {
        w |= trunc_bits(cv, bits) << (l * bits) as u64;
    }
    for q in 0..nw {
        out[q as usize] = w;
    }
    return true;
}

pub(package) const fn mask_cmp(b: &Body, m: Value) Option<(u16, Value, Value)>
    panics if true
    ensures |r| r.is_none() || m as int < b.insts.view().len()
{
    if (m & (VPARAM | VFLAG)) != 0 || m == VNONE {
        return None;
    }
    return mask_cmp_of(b, b.insts[m as usize]);
}

pub(package) const fn mask_cmp_of(b: &Body, t: Inst) Option<(u16, Value, Value)> {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || t.b != 2 || t.c != VNONE || code < core::OP_SIMD + core::SIMD_CMP_EQ as u32 || code > core::OP_SIMD + core::SIMD_CMP_GE as u32 {
        return None;
    }
    let p = b.pool[t.a as usize];
    let q = b.pool[(t.a + 1) as usize];
    let tp = b.type_of(p);
    if !is_vec(tp) || b.type_of(q) != tp || is_vec(t.ty) {
        return None;
    }
    let lt = lane_type(tp);
    let c = simd_cond((code - core::OP_SIMD) as u8, (t.aux & VOP_SIGNED) != 0, is_float(lt));
    if !vcmp_ok(c, lt) {
        return None;
    }
    return Some((c, p, q));
}

pub(package) const fn zero_vec(b: &Body, v: Value) bool
    panics if true
    ensures |r| !r || v as int < b.insts.view().len()
{
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_SPLAT {
        return int_bits(b, t.a).unwrap_or(1) == 0;
    }
    if t.op != O_WCONST {
        return false;
    }
    for k in t.a..t.a + t.b {
        if b.words[k as usize] != 0 {
            return false;
        }
    }
    return true;
}

/// Whether `t` is a predicated `O_VOP` (`VOP_PRED` or a masked, compress, or expand SIMD op).
pub(package) const fn vop_is_pred(t: Inst) bool {
    if t.op != O_VOP {
        return false;
    }
    if (t.aux & VOP_PRED) != 0 {
        return true;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    return c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR || c == core::SIMD_LOAD_MASKED || c == core::SIMD_STORE_MASKED || c == core::SIMD_COMPRESS || c == core::SIMD_COMPRESS_STORE || c == core::SIMD_EXPAND;
}

pub(package) const fn pred_mask_max(b: &Body, t: Inst, max_bytes: u32) (u16, Value, Value) {
    let code = (t.aux & VOP_CODE) as u32;
    let ld = code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32;
    if t.op != O_VOP || t.b != 3 || !ld && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 {
        return (C_COUNT, VNONE, VNONE);
    }
    let vt = if ld {
        t.ty
    } else {
        b.type_of(b.pool[(t.a + 2) as usize])
    };
    if !is_vec(vt) || type_bytes(vt, 8) > max_bytes {
        return (C_COUNT, VNONE, VNONE);
    }
    let mut x = b.pool[(t.a + 1) as usize];
    let mut kept: u32 = 64;
    for _ in 0..6 {
        if (x & (VPARAM | VFLAG)) == 0 && x != VNONE && (b.insts[x as usize].op == O_ZEXT || b.insts[x as usize].op == O_TRUNC) {
            if b.insts[x as usize].op == O_TRUNC {
                kept = kept.min(type_bits(b.insts[x as usize].ty, 8));
            }
            x = b.insts[x as usize].a;
        }
    }
    if kept < lanes(vt) {
        return (C_COUNT, VNONE, VNONE);
    }
    let same = |u: u8| lanes(u) == lanes(vt) && type_bytes(lane_type(u), 8) == type_bytes(lane_type(vt), 8);
    let mc = mask_cmp(b, x);
    if mc.is_some() {
        let (c, p, q) = mc.unwrap();
        let ok = c <= C_UGE || c == C_OEQ || c == C_UNE || c >= C_OLT && c <= C_OGE;
        if ok && same(b.type_of(p)) && (!ld || zero_vec(b, b.pool[(t.a + 2) as usize])) {
            return (c, p, q);
        }
        return (C_COUNT, VNONE, VNONE);
    }
    let v = bits_mask(b, x);
    if v == VNONE || !same(b.type_of(v)) {
        return (C_COUNT, VNONE, VNONE);
    }
    return (C_COUNT, v, VNONE);
}

pub(package) const fn pred_mask(b: &Body, t: Inst) (u16, Value, Value) {
    return pred_mask_max(b, t, 16);
}

pub(package) const fn simd_cond(c: u8, sg: bool, fl: bool) u16 {
    let k = (c - core::SIMD_CMP_EQ) as usize;
    let f: [u16; 6] = [C_OEQ, C_UNE, C_OLT, C_OLE, C_OGT, C_OGE];
    let s: [u16; 6] = [C_EQ, C_NE, C_SLT, C_SLE, C_SGT, C_SGE];
    let u: [u16; 6] = [C_EQ, C_NE, C_ULT, C_ULE, C_UGT, C_UGE];
    return if fl {
        f[k]
    } else if sg {
        s[k]
    } else {
        u[k]
    };
}

pub(package) const fn mask_type(t: u8) u8 {
    return T_VEC | type_bytes(lane_type(t), 8).trailing_zeros() as u8 << 3 | t & 7;
}

pub(package) const fn vcmp_ok(c: u16, lt: u8) bool {
    return if is_float(lt) {
        c == C_OEQ || c >= C_OLT && c <= C_OGE || c == C_UNE
    } else {
        c <= C_UGE
    };
}

pub(package) const fn int_type(n: u32) u8 {
    return if n == 1 {
        T_I8
    } else if n == 2 {
        T_I16
    } else if n == 4 {
        T_I32
    } else {
        T_I64
    };
}

pub(package) const fn mask_int(l: u32) u8 {
    return if l <= 8 {
        T_I8
    } else if l <= 16 {
        T_I16
    } else if l <= 32 {
        T_I32
    } else {
        T_I64
    };
}

pub(package) const fn mask_of(w: u32) u64 {
    return if w >= 64 {
        ~0u64
    } else {
        (1u64 << w) - 1
    };
}

@always_inline
pub(package) const fn is_op(b: &Body, v: Value, op: u8) bool
    panics if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as int >= b.insts.view().len()
    ensures |r| !r || v as int < b.insts.view().len()
{
    return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == op;
}

pub(package) const fn trunc_bits(x: u64, bits: u32) u64 {
    return x & mask_of(bits);
}

pub(package) const fn sign_extend(bits: u64, w: u32) i64 {
    if w >= 64 {
        return bits as i64;
    }
    let sh = (64 - w) as u64;
    return (bits << sh) as i64 >> sh as i64;
}

pub(package) const fn iconst(ty: u8, v: u64) Inst {
    return Inst { op: O_ICONST, ty: ty, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE };
}

pub(package) const fn sign_and(b: &Body, ya: Value, k: Value, w: u32) Value {
    let sign = 1u64 << (w - 1) as u64;
    let kb = int_bits(b, k);
    if !is_op(b, ya, O_AND) || kb.is_none() || (int_bits(b, b.insts[ya as usize].b).unwrap_or(0) & mask_of(w)) != sign {
        return VNONE;
    }
    let kv = kb.unwrap() & mask_of(w);
    let ex = mask_of(w) & ~sign & ~ast::pick(w == 32, 0x7FFFFFu64, 0xFFFFFFFFFFFFFu64);
    let xb = b.insts[ya as usize].a;
    if (kv & sign) != 0 || kv == 0 || (kv & ex) == ex || !is_op(b, xb, O_BITCAST) {
        return VNONE;
    }
    return b.insts[xb as usize].a;
}

pub(package) const fn sign_or(b: &Body, o: Value, w: u32) (Value, Value)
    panics if true
    ensures |r| r.0 == VNONE || o as int < b.insts.view().len()
{
    if !is_op(b, o, O_OR) {
        return (VNONE, VNONE);
    }
    let t = b.insts[o as usize];
    if sign_and(b, t.a, t.b, w) != VNONE {
        return (t.a, t.b);
    }
    if sign_and(b, t.b, t.a, w) != VNONE {
        return (t.b, t.a);
    }
    return (VNONE, VNONE);
}

pub(package) const fn sign_test(b: &Body, c: Value) (Value, bool) {
    if (c & (VPARAM | VFLAG)) != 0 || c == VNONE {
        return (VNONE, false);
    }
    let t = b.insts[c as usize];
    if t.op == O_ICMP && !is_vec(b.type_of(t.a)) {
        let w = type_bits(b.type_of(t.a), 8);
        let x = if w == 32 || w == 64 {
            sign_and(b, t.a, t.b, w)
        } else {
            VNONE
        };
        if x != VNONE && (t.aux == C_UGT || t.aux == C_UGE || t.aux == C_ULT || t.aux == C_ULE) {
            return (x, t.aux == C_UGT || t.aux == C_UGE);
        }
        if is_op(b, t.a, O_BITCAST) && is_float(b.type_of(b.insts[t.a as usize].a)) && int_bits(b, t.b) == Some(0u64) && (t.aux == C_SLT || t.aux == C_SGE) {
            return (b.insts[t.a as usize].a, t.aux == C_SLT);
        }
        return (VNONE, false);
    }
    if t.op != O_FCMP || t.aux < C_OLT || t.aux > C_OGE || !is_op(b, t.a, O_BITCAST) || is_vec(t.ty) {
        return (VNONE, false);
    }
    let w = type_bits(b.type_of(t.a), 8);
    let z = if (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_FCONST {
        b.insts[t.b as usize].b as u64 << 32 | b.insts[t.b as usize].a as u64
    } else {
        1
    };
    if w != 32 && w != 64 || (z & mask_of(w - 1)) != 0 {
        return (VNONE, false);
    }
    let (ya, k) = sign_or(b, b.insts[t.a as usize].a, w);
    if ya == VNONE {
        return (VNONE, false);
    }
    return (sign_and(b, ya, k, w), t.aux == C_OLT || t.aux == C_OLE);
}

lemma sign_test_holds(x: f64, k: u64, y: f32, j: u32)
    requires k != 0 && (k & 0x8000000000000000) == 0 && (k & 0x7FF0000000000000) != 0x7FF0000000000000
    requires j != 0 && (j & 0x80000000) == 0 && (j & 0x7F800000) != 0x7F800000
    ensures f64::from_bits(x.to_bits() & 0x8000000000000000 | k) < 0.0 == (x.to_bits() & 0x8000000000000000) > k
    ensures f64::from_bits(x.to_bits() & 0x8000000000000000 | k) <= 0.0 == (x.to_bits() & 0x8000000000000000) >= k
    ensures (x.to_bits() & 0x8000000000000000) > k == x.to_bits() as i64 < 0
    ensures f32::from_bits(y.to_bits() & 0x80000000 | j) < 0.0f32 == (y.to_bits() & 0x80000000) > j
    ensures f32::from_bits(y.to_bits() & 0x80000000 | j) <= 0.0f32 == (y.to_bits() & 0x80000000) >= j
    ensures (y.to_bits() & 0x80000000) > j == y.to_bits() as i32 < 0
{}

@always_inline
pub(package) const fn int_bits(b: &Body, v: Value) Option<u64>
    panics if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as int >= b.insts.view().len()
    ensures |r| r.is_none() || v as int < b.insts.view().len()
{
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let t = b.insts[v as usize];
    if t.op != O_ICONST {
        return None;
    }
    return Some(t.b as u64 << 32 | t.a as u64);
}

@always_inline
pub(package) const fn const_bits(b: &Body, v: Value) Option<u64>
    panics if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as int >= b.insts.view().len()
    ensures |r| r.is_none() || v as int < b.insts.view().len()
{
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let t = b.insts[v as usize];
    if t.op != O_ICONST && t.op != O_FCONST {
        return None;
    }
    return Some(t.b as u64 << 32 | t.a as u64);
}

@inline
pub(package) const fn slot_of(b: &Body, v: Value) u32 {
    let mut x = v;
    for _ in 0..8 {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        let t = b.insts[x as usize];
        if t.op == O_SLOTADDR {
            return t.a;
        }
        if t.op != O_PTRADD {
            return NONE;
        }
        x = t.a;
    }
    return NONE;
}

pub(package) const fn name_byte(c: u8) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_' || c == b'.' || c == b'$';
}

@always_inline
pub(package) const fn edge_count(t: Inst) u32 {
    return if t.op == O_JMP {
        1
    } else if t.op == O_BR {
        2
    } else if t.op == O_SWITCH {
        t.aux as u32 + 1
    } else {
        0
    };
}

@always_inline
pub(package) const fn edge_of(b: &Body, t: Inst, k: u32) u32 {
    if t.op == O_JMP {
        return t.a;
    }
    if t.op == O_BR {
        return ast::pick(k == 0, t.b, t.c);
    }
    return b.switch_edge(t, k);
}

pub(package) const fn same_edge(b: &Body, e: u32, f: u32) bool {
    if b.edge_target(e) != b.edge_target(f) || b.edge_nargs(e) != b.edge_nargs(f) {
        return false;
    }
    for q in 0..b.edge_nargs(e) {
        if b.edge_arg(e, q) != b.edge_arg(f, q) {
            return false;
        }
    }
    return true;
}

pub(package) const fn dom_meet(idom: &Vector<u32>, num: &Vector<u32>, a0: u32, c0: u32) u32 {
    let mut a = a0;
    let mut c = c0;
    while a != c {
        while num[a as usize] > num[c as usize] {
            a = idom[a as usize];
        }
        while num[c as usize] > num[a as usize] {
            c = idom[c as usize];
        }
    }
    return a;
}

pub(package) fn fill<T: Copy>(v: &mut Vector<T>, n: usize, x: T)
    panics if n as int > Vector::<T, Global>::max_len()
    ensures v.view().len() == n as int
{
    v.assign_fill(n, x);
}

pub(package) const KEEP_SLOTS: usize = 4096;

pub(package) const fn grown(n: u32) usize {
    return n as usize + n as usize / 4 + 16;
}

pub(package) fn assign<T: Copy>(v: &mut Vector<T>, from: &Vector<T>)
    panics if from.view().len() > Vector::<T, Global>::max_len()
    ensures v.view().len() == from.view().len()
{
    v.clear();
    v.extend_copy(from);
}

pub(package) const fn writes_memory(t: Inst) bool {
    return WRITES_MEMORY[t.op as usize] && !(t.op == O_SYS && sys_is_prefetch(t.aux));
}

const WRITES_MEMORY: [bool; 256] = writes_memory_ops();

const fn writes_memory_ops() [bool; 256] {
    let mut t = [false; 256];
    for k in 0..256u32 {
        let op = k as u8;
        t[k as usize] = op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op >= O_ALOAD && op <= O_FENCE || op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS || op >= O_VOP && op <= O_VAEND;
    }
    return t;
}

pub(package) const fn address(b: &Body, t: Inst) (Value, i64) {
    let (base, off) = address_of(b, t.a);
    return (base, off + (t.c as i32) as i64);
}

@inline
pub(package) const fn address_of(b: &Body, v: Value) (Value, i64) {
    let mut base = v;
    let mut off: i64 = 0;
    for _ in 0..8 {
        if base == VNONE || (base & (VPARAM | VFLAG)) != 0 {
            break;
        }
        let x = b.insts[base as usize];
        if x.op != O_PTRADD || x.b != VNONE {
            break;
        }
        off += x.c as i32;
        base = x.a;
    }
    return (base, off);
}

pub(package) const fn term(b: &Body, k: u32) Inst
    panics if true
    ensures k as int < b.blocks.view().len()
{
    let bk = b.blocks[k as usize];
    return b.insts[(bk.start + bk.len - 1) as usize];
}

pub(package) const fn asm_nout(b: &Body, r: u32) u32 {
    return b.pool[(r + 1) as usize];
}

pub(package) const fn asm_nin(b: &Body, r: u32) u32 {
    return b.pool[(r + 2) as usize];
}

pub(package) const fn asm_nclob(b: &Body, r: u32) u32 {
    return b.pool[(r + 3) as usize];
}

pub(package) const fn asm_template(b: &Body, r: u32) u32 {
    return b.pool[r as usize];
}

pub(package) const fn asm_out_con(b: &Body, r: u32, k: u32) u32 {
    return b.pool[(r + 4 + k) as usize];
}

pub(package) const fn asm_out_ty(b: &Body, r: u32, k: u32) u8 {
    return b.pool[(r + 4 + asm_nout(b, r) + k) as usize] as u8;
}

pub(package) const fn asm_in_con(b: &Body, r: u32, k: u32) u32 {
    return b.pool[(r + 4 + 2 * asm_nout(b, r) + k) as usize];
}

pub(package) const fn asm_clob(b: &Body, r: u32, k: u32) u32 {
    return b.pool[(r + 4 + 2 * asm_nout(b, r) + asm_nin(b, r) + k) as usize];
}

pub(package) const fn op_info(op: u8) OpInfo {
    return OPS[op as usize];
}

@always_inline
pub(package) const fn op_form(op: u8) u8 {
    return OP_FORMS[op as usize];
}

pub(package) const fn is_terminator(op: u8) bool {
    return op >= O_JMP && op <= O_UNREACHABLE;
}

pub(package) const C_EQ: u16 = 0;
pub(package) const C_NE: u16 = 1;
pub(package) const C_SLT: u16 = 2;
pub(package) const C_SLE: u16 = 3;
pub(package) const C_SGT: u16 = 4;
pub(package) const C_SGE: u16 = 5;
pub(package) const C_ULT: u16 = 6;
pub(package) const C_ULE: u16 = 7;
pub(package) const C_UGT: u16 = 8;
pub(package) const C_UGE: u16 = 9;
pub(package) const C_OEQ: u16 = 10;
pub(package) const C_ONE: u16 = 11;
pub(package) const C_OLT: u16 = 12;
pub(package) const C_OLE: u16 = 13;
pub(package) const C_OGT: u16 = 14;
pub(package) const C_OGE: u16 = 15;
pub(package) const C_UEQ: u16 = 16;
pub(package) const C_UNE: u16 = 17;
pub(package) const C_UNO: u16 = 18;
pub(package) const C_COUNT: u16 = 19;

pub(package) const COND_NAMES: [str<'static>; 19] = [
    "eq",
    "ne",
    "slt",
    "sle",
    "sgt",
    "sge",
    "ult",
    "ule",
    "ugt",
    "uge",
    "oeq",
    "one",
    "olt",
    "ole",
    "ogt",
    "oge",
    "ueq",
    "une",
    "uno",
];

pub(package) const OV_SIGNED: u16 = 1;
pub(package) const CV_UNCHECKED: u16 = 1;
pub(package) const MEM_VOLATILE: u16 = 16;
pub(package) const PTR_SCALE: u16 = 0x3FFF;
pub(package) const PTR_INBOUNDS: u16 = 0x4000;
pub(package) const PTR_NONNULL: u16 = 0x8000;
pub(package) const MEM_TBAA_SHIFT: u16 = 8;
pub(package) const MEM_TBAA: u16 = 0xF00;
pub(package) const TBAA_TAGS: usize = 16;
pub(package) const TBAA_BOOL: u16 = 9;
pub(package) const TBAA_ENUM: u16 = 10;
pub(package) const TBAA_COUNT_DELTA: u16 = 14;
pub(package) const TBAA_COUNT: u16 = 15;

pub(package) const fn tbaa_of(ty: u8) u16 {
    let t = if is_vec(ty) {
        lane_type(ty)
    } else {
        ty
    };
    return ast::pick(t == T_I8, 0u16, t);
}

pub(package) const fn scale_of(t: Inst) u32 {
    return t.aux & PTR_SCALE;
}

pub(package) const fn tbaa(t: Inst) usize {
    return ((t.aux & MEM_TBAA) >> MEM_TBAA_SHIFT) as usize;
}
pub(package) const MEM_BOOL: u16 = 32;
pub(package) const MEM_RANGE: u16 = 64;
pub(package) const MEM_BLOCK: u16 = 128;
pub(package) const MEM_NONTEMPORAL: u16 = 0x1000;
pub(package) const fn load_bound(t: Inst, m: u64) Option<u64> {
    if t.op != O_LOAD {
        return None;
    }
    if (t.aux & MEM_BOOL) != 0 {
        return Some(1);
    }
    return if (t.aux & MEM_RANGE) != 0 && t.b as u64 < m {
        Some(t.b)
    } else {
        None
    };
}
pub(package) const fn unguarded(t: Inst) Inst {
    let mut u = t;
    if t.op == O_LOAD {
        u.aux = t.aux & ~(MEM_BOOL | MEM_RANGE);
    } else if t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op == O_NEG || t.op == O_SHL || t.op == O_SDIV || t.op == O_UDIV {
        u.aux = 0;
    }
    return u;
}
pub(package) const MEM_OVERLAP: u16 = 1;
pub(package) const SH_EXACT: u16 = 1;
pub(package) const ARITH_NUW: u16 = 1;
pub(package) const ARITH_NSW: u16 = 2;
pub(package) const DIV_EXACT: u16 = 1;
pub(package) const AK_MASK: u16 = 0xFF00;
pub(package) const AK_COND: u16 = 0;
pub(package) const AK_FLOAT: u16 = 0x0100;
pub(package) const AK_ALIGN: u16 = 0x0200;
pub(package) const AF_NONNAN: u16 = 1;
pub(package) const AF_FINITE: u16 = 2;
pub(package) const AF_NONNEG: u16 = 4;
pub(package) const AF_NO_NEG0: u16 = 8;
pub(package) const CNT_NONZERO: u16 = 1;
pub(package) const MULW_SIGNED: u16 = 1;
pub(package) const MULW_HIGH: u16 = 2;
pub(package) const DOT_SIGNED: u16 = 1;

pub(package) const MO_RELAXED: u16 = 0;
pub(package) const MO_ACQUIRE: u16 = 1;
pub(package) const MO_RELEASE: u16 = 2;
pub(package) const MO_ACQ_REL: u16 = 3;
pub(package) const MO_SEQ_CST: u16 = 4;
pub(package) const ACAS_WEAK: u16 = 64;
pub(package) const RMW_XCHG: u16 = 0;
pub(package) const RMW_ADD: u16 = 1;
pub(package) const RMW_SUB: u16 = 2;
pub(package) const RMW_AND: u16 = 3;
pub(package) const RMW_OR: u16 = 4;
pub(package) const RMW_XOR: u16 = 5;
pub(package) const ORDER_NAMES: [str<'static>; 5] = ["relaxed", "acquire", "release", "acq_rel", "seq_cst"];
pub(package) const RMW_NAMES: [str<'static>; 6] = ["xchg", "add", "sub", "and", "or", "xor"];

pub(package) const fn mirror(c: u16) u16 {
    if c < C_SLT {
        return c;
    }
    return if (c - C_SLT) % 4 < 2 {
        c + 2
    } else {
        c - 2
    };
}

pub(package) const fn opposite(c: u16) u16 {
    return if c <= C_NE {
        c ^ 1
    } else if c <= C_SGE {
        C_SLT + C_SGE - c
    } else {
        C_ULT + C_UGE - c
    };
}

pub(package) const fn cond_name(c: u16) str<'static> {
    let t: []str<'static> = COND_NAMES;
    return t[c as usize];
}

pub(package) const fn order_name(o: u16) str<'static> {
    let t: []str<'static> = ORDER_NAMES;
    return t[o as usize];
}

pub(package) const SYS_SPIN: u16 = 0;
pub(package) const SYS_BARRIER: u16 = 1;
pub(package) const SYS_KEEP: u16 = 2;
pub(package) const SYS_CYCLES: u16 = 3;
pub(package) const SYS_FPSAVE: u16 = 4;
pub(package) const SYS_GSLOAD: u16 = 5;
pub(package) const SYS_GSSTORE: u16 = 6;
pub(package) const SYS_CPUID: u16 = 7;
pub(package) const SYS_XGETBV: u16 = 8;
pub(package) const SYS_SVL: u16 = 9;
pub(package) const SYS_CTXSWAP: u16 = 10;
pub(package) const SYS_CTXENTRY: u16 = 11;
pub(package) const SYS_SVE: u16 = 12;
pub(package) const SYS_TPIDRRO: u16 = 13;
pub(package) const SYS_PREFETCH_R0: u16 = 14;
pub(package) const SYS_PREFETCH_R1: u16 = 15;
pub(package) const SYS_PREFETCH_R2: u16 = 16;
pub(package) const SYS_PREFETCH_RNTA: u16 = 17;
pub(package) const SYS_PREFETCH_W0: u16 = 18;
pub(package) const SYS_PREFETCH_W1: u16 = 19;
pub(package) const SYS_PREFETCH_W2: u16 = 20;
pub(package) const SYS_PREFETCH_WNTA: u16 = 21;
pub(package) const SYS_SFENCE: u16 = 22;
pub(package) const SYS_COUNT: u16 = 23;

const SYS_NAMES: [(str<'static>, u8); 23] = [
    ("spin", 0),
    ("barrier", 0),
    ("keep", 1),
    ("cycles", 0),
    ("fpsave", 1),
    ("gsload", 1),
    ("gsstore", 2),
    ("cpuid", 3),
    ("xgetbv", 1),
    ("svl", 0),
    ("ctxswap", 2),
    ("ctxentry", 0),
    ("sve", 0),
    ("tpidrro", 0),
    ("prefetch_r0", 1),
    ("prefetch_r1", 1),
    ("prefetch_r2", 1),
    ("prefetch_rnta", 1),
    ("prefetch_w0", 1),
    ("prefetch_w1", 1),
    ("prefetch_w2", 1),
    ("prefetch_wnta", 1),
    ("sfence", 0),
];

@always_inline
pub(package) const fn sys_is_prefetch(s: u16) bool {
    return s >= SYS_PREFETCH_R0 && s <= SYS_PREFETCH_WNTA;
}

@always_inline
pub(package) const fn sys_is_light(s: u16) bool {
    return s == SYS_TPIDRRO || s >= SYS_PREFETCH_R0 && s <= SYS_SFENCE;
}

/// True when `O_SYS` takes a pointer in `t.a` that it never captures or stores into memory.
@always_inline
pub(package) const fn sys_no_escape_ptr(s: u16) bool {
    return s == SYS_CPUID || sys_is_prefetch(s);
}

/// Exact number of bytes unconditionally overwritten at `t.a` (without reading `*t.a`), or 0.
@always_inline
pub(package) const fn sys_write_bytes(s: u16) u32 {
    return ast::pick(s == SYS_CPUID, 16u32, 0u32);
}

/// True for architectural CPUID leaves whose 4-register output is core- and process-invariant.
@always_inline
pub(package) const fn sys_cpuid_det_leaf(leaf: u64) bool {
    let l = leaf & 0xFFFFFFFFu64;
    return l == 0 || l == 7 || l == 0x24 || l == 0x80000000 || l == 0x80000001;
}

pub(package) const fn sys_name(s: u16) str<'static> {
    let t: [](str<'static>, u8) = SYS_NAMES;
    return t[s as usize].0;
}

pub(package) const fn sys_arity(s: u16) u32 {
    let t: [](str<'static>, u8) = SYS_NAMES;
    return t[s as usize].1;
}

pub(package) const fn rmw_name(r: u16) str<'static> {
    let t: []str<'static> = RMW_NAMES;
    return t[r as usize];
}

pub(package) const VOP_SIGNED: u16 = 256;
pub(package) const VOP_DSIGNED: u16 = 512;
pub(package) const VOP_UNCHECKED: u16 = 1024;
pub(package) const VOP_NUM: u16 = 2048;
pub(package) const VOP_NUMBER: u16 = 4096;
pub(package) const VOP_FIRST: u16 = 8192;
pub(package) const VOP_PRED: u16 = 16384;
pub(package) const VMIN_EXACT: u8 = 1;
pub(package) const VMIN_QUIET: u8 = 2;
pub(package) const VMIN_NUM: u8 = 3;
pub(package) const VOP_CODE: u16 = 255;

pub(package) const VOP_FLAGS: [(u16, str<'static>); 7] = [
    (VOP_SIGNED, "s"),
    (VOP_DSIGNED, "ds"),
    (VOP_UNCHECKED, "unchecked"),
    (VOP_NUM, "num"),
    (VOP_NUMBER, "number"),
    (VOP_FIRST, "first"),
    (VOP_PRED, "pred"),
];

/// Dense 16-byte LIR instruction; operand fields `(aux, a, b, c)` are decoded by `op_form(op)`.
@derive(Eq)
pub(package) struct Inst {
    pub(package) op: u8,
    pub(package) ty: u8,
    pub(package) aux: u16,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) c: u32,
}
static_assert(sizeof(Inst) == 16, "an instruction is 16 bytes");

/// Basic block slice `insts[start..start + len]` ending in one terminator, with parameters
/// `VPARAM | (param_start + k)` typed by `params[param_start + k]`.
@derive(Eq)
pub(package) struct Block {
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) param_start: u32,
    pub(package) param_len: u16,
    pub(package) flags: u16,
}

pub(package) const BLOCK_COLD: u16 = 1;
pub(package) const BLOCK_NOVEC: u16 = 2;
pub(package) const BLOCK_UNLIKELY: u16 = 4;
pub(package) const BLOCK_RARE: u16 = BLOCK_COLD | BLOCK_UNLIKELY;
pub(package) const BLOCK_EPI: u16 = 8;
pub(package) const BLOCK_TILED: u16 = 16;
pub(package) const BLOCK_PREFETCHED: u16 = 32;

/// Stack allocation descriptor in `Body.slots`. `owned_mask` marks 8-byte words known to
/// hold uniquely owned pointers (used by alias analysis and dead-allocation elimination).
@derive(Eq)
pub(package) struct Slot {
    pub(package) size: u32,
    pub(package) align_log2: u8,
    pub(package) owned_mask: u16, // bit k set: word k holds a uniquely owned pointer
}

/// Source location entry in `Body.lines`; `file` indexes `Package.files` and `line == 0` is
/// the synthetic unknown-location sentinel (always stored at `Body.lines[0]`).
@derive(Eq)
pub(package) struct Loc {
    pub(package) file: u32,
    pub(package) line: u32,
    pub(package) col: u32,
}

pub(package) const SK_FUNC: u8 = 0;
pub(package) const SK_DATA: u8 = 1;
pub(package) const SK_TLS: u8 = 2;
pub(package) const SL_GLOBAL: u8 = 0;
pub(package) const SL_LOCAL: u8 = 1;

/// Package symbol table entry; `def` indexes `Package.bodies` (`SK_FUNC`) or `Package.data`
/// (`SK_DATA`/`SK_TLS`), or `NONE` for external declarations.
pub(package) struct Sym {
    pub(package) name: u32,
    pub(package) kind: u8,
    pub(package) linkage: u8,
    pub(package) def: u32,
    pub(package) unit: u32,
    pub(package) sect: u32,
    pub(package) used: bool,
    pub(package) no_retain: bool,
    pub(package) noinline: bool,
    pub(package) always: bool,
    /// A function marked with an inline hint (e.g. LLVM `inlinehint`): gets an expanded inline budget at `-O2`/`-O3`.
    pub(package) inline_hint: bool,
    /// A function that runs rarely (`@cold`): the blocks that call it are unlikely, and its object places its
    /// code apart from the other functions'. Its own body is optimized as any other.
    pub(package) cold: bool,
    /// Cold text placement only (`Sym.cold`), without the internal preserve-most calling convention.
    pub(package) no_pm: bool,
    /// A function marked hot by profile-guided optimization (`SC_PROFILE_USE`): placed in hot text without
    /// changing its calling convention or user link section.
    pub(package) hot: bool,
    pub(package) sec: bool,
    pub(package) own: bool,
    pub(package) internal: bool,
    pub(package) pkg_internal: bool,
    /// Optimizer-synthesized unit-local clone (e.g. IPA-CP `.cp*`) with no external source references.
    pub(package) synth: bool,
    pub(package) rare_callee: bool,
    pub(package) ext: bool,
    pub(package) sig: u32,
    pub(package) fx: u8,
    pub(package) esc: u64,
    pub(package) wargs: u64,
    pub(package) span: u32,
    pub(package) alloc: u8,
    pub(package) temp: bool,
}

pub(package) const NONE: u32 = 0xFFFFFFFF;
pub(package) const RET_RANGE_PARAM: u64 = 0x7FFFFFFF;
pub(package) const REL_RET_PARAM: u64 = 0xFFFFFF;
pub(package) const REL_EQ: u64 = 0;
pub(package) const REL_NE: u64 = 1;
pub(package) const REL_LT: u64 = 2;
pub(package) const REL_LE: u64 = 3;
pub(package) const FREL_IS_FIELD: u64 = 1u64 << 63;
pub(package) const FREL_K_SHIFT: u64 = 40;
pub(package) const FREL_K_MASK: u64 = 0x7FFFFF;
pub(package) const FREL_OFF_SHIFT: u64 = 16;
pub(package) const FREL_OFF_MASK: u64 = 0xFFFFFF;
pub(package) const FREL_RET: u32 = 0x7FFFFF;
pub(package) const HALF_NONE: u8 = 0;
pub(package) const HALF_CVT: u8 = 1;
pub(package) const HALF_ARITH: u8 = 2;
pub(package) const ALLOC_NONE: u8 = 0;
pub(package) const ALLOC_FRESH: u8 = 1;
pub(package) const ALLOC_FREE: u8 = 2;
pub(package) const ALLOC_MEMCMP: u8 = 3;

pub(package) const fn alloc_of(name0: str) u8 {
    let name = if name0.starts_with("__sc_x_") {
        name0.slice(7, name0.len())
    } else {
        name0
    };
    if name == "malloc" || name == "calloc" || name == "realloc" || name == "aligned_alloc" || name == "_aligned_malloc" || name == "sc_lk_malloc" || name == "sc_lk_malloc_idx" || name == "sc_lk_calloc" || name == "sc_lk_realloc" || name == "sc_lk_aligned_alloc" {
        return ALLOC_FRESH;
    }
    if name == "free" || name == "_aligned_free" || name == "sc_lk_free" || name == "sc_lk_aligned_free" || name == "sc_lk_free_sized" {
        return ALLOC_FREE;
    }
    return ast::pick(name == "memcmp", ALLOC_MEMCMP, ALLOC_NONE);
}
pub(package) const fn pure_libm(name0: str) bool {
    let name = if name0.starts_with("__sc_x_") {
        name0.slice(7, name0.len())
    } else {
        name0
    };
    let n = if name.ends_with("f") && name != "f" {
        name.slice(0, name.len() - 1)
    } else {
        name
    };
    return n == "fabs" || n == "floor" || n == "ceil" || n == "trunc" || n == "round" || n == "nearbyint" || n == "fmin" || n == "fmax" || n == "copysign";
}

pub(package) const TEXT_VERSION: u32 = 1;

pub(package) const FX_READ: u8 = 1;
pub(package) const FX_WRITE: u8 = 2;
pub(package) const FX_ARG: u8 = 4;
pub(package) const FX_STALL: u8 = 8;
pub(package) const FX_PREEMPT: u8 = 16;
pub(package) const FX_ALL: u8 = FX_READ | FX_WRITE | FX_ARG | FX_STALL | FX_PREEMPT;

pub(package) const RET_NONNULL: u16 = 1;
pub(package) const RET_BOOL: u16 = 2;
pub(package) const RET_RANGE: u16 = 4;
pub(package) const RET_REL: u16 = 8;
pub(package) const RET_REL2: u16 = 16;
pub(package) const RET_FLOAT_NONNAN: u16 = 32;
pub(package) const RET_FLOAT_FINITE: u16 = 64;
pub(package) const RET_FLOAT_NONNEG: u16 = 128;
pub(package) const RET_FLOAT_NONEG0: u16 = 256;
pub(package) const RET_FREE_P0: u16 = 512;
pub(package) const RET_ALL: u16 = RET_NONNULL | RET_BOOL | RET_RANGE | RET_REL | RET_REL2 | RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0;

pub(package) const PF_TOTAL: u8 = 1;
pub(package) const PF_ALL: u8 = PF_TOTAL;

/// Interprocedural summary computed for one function body and cached in `.opt_cache`/`.tu_cache`.
/// Captures side effects (`FX_*`), pointer-argument write/escape bitmasks, return-value facts
/// (`RET_*`), and packed return-to-parameter or parameter-pair relations (`ret_rel`, `rel0`, `rel1`).
@derive(Copy)
pub(package) struct BodySum {
    pub(package) fx: u8, // `FX_*` memory/stall/preempt effect bits
    pub(package) ret_flags: u16, // `RET_*` return nonnull/bool/range/float/relation flags
    pub(package) ret_rel: u32, // `(cond + 1) << 16 | param_idx`, or 0 if none
    pub(package) wargs: u64, // bitmask of pointer parameters written by the body
    pub(package) esc: u64, // bitmask of pointer parameters that may escape
    pub(package) ret_lo: i64, // signed lower bound when `RET_RANGE` is set
    pub(package) ret_hi: i64, // signed upper bound when `RET_RANGE` is set
    pub(package) rel0: u64, // first packed relational summary record
    pub(package) rel1: u64, // second packed relational summary record
}

pub(package) const fn no_preempt_libc(name0: str) bool {
    let name = if name0.len() >= 2 && name0.byte_at(0) == b'_' {
        name0.slice(1, name0.len())
    } else {
        name0
    };
    return name == "memcpy" || name == "memmove" || name == "memset" || name == "memcmp" || name == "strlen" || name == "strcmp" || name == "strncmp" || name == "memchr" || name == "malloc" || name == "calloc" || name == "realloc" || name == "free";
}
pub(package) const SPAN_NONE: u64 = 0;
pub(package) const SPAN_ANY: u64 = ~0u64;
pub(package) const SPAN_MAX: i64 = 4096;

pub(package) const PROTECT_NONE: u8 = 0;
pub(package) const PROTECT_LARGE: u8 = 1;
pub(package) const PROTECT_SLOTS: u8 = 2;
pub(package) const PROTECT_ALL: u8 = 3;

pub(package) const FM_ASSOC: u8 = 1;
pub(package) const FM_RECIP: u8 = 2;
pub(package) const FM_FINITE: u8 = 4;
pub(package) const FM_NSZ: u8 = 8;
pub(package) const FM_CONTRACT: u8 = 16;

pub(package) const fn dyn_key(stem: u64, w: u32) u64 {
    let mut z = stem ^ (w as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15u64);
    z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return z ^ z >> 31;
}

pub(package) const DYN_OUT: u64 = 0x64796E5F6F757400;

pub(package) const BR_ODDS: u32 = 65534;

pub(package) const fn br_swap(aux: u16) u16 {
    return if aux == 0 {
        0
    } else {
        (BR_ODDS + 2 - aux as u32) as u16
    };
}

/// Static data or TLS symbol definition in `Package.data`. Initializer bytes and relocations
/// slice into `Package.bytes[bytes..bytes + nbytes]` and `Package.relocs[relocs..relocs + nrelocs]`;
/// bytes past `nbytes` up to `size` are implicitly zero-filled (BSS).
pub(package) struct DataDef {
    pub(package) size: u32,
    pub(package) align_log2: u8,
    pub(package) readonly: bool,
    pub(package) bytes: u32, // start offset in `Package.bytes`
    pub(package) nbytes: u32, // initialized byte count (`<= size`)
    pub(package) relocs: u32, // start index in `Package.relocs`
    pub(package) nrelocs: u32, // relocation entry count
}

/// Relocation entry in `Package.relocs` patching a pointer-sized field at `offset` inside a
/// `DataDef` to `&Package.syms[sym] + addend`.
pub(package) struct Reloc {
    pub(package) offset: u32,
    pub(package) sym: u32,
    pub(package) addend: i64,
}

pub(package) const fn homogeneous(b: &Body, l: u32, ptr: u32) u8 {
    let size = b.pool[l as usize];
    let n = b.pool[l as usize + 2];
    if n == 0 || n > 4 {
        return T_NONE;
    }
    let t = b.pool[l as usize + 4] as u8;
    let es = type_bytes(t, ptr);
    if !(is_float(t) || is_vec(t) && (es == 8 || es == 16)) || es * n != size {
        return T_NONE;
    }
    for k in 0..n {
        if b.pool[(l + 4 + 2 * k) as usize] as u8 != t || b.pool[(l + 3 + 2 * k) as usize] != es * k {
            return T_NONE;
        }
    }
    return t;
}

pub(package) const AGG: u32 = 0x80000000;
pub(package) const SIG_SEXT: u32 = 0x40000000;
pub(package) const SIG_BOOL: u32 = 0x20000000;
pub(package) const SIG_NONNULL: u32 = 0x10000000;
pub(package) const SIG_VARIADIC: u32 = 0x80000000;
/// A call site marked `noinline`: the inliner skips this call even when the callee is otherwise inlineable.
pub(package) const SIG_NOINLINE: u32 = 0x40000000;
/// Flag bits stored in a signature's `nfixed` word (`pool[sig + 1]`).
pub(package) const SIG_FLAGS: u32 = SIG_VARIADIC | SIG_NOINLINE;
/// `zero_one` follows at most ZO_DEPTH operations.
pub(package) const ZO_DEPTH: u32 = 3;

pub(package) fn zero_one(b: &Body, v: Value, depth: u32) bool {
    if v == VNONE {
        return false;
    }
    if (v & VFLAG) != 0 {
        return true;
    }
    if (v & VPARAM) != 0 {
        let k = entry_param(b, v);
        return k < 64 && (b.bools >> k as u64 & 1) != 0;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICMP || t.op == O_FCMP || t.op == O_LOAD && (t.aux & MEM_BOOL) != 0 || t.op == O_ICONST && is_int(t.ty) && t.ty != T_I128 && t.b == 0 && t.a <= 1 {
        return true;
    }
    if t.op == O_CALL || t.op == O_CALLIND {
        return (b.pool[t.b as usize + 2] & (AGG | SIG_BOOL)) == SIG_BOOL;
    }
    if depth == 0 || !is_int(t.ty) {
        return false;
    }
    if t.op == O_AND {
        return zero_one(b, t.a, depth - 1) || zero_one(b, t.b, depth - 1);
    }
    if t.op == O_OR || t.op == O_XOR {
        return zero_one(b, t.a, depth - 1) && (zero_one(b, t.b, depth - 1) || t.op == O_XOR && int_bits(b, t.b) == Option::<
            u64
        >::Some(1));
    }
    if t.op == O_SELECT {
        return zero_one(b, t.b, depth - 1) && zero_one(b, t.c, depth - 1);
    }
    return (t.op == O_ZEXT || t.op == O_TRUNC) && zero_one(b, t.a, depth - 1);
}

pub(package) const fn entry_param(b: &Body, v: Value) u32 {
    let e = b.blocks[0];
    if v == VNONE || (v & VPARAM) == 0 || (v & ~VPARAM) < e.param_start || (v & ~VPARAM) >= e.param_start + e.param_len as u32 {
        return NONE;
    }
    return (v & ~VPARAM) - e.param_start;
}

pub(package) const VOPS_SOME: u8 = 1;
pub(package) const VOPS_ALL: u8 = 2;
pub(package) const REF_BYTES: u32 = 0x0FFFFFFF;
pub(package) const REF_NONNULL: u32 = 0x10000000;
pub(package) const REF_READONLY: u32 = 0x20000000;
pub(package) const REF_INNER: u32 = 0x40000000;
pub(package) const REF_NOALIAS: u32 = 0x80000000;

pub(package) const CL_OTHER: u8 = 0;
pub(package) const CL_NOALIAS: u8 = 1;
pub(package) const CL_FROZEN: u8 = 63;
pub(package) const CL_MANY: u8 = 64;

/// Flat SSA function IR in basic-block-argument form. Instructions, block parameters, and
/// pool/word/slot/symbol/message tables live in contiguous arenas indexed by dense `u32` IDs
/// (`Value`: instruction index, `VPARAM | p`, or `VFLAG | i` for overflow flags). Carries
/// frontend/interprocedural proof axioms (`refs`, `owned`, `bools`, `ranges`, `rels`,
/// `field_*`, `seed_ret_*`), constant-time markers (`ct`, `sec_params`), and target `cpu` facts.
pub(package) struct Body {
    pub(package) insts: Vector<Inst>,
    pub(package) locs: Vector<u32>, // parallel to `insts`: index into `lines`
    pub(package) blocks: Vector<Block>, // block 0 is the function entry block
    pub(package) params: Vector<u8>, // flat block-parameter types (`T_*`)
    pub(package) pool: Vector<u32>, // shared arena for edges, signatures, layouts, call/vop lists
    pub(package) words: Vector<u64>, // 64-bit word arena for `O_WCONST` and `O_SWITCH` keys
    pub(package) slots: Vector<Slot>, // stack frame slots addressed by `O_SLOTADDR`
    pub(package) syms: Vector<u32>, // body-local symbol table -> `Package.syms` indices
    pub(package) msgs: Vector<u32>, // body-local message table -> `Package.msgs` indices
    pub(package) lines: Vector<Loc>, // deduplicated source locations; `lines[0]` is unknown sentinel
    pub(package) inl: Vector<u32>, // optional parallel to `insts`: inline-site index in `lines`
    pub(package) sig: u32, // `pool` offset of function signature, or `NONE`
    pub(package) refs: Vector<u32>, // per-param `REF_*` alias/readonly/nonnull/byte-size facts
    pub(package) owned: Vector<u64>, // packed `(param << 32) | byte_offset` uniquely owned fields
    pub(package) bools: u64, // bitmask of entry params guaranteed in `{0, 1}` (bits 0..63)
    pub(package) ranges: Vector<u64>, // triples `(param << 1 | signed, lo, hi)` for param/return ranges
    pub(package) rels: Vector<u64>, // packed entry/return parameter ordering relations
    pub(package) field_ranges: Vector<u64>, // triples `(param << 40 | off << 8 | ty << 1 | sg, lo, hi)`
    pub(package) field_rels: Vector<u64>, // pairs `(w0, w1)` relating pointer fields and params/return
    pub(package) fmath: u8, // `FM_*` fast-math flags active for this body
    pub(package) scopes: Vector<Scope>, // inlined `noalias` scope roots
    pub(package) ct: bool, // constant-time (`@secret`) verification enabled
    pub(package) sec_params: u64, // bitmask of secret entry parameters (bits 0..63)
    pub(package) cpu: Cpu, // target SIMD/ISA feature facts for this body
    pub(package) counts: Vector<u64>, // optional PGO block execution counts (parallel to `blocks`)
    pub(package) naked: bool,
    pub(package) tail_call: bool,
    pub(package) pflags: u8, // `PF_*` proved body flags (e.g., `PF_TOTAL`)
    pub(package) seed_ret_flags: u16, // `RET_*` frontend-proved return axioms
    pub(package) seed_ret_rel: u32,
    pub(package) seed_ret_lo: i64,
    pub(package) seed_ret_hi: i64,
    cur: u32, // currently open block during emission, or `NONE`
}

/// Inlined `noalias` scope record linking an inline site and alias group to the SSA pointer
/// `root` that received `REF_NOALIAS` in the inlined callee.
@derive(Eq)
pub(package) struct Scope {
    pub(package) site: u32, // inline-site index in `Body.lines`
    pub(package) group: u32, // disjoint alias group ID within `site`
    pub(package) root: Value,
}

/// Reusable scratch buffers for `Body::compact_pool` to avoid per-body heap allocations.
pub(package) struct PoolScratch {
    pub(package) map: Vector<u64>, // old pool offset -> new pool offset table
    pub(package) out: Vector<u32>, // compacted pool words
    pub(package) lmap: Vector<u32>, // deduplicated layout offset map
}

extend PoolScratch {
    pub(package) fn new() PoolScratch {
        return PoolScratch { map: Vector::<u64>::new(), out: Vector::<u32>::new(), lmap: Vector::<u32>::new() };
    }
}

fn settle<T: Copy>(v: &mut Vector<T>) Vector<T> {
    if v.len() == 0 {
        return Vector::<T>::new();
    }
    let spare = v.capacity() - v.len();
    if spare <= v.len() >> 1 || spare * sizeof(T) <= 512 {
        return replace(v, Vector::<T>::new());
    }
    return exact(v);
}

const fn vec_excess<T: Copy>(v: &Vector<T>) bool {
    if v.len() == 0 {
        return v.capacity() != 0;
    }
    let spare = v.capacity() - v.len();
    return spare > v.len() >> 1 && spare * sizeof(T) > 512;
}

fn exact<T: Copy>(v: &Vector<T>) Vector<T> {
    let mut out = Vector::<T>::with_capacity(v.len());
    out.extend_copy(v);
    return out;
}

extend Inst as Copy {}
extend Block as Copy {}
extend Slot as Copy {}
extend Loc as Copy {}
extend Scope as Copy {}
extend Sym as Copy {}
extend DataDef as Copy {}
extend Reloc as Copy {}

extend Body {
    pub(package) fn new() Body {
        let mut b = Body::empty();
        b.lines.push(Loc { file: 0, line: 0, col: 0 });
        return b;
    }

    pub(package) const fn empty() Body {
        return Body { sig: NONE };
    }

    pub(package) fn clear(self: &mut Self) {
        self.insts.truncate(0);
        self.locs.truncate(0);
        self.blocks.truncate(0);
        self.params.truncate(0);
        self.pool.truncate(0);
        self.words.truncate(0);
        self.slots.truncate(0);
        self.syms.truncate(0);
        self.msgs.truncate(0);
        self.lines.truncate(0);
        self.lines.push(Loc { file: 0, line: 0, col: 0 });
        self.inl.truncate(0);
        self.sig = NONE;
        self.refs.truncate(0);
        self.owned.truncate(0);
        self.bools = 0;
        self.ranges.truncate(0);
        self.rels.truncate(0);
        self.field_ranges.truncate(0);
        self.field_rels.truncate(0);
        self.fmath = 0;
        self.scopes.truncate(0);
        self.counts.truncate(0);
        self.ct = false;
        self.sec_params = 0;
        self.cpu = Cpu::none();
        self.naked = false;
        self.tail_call = false;
        self.pflags = 0;
        self.seed_ret_flags = 0;
        self.seed_ret_rel = 0;
        self.seed_ret_lo = 0;
        self.seed_ret_hi = 0;
        self.cur = 0;
    }

    pub(package) const fn same(self: &Self, o: &Body) bool {
        return self.insts == o.insts && self.blocks == o.blocks && self.params == o.params && self.pool == o.pool && self.words == o.words && self.slots == o.slots && self.syms == o.syms && self.msgs == o.msgs && self.locs == o.locs && self.lines == o.lines && self.inl == o.inl && self.sig == o.sig && self.refs == o.refs && self.owned == o.owned && self.bools == o.bools && self.ranges == o.ranges && self.rels == o.rels && self.field_ranges == o.field_ranges && self.field_rels == o.field_rels && self.counts == o.counts && self.fmath == o.fmath && self.scopes == o.scopes && self.ct == o.ct && self.sec_params == o.sec_params && self.cpu == o.cpu && self.naked == o.naked && self.tail_call == o.tail_call && self.pflags == o.pflags && self.seed_ret_flags == o.seed_ret_flags && self.seed_ret_rel == o.seed_ret_rel && self.seed_ret_lo == o.seed_ret_lo && self.seed_ret_hi == o.seed_ret_hi;
    }

    pub(package) fn copy_meta_into(self: &Self, o: &mut Body) {
        o.clear();
        o.pool.extend_copy(&self.pool);
        o.words.extend_copy(&self.words);
        o.slots.extend_copy(&self.slots);
        o.syms.extend_copy(&self.syms);
        o.msgs.extend_copy(&self.msgs);
        o.lines.truncate(0);
        o.lines.extend_copy(&self.lines);
        o.sig = self.sig;
        o.refs.extend_copy(&self.refs);
        o.owned.extend_copy(&self.owned);
        o.bools = self.bools;
        o.ranges.extend_copy(&self.ranges);
        o.rels.extend_copy(&self.rels);
        o.field_ranges.extend_copy(&self.field_ranges);
        o.field_rels.extend_copy(&self.field_rels);
        o.counts.extend_copy(&self.counts);
        o.fmath = self.fmath;
        o.ct = self.ct;
        o.sec_params = self.sec_params;
        o.cpu = self.cpu;
        o.naked = self.naked;
        o.tail_call = self.tail_call;
        o.pflags = self.pflags;
        o.seed_ret_flags = self.seed_ret_flags;
        o.seed_ret_rel = self.seed_ret_rel;
        o.seed_ret_lo = self.seed_ret_lo;
        o.seed_ret_hi = self.seed_ret_hi;
    }

    pub(package) fn copy_into(self: &Self, o: &mut Body) {
        assign(&mut o.insts, &self.insts);
        assign(&mut o.locs, &self.locs);
        assign(&mut o.blocks, &self.blocks);
        assign(&mut o.params, &self.params);
        assign(&mut o.pool, &self.pool);
        assign(&mut o.words, &self.words);
        assign(&mut o.slots, &self.slots);
        assign(&mut o.syms, &self.syms);
        assign(&mut o.msgs, &self.msgs);
        assign(&mut o.lines, &self.lines);
        assign(&mut o.inl, &self.inl);
        o.sig = self.sig;
        assign(&mut o.refs, &self.refs);
        assign(&mut o.owned, &self.owned);
        o.bools = self.bools;
        assign(&mut o.ranges, &self.ranges);
        assign(&mut o.rels, &self.rels);
        assign(&mut o.field_ranges, &self.field_ranges);
        assign(&mut o.field_rels, &self.field_rels);
        o.fmath = self.fmath;
        assign(&mut o.scopes, &self.scopes);
        assign(&mut o.counts, &self.counts);
        o.ct = self.ct;
        o.sec_params = self.sec_params;
        o.cpu = self.cpu;
        o.naked = self.naked;
        o.tail_call = self.tail_call;
        o.pflags = self.pflags;
        o.seed_ret_flags = self.seed_ret_flags;
        o.seed_ret_rel = self.seed_ret_rel;
        o.seed_ret_lo = self.seed_ret_lo;
        o.seed_ret_hi = self.seed_ret_hi;
        o.cur = 0;
    }

    pub(package) fn compact(self: &Self) Body {
        return Body {
            insts: exact(&self.insts),
            locs: exact(&self.locs),
            blocks: exact(&self.blocks),
            params: exact(&self.params),
            pool: exact(&self.pool),
            words: exact(&self.words),
            slots: exact(&self.slots),
            syms: exact(&self.syms),
            msgs: exact(&self.msgs),
            lines: exact(&self.lines),
            inl: exact(&self.inl),
            sig: self.sig,
            refs: exact(&self.refs),
            owned: exact(&self.owned),
            bools: self.bools,
            ranges: exact(&self.ranges),
            rels: exact(&self.rels),
            field_ranges: exact(&self.field_ranges),
            field_rels: exact(&self.field_rels),
            fmath: self.fmath,
            scopes: exact(&self.scopes),
            counts: exact(&self.counts),
            ct: self.ct,
            sec_params: self.sec_params,
            cpu: self.cpu,
            naked: self.naked,
            tail_call: self.tail_call,
            pflags: self.pflags,
            seed_ret_flags: self.seed_ret_flags,
            seed_ret_rel: self.seed_ret_rel,
            seed_ret_lo: self.seed_ret_lo,
            seed_ret_hi: self.seed_ret_hi,
            cur: 0,
        };
    }
    pub(package) fn take_compact(self: &mut Self) Body {
        return Body {
            insts: settle(&mut self.insts),
            locs: settle(&mut self.locs),
            blocks: settle(&mut self.blocks),
            params: settle(&mut self.params),
            pool: settle(&mut self.pool),
            words: settle(&mut self.words),
            slots: settle(&mut self.slots),
            syms: settle(&mut self.syms),
            msgs: settle(&mut self.msgs),
            lines: settle(&mut self.lines),
            inl: settle(&mut self.inl),
            sig: self.sig,
            refs: settle(&mut self.refs),
            owned: settle(&mut self.owned),
            bools: self.bools,
            ranges: settle(&mut self.ranges),
            rels: settle(&mut self.rels),
            field_ranges: settle(&mut self.field_ranges),
            field_rels: settle(&mut self.field_rels),
            fmath: self.fmath,
            scopes: settle(&mut self.scopes),
            counts: settle(&mut self.counts),
            ct: self.ct,
            sec_params: self.sec_params,
            cpu: self.cpu,
            naked: self.naked,
            tail_call: self.tail_call,
            pflags: self.pflags,
            seed_ret_flags: self.seed_ret_flags,
            seed_ret_rel: self.seed_ret_rel,
            seed_ret_lo: self.seed_ret_lo,
            seed_ret_hi: self.seed_ret_hi,
            cur: 0,
        };
    }

    pub(package) fn compact_pool(self: &mut Self, s: &mut PoolScratch) {
        let map = &mut s.map;
        let out = &mut s.out;
        map.truncate(0);
        map.resize_default(self.pool.len());
        out.truncate(0);
        if self.sig != NONE {
            self.sig = self.move_sig(self.sig, map, out);
        }
        for i in 0..self.insts.len() {
            let mut t = self.insts[i];
            let f = op_form(t.op);
            if f == F_CALL || f == F_CALLIND {
                t.b = self.move_sig(t.b, map, out);
                t.c = self.move_range(t.c, t.aux, map, out);
            } else if f == F_VOP || f == F_ASM {
                t.a = self.move_range(t.a, t.b, map, out);
                if f == F_ASM {
                    t.c = self.move_range(
                        t.c,
                        4 + 2 * asm_nout(self, t.c) + asm_nin(self, t.c) + asm_nclob(self, t.c),
                        map,
                        out,
                    );
                } else if t.c != VNONE {
                    t.c = self.move_range(t.c, 1 + self.pool[t.c as usize], map, out);
                }
            } else if f == F_JMP {
                t.a = self.move_edge(t.a, map, out);
            } else if f == F_BR {
                t.b = self.move_edge(t.b, map, out);
                t.c = self.move_edge(t.c, map, out);
            } else if f == F_SWITCH {
                let n = t.aux as u32 + 1;
                let m = map[t.c as usize];
                if m != 0 && (m & 0xFFFFFFFF) as u32 >= n {
                    t.c = (m >> 32) as u32 - 1;
                } else {
                    let at = out.len() as u32;
                    map[t.c as usize] = at as u64 + 1 << 32 | n as u64;
                    for k in 0..n {
                        out.push(self.pool[(t.c + k) as usize]);
                    }
                    for k in 0..n {
                        let e = out[(at + k) as usize];
                        out[(at + k) as usize] = self.move_edge(e, map, out);
                    }
                    t.c = at;
                }
            }
            self.insts[i] = t;
        }
        assign(&mut self.pool, out);
        if self.pool.capacity() > out.len() * 2 + 64 {
            self.pool.shrink_to_fit();
        }
        self.compact_lines(&mut s.lmap);
    }

    pub(package) fn compact_excess(self: &mut Self, s: &mut PoolScratch) {
        if self.pool.len() > self.insts.len() * 2 + 64 || vec_excess(&self.lines) {
            self.compact_pool(s);
        }
        let need = vec_excess(&self.insts) || vec_excess(&self.locs) || vec_excess(&self.blocks) || vec_excess(
            &self.params,
        ) || vec_excess(&self.pool) || vec_excess(&self.words) || vec_excess(&self.slots) || vec_excess(&self.syms) || vec_excess(
            &self.msgs,
        ) || vec_excess(&self.lines) || vec_excess(&self.inl) || vec_excess(&self.refs) || vec_excess(&self.owned) || vec_excess(
            &self.ranges,
        ) || vec_excess(&self.rels) || vec_excess(&self.field_ranges) || vec_excess(&self.field_rels) || vec_excess(
            &self.scopes,
        ) || vec_excess(&self.counts);
        if need {
            *self = self.take_compact();
        }
    }

    /// Free code, block, metadata, and analysis vectors while leaving `naked`, `tail_call`,
    /// `sig`, and `pool` intact so concurrent native pieces can safely inspect callee ABI facts.
    pub(package) fn release_code(self: &mut Self) {
        self.insts = Vector::<Inst>::new();
        self.locs = Vector::<u32>::new();
        self.blocks = Vector::<Block>::new();
        self.params = Vector::<u8>::new();
        self.words = Vector::<u64>::new();
        self.slots = Vector::<Slot>::new();
        self.syms = Vector::<u32>::new();
        self.msgs = Vector::<u32>::new();
        self.lines = Vector::<Loc>::new();
        self.inl = Vector::<u32>::new();
        self.refs = Vector::<u32>::new();
        self.owned = Vector::<u64>::new();
        self.ranges = Vector::<u64>::new();
        self.rels = Vector::<u64>::new();
        self.field_ranges = Vector::<u64>::new();
        self.field_rels = Vector::<u64>::new();
        self.scopes = Vector::<Scope>::new();
        self.counts = Vector::<u64>::new();
    }

    pub(package) fn compact_lines(self: &mut Self, map: &mut Vector<u32>) {
        let n = self.lines.len();
        map.truncate(0);
        map.resize_default(n);
        map[0] = 1;
        for i in 0..self.locs.len() {
            map[self.locs[i] as usize] = 1;
        }
        for i in 0..self.inl.len() {
            map[self.inl[i] as usize] = 1;
        }
        for k in 0..self.scopes.len() {
            map[self.scopes[k].site as usize] = 1;
        }
        let mut m: usize = 0;
        for k in 0..n {
            if map[k] != 0 {
                self.lines[m] = self.lines[k];
                map[k] = m as u32;
                m += 1;
            }
        }
        if m == n {
            return;
        }
        self.lines.truncate(m);
        if self.lines.capacity() > m * 2 + 64 {
            self.lines.shrink_to_fit();
        }
        for i in 0..self.locs.len() {
            self.locs[i] = map[self.locs[i] as usize];
        }
        for i in 0..self.inl.len() {
            self.inl[i] = map[self.inl[i] as usize];
        }
        for k in 0..self.scopes.len() {
            self.scopes.index_mut(k).site = map[self.scopes[k].site as usize];
        }
    }

    fn move_range(self: &Self, at: u32, n: u32, map: &mut Vector<u64>, out: &mut Vector<u32>) u32 {
        if n == 0 {
            return out.len() as u32;
        }
        let m = map[at as usize];
        if m != 0 && (m & 0xFFFFFFFF) as u32 >= n {
            return (m >> 32) as u32 - 1;
        }
        let to = out.len() as u32;
        map[at as usize] = to as u64 + 1 << 32 | n as u64;
        out.extend_from_slice(self.pool[at as usize..(at + n) as usize]);
        return to;
    }

    fn move_edge(self: &Self, e: u32, map: &mut Vector<u64>, out: &mut Vector<u32>) u32 {
        return self.move_range(e, 2 + self.pool[e as usize + 1], map, out);
    }

    pub(package) fn signature_only(self: &Self) Body {
        let mut d = Body::new();
        let mut map = Vector::<u64>::new();
        self.signature_only_into(&mut d, &mut map);
        return d;
    }

    pub(package) fn signature_only_into(self: &Self, d: &mut Body, map: &mut Vector<u64>) {
        d.clear();
        if self.sig != NONE {
            map.truncate(0);
            map.resize_default(self.pool.len());
            d.sig = self.move_sig(self.sig, map, &mut d.pool);
        }
        d.refs.extend_copy(&self.refs);
        d.naked = self.naked;
        d.tail_call = self.tail_call;
    }

    fn move_sig(self: &Self, s: u32, map: &mut Vector<u64>, out: &mut Vector<u32>) u32 {
        let n = 3 + self.pool[s as usize];
        let m = map[s as usize];
        if m != 0 && (m & 0xFFFFFFFF) as u32 >= n {
            return (m >> 32) as u32 - 1;
        }
        let to = self.move_range(s, n, map, out);
        for k in 2..n {
            let w = out[(to + k) as usize];
            if (w & AGG) != 0 {
                let l = w & ~AGG;
                out[(to + k) as usize] = AGG | self.move_range(l, 3 + 2 * self.pool[l as usize + 2], map, out);
            }
        }
        return to;
    }

    pub(package) fn add_block(self: &mut Self, types: []u8) u32 {
        self.blocks.push(
            Block {
                start: self.insts.len() as u32,
                len: 0,
                param_start: self.params.len() as u32,
                param_len: types.len() as u16,
                flags: 0,
            },
        );
        for i in 0..types.len() {
            self.params.push(types[i]);
        }
        return self.blocks.len() as u32 - 1;
    }

    pub(package) const fn param(self: &Self, k: u32, i: u32) Value {
        return VPARAM | self.blocks[k as usize].param_start + i;
    }

    pub(package) fn begin(self: &mut Self, k: u32) {
        let blk = self.blocks.index_mut(k as usize);
        blk.start = self.insts.len() as u32;
        blk.len = 0;
        self.cur = k;
    }

    pub(package) const fn current(self: &Self) u32 {
        return self.cur;
    }

    pub(package) fn pop(self: &mut Self) {
        let _ = self.insts.pop();
        let _ = self.locs.pop();
        self.blocks.index_mut(self.cur as usize).len -= 1;
    }

    pub(package) fn emit(self: &mut Self, i: Inst, loc: u32) Value {
        self.insts.push(i);
        self.locs.push(loc);
        self.blocks.index_mut(self.cur as usize).len += 1;
        return self.insts.len() as u32 - 1;
    }

    pub(package) fn loc(self: &mut Self, l: Loc) u32 {
        if l.line == 0 {
            return 0;
        }
        let k = self.lines.len() - 1;
        let last = self.lines[k];
        if k != 0 && last.file == l.file && last.line == l.line && last.col == l.col {
            return k as u32;
        }
        self.lines.push(l);
        return self.lines.len() as u32 - 1;
    }

    pub(package) fn pool_list(self: &mut Self, vs: []u32) u32 {
        let at = self.pool.len() as u32;
        for i in 0..vs.len() {
            self.pool.push(vs[i]);
        }
        return at;
    }

    pub(package) fn edge(self: &mut Self, target: u32, args: []Value) u32 {
        let at = self.pool.len() as u32;
        self.pool.push(target);
        self.pool.push(args.len() as u32);
        for i in 0..args.len() {
            self.pool.push(args[i]);
        }
        return at;
    }

    pub(package) fn signature(self: &mut Self, params: []u32, nfixed: u32, variadic: bool, ret: u32) u32 {
        let at = self.pool.len() as u32;
        self.pool.push(params.len() as u32);
        self.pool.push(nfixed | ast::pick(variadic, SIG_VARIADIC, 0));
        self.pool.push(ret);
        for i in 0..params.len() {
            self.pool.push(params[i]);
        }
        return at;
    }

    pub(package) fn layout(self: &mut Self, size: u32, align_log2: u32, leaves: [](u32, u8)) u32 {
        let at = self.pool.len() as u32;
        self.pool.push(size);
        self.pool.push(align_log2);
        self.pool.push(leaves.len() as u32);
        for i in 0..leaves.len() {
            self.pool.push(leaves[i].0);
            self.pool.push(leaves[i].1);
        }
        return at;
    }

    pub(package) fn slot(self: &mut Self, size: u32, align_log2: u8) u32 {
        self.slots.push(Slot { size: size, align_log2: align_log2, owned_mask: 0 });
        return self.slots.len() as u32 - 1;
    }

    @always_inline
    pub(package) const fn type_of(self: &Self, v: Value) u8
        panics if (v & VPARAM) != 0 && (v & ~VPARAM) as int >= self.params.view().len() || (v & (VPARAM | VFLAG)) == 0 && v as int >= self.insts.view().len()
    {
        if (v & VPARAM) != 0 {
            return self.params[(v & ~VPARAM) as usize];
        }
        if (v & VFLAG) != 0 {
            return T_I8;
        }
        return self.insts[v as usize].ty;
    }

    pub(package) const fn edge_target(self: &Self, e: u32) u32
        panics if e as int >= self.pool.len() as int
    {
        return self.pool[e as usize];
    }

    pub(package) const fn edge_nargs(self: &Self, e: u32) u32
        panics if e as int + 1 >= self.pool.len() as int
    {
        return self.pool[e as usize + 1];
    }

    pub(package) const fn edge_arg(self: &Self, e: u32, i: u32) Value
        panics if e as int + 2 + i as int >= self.pool.len() as int
    {
        return self.pool[e as usize + 2 + i as usize];
    }

    @inline
    pub(package) fn push_at(self: &mut Self, t: Inst, from: u32) Value {
        let v = self.insts.len() as u32;
        self.insts.push(t);
        self.locs.push(self.locs[from as usize]);
        if self.inl.len() != 0 {
            self.inl.push(self.inl[from as usize]);
        }
        return v;
    }

    pub(package) fn succ_edges(self: &Self, t: Inst, out: &mut Vector<u32>) {
        out.truncate(0);
        if t.op == O_JMP {
            out.push(t.a);
        } else if t.op == O_BR {
            out.push(t.b);
            out.push(t.c);
        } else if t.op == O_SWITCH {
            self.switch_edges(t, out);
        }
    }

    @noinline
    fn switch_edges(self: &Self, t: Inst, out: &mut Vector<u32>) {
        for k in 0..t.aux as u32 + 1 {
            out.push(self.switch_edge(t, k));
        }
    }

    @always_inline
    pub(package) const fn switch_edge(self: &Self, t: Inst, k: u32) u32 {
        return self.pool[(t.c + k) as usize];
    }
}

extend Body {
    pub(package) fn ref_sym(self: &mut Self, s: u32) u32 {
        for i in 0..self.syms.len() {
            if self.syms[i] == s {
                return i as u32;
            }
        }
        self.syms.push(s);
        return self.syms.len() as u32 - 1;
    }

    pub(package) fn ref_msg(self: &mut Self, m: u32) u32 {
        for i in 0..self.msgs.len() {
            if self.msgs[i] == m {
                return i as u32;
            }
        }
        self.msgs.push(m);
        return self.msgs.len() as u32 - 1;
    }
}

pub(package) const CPU_VROUND: u32 = 1;
pub(package) const CPU_POPCNT: u32 = 2;
pub(package) const CPU_SSE41: u32 = 4;
pub(package) const CPU_VTBL: u32 = 8;
pub(package) const CPU_ADDSUB: u32 = 16;
pub(package) const CPU_LZCNT: u32 = 32;
pub(package) const CPU_LSE: u32 = 64;
pub(package) const CPU_RCPC: u32 = 128;
pub(package) const CPU_FMA: u32 = 256;
pub(package) const CPU_CSSC: u32 = 512;
pub(package) const CPU_BMI1: u32 = 1024;
pub(package) const CPU_BMI2: u32 = 2048;
pub(package) const CPU_MOVBE: u32 = 4096;
pub(package) const CPU_RELAXED: u32 = 8192;
pub(package) const CPU_VPRED: u32 = 16384;
pub(package) const CPU_VNNI: u32 = 32768;
pub(package) const CPU_DOT_SUM: u32 = 65536;
pub(package) const CPU_ATOMICS: u32 = 131072;
pub(package) const CPU_SCALAR: u32 = CPU_POPCNT | CPU_LZCNT | CPU_LSE | CPU_RCPC | CPU_FMA | CPU_CSSC | CPU_BMI1 | CPU_BMI2 | CPU_MOVBE;

/// Per-body CPU feature capability record: `own == false` inherits `Package.cpu`, while
/// `own == true` overrides for `@target_feature` functions or runtime multiversioned copies.
@derive(Eq, Hash)
pub(package) struct Cpu {
    pub(package) own: bool,
    pub(package) atomics: bool,
    pub(package) vector: u32,
    pub(package) vec_bits: u32,
    pub(package) vec_perm3: u8,
    pub(package) vec_mulw: u16,
    pub(package) vec_dot: u16,
    pub(package) vround: bool,
    pub(package) popcnt: bool,
    pub(package) sse41: bool,
    pub(package) vtbl: bool,
    pub(package) addsub: bool,
    pub(package) lzcnt: bool,
    pub(package) lse: bool,
    pub(package) rcpc: bool,
    pub(package) half: u8,
    pub(package) fma: bool,
    pub(package) cssc: bool,
    pub(package) bmi1: bool,
    pub(package) bmi2: bool,
    pub(package) movbe: bool,
    pub(package) relaxed: bool,
    pub(package) vpred: bool,
    pub(package) vnni: bool,
    pub(package) dot_sum: bool,
}

extend Cpu as Copy {}

extend Cpu {
    pub(package) const fn none() Cpu {
        return Cpu { half: HALF_NONE };
    }

    pub(package) const fn flags(self: &Self) u32 {
        return self.vround as u32 * CPU_VROUND | self.popcnt as u32 * CPU_POPCNT | self.sse41 as u32 * CPU_SSE41 | self.vtbl as u32 * CPU_VTBL | self.addsub as u32 * CPU_ADDSUB | self.lzcnt as u32 * CPU_LZCNT | self.lse as u32 * CPU_LSE | self.rcpc as u32 * CPU_RCPC | self.fma as u32 * CPU_FMA | self.cssc as u32 * CPU_CSSC | self.bmi1 as u32 * CPU_BMI1 | self.bmi2 as u32 * CPU_BMI2 | self.movbe as u32 * CPU_MOVBE | self.relaxed as u32 * CPU_RELAXED | self.vpred as u32 * CPU_VPRED | self.vnni as u32 * CPU_VNNI | self.dot_sum as u32 * CPU_DOT_SUM | self.atomics as u32 * CPU_ATOMICS;
    }

    pub(package) const fn of_words(vector: u32, bits: u32, perm3: u32, mulw: u32, dot: u32, f: u32, half: u32) Cpu {
        return Cpu {
            own: true,
            vector: vector,
            vec_bits: bits,
            vec_perm3: perm3 as u8,
            vec_mulw: mulw as u16,
            vec_dot: dot as u16,
            vround: (f & CPU_VROUND) != 0,
            popcnt: (f & CPU_POPCNT) != 0,
            sse41: (f & CPU_SSE41) != 0,
            vtbl: (f & CPU_VTBL) != 0,
            addsub: (f & CPU_ADDSUB) != 0,
            lzcnt: (f & CPU_LZCNT) != 0,
            lse: (f & CPU_LSE) != 0,
            rcpc: (f & CPU_RCPC) != 0,
            half: half as u8,
            fma: (f & CPU_FMA) != 0,
            cssc: (f & CPU_CSSC) != 0,
            bmi1: (f & CPU_BMI1) != 0,
            bmi2: (f & CPU_BMI2) != 0,
            movbe: (f & CPU_MOVBE) != 0,
            relaxed: (f & CPU_RELAXED) != 0,
            vpred: (f & CPU_VPRED) != 0,
            vnni: (f & CPU_VNNI) != 0,
            dot_sum: (f & CPU_DOT_SUM) != 0,
            atomics: (f & CPU_ATOMICS) != 0,
        };
    }

    pub(package) const fn with_flags(self: &Self, f: u32) Cpu {
        let mut c = *self;
        c.popcnt = c.popcnt || (f & CPU_POPCNT) != 0;
        c.lzcnt = c.lzcnt || (f & CPU_LZCNT) != 0;
        c.lse = c.lse || (f & CPU_LSE) != 0;
        c.rcpc = c.rcpc || (f & CPU_RCPC) != 0;
        c.fma = c.fma || (f & CPU_FMA) != 0;
        c.cssc = c.cssc || (f & CPU_CSSC) != 0;
        c.bmi1 = c.bmi1 || (f & CPU_BMI1) != 0;
        c.bmi2 = c.bmi2 || (f & CPU_BMI2) != 0;
        c.movbe = c.movbe || (f & CPU_MOVBE) != 0;
        return c;
    }

    pub(package) const fn within(self: &Self, o: Cpu) bool {
        let bits = (self.vec_bits & ~o.vec_bits) == 0 && (self.vec_mulw & ~o.vec_mulw) == 0 && (self.vec_dot & ~o.vec_dot) == 0;
        let perm = self.vec_perm3 == 0 || self.vec_perm3 == o.vec_perm3;
        let flags = (!self.vround || o.vround) && (!self.popcnt || o.popcnt) && (!self.sse41 || o.sse41) && (!self.vtbl || o.vtbl) && (!self.addsub || o.addsub) && (!self.lzcnt || o.lzcnt) && (!self.lse || o.lse) && (!self.rcpc || o.rcpc) && (!self.fma || o.fma) && (!self.cssc || o.cssc) && (!self.bmi1 || o.bmi1) && (!self.bmi2 || o.bmi2) && (!self.movbe || o.movbe) && (!self.relaxed || o.relaxed) && (!self.vpred || o.vpred) && (!self.vnni || o.vnni) && (!self.dot_sum || o.dot_sum) && (!self.atomics || o.atomics);
        return self.vector <= o.vector && bits && perm && flags && self.half <= o.half;
    }
}

pub(package) const fn const_byte_vec(b: &Body, v: Value) (bool, u8) {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return (false, 0);
    }
    let t = b.insts[v as usize];
    if t.op == O_SPLAT && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
        let s = b.insts[t.a as usize];
        if s.op == O_ICONST && type_bytes(lane_type(t.ty), 8) == 1 {
            return (true, (s.a & 0xFF) as u8);
        }
        return (false, 0);
    }
    if t.op != O_WCONST || t.b == 0 {
        return (false, 0);
    }
    let w0 = b.words[t.a as usize];
    let k = (w0 & 0xFF) as u8;
    if w0 != (k as u64).wrapping_mul(0x0101010101010101u64) {
        return (false, 0);
    }
    for j in 1..t.b as usize {
        if b.words[t.a as usize + j] != w0 {
            return (false, 0);
        }
    }
    return (true, k);
}

/// Target CPU tier for LIR auto-vectorization multiversioning, corresponding to `Package.simd_levels[k]`.
@derive(Copy)
pub(package) struct SimdTier {
    pub(package) cpu: Cpu,
    pub(package) cmp_eq: bool,
}

/// Synthesized tier-specialized body emitted by `Run::job_worker` for runtime dispatch level `tier` (1-indexed).
pub(package) struct TierClone {
    pub(package) tier: u8,
    pub(package) cmp_eq: bool,
    pub(package) body: Body,
}

/// Compilation package owning shared name/file/symbol/message/data/body tables, target and
/// ABI capabilities, and optional incremental held records (`Held`).
pub(package) struct Package {
    pub(package) ptr_bytes: u32,
    pub(package) vec_regs: u32,
    pub(package) pic: bool,
    pub(package) no_plt: bool,
    pub(package) debug: bool,
    /// Functions in this package cannot migrate between OS threads across calls (no M:N coroutine
    /// preemption): `O_SYMADDR` on `SK_TLS` stays invariant across calls and can be CSE'd/LICM'd.
    pub(package) no_coro_migrate: bool,
    /// Omit `__LD,__compact_unwind` and `__DWARF,__sc_calls` from Mach-O objects (external `nounwind` IR).
    pub(package) no_unwind: bool,
    pub(package) comp_dir: String,
    pub(package) omit_fp: bool,
    pub(package) tail: bool,
    pub(package) copy_flags: Vector<u32>,
    pub(package) simd_tiers: Vector<SimdTier>,
    pub(package) dit: u8,
    pub(package) sve_byte: bool,
    pub(package) protect: u8,
    pub(package) vops: u8,
    pub(package) vec_mulh: u8,
    pub(package) vec_accs: u32,
    pub(package) vec_homes: u32,
    pub(package) vec_homes_call: u32,
    pub(package) vec_temps: u32,
    pub(package) vec_sat: u8,
    pub(package) vec_absd: u8,
    pub(package) vec_sumw: u16,
    pub(package) vec_ld3: u8,
    pub(package) vfloat: bool,
    pub(package) vround_away: bool,
    pub(package) mul_high: bool,
    pub(package) bswap: bool,
    pub(package) bitrev: bool,
    pub(package) vucmp: bool,
    pub(package) ccmp: bool,
    pub(package) postinc: bool,
    pub(package) store_pairs: bool,
    pub(package) fill_inline: bool,
    pub(package) wide_ivs: bool,
    pub(package) arg_copy: u32,
    pub(package) ret_regs: u32,
    pub(package) c_ret_regs: u32,
    pub(package) hfa_regs: bool,
    pub(package) apairs: bool,
    pub(package) sum_trees: bool,
    pub(package) vec_reduce: u8,
    pub(package) pairs: bool,
    pub(package) align_loops: bool,
    pub(package) fit_lines: bool,
    pub(package) mask_bits: bool,
    pub(package) cmp_bits: bool,
    pub(package) lane_insert: bool,
    pub(package) lane_mem: bool,
    pub(package) sw_prefetch: bool,
    pub(package) ipra_clob: Vector<u64>,
    pub(package) ipra_owner: Vector<u32>,
    pub(package) ipra_scc: Vector<u32>,
    pub(package) ipra_avoid: Vector<u64>,
    pub(package) wasm_mv: Vector<bool>,
    pub(package) vminnum: u8,
    pub(package) isa: str<'static>,
    pub(package) switch_tree: bool,
    pub(package) switch_tables: bool,
    pub(package) fmath: u8,
    pub(package) cpu: Cpu,
    pub(package) vec_max: u32,
    pub(package) split: u8,
    pub(package) names: nm::Names,
    pub(package) files: Vector<u32>,
    pub(package) syms: Vector<Sym>,
    pub(package) msgs: Vector<u32>,
    pub(package) data: Vector<DataDef>,
    pub(package) bytes: Vector<u8>,
    pub(package) relocs: Vector<Reloc>,
    pub(package) bodies: Vector<Body>,
    pub(package) decls: Vector<Body>,
    pub(package) held: Held,
    pub(package) dyn_used: Set<u64>,
    pub(package) dyn_own: Vector<Vector<u64>>,
    pub(package) dyn_tabs: Vector<(u32, u64)>,
    pub(package) spans: Vector<u64>,
    pub(package) ext_sums: Map<u32, BodySum>,
    pub(package) unit_open: Vector<bool>,
    file_of: Vector<u32>,
    sym_of: Vector<u32>,
    msg_of: Vector<u32>,
}

/// Replayed-TU definitions appended past the package's own bodies and data (`lir::hold`):
/// read by the optimizer for inlining and constant folding, then removed by [`Package::drop_held`]
/// before code generation.
pub(package) struct Held {
    pub(package) body: u32,
    pub(package) data: u32,
    pub(package) bytes: u32,
    pub(package) relocs: u32,
    pub(package) data_end: u32,
    pub(package) bytes_end: u32,
    pub(package) relocs_end: u32,
    pub(package) syms: Vector<u32>,
    pub(package) flags: Vector<u16>,
    pub(package) pre_insts: Vector<u32>,
    pub(package) fx: Vector<u8>,
    pub(package) wargs: Vector<u64>,
    pub(package) esc: Vector<u64>,
    pub(package) sums: Vector<BodySum>,
    pub(package) span_at: Vector<u32>,
    pub(package) spans: Vector<u64>,
    pub(package) at: Vector<u32>,
    pub(package) calls: Vector<u32>,
    pub(package) pm_calls: Vector<u32>,
    pub(package) emit_refs: Vector<u32>,
    pub(package) emit_data_refs: Vector<u32>,
    pub(package) keys: Vector<u128>,
    pub(package) dsyms: Vector<u32>,
    pub(package) dalign: Map<u32, u8>,
}

pub(package) const HELD_SHAPE: u16 = 1;
pub(package) const HELD_OK: u16 = 2;
pub(package) const HELD_COLD: u16 = 4;
pub(package) const HELD_ALWAYS: u16 = 8;
pub(package) const HELD_SEC: u16 = 16;
pub(package) const HELD_USED: u16 = 32;
pub(package) const HELD_NOINLINE: u16 = 64;
pub(package) const HELD_INTERNAL: u16 = 128;
pub(package) const HELD_PKG_INTERNAL: u16 = 256;
pub(package) const HELD_RARE_CALLEE: u16 = 512;
pub(package) const HELD_HOT: u16 = 1024;
pub(package) const HELD_NO_RETAIN: u16 = 2048;
pub(package) const HELD_OC_BODY: u16 = 4096;
pub(package) const HELD_NO_PM: u16 = 8192;
pub(package) const HELD_INLINE_HINT: u16 = 16384;

extend Held {
    pub(package) const fn new() Held {
        return Held { body: NONE, data: NONE };
    }
}

extend Package {
    pub(package) const fn held_bodies(self: &Self) usize {
        return ast::pick(self.held.body == NONE, self.bodies.len(), self.held.body as usize);
    }

    pub(package) fn body_owners(self: &Self) Vector<u32> {
        let mut owner = Vector::<u32>::new();
        fill(&mut owner, self.bodies.len(), NONE);
        for s in 0..self.syms.len() {
            let y = self.syms[s];
            if y.kind == SK_FUNC && y.def != NONE {
                owner[y.def as usize] = s as u32;
            }
        }
        return owner;
    }

    pub(package) const fn cpu_of(self: &Self, b: &Body) Cpu {
        return ast::pick(b.cpu.own, b.cpu, self.cpu);
    }

    pub(package) fn new(ptr_bytes: u32) Package {
        return Package {
            ptr_bytes: ptr_bytes,
            vec_regs: 16,
            vec_mulh: 7,
            vec_sat: 7,
            vec_absd: 7,
            vec_sumw: 0x8CE,
            vfloat: true,
            mul_high: true,
            bswap: true,
            bitrev: true,
            vucmp: true,
            ccmp: true,
            fill_inline: true,
            ret_regs: 16,
            c_ret_regs: 16,
            apairs: true,
            sw_prefetch: true,
            sum_trees: true,
            lane_insert: true,
            vminnum: VMIN_EXACT,
            switch_tables: true,
            protect: PROTECT_NONE,
            vec_max: 16,
            cpu: Cpu { vector: 16, vec_bits: 0x0E0F07, vec_perm3: 9, vec_mulw: 0x0707, vround: true },
            names: nm::Names::with_capacity(1 << 8, 1 << 4),
            held: Held::new(),
        };
    }

    pub(package) fn trim_tables(self: &mut Self) u32 {
        if self.dyn_used.contains(&DYN_OUT) {
            return 0;
        }
        let mut cut: u32 = 0;
        let pb = self.ptr_bytes;
        for k in 0..self.dyn_tabs.len() {
            let (s, stem) = self.dyn_tabs[k];
            let d = self.syms[s as usize].def;
            if d == NONE {
                continue;
            }
            let dd = self.data[d as usize];
            let mut n: u32 = 0;
            for r in dd.relocs..dd.relocs + dd.nrelocs {
                let x = self.relocs[r as usize];
                let w = x.offset / pb;
                if w < 2 || self.syms[x.sym as usize].kind != SK_FUNC || self.dyn_used.contains(&dyn_key(stem, w)) {
                    self.relocs.set((dd.relocs + n) as usize, x);
                    n += 1;
                }
            }
            cut += dd.nrelocs - n;
            self.data.index_mut(d as usize).nrelocs = n;
        }
        return cut;
    }

    /// True when compilation unit `u` has no generics, interfaces, inline asm, or C-only fallback,
    /// so private (`Sym.internal`) functions in `u` can only be referenced within `u`'s `own` items.
    pub(package) const fn unit_closed(self: &Self, u: u32) bool {
        return u != NONE && u as usize < self.unit_open.len() && !self.unit_open[u as usize];
    }

    pub(package) fn name(self: &mut Self, s: str) u32 {
        let id = self.names.intern(s);
        while self.sym_of.len() <= id as usize {
            self.file_of.push(0);
            self.sym_of.push(0);
            self.msg_of.push(0);
        }
        return id;
    }

    pub(package) const fn spell(self: &Self, id: u32) str {
        return self.names.spell(id);
    }

    pub(package) fn add_file(self: &mut Self, path: str) u32 {
        let n = self.name(path);
        if self.file_of[n as usize] == 0 {
            self.files.push(n);
            self.file_of[n as usize] = self.files.len() as u32;
        }
        return self.file_of[n as usize] - 1;
    }

    /// Return true if the program defines symbol `s` (either locally or in a replayed TU).
    /// Codegen must query this instead of `Sym.def` so TU replay does not alter referencing code.
    pub(package) const fn defines(self: &Self, s: u32) bool {
        let y = self.syms[s as usize];
        return y.def != NONE || y.unit != NONE;
    }

    pub(package) const fn data_align(self: &Self, s: u32) u8 {
        let y = self.syms[s as usize];
        if y.def != NONE {
            return self.data[y.def as usize].align_log2;
        }
        return switch self.held.dalign.get(&s) {
            Some(a) => *a,
            None => 0,
        };
    }

    pub(package) const fn find_symbol(self: &Self, name: str) u32 {
        let n = self.names.find(name);
        if n < 0 || n as usize >= self.sym_of.len() || self.sym_of[n as usize] == 0 {
            return NONE;
        }
        return self.sym_of[n as usize] - 1;
    }

    pub(package) fn add_symbol(self: &mut Self, name: str, kind: u8, linkage: u8) u32 {
        let n = self.name(name);
        if self.sym_of[n as usize] != 0 {
            return NONE;
        }
        self.syms.push(
            Sym {
                name: n,
                kind: kind,
                linkage: linkage,
                def: NONE,
                unit: NONE,
                sect: NONE,
                used: false,
                no_retain: false,
                temp: false,
                noinline: false,
                always: false,
                inline_hint: false,
                cold: false,
                no_pm: false,
                sec: false,
                fx: if kind == SK_FUNC && pure_libm(name) {
                    0u8
                } else if kind == SK_FUNC && name == "__sc_preempt_check" {
                    FX_PREEMPT
                } else if kind == SK_FUNC && name == "__sc_cancel_tick" {
                    FX_READ | FX_PREEMPT
                } else if kind == SK_FUNC && no_preempt_libc(name) {
                    FX_READ | FX_WRITE | FX_STALL
                } else {
                    FX_READ | FX_WRITE | FX_STALL | FX_PREEMPT
                },
                esc: ~0u64,
                wargs: ~0u64,
                span: NONE,
                alloc: if kind == SK_FUNC {
                    alloc_of(name)
                } else {
                    ALLOC_NONE
                },
                own: false,
                internal: false,
                pkg_internal: false,
                synth: false,
                rare_callee: false,
                hot: false,
                ext: false,
                sig: NONE,
            },
        );
        self.sym_of[n as usize] = self.syms.len() as u32;
        return self.syms.len() as u32 - 1;
    }

    pub(package) fn symbol(self: &mut Self, name: str, kind: u8) u32 {
        let s = self.find_symbol(name);
        if s != NONE {
            return s;
        }
        return self.add_symbol(name, kind, SL_GLOBAL);
    }

    pub(package) fn set_section(self: &mut Self, s: u32, spec: str) {
        let n = self.name(spec);
        let y = self.syms.index_mut(s as usize);
        y.sect = n;
    }

    pub(package) fn add_message(self: &mut Self, text: str) u32 {
        let n = self.name(text);
        if self.msg_of[n as usize] == 0 {
            self.msgs.push(n);
            self.msg_of[n as usize] = self.msgs.len() as u32;
        }
        return self.msg_of[n as usize] - 1;
    }

    pub(package) fn add_data(
        self: &mut Self,
        sym: u32,
        size: u32,
        align_log2: u8,
        readonly: bool,
        init: []u8,
        relocs: []Reloc,
    ) bool {
        if sym as usize >= self.syms.len() || self.syms[sym as usize].kind == SK_FUNC || self.syms[sym as usize].def != NONE || init.len() > size as usize {
            return false;
        }
        for i in 0..relocs.len() {
            if relocs[i].offset as u64 + self.ptr_bytes as u64 > size as u64 || relocs[i].sym as usize >= self.syms.len() {
                return false;
            }
        }
        self.data.push(
            DataDef {
                size: size,
                align_log2: align_log2,
                readonly: readonly,
                bytes: self.bytes.len() as u32,
                nbytes: init.len() as u32,
                relocs: self.relocs.len() as u32,
                nrelocs: relocs.len() as u32,
            },
        );
        for i in 0..init.len() {
            self.bytes.push(init[i]);
        }
        for i in 0..relocs.len() {
            self.relocs.push(relocs[i]);
        }
        self.syms.index_mut(sym as usize).def = self.data.len() as u32 - 1;
        return true;
    }

    pub(package) fn set_ext_summary(self: &mut Self, sym: u32, sum: BodySum) bool {
        if sym as usize >= self.syms.len() || self.syms[sym as usize].kind != SK_FUNC || self.syms[sym as usize].def != NONE {
            return false;
        }
        self.ext_sums.insert(sym, sum);
        self.syms.index_mut(sym as usize).fx = sum.fx;
        self.syms.index_mut(sym as usize).esc = sum.esc;
        self.syms.index_mut(sym as usize).wargs = sum.wargs;
        return true;
    }

    pub(package) const fn ext_summary(self: &Self, sym: u32) Option<BodySum> {
        if self.ext_sums.len() == 0 {
            return None;
        }
        return switch self.ext_sums.get(&sym) {
            Some(v) => Some(*v),
            None => None,
        };
    }

    /// Define function symbol `sym` as a compact copy of `body`; caller must verify `body` via
    /// `lir::verify::check` first. Returns false if `sym` is not an undefined function symbol.
    pub(package) fn define(self: &mut Self, sym: u32, body: &Body) bool {
        if sym as usize >= self.syms.len() || self.syms[sym as usize].kind != SK_FUNC || self.syms[sym as usize].def != NONE {
            return false;
        }
        self.bodies.push(body.compact());
        self.syms.index_mut(sym as usize).def = self.bodies.len() as u32 - 1;
        return true;
    }

    /// Strip held bodies and data definitions after optimization, reverting their symbols to
    /// undefined and shifting post-held optimizer data down into place. Preserves `Sym.sig` on
    /// referenced held functions for wasm and `preserve_most` callers.
    pub(package) fn drop_held(self: &mut Self) {
        if self.held.body == NONE {
            return;
        }
        let mut need = Vector::<bool>::new();
        fill(&mut need, self.syms.len(), false);
        for bi in 0..self.held.body as usize {
            let b = &self.bodies[bi];
            for j in 0..b.insts.len() {
                if b.insts[j].op == O_SYMADDR || b.insts[j].op == O_CALL {
                    need[b.syms[b.insts[j].a as usize] as usize] = true;
                }
            }
        }
        for di in 0..self.data.len() {
            if di >= self.held.data as usize && di < self.held.data_end as usize {
                continue;
            }
            let d = self.data[di];
            for j in 0..d.nrelocs {
                let rs = self.relocs[(d.relocs + j) as usize].sym;
                if self.syms[rs as usize].kind == SK_FUNC {
                    need[rs as usize] = true;
                }
            }
        }
        for k in 0..self.held.syms.len() {
            let s = self.held.syms[k];
            let y = self.syms[s as usize];
            if need[s as usize] && y.sig == NONE && y.def != NONE {
                let d = self.bodies[y.def as usize].signature_only();
                if d.sig != NONE {
                    self.decls.push(d);
                    self.syms.index_mut(s as usize).sig = self.decls.len() as u32 - 1;
                }
            }
            self.syms.index_mut(s as usize).def = NONE;
        }
        for k in 0..self.held.dsyms.len() {
            let d = self.syms[self.held.dsyms[k] as usize].def;
            self.held.dalign.insert(self.held.dsyms[k], self.data[d as usize].align_log2);
            self.syms.index_mut(self.held.dsyms[k] as usize).def = NONE;
        }
        self.bodies.truncate(self.held.body as usize);
        let (de, be, re) = (self.held.data_end, self.held.bytes_end, self.held.relocs_end);
        let nd = de - self.held.data;
        let nb = be - self.held.bytes;
        let nr = re - self.held.relocs;
        for k in de..self.data.len() as u32 {
            let mut d = self.data[k as usize];
            d.bytes -= nb;
            d.relocs -= nr;
            self.data.set((k - nd) as usize, d);
        }
        for j in be..self.bytes.len() as u32 {
            self.bytes[(j - nb) as usize] = self.bytes[j as usize];
        }
        for j in re..self.relocs.len() as u32 {
            self.relocs.set((j - nr) as usize, self.relocs[j as usize]);
        }
        self.data.truncate(self.data.len() - nd as usize);
        self.bytes.truncate(self.bytes.len() - nb as usize);
        self.relocs.truncate(self.relocs.len() - nr as usize);
        if self.bodies.capacity() > self.bodies.len() * 2 + 64 {
            self.bodies.shrink_to_fit();
        }
        if self.data.capacity() > self.data.len() * 2 + 64 {
            self.data.shrink_to_fit();
        }
        if self.bytes.capacity() > self.bytes.len() * 2 + 64 {
            self.bytes.shrink_to_fit();
        }
        if self.relocs.capacity() > self.relocs.len() * 2 + 64 {
            self.relocs.shrink_to_fit();
        }
        for s in 0..self.syms.len() {
            let y = self.syms[s];
            if y.kind != SK_FUNC && y.def != NONE && y.def >= de {
                self.syms.index_mut(s).def = y.def - nd;
            }
        }
        self.held = Held::new();
    }

    pub(package) const fn data_bytes(self: &Self, d: &DataDef) Slice<u8> {
        return self.bytes[d.bytes as usize..(d.bytes + d.nbytes) as usize];
    }

    /// Merge `other` into `self` by symbol name (keeping `self`'s definition on conflict).
    /// Returns false with `self` untouched if pointer widths differ.
    pub(package) fn absorb(self: &mut Self, other: &Package) bool {
        let mut none = Vector::<Body>::new();
        return self.absorb_from(other, &mut none);
    }

    pub(package) fn absorb_move(self: &mut Self, other: &mut Package) bool {
        let mut bs = replace(&mut other.bodies, Vector::<Body>::new());
        let ok = self.absorb_from(other, &mut bs);
        other.bodies = bs;
        return ok;
    }

    fn absorb_from(self: &mut Self, other: &Package, moved: &mut Vector<Body>) bool {
        if other.ptr_bytes != self.ptr_bytes {
            return false;
        }
        let mut fmap = Vector::<u32>::with_capacity(other.files.len());
        for i in 0..other.files.len() {
            fmap.push(self.add_file(other.spell(other.files[i])));
        }
        let mut mmap = Vector::<u32>::with_capacity(other.msgs.len());
        for i in 0..other.msgs.len() {
            mmap.push(self.add_message(other.spell(other.msgs[i])));
        }
        let mut smap = Vector::<u32>::with_capacity(other.syms.len());
        let mut fresh = Vector::<bool>::with_capacity(other.syms.len());
        for i in 0..other.syms.len() {
            let os = other.syms[i];
            let s = self.symbol(other.spell(os.name), os.kind);
            fresh.push(self.syms[s as usize].def == NONE);
            smap.push(s);
            if os.ext {
                self.syms.index_mut(s as usize).ext = true;
            }
            if os.used {
                self.syms.index_mut(s as usize).used = true;
            }
            if os.cold {
                self.syms.index_mut(s as usize).cold = true;
            }
            if os.sect != NONE && self.syms[s as usize].sect == NONE {
                self.syms.index_mut(s as usize).sect = self.name(other.spell(os.sect));
            }
            self.syms.index_mut(s as usize).sec = self.syms[s as usize].sec || os.sec;
            if os.sig != NONE && self.syms[s as usize].sig == NONE {
                self.decls.push(other.decls[os.sig as usize].compact());
                self.syms.index_mut(s as usize).sig = self.decls.len() as u32 - 1;
            }
            if os.def == NONE && self.syms[s as usize].def == NONE {
                if let Some(es) = other.ext_summary(i as u32) {
                    if self.ext_summary(s).is_none() {
                        let _ = self.set_ext_summary(s, es);
                    }
                }
            }
        }
        for i in 0..other.syms.len() {
            let os = other.syms[i];
            if os.def == NONE || !fresh[i] {
                continue;
            }
            let s = smap[i];
            self.syms.index_mut(s as usize).linkage = os.linkage;
            self.syms.index_mut(s as usize).unit = os.unit;
            self.syms.index_mut(s as usize).used = os.used;
            self.syms.index_mut(s as usize).no_retain = os.no_retain;
            self.syms.index_mut(s as usize).temp = os.temp;
            self.syms.index_mut(s as usize).noinline = os.noinline;
            self.syms.index_mut(s as usize).always = os.always;
            self.syms.index_mut(s as usize).inline_hint = os.inline_hint;
            self.syms.index_mut(s as usize).cold = os.cold;
            self.syms.index_mut(s as usize).no_pm = os.no_pm;
            self.syms.index_mut(s as usize).hot = os.hot;
            self.syms.index_mut(s as usize).own = os.own;
            self.syms.index_mut(s as usize).internal = os.internal;
            self.syms.index_mut(s as usize).pkg_internal = os.pkg_internal;
            self.syms.index_mut(s as usize).synth = os.synth;
            self.syms.index_mut(s as usize).rare_callee = os.rare_callee;
            if os.sect != NONE {
                self.syms.index_mut(s as usize).sect = self.name(other.spell(os.sect));
            }
            if os.kind == SK_FUNC {
                let mut b = if moved.len() != 0 {
                    replace(moved.index_mut(os.def as usize), Body::empty())
                } else {
                    other.bodies[os.def as usize].compact()
                };
                for k in 0..b.syms.len() {
                    b.syms[k] = smap[b.syms[k] as usize];
                }
                for k in 0..b.msgs.len() {
                    b.msgs[k] = mmap[b.msgs[k] as usize];
                }
                for k in 1..b.lines.len() {
                    b.lines.index_mut(k).file = fmap[b.lines[k].file as usize];
                }
                self.bodies.push(b);
                self.syms.index_mut(s as usize).def = self.bodies.len() as u32 - 1;
            } else {
                let d = other.data[os.def as usize];
                let mut rs = Vector::<Reloc>::with_capacity(d.nrelocs as usize);
                for k in 0..d.nrelocs {
                    let r = other.relocs[(d.relocs + k) as usize];
                    rs.push(Reloc { offset: r.offset, sym: smap[r.sym as usize], addend: r.addend });
                }
                if !self.add_data(s, d.size, d.align_log2, d.readonly, other.data_bytes(&d), rs[0..rs.len()]) {
                    return false;
                }
            }
        }
        let mut ks = other.dyn_used.iter();
        loop {
            switch ks.next() {
                Some(k) => {
                    self.dyn_used.insert(*k);
                },
                None => {
                    break;
                },
            }
        }
        for u in 0..other.dyn_own.len() {
            while self.dyn_own.len() <= u {
                self.dyn_own.push(Vector::<u64>::new());
            }
            self.dyn_own.index_mut(u).extend_copy(other.dyn_own.at(u));
        }
        for k in 0..other.dyn_tabs.len() {
            let (t, stem) = other.dyn_tabs[k];
            self.dyn_tabs.push((smap[t as usize], stem));
        }
        return true;
    }
}

spec fn u128v(hi: u64, lo: u64) int {
    return hi as int * 18446744073709551616 + lo as int;
}

spec fn m128() int {
    return 340282366920938463463374607431768211456;
}

lemma pair_eq(ah: u64, al: u64, bh: u64, bl: u64)
    ensures u128v(ah, al) == u128v(bh, bl) == (ah == bh && al == bl)
{}

lemma add_carry(a: u64, b: u64)
    ensures a.wrapping_add(b) as int + if a.wrapping_add(b) < a {
        18446744073709551616
    } else {
        0
    } == a as int + b as int
{}

lemma sub_borrow(a: u64, b: u64)
    ensures a.wrapping_sub(b) as int == a as int - b as int + if a < b {
        18446744073709551616
    } else {
        0
    }
{}

lemma add128(ah: u64, al: u64, bh: u64, bl: u64)
    ensures u128v(
        ah.wrapping_add(bh).wrapping_add(
            if al.wrapping_add(bl) < al {
                1u64
            } else {
                0u64
            },
        ),
        al.wrapping_add(bl),
    ) == u128v(ah, al) + u128v(bh, bl) || u128v(
        ah.wrapping_add(bh).wrapping_add(
            if al.wrapping_add(bl) < al {
                1u64
            } else {
                0u64
            },
        ),
        al.wrapping_add(bl),
    ) == u128v(ah, al) + u128v(bh, bl) - m128()
{
    add_carry(al, bl);
}

lemma sub128(ah: u64, al: u64, bh: u64, bl: u64)
    ensures u128v(
        ah.wrapping_sub(bh).wrapping_sub(
            if al < bl {
                1u64
            } else {
                0u64
            },
        ),
        al.wrapping_sub(bl),
    ) == u128v(ah, al) - u128v(bh, bl) || u128v(
        ah.wrapping_sub(bh).wrapping_sub(
            if al < bl {
                1u64
            } else {
                0u64
            },
        ),
        al.wrapping_sub(bl),
    ) == u128v(ah, al) - u128v(bh, bl) + m128()
{
    let br = if al < bl {
        1u64
    } else {
        0u64
    };
    sub_borrow(al, bl);
    sub_borrow(ah, bh);
    sub_borrow(ah.wrapping_sub(bh), br);
}

lemma ult128(ah: u64, al: u64, bh: u64, bl: u64)
    ensures (ah < bh || ah == bh && al < bl) == u128v(ah, al) < u128v(bh, bl)
{}

lemma eq128(ah: u64, al: u64, bh: u64, bl: u64)
    ensures (al ^ bl | ah ^ bh) == 0 == (u128v(ah, al) == u128v(bh, bl))
{
    pair_eq(ah, al, bh, bl);
    assert (al ^ bl | ah ^ bh) == 0 == (ah == bh && al == bl) by {};
}

spec fn s128v(hi: u64, lo: u64) int {
    return (hi as i64) as int * 18446744073709551616 + lo as int;
}

lemma lt128(ah: u64, al: u64, bh: u64, bl: u64)
    ensures (ah as i64) as int - (bh as i64) as int - if al < bl {
        1
    } else {
        0
    } < 0 == s128v(ah, al) < s128v(bh, bl)
    ensures ah as int - bh as int - if al < bl {
        1
    } else {
        0
    } < 0 == u128v(ah, al) < u128v(bh, bl)
{}

lemma mul_split(a: u64, b: u64, h: u64)
    requires h as int == a as int * b as int / 18446744073709551616
    ensures a.wrapping_mul(b) as int + h as int * 18446744073709551616 == a as int * b as int
{}

lemma mul128(ah: u64, al: u64, bh: u64, bl: u64, h: u64)
    requires h as int == al as int * bl as int / 18446744073709551616
    ensures (u128v(ah, al) * u128v(bh, bl) - u128v(
        h.wrapping_add(al.wrapping_mul(bh)).wrapping_add(ah.wrapping_mul(bl)),
        al.wrapping_mul(bl),
    )) % m128() == 0
{
    mul_split(al, bl, h);
}

const fn pair(hi: u64, lo: u64) u128 {
    return hi as u128 << 64usize | lo;
}

lemma shl128(hi: u64, lo: u64, n: u64)
    requires n < 128
    ensures pair(
        if (n & 64) != 0 {
            lo << (n & 63)
        } else {
            hi << (n & 63) | lo >> 1 >> 63 - (n & 63)
        },
        if (n & 64) != 0 {
            0u64
        } else {
            lo << (n & 63)
        },
    ) == pair(hi, lo) << n as usize
{
    if (n & 64) != 0 {} else {}
}

lemma lshr128(hi: u64, lo: u64, n: u64)
    requires n < 128
    ensures pair(
        if (n & 64) != 0 {
            0u64
        } else {
            hi >> (n & 63)
        },
        if (n & 64) != 0 {
            hi >> (n & 63)
        } else {
            lo >> (n & 63) | hi << 1 << 63 - (n & 63)
        },
    ) == pair(hi, lo) >> n as usize
{
    if (n & 64) != 0 {} else {}
}

lemma ashr128(hi: u64, lo: u64, n: u64)
    requires n < 128
    ensures pair(
        if (n & 64) != 0 {
            (hi as i64 >> 63) as u64
        } else {
            (hi as i64 >> (n & 63) as i64) as u64
        },
        if (n & 64) != 0 {
            (hi as i64 >> (n & 63) as i64) as u64
        } else {
            lo >> (n & 63) | hi << 1 << 63 - (n & 63)
        },
    ) == (pair(hi, lo) >> n as usize | if hi >> 63 != 0 {
        ~(pair(0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64) >> n as usize)
    } else {
        pair(0, 0)
    })
{
    if (n & 64) != 0 {} else {}
}

const fn shld(hi: u64, lo: u64, m: u64) u64 {
    return (pair(hi, lo) << m as usize >> 64usize) as u64;
}

const fn shrd(lo: u64, hi: u64, m: u64) u64 {
    return (pair(hi, lo) >> m as usize) as u64;
}

lemma shl128_x86(hi: u64, lo: u64, n: u64)
    requires n < 128
    ensures pair(
        if (n & 64) != 0 {
            lo << (n & 63)
        } else {
            shld(hi, lo, n & 63)
        },
        if (n & 64) != 0 {
            0u64
        } else {
            lo << (n & 63)
        },
    ) == pair(hi, lo) << n as usize
{
    if (n & 64) != 0 {} else {}
}

lemma lshr128_x86(hi: u64, lo: u64, n: u64)
    requires n < 128
    ensures pair(
        if (n & 64) != 0 {
            0u64
        } else {
            hi >> (n & 63)
        },
        if (n & 64) != 0 {
            hi >> (n & 63)
        } else {
            shrd(lo, hi, n & 63)
        },
    ) == pair(hi, lo) >> n as usize
{
    if (n & 64) != 0 {} else {}
}

lemma ashr128_x86(hi: u64, lo: u64, n: u64)
    requires n < 128
    ensures pair(
        if (n & 64) != 0 {
            (hi as i64 >> 63) as u64
        } else {
            (hi as i64 >> (n & 63) as i64) as u64
        },
        if (n & 64) != 0 {
            (hi as i64 >> (n & 63) as i64) as u64
        } else {
            shrd(lo, hi, n & 63)
        },
    ) == (pair(hi, lo) >> n as usize | if hi >> 63 != 0 {
        ~(pair(0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64) >> n as usize)
    } else {
        pair(0, 0)
    })
{
    if (n & 64) != 0 {} else {}
}

lemma shd_holds(hi: u64, lo: u64, m: u64)
    requires m < 64
    ensures if m == 0 {
        hi
    } else {
        hi << m | lo >> 64 - m
    } == (hi << m | lo >> 1 >> 63 - m)
    ensures if m == 0 {
        lo
    } else {
        lo >> m | hi << 64 - m
    } == (lo >> m | hi << 1 << 63 - m)
    ensures shld(hi, lo, m) == (hi << m | lo >> 1 >> 63 - m) && shrd(lo, hi, m) == (lo >> m | hi << 1 << 63 - m)
{
    if m == 0 {} else {}
}

/// Parse `SC_PROFILE_USE` training counts (`name<TAB>count` or `name<TAB>c0 c1 ..`) keyed by
/// FNV hash of the symbol name (and past its first `__` prefix to match single-module builds).
pub(package) fn profile_parse(text: str) Map<u64, Vector<u64>> {
    let mut out = Map::<u64, Vector<u64>>::new();
    let mut at: usize = 0;
    while at < text.len() {
        let rest = text.slice(at, text.len());
        let nl = rest.find_byte(b'\n');
        let line = if nl < 0 {
            rest
        } else {
            rest.slice(0, nl as usize)
        };
        at += line.len() + 1;
        let tab = line.find_byte(b'\t');
        if tab <= 0 {
            continue;
        }
        let f = line.slice(tab as usize + 1, line.len());
        let mut cs = Vector::<u64>::new();
        let mut v: u64 = 0;
        let mut digits = false;
        let mut ok = f.len() != 0;
        for k in 0..f.len() {
            let ch = f.byte_at(k);
            if ch >= b'0' && ch <= b'9' {
                v = v.saturating_mul(10).saturating_add(ch - b'0');
                digits = true;
            } else if ch == b' ' && digits {
                cs.push(v);
                v = 0;
                digits = false;
            } else {
                ok = false;
            }
        }
        if !ok || !digits {
            continue;
        }
        cs.push(v);
        if cs.len() == 1 {
            cs.clear();
        }
        let name = line.slice(0, tab as usize);
        profile_add(&mut out, ast::fnv(name), &cs);
        let cut = name.find("__");
        if cut > 0 {
            profile_add(&mut out, ast::fnv(name.slice(cut as usize + 2, name.len())), &cs);
        }
    }
    return out;
}

fn profile_add(m: &mut Map<u64, Vector<u64>>, h: u64, cs: &Vector<u64>) {
    switch m.get_mut(&h) {
        Some(v) => {
            if v.len() == 0 {
                *v = cs.clone();
            } else if v.len() == cs.len() {
                for k in 0..cs.len() {
                    v.set(k, v[k].saturating_add(cs[k]));
                }
            }
        },
        None => {
            m.insert(h, cs.clone());
        },
    }
}
