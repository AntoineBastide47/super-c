// LIR: the machine-level IR every native backend starts from. SSA with block parameters (no phi), machine
// types only, and above the C ABI: an aggregate is memory, and a call carries its signature in C terms for
// the calling convention to place later. A body is dense: 16-byte instructions in one array, blocks as
// ranges of it, operand lists, edges, signatures and layouts in one u32 pool, wide constants and switch
// cases in one u64 pool, and one location index per instruction. A body names no compiler type and holds
// no pointer: its symbols and messages index its package's tables through the body's own `syms` and
// `msgs`, so moving a body between packages rewrites only those two tables.
import ast::ast as ast;
import ir::core as core;
import utils::names as nm;

/// A value: the index of the instruction that defines it, `VFLAG | i` for the overflow flag of checked
/// operation `i` (`O_ADDO`, `O_SUBO`, `O_MULO`: an `i8`, 1 on overflow), or `VPARAM | k` for block
/// parameter `k` of the body (blocks number their parameters in order).
pub(package) type Value = u32;
pub(package) const VNONE: Value = 0xFFFFFFFF;
pub(package) const VPARAM: Value = 0x80000000;
pub(package) const VFLAG: Value = 0x40000000;

// ---- Types ------------------------------------------------------------------------------------------

/// A machine type, one byte. Integers carry no sign: the operation does. A pointer is the data model's
/// width. A vector is `T_VEC | elem << 3 | log2(lanes)`, `elem` an `ELEM_*`, 2 to 64 lanes.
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

/// The vector of `lanes` (a power of two, 2 to 64) lanes of scalar type `t` (an integer up to 64 bits or
/// a float).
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

/// The lane count of vector type `t`.
pub(package) const fn lanes(t: u8) u32 {
    return 1u32 << (t & 7) as u32;
}

/// The scalar type of a lane of vector type `t`.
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

/// The words of a wide constant of vector type `vt` (an integer or float lane) with every lane the low bits
/// of `x`, pushed to `b.words`: the first word and the count (`O_WCONST`'s operands).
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

/// The lane bits of vector `v` of `b` when every lane holds the same constant (a wide constant, or a splat
/// of a constant), else None.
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

/// The alignment of type `t` in memory: its size, a vector's capped at 16 bytes (the C layout on every
/// target).
@inline
pub(package) const fn type_align(t: u8, ptr: u32) u32 {
    let n = type_bytes(t, ptr);
    return ast::pick(is_vec(t) && n > 16, 16, n);
}

/// The size of type `t` in bytes, with pointers of `ptr` bytes.
@always_inline
pub(package) const fn type_bytes(t: u8, ptr: u32) u32 {
    if t < T_PTR {
        return (0x0804100804020100u64 >> (t as u64 << 3) & 0xFF) as u32;
    }
    if t == T_PTR {
        return ptr;
    }
    // A lane of 2^e bytes (integers 0 .. 3: e = 0 .. 3; `ELEM_F32`, `ELEM_F64`: 2, 3), 2^(t & 7)
    // lanes.
    let e = (t >> 3 & 7) as u32;
    let lane = if e >= ELEM_F32 as u32 {
        e - 2
    } else {
        e
    };
    return 1u32 << lane + (t & 7) as u32;
}

/// The width of integer, float or pointer type `t` in bits.
@always_inline
pub(package) const fn type_bits(t: u8, ptr: u32) u32 {
    return type_bytes(t, ptr) * 8;
}

// ---- Opcodes ------------------------------------------------------------------------------------------

// Operand forms: which of `aux`, `a`, `b` and `c` an opcode reads, and how.
pub(package) const F_NONE: u8 = 0; // no operand
pub(package) const F_IMM: u8 = 1; // a = low 32 bits, b = high 32 bits of the constant
pub(package) const F_WIDE: u8 = 2; // a = first word in `words`, b = word count
pub(package) const F_SYM: u8 = 3; // a = body symbol, b = byte addend (i32)
pub(package) const F_SLOT: u8 = 4; // a = slot
pub(package) const F_UN: u8 = 5; // a = value
pub(package) const F_BIN: u8 = 6; // a, b = values
pub(package) const F_CMP: u8 = 7; // aux = condition, a, b = values
pub(package) const F_TRI: u8 = 8; // a, b, c = values
pub(package) const F_PTRADD: u8 = 9; // a = base, b = index value or VNONE, aux = scale | PTR_NONNULL, c = byte offset (i32)
pub(package) const F_LOAD: u8 = 10; // a = address, c = byte offset (i32), aux = MEM_* flags
pub(package) const F_STORE: u8 = 11; // a = address, b = value, c = byte offset (i32), aux = MEM_* flags
pub(package) const F_CALL: u8 = 12; // a = body symbol, b = signature (pool), c = arguments (pool), aux = count
pub(package) const F_CALLIND: u8 = 13; // a = callee value, b, c and aux as F_CALL
pub(package) const F_VOP: u8 = 14; // aux = VOP code | VOP_* flags, a = operands (pool), b = count, c = lanes (pool) or VNONE
pub(package) const F_JMP: u8 = 15; // a = edge (pool)
pub(package) const F_BR: u8 = 16; // a = condition, b = edge taken when it is not 0, c = the other edge (`BR_ODDS`)
pub(package) const F_SWITCH: u8 = 17; // a = value, b = first case (words), c = edge list (pool: one per case, then the default's), aux = case count
pub(package) const F_RET: u8 = 18; // a = value or VNONE
pub(package) const F_PANIC: u8 = 19; // a = body message, b = a lane mask or VNONE: `lane <its lowest set bit>: ` leads the message
pub(package) const F_OVF: u8 = 20; // aux = OV_SIGNED or 0, a, b = values; two results: the wrapped value, then its flag
pub(package) const F_ASM: u8 = 21; // a = values (pool), b = count, c = the statement's record (pool, `asm_*`)
pub(package) const F_SYS: u8 = 22; // aux = SYS_* code, a, b, c = values or VNONE (`sys_arity`)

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
/// Bit counts of an integer: leading zeros, trailing zeros (each the width for 0), set bits.
pub(package) const O_CLZ: u8 = 67;
pub(package) const O_CTZ: u8 = 68;
pub(package) const O_POPCNT: u8 = 69;
/// Inline assembly: the outputs' addresses then the inputs' values; the record at `c` holds the
/// template, the output, input and clobber counts, the output constraints, the output types, the input
/// constraints and the clobbers (text as body messages). Each output is stored to its address after
/// the instructions run (read from it first for a `+` constraint).
pub(package) const O_ASM: u8 = 70;
/// Fused multiply-add of floats: `a * b + c` with one rounding (`-ffp-contract=fast` makes it).
pub(package) const O_FMA: u8 = 71;
/// A processor or runtime operation no other opcode expresses (`SYS_*`): what inline assembly did, in a
/// form every backend lowers for its target.
pub(package) const O_SYS: u8 = 72;
/// The high half of the unsigned product of two integers of up to 64 bits: `(a * b) >> bits`, the product
/// exact (division by a constant, `lir::opt`).
pub(package) const O_MULHU: u8 = 73;
/// A vector whose every lane is scalar `a` (of the lane type).
pub(package) const O_SPLAT: u8 = 74;
/// The lane-wise comparison of vectors `a` and `b` (`vcmp_ok`): a vector of integer lanes of their lanes'
/// width (`mask_type`), each all ones where the condition holds, else 0.
pub(package) const O_VCMP: u8 = 75;
/// Per lane, the bits of `b` where mask `a` (`mask_type` of the result) has ones, else those of `c`.
pub(package) const O_VSEL: u8 = 76;
/// The even lanes of vectors `a` then `b` (of the result's type): lane k is lane 2k of `a ++ b`; with `aux` 1
/// (`.odd`) the odd lanes, lane 2k + 1.
pub(package) const O_VUNZIP: u8 = 77;
/// The f32 value of the IEEE binary16 encoding `a` (an i16): exact (`Package.half`).
pub(package) const O_HTOF: u8 = 78;
/// The IEEE binary16 encoding (an i16) of f32 `a`, rounded to nearest, ties to even (`Package.half`).
pub(package) const O_FTOH: u8 = 79;
/// The square root of float `a` (or of each lane), correctly rounded; NaN for a value below zero.
pub(package) const O_FSQRT: u8 = 80;
/// The low halves of vectors `a` and `b` (of the result's type) interleaved: lane 2k is lane k of `a`, lane
/// 2k + 1 lane k of `b`.
pub(package) const O_VZIPLO: u8 = 81;
/// The high halves interleaved: lane 2k is lane n/2 + k of `a`, lane 2k + 1 that of `b` (n lanes).
pub(package) const O_VZIPHI: u8 = 82;
/// Lane `aux` of vector `a` (the result's type is the lane type).
pub(package) const O_VEXTRACT: u8 = 83;
/// Vector `a` (of the result's type) with lane `aux` replaced by scalar `b`.
pub(package) const O_VINSERT: u8 = 84;
/// The high half of the signed product of two integers of up to 64 bits: `(a * b) >> bits`, the product
/// exact (signed division by a constant, `lir::opt`).
pub(package) const O_MULHS: u8 = 85;
/// The bytes of an integer of 2, 4 or 8 bytes in reverse order (`Package.bswap`).
pub(package) const O_BSWAP: u8 = 86;
/// The bits of an integer of up to 8 bytes in reverse order (`Package.bitrev`).
pub(package) const O_BITREV: u8 = 87;
/// Integer vector `a` plus the lanes of integer vector `b` (of the same bytes, narrower lanes) zero-extended
/// and summed in runs of adjacent lanes, one run per lane of `a`: lane k adds lanes `k * g` to `k * g + g - 1`
/// of `b`, `g` the ratio of their lane counts (a loop's widening sum, `lir::loops`; arm64's UADALP, x86-64's
/// PSADBW).
pub(package) const O_VSUMW: u8 = 88;
/// The exact products of the lanes of integer vectors `a` and `b` (of one type, lanes half the result's
/// width, as many as its `n` or twice as many), each lane extended first (`MULW_SIGNED`: sign-extended, else
/// zero-extended): lane k is the product of lanes `k` of `a` and `b`, with `MULW_HIGH` of lanes `n + k` of
/// operands of `2n` lanes (a split part's, `lir::wide`). A loop's widening product (`lir::loops`; arm64's
/// SMULL and UMULL, x86-64's PMULDQ and PMULUDQ, wasm's `extmul`).
pub(package) const O_VMULW: u8 = 89;
/// Value `a` unchanged, read from inside a `std::crypto::secret::Secret`: the constant-time check
/// (`lir::ct`) counts it and every value computed from it as secret. No rewrite looks through it; the
/// check replaces it by `a` before code generation.
pub(package) const O_SECRET: u8 = 90;
/// Value `a` unchanged, a secret `declassify` made public: the constant-time check does not count it as
/// secret. No rewrite looks through it; the check replaces it by `a`.
pub(package) const O_PUBLIC: u8 = 91;
/// Integer vector `a` plus, per lane, the sum of the products of `g` adjacent lanes of integer vectors `b`
/// and `c` (one type, of `a`'s bytes, narrower lanes), each lane extended first (`DOT_SIGNED`:
/// sign-extended, else zero-extended): lane k adds the products of lanes `k * g` to `k * g + g - 1`, `g`
/// the ratio of the lane counts, modulo the lane's width (a loop's dot product, `lir::loops`; arm64's
/// SDOT and UDOT, x86-64's PMADDWD, wasm's `i32x4.dot_i16x8_s`).
pub(package) const O_VDOT: u8 = 92;
/// Proved assumption marker (`ty = T_NONE`, `form = F_UN`): `aux` selects `AK_COND` (`a` is an `i8`
/// proved nonzero), `AK_FLOAT | AF_*` (`a` is a float with proved IEEE-754 class flags), or
/// `AK_ALIGN | log2` (`a` is a `ptr` proved aligned to `1 << log2`). Stripped before codegen (0 machine
/// instructions).
pub(package) const O_ASSUME: u8 = 93;
pub(package) const OP_COUNT: u8 = 94;

/// One opcode: its text name and its operand form.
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

/// Packed operand-form table (256 bytes, 4 L1 cache lines) indexed by opcode `u8` with no bounds check.
pub(package) const OP_FORMS: [u8; 256] = op_forms_table();

/// Whether every byte of vector `v` of `b` is below 16: an `and` with a constant whose bytes are.
pub(package) const fn small_bytes(b: &Body, v: Value) bool {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_AND {
        return false;
    }
    let t = b.insts[v as usize];
    let k = splat_of(b, t.b).or(splat_of(b, t.a));
    return k.is_some() && k.unwrap() < 16;
}

/// Whether integer vector `v` of `b` is a lane mask, each lane all ones or 0: a comparison's, an `and`, `or`
/// or `xor` of masks, a mask's complement, sign extension or truncation, a mask read as narrower lanes (a
/// cast), the even or odd lanes of two masks (`vunzip`), or a mask's low or high lanes interleaved with
/// themselves (`vziplo`, `vziphi`) as lanes twice as wide, within `depth` of them.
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

/// The lane mask whose bits value `v` of `b` is the sum of each lane's bit (`Optimizer::mask_sum`): the lane
/// mask a `reduce_add` of its AND with the lanes' bits reads. VNONE when it is none.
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

/// The 8-byte words of vector constant `v` of `b` of type `vt` (a multiple of 8 bytes, at most 64), in
/// `out`: a wide constant's, or a splat of an integer constant's. Whether it is one.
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
    let c = int_bits(b, t.a);
    if c.is_none() {
        return false;
    }
    let bits = 8 * type_bytes(lane_type(t.ty), 8);
    let mut w: u64 = 0;
    for l in 0..64 / bits {
        w |= trunc_bits(c.unwrap(), bits) << (l * bits) as u64;
    }
    for q in 0..nw {
        out[q as usize] = w;
    }
    return true;
}

/// The comparison whose mask bits value `m` of `b` is: a `vop` comparison (`SIMD_CMP_EQ` .. `SIMD_CMP_GE`)
/// of two vectors of one type, of a condition one `O_VCMP` takes; its condition and operands.
pub(package) const fn mask_cmp(b: &Body, m: Value) Option<(u16, Value, Value)>
    panics if true
    ensures |r| r.is_none() || m as int < b.insts.view().len()
{
    if (m & (VPARAM | VFLAG)) != 0 || m == VNONE {
        return None;
    }
    return mask_cmp_of(b, b.insts[m as usize]);
}

/// `mask_cmp` of instruction `t` of `b`.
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

/// Whether `v` is a vector of zeros: a splat of 0 or a wide constant of zero words.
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

/// How a hardware predicate (arm64 SVE up to 16 bytes, or x86-64 AVX-512 up to 64 bytes) governs masked load
/// or store `t` through a pointer (`SIMD_LOAD_MASKED_PTR`, `SIMD_STORE_MASKED_PTR`) of a vector of at most
/// `max_bytes` bytes (`codegen::live::FOLD_PRED`, `Cpu.vpred`), its mask through extensions and truncations
/// that keep its lanes: the bits of a comparison of two vectors of the access's lanes (`mask_cmp`; a load's
/// fallback then zero), as (its condition, its operands); else the bits of a lane mask of those lanes
/// (`bits_mask`, each lane all ones or 0), as (C_COUNT, the lane mask, VNONE); else (C_COUNT, VNONE, VNONE).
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
    // Each step takes one extension or truncation: at most 6 (1 to 8 bytes and back).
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

/// `pred_mask_max` at the 16-byte SVE width.
pub(package) const fn pred_mask(b: &Body, t: Inst) (u16, Value, Value) {
    return pred_mask_max(b, t, 16);
}

/// The LIR condition of SIMD comparison `c` (`SIMD_CMP_EQ` .. `SIMD_CMP_GE`): of floats, else signed or not.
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

/// The mask a lane-wise comparison of vectors of type `t` gives (`O_VCMP`): integer lanes of its lanes'
/// width.
pub(package) const fn mask_type(t: u8) u8 {
    return T_VEC | type_bytes(lane_type(t), 8).trailing_zeros() as u8 << 3 | t & 7;
}

/// Whether `O_VCMP` takes condition `c` on lanes of type `lt`: every integer condition, and the float ones
/// one vector instruction makes (`C_OEQ` .. `C_OGE`, `C_UNE`).
pub(package) const fn vcmp_ok(c: u16, lt: u8) bool {
    return if is_float(lt) {
        c == C_OEQ || c >= C_OLT && c <= C_OGE || c == C_UNE
    } else {
        c <= C_UGE
    };
}

/// The integer type of `n` bytes (1, 2, 4; any other size is 8).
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

/// The integer type with a bit for each of `l` lanes (at most 64).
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

/// The `w` low bits set.
pub(package) const fn mask_of(w: u32) u64 {
    return if w >= 64 {
        ~0u64
    } else {
        (1u64 << w) - 1
    };
}

/// Whether value `v` of `b` is an instruction of operation `op`.
@always_inline
pub(package) const fn is_op(b: &Body, v: Value, op: u8) bool
    panics if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as int >= b.insts.view().len()
    ensures |r| !r || v as int < b.insts.view().len()
{
    return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == op;
}

/// The `bits` low bits of `x`.
pub(package) const fn trunc_bits(x: u64, bits: u32) u64 {
    return x & mask_of(bits);
}

/// `bits` read as a signed integer of `w` bits (1 to 64).
pub(package) const fn sign_extend(bits: u64, w: u32) i64 {
    if w >= 64 {
        return bits as i64;
    }
    let sh = (64 - w) as u64;
    return (bits << sh) as i64 >> sh as i64;
}

/// The constant `v` of type `ty`.
pub(package) const fn iconst(ty: u8, v: u64) Inst {
    return Inst { op: O_ICONST, ty: ty, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE };
}

/// When `ya` is `bits(x) & sign` and `k` a constant without the sign bit whose `w`-bit float is a nonzero
/// number (`copysign_bits`' parts of `copysign(k, x)`): `x`'s bits as their `bitcast`'s operand, else VNONE.
pub(package) const fn sign_and(b: &Body, ya: Value, k: Value, w: u32) Value {
    let sign = 1u64 << (w - 1) as u64;
    let kb = int_bits(b, k);
    if !is_op(b, ya, O_AND) || kb.is_none() || (int_bits(b, b.insts[ya as usize].b).unwrap_or(0) & mask_of(w)) != sign {
        return VNONE;
    }
    let kv = kb.unwrap() & mask_of(w);
    // The exponent's bits: all set is an infinity or a NaN.
    let ex = mask_of(w) & ~sign & ~ast::pick(w == 32, 0x7FFFFFu64, 0xFFFFFFFFFFFFFu64);
    let xb = b.insts[ya as usize].a;
    if (kv & sign) != 0 || kv == 0 || (kv & ex) == ex || !is_op(b, xb, O_BITCAST) {
        return VNONE;
    }
    return b.insts[xb as usize].a;
}

/// When `o` is `(bits(x) & sign) | k` (`sign_and`, in either order) of `w`-bit floats: the `and` and `k`,
/// else (VNONE, VNONE).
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

/// Sign test `c` of a float `x`: `x` and whether `c` holds when `x`'s sign bit is set (it holds exactly
/// then, or exactly when clear); (VNONE, false) when `c` is none. `copysign(k, x) < 0.0` (`<=`; `>`, `>=`
/// the negation) as `copysign_bits` expands it (`sign_or`), its fold `(bits(x) & sign) >u k` (`>=u`;
/// `<u`, `<=u`), and `bits(x) <s 0` (`>=s`).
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

// `sign_test`: `copysign(k, x) < 0.0` (`<= 0.0`) for `k`'s bits a number above 0 (`sign_and`) is
// `(bits(x) & sign) >u k` (`>=u`), which holds exactly when `x`'s sign bit is set, as `bits(x) <s 0`.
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

/// The bits of `v` of `b` when an `iconst` defines it.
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

/// The bits of `v` of `b` when an `iconst` or an `fconst` defines it.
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

/// The slot whose address `v` of `b` is, through at most 8 pointer sums, or NONE.
@inline
pub(package) const fn slot_of(b: &Body, v: Value) u32 {
    let mut x = v;
    // Each step leaves one pointer sum.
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

/// Whether `c` may appear in an unquoted name.
pub(package) const fn name_byte(c: u8) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_' || c == b'.' || c == b'$';
}

/// The number of edges of terminator `t` (`edge_of`), 0 for any other instruction.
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

/// Edge `k` of terminator `t` of `b`.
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

/// Whether edges `e` and `f` of `b` go to one block with the same arguments.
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

/// The nearest common dominator of blocks `a` and `c` (Cooper, Harvey and Kennedy): `idom` the immediate
/// dominators found so far, `num` each block's reverse postorder number.
pub(package) const fn dom_meet(idom: &Vector<u32>, num: &Vector<u32>, a0: u32, c0: u32) u32 {
    let mut a = a0;
    let mut c = c0;
    // Each step climbs one dominator: at most the block count in all.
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

/// `v` as `n` copies of `x`, its buffer reused.
pub(package) fn fill<T: Copy>(v: &mut Vector<T>, n: usize, x: T)
    panics if n as int > Vector::<T, Global>::max_len()
    ensures v.view().len() == n as int
{
    v.assign_fill(n, x);
}

/// The slots up to which a map a pass clears per body or per walk keeps its storage (`Map::clear_keeping`):
/// a large body's would otherwise go with the next small one's clear, and the body after grow it again.
pub(package) const KEEP_SLOTS: usize = 4096;

/// A table size `n` with room for the additions of the passes that follow (a quarter, and 16): a table
/// reserved at `n` exactly would double for a few.
pub(package) const fn grown(n: u32) usize {
    return n as usize + n as usize / 4 + 16;
}

/// `v` as a copy of `from`, its buffer reused.
pub(package) fn assign<T: Copy>(v: &mut Vector<T>, from: &Vector<T>)
    panics if from.view().len() > Vector::<T, Global>::max_len()
    ensures v.view().len() == from.view().len()
{
    v.clear();
    v.extend_copy(from);
}

/// Whether `t` may write memory or order memory accesses: a store, a copy, a fill, an atomic or a fence,
/// a call, inline assembly, a system operation, a vector operation or a variadic access.
pub(package) const fn writes_memory(t: Inst) bool {
    return WRITES_MEMORY[t.op as usize] && !(t.op == O_SYS && sys_is_prefetch(t.aux));
}

// `writes_memory` per operation; a byte indexes the 256 entries.
const WRITES_MEMORY: [bool; 256] = writes_memory_ops();

const fn writes_memory_ops() [bool; 256] {
    let mut t = [false; 256];
    for k in 0..256u32 {
        let op = k as u8;
        t[k as usize] = op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op >= O_ALOAD && op <= O_FENCE || op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS || op >= O_VOP && op <= O_VAEND;
    }
    return t;
}

/// The address of load or store `t` of `b` as a base under at most 8 constant offsets (`ptradd`s without
/// an index) and the bytes past it.
pub(package) const fn address(b: &Body, t: Inst) (Value, i64) {
    let (base, off) = address_of(b, t.a);
    return (base, off + (t.c as i32) as i64);
}

/// Address value `v` of `b` as a base under at most 8 constant offsets (`address`) and the bytes past it.
@inline
pub(package) const fn address_of(b: &Body, v: Value) (Value, i64) {
    let mut base = v;
    let mut off: i64 = 0;
    // Each step leaves one constant offset.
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

/// Block `k`'s terminator.
pub(package) const fn term(b: &Body, k: u32) Inst
    panics if true
    ensures k as int < b.blocks.view().len()
{
    let bk = b.blocks[k as usize];
    return b.insts[(bk.start + bk.len - 1) as usize];
}

/// An `O_ASM` record at pool index `r` of `b`: its output, input and clobber counts.
pub(package) const fn asm_nout(b: &Body, r: u32) u32 {
    return b.pool[(r + 1) as usize];
}

pub(package) const fn asm_nin(b: &Body, r: u32) u32 {
    return b.pool[(r + 2) as usize];
}

pub(package) const fn asm_nclob(b: &Body, r: u32) u32 {
    return b.pool[(r + 3) as usize];
}

/// The template's body message.
pub(package) const fn asm_template(b: &Body, r: u32) u32 {
    return b.pool[r as usize];
}

/// Output `k`'s constraint message and machine type.
pub(package) const fn asm_out_con(b: &Body, r: u32, k: u32) u32 {
    return b.pool[(r + 4 + k) as usize];
}

pub(package) const fn asm_out_ty(b: &Body, r: u32, k: u32) u8 {
    return b.pool[(r + 4 + asm_nout(b, r) + k) as usize] as u8;
}

/// Input `k`'s constraint message.
pub(package) const fn asm_in_con(b: &Body, r: u32, k: u32) u32 {
    return b.pool[(r + 4 + 2 * asm_nout(b, r) + k) as usize];
}

/// Clobber `k`'s message.
pub(package) const fn asm_clob(b: &Body, r: u32, k: u32) u32 {
    return b.pool[(r + 4 + 2 * asm_nout(b, r) + asm_nin(b, r) + k) as usize];
}

/// The row of opcode `op`.
pub(package) const fn op_info(op: u8) OpInfo {
    return OPS[op as usize];
}

/// The operand form (`F_*`) of opcode `op`.
@always_inline
pub(package) const fn op_form(op: u8) u8 {
    return OP_FORMS[op as usize];
}

/// Whether `op` ends a block.
pub(package) const fn is_terminator(op: u8) bool {
    return op >= O_JMP && op <= O_UNREACHABLE;
}

/// Comparison conditions (`O_ICMP`, `O_FCMP`). A float condition is ordered (false when an operand is
/// NaN) unless its name starts with `u`.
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

/// `O_ADDO`, `O_SUBO`, `O_MULO`: the operands are signed (else unsigned). The operation's value is
/// the wrapped result; `VFLAG |` its index is 1 when the exact result does not fit.
pub(package) const OV_SIGNED: u16 = 1;
/// `O_FPTOSI`, `O_FPTOUI`: no saturation; the value must be a number in the result's range.
pub(package) const CV_UNCHECKED: u16 = 1;
/// `O_PTRADD`'s `aux` is the scale (`PTR_SCALE`, read through `scale_of`), PTR_INBOUNDS and PTR_NONNULL; `O_LOAD`,
/// `O_STORE`: log2 of the alignment in bits 0 to 3, then MEM_VOLATILE, then the type tag in bits 8 to 11
/// (`MEM_TBAA`).
pub(package) const MEM_VOLATILE: u16 = 16;
/// The scale bits of an `O_PTRADD`'s `aux`.
pub(package) const PTR_SCALE: u16 = 0x3FFF;
/// `O_PTRADD`: the address stays in the base's allocation (the text's `inbounds`, LLVM's `inbounds`):
/// the index times the scale plus the offset is an exact signed pointer-wide value, and base and result
/// address one object (or one past it), which is at most `isize::MAX` bytes. The language's pointer
/// arithmetic makes such addresses (a pointer outside its object is undefined); the lowering sets it on
/// each address it makes. A transform that makes another address from one, or rewrites its operands
/// otherwise than to the same address the same way, drops it (`aux & PTR_SCALE`).
pub(package) const PTR_INBOUNDS: u16 = 0x4000;
/// `O_PTRADD`: the address a reference takes (`&place`, the text's `nonnull`), never null: unsafe code
/// that makes a null reference has undefined behavior. The lowering sets it on the instruction it makes
/// for the reference, so each use of the value runs where the reference is made; a transform that makes
/// another value from one drops it (`scale_of`, `aux & PTR_SCALE`).
pub(package) const PTR_NONNULL: u16 = 0x8000;
/// The type tag of a load or store (`-fstrict-aliasing`): 0 for an access that may touch any object,
/// else `tbaa_of` its type, which the lowering gives an access of a typed place outside a union. Two
/// accesses with different tags, neither 0, touch different objects.
pub(package) const MEM_TBAA_SHIFT: u16 = 8;
pub(package) const MEM_TBAA: u16 = 0xF00;
/// The values of the tag field (in use: 0, the scalar types T_I16 to T_PTR, TBAA_BOOL, TBAA_ENUM,
/// TBAA_COUNT_DELTA, TBAA_COUNT).
pub(package) const TBAA_TAGS: usize = 16;
/// The type tag of a `bool` access (`T_I8` whose value is 0 or 1): distinct from plain bytes and wider
/// scalars; untagged accesses (`tag == 0`: raw bytes, unions, `memcpy`) still alias it.
pub(package) const TBAA_BOOL: u16 = 9;
/// The type tag of a 1-byte enum discriminant access (`T_I8`): distinct from plain bytes, `bool`, and
/// wider scalars; untagged accesses still alias it.
pub(package) const TBAA_ENUM: u16 = 10;
/// The type tag of the thread-local `-fblock-counts` buffer delta load (`__sc_bc_delta`): written only on
/// thread enter/exit, so only memory-writing calls (which may migrate a coroutine) can change it.
pub(package) const TBAA_COUNT_DELTA: u16 = 14;
/// The type tag of a `-fblock-counts` counter access (`lir::lower::Lower::count_block`): its static counter
/// array is never addressed by user code, so it aliases no other access (even an untagged one).
pub(package) const TBAA_COUNT: u16 = 15;

/// The type tag of an access of type `ty`: its lane's scalar type, 0 for bytes (which may view any object).
pub(package) const fn tbaa_of(ty: u8) u16 {
    let t = if is_vec(ty) {
        lane_type(ty)
    } else {
        ty
    };
    return ast::pick(t == T_I8, 0u16, t);
}

/// The scale of `O_PTRADD` `t`.
pub(package) const fn scale_of(t: Inst) u32 {
    return t.aux & PTR_SCALE;
}

/// The type tag of load or store `t` (`MEM_TBAA`).
pub(package) const fn tbaa(t: Inst) usize {
    return ((t.aux & MEM_TBAA) >> MEM_TBAA_SHIFT) as usize;
}
/// `O_LOAD`: the value read is 0 or 1 (a `bool`).
pub(package) const MEM_BOOL: u16 = 32;
/// `O_LOAD` of an integer: the value read is at most `b`, unsigned (an enum's tag: its greatest
/// discriminant; the text's `range b`). A copy that keeps the flags and gives `b` VNONE keeps no bound.
pub(package) const MEM_RANGE: u16 = 64;
/// `O_LOAD` of a vector at an address aligned to its bytes (the text's `block`; `lir::loops`' scans of a
/// terminated sequence): it may read past the end of the object of its first byte, within its aligned
/// block, which never crosses a page (every target's pages hold a multiple of 64 bytes); those bytes read as
/// any values (the LIR evaluator's: 0).
pub(package) const MEM_BLOCK: u16 = 128;
/// `O_LOAD` or `O_STORE`: non-temporal (streaming) cache hint (the text's `nt`): bypasses cache levels
/// where the target supports it (x86-64 `movnti`/`movntdq`/`movntdqa`, arm64 paired `ldnp`/`stnp`).
pub(package) const MEM_NONTEMPORAL: u16 = 0x1000;
/// The greatest value load `t` (of type mask `m`) reads by its flags: 1 for a `bool`, `b` for a bounded
/// one (MEM_RANGE); None for another instruction.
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
/// Instruction `t` moved above the branch that guards it: a load there may read the bytes of another
/// variant (an `Err`'s where the guard tested for `Ok`), so it keeps no bound (`MEM_BOOL`, `MEM_RANGE`).
pub(package) const fn unguarded(t: Inst) Inst {
    let mut u = t;
    if t.op == O_LOAD {
        u.aux = t.aux & ~(MEM_BOOL | MEM_RANGE);
    } else if t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op == O_NEG || t.op == O_SHL || t.op == O_SDIV || t.op == O_UDIV {
        u.aux = 0;
    }
    return u;
}
/// `O_MEMCPY`: the regions may overlap (memmove).
pub(package) const MEM_OVERLAP: u16 = 1;
/// A logical right shift (`lshr`) that shifts out only zero bits (the text's `lshr.exact`): its operand's
/// integer values are multiples of 2^amount, so it divides a polynomial (`lir::loops`' final values).
pub(package) const SH_EXACT: u16 = 1;
/// Prover-discharged integer arithmetic flags (`O_ADD`, `O_SUB`, `O_MUL`, `O_SHL`, `O_NEG`): no unsigned
/// wrap (`.nuw`) and no signed wrap (`.nsw`).
pub(package) const ARITH_NUW: u16 = 1;
pub(package) const ARITH_NSW: u16 = 2;
/// Prover-discharged exact division flag (`O_SDIV`, `O_UDIV`): `a % b == 0` (`.exact`).
pub(package) const DIV_EXACT: u16 = 1;
/// `O_ASSUME` kinds in `aux`: `AK_COND` (`a` is `i8` nonzero), `AK_FLOAT | AF_*` (float class facts on
/// `a`), `AK_ALIGN | log2` (`a` is `ptr` aligned to `1 << log2`).
pub(package) const AK_MASK: u16 = 0xFF00;
pub(package) const AK_COND: u16 = 0;
pub(package) const AK_FLOAT: u16 = 0x0100;
pub(package) const AK_ALIGN: u16 = 0x0200;
pub(package) const AF_NONNAN: u16 = 1;
pub(package) const AF_FINITE: u16 = 2;
pub(package) const AF_NONNEG: u16 = 4;
pub(package) const AF_NO_NEG0: u16 = 8;
/// A `clz` or `ctz` whose result is read only where its operand is not 0 (the text's `clz.nz`): its result
/// for 0 is any value, so a target whose bit scan leaves 0 undefined takes no fix-up (x86-64's `bsr`,
/// `bsf`). A rewrite that reads the count where the operand may be 0 drops the flag.
pub(package) const CNT_NONZERO: u16 = 1;
/// `O_VMULW`: the lanes are signed (the text's `.s`).
pub(package) const MULW_SIGNED: u16 = 1;
/// `O_VMULW`: the products of the operands' high half of lanes (the text's `.hi`).
pub(package) const MULW_HIGH: u16 = 2;
/// `O_VDOT`: the lanes are signed (the text's `.s`).
pub(package) const DOT_SIGNED: u16 = 1;

/// Atomic memory orders (`aux` bits 0 to 2 of the atomic opcodes; `O_ACAS`: the failure order in bits
/// 3 to 5, then ACAS_WEAK; `O_ARMW`: the operation in bits 4 to 7).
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

// The integer comparison code of `b op a` for `a op` = `c`: `<` and `>`, `<=` and `>=`, signed and unsigned;
// `==` and `!=` stay.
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

// The integer comparison code that holds exactly when `c` does not: `==` and `!=`, `<` and `>=`, `<=` and
// `>`, signed and unsigned.
pub(package) const fn opposite(c: u16) u16 {
    return if c <= C_NE {
        c ^ 1
    } else if c <= C_SGE {
        C_SLT + C_SGE - c
    } else {
        C_ULT + C_UGE - c
    };
}

/// The text of condition `c`.
pub(package) const fn cond_name(c: u16) str<'static> {
    let t: []str<'static> = COND_NAMES;
    return t[c as usize];
}

/// The text of memory order `o`.
pub(package) const fn order_name(o: u16) str<'static> {
    let t: []str<'static> = ORDER_NAMES;
    return t[o as usize];
}

/// `O_SYS` operations. None is pure: each stays where it is, in order with every memory access.
/// A spin-wait hint: `pause` (x86-64), `isb` (arm64), none (wasm).
pub(package) const SYS_SPIN: u16 = 0;
/// A compiler barrier: no instruction.
pub(package) const SYS_BARRIER: u16 = 1;
/// A compiler barrier that also reads `a`, which escapes.
pub(package) const SYS_KEEP: u16 = 2;
/// i64: the cycle counter (`rdtsc`, `cntvct_el0`).
pub(package) const SYS_CYCLES: u16 = 3;
/// The floating-point control state stored at `a`: MXCSR, then the x87 control word at 4 (x86-64); FPCR
/// (arm64).
pub(package) const SYS_FPSAVE: u16 = 4;
/// i64: the 8 bytes at offset `a` of the gs segment (x86-64).
pub(package) const SYS_GSLOAD: u16 = 5;
/// `b` stored at offset `a` of the gs segment (x86-64).
pub(package) const SYS_GSSTORE: u16 = 6;
/// CPUID leaf `b`, subleaf `c`: EAX, EBX, ECX and EDX stored at `a` (x86-64).
pub(package) const SYS_CPUID: u16 = 7;
/// i64: XGETBV of extended control register `a`, EDX:EAX (x86-64).
pub(package) const SYS_XGETBV: u16 = 8;
/// i64: the streaming vector length in bytes, RDSVL (arm64 with SME).
pub(package) const SYS_SVL: u16 = 9;
/// The whole body of a naked function `(save_sp, to_sp)`: save the callee-saved state on the running
/// stack, store its address at `save_sp`, resume the state at `to_sp` (`target::ctxswitch`).
pub(package) const SYS_CTXSWAP: u16 = 10;
/// The whole body of a naked function: where a forged context first resumes; it calls the body it
/// carries with its argument (`target::ctxswitch`).
pub(package) const SYS_CTXENTRY: u16 = 11;
/// i8: 1 where the processor has SVE, else 0: the byte `__sc_sve` the start-up sets (`Package.sve_byte`),
/// which the vectorizer's masked last iterations test (`lir::loops` `masked_last`).
pub(package) const SYS_SVE: u16 = 12;
/// i64: the EL0 read-only thread pointer register `tpidrro_el0` (arm64).
pub(package) const SYS_TPIDRRO: u16 = 13;
/// Software prefetch hints on pointer `a` (no result): read or write L1/L2/L3/NTA.
pub(package) const SYS_PREFETCH_R0: u16 = 14;
pub(package) const SYS_PREFETCH_R1: u16 = 15;
pub(package) const SYS_PREFETCH_R2: u16 = 16;
pub(package) const SYS_PREFETCH_RNTA: u16 = 17;
pub(package) const SYS_PREFETCH_W0: u16 = 18;
pub(package) const SYS_PREFETCH_W1: u16 = 19;
pub(package) const SYS_PREFETCH_W2: u16 = 20;
pub(package) const SYS_PREFETCH_WNTA: u16 = 21;
/// Store fence for ordering non-temporal stores (`sfence` on x86-64, `dmb ishst` on arm64, no-op on wasm).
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

/// Whether `O_SYS` operation `s` is a software prefetch hint (no observable memory read/write).
@always_inline
pub(package) const fn sys_is_prefetch(s: u16) bool {
    return s >= SYS_PREFETCH_R0 && s <= SYS_PREFETCH_WNTA;
}

/// Whether `O_SYS` operation `s` is a lightweight single-instruction op that does not force a stack frame
/// or clobber caller-saved registers.
@always_inline
pub(package) const fn sys_is_light(s: u16) bool {
    return s == SYS_TPIDRRO || s >= SYS_PREFETCH_R0 && s <= SYS_SFENCE;
}

/// The text of `O_SYS` operation `s`.
pub(package) const fn sys_name(s: u16) str<'static> {
    let t: [](str<'static>, u8) = SYS_NAMES;
    return t[s as usize].0;
}

/// The value operands `O_SYS` operation `s` takes (`a`, then `b`, then `c`).
pub(package) const fn sys_arity(s: u16) u32 {
    let t: [](str<'static>, u8) = SYS_NAMES;
    return t[s as usize].1;
}

/// The text of read-modify-write operation `r`.
pub(package) const fn rmw_name(r: u16) str<'static> {
    let t: []str<'static> = RMW_NAMES;
    return t[r as usize];
}

/// `O_VOP`: the code is a portable vector operation (`ir::core::OP_*`: the operators, the cast, the
/// `SIMD_*` operations from `OP_SIMD`, the lane-mask forms) in bits 0 to 7; the lanes are signed
/// integers (else unsigned, or floats). A `SIMD_*` operation of no result type writes memory: a
/// store through its operand 0, else its result at the address its last operand holds.
pub(package) const VOP_SIGNED: u16 = 256;
/// A conversion's result lanes are signed; for a `SIMD_*` operation, the result's lanes (for
/// `cast_changed`, its cast result operand's).
pub(package) const VOP_DSIGNED: u16 = 512;
/// A float to integer conversion that does not saturate: the lanes are not NaN and fit. A
/// `SIMD_SWIZZLE_ZERO` whose every index is below the lanes, and a `SIMD_COMPRESS_STORE` whose count
/// fits the slice from its start, so that the generator checks nothing (`lir::lower` `compress_chunks`).
pub(package) const VOP_UNCHECKED: u16 = 1024;
/// A float SIMD_MIN or SIMD_MAX that computes C's `fmin` or `fmax` per lane (the vectorized call): a lane
/// with a signaling NaN gives what the target's scalar instruction gives, as the call (arm64 `fminnm`). A
/// SIMD_ROUND_EVEN that computes C's `round`: halfway away from zero (arm64 `frinta`, `Package.vround_away`).
pub(package) const VOP_NUM: u16 = 2048;
/// A float SIMD_MIN or SIMD_MAX whose operand 0 has no NaN lane: a NaN lane of operand 1 gives operand 0's
/// (x86-64 and wasm32 blend no lane for a NaN operand 0).
pub(package) const VOP_NUMBER: u16 = 4096;
/// A VOP_NUM SIMD_MIN or SIMD_MAX that gives operand 0 for two NaN lanes, as the minimumNumber does of
/// its quieted first operand (`lir::lower` `min_num`): without it the target's choice (x86-64's packed
/// form gives operand 1, as its scalar one).
pub(package) const VOP_FIRST: u16 = 8192;
/// A masked load or store through a pointer that runs only where the processor has SVE (a masked last
/// iteration under `SYS_SVE`, `lir::loops::masked_last`): its predicate may be SVE's whatever the body's
/// features (`pred_mask`, `codegen::live::FOLD_PRED`).
pub(package) const VOP_PRED: u16 = 16384;
/// `Package.vminnum`: a minimumNumber of float vectors by SIMD_MIN and SIMD_MAX, by VOP_NUM ones of a
/// quieted operand, or by VOP_NUM ones as they are.
pub(package) const VMIN_EXACT: u8 = 1;
pub(package) const VMIN_QUIET: u8 = 2;
pub(package) const VMIN_NUM: u8 = 3;
/// The operation code of a `vop` (an `ir::core::OP_*` code).
pub(package) const VOP_CODE: u16 = 255;

/// The `O_VOP` flag bits and their text suffixes, in print/parse order.
pub(package) const VOP_FLAGS: [(u16, str<'static>); 7] = [
    (VOP_SIGNED, "s"),
    (VOP_DSIGNED, "ds"),
    (VOP_UNCHECKED, "unchecked"),
    (VOP_NUM, "num"),
    (VOP_NUMBER, "number"),
    (VOP_FIRST, "first"),
    (VOP_PRED, "pred"),
];

// ---- Records ------------------------------------------------------------------------------------------

/// One instruction: 16 bytes.
@derive(Eq)
pub(package) struct Inst {
    pub(package) op: u8,
    pub(package) ty: u8, // the result type, T_NONE without a result
    pub(package) aux: u16,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) c: u32,
}
static_assert(sizeof(Inst) == 16, "an instruction is 16 bytes");

/// Block `i` is `insts[start .. start + len]`; its last instruction is its terminator. Its parameters
/// are values `VPARAM | param_start + k`, their types `params[param_start + k]`.
@derive(Eq)
pub(package) struct Block {
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) param_start: u32,
    pub(package) param_len: u16,
    pub(package) flags: u16, // BLOCK_*
}

/// The block holds only a failure path (a panic or a trap): the one code an optimizing build may make
/// smaller rather than faster.
pub(package) const BLOCK_COLD: u16 = 1;
/// The loop this block heads runs what a vector or unrolled copy of it left (`lir::loops`): it neither
/// vectorizes nor unrolls.
pub(package) const BLOCK_NOVEC: u16 = 2;
/// The block runs rarely, though not only to fail: the side an `unlikely` (or `likely`) branch makes rare,
/// a block that calls a `@cold` function, a block only rare blocks reach or lead to (`lir::opt::estimate`).
/// It is optimized as a warm block; the code generators place it out of line, give its values' registers
/// to the warm paths' first, and save around its calls the scratch registers the warm paths keep values in.
pub(package) const BLOCK_UNLIKELY: u16 = 4;
/// A block that runs rarely: cold or unlikely.
pub(package) const BLOCK_RARE: u16 = BLOCK_COLD | BLOCK_UNLIKELY;
/// The loop this block heads runs what an interleaved vector copy of it left (`lir::loops`): it vectorizes
/// once more without interleaving (LLVM's epilogue vectorization), then is `BLOCK_NOVEC`; it unrolls not.
pub(package) const BLOCK_EPI: u16 = 8;
/// The loop this block heads was produced or visited by 2D cache blocking/tiling (`lir::loops`): do not
/// tile or interchange it again.
pub(package) const BLOCK_TILED: u16 = 16;
/// The loop this block heads already carries inserted indirect software prefetches (`lir::loops`).
pub(package) const BLOCK_PREFETCHED: u16 = 32;

/// A stack slot: `size` bytes aligned to `1 << align_log2`.
@derive(Eq)
pub(package) struct Slot {
    pub(package) size: u32,
    pub(package) align_log2: u8,
    pub(package) owned_mask: u16,
}

/// A source location: a package file and a 1-based line and column.
@derive(Eq)
pub(package) struct Loc {
    pub(package) file: u32,
    pub(package) line: u32,
    pub(package) col: u32,
}

/// Symbol kinds.
pub(package) const SK_FUNC: u8 = 0;
pub(package) const SK_DATA: u8 = 1;
/// Thread-local data: its address is the running thread's copy.
pub(package) const SK_TLS: u8 = 2;
/// Symbol linkage: visible to every object, or to its own only.
pub(package) const SL_GLOBAL: u8 = 0;
pub(package) const SL_LOCAL: u8 = 1;

/// A symbol: a name, a kind and a linkage, and its definition (`bodies` or `data` index), NONE for a
/// symbol another object defines (an extern C name).
pub(package) struct Sym {
    pub(package) name: u32, // a string id
    pub(package) kind: u8,
    pub(package) linkage: u8,
    pub(package) def: u32,
    /// The compilation unit (a module) whose object defines it, NONE when no unit claims it: the
    /// native backends' object per module reads it; the text form does not carry it.
    pub(package) unit: u32,
    /// The object section that holds it (a string id: the object format's own spelling,
    /// `@unsafe(link_section)`), NONE for its kind's section.
    pub(package) sect: u32,
    /// The linker keeps it though nothing refers to it (`@used`, a named section).
    pub(package) used: bool,
    /// `used` came from a `std/rt/*` `@export` runtime hook (not `@used`): keep through LIR pruning and
    /// IPRA so codegen may synthesize calls, but let the linker dead-strip if unreferenced.
    pub(package) no_retain: bool,
    /// A function the optimizer never inlines (`@noinline`).
    pub(package) noinline: bool,
    /// A function the optimizer inlines into every call it may whatever its size (`@always_inline`).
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
    /// A C function a parameter of which holds a `Secret` (through references, slices and fields too): it
    /// may read the secret with any operation, so no body calls it or takes its address (`lir::ct`).
    pub(package) sec: bool,
    /// Defined by its unit's own items, not added by the build (an instance, glue, data): a cached
    /// emission of the unit holds it. The text form does not carry it.
    pub(package) own: bool,
    /// A function only its own module's items may name: a free function without a visibility modifier or
    /// type parameters, neither `@export`, `@used` nor `main`. Its unit's other bodies may call it, its own
    /// items' instances too. The text form does not carry it.
    pub(package) internal: bool,
    /// A defined function internal to a whole-package executable build (not a library build, not `@export`,
    /// `@used`, `main`, `_start`, test hooks, named sections, or sealed assembly units). Includes `pub`,
    /// `pub(package)`, generic instantiations, and interface methods. The text form does not carry it.
    pub(package) pkg_internal: bool,
    /// A defined internal function whose every direct call site across the package is in a `BLOCK_RARE`
    /// block and whose address is never taken (`lir::run::Run::finish`): uses `preserve_most` and cold text
    /// placement (`place::cold_abi`).
    pub(package) rare_callee: bool,
    /// A C library's symbol (an extern declaration's): it may be in a shared library, so code takes its
    /// address through the linker's address slot. Every other symbol is in the program's image.
    pub(package) ext: bool,
    /// A function's signature as its definition has it (`Package.decls`), NONE when unrecorded: the
    /// lowering records it where it takes the function's address, for a backend that types that
    /// address (wasm) when the package holds no body of the function. The text form does not carry it.
    pub(package) sig: u32,
    /// The memory outside its own frame a call of it may read or write (`FX_*`): `lir::run::Run::new`
    /// infers it for a function with a body; both for any other. The text form does not carry it.
    pub(package) fx: u8,
    /// The parameters (a bit each) whose pointer a call of it may keep past the call or hand back (store,
    /// return, pass on to a call that may): `lir::run::Run::new` infers it for a function with a body;
    /// all for any other. The text form does not carry it.
    pub(package) esc: u64,
    /// The parameters (a bit each) whose memory a call of it may write (`FX_ARG`), its callees' writes
    /// through them included: `lir::run::Run::new` infers it for a function with a body; all for any other.
    /// The text form does not carry it.
    pub(package) wargs: u64,
    /// Where `Package.spans` holds, per parameter (the first 64), the bytes a call of it may read or write
    /// through that parameter (`SPAN_*`): the count, then an entry per parameter. `lir::run::Run::new`
    /// infers it for a function with a body; NONE, any byte through each, for any other. The text form
    /// does not carry it.
    pub(package) span: u32,
    /// What a call of it does to memory by its name (`alloc_of`): ALLOC_FRESH, ALLOC_FREE, ALLOC_MEMCMP or
    /// ALLOC_NONE.
    pub(package) alloc: u8,
    /// Compiler-internal local symbol (Mach-O `l` prefix) stripped from `__LINKEDIT` by the linker.
    pub(package) temp: bool,
}

pub(package) const NONE: u32 = 0xFFFFFFFF;
/// Sentinel key in `Body.ranges` for a proved `ensures` return-value range.
pub(package) const RET_RANGE_PARAM: u64 = 0x7FFFFFFF;
/// Sentinel operand in `Body.rels` for the return value (`ensures |r| r <op> p`).
pub(package) const REL_RET_PARAM: u64 = 0xFFFFFF;
/// Relational operator codes packed into `Body.rels` (`k1 << 36 | k2 << 12 | sg << 8 | op`).
pub(package) const REL_EQ: u64 = 0;
pub(package) const REL_NE: u64 = 1;
pub(package) const REL_LT: u64 = 2;
pub(package) const REL_LE: u64 = 3;
/// Bit layout of `Body.field_rels` (two u64 words each):
/// word 0: `(is_f1 << 63) | (k1 << 40) | (off1 << 16) | (mty << 9) | (sg << 8) | REL_*`
/// word 1: `(is_f2 << 63) | (k2 << 40) | (off2 << 16)`
pub(package) const FREL_IS_FIELD: u64 = 1u64 << 63;
pub(package) const FREL_K_SHIFT: u64 = 40;
pub(package) const FREL_K_MASK: u64 = 0x7FFFFF;
pub(package) const FREL_OFF_SHIFT: u64 = 16;
pub(package) const FREL_OFF_MASK: u64 = 0xFFFFFF;
pub(package) const FREL_RET: u32 = 0x7FFFFF;
/// `Package.half`: no binary16 instruction; conversions to and from f32 (`O_HTOF`, `O_FTOH`); those and
/// the arithmetic on binary16 values (arm64's FEAT_FP16).
pub(package) const HALF_NONE: u8 = 0;
pub(package) const HALF_CVT: u8 = 1;
pub(package) const HALF_ARITH: u8 = 2;
/// `Sym.alloc`: a C library or runtime allocation, which returns a block no other pointer reaches and
/// writes no memory the program reads but `errno` (an `i32`); a C library or runtime free, which writes no
/// memory the program may read. Only for a call from outside it: a package that defines the function
/// (wasm's C library, the runtime's leak tracker) treats it as any other (`lir::opt`'s `call_alloc`).
/// ALLOC_MEMCMP: the C library's `memcmp`, which `lir::opt` expands for a small count.
pub(package) const ALLOC_NONE: u8 = 0;
pub(package) const ALLOC_FRESH: u8 = 1;
pub(package) const ALLOC_FREE: u8 = 2;
pub(package) const ALLOC_MEMCMP: u8 = 3;

/// The `Sym.alloc` of the function named `name0` (`__sc_x_<c name>` is a C library name's alias).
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
/// Whether the C library function named `name0` (`__sc_x_<c name>` is an alias) reads and writes no memory
/// and comes back: `fabs`, `floor`, `ceil`, `trunc`, `round`, `fmin`, `fmax` and `copysign`, and their
/// `f` forms, whose results are exact and which set no `errno` (C17 7.12.7.2, 7.12.9, 7.12.11.1, 7.12.12).
/// A package that defines the function treats it as any other (`lir::opt`'s `effects`).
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
    return n == "fabs" || n == "floor" || n == "ceil" || n == "trunc" || n == "round" || n == "fmin" || n == "fmax" || n == "copysign";
}

/// Schema version of the LIR text format (`lir v1 ptr ...`).
pub(package) const TEXT_VERSION: u32 = 1;

/// `Sym.fx`: a call may read memory; a call may write memory; a call may write the memory its pointer
/// arguments address (and no other); a call may not come back (a panic, a trap, a loop, a recursion, a
/// call that may not); a call may preempt/migrate the coroutine to another thread (touches shared `CL_OTHER`
/// memory and TLS, never exclusive/frozen/local slots).
pub(package) const FX_READ: u8 = 1;
pub(package) const FX_WRITE: u8 = 2;
pub(package) const FX_ARG: u8 = 4;
pub(package) const FX_STALL: u8 = 8;
pub(package) const FX_PREEMPT: u8 = 16;
pub(package) const FX_ALL: u8 = FX_READ | FX_WRITE | FX_ARG | FX_STALL | FX_PREEMPT;

/// Post-optimization summary return flags (`BodySum.ret_flags`): non-null pointer, 0/1 bool, signed range,
/// up to two proved return-to-parameter/field relations in `rel0`/`rel1`,
/// and proved IEEE-754 float properties (`!is_nan`, `is_finite`, `>= 0.0`, `!= -0.0`).
pub(package) const RET_NONNULL: u16 = 1;
pub(package) const RET_BOOL: u16 = 2;
pub(package) const RET_RANGE: u16 = 4;
pub(package) const RET_REL: u16 = 8;
pub(package) const RET_REL2: u16 = 16;
pub(package) const RET_FLOAT_NONNAN: u16 = 32;
pub(package) const RET_FLOAT_FINITE: u16 = 64;
pub(package) const RET_FLOAT_NONNEG: u16 = 128;
pub(package) const RET_FLOAT_NONEG0: u16 = 256;
pub(package) const RET_ALL: u16 = RET_NONNULL | RET_BOOL | RET_RANGE | RET_REL | RET_REL2 | RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0;

/// Proved body flags (`Body.pflags`): panic-free and finite-terminating (`decreases` + all `OB_PANIC`
/// discharged).
pub(package) const PF_TOTAL: u8 = 1;
pub(package) const PF_ALL: u8 = PF_TOTAL;

/// Post-optimization summary of a body (`Run::job`), read by higher-level callers through `oc::Reads`.
@derive(Copy)
pub(package) struct BodySum {
    pub(package) fx: u8,
    pub(package) ret_flags: u16,
    pub(package) ret_rel: u32, // 0 or ((cond + 1) << 16 | param_idx) for proved `ret <cond> arg[k]`
    pub(package) wargs: u64,
    pub(package) esc: u64,
    pub(package) ret_lo: i64,
    pub(package) ret_hi: i64,
    pub(package) rel0: u64, // packed `RET_REL` return-to-arg or return-to-field relation
    pub(package) rel1: u64, // packed `RET_REL2` return-to-arg or return-to-field relation
}

/// Known non-yielding C runtime functions: they never preempt or migrate a coroutine (`FX_PREEMPT` clear).
pub(package) const fn no_preempt_libc(name0: str) bool {
    let name = if name0.len() >= 2 && name0.byte_at(0) == b'_' {
        name0.slice(1, name0.len())
    } else {
        name0
    };
    return name == "memcpy" || name == "memmove" || name == "memset" || name == "memcmp" || name == "strlen" || name == "strcmp" || name == "strncmp" || name == "memchr" || name == "malloc" || name == "calloc" || name == "realloc" || name == "free";
}
/// `Sym.span` entries: the bytes `[lo, hi)` relative to a pointer parameter a call may read or write
/// through it, `lo << 32 | hi` (32-bit each, two's complement, within `SPAN_MAX` of the pointer);
/// SPAN_NONE for none; SPAN_ANY for any byte (an escape, an offset not constant or past `SPAN_MAX`, a
/// call of a function without a body).
pub(package) const SPAN_NONE: u64 = 0;
pub(package) const SPAN_ANY: u64 = ~0u64;
pub(package) const SPAN_MAX: i64 = 4096;

/// `Package.protect`: no body has a stack canary, the bodies with a slot of at least 8 bytes, with any
/// slot, every body.
pub(package) const PROTECT_NONE: u8 = 0;
pub(package) const PROTECT_LARGE: u8 = 1;
pub(package) const PROTECT_SLOTS: u8 = 2;
pub(package) const PROTECT_ALL: u8 = 3;

/// `Package.fmath`: reassociation, reciprocals, no NaN or infinity, no signed zero, contraction into
/// fused multiply-adds.
pub(package) const FM_ASSOC: u8 = 1;
pub(package) const FM_RECIP: u8 = 2;
pub(package) const FM_FINITE: u8 = 4;
pub(package) const FM_NSZ: u8 = 8;
pub(package) const FM_CONTRACT: u8 = 16;

/// The key of word `w` of the dyn tables of layout `stem` (a hash of the table type's spelling): a dyn
/// call that reads that word keeps it in every such table (`Package::trim_tables`).
pub(package) const fn dyn_key(stem: u64, w: u32) u64 {
    let mut z = stem ^ (w as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15u64);
    z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return z ^ z >> 31;
}

/// A `dyn_used` entry: a value of a type that reaches a `dyn` value (`cemit::Mangle::reaches_dyn`) may get
/// to code built apart, which may call any word of a table: it crosses a C boundary (an extern function's
/// or a function pointer's parameters and results, an `@export` or `@used` item's), a static holds it, a
/// cast or a union member erases its type, or assembly may read it. A word's key that equals it only keeps
/// a word.
pub(package) const DYN_OUT: u64 = 0x64796E5F6F757400;

/// A branch's `aux`: 0 without a profile, else 1 + how many of BR_ODDS runs its edge `b` takes (the
/// training runs' counts, `Lower::profile_blocks`), which the frequencies split by (`codegen::live`).
pub(package) const BR_ODDS: u32 = 65534;

/// The `aux` of a branch whose edges swap (`BR_ODDS`).
pub(package) const fn br_swap(aux: u16) u16 {
    return if aux == 0 {
        0
    } else {
        (BR_ODDS + 2 - aux as u32) as u16
    };
}

/// Initialized data: `size` bytes aligned to `1 << align_log2`, the first `nbytes` from `bytes`
/// (`Package.bytes`), the rest zero, then `nrelocs` relocations from `relocs`.
pub(package) struct DataDef {
    pub(package) size: u32,
    pub(package) align_log2: u8,
    pub(package) readonly: bool,
    pub(package) bytes: u32,
    pub(package) nbytes: u32,
    pub(package) relocs: u32,
    pub(package) nrelocs: u32,
}

/// A pointer-sized field at `offset` of a data symbol that holds the address of `sym` plus `addend`.
pub(package) struct Reloc {
    pub(package) offset: u32,
    pub(package) sym: u32,
    pub(package) addend: i64,
}

/// The homogeneous aggregate element of layout `l` of `b`: its type when 1 to 4 leaves of one float type
/// or one 8- or 16-byte vector type tile the layout, else T_NONE.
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

// Signature and layout records in a body's pool. A signature is: parameter count, fixed-parameter count
// (with SIG_VARIADIC for a variadic one: a call's signature lists the variadic arguments' types after the
// fixed ones, a definition's lists none), the result, then the parameters. A parameter or result is a
// type code (T_NONE: no result), or AGG | layout pool index for an aggregate passed through memory. A
// layout is: size, log2 of the alignment, leaf count, then per leaf its offset and type: the scalars the
// calling convention classifies.
pub(package) const AGG: u32 = 0x80000000;
/// An `i8` or `i16` parameter or result that is signed: the calling convention sign-extends it, else
/// zero-extends it.
pub(package) const SIG_SEXT: u32 = 0x40000000;
/// An `i8` result that is a `bool`: 0 or 1 (`zero_one`).
pub(package) const SIG_BOOL: u32 = 0x20000000;
/// A `ptr` result that is never null (a reference `&T` / `&mut T`).
pub(package) const SIG_NONNULL: u32 = 0x10000000;
pub(package) const SIG_VARIADIC: u32 = 0x80000000;
/// A call site marked `noinline`: the inliner skips this call even when the callee is otherwise inlineable.
pub(package) const SIG_NOINLINE: u32 = 0x40000000;
/// Flag bits stored in a signature's `nfixed` word (`pool[sig + 1]`).
pub(package) const SIG_FLAGS: u32 = SIG_VARIADIC | SIG_NOINLINE;
/// `zero_one` follows at most ZO_DEPTH operations.
pub(package) const ZO_DEPTH: u32 = 3;

/// Whether value `v` of `b` is 0 or 1: a comparison, an overflow flag, a `bool` parameter (`Body.bools`), a
/// `bool` load (`MEM_BOOL`), a call's `bool` result (`SIG_BOOL`), and the `and`, `or`, `xor`, select,
/// extension or truncation of such values, `depth` operations deep.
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

/// The signature parameter value `v` of `b` is (its index), else NONE.
pub(package) const fn entry_param(b: &Body, v: Value) u32 {
    let e = b.blocks[0];
    if v == VNONE || (v & VPARAM) == 0 || (v & ~VPARAM) < e.param_start || (v & ~VPARAM) >= e.param_start + e.param_len as u32 {
        return NONE;
    }
    return (v & ~VPARAM) - e.param_start;
}

/// `Package.vops`: conversions and shifts in registers but a 64-bit integer to or from f64, an unsigned
/// integer to or from a float, and a shift of 16-byte vectors or of lanes of 1, 2 or (arithmetic) 8 bytes
/// (x86-64); each one (aarch64).
pub(package) const VOPS_SOME: u8 = 1;
pub(package) const VOPS_ALL: u8 = 2;
/// `Body.refs`: the bytes, the non-null flag, the read-only flag, REF_INNER for an aggregate parameter
/// (a by-value `[]mut T`, `[]T` or `str`) whose pointer at offset 0 is the one, and the exclusive flag.
pub(package) const REF_BYTES: u32 = 0x0FFFFFFF;
pub(package) const REF_NONNULL: u32 = 0x10000000;
pub(package) const REF_READONLY: u32 = 0x20000000;
pub(package) const REF_INNER: u32 = 0x40000000;
pub(package) const REF_NOALIAS: u32 = 0x80000000;

/// Alias classes (`lir::opt::Opt::classes`): no exclusive parameter's referent, exclusive parameter k's
/// (CL_NOALIAS + k), a read-only referent's loads (CL_FROZEN), any. Two accesses of different classes,
/// neither CL_MANY, touch different bytes; no write is CL_FROZEN.
pub(package) const CL_OTHER: u8 = 0;
pub(package) const CL_NOALIAS: u8 = 1;
/// A load of a read-only parameter's referent (`REF_READONLY`): no write of the body touches its bytes.
pub(package) const CL_FROZEN: u8 = 63;
pub(package) const CL_MANY: u8 = 64;

/// A body: its instructions and every table they index. `syms` and `msgs` map the body's symbol and
/// message numbers to its package's.
pub(package) struct Body {
    pub(package) insts: Vector<Inst>,
    pub(package) locs: Vector<u32>, // per instruction, an index into `lines`; 0 = no location
    pub(package) blocks: Vector<Block>, // block 0 is the entry
    pub(package) params: Vector<u8>,
    pub(package) pool: Vector<u32>,
    pub(package) words: Vector<u64>,
    pub(package) slots: Vector<Slot>,
    pub(package) syms: Vector<u32>,
    pub(package) msgs: Vector<u32>,
    pub(package) lines: Vector<Loc>, // entry 0 is "no location"
    /// Per instruction, the `lines` index of the call in this body it was inlined from (the outermost
    /// one), 0 for the body's own instruction; empty when nothing was inlined.
    pub(package) inl: Vector<u32>,
    pub(package) sig: u32, // the body's own signature (pool); NONE until set
    /// Per signature parameter, what a reference parameter points to for the whole call: the bytes a
    /// load may read (`REF_BYTES`), with REF_NOALIAS when no pointer that does not come from the
    /// parameter reaches them (a `&mut`), REF_READONLY when nothing writes them during the call (a `&T`
    /// whose `T` holds no `UnsafeCell`); 0 for any other parameter. Empty when no parameter is a
    /// reference.
    pub(package) refs: Vector<u32>,
    /// The `@owned` pointer fields of the reference parameters' referents (a user's promise: the buffer
    /// the field points to is reached only through it while the reference lives): `parameter << 32 |
    /// field offset` each, for a `&mut` (REF_NOALIAS) or a `&T` (REF_READONLY) whose buffer holds no
    /// `UnsafeCell`. Empty when none.
    pub(package) owned: Vector<u64>,
    /// Per signature parameter of the first 64, whether it holds 0 or 1 (a `bool`), a bit each.
    pub(package) bools: u64,
    /// The ranges the entry parameters hold for the whole call (a pattern type, a proved `requires`), plus
    /// an optional proved `ensures` return range under sentinel `RET_RANGE_PARAM`: three words each,
    /// `parameter << 1 | signed`, then the least and the greatest value in the width (signed sign-extended).
    pub(package) ranges: Vector<u64>,
    /// Pairwise entry-parameter (or return-to-parameter via `REL_RET_PARAM`) integer relations:
    /// `k1 << 36 | k2 << 12 | sg << 8 | REL_*`.
    pub(package) rels: Vector<u64>,
    /// Proved entry integer ranges on struct/slice fields of pointer parameters: three words each,
    /// `param << 40 | off << 8 | mty << 1 | sg`, `lo`, `hi`.
    pub(package) field_ranges: Vector<u64>,
    /// Proved entry/return integer relations involving at least one parameter struct/slice field:
    /// two words each (see `FREL_*`).
    pub(package) field_rels: Vector<u64>,
    /// The float rewrites (`FM_*`) the function allows beyond the package's `fmath`: FM_ASSOC under
    /// `@associative_math`. A caller allowing one its callee does not inlines no copy of it.
    pub(package) fmath: u8,
    /// The scopes of the inlined calls' exclusive parameters (`Scope`); empty when there is none.
    pub(package) scopes: Vector<Scope>,
    /// A `@constant_time` function's body (`lir::ct` checks it): only a constant-time caller inlines a copy.
    pub(package) ct: bool,
    /// Per entry parameter of the first 64 in a `@constant_time` body, whether its type contains `Secret<T>`.
    pub(package) sec_params: u64,
    /// The processor facts of a body compiled for more features than the build (`Cpu.own`): only a caller
    /// whose facts hold them inlines a copy.
    pub(package) cpu: Cpu,
    /// Raw per-block execution counts from `-fblock-counts` / `SC_PROFILE_USE` (empty when non-PGO).
    pub(package) counts: Vector<u64>,
    /// A naked function (`@unsafe(naked)`): its machine code is its `O_ASM` templates alone, in order,
    /// without a prologue or an epilogue.
    pub(package) naked: bool,
    /// A `@tail_call` function: returning calls must lower to constant-stack sibling/tail jumps in every
    /// build profile (refusing if a backend cannot emit a tail jump).
    pub(package) tail_call: bool,
    /// Prover-discharged body flags (`PF_*`, e.g. `PF_TOTAL`: panic-free and terminating).
    pub(package) pflags: u8,
    /// Proved `ensures` return-value facts (`RET_*`) seeded into `BodySum`.
    pub(package) seed_ret_flags: u16,
    /// Proved `ensures` parameter-relative return fact (`0` or `(cond + 1) << 16 | param_idx`).
    pub(package) seed_ret_rel: u32,
    /// Proved `ensures` signed return range `[seed_ret_lo, seed_ret_hi]` when `RET_RANGE` is set.
    pub(package) seed_ret_lo: i64,
    pub(package) seed_ret_hi: i64,
    cur: u32, // the block `emit` appends to
}

/// A scope of an inlined call (`Body.scopes`): within the copy of the call whose instructions have
/// `inl` value `site` (a `lines` entry of that call alone), `root` is the only path to the referent of
/// the callee's exclusive parameter `group` (`REF_NOALIAS`): an access of the copy through it and one of
/// the copy through any other pointer touch different bytes, as the language makes the parameter the
/// only path to its referent during the call. The roots of one site and group are one pointer (a view's
/// element pointer, loaded more than once).
@derive(Eq)
pub(package) struct Scope {
    pub(package) site: u32,
    pub(package) group: u32,
    pub(package) root: Value,
}

/// `Body::compact_pool`'s scratch: per old pool index, the copy of the record that starts there (its new
/// index plus 1 << 32 | its length; 0: none), the new pool, and per `lines` entry whether the body names
/// it, then its new index (`compact_lines`).
pub(package) struct PoolScratch {
    pub(package) map: Vector<u64>,
    pub(package) out: Vector<u32>,
    pub(package) lmap: Vector<u32>,
}

extend PoolScratch {
    pub(package) fn new() PoolScratch {
        return PoolScratch { map: Vector::<u64>::new(), out: Vector::<u32>::new(), lmap: Vector::<u32>::new() };
    }
}

// `v` itself when its spare capacity is modest (`<= 50%` of length or `<= 512 B`), else an exact copy.
fn settle<T: Copy>(v: &mut Vector<T>) Vector<T> {
    let spare = v.capacity() - v.len();
    if spare <= v.len() >> 1 || spare * sizeof(T) <= 512 {
        return replace(v, Vector::<T>::new());
    }
    return exact(v);
}

// An exact-capacity copy of `v`.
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

    /// A body without even the "no location" entry `new` makes: it allocates nothing, a placeholder until
    /// a body is moved in or built into it (`clear` then the tables).
    pub(package) const fn empty() Body {
        return Body { sig: NONE };
    }

    /// Empty the body for the next one, keeping every table's capacity.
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
        // Entry 0 too, for a body `empty` made.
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

    /// Whether `o` is the same body: every table and fact equal (the emission cursor aside).
    pub(package) const fn same(self: &Self, o: &Body) bool {
        return self.insts == o.insts && self.blocks == o.blocks && self.params == o.params && self.pool == o.pool && self.words == o.words && self.slots == o.slots && self.syms == o.syms && self.msgs == o.msgs && self.locs == o.locs && self.lines == o.lines && self.inl == o.inl && self.sig == o.sig && self.refs == o.refs && self.owned == o.owned && self.bools == o.bools && self.ranges == o.ranges && self.rels == o.rels && self.field_ranges == o.field_ranges && self.field_rels == o.field_rels && self.counts == o.counts && self.fmath == o.fmath && self.scopes == o.scopes && self.ct == o.ct && self.sec_params == o.sec_params && self.cpu == o.cpu && self.naked == o.naked && self.tail_call == o.tail_call && self.pflags == o.pflags && self.seed_ret_flags == o.seed_ret_flags && self.seed_ret_rel == o.seed_ret_rel && self.seed_ret_lo == o.seed_ret_lo && self.seed_ret_hi == o.seed_ret_hi;
    }

    /// Copy the body-level metadata tables and flags into a cleared `o` (keeping `o`'s instructions,
    /// blocks, parameters, locs, inl, and scopes for the caller to rebuild).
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

    /// This body's copy into `o`, whose buffers it reuses.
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

    /// An exact-size copy: one allocation per non-empty table and no growth slack.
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
    /// `compact`, with the tables that are about full moved out of `self` instead of copied (`settle`).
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

    /// Keep in the pool only the records the body names: its signature, then per instruction its
    /// signature (with its layouts), argument and operand lists, lane list, `asm` record and edges, each
    /// copied once in that order. A pass's dead edges and lists go, and so do the `lines` entries no
    /// instruction or scope names (`compact_lines`).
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
                // The edge list, then each edge, the list's entries the edges' new indexes.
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
        // Into the body's own buffer: an exact copy here would make a scratch body that later holds it
        // grow again (`Run::job` stores an exact copy of the body).
        assign(&mut self.pool, out);
        self.compact_lines(&mut s.lmap);
    }

    /// Keep in `lines` only entry 0 and the entries `locs`, `inl` and `scopes` name, in their order, and
    /// renumber those (`map`: scratch). Two equal entries stay two: each is a row of its own and an inline site of its own.
    // A copy of the body takes its `lines` whole, and the removed instructions' entries, of the body and
    // of each copy it inlined, would go along.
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

    // `compact_pool`'s copy of the `n` words at `at` (an empty range: the copy's end).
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

    // `compact_pool`'s copy of edge `e`.
    fn move_edge(self: &Self, e: u32, map: &mut Vector<u64>, out: &mut Vector<u32>) u32 {
        return self.move_range(e, 2 + self.pool[e as usize + 1], map, out);
    }

    /// A body of this body's signature alone (its aggregates' layouts with it) and its reference
    /// parameters' facts (`refs`, which a caller's `const_slots` reads), as a declaration's (`Package.decls`)
    /// or a replayed unit's record's.
    pub(package) fn signature_only(self: &Self) Body {
        let mut d = Body::new();
        let mut map = Vector::<u64>::new();
        self.signature_only_into(&mut d, &mut map);
        return d;
    }

    /// Populate `d` in place as `signature_only` using caller-owned `map` scratch (zero per-body allocations).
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

    // `compact_pool`'s copy of signature `s`, its aggregates' layouts copied too.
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

    // ---- Building ----

    /// A new block with parameters of `types`; its instructions follow until its terminator.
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

    /// Block `k`'s parameter `i` as a value.
    pub(package) const fn param(self: &Self, k: u32, i: u32) Value {
        return VPARAM | self.blocks[k as usize].param_start + i;
    }

    /// Start appending to block `k`: its instructions begin at the next instruction. Blocks are filled
    /// one at a time, each up to its terminator, in any order.
    pub(package) fn begin(self: &mut Self, k: u32) {
        let blk = self.blocks.index_mut(k as usize);
        blk.start = self.insts.len() as u32;
        blk.len = 0;
        self.cur = k;
    }

    /// The block begun last.
    pub(package) const fn current(self: &Self) u32 {
        return self.cur;
    }

    /// Remove the last instruction of the block begun last.
    pub(package) fn pop(self: &mut Self) {
        let _ = self.insts.pop();
        let _ = self.locs.pop();
        self.blocks.index_mut(self.cur as usize).len -= 1;
    }

    /// Append instruction `i` at location `loc` (a `lines` index) to the block begun last; its value.
    pub(package) fn emit(self: &mut Self, i: Inst, loc: u32) Value {
        self.insts.push(i);
        self.locs.push(loc);
        self.blocks.index_mut(self.cur as usize).len += 1;
        return self.insts.len() as u32 - 1;
    }

    /// The `lines` index of `l`, added when the last entry is another location.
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

    /// Append the values `vs` to the pool; the index of the first.
    pub(package) fn pool_list(self: &mut Self, vs: []u32) u32 {
        let at = self.pool.len() as u32;
        for i in 0..vs.len() {
            self.pool.push(vs[i]);
        }
        return at;
    }

    /// An edge to block `target` passing `args`, in the pool.
    pub(package) fn edge(self: &mut Self, target: u32, args: []Value) u32 {
        let at = self.pool.len() as u32;
        self.pool.push(target);
        self.pool.push(args.len() as u32);
        for i in 0..args.len() {
            self.pool.push(args[i]);
        }
        return at;
    }

    /// A signature: `params` (each a type code or AGG | layout), the first `nfixed` fixed and the rest
    /// variadic arguments when `variadic`, and the result `ret` (T_NONE for none).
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

    /// A layout of `size` bytes aligned to `1 << align_log2` with scalar leaves (offset, type) `leaves`.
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

    /// A slot of `size` bytes aligned to `1 << align_log2`.
    pub(package) fn slot(self: &mut Self, size: u32, align_log2: u8) u32 {
        self.slots.push(Slot { size: size, align_log2: align_log2, owned_mask: 0 });
        return self.slots.len() as u32 - 1;
    }

    // ---- Reading ----

    /// The type of value `v`.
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

    /// Edge `e`'s target block.
    pub(package) const fn edge_target(self: &Self, e: u32) u32
        panics if e as int >= self.pool.len() as int
    {
        return self.pool[e as usize];
    }

    /// Edge `e`'s argument count.
    pub(package) const fn edge_nargs(self: &Self, e: u32) u32
        panics if e as int + 1 >= self.pool.len() as int
    {
        return self.pool[e as usize + 1];
    }

    /// Edge `e`'s argument `i`.
    pub(package) const fn edge_arg(self: &Self, e: u32, i: u32) Value
        panics if e as int + 2 + i as int >= self.pool.len() as int
    {
        return self.pool[e as usize + 2 + i as usize];
    }

    /// Instruction `t` appended with instruction `from`'s location and inline site. Its value.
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

    /// The successor edges of terminator `t` into `out`.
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

    // `succ_edges` of switch `t`. Apart, so the common path saves no registers for its loop.
    @noinline
    fn switch_edges(self: &Self, t: Inst, out: &mut Vector<u32>) {
        for k in 0..t.aux as u32 + 1 {
            out.push(self.switch_edge(t, k));
        }
    }

    /// Edge `k` of switch `t`: case `k`'s, the default's at `k == aux`.
    @always_inline
    pub(package) const fn switch_edge(self: &Self, t: Inst, k: u32) u32 {
        return self.pool[(t.c + k) as usize];
    }
}

extend Body {
    /// The body's number for package symbol `s`, added when new.
    pub(package) fn ref_sym(self: &mut Self, s: u32) u32 {
        for i in 0..self.syms.len() {
            if self.syms[i] == s {
                return i as u32;
            }
        }
        self.syms.push(s);
        return self.syms.len() as u32 - 1;
    }

    /// The body's number for package message `m`, added when new.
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

// ---- Packages -----------------------------------------------------------------------------------------

/// The flags of `Cpu` in the text form's word (`Cpu::flags`).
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
/// The flags a function's run-time copy may add (`Package.copy_flags`): scalar instructions, which change
/// no vector width or layout.
pub(package) const CPU_SCALAR: u32 = CPU_POPCNT | CPU_LZCNT | CPU_LSE | CPU_RCPC | CPU_FMA | CPU_CSSC | CPU_BMI1 | CPU_BMI2 | CPU_MOVBE;

/// What a processor's features give the native backend (`emit::cemit` computes them from a feature set):
/// the build's (`Package.cpu`), or those of one body compiled for more features (`Body.cpu`: a
/// `@target_feature` function, a run-time copy of vector code), which the optimizer and the code generator
/// then read for that body (`Package::cpu_of`).
@derive(Eq, Hash)
pub(package) struct Cpu {
    /// A body's own facts; false: the body compiles for the build's.
    pub(package) own: bool,
    /// The bytes of a vector the native backend computes in one register (`target::table::Isa`), 0 for
    /// none: the loop vectorizer's vectors (`lir::loops`).
    pub(package) vector: u32,
    /// The lane sizes whose `clz`, `popcnt` and `bswap` the native backend computes in registers
    /// (`target::table::Isa`), a bit per size in bytes in bits 0 to 7, 8 to 15 and 16 to 23: the loop
    /// vectorizer widens them (`SIMD_CLZ`, `SIMD_POPCNT`, `SIMD_BSWAP`).
    pub(package) vec_bits: u32,
    /// The instructions the native backend takes to permute the lanes of up to three vectors in registers
    /// (`target::table::Isa`, a `shuffle` of three operands), 0 for none: the loop vectorizer loads and
    /// stores groups of every third element through them, at that cost.
    pub(package) vec_perm3: u8,
    /// The widening products (`O_VMULW`) the native backend computes in registers (`target::table::Isa`), a
    /// bit per operand lane size in bytes (1, 2, 4), unsigned in bits 0 to 7 and signed in bits 8 to 15: the
    /// loop vectorizer multiplies two extended values' narrow lanes.
    pub(package) vec_mulw: u16,
    /// The dot products (`O_VDOT`) the native backend computes in registers (`target::table::Isa`, arm64's
    /// with FEAT_DotProd), a bit per operand lane size in bytes, unsigned in bits 0 to 7 and signed in bits
    /// 8 to 15: the loop vectorizer sums the products of two extended values' narrow lanes so.
    pub(package) vec_dot: u16,
    /// Whether the native backend rounds float vectors to an integer in registers (`target::table::Isa`;
    /// x86-64 with SSE4.1), with `Package.vfloat`: the loop vectorizer then widens the calls of C's `floor`,
    /// `ceil` and `trunc`.
    pub(package) vround: bool,
    /// The processor counts set bits in one instruction: wasm32's every one, x86-64's where that is optional
    /// (`popcnt`, from x86-64-v2 or `-mpopcnt`).
    pub(package) popcnt: bool,
    /// The processor has SSE4.1 (x86-64 `roundsd`, from x86-64-v2 or `-msse4.1`): the C library's exact
    /// roundings are instructions (`target::x64intrin::SSE41_ROWS`).
    pub(package) sse41: bool,
    /// The native backend looks up the bytes of a 16-byte table by a vector of byte indices in one
    /// instruction (`SIMD_SWIZZLE_ZERO` of bytes; x86-64's SSSE3 `pshufb`, also on 32 and 64 bytes for a
    /// table of one 16-byte pattern and indices below 16): the loop vectorizer counts set bits by a table
    /// of the nibbles' counts (`lir::loops::nibble_count`).
    pub(package) vtbl: bool,
    /// The processor subtracts the even lanes and adds the odd ones of float vectors in one instruction
    /// (x86-64's SSE3 `addsubps`, `addsubpd`; from x86-64-v2 or `-msse3`): `codegen::live::FOLD_ADDSUB`.
    pub(package) addsub: bool,
    /// The processor counts leading zeros in one instruction, the width for 0 (x86-64's `lzcnt`, from
    /// x86-64-v3 or `-mlzcnt`).
    pub(package) lzcnt: bool,
    /// The processor has the Large System Extensions (arm64 `ldadd`, `cas`; Armv8.1-A): else an atomic
    /// read-modify-write or compare-and-swap is a loop of exclusive loads and stores.
    pub(package) lse: bool,
    /// The processor has FEAT_LRCPC (arm64 `ldapr`): an acquire load waits for no earlier release store.
    pub(package) rcpc: bool,
    /// What the processor does with IEEE binary16 values (`HALF_*`): `std::float`'s f16 computes in f32
    /// through `O_HTOF` and `O_FTOH` where it converts them.
    pub(package) half: u8,
    /// The processor has a scalar fused multiply-add (`O_FMA` for contraction).
    pub(package) fma: bool,
    /// The processor has FEAT_CSSC (arm64 Armv8.9): one instruction each counts trailing zeros (CTZ) and
    /// set bits (CNT) of a general register, takes its absolute value (ABS), and the minimum or maximum
    /// of two registers or a register and an 8-bit immediate (SMIN, SMAX, UMIN, UMAX).
    pub(package) cssc: bool,
    /// The processor has BMI1 (x86-64 `andn`, `blsr`, `blsi`, `blsmsk`; from x86-64-v3 or `-mbmi`).
    pub(package) bmi1: bool,
    /// The processor has BMI2 (x86-64 `shlx`, `shrx`, `sarx`, `rorx`, `mulx`: no flags, no fixed register;
    /// from x86-64-v3 or `-mbmi2`).
    pub(package) bmi2: bool,
    /// The processor has MOVBE (x86-64 loads and stores with the bytes reversed; from x86-64-v3 or
    /// `-mmovbe`).
    pub(package) movbe: bool,
    /// The engine runs WebAssembly relaxed SIMD (`+relaxed-simd`): the generator takes its forms whose
    /// results are fully determined where it uses them (`relaxed_laneselect` of a lane mask,
    /// `relaxed_swizzle` of indices below 16).
    pub(package) relaxed: bool,
    /// The processor governs vector loads and stores by a predicate a lane comparison sets (arm64 SVE:
    /// CMP into a predicate register, then LD1 or ST1, on the low 16 bytes of its registers): the loop
    /// vectorizer runs a vector loop's last iterations as one masked vector iteration (`lir::loops`
    /// `masked_tail`).
    pub(package) vpred: bool,
    /// The processor has AVX-512 VNNI with VL (x86-64 `vpdpbusd` on 16-, 32- and 64-byte vectors).
    pub(package) vnni: bool,
    /// A single-instruction byte dot product (`udot` or `vpdpbusd`) beats `O_VSUMW` for summing unsigned bytes into 4-byte lanes.
    pub(package) dot_sum: bool,
}

extend Cpu as Copy {}

extend Cpu {
    /// The facts of a body that compiles for the build's features.
    pub(package) const fn none() Cpu {
        return Cpu { half: HALF_NONE };
    }

    /// The facts with a flag each as one word (`CPU_*`), for the text form.
    pub(package) const fn flags(self: &Self) u32 {
        return self.vround as u32 * CPU_VROUND | self.popcnt as u32 * CPU_POPCNT | self.sse41 as u32 * CPU_SSE41 | self.vtbl as u32 * CPU_VTBL | self.addsub as u32 * CPU_ADDSUB | self.lzcnt as u32 * CPU_LZCNT | self.lse as u32 * CPU_LSE | self.rcpc as u32 * CPU_RCPC | self.fma as u32 * CPU_FMA | self.cssc as u32 * CPU_CSSC | self.bmi1 as u32 * CPU_BMI1 | self.bmi2 as u32 * CPU_BMI2 | self.movbe as u32 * CPU_MOVBE | self.relaxed as u32 * CPU_RELAXED | self.vpred as u32 * CPU_VPRED | self.vnni as u32 * CPU_VNNI | self.dot_sum as u32 * CPU_DOT_SUM;
    }

    /// A body's own facts from the words of the text form: the register bytes, `vec_bits`, `vec_perm3`,
    /// `vec_mulw`, `vec_dot`, the flags (`flags`) and `half`.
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
        };
    }

    /// These facts with the flags `f` (`CPU_SCALAR`) added: a run-time copy's (`Package.copy_flags`).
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

    /// Whether code made for these facts runs on a processor with `o`'s: no register is wider and no
    /// instruction is missing there. The inliner copies a body only into such a caller.
    pub(package) const fn within(self: &Self, o: Cpu) bool {
        let bits = (self.vec_bits & ~o.vec_bits) == 0 && (self.vec_mulw & ~o.vec_mulw) == 0 && (self.vec_dot & ~o.vec_dot) == 0;
        let perm = self.vec_perm3 == 0 || self.vec_perm3 == o.vec_perm3;
        let flags = (!self.vround || o.vround) && (!self.popcnt || o.popcnt) && (!self.sse41 || o.sse41) && (!self.vtbl || o.vtbl) && (!self.addsub || o.addsub) && (!self.lzcnt || o.lzcnt) && (!self.lse || o.lse) && (!self.rcpc || o.rcpc) && (!self.fma || o.fma) && (!self.cssc || o.cssc) && (!self.bmi1 || o.bmi1) && (!self.bmi2 || o.bmi2) && (!self.movbe || o.movbe) && (!self.relaxed || o.relaxed) && (!self.vpred || o.vpred) && (!self.vnni || o.vnni) && (!self.dot_sum || o.dot_sum);
        return self.vector <= o.vector && bits && perm && flags && self.half <= o.half;
    }
}

/// Whether `v` is a vector whose every byte equals one constant byte; returns `(true, byte)`.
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

/// What bodies share: the spellings, the files, the symbols, the panic messages, the data and the
/// bodies themselves. A tool adds to it with the calls the lowering uses, so a function with no source
/// is the same as a lowered one.
pub(package) struct Package {
    pub(package) ptr_bytes: u32, // the data model's pointer size
    /// The widest vector the C side passes in one vector register (16, 32 or 64), or 0 when C holds a
    /// vector as an array of its lanes: the calling conventions follow it (`mangle::vec_def`).
    pub(package) vec_regs: u32,
    /// Position-independent code for a shared library: a reference to a global symbol goes through the
    /// global offset table, as the symbol may resolve outside the library.
    pub(package) pic: bool,
    /// On ELF, a call of a C library's function (`Sym.ext`) goes through its global offset table slot,
    /// not a procedure linkage table stub (`-fno-plt`).
    pub(package) no_plt: bool,
    /// The objects carry debug information: line tables from the locations of the bodies, their file
    /// names relative to directory `comp_dir`.
    pub(package) debug: bool,
    /// Functions in this package cannot migrate between OS threads across calls (no M:N coroutine
    /// preemption): `O_SYMADDR` on `SK_TLS` stays invariant across calls and can be CSE'd/LICM'd.
    pub(package) no_coro_migrate: bool,
    /// Omit `__LD,__compact_unwind` and `__DWARF,__sc_calls` from Mach-O objects (external `nounwind` IR).
    pub(package) no_unwind: bool,
    pub(package) comp_dir: String,
    /// Bodies address their frames through the stack pointer, without a frame pointer, where they can.
    pub(package) omit_fp: bool,
    /// A call whose result its caller returns at once becomes a jump (`-foptimize-sibling-calls`): a call
    /// of the body's own function, into its start (`lir::opt`); another, to the callee after the caller's
    /// epilogue (the native backends).
    pub(package) tail: bool,
    /// Per level of the byte `__sc_simd_lv` (index k - 1 for level k), the `CPU_SCALAR` flags its
    /// processors have: a body whose code a level's flags change gets a copy for that level, which a stub
    /// under its name picks at run time (`codegen::place::copy_levels`). Empty for none.
    pub(package) copy_flags: Vector<u32>,
    /// `target::table::Target.dit` of the target: how the arm64 generator turns PSTATE.DIT on in a
    /// constant-time body (`Body.ct`).
    pub(package) dit: u8,
    /// The start-up stores in the byte `__sc_sve` whether the processor has SVE (`emit::cemit::sve_byte`):
    /// a body without `Cpu.vpred` runs its vector loops' masked last iterations where it does (`SYS_SVE`).
    pub(package) sve_byte: bool,
    /// The bodies with a stack canary (`PROTECT_*`).
    pub(package) protect: u8,
    /// How the native backend converts vectors and shifts their lanes (`target::table::Isa`): 0 lane by
    /// lane, VOPS_SOME or VOPS_ALL in registers. With either the loop vectorizer mixes lane widths up to a
    /// factor of two and shifts; its cost model counts the lane by lane forms of VOPS_SOME. With either the
    /// optimizer turns a select of a comparison into the lanes' minimum or maximum (`vec_minmaxes`; up to
    /// 32 bytes with VOPS_SOME).
    pub(package) vops: u8,
    /// The lane sizes whose vectors' high products (`O_MULHS`, `O_MULHU`) the native backend computes in
    /// registers (`target::table::Isa`), a bit per size in bytes (1, 2, 4): the loop vectorizer divides
    /// such lanes by a constant, which `lir::opt` turns into high products.
    pub(package) vec_mulh: u8,
    /// The vector registers a vectorized loop's reductions may hold over all its copies
    /// (`target::table::Isa`), 0 for no bound: the loop vectorizer interleaves fewer copies of reductions
    /// several registers wide.
    pub(package) vec_accs: u32,
    /// The vector registers the native generator gives the values that live past their block
    /// (`target::table::Isa.vector_homes`; 0: no bound), those of a body with a call that returns
    /// (`vector_homes_calls`), and the registers it keeps beside them for a block's own values
    /// (`vector_temps`): partial unrolling keeps its loop's values within them (`lir::loops` `split_plan`).
    pub(package) vec_homes: u32,
    pub(package) vec_homes_call: u32,
    pub(package) vec_temps: u32,
    /// The lane sizes whose saturating sums and differences (`SIMD_SAT_ADD`, `SIMD_SAT_SUB`) the native
    /// backend computes in registers (`target::table::Isa`), a bit per size in bytes (1, 2, 4): the loop
    /// vectorizer computes a saturating sum's idiom at the narrow lanes (`lir::loops`).
    pub(package) vec_sat: u8,
    /// The lane sizes whose absolute differences (`SIMD_ABS_DIFF`) the native backend computes in registers
    /// (`target::table::Isa`), a bit per size in bytes (1, 2, 4): the loop vectorizer computes the idiom at
    /// the narrow lanes.
    pub(package) vec_absd: u8,
    /// The widening sums (`O_VSUMW`) the native backend computes in registers (`target::table::Isa`), a bit
    /// per pair of lane sizes (`lir::loops::sumw_bit`): the loop vectorizer sums a narrower value's lanes
    /// into accumulators of such lanes.
    pub(package) vec_sumw: u16,
    /// The instructions a group-of-3 load's field takes, 0 for a permutation (`Cpu.vec_perm3`) after the
    /// loads (`target::table::Isa::vector_ld3`).
    pub(package) vec_ld3: u8,
    /// Whether the native backend computes the absolute value, C's `fmin` and `fmax`, and the fused
    /// multiply-add (with `fma`) of float vectors in registers (`target::table::Isa`): the loop vectorizer
    /// then widens the calls of C's `fabs`, `fmin`, `fmax` and `fma` (`lir::loops::lane_fn`).
    pub(package) vfloat: bool,
    /// Whether the backend rounds float vectors halfway away from zero in one instruction (arm64's FRINTA,
    /// `target::table::Isa::vector_round_away`): C's `round` widens to SIMD_ROUND_EVEN with VOP_NUM.
    pub(package) vround_away: bool,
    /// Whether the native backend computes `O_MULHU` of 64-bit integers in one instruction
    /// (`target::table::Isa`): the optimizer then divides by a 64-bit constant with a product.
    pub(package) mul_high: bool,
    /// Whether the native backend reverses the bytes of an integer in one instruction (`O_BSWAP`,
    /// `target::table::Isa`): the optimizer then makes one of a permutation of bytes.
    pub(package) bswap: bool,
    /// Whether the native backend reverses the bits of an integer in one instruction (`O_BITREV`,
    /// `target::table::Isa`): the optimizer then makes one of a reversal of bits.
    pub(package) bitrev: bool,
    /// Whether the native backend compares integer lanes of vectors of up to 32 bytes as unsigned
    /// (`target::table::Isa`): else the optimizer makes such a comparison the signed one of the lanes with
    /// their sign bits flipped.
    pub(package) vucmp: bool,
    /// Whether the native backend chains comparisons into conditional ones (`target::table::Isa`): an
    /// expanded `memcmp` equality is then the `or` of its pairs' inequalities, not an `or` of differences.
    pub(package) ccmp: bool,
    /// Whether the native backend's accesses step their base (`target::table::Isa::post_index`): the
    /// loops' counted addresses become pointers (`lir::loops::pointer_ivs`).
    pub(package) postinc: bool,
    /// Whether the native backend stores two registers at adjacent places by one instruction
    /// (`target::table::Isa::store_pair`): runs of stores of 0 of 8 bytes then stay stores
    /// (`lir::opt::Opt::zero_fills`).
    pub(package) store_pairs: bool,
    /// Whether the code generator stores the bytes of a small fill itself (`target::table::Isa::fill_inline`):
    /// else a fill is a call at every size, and runs of stores of 0 stay stores below FILL_CALL bytes
    /// (`lir::opt::Opt::zero_fills`).
    pub(package) fill_inline: bool,
    /// Whether the native backend's 32-bit operations clear the bits above and its addresses take no
    /// zero-extended 32-bit index (`target::table::Isa::wide_counters`): a loop's 32-bit counter that an
    /// address reads extended is carried extended (`lir::loops::wide_ivs`).
    pub(package) wide_ivs: bool,
    /// The largest aggregate argument the native backend passes by value through a copy of its own
    /// (`target::table::Isa::arg_copy`): the optimizer passes the source of a copy into such an argument
    /// in place of the copy.
    pub(package) arg_copy: u32,
    /// The largest aggregate result the native backend returns in registers (`target::table::Isa::ret_regs`):
    /// 16 bytes in two registers, none on wasm32 (through memory).
    pub(package) ret_regs: u32,
    /// The largest aggregate result a call under C's convention (an extern function's, an indirect one's)
    /// takes in registers (`target::table::CallConv::c_ret_regs`), a 128-bit integer apart: 8 under
    /// Microsoft x64, which returns a larger one through memory (`lir::lower::Lower::word_result`).
    pub(package) c_ret_regs: u32,
    /// Whether the calling convention passes a homogeneous float aggregate parameter or result (`homogeneous`)
    /// one element per register (AAPCS64): the packing of straight-line values (`lir::slp`) loads and stores
    /// no vector of its elements, which the native backend reads from and returns in their registers.
    pub(package) hfa_regs: bool,
    /// Whether the native backend joins two accesses of adjacent bytes (`target::table::Isa`): the
    /// vectorizer keeps each access's copies together (`lir::loops`).
    pub(package) apairs: bool,
    /// Whether the optimizer regroups a chain of additions into a tree (`target::table::Isa::sum_trees`,
    /// `lir::opt::Opt::reassociate`).
    pub(package) sum_trees: bool,
    /// The instructions a halving step of a vector's lane sum takes past the scalar addition it replaces
    /// (`target::table::Isa::vector_reduce`): SLP counts them against a sum's vectors (`lir::slp`).
    pub(package) vec_reduce: u8,
    /// Whether the optimizer splits each 128-bit integer into its two 64-bit words (`lir::pairs`), which
    /// the native backend keeps in registers (`target::table::Isa`); it needs the backend's 64-bit `mulhu`.
    pub(package) pairs: bool,
    /// The native backend starts each loop at a 16-byte boundary, as compilers do for speed but not size
    /// (x86-64: a loop's branches then share fewer fetch blocks and decoded-instruction cache lines).
    pub(package) align_loops: bool,
    /// The x86-64 backend places each function so that no boundary between two 64-byte lines falls inside
    /// one of its loops that holds a call and fits a line, nor inside it when it fits one (16, 32 or 64
    /// bytes of alignment and fill bytes before it): such a boundary costs up to a third of that code's
    /// time on the processors measured. A loop without a call stays where it is: AMD Zen 3 and Zen 4 run
    /// one faster with a boundary inside. With `align_loops`, in ELF and COFF objects; a Mach-O link
    /// gives every part of a section the section's alignment, and no processor that runs its images
    /// showed the cost.
    pub(package) fit_lines: bool,
    /// The native backend makes the bits of a 16-byte lane mask of bytes in one instruction
    /// (`target::table::Isa`, x86-64's PMOVMSKB): an unbounded scan finds the lane that leaves by them
    /// (`lir::loops::scan_bits`), else by a nibble a byte (`lir::loops::nibbles`).
    pub(package) mask_bits: bool,
    /// The native backend makes the bits of a lane comparison in an operation no longer than the masks'
    /// AND and sum (`target::table::Isa`): `lir::opt` `mask_sum` leaves such bits whole.
    pub(package) cmp_bits: bool,
    /// The native backend inserts a scalar into any lane of a vector in a register (`target::table::Isa`):
    /// else an unchecked gather builds its vector by interleaves of splats (`lir::opt` `gather_lanes`).
    pub(package) lane_insert: bool,
    /// The native backend reads or writes one lane of a vector at an address in one instruction
    /// (`target::table::Isa`): else `lir::opt` `lane0_access` makes a masked access of lane 0 alone the
    /// lane's scalar load or store.
    pub(package) lane_mem: bool,
    /// Whether automatic software prefetch insertion for indirect gather/scatter loops is profitable on the
    /// target (`lir::loops::prefetch_indirect`). Disabled on Apple Silicon Mach-O AArch64 (hardware DMP +
    /// wide OoO window make per-iteration `prfm` net-slower) and wasm32 (no-op).
    pub(package) sw_prefetch: bool,
    /// Bottom-up IPRA exact transitive register clobber mask per package symbol (`~0u64` when unknown),
    /// owning piece index, and piece SCC id for deterministic parallel DAG visibility.
    pub(package) ipra_clob: Vector<u64>,
    pub(package) ipra_owner: Vector<u32>,
    pub(package) ipra_scc: Vector<u32>,
    /// Top-down call-register graph soft avoidance mask per package symbol (`codegen::reggraph`).
    pub(package) ipra_avoid: Vector<u64>,
    /// Per package symbol, whether wasm32 promotes its `sret` to direct multi-value returns (`P_MULTI`).
    pub(package) wasm_mv: Vector<bool>,
    /// How the native backend computes a minimumNumber of float vectors in registers
    /// (`target::table::Isa`): 0 lane by lane, VMIN_EXACT by SIMD_MIN and SIMD_MAX, VMIN_QUIET by VOP_NUM
    /// ones of a number and an operand quieted by a VOP_NUM SIMD_MAX of itself, VMIN_NUM by VOP_NUM ones of
    /// a number and any operand (`lir::loops` `num_red`).
    pub(package) vminnum: u8,
    /// The instruction set whose intrinsics the native backend expands from templates (`target::intrin`),
    /// empty for none: `lir::run::Run::new` takes a call of one that computes from its arguments alone
    /// (`intrin::pure`) for a call that touches no memory.
    pub(package) isa: str<'static>,
    /// The optimizer lowers each `switch` with a range or many values to compares and branches
    /// (`lir::switches`): the native backends test a `switch`'s values one by one.
    pub(package) switch_tree: bool,
    /// The backend reads a switch's constants from a table and branches through a table whose entries pass
    /// arguments (`target::table::Isa::switch_tables`); else a dense switch stays only when its cases pass
    /// none (`lir::switches::lower`).
    pub(package) switch_tables: bool,
    /// The float rewrites the build allows (`FM_*`, `-ffast-math` and its parts).
    pub(package) fmath: u8,
    /// What the build's processor features give the backend; a body compiled for more holds its own
    /// (`cpu_of`).
    pub(package) cpu: Cpu,
    /// The bytes of the widest vector register any body of the program compiles for (`Cpu.vector` of the
    /// build's features, of its run-time copies' levels and of its functions' own sets): a body of
    /// narrower registers that callers may inline keeps its wide vectors whole for them (`lir::opt`).
    pub(package) vec_max: u32,
    /// The object sections split at their symbols, so the link can drop what nothing reaches
    /// (`codegen::obj::SPLIT_*`, `-ffunction-sections` and `-fdata-sections`); Mach-O splits at the link
    /// instead.
    pub(package) split: u8,
    pub(package) names: nm::Names, // file paths, symbol names and messages
    pub(package) files: Vector<u32>, // file id -> name id
    pub(package) syms: Vector<Sym>,
    pub(package) msgs: Vector<u32>, // message id -> name id
    pub(package) data: Vector<DataDef>,
    pub(package) bytes: Vector<u8>,
    pub(package) relocs: Vector<Reloc>,
    pub(package) bodies: Vector<Body>,
    /// The signatures `Sym.sig` records, each the `sig` of a body that has no instructions.
    pub(package) decls: Vector<Body>,
    pub(package) held: Held,
    /// Each word of a dyn table a dyn call reads (`dyn_key`), and `DYN_OUT` when a `dyn` value may cross to
    /// code built apart; per unit, those its own bodies add, for its held record (`lir::hold`).
    pub(package) dyn_used: Set<u64>,
    pub(package) dyn_own: Vector<Vector<u64>>,
    /// Each dyn table of an interface (not a `dyn fn`'s): its symbol and its layout (`dyn_key`'s `stem`).
    pub(package) dyn_tabs: Vector<(u32, u64)>,
    /// The parameters' byte ranges `Sym.span` indexes.
    pub(package) spans: Vector<u64>,
    /// Optional user-supplied axiom summaries for declared-only (`def == NONE`) function symbols,
    /// keyed by symbol index: carries proved `fx`/`esc`/`wargs` and `BodySum` return facts into `lir::run`.
    pub(package) ext_sums: Map<u32, BodySum>,
    // Per name id, its file, symbol and message ids plus 1 (0: none).
    file_of: Vector<u32>,
    sym_of: Vector<u32>,
    msg_of: Vector<u32>,
}

/// A cached unit's part in the optimization of the others (`lir::hold`): bodies and data definitions,
/// after the package's own, that the optimizer reads but neither optimizes nor emits.
pub(package) struct Held {
    /// The first held body and data definition, NONE when nothing is held; the package's bytes and
    /// relocations before the held data. Then the ends of the held data, bytes and relocations: the
    /// optimizer defines data after them (`lir::opt::const_slots`).
    pub(package) body: u32,
    pub(package) data: u32,
    pub(package) bytes: u32,
    pub(package) relocs: u32,
    pub(package) data_end: u32,
    pub(package) bytes_end: u32,
    pub(package) relocs_end: u32,
    /// Per held body: its symbol, its walk facts (`HELD_SHAPE`, `HELD_OK`, `HELD_COLD`), its effects (`Sym.fx`), the
    /// parameters whose memory it may write and those it may let escape (`Sym.esc`), a bit each, its
    /// parameters' byte ranges (`Sym.span`'s entries: `spans[span_at[k]..span_at[k + 1]]`) and its
    /// direct calls before optimization
    /// (`calls[at[k]..at[k + 1]]`: symbols, in instruction order).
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
    /// Direct callees that replayed units compiled with `preserve_most` (`Sym.rare_callee`), pinned on
    /// incremental rebuilds so replayed callers and freshly compiled callees never disagree on ABI.
    pub(package) pm_calls: Vector<u32>,
    /// Post-optimization non-`preserve_most` direct calls, `O_SYMADDR`, and `O_ASM` function references
    /// actually emitted by replayed units' objects: keeps them alive and ABI-consistent on replay.
    pub(package) emit_refs: Vector<u32>,
    /// Per held body, the key of the optimizer's entry its unit's build took or wrote (`lir::ocache`; 0:
    /// none), which the cache keeps while the unit's record serves.
    pub(package) keys: Vector<u128>,
    /// Per held data definition, its symbol.
    pub(package) dsyms: Vector<u32>,
    /// Per held data symbol, its definition's alignment (log2), which `drop_held` keeps: a reference reads
    /// it (`Package::data_align`).
    pub(package) dalign: Map<u32, u8>,
}

/// `Held.flags`: the inliner's shape test passed (`lir::inline::shape_ok`); its callers may inline the
/// optimized body.
pub(package) const HELD_SHAPE: u16 = 1;
pub(package) const HELD_OK: u16 = 2;
/// The function is `@cold` (`Sym.cold`): a replayed unit's functions are not lowered, which marks it.
pub(package) const HELD_COLD: u16 = 4;
/// The function is `@always_inline` (`Sym.always`), for the same reason.
pub(package) const HELD_ALWAYS: u16 = 8;
/// A parameter of the function holds a `Secret` (`Sym.sec`).
pub(package) const HELD_SEC: u16 = 16;
/// The function's `Sym.used` (`@used`, `@export`, a named section), which decides the convention its
/// callers take (`win64`), `Sym.noinline`, `Sym.internal`, `Sym.pkg_internal`, and `Sym.rare_callee`: a
/// held symbol has every fact of the symbol a build that lowers its unit makes (the optimizer's results
/// hash them, `lir::ocache`).
pub(package) const HELD_USED: u16 = 32;
pub(package) const HELD_NOINLINE: u16 = 64;
pub(package) const HELD_INTERNAL: u16 = 128;
pub(package) const HELD_PKG_INTERNAL: u16 = 256;
pub(package) const HELD_RARE_CALLEE: u16 = 512;
pub(package) const HELD_HOT: u16 = 1024;
pub(package) const HELD_NO_RETAIN: u16 = 2048;
/// In `.tu_cache`, the inlinable body is stored in `.opt_cache/pack` under `(ka, kb)` rather than inline.
pub(package) const HELD_OC_BODY: u16 = 4096;

extend Held {
    pub(package) const fn new() Held {
        return Held { body: NONE, data: NONE };
    }
}

extend Package {
    /// The number of bodies the held part of the package leaves out: all of them when none is held.
    pub(package) const fn held_bodies(self: &Self) usize {
        return ast::pick(self.held.body == NONE, self.bodies.len(), self.held.body as usize);
    }

    /// Per body, the symbol of the function it defines, else NONE.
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

    /// The processor facts body `b` compiles for: its own, else the build's.
    pub(package) const fn cpu_of(self: &Self, b: &Body) Cpu {
        return ast::pick(b.cpu.own, b.cpu, self.cpu);
    }

    /// An empty package for a data model with `ptr_bytes`-byte pointers.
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
            // Small: a parallel lowering makes a package per shard, and the tables grow geometrically.
            names: nm::Names::with_capacity(1 << 8, 1 << 4),
            held: Held::new(),
        };
    }

    /// Clear each method word of the dyn tables (`dyn_tabs`) that no dyn call reads (`dyn_used`), unless a
    /// `dyn` value may cross to code built apart (`DYN_OUT`): the link then drops the methods that only those
    /// words named. The table's release (word 0) and type name (word 1) stay. The words it cleared.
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

    // The id of spelling `s`, with the per-name tables grown to cover it.
    pub(package) fn name(self: &mut Self, s: str) u32 {
        let id = self.names.intern(s);
        while self.sym_of.len() <= id as usize {
            self.file_of.push(0);
            self.sym_of.push(0);
            self.msg_of.push(0);
        }
        return id;
    }

    /// The spelling of name `id`.
    pub(package) const fn spell(self: &Self, id: u32) str {
        return self.names.spell(id);
    }

    /// The id of file `path`, added when new: the file of the locations a tool gives its own input.
    pub(package) fn add_file(self: &mut Self, path: str) u32 {
        let n = self.name(path);
        if self.file_of[n as usize] == 0 {
            self.files.push(n);
            self.file_of[n as usize] = self.files.len() as u32;
        }
        return self.file_of[n as usize] - 1;
    }

    /// Whether the program defines symbol `s`: here, or in a unit the build replayed, whose definitions the
    /// optimizer reads held and the code generators do not see (`Sym.unit`, `drop_held`). Code that a
    /// reference to `s` compiles to reads this, not `Sym.def`: a replayed unit changes no other unit's code.
    pub(package) const fn defines(self: &Self, s: u32) bool {
        let y = self.syms[s as usize];
        return y.def != NONE || y.unit != NONE;
    }

    /// The alignment (log2) of data symbol `s` the program defines (`defines`): its definition's, else its
    /// held definition's (`Held.dalign`); 0 when neither is known.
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

    /// The symbol named `name`, or NONE.
    pub(package) const fn find_symbol(self: &Self, name: str) u32 {
        let n = self.names.find(name);
        if n < 0 || n as usize >= self.sym_of.len() || self.sym_of[n as usize] == 0 {
            return NONE;
        }
        return self.sym_of[n as usize] - 1;
    }

    /// A new symbol `name` of `kind` (`SK_*`) and `linkage` (`SL_*`), not yet defined; NONE when the
    /// name exists: a tool's symbol never merges with another.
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
                rare_callee: false,
                hot: false,
                ext: false,
                sig: NONE,
            },
        );
        self.sym_of[n as usize] = self.syms.len() as u32;
        return self.syms.len() as u32 - 1;
    }

    /// The symbol `name`, added as an undefined global of `kind` when new: a reference.
    pub(package) fn symbol(self: &mut Self, name: str, kind: u8) u32 {
        let s = self.find_symbol(name);
        if s != NONE {
            return s;
        }
        return self.add_symbol(name, kind, SL_GLOBAL);
    }

    /// Symbol `s` lives in the object section `spec` (its format's spelling).
    pub(package) fn set_section(self: &mut Self, s: u32, spec: str) {
        let n = self.name(spec);
        let y = self.syms.index_mut(s as usize);
        y.sect = n;
    }

    /// The id of panic message `text`, interned.
    pub(package) fn add_message(self: &mut Self, text: str) u32 {
        let n = self.name(text);
        if self.msg_of[n as usize] == 0 {
            self.msgs.push(n);
            self.msg_of[n as usize] = self.msgs.len() as u32;
        }
        return self.msg_of[n as usize] - 1;
    }

    /// Define data symbol `sym`: `size` bytes aligned to `1 << align_log2`, starting with `init` (the
    /// rest zero), with the pointer fields `relocs` (offsets inside `size`). False when `sym` is no
    /// undefined data symbol or the bytes do not fit.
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

    /// Record a proved summary (`BodySum`) for declared-only function symbol `sym`.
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

    /// Declared-only function summary for symbol `sym`, if any.
    pub(package) const fn ext_summary(self: &Self, sym: u32) Option<BodySum> {
        if self.ext_sums.len() == 0 {
            return None;
        }
        return switch self.ext_sums.get(&sym) {
            Some(v) => Some(*v),
            None => None,
        };
    }

    /// Define function symbol `sym` as a compact copy of `body`. The caller verifies the body first
    /// (`lir::verify::check`); false when `sym` is no undefined function symbol.
    pub(package) fn define(self: &mut Self, sym: u32, body: &Body) bool {
        if sym as usize >= self.syms.len() || self.syms[sym as usize].kind != SK_FUNC || self.syms[sym as usize].def != NONE {
            return false;
        }
        self.bodies.push(body.compact());
        self.syms.index_mut(sym as usize).def = self.bodies.len() as u32 - 1;
        return true;
    }

    /// Remove the held bodies and data definitions (`Held`): their symbols are undefined again. The data
    /// defined after the held data, with their bytes and relocations, move down over them.
    pub(package) fn drop_held(self: &mut Self) {
        if self.held.body == NONE {
            return;
        }
        // Keep the signature of any held function whose address an emitted body or data object takes,
        // or that an emitted body calls: wasm's `fn_type_known` and native `is_pm_sym` read `Sym.sig`
        // once `def` is cleared.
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
        for s in 0..self.syms.len() {
            let y = self.syms[s];
            if y.kind != SK_FUNC && y.def != NONE && y.def >= de {
                self.syms.index_mut(s).def = y.def - nd;
            }
        }
        self.held = Held::new();
    }

    /// Data definition `d`'s initial bytes.
    pub(package) const fn data_bytes(self: &Self, d: &DataDef) Slice<u8> {
        return self.bytes[d.bytes as usize..(d.bytes + d.nbytes) as usize];
    }

    /// Move every symbol, message, file, data definition and body of `other` into this package. One name
    /// is one symbol; a name both define keeps this package's definition (an emission two emitters
    /// repeat). False, with this package incomplete, when the data models differ.
    pub(package) fn absorb(self: &mut Self, other: &Package) bool {
        let mut none = Vector::<Body>::new();
        return self.absorb_from(other, &mut none);
    }

    /// `absorb`, the bodies moved out of `other` (each it gives is left empty), not copied.
    pub(package) fn absorb_move(self: &mut Self, other: &mut Package) bool {
        let mut bs = replace(&mut other.bodies, Vector::<Body>::new());
        let ok = self.absorb_from(other, &mut bs);
        other.bodies = bs;
        return ok;
    }

    // `absorb`, the bodies taken from `moved` when it holds `other`'s, else copied from `other`.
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
            // A call marks its callee (`Sym.sec`) in the package that lowers the call.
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
        // The table words `other`'s dyn calls read, per unit too, and its tables' layouts (`trim_tables`).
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

// ---- The 128-bit operations by halves, proved ----

// The native code generators compute an `i128` as two 64-bit words (`int128`, `icmp128` and `shift128` of
// `target::a64gen` and `target::x64gen`): the lemmas below prove each sequence's words against the 128-bit
// operation, arm64's and x86's (`shld`, `shrd`) shifts each.

// The value of the pair `hi`, `lo`: an unsigned 128-bit integer.
spec fn u128v(hi: u64, lo: u64) int {
    return hi as int * 18446744073709551616 + lo as int;
}

// 2^128.
spec fn m128() int {
    return 340282366920938463463374607431768211456;
}

// Two pairs are equal where their words are.
lemma pair_eq(ah: u64, al: u64, bh: u64, bl: u64)
    ensures u128v(ah, al) == u128v(bh, bl) == (ah == bh && al == bl)
{}

// A sum of two words: its low word and its carry.
lemma add_carry(a: u64, b: u64)
    ensures a.wrapping_add(b) as int + if a.wrapping_add(b) < a {
        18446744073709551616
    } else {
        0
    } == a as int + b as int
{}

// A difference of two words: its low word and its borrow.
lemma sub_borrow(a: u64, b: u64)
    ensures a.wrapping_sub(b) as int == a as int - b as int + if a < b {
        18446744073709551616
    } else {
        0
    }
{}

// ADDS then ADC (`add`, `adc` on x86): the low words' carry goes into the high words' sum, modulo 2^128.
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

// SUBS then SBC (`sub`, `sbb`): the low words' borrow comes out of the high words' difference, modulo 2^128.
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

// An unsigned comparison by the borrow of the subtraction: a high word below, or equal high words and a low
// word below.
lemma ult128(ah: u64, al: u64, bh: u64, bl: u64)
    ensures (ah < bh || ah == bh && al < bl) == u128v(ah, al) < u128v(bh, bl)
{}

// Equal pairs: no bit of either word's `xor` is set.
lemma eq128(ah: u64, al: u64, bh: u64, bl: u64)
    ensures (al ^ bl | ah ^ bh) == 0 == (u128v(ah, al) == u128v(bh, bl))
{
    pair_eq(ah, al, bh, bl);
    assert (al ^ bl | ah ^ bh) == 0 == (ah == bh && al == bl) by {};
}

// The value of the pair read as a signed 128-bit integer.
spec fn s128v(hi: u64, lo: u64) int {
    return (hi as i64) as int * 18446744073709551616 + lo as int;
}

// SUBS then SBCS (`cmp`, `sbb`): the high words' signed difference less the borrow is negative (N != V: LT)
// exactly where the signed pair is below, and its unsigned one (C clear: LO) where the unsigned pair is.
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

// A word product: its low word and its high word (UMULH, `mul`'s rdx).
lemma mul_split(a: u64, b: u64, h: u64)
    requires h as int == a as int * b as int / 18446744073709551616
    ensures a.wrapping_mul(b) as int + h as int * 18446744073709551616 == a as int * b as int
{}

// The product's low 128 bits: the low words' full product, plus the cross products' low words in the high
// word.
lemma mul128(ah: u64, al: u64, bh: u64, bl: u64, h: u64)
    requires h as int == al as int * bl as int / 18446744073709551616
    ensures (u128v(ah, al) * u128v(bh, bl) - u128v(
        h.wrapping_add(al.wrapping_mul(bh)).wrapping_add(ah.wrapping_mul(bl)),
        al.wrapping_mul(bl),
    )) % m128() == 0
{
    mul_split(al, bl, h);
}

// The pair `hi`, `lo` as one 128-bit integer.
const fn pair(hi: u64, lo: u64) u128 {
    return hi as u128 << 64usize | lo;
}

// `shift128` left: below 64, the high word takes the low word's top bits (`(lo >> 1) >> (63 - n)`, which
// shifts by no 64); from 64 on, the low word shifted moves up and the low word is 0.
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
    // One case of the word the count selects at a time.
    if (n & 64) != 0 {} else {}
}

// `shift128` right: below 64, the low word takes the high word's low bits (`(hi << 1) << (63 - n)`, which
// shifts by no 64); from 64 on, the high word shifted moves down, and the high word is 0, or its sign for
// an arithmetic shift.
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
    // One case of the word the count selects at a time.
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
    // One case of the word the count selects at a time.
    if (n & 64) != 0 {} else {}
}

// x86's `shld hi, lo, cl` (a count below 64): the high word of `hi:lo` shifted left.
const fn shld(hi: u64, lo: u64, m: u64) u64 {
    return (pair(hi, lo) << m as usize >> 64usize) as u64;
}

// x86's `shrd lo, hi, cl` (a count below 64): the low word of `hi:lo` shifted right.
const fn shrd(lo: u64, hi: u64, m: u64) u64 {
    return (pair(hi, lo) >> m as usize) as u64;
}

// x86's `shift128` left: `shld`, `shl`, and from 64 on the low word moves up.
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
    // One case of the word the count selects at a time.
    if (n & 64) != 0 {} else {}
}

// x86's `shift128` right: `shrd`, `shr` or `sar`, and from 64 on the high word moves down, the fill 0 or
// the sign.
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
    // One case of the word the count selects at a time.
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
    // One case of the word the count selects at a time.
    if (n & 64) != 0 {} else {}
}

// x86's `shld hi, lo, cl` and `shrd lo, hi, cl` by their manual's definition (a count of 0 leaves the
// destination) are arm64's form and `shld`, `shrd` above.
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
    // The zero count apart: one proof per case.
    if m == 0 {} else {}
}

/// The training runs' block counts `text` (`SC_PROFILE_USE`) by function: lines `name<TAB>count`
/// (`SC_BLOCK_COUNTS`: the function ran) or `name<TAB>c0 c1 ..` (`SC_BLOCK_PROFILE`: the executions of
/// each of its Core IR blocks), of one run or of several appended. Keyed by the name's hash (`ast::fnv`;
/// a wrong match only moves code), also past the name's first `__`: the counting build's runtime imports
/// modules of its own, so it may prefix the names of a program of one module, which a build without it
/// spells bare. A function's block counts add up over its lines; a line of one count gives none, and a
/// line that is not counts is no line.
pub(package) fn profile_parse(text: str) Map<u64, Vector<u64>> {
    let mut out = Map::<u64, Vector<u64>>::new();
    let mut at: usize = 0;
    // Each step takes one line.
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

// Add the block counts `cs` of a line of function `h` to its counts in `m` (`profile_parse`).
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
