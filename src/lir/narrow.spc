// Value-range integer narrowing (`lir::narrow`):
// 1. Whole-body forward signed+unsigned interval analysis over LIR SSA values (T_I8..T_I128), seeded
//    from constants, `Body.ranges`, `Body.field_ranges`, `BodySum` return ranges, dominating
//    `O_ASSUME(AK_COND)` guards, branch-edge comparisons, loop-header monotonic IV bounds, and
//    counted-loop accumulator bounds.
// 2. Non-escaping private stack-slot element narrowing: shrinks uniform-stride integer slots
//    (e.g., `[u32; N]` -> `[u16; N]`, `i128` -> `i64`/`i32`) when every stored value fits a
//    narrower type, rescaling derived `O_PTRADD` strides and load/store types.
// 3. Target-aware SSA value-web narrowing: rewrites proved-in-range integer webs (`T_I128 -> <=T_I64`,
//    `T_I64 -> T_I32`, and `T_I32/T_I64 -> T_I16/T_I8` inside vectorizable loops, divisions, or
//    narrow-sink/source webs) while skipping ABI boundaries, `O_SECRET`-tainted values, and
//    unprofitable scalar sub-32-bit shrinks.
import lir::ir as *;
import lir::rebuild as rb;
import lir::verify as lv;
import ast::ast as ast;

// Fixed-point iteration caps: fast O(N) bounded convergence.
const FIXPOINT_ITERS: u32 = 8;
const WIDEN_AFTER: u32 = 3;
// Maximum branch-condition conjunction depth inspected for `O_ASSUME` / `O_BR` refinement.
const COND_DEPTH: u32 = 4;
// Maximum slots tracked in private-slot narrowing per body.
const MAX_SLOTS: usize = 256;
// Maximum trip-count bound used in accumulator range inference (avoids u64 product overflow).
const MAX_TRIP_BOUND: u64 = 1u64 << 48;

// Signedness modes for narrowed representations.
const MODE_NONE: u8 = 0;
const MODE_U: u8 = 1; // unsigned [0, 2^w - 1], extends via O_ZEXT
const MODE_S: u8 = 2; // signed [-2^(w-1), 2^(w-1) - 1], extends via O_SEXT
const MODE_BOTH: u8 = 3; // non-negative and fits signed [0, 2^(w-1) - 1]

struct NarrowCtx<'a> {
    order: []'a u32,
    pred_at: []'a u32,
    preds: []'a u32,
    inner: []'a u32,
    lparent: []'a u32,
    idom: []'a u32,
    has_csum: []'a bool,
    csums: []'a BodySum,
}

/// Signed + unsigned 64-bit-bounded interval for an integer SSA value (T_I8..T_I128).
/// For T_I128, `u_ok` means the value fits in `u64` (`[ulo, uhi]`); `s_ok` means it fits in `i64`
/// (`[slo, shi]`). Values exceeding 64 bits leave `u_ok`/`s_ok` false so they stay T_I128.
@derive(Copy, Eq)
struct Range {
    known: bool,
    u_ok: bool,
    s_ok: bool,
    ulo: u64,
    uhi: u64,
    slo: i64,
    shi: i64,
}

const fn umask(bits: u32) u64 {
    if bits >= 64 {
        return ~0u64;
    }
    return (1u64 << bits as u64) - 1;
}

const fn smax_of(bits: u32) i64 {
    if bits >= 64 {
        return i64::MAX;
    }
    return ((1u64 << (bits - 1) as u64) - 1) as i64;
}

const fn smin_of(bits: u32) i64 {
    if bits >= 64 {
        return i64::MIN;
    }
    return (~0u64 << (bits - 1) as u64) as i64;
}

const fn r_bottom() Range {
    return Range { known: false, u_ok: false, s_ok: false, ulo: 0, uhi: 0, slo: 0, shi: 0 };
}

@always_inline
const fn r_top(ty: u8) Range {
    if ty == T_I128 {
        return Range { known: true, u_ok: false, s_ok: false, ulo: 0, uhi: ~0u64, slo: i64::MIN, shi: i64::MAX };
    }
    let w = type_bits(ty, 8);
    if w == 0 || w > 64 {
        return Range { known: true, u_ok: false, s_ok: false, ulo: 0, uhi: ~0u64, slo: i64::MIN, shi: i64::MAX };
    }
    return Range { known: true, u_ok: true, s_ok: true, ulo: 0, uhi: umask(w), slo: smin_of(w), shi: smax_of(w) };
}

@always_inline
const fn r_const_u64(ty: u8, raw: u64) Range {
    if ty == T_I128 {
        let s_ok = raw <= i64::MAX as u64;
        return Range {
            known: true,
            u_ok: true,
            s_ok: s_ok,
            ulo: raw,
            uhi: raw,
            slo: ast::pick(s_ok, raw as i64, i64::MIN),
            shi: ast::pick(s_ok, raw as i64, i64::MAX),
        };
    }
    let w = type_bits(ty, 8);
    let u = raw & umask(w);
    let s = sign_extend(u, w);
    return Range { known: true, u_ok: true, s_ok: true, ulo: u, uhi: u, slo: s, shi: s };
}

const fn r_const_i128(lo: u64, hi: u64) Range {
    if hi == 0 {
        let s_ok = lo <= i64::MAX as u64;
        return Range {
            known: true,
            u_ok: true,
            s_ok: s_ok,
            ulo: lo,
            uhi: lo,
            slo: ast::pick(s_ok, lo as i64, i64::MIN),
            shi: ast::pick(s_ok, lo as i64, i64::MAX),
        };
    }
    if hi == ~0u64 && lo as i64 < 0 {
        return Range { known: true, u_ok: false, s_ok: true, ulo: 0, uhi: ~0u64, slo: lo as i64, shi: lo as i64 };
    }
    return r_top(T_I128);
}

// Synchronize signed and unsigned views of `r` for integer type `ty`.
const fn r_tighten(ty: u8, mut r: Range) Range {
    if !r.known {
        return r;
    }
    if ty == T_I128 {
        if r.u_ok && r.ulo > r.uhi {
            return r_top(ty);
        }
        if r.s_ok && r.slo > r.shi {
            return r_top(ty);
        }
        if r.u_ok && r.uhi <= i64::MAX as u64 {
            let nlo = r.ulo as i64;
            let nhi = r.uhi as i64;
            if !r.s_ok {
                r.s_ok = true;
                r.slo = nlo;
                r.shi = nhi;
            } else {
                r.slo = r.slo.max(nlo);
                r.shi = r.shi.min(nhi);
            }
        }
        if r.s_ok && r.slo >= 0 {
            let nlo = r.slo as u64;
            let nhi = r.shi as u64;
            if !r.u_ok {
                r.u_ok = true;
                r.ulo = nlo;
                r.uhi = nhi;
            } else {
                r.ulo = r.ulo.max(nlo);
                r.uhi = r.uhi.min(nhi);
            }
        }
        if r.u_ok && r.ulo > r.uhi || r.s_ok && r.slo > r.shi {
            return r_top(ty);
        }
        return r;
    }
    let w = type_bits(ty, 8);
    if w == 0 || w > 64 {
        return r_top(ty);
    }
    let um = umask(w);
    let smn = smin_of(w);
    let smx = smax_of(w);
    let half = 1u64 << (w - 1) as u64;
    if !r.u_ok {
        r.u_ok = true;
        r.ulo = 0;
        r.uhi = um;
    } else {
        if r.uhi > um {
            r.uhi = um;
        }
        if r.ulo > r.uhi {
            return r_top(ty);
        }
    }
    if !r.s_ok {
        r.s_ok = true;
        r.slo = smn;
        r.shi = smx;
    } else {
        if r.slo < smn {
            r.slo = smn;
        }
        if r.shi > smx {
            r.shi = smx;
        }
        if r.slo > r.shi {
            return r_top(ty);
        }
    }
    // Cross-tighten non-negative and strictly-negative subranges.
    if r.uhi < half {
        r.slo = r.slo.max(r.ulo as i64);
        r.shi = r.shi.min(r.uhi as i64);
    } else if r.ulo >= half {
        r.slo = r.slo.max(sign_extend(r.ulo, w));
        r.shi = r.shi.min(sign_extend(r.uhi, w));
    }
    if r.slo >= 0 {
        r.ulo = r.ulo.max(r.slo as u64);
        r.uhi = r.uhi.min(r.shi as u64);
    } else if r.shi < 0 {
        r.ulo = r.ulo.max(r.slo as u64 & um);
        r.uhi = r.uhi.min(r.shi as u64 & um);
    }
    if r.ulo > r.uhi || r.slo > r.shi {
        return r_top(ty);
    }
    return r;
}

const fn r_join(ty: u8, a: Range, b: Range) Range {
    if !a.known {
        return b;
    }
    if !b.known {
        return a;
    }
    let u_ok = a.u_ok && b.u_ok;
    let s_ok = a.s_ok && b.s_ok;
    let out = Range {
        known: true,
        u_ok: u_ok,
        s_ok: s_ok,
        ulo: ast::pick(u_ok, a.ulo.min(b.ulo), 0u64),
        uhi: ast::pick(u_ok, a.uhi.max(b.uhi), ~0u64),
        slo: ast::pick(s_ok, a.slo.min(b.slo), i64::MIN),
        shi: ast::pick(s_ok, a.shi.max(b.shi), i64::MAX),
    };
    return r_tighten(ty, out);
}

const fn r_meet(ty: u8, a: Range, b: Range) Range {
    if !a.known {
        return b;
    }
    if !b.known {
        return a;
    }
    let mut out = a;
    if b.u_ok {
        if !out.u_ok {
            out.u_ok = true;
            out.ulo = b.ulo;
            out.uhi = b.uhi;
        } else {
            out.ulo = out.ulo.max(b.ulo);
            out.uhi = out.uhi.min(b.uhi);
        }
    }
    if b.s_ok {
        if !out.s_ok {
            out.s_ok = true;
            out.slo = b.slo;
            out.shi = b.shi;
        } else {
            out.slo = out.slo.max(b.slo);
            out.shi = out.shi.min(b.shi);
        }
    }
    return r_tighten(ty, out);
}

// Which representation modes (`MODE_U`, `MODE_S`, `MODE_BOTH`, `MODE_NONE`) hold `r` in type `ty`.
const fn r_fit_modes(r: Range, ty: u8) u8 {
    if !r.known {
        return MODE_NONE;
    }
    let w = type_bits(ty, 8);
    if w == 0 || w > 64 {
        return MODE_NONE;
    }
    let mut m: u8 = 0;
    if r.u_ok && r.uhi <= umask(w) {
        m |= MODE_U;
    }
    if r.s_ok && r.slo >= smin_of(w) && r.shi <= smax_of(w) {
        m |= MODE_S;
    }
    return m;
}

const fn fits_mode(r: Range, ty: u8, mode: u8) bool {
    return (r_fit_modes(r, ty) & mode) != 0;
}

// Smallest power-of-two minus one covering `x` (`0` -> `0`, `5` -> `7`).
const fn bit_cover(x: u64) u64 {
    if x == 0 {
        return 0;
    }
    let lz = x.leading_zeros() as u64;
    if lz == 0 {
        return ~0u64;
    }
    return ~0u64 >> lz;
}

const fn add_u64_ov(a: u64, b: u64) (bool, u64) {
    if a > ~0u64 - b {
        return (true, 0);
    }
    return (false, a + b);
}

const fn mul_u64_ov(a: u64, b: u64) (bool, u64) {
    if b == 0 || a <= ~0u64 / b {
        return (false, a * b);
    }
    return (true, 0);
}

const fn add_i64_ov(a: i64, b: i64) (bool, i64) {
    let r = a as i128 + b;
    if r < i64::MIN || r > i64::MAX {
        return (true, 0);
    }
    return (false, r as i64);
}

const fn sub_i64_ov(a: i64, b: i64) (bool, i64) {
    let r = a as i128 - b;
    if r < i64::MIN || r > i64::MAX {
        return (true, 0);
    }
    return (false, r as i64);
}

const fn mul_i64_ov(a: i64, b: i64) (bool, i64) {
    let r = a as i128 * b;
    if r < i64::MIN || r > i64::MAX {
        return (true, 0);
    }
    return (false, r as i64);
}

const fn eval_add(ty: u8, a: Range, b: Range) Range {
    if !a.known || !b.known {
        return r_bottom();
    }
    let mut out = r_top(ty);
    let um = if ty == T_I128 {
        ~0u64
    } else {
        umask(type_bits(ty, 8))
    };
    if a.u_ok && b.u_ok {
        let (ovh, hi) = add_u64_ov(a.uhi, b.uhi);
        let (ovl, lo) = add_u64_ov(a.ulo, b.ulo);
        if !ovh && !ovl && hi <= um {
            out.u_ok = true;
            out.ulo = lo;
            out.uhi = hi;
        }
    }
    let smn = if ty == T_I128 {
        i64::MIN
    } else {
        smin_of(type_bits(ty, 8))
    };
    let smx = if ty == T_I128 {
        i64::MAX
    } else {
        smax_of(type_bits(ty, 8))
    };
    if a.s_ok && b.s_ok {
        let (ovl, lo) = add_i64_ov(a.slo, b.slo);
        let (ovh, hi) = add_i64_ov(a.shi, b.shi);
        if !ovl && !ovh && lo >= smn && hi <= smx {
            out.s_ok = true;
            out.slo = lo;
            out.shi = hi;
        }
    }
    return r_tighten(ty, out);
}

const fn eval_sub(ty: u8, a: Range, b: Range) Range {
    if !a.known || !b.known {
        return r_bottom();
    }
    let mut out = r_top(ty);
    if a.u_ok && b.u_ok && a.ulo >= b.uhi {
        out.u_ok = true;
        out.ulo = a.ulo - b.uhi;
        out.uhi = a.uhi - b.ulo;
    }
    let smn = if ty == T_I128 {
        i64::MIN
    } else {
        smin_of(type_bits(ty, 8))
    };
    let smx = if ty == T_I128 {
        i64::MAX
    } else {
        smax_of(type_bits(ty, 8))
    };
    if a.s_ok && b.s_ok {
        let (ovl, lo) = sub_i64_ov(a.slo, b.shi);
        let (ovh, hi) = sub_i64_ov(a.shi, b.slo);
        if !ovl && !ovh && lo >= smn && hi <= smx {
            out.s_ok = true;
            out.slo = lo;
            out.shi = hi;
        }
    }
    return r_tighten(ty, out);
}

const fn eval_mul(ty: u8, a: Range, b: Range) Range {
    if !a.known || !b.known {
        return r_bottom();
    }
    let mut out = r_top(ty);
    let um = if ty == T_I128 {
        ~0u64
    } else {
        umask(type_bits(ty, 8))
    };
    if a.u_ok && b.u_ok {
        let (ovh, hi) = mul_u64_ov(a.uhi, b.uhi);
        let (ovl, lo) = mul_u64_ov(a.ulo, b.ulo);
        if !ovh && !ovl && hi <= um {
            out.u_ok = true;
            out.ulo = lo;
            out.uhi = hi;
        }
    }
    let smn = if ty == T_I128 {
        i64::MIN
    } else {
        smin_of(type_bits(ty, 8))
    };
    let smx = if ty == T_I128 {
        i64::MAX
    } else {
        smax_of(type_bits(ty, 8))
    };
    if a.s_ok && b.s_ok {
        let (o0, p0) = mul_i64_ov(a.slo, b.slo);
        let (o1, p1) = mul_i64_ov(a.slo, b.shi);
        let (o2, p2) = mul_i64_ov(a.shi, b.slo);
        let (o3, p3) = mul_i64_ov(a.shi, b.shi);
        if !o0 && !o1 && !o2 && !o3 {
            let lo = p0.min(p1).min(p2.min(p3));
            let hi = p0.max(p1).max(p2.max(p3));
            if lo >= smn && hi <= smx {
                out.s_ok = true;
                out.slo = lo;
                out.shi = hi;
            }
        }
    }
    return r_tighten(ty, out);
}

// Refine `rx` (type `ty`) given that `x <cc> y` holds, where `y` has range `ry`.
const fn refine_cmp(ty: u8, cc: u16, rx: Range, ry: Range) Range {
    if !rx.known || !ry.known {
        return rx;
    }
    let mut out = rx;
    if cc == C_EQ {
        return r_meet(ty, rx, ry);
    }
    if cc == C_ULT {
        if ry.u_ok {
            if ry.uhi == 0 {
                return rx;
            }
            let hi = ry.uhi - 1;
            if !out.u_ok || hi < out.uhi {
                out.u_ok = true;
                out.uhi = hi;
            }
        }
        return r_tighten(ty, out);
    }
    if cc == C_ULE {
        if ry.u_ok && (!out.u_ok || ry.uhi < out.uhi) {
            out.u_ok = true;
            out.uhi = ry.uhi;
        }
        return r_tighten(ty, out);
    }
    if cc == C_UGT {
        if ry.u_ok && ry.ulo < ~0u64 {
            let lo = ry.ulo + 1;
            if out.u_ok && lo > out.ulo {
                out.ulo = lo;
            }
        }
        return r_tighten(ty, out);
    }
    if cc == C_UGE {
        if ry.u_ok && out.u_ok && ry.ulo > out.ulo {
            out.ulo = ry.ulo;
        }
        return r_tighten(ty, out);
    }
    if cc == C_SLT {
        if ry.s_ok && ry.shi > i64::MIN {
            let hi = ry.shi - 1;
            if out.s_ok {
                if hi < out.shi {
                    out.shi = hi;
                }
            } else if out.u_ok && hi >= 0 {
                out.s_ok = true;
                out.slo = out.ulo.min(i64::MAX as u64) as i64;
                out.shi = hi;
            }
        }
        return r_tighten(ty, out);
    }
    if cc == C_SLE {
        if ry.s_ok {
            if out.s_ok {
                if ry.shi < out.shi {
                    out.shi = ry.shi;
                }
            } else if out.u_ok && ry.shi >= 0 {
                out.s_ok = true;
                out.slo = out.ulo.min(i64::MAX as u64) as i64;
                out.shi = ry.shi;
            }
        }
        return r_tighten(ty, out);
    }
    if cc == C_SGT {
        if ry.s_ok && ry.slo < i64::MAX {
            let lo = ry.slo + 1;
            if out.s_ok && lo > out.slo {
                out.slo = lo;
            }
        }
        return r_tighten(ty, out);
    }
    if cc == C_SGE {
        if ry.s_ok && out.s_ok && ry.slo > out.slo {
            out.slo = ry.slo;
        }
        return r_tighten(ty, out);
    }
    if cc == C_NE && ry.u_ok && ry.ulo == ry.uhi {
        let k = ry.ulo;
        if out.u_ok {
            if k == out.ulo && out.ulo < out.uhi {
                out.ulo += 1;
            } else if k == out.uhi && out.uhi > out.ulo {
                out.uhi -= 1;
            }
        }
        return r_tighten(ty, out);
    }
    return rx;
}

const fn invert_cond(cc: u16) u16 {
    if cc == C_EQ {
        return C_NE;
    }
    if cc == C_NE {
        return C_EQ;
    }
    if cc == C_SLT {
        return C_SGE;
    }
    if cc == C_SLE {
        return C_SGT;
    }
    if cc == C_SGT {
        return C_SLE;
    }
    if cc == C_SGE {
        return C_SLT;
    }
    if cc == C_ULT {
        return C_UGE;
    }
    if cc == C_ULE {
        return C_UGT;
    }
    if cc == C_UGT {
        return C_ULE;
    }
    if cc == C_UGE {
        return C_ULT;
    }
    return cc;
}

const fn swap_cond(cc: u16) u16 {
    if cc == C_SLT {
        return C_SGT;
    }
    if cc == C_SLE {
        return C_SGE;
    }
    if cc == C_SGT {
        return C_SLT;
    }
    if cc == C_SGE {
        return C_SLE;
    }
    if cc == C_ULT {
        return C_UGT;
    }
    if cc == C_ULE {
        return C_UGE;
    }
    if cc == C_UGT {
        return C_ULT;
    }
    if cc == C_UGE {
        return C_ULE;
    }
    return cc;
}

const fn unsigned_cond(cc: u16) u16 {
    if cc == C_SLT {
        return C_ULT;
    }
    if cc == C_SLE {
        return C_ULE;
    }
    if cc == C_SGT {
        return C_UGT;
    }
    if cc == C_SGE {
        return C_UGE;
    }
    return cc;
}

const fn is_signed_cond(cc: u16) bool {
    return cc >= C_SLT && cc <= C_SGE;
}

const fn is_unsigned_cond(cc: u16) bool {
    return cc >= C_ULT && cc <= C_UGE;
}

const fn is_narrow_int(ty: u8) bool {
    return ty >= T_I8 && ty <= T_I128;
}

const fn is_const_int(b: &Body, v: Value) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let op = b.insts[v as usize].op;
    return op == O_ICONST || op == O_WCONST && b.insts[v as usize].ty == T_I128;
}

const fn const_u64_of(b: &Body, v: Value) Option<u64> {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return None;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICONST {
        let w = type_bits(t.ty, 8);
        return Some((t.b as u64 << 32 | t.a as u64) & umask(w));
    }
    if t.op == O_WCONST && t.ty == T_I128 && t.b == 2 && b.words[t.a as usize + 1] == 0 {
        return Some(b.words[t.a as usize]);
    }
    return None;
}

const fn const_raw_lo(b: &Body, v: Value) u64 {
    let t = b.insts[v as usize];
    if t.op == O_ICONST {
        return t.b as u64 << 32 | t.a as u64;
    }
    return b.words[t.a as usize];
}

// Match `field_ranges` entry for an entry-parameter pointer load (same format as `lir::opt`).
const fn load_field_range(b: &Body, t: Inst) Option<Range> {
    if b.field_ranges.len() == 0 || t.op != O_LOAD || !is_narrow_int(t.ty) || t.ty == T_I128 {
        return None;
    }
    let mut base = t.a;
    let mut off = (t.c as i32) as i64;
    if base != VNONE && (base & (VPARAM | VFLAG)) == 0 && b.insts[base as usize].op == O_PTRADD {
        let p = b.insts[base as usize];
        if p.b == VNONE {
            base = p.a;
            off += p.c as i32;
        }
    }
    if base == VNONE || (base & VPARAM) == 0 || off < 0 {
        return None;
    }
    let e0 = b.blocks[0];
    let q = base & ~VPARAM;
    if q < e0.param_start || q >= e0.param_start + e0.param_len as u32 {
        return None;
    }
    let pk = (q - e0.param_start) as u64;
    let mut i: usize = 0;
    while i + 2 < b.field_ranges.len() {
        let head = b.field_ranges[i];
        let hpk = head >> 40;
        let hoff = (head >> 8 & 0xFFFFFFFFu64) as i64;
        let hmty = (head >> 1 & 0x7F) as u8;
        if hpk == pk && hoff == off && hmty == t.ty {
            let sg = (head & 1) != 0;
            let lo = b.field_ranges[i + 1];
            let hi = b.field_ranges[i + 2];
            let mut r = r_top(t.ty);
            if sg {
                r.slo = lo as i64;
                r.shi = hi as i64;
            } else {
                r.ulo = lo;
                r.uhi = hi;
            }
            return Some(r_tighten(t.ty, r));
        }
        i += 3;
    }
    return None;
}

// Match `Body.refs` (`REF_INNER | REF_BYTES`) slice length load at offset `sizeof(usize)`.
const fn load_view_len_range(b: &Body, t: Inst) Option<Range> {
    if b.refs.len() == 0 || t.op != O_LOAD || (t.aux & MEM_VOLATILE) != 0 {
        return None;
    }
    if !(t.ty == T_I64 && t.c == 8 || t.ty == T_I32 && t.c == 4) {
        return None;
    }
    if t.a == VNONE || (t.a & (VPARAM | VFLAG)) != VPARAM {
        return None;
    }
    let e0 = b.blocks[0];
    let q = t.a & ~VPARAM;
    if q < e0.param_start || q >= e0.param_start + e0.param_len as u32 {
        return None;
    }
    let pk = (q - e0.param_start) as usize;
    if pk >= b.refs.len() || (b.refs[pk] & REF_INNER) == 0 || (b.refs[pk] & REF_BYTES) == 0 {
        return None;
    }
    let elem = (b.refs[pk] & REF_BYTES) as u64;
    let isize_max = mask_of(type_bits(t.ty, 8)) >> 1;
    let mut r = r_top(t.ty);
    r.ulo = 0;
    r.uhi = isize_max / elem;
    return Some(r_tighten(t.ty, r));
}

// Per-block refinement record (`val` tightened to `rng` from instruction `at_inst` onward in `blk`,
// and in all blocks strictly dominated by `blk`). `at_inst == 0` for block-entry branch refinements.
@derive(Copy)
struct RefFact {
    at_inst: u32,
    val: Value,
    rng: Range,
}

// Private-slot analysis summary for one stack slot.
@derive(Copy)
struct SlotInfo {
    ok: bool,
    has_store: bool,
    orig_ty: u8,
    new_ty: u8,
    mode: u8,
    range: Range,
}

/// Reusable scratch state for `lir::narrow` (held on `Opt`, zero heap churn across bodies).
pub(package) struct Narrow {
    ni: usize,
    npar: usize,
    ranges: Vector<Range>,
    // Per block `k`: slice `ref_start[k]..ref_end[k]` in `refs` of dominating `O_ASSUME` / single-pred branch facts.
    ref_start: Vector<u32>,
    ref_end: Vector<u32>,
    refs: Vector<RefFact>,
    ref_gen: Vector<u32>,
    cur_ref_gen: u32,
    // Per value: block index where it is defined.
    def_blk: Vector<u32>,
    // Per block: whether it sits in a vectorizable innermost loop.
    vec_loop: Vector<bool>,
    // Per loop header `h`: proved upper bound on trip count (`0` = unknown).
    trip_max: Vector<u64>,
    // Secret-tainted SSA values (never narrowed).
    secret: Vector<bool>,
    // Loop exit-controlling induction variables (never narrowed below native width unless T_I128).
    is_iv: Vector<bool>,
    // Final chosen target type (`T_NONE` or `orig_ty` = unchanged) and mode (`MODE_U` / `MODE_S`).
    want_ty: Vector<u8>,
    want_mode: Vector<u8>,
    // Whether value feeds an `O_PTRADD` index (avoid narrowing below 32-bit / pointer width).
    ptr_idx: Vector<bool>,
    // Use counts and narrow-boundary markers per value.
    uses: Vector<u32>,
    narrow_touch: Vector<bool>,
    // Connected-component union-find for profitability grouping.
    uf: Vector<u32>,
    comp_ops: Vector<u32>,
    comp_real: Vector<u32>,
    comp_div: Vector<bool>,
    comp_vec: Vector<bool>,
    comp_narrow: Vector<bool>,
    comp_loop: Vector<bool>,
    comp_ptr: Vector<bool>,
    comp_ext: Vector<u32>,
    comp_loop_ext: Vector<u32>,
    comp_i128: Vector<bool>,
    comp_drop: Vector<bool>,
    comp_tw: Vector<u8>,
    // Slot narrowing scratch.
    slot_of: Vector<u32>, // per inst: slot index + 1 if derived from a stack slot, 0 otherwise
    slots: Vector<SlotInfo>,
    // Rebuild value maps (new value at `want_ty[x]`).
    val_n: Vector<Value>,
    // Temporary buffers.
    hdr_old: Vector<Range>,
    edge_args: Vector<Value>,
    types_tmp: Vector<u8>,
    edges_tmp: Vector<u32>,
    inner_hdr: Vector<bool>,
}

extend Narrow {
    pub(package) fn new() Narrow {
        return Narrow {
            ni: 0,
            npar: 0,
            ranges: Vector::<Range>::new(),
            ref_start: Vector::<u32>::new(),
            ref_end: Vector::<u32>::new(),
            refs: Vector::<RefFact>::new(),
            ref_gen: Vector::<u32>::new(),
            cur_ref_gen: 0,
            def_blk: Vector::<u32>::new(),
            vec_loop: Vector::<bool>::new(),
            trip_max: Vector::<u64>::new(),
            secret: Vector::<bool>::new(),
            is_iv: Vector::<bool>::new(),
            want_ty: Vector::<u8>::new(),
            want_mode: Vector::<u8>::new(),
            ptr_idx: Vector::<bool>::new(),
            uses: Vector::<u32>::new(),
            narrow_touch: Vector::<bool>::new(),
            uf: Vector::<u32>::new(),
            comp_ops: Vector::<u32>::new(),
            comp_real: Vector::<u32>::new(),
            comp_div: Vector::<bool>::new(),
            comp_vec: Vector::<bool>::new(),
            comp_narrow: Vector::<bool>::new(),
            comp_loop: Vector::<bool>::new(),
            comp_ptr: Vector::<bool>::new(),
            comp_ext: Vector::<u32>::new(),
            comp_loop_ext: Vector::<u32>::new(),
            comp_i128: Vector::<bool>::new(),
            comp_drop: Vector::<bool>::new(),
            comp_tw: Vector::<u8>::new(),
            slot_of: Vector::<u32>::new(),
            slots: Vector::<SlotInfo>::new(),
            val_n: Vector::<Value>::new(),
            hdr_old: Vector::<Range>::new(),
            edge_args: Vector::<Value>::new(),
            types_tmp: Vector::<u8>::new(),
            edges_tmp: Vector::<u32>::new(),
            inner_hdr: Vector::<bool>::new(),
        };
    }

    @always_inline
    const fn is_secret(self: &Self, x: usize) bool {
        return unlikely(self.secret.len() != 0) && self.secret[x];
    }

    const fn vix(self: &Self, v: Value) usize {
        return rb::val_ix(self.ni, v);
    }

    const fn in_loop(h: u32, k: u32, inner: []u32, lparent: []u32) bool {
        let mut cur = inner[k as usize];
        let mut guard: u32 = 0;
        while cur != NONE && guard < 64 {
            if cur == h {
                return true;
            }
            cur = lparent[cur as usize];
            guard += 1;
        }
        return false;
    }

    @noinline
    const fn range_at_refs(self: &Self, ty: u8, k: u32, at_inst: u32, v: Value, idom: []u32, ix: usize) Range {
        let mut r = self.ranges[ix];
        let mut cur = k;
        let mut steps: u32 = 0;
        let refs = self.refs.as_slice();
        while cur != NONE && steps < 32 {
            let s = self.ref_start[cur as usize];
            let e = self.ref_end[cur as usize];
            for idx in s..e {
                if refs[idx as usize].val == v && (cur != k || refs[idx as usize].at_inst <= at_inst) {
                    r = r_meet(ty, r, refs[idx as usize].rng);
                }
            }
            if cur == 0 {
                break;
            }
            let p = idom[cur as usize];
            if p == cur {
                break;
            }
            cur = p;
            steps += 1;
        }
        return r;
    }

    // Read the refined range of `v` valid at instruction `at_inst` inside block `k`
    // (use `NONE` when querying at block terminator / outgoing edges).
    @always_inline
    const fn range_at(self: &Self, b: &Body, k: u32, at_inst: u32, v: Value, idom: []u32) Range {
        if v == VNONE {
            return r_bottom();
        }
        if (v & VFLAG) != 0 {
            return Range { known: true, u_ok: true, s_ok: true, ulo: 0, uhi: 1, slo: 0, shi: 1 };
        }
        let ty = b.type_of(v);
        if !is_narrow_int(ty) {
            return r_bottom();
        }
        let ix = self.vix(v);
        if !self.ranges[ix].known || self.refs.len() == 0 || self.ref_gen[ix] != self.cur_ref_gen {
            return self.ranges[ix];
        }
        return self.range_at_refs(ty, k, at_inst, v, idom, ix);
    }

    // Apply `cond == holds` (recursing into `O_AND` / `O_OR` / `O_XOR 1`) to refine values into `self.refs`.
    fn push_cond_refs(
        self: &mut Self,
        b: &Body,
        k: u32,
        at_inst: u32,
        cond: Value,
        holds: bool,
        depth: u32,
        idom: []u32,
    ) {
        if depth == 0 || cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
            return;
        }
        let t = b.insts[cond as usize];
        if t.op == O_AND && holds || t.op == O_OR && !holds {
            self.push_cond_refs(b, k, at_inst, t.a, holds, depth - 1, idom);
            self.push_cond_refs(b, k, at_inst, t.b, holds, depth - 1, idom);
            return;
        }
        if t.op == O_XOR && t.ty == T_I8 {
            if const_u64_of(b, t.b) == Some(1u64) {
                self.push_cond_refs(b, k, at_inst, t.a, !holds, depth - 1, idom);
                return;
            }
            if const_u64_of(b, t.a) == Some(1u64) {
                self.push_cond_refs(b, k, at_inst, t.b, !holds, depth - 1, idom);
                return;
            }
        }
        if t.op != O_ICMP || is_vec(b.type_of(t.a)) {
            return;
        }
        let ty = b.type_of(t.a);
        if !is_narrow_int(ty) {
            return;
        }
        let cc = ast::pick(holds, t.aux, invert_cond(t.aux));
        let ra = self.range_at(b, k, at_inst, t.a, idom);
        let rb_ = self.range_at(b, k, at_inst, t.b, idom);
        let na = refine_cmp(ty, cc, ra, rb_);
        if na != ra && !is_const_int(b, t.a) {
            self.refs.push(RefFact { at_inst: at_inst, val: t.a, rng: na });
            if (t.a & VFLAG) == 0 {
                self.ref_gen[self.vix(t.a)] = self.cur_ref_gen;
            }
        }
        let nb = refine_cmp(ty, swap_cond(cc), rb_, ra);
        if nb != rb_ && !is_const_int(b, t.b) {
            self.refs.push(RefFact { at_inst: at_inst, val: t.b, rng: nb });
            if (t.b & VFLAG) == 0 {
                self.ref_gen[self.vix(t.b)] = self.cur_ref_gen;
            }
        }
    }

    // Refine one value `v` along conditional edge `(pb -> ed)` (without mutating `self.refs`).
    const fn refine_on_edge(self: &Self, b: &Body, pb: u32, ed: u32, v: Value, r: Range, idom: []u32) Range {
        let pbk = b.blocks[pb as usize];
        if pbk.len == 0 || !r.known {
            return r;
        }
        let tm = b.insts[(pbk.start + pbk.len - 1) as usize];
        if tm.op != O_BR || tm.b == tm.c {
            return r;
        }
        let holds = ed == tm.b;
        return self.refine_val_by_cond(b, pb, NONE, tm.a, holds, v, r, COND_DEPTH, idom);
    }

    const fn refine_val_by_cond(
        self: &Self,
        b: &Body,
        k: u32,
        at_inst: u32,
        cond: Value,
        holds: bool,
        v: Value,
        mut r: Range,
        depth: u32,
        idom: []u32,
    ) Range {
        if depth == 0 || cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
            return r;
        }
        let t = b.insts[cond as usize];
        if t.op == O_AND && holds || t.op == O_OR && !holds {
            r = self.refine_val_by_cond(b, k, at_inst, t.a, holds, v, r, depth - 1, idom);
            r = self.refine_val_by_cond(b, k, at_inst, t.b, holds, v, r, depth - 1, idom);
            return r;
        }
        if t.op == O_XOR && t.ty == T_I8 {
            if const_u64_of(b, t.b) == Some(1u64) {
                return self.refine_val_by_cond(b, k, at_inst, t.a, !holds, v, r, depth - 1, idom);
            }
            if const_u64_of(b, t.a) == Some(1u64) {
                return self.refine_val_by_cond(b, k, at_inst, t.b, !holds, v, r, depth - 1, idom);
            }
        }
        if t.op != O_ICMP || is_vec(b.type_of(t.a)) {
            return r;
        }
        let ty = b.type_of(t.a);
        if !is_narrow_int(ty) {
            return r;
        }
        let cc = ast::pick(holds, t.aux, invert_cond(t.aux));
        if t.a == v {
            let other = self.range_at(b, k, at_inst, t.b, idom);
            return refine_cmp(ty, cc, r, other);
        }
        if t.b == v {
            let other = self.range_at(b, k, at_inst, t.a, idom);
            return refine_cmp(ty, swap_cond(cc), r, other);
        }
        return r;
    }

    // Evaluate transfer function of instruction `i` in block `k`.
    fn eval_inst(self: &Self, b: &Body, k: u32, i: u32, ctx: &NarrowCtx) Range {
        let t = b.insts[i as usize];
        if !is_narrow_int(t.ty) {
            return r_bottom();
        }
        if t.op == O_ICONST {
            return r_const_u64(t.ty, t.b as u64 << 32 | t.a as u64);
        }
        if t.op == O_ICMP {
            return Range { known: true, u_ok: true, s_ok: true, ulo: 0, uhi: 1, slo: 0, shi: 1 };
        }
        return self.eval_inst_slow(b, k, i, ctx);
    }

    @noinline
    fn eval_inst_slow(self: &Self, b: &Body, k: u32, i: u32, ctx: &NarrowCtx) Range {
        let idom = ctx.idom;
        let has_csum = ctx.has_csum;
        let csums = ctx.csums;
        let t = b.insts[i as usize];
        let ty = t.ty;
        let w = type_bits(ty, 8);
        if t.op == O_WCONST && ty == T_I128 && t.b == 2 {
            return r_const_i128(b.words[t.a as usize], b.words[t.a as usize + 1]);
        }
        if t.op == O_CLZ || t.op == O_CTZ || t.op == O_POPCNT {
            let sw = type_bits(b.type_of(t.a), 8) as u64;
            return r_tighten(ty, Range { known: true, u_ok: true, s_ok: true, ulo: 0, uhi: sw, slo: 0, shi: sw as i64 });
        }
        if t.op == O_LOAD {
            if (t.aux & MEM_BOOL) != 0 {
                return Range { known: true, u_ok: true, s_ok: true, ulo: 0, uhi: 1, slo: 0, shi: 1 };
            }
            let mut r = r_top(ty);
            if (t.aux & MEM_RANGE) != 0 && ty != T_I128 {
                let mut mr = r_top(ty);
                mr.ulo = 0;
                mr.uhi = (t.b as u64).min(mask_of(w));
                r = r_meet(ty, r, r_tighten(ty, mr));
            }
            if let Some(fr) = load_field_range(b, t) {
                r = r_meet(ty, r, fr);
            }
            if let Some(vr) = load_view_len_range(b, t) {
                r = r_meet(ty, r, vr);
            }
            return r;
        }
        if t.op == O_CALL {
            if t.a as usize < has_csum.len() && has_csum[t.a as usize] {
                let cs = csums[t.a as usize];
                if (cs.ret_flags & RET_BOOL) != 0 {
                    return r_tighten(ty, Range { known: true, u_ok: true, s_ok: true, ulo: 0, uhi: 1, slo: 0, shi: 1 });
                }
                if (cs.ret_flags & RET_RANGE) != 0 && ty != T_I128 {
                    let mut r = r_top(ty);
                    r.slo = cs.ret_lo.max(smin_of(w));
                    r.shi = cs.ret_hi.min(smax_of(w));
                    if r.slo <= r.shi {
                        return r_tighten(ty, r);
                    }
                }
            }
            return r_top(ty);
        }
        if t.op == O_ZEXT {
            let ra = self.range_at(b, k, i, t.a, idom);
            if !ra.known {
                return r_bottom();
            }
            if ra.u_ok {
                let mut out = r_top(ty);
                out.u_ok = true;
                out.ulo = ra.ulo;
                out.uhi = ra.uhi;
                return r_tighten(ty, out);
            }
            return r_top(ty);
        }
        if t.op == O_SEXT {
            let ra = self.range_at(b, k, i, t.a, idom);
            if !ra.known {
                return r_bottom();
            }
            if ra.s_ok {
                let mut out = r_top(ty);
                out.s_ok = true;
                out.slo = ra.slo;
                out.shi = ra.shi;
                return r_tighten(ty, out);
            }
            return r_top(ty);
        }
        if t.op == O_TRUNC {
            let ra = self.range_at(b, k, i, t.a, idom);
            if !ra.known {
                return r_bottom();
            }
            let um = umask(w);
            let mut out = r_top(ty);
            if ra.u_ok && ra.uhi <= um {
                out.u_ok = true;
                out.ulo = ra.ulo;
                out.uhi = ra.uhi;
            }
            if ra.s_ok && ra.slo >= smin_of(w) && ra.shi <= smax_of(w) {
                out.s_ok = true;
                out.slo = ra.slo;
                out.shi = ra.shi;
            }
            return r_tighten(ty, out);
        }
        if t.op == O_ADD || t.op == O_ADDO {
            return eval_add(ty, self.range_at(b, k, i, t.a, idom), self.range_at(b, k, i, t.b, idom));
        }
        if t.op == O_SUB || t.op == O_SUBO {
            return eval_sub(ty, self.range_at(b, k, i, t.a, idom), self.range_at(b, k, i, t.b, idom));
        }
        if t.op == O_MUL || t.op == O_MULO {
            return eval_mul(ty, self.range_at(b, k, i, t.a, idom), self.range_at(b, k, i, t.b, idom));
        }
        if t.op == O_NEG {
            let ra = self.range_at(b, k, i, t.a, idom);
            if !ra.known {
                return r_bottom();
            }
            let smn = if ty == T_I128 {
                i64::MIN
            } else {
                smin_of(w)
            };
            if ra.s_ok && ra.slo > smn {
                let mut out = r_top(ty);
                out.s_ok = true;
                out.slo = -ra.shi;
                out.shi = -ra.slo;
                return r_tighten(ty, out);
            }
            return r_top(ty);
        }
        if t.op == O_AND {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            let mut out = r_top(ty);
            if ra.u_ok && rb_.u_ok {
                out.u_ok = true;
                out.ulo = if ra.ulo == ra.uhi && rb_.ulo == rb_.uhi {
                    ra.ulo & rb_.ulo
                } else {
                    0
                };
                out.uhi = ra.uhi.min(rb_.uhi);
            } else if ra.u_ok {
                out.u_ok = true;
                out.ulo = 0;
                out.uhi = ra.uhi;
            } else if rb_.u_ok {
                out.u_ok = true;
                out.ulo = 0;
                out.uhi = rb_.uhi;
            }
            return r_tighten(ty, out);
        }
        if t.op == O_OR {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            let mut out = r_top(ty);
            if ra.u_ok && rb_.u_ok {
                let um = if ty == T_I128 {
                    ~0u64
                } else {
                    umask(w)
                };
                out.u_ok = true;
                out.ulo = ra.ulo.max(rb_.ulo);
                out.uhi = bit_cover(ra.uhi | rb_.uhi).min(um);
            }
            return r_tighten(ty, out);
        }
        if t.op == O_XOR {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            let mut out = r_top(ty);
            if ra.u_ok && rb_.u_ok {
                let um = if ty == T_I128 {
                    ~0u64
                } else {
                    umask(w)
                };
                out.u_ok = true;
                out.ulo = if ra.ulo == ra.uhi && rb_.ulo == rb_.uhi {
                    ra.ulo ^ rb_.ulo
                } else {
                    0
                };
                out.uhi = bit_cover(ra.uhi | rb_.uhi).min(um);
            }
            return r_tighten(ty, out);
        }
        if t.op == O_LSHR {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            let mut out = r_top(ty);
            if ra.u_ok && rb_.u_ok && rb_.uhi < 64 {
                out.u_ok = true;
                out.ulo = ra.ulo >> rb_.uhi;
                out.uhi = ra.uhi >> rb_.ulo;
            } else if ty == T_I128 && rb_.u_ok && rb_.ulo >= 64 && rb_.ulo < 128 {
                let rem = 128 - rb_.ulo;
                out.u_ok = true;
                out.ulo = 0;
                out.uhi = umask(rem as u32);
            }
            return r_tighten(ty, out);
        }
        if t.op == O_ASHR {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            let mut out = r_top(ty);
            if ra.s_ok && rb_.u_ok && rb_.uhi < 64 {
                let l0 = ra.slo >> rb_.ulo as i64;
                let l1 = ra.slo >> rb_.uhi as i64;
                let h0 = ra.shi >> rb_.ulo as i64;
                let h1 = ra.shi >> rb_.uhi as i64;
                out.s_ok = true;
                out.slo = l0.min(l1);
                out.shi = h0.max(h1);
            }
            return r_tighten(ty, out);
        }
        if t.op == O_SHL {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            let mut out = r_top(ty);
            if rb_.u_ok && rb_.uhi < 64 && rb_.uhi < w as u64 {
                let um = if ty == T_I128 {
                    ~0u64
                } else {
                    umask(w)
                };
                if ra.u_ok && ra.uhi <= um >> rb_.uhi {
                    out.u_ok = true;
                    out.ulo = ra.ulo << rb_.ulo;
                    out.uhi = ra.uhi << rb_.uhi;
                }
                let smn = if ty == T_I128 {
                    i64::MIN
                } else {
                    smin_of(w)
                };
                let smx = if ty == T_I128 {
                    i64::MAX
                } else {
                    smax_of(w)
                };
                if ra.s_ok && ra.slo >= smn >> rb_.uhi as i64 && ra.shi <= smx >> rb_.uhi as i64 {
                    let s0 = ra.slo << rb_.ulo as i64;
                    let s1 = ra.slo << rb_.uhi as i64;
                    let s2 = ra.shi << rb_.ulo as i64;
                    let s3 = ra.shi << rb_.uhi as i64;
                    out.s_ok = true;
                    out.slo = s0.min(s1).min(s2.min(s3));
                    out.shi = s0.max(s1).max(s2.max(s3));
                }
            }
            return r_tighten(ty, out);
        }
        if t.op == O_UDIV {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            if ra.u_ok && rb_.u_ok && rb_.ulo >= 1 {
                let mut out = r_top(ty);
                out.u_ok = true;
                out.ulo = ra.ulo / rb_.uhi;
                out.uhi = ra.uhi / rb_.ulo;
                return r_tighten(ty, out);
            }
            return r_top(ty);
        }
        if t.op == O_UREM {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            if rb_.u_ok && rb_.uhi >= 1 {
                let mut out = r_top(ty);
                out.u_ok = true;
                out.ulo = 0;
                out.uhi = if ra.u_ok {
                    ra.uhi.min(rb_.uhi - 1)
                } else {
                    rb_.uhi - 1
                };
                return r_tighten(ty, out);
            }
            return r_top(ty);
        }
        if t.op == O_SDIV {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            if ra.s_ok && rb_.s_ok && (rb_.slo >= 1 || rb_.shi <= -1 && !(ra.slo == i64::MIN && rb_.shi == -1)) {
                let d0 = ra.slo / rb_.slo;
                let d1 = ra.slo / rb_.shi;
                let d2 = ra.shi / rb_.slo;
                let d3 = ra.shi / rb_.shi;
                let mut out = r_top(ty);
                out.s_ok = true;
                out.slo = d0.min(d1).min(d2.min(d3));
                out.shi = d0.max(d1).max(d2.max(d3));
                return r_tighten(ty, out);
            }
            return r_top(ty);
        }
        if t.op == O_SREM {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !ra.known || !rb_.known {
                return r_bottom();
            }
            if rb_.s_ok && (rb_.slo >= 1 || rb_.shi <= -1 && rb_.slo > i64::MIN) {
                let bound = if rb_.slo >= 1 {
                    rb_.shi - 1
                } else {
                    -rb_.slo - 1
                };
                let mut out = r_top(ty);
                out.s_ok = true;
                out.slo = if ra.s_ok && ra.slo >= 0 {
                    0
                } else if ra.s_ok {
                    ra.slo.max(-bound)
                } else {
                    -bound
                };
                out.shi = if ra.s_ok {
                    ra.shi.min(bound)
                } else {
                    bound
                };
                return r_tighten(ty, out);
            }
            return r_top(ty);
        }
        if t.op == O_SELECT {
            let mut rb_ = self.range_at(b, k, i, t.b, idom);
            let mut rc = self.range_at(b, k, i, t.c, idom);
            // Refine each arm under the select condition (`select(x <u k, x, k)` -> `min(x, k)`).
            rb_ = self.refine_val_by_cond(b, k, i, t.a, true, t.b, rb_, COND_DEPTH, idom);
            rc = self.refine_val_by_cond(b, k, i, t.a, false, t.c, rc, COND_DEPTH, idom);
            return r_join(ty, rb_, rc);
        }
        return r_top(ty);
    }

    // Whether value `v` is `p + k` or `p - k` (returning `(ok, signed_step, strict)`), where `strict`
    // is true only when every control path through `v` strictly steps by `signed_step != 0`.
    const fn step_delta(b: &Body, v: Value, p: Value) (bool, i64, bool) {
        if v == p {
            return (true, 0, false);
        }
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (false, 0, false);
        }
        let t = b.insts[v as usize];
        if t.op == O_ADD || t.op == O_ADDO {
            if t.a == p {
                if let Some(c) = const_u64_of(b, t.b) {
                    if c > 0 && c <= i64::MAX as u64 {
                        return (true, c as i64, true);
                    }
                }
            } else if t.b == p {
                if let Some(c) = const_u64_of(b, t.a) {
                    if c > 0 && c <= i64::MAX as u64 {
                        return (true, c as i64, true);
                    }
                }
            }
        } else if (t.op == O_SUB || t.op == O_SUBO) && t.a == p {
            if let Some(c) = const_u64_of(b, t.b) {
                if c > 0 && c <= i64::MAX as u64 {
                    return (true, -(c as i64), true);
                }
            }
        } else if t.op == O_SELECT {
            let (okb, sb, stb) = Narrow::step_delta(b, t.b, p);
            let (okc, sc, stc) = Narrow::step_delta(b, t.c, p);
            if okb && okc && (sb == 0 || sc == 0 || sb == sc) {
                let s = ast::pick(sb != 0, sb, sc);
                return (true, s, stb && stc && sb == sc && s != 0);
            }
        }
        return (false, 0, false);
    }

    // Check whether `v` is `p + delta` (or `select(c, p, p + delta)`), returning `(ok, delta_range)`.
    // Requires `delta` not to depend on `p` inside loop `h` (bounded recursive cone check).
    fn acc_step_range(self: &Self, b: &Body, h: u32, k: u32, v: Value, p: Value, ty: u8, idom: []u32, depth: u32) (
        bool,
        Range
    ) {
        if depth == 0 {
            return (false, r_bottom());
        }
        if v == p {
            return (true, r_const_u64(ty, 0));
        }
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (false, r_bottom());
        }
        let t = b.insts[v as usize];
        if t.op == O_SELECT {
            let (ob, rb_) = self.acc_step_range(b, h, k, t.b, p, ty, idom, depth - 1);
            let (oc, rc) = self.acc_step_range(b, h, k, t.c, p, ty, idom, depth - 1);
            if ob && oc {
                return (true, r_join(ty, rb_, rc));
            }
            return (false, r_bottom());
        }
        if t.op == O_ADD || t.op == O_ADDO {
            let other = if t.a == p {
                t.b
            } else if t.b == p {
                t.a
            } else {
                VNONE
            };
            if other != VNONE && !self.uses_param(b, other, p, 8) {
                let ro = self.range_at(b, k, NONE, other, idom);
                if ro.known {
                    return (true, ro);
                }
            }
        } else if (t.op == O_SUB || t.op == O_SUBO) && t.a == p && !self.uses_param(b, t.b, p, 8) {
            let ro = self.range_at(b, k, NONE, t.b, idom);
            if ro.known && ro.s_ok && ro.slo > i64::MIN {
                let mut neg = r_top(ty);
                neg.s_ok = true;
                neg.slo = -ro.shi;
                neg.shi = -ro.slo;
                return (true, r_tighten(ty, neg));
            }
        }
        return (false, r_bottom());
    }

    const fn uses_param(self: &Self, b: &Body, v: Value, p: Value, depth: u32) bool {
        if v == p {
            return true;
        }
        if depth == 0 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        let f = op_form(t.op);
        if lv::operand_a(f) && self.uses_param(b, t.a, p, depth - 1) {
            return true;
        }
        if lv::operand_b(f) && self.uses_param(b, t.b, p, depth - 1) {
            return true;
        }
        if lv::operand_c(f) && self.uses_param(b, t.c, p, depth - 1) {
            return true;
        }
        return false;
    }

    // Try to bound a loop-header parameter `p` (slot `q` of header `h`) and record `trip_max[h]`.
    fn bound_loop_header(self: &mut Self, b: &Body, h: u32, ctx: &NarrowCtx) {
        let pred_at = ctx.pred_at;
        let preds = ctx.preds;
        let inner = ctx.inner;
        let lparent = ctx.lparent;
        let idom = ctx.idom;
        let hb = b.blocks[h as usize];
        if hb.param_len == 0 || hb.len == 0 {
            return;
        }
        self.trip_max[h as usize] = 0;
        let th = b.insts[(hb.start + hb.len - 1) as usize];
        let mut h_in_holds = false;
        let mut h_has_guard = false;
        if th.op == O_BR && b.edge_target(th.b) != b.edge_target(th.c) {
            let tin = Narrow::in_loop(h, b.edge_target(th.b), inner, lparent);
            let fin = Narrow::in_loop(h, b.edge_target(th.c), inner, lparent);
            if tin != fin {
                h_has_guard = true;
                h_in_holds = tin;
            }
        }

        // Pass 1: find monotonic IVs and deduce `trip_max[h]`.
        for q in 0..hb.param_len as u32 {
            let p = VPARAM | hb.param_start + q;
            let ty = b.params[(hb.param_start + q) as usize];
            if !is_narrow_int(ty) {
                continue;
            }
            let mut init = r_bottom();
            let mut has_entry = false;
            let mut has_back = false;
            let mut step_ok = true;
            let mut all_strict = true;
            let mut step_val: i64 = 0;
            let mut back_guarded_hi: Option<Range> = None;
            let mut all_back_guarded = true;

            let ps = pred_at[h as usize];
            let pe = pred_at[h as usize + 1];
            for pi in ps..pe {
                let pb = preds[pi as usize];
                if pi > ps && preds[pi as usize - 1] == pb {
                    continue;
                }
                let pbk = b.blocks[pb as usize];
                if pbk.len == 0 {
                    continue;
                }
                let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
                let ne = edge_count(pt);
                let is_back = Narrow::in_loop(h, pb, inner, lparent);
                for ei in 0..ne {
                    let ed = edge_of(b, pt, ei);
                    if b.edge_target(ed) != h {
                        continue;
                    }
                    let arg = b.edge_arg(ed, q);
                    let mut ar = self.range_at(b, pb, NONE, arg, idom);
                    ar = self.refine_on_edge(b, pb, ed, arg, ar, idom);
                    if !is_back {
                        init = r_join(ty, init, ar);
                        has_entry = true;
                    } else {
                        has_back = true;
                        let (sok, st, strict) = Narrow::step_delta(b, arg, p);
                        if !sok {
                            step_ok = false;
                            all_strict = false;
                        } else {
                            if !strict {
                                all_strict = false;
                            }
                            if st != 0 {
                                if step_val == 0 {
                                    step_val = st;
                                } else if step_val != st {
                                    step_ok = false;
                                    all_strict = false;
                                }
                            }
                        }
                        // Check if back-edge itself guards `arg` (rotated loop: `if i' < N goto h`).
                        let mut br = r_top(ty);
                        br = self.refine_on_edge(b, pb, ed, arg, br, idom);
                        if br != r_top(ty) {
                            back_guarded_hi = (switch back_guarded_hi {
                                Some(prev) => Some(r_join(ty, prev, br)),
                                None => Some(br),
                            });
                        } else {
                            all_back_guarded = false;
                        }
                    }
                }
            }
            if !has_entry || !has_back || !init.known || !step_ok || step_val == 0 {
                continue;
            }
            let um = if ty == T_I128 {
                ~0u64
            } else {
                umask(type_bits(ty, 8))
            };
            let smx = if ty == T_I128 {
                i64::MAX
            } else {
                smax_of(type_bits(ty, 8))
            };
            let smn = if ty == T_I128 {
                i64::MIN
            } else {
                smin_of(type_bits(ty, 8))
            };

            // Case A: header-guarded upward IV (`p <u lim`, `p <=u lim`, `p <s lim`, `p <=s lim`, `p != lim`).
            if step_val > 0 && h_has_guard {
                let k = step_val as u64;
                let guard_r = self.refine_val_by_cond(b, h, NONE, th.a, h_in_holds, p, r_top(ty), COND_DEPTH, idom);
                // Unsigned upward bound: `guard_r.uhi` holds when entering body, so after `+ k` at latch
                // `p` at header can reach at most `max(init.uhi, guard_r.uhi + k)`.
                if init.u_ok && guard_r.u_ok && k <= um && guard_r.uhi <= um - k {
                    let max_p = init.uhi.max(guard_r.uhi + k);
                    let mut bounded = r_top(ty);
                    bounded.u_ok = true;
                    bounded.ulo = init.ulo;
                    bounded.uhi = max_p;
                    bounded = r_tighten(ty, bounded);
                    self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], bounded);
                    if all_strict && max_p >= init.ulo {
                        let span = max_p - init.ulo;
                        let trips = span / k;
                        if trips <= MAX_TRIP_BOUND && (self.trip_max[h as usize] == 0 || trips < self.trip_max[h as usize]) {
                            self.trip_max[h as usize] = trips;
                        }
                    }
                }
                // Signed upward bound: `p` stays in `[init.slo, max(init.shi, guard_r.shi + k)]`.
                if init.s_ok && guard_r.s_ok && step_val <= smx && guard_r.shi <= smx - step_val {
                    let max_s = init.shi.max(guard_r.shi + step_val);
                    let mut bounded = r_top(ty);
                    bounded.s_ok = true;
                    bounded.slo = init.slo;
                    bounded.shi = max_s;
                    bounded = r_tighten(ty, bounded);
                    self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], bounded);
                    let span = max_s as i128 - init.slo;
                    if all_strict && span >= 0 {
                        let trips = span as u128 / k;
                        if trips <= MAX_TRIP_BOUND {
                            let t64 = trips as u64;
                            if self.trip_max[h as usize] == 0 || t64 < self.trip_max[h as usize] {
                                self.trip_max[h as usize] = t64;
                            }
                        }
                    }
                }
                // `p != lim` with step `+1` and `init.uhi <= lim.ulo`: `p` stays in `[init.ulo, lim.uhi]`.
                if k == 1 && init.u_ok && (th.a & (VPARAM | VFLAG)) == 0 && th.a != VNONE {
                    let ci = b.insts[th.a as usize];
                    let is_ne = ci.op == O_ICMP && (h_in_holds && ci.aux == C_NE || !h_in_holds && ci.aux == C_EQ);
                    if is_ne && (ci.a == p || ci.b == p) {
                        let lim = ast::pick(ci.a == p, ci.b, ci.a);
                        let lr = self.range_at(b, h, NONE, lim, idom);
                        if lr.known && lr.u_ok && init.uhi <= lr.ulo && lr.uhi <= um {
                            let mut bounded = r_top(ty);
                            bounded.u_ok = true;
                            bounded.ulo = init.ulo;
                            bounded.uhi = lr.uhi;
                            bounded = r_tighten(ty, bounded);
                            self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], bounded);
                            let trips = lr.uhi - init.ulo;
                            if all_strict && trips <= MAX_TRIP_BOUND && (self.trip_max[h as usize] == 0 || trips < self.trip_max[h as usize]) {
                                self.trip_max[h as usize] = trips;
                            }
                        }
                    }
                }
            }

            // Case B: latch-guarded rotated loop (`if p' < N goto h`): `p` stays in `init U back_guarded_hi`.
            if all_back_guarded {
                if let Some(bg) = back_guarded_hi {
                    let mut comb = r_join(ty, init, bg);
                    if step_val > 0 && init.u_ok && bg.u_ok && bg.uhi <= um {
                        let k = step_val as u64;
                        let no_wrap = k <= um && init.uhi <= um - k && bg.uhi <= um - k;
                        if no_wrap {
                            comb.u_ok = true;
                            comb.ulo = init.ulo;
                            comb.uhi = init.uhi.max(bg.uhi);
                            comb = r_tighten(ty, comb);
                        }
                        self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], comb);
                        if no_wrap && all_strict && comb.uhi >= init.ulo {
                            let d = (comb.uhi - init.ulo) / k;
                            if d < MAX_TRIP_BOUND {
                                let trips = d + 1;
                                if self.trip_max[h as usize] == 0 || trips < self.trip_max[h as usize] {
                                    self.trip_max[h as usize] = trips;
                                }
                            }
                        }
                    } else if step_val > 0 && init.s_ok && bg.s_ok && bg.shi <= smx {
                        let no_wrap = step_val <= smx && init.shi <= smx - step_val && bg.shi <= smx - step_val;
                        if no_wrap {
                            comb.s_ok = true;
                            comb.slo = init.slo;
                            comb.shi = init.shi.max(bg.shi);
                            comb = r_tighten(ty, comb);
                        }
                        self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], comb);
                    }
                }
            }

            // Case C: header-guarded downward IV (`p >u lo`, `p != 0`, stepping by `-k`).
            if step_val < 0 && h_has_guard {
                let k = (-step_val) as u64;
                let guard_r = self.refine_val_by_cond(b, h, NONE, th.a, h_in_holds, p, r_top(ty), COND_DEPTH, idom);
                if init.u_ok && guard_r.u_ok && guard_r.ulo >= k {
                    let mut bounded = r_top(ty);
                    bounded.u_ok = true;
                    bounded.ulo = init.ulo.min(guard_r.ulo - k);
                    bounded.uhi = init.uhi;
                    bounded = r_tighten(ty, bounded);
                    self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], bounded);
                    let trips = (init.uhi - bounded.ulo) / k;
                    if all_strict && trips <= MAX_TRIP_BOUND && (self.trip_max[h as usize] == 0 || trips < self.trip_max[h as usize]) {
                        self.trip_max[h as usize] = trips;
                    }
                } else if init.s_ok && guard_r.s_ok && -step_val <= smx && guard_r.slo >= smn + -step_val {
                    let mut bounded = r_top(ty);
                    bounded.s_ok = true;
                    bounded.slo = init.slo.min(guard_r.slo + step_val);
                    bounded.shi = init.shi;
                    bounded = r_tighten(ty, bounded);
                    self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], bounded);
                }
            }
        }

        // Pass 2: if loop `h` has a proved `trip_max[h]`, bound monotonic accumulators (`acc += delta`).
        let trips = self.trip_max[h as usize];
        if trips == 0 {
            return;
        }
        for q in 0..hb.param_len as u32 {
            let p = VPARAM | hb.param_start + q;
            let ty = b.params[(hb.param_start + q) as usize];
            if !is_narrow_int(ty) {
                continue;
            }
            let mut init = r_bottom();
            let mut delta = r_bottom();
            let mut has_entry = false;
            let mut has_back = false;
            let mut ok = true;

            let ps = pred_at[h as usize];
            let pe = pred_at[h as usize + 1];
            for pi in ps..pe {
                let pb = preds[pi as usize];
                if pi > ps && preds[pi as usize - 1] == pb {
                    continue;
                }
                let pbk = b.blocks[pb as usize];
                if pbk.len == 0 {
                    continue;
                }
                let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
                let ne = edge_count(pt);
                let is_back = Narrow::in_loop(h, pb, inner, lparent);
                for ei in 0..ne {
                    let ed = edge_of(b, pt, ei);
                    if b.edge_target(ed) != h {
                        continue;
                    }
                    let arg = b.edge_arg(ed, q);
                    if !is_back {
                        let mut ar = self.range_at(b, pb, NONE, arg, idom);
                        ar = self.refine_on_edge(b, pb, ed, arg, ar, idom);
                        init = r_join(ty, init, ar);
                        has_entry = true;
                    } else {
                        has_back = true;
                        let (dok, dr) = self.acc_step_range(b, h, pb, arg, p, ty, idom, 4);
                        if !dok {
                            ok = false;
                        } else {
                            delta = r_join(ty, delta, dr);
                        }
                    }
                }
            }
            if !ok || !has_entry || !has_back || !init.known || !delta.known {
                continue;
            }
            let um = if ty == T_I128 {
                ~0u64
            } else {
                umask(type_bits(ty, 8))
            };
            let smx = if ty == T_I128 {
                i64::MAX
            } else {
                smax_of(type_bits(ty, 8))
            };
            let smn = if ty == T_I128 {
                i64::MIN
            } else {
                smin_of(type_bits(ty, 8))
            };
            // Unsigned non-decreasing accumulator: `acc in [init.ulo, init.uhi + trips * delta.uhi]`.
            if init.u_ok && delta.u_ok {
                let (ovm, span) = mul_u64_ov(trips, delta.uhi);
                if !ovm {
                    let (ova, hi) = add_u64_ov(init.uhi, span);
                    if !ova && hi <= um {
                        let mut bounded = r_top(ty);
                        bounded.u_ok = true;
                        bounded.ulo = init.ulo;
                        bounded.uhi = hi;
                        bounded = r_tighten(ty, bounded);
                        self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], bounded);
                    }
                }
            }
            // Signed accumulator: `acc in [init.slo + trips * min(0, delta.slo), init.shi + trips * max(0, delta.shi)]`.
            if init.s_ok && delta.s_ok {
                let dlo = delta.slo.min(0);
                let dhi = delta.shi.max(0);
                let (o1, lo_add) = mul_i64_ov(trips as i64, dlo);
                let (o2, hi_add) = mul_i64_ov(trips as i64, dhi);
                if !o1 && !o2 {
                    let (o3, slo) = add_i64_ov(init.slo, lo_add);
                    let (o4, shi) = add_i64_ov(init.shi, hi_add);
                    if !o3 && !o4 && slo >= smn && shi <= smx {
                        let mut bounded = r_top(ty);
                        bounded.s_ok = true;
                        bounded.slo = slo;
                        bounded.shi = shi;
                        bounded = r_tighten(ty, bounded);
                        self.ranges[self.vix(p)] = r_meet(ty, self.ranges[self.vix(p)], bounded);
                    }
                }
            }
        }
    }

    // Forward whole-body interval analysis. Returns `true` when the fixed point converged.
    @noinline
    fn analyze(self: &mut Self, b: &Body, ctx: &NarrowCtx) bool {
        let ni = b.insts.len();
        let npar = b.params.len();
        let nb = b.blocks.len();
        self.ni = ni;
        self.npar = npar;
        fill(&mut self.ranges, ni + npar, r_bottom());
        fill(&mut self.def_blk, ni + npar, NONE);
        fill(&mut self.trip_max, nb, 0u64);
        if self.ref_gen.len() < ni + npar {
            self.ref_gen.resize_default(ni + npar);
        }

        for k in 0..nb {
            let bk = b.blocks[k];
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                self.def_blk[ni + q as usize] = k as u32;
            }
            for i in bk.start..bk.start + bk.len {
                self.def_blk[i as usize] = k as u32;
            }
        }

        // Seed entry parameters (`top`, then tighten from `b.ranges`).
        if nb > 0 {
            let e0 = b.blocks[0];
            for q in 0..e0.param_len as u32 {
                let p = e0.param_start + q;
                let ty = b.params[p as usize];
                if is_narrow_int(ty) {
                    self.ranges[ni + p as usize] = r_top(ty);
                }
            }
            let mut r_idx: usize = 0;
            while r_idx + 2 < b.ranges.len() {
                let head = b.ranges[r_idx];
                let k = head >> 1;
                if k != RET_RANGE_PARAM && k < e0.param_len as u64 {
                    let p = e0.param_start + k as u32;
                    let ty = b.params[p as usize];
                    if is_narrow_int(ty) {
                        let sg = (head & 1) != 0;
                        let lo = b.ranges[r_idx + 1];
                        let hi = b.ranges[r_idx + 2];
                        let mut rng = r_top(ty);
                        if sg {
                            rng.s_ok = true;
                            rng.slo = lo as i64;
                            rng.shi = hi as i64;
                        } else {
                            rng.u_ok = true;
                            rng.ulo = lo;
                            rng.uhi = hi;
                        }
                        self.ranges[ni + p as usize] = r_meet(ty, self.ranges[ni + p as usize], r_tighten(ty, rng));
                    }
                }
                r_idx += 3;
            }
        }

        // Fixed-point RPO sweeps.
        let mut converged = false;
        for iter in 0..FIXPOINT_ITERS {
            let mut changed = false;
            fill(&mut self.ref_start, nb, 0u32);
            fill(&mut self.ref_end, nb, 0u32);
            self.refs.truncate(0);
            self.cur_ref_gen = self.cur_ref_gen.wrapping_add(1);
            if self.cur_ref_gen == 0 {
                fill(&mut self.ref_gen, self.ref_gen.len(), 0u32);
                self.cur_ref_gen = 1;
            }
            // Build per-block refinements and update block params + instructions in RPO.
            for oi in 0..ctx.order.len() {
                let k = ctx.order[oi];
                let bk = b.blocks[k as usize];
                let rstart = self.refs.len() as u32;
                self.ref_start[k as usize] = rstart;
                self.ref_end[k as usize] = rstart;

                // If `k` has exactly one predecessor block and one incoming edge from a conditional `O_BR`,
                // record the branch condition as dominating `k`.
                let ps = ctx.pred_at[k as usize];
                let pe = ctx.pred_at[k as usize + 1];
                if k != 0 && pe > ps {
                    let mut uniq_pb = NONE;
                    let mut uniq_ed = NONE;
                    let mut multi = false;
                    for pi in ps..pe {
                        let pb = ctx.preds[pi as usize];
                        if pi > ps && ctx.preds[pi as usize - 1] == pb {
                            continue;
                        }
                        let pbk = b.blocks[pb as usize];
                        if pbk.len == 0 {
                            continue;
                        }
                        let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
                        let ne = edge_count(pt);
                        for ei in 0..ne {
                            let ed = edge_of(b, pt, ei);
                            if b.edge_target(ed) == k {
                                if uniq_pb == NONE {
                                    uniq_pb = pb;
                                    uniq_ed = ed;
                                } else {
                                    multi = true;
                                }
                            }
                        }
                    }
                    if !multi && uniq_pb != NONE {
                        let pbk = b.blocks[uniq_pb as usize];
                        let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
                        if pt.op == O_BR && pt.b != pt.c {
                            let before_n = self.refs.len();
                            self.push_cond_refs(b, uniq_pb, NONE, pt.a, uniq_ed == pt.b, COND_DEPTH, ctx.idom);
                            for idx in before_n..self.refs.len() {
                                self.refs.index_mut(idx).at_inst = 0;
                            }
                            self.ref_end[k as usize] = self.refs.len() as u32;
                        }
                    }
                }

                // Join incoming edge arguments for non-entry block parameters.
                if k != 0 && bk.param_len != 0 {
                    let is_hdr = ctx.inner[k as usize] == k;
                    let bound_hdr = is_hdr && iter >= 1;
                    if bound_hdr {
                        self.hdr_old.truncate(0);
                        for q in 0..bk.param_len as u32 {
                            self.hdr_old.push(self.ranges[ni + (bk.param_start + q) as usize]);
                        }
                    }
                    for q in 0..bk.param_len as u32 {
                        let p = bk.param_start + q;
                        let ty = b.params[p as usize];
                        if !is_narrow_int(ty) {
                            continue;
                        }
                        let mut joined = r_bottom();
                        for pi in ps..pe {
                            let pb = ctx.preds[pi as usize];
                            if pi > ps && ctx.preds[pi as usize - 1] == pb {
                                continue;
                            }
                            let pbk = b.blocks[pb as usize];
                            if pbk.len == 0 {
                                continue;
                            }
                            let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
                            let ne = edge_count(pt);
                            for ei in 0..ne {
                                let ed = edge_of(b, pt, ei);
                                if b.edge_target(ed) != k {
                                    continue;
                                }
                                let arg = b.edge_arg(ed, q);
                                let mut ar = self.range_at(b, pb, NONE, arg, ctx.idom);
                                ar = self.refine_on_edge(b, pb, ed, arg, ar, ctx.idom);
                                joined = r_join(ty, joined, ar);
                            }
                        }
                        let old = self.ranges[ni + p as usize];
                        let nxt = if is_hdr && iter >= WIDEN_AFTER && old.known && joined != old {
                            r_top(ty)
                        } else {
                            r_join(ty, old, joined)
                        };
                        if nxt != old {
                            self.ranges[ni + p as usize] = nxt;
                            if !bound_hdr {
                                changed = true;
                            }
                        }
                    }
                    // Apply loop-header IV & counted accumulator bounds on headers (once every block ran).
                    if bound_hdr {
                        self.bound_loop_header(b, k, ctx);
                        for q in 0..bk.param_len as u32 {
                            if self.ranges[ni + (bk.param_start + q) as usize] != self.hdr_old[q as usize] {
                                changed = true;
                            }
                        }
                    }
                }

                // Sweep instructions in block `k`.
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_ASSUME && t.aux == AK_COND {
                        self.push_cond_refs(b, k, i, t.a, true, COND_DEPTH, ctx.idom);
                        self.ref_end[k as usize] = self.refs.len() as u32;
                        continue;
                    }
                    if is_narrow_int(t.ty) {
                        if iter > 0 && (t.op == O_ICONST || t.op == O_ICMP) {
                            continue;
                        }
                        let nxt = self.eval_inst(b, k, i, ctx);
                        if nxt != self.ranges[i as usize] {
                            self.ranges[i as usize] = nxt;
                            changed = true;
                        }
                    }
                }
                self.ref_end[k as usize] = self.refs.len() as u32;
            }
            if !changed {
                converged = true;
                break;
            }
        }
        return converged;
    }

    // Mark `O_SECRET`-tainted SSA values (stopped at `O_PUBLIC`) so constant-time values are never narrowed.
    @noinline
    fn mark_secrets(self: &mut Self, b: &Body, order: []u32) {
        let ni = self.ni;
        let npar = self.npar;
        let mut any = false;
        for i in 0..ni {
            if b.insts[i].op == O_SECRET {
                any = true;
                break;
            }
        }
        if !any {
            self.secret.truncate(0);
            return;
        }
        fill(&mut self.secret, ni + npar, false);
        for i in 0..ni {
            if b.insts[i].op == O_SECRET {
                self.secret[i] = true;
            }
        }
        for _ in 0..4 {
            let mut ch = false;
            for oi in 0..order.len() {
                let k = order[oi];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_PUBLIC {
                        continue;
                    }
                    let f = op_form(t.op);
                    let mut sec = self.secret[i as usize];
                    if !sec && lv::operand_a(f) && t.a != VNONE && self.secret[self.vix(t.a)] {
                        sec = true;
                    }
                    if !sec && lv::operand_b(f) && t.b != VNONE && self.secret[self.vix(t.b)] {
                        sec = true;
                    }
                    if !sec && lv::operand_c(f) && t.c != VNONE && self.secret[self.vix(t.c)] {
                        sec = true;
                    }
                    if sec && !self.secret[i as usize] {
                        self.secret[i as usize] = true;
                        ch = true;
                    }
                    // Propagate across edges into block parameters.
                    let ne = edge_count(t);
                    for ei in 0..ne {
                        let ed = edge_of(b, t, ei);
                        let tk = b.edge_target(ed);
                        let tbk = b.blocks[tk as usize];
                        let na = b.edge_nargs(ed);
                        for q in 0..na {
                            let arg = b.edge_arg(ed, q);
                            if arg != VNONE && self.secret[self.vix(arg)] {
                                let px = ni + (tbk.param_start + q) as usize;
                                if !self.secret[px] {
                                    self.secret[px] = true;
                                    ch = true;
                                }
                            }
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
    }

    // Identify blocks inside innermost loops suitable for SIMD vectorization.
    @noinline
    fn mark_vec_loops(self: &mut Self, b: &Body, order: []u32, inner: []u32, lparent: []u32) {
        let nb = b.blocks.len();
        fill(&mut self.vec_loop, nb, false);
        let mut has_hdr = false;
        for k in 0..nb {
            if inner[k] == k as u32 {
                has_hdr = true;
                break;
            }
        }
        if !has_hdr {
            return;
        }
        // A header `h` is an innermost loop if no other header has `lparent[x] == h`.
        fill(&mut self.inner_hdr, nb, false);
        for k in 0..nb {
            if inner[k] == k as u32 {
                self.inner_hdr[k] = true;
            }
        }
        for k in 0..nb {
            if inner[k] == k as u32 && lparent[k] != NONE {
                self.inner_hdr[lparent[k] as usize] = false;
            }
        }
        // Reject loops containing calls, atomics, inline asm, or syscalls.
        for oi in 0..order.len() {
            let k = order[oi];
            let h = inner[k as usize];
            if h == NONE || !self.inner_hdr[h as usize] {
                continue;
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let op = b.insts[i as usize].op;
                if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS || op >= O_ALOAD && op <= O_FENCE {
                    self.inner_hdr[h as usize] = false;
                    break;
                }
            }
        }
        for k in 0..nb {
            let h = inner[k];
            if h != NONE && self.inner_hdr[h as usize] {
                self.vec_loop[k] = true;
            }
        }
    }

    // Analyze private stack slots for uniform-stride integer element narrowing.
    @noinline
    fn analyze_slots(self: &mut Self, b: &Body, order: []u32, idom: []u32) bool {
        self.slot_of.truncate(0);
        self.slots.truncate(0);
        let ns = b.slots.len();
        if ns == 0 || ns > MAX_SLOTS {
            return false;
        }
        fill(&mut self.slot_of, self.ni, 0u32);
        for s in 0..ns {
            let sl = b.slots[s];
            self.slots.push(
                SlotInfo {
                    ok: sl.owned_mask == 0 && sl.size >= 4,
                    has_store: false,
                    orig_ty: T_NONE,
                    new_ty: T_NONE,
                    mode: MODE_NONE,
                    range: r_bottom(),
                },
            );
        }
        // Tag every `O_SLOTADDR` and derived `O_PTRADD` in RPO.
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SLOTADDR && t.a as usize < ns {
                    self.slot_of[i as usize] = t.a + 1;
                } else if t.op == O_PTRADD && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                    let s1 = self.slot_of[t.a as usize];
                    if s1 != 0 {
                        self.slot_of[i as usize] = s1;
                    }
                }
            }
        }
        // Inspect every instruction that touches any slot-derived pointer.
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let f = op_form(t.op);
                if t.op == O_PTRADD {
                    continue;
                }
                if t.op == O_LOAD && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                    let s1 = self.slot_of[t.a as usize];
                    if s1 != 0 {
                        let s = (s1 - 1) as usize;
                        if (t.aux & (MEM_VOLATILE | MEM_BLOCK | MEM_BOOL)) != 0 || !is_narrow_int(t.ty) || t.ty == T_I8 {
                            self.slots.index_mut(s).ok = false;
                        } else if self.slots[s].orig_ty == T_NONE {
                            self.slots.index_mut(s).orig_ty = t.ty;
                        } else if self.slots[s].orig_ty != t.ty {
                            self.slots.index_mut(s).ok = false;
                        }
                        continue;
                    }
                }
                if t.op == O_STORE && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                    let s1 = self.slot_of[t.a as usize];
                    if s1 != 0 {
                        let s = (s1 - 1) as usize;
                        // Storing the pointer itself as value escapes it.
                        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.slot_of[t.b as usize] != 0 {
                            self.slots.index_mut((self.slot_of[t.b as usize] - 1) as usize).ok = false;
                        }
                        let vt = b.type_of(t.b);
                        if (t.aux & (MEM_VOLATILE | MEM_BLOCK | MEM_BOOL)) != 0 || !is_narrow_int(vt) || vt == T_I8 || t.b == VNONE || self.is_secret(
                            self.vix(t.b),
                        ) {
                            self.slots.index_mut(s).ok = false;
                        } else if self.slots[s].orig_ty == T_NONE || self.slots[s].orig_ty == vt {
                            let vr = self.range_at(b, k, i, t.b, idom);
                            let si = self.slots.index_mut(s);
                            si.orig_ty = vt;
                            si.has_store = true;
                            if !vr.known {
                                si.ok = false;
                            } else {
                                si.range = r_join(vt, si.range, vr);
                            }
                        } else {
                            self.slots.index_mut(s).ok = false;
                        }
                        continue;
                    }
                }
                if t.op == O_MEMSET && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.slot_of[t.a as usize] != 0 {
                    let s = (self.slot_of[t.a as usize] - 1) as usize;
                    let sl = b.slots[s];
                    let base_ok = b.insts[t.a as usize].op == O_SLOTADDR;
                    let val_ok = const_u64_of(b, t.b) == Some(0u64);
                    let len_ok = const_u64_of(b, t.c) == Some(sl.size);
                    if !base_ok || !val_ok || !len_ok {
                        self.slots.index_mut(s).ok = false;
                    }
                    continue;
                }
                // Any other use of a slot-derived pointer escapes that slot.
                if lv::operand_a(f) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.slot_of[t.a as usize] != 0 {
                    self.slots.index_mut((self.slot_of[t.a as usize] - 1) as usize).ok = false;
                }
                if lv::operand_b(f) && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.slot_of[t.b as usize] != 0 {
                    self.slots.index_mut((self.slot_of[t.b as usize] - 1) as usize).ok = false;
                }
                if lv::operand_c(f) && (t.c & (VPARAM | VFLAG)) == 0 && t.c != VNONE && self.slot_of[t.c as usize] != 0 {
                    self.slots.index_mut((self.slot_of[t.c as usize] - 1) as usize).ok = false;
                }
                if f == F_CALL || f == F_CALLIND {
                    for q in 0..t.aux as u32 {
                        let a = b.pool[(t.c + q) as usize];
                        if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && self.slot_of[a as usize] != 0 {
                            self.slots.index_mut((self.slot_of[a as usize] - 1) as usize).ok = false;
                        }
                    }
                } else if f == F_VOP || f == F_ASM {
                    for q in 0..t.b {
                        let a = b.pool[(t.a + q) as usize];
                        if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && self.slot_of[a as usize] != 0 {
                            self.slots.index_mut((self.slot_of[a as usize] - 1) as usize).ok = false;
                        }
                    }
                }
                let ne = edge_count(t);
                for ei in 0..ne {
                    let ed = edge_of(b, t, ei);
                    for q in 0..b.edge_nargs(ed) {
                        let a = b.edge_arg(ed, q);
                        if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && self.slot_of[a as usize] != 0 {
                            self.slots.index_mut((self.slot_of[a as usize] - 1) as usize).ok = false;
                        }
                    }
                }
            }
        }
        // Verify stride/offset alignment on every derived `O_PTRADD`, `O_LOAD`, `O_STORE`.
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD && self.slot_of[i as usize] != 0 {
                    let s = (self.slot_of[i as usize] - 1) as usize;
                    if !self.slots[s].ok || self.slots[s].orig_ty == T_NONE {
                        continue;
                    }
                    let eb = type_bytes(self.slots[s].orig_ty, 8) as i32;
                    let off = t.c as i32;
                    let sc = (t.aux & PTR_SCALE) as i32;
                    if off % eb != 0 || t.b != VNONE && (sc == 0 || sc % eb != 0) {
                        self.slots.index_mut(s).ok = false;
                    }
                } else if (t.op == O_LOAD || t.op == O_STORE) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.slot_of[t.a as usize] != 0 {
                    let s = (self.slot_of[t.a as usize] - 1) as usize;
                    if !self.slots[s].ok || self.slots[s].orig_ty == T_NONE {
                        continue;
                    }
                    let eb = type_bytes(self.slots[s].orig_ty, 8) as i32;
                    if t.c as i32 % eb != 0 {
                        self.slots.index_mut(s).ok = false;
                    }
                }
            }
        }
        // Choose narrowest element type per qualifying slot.
        let mut any = false;
        for s in 0..ns {
            let si = self.slots[s];
            if !si.ok || !si.has_store || si.orig_ty == T_NONE || !si.range.known {
                continue;
            }
            let eb = type_bytes(si.orig_ty, 8);
            let sl = b.slots[s];
            // Only shrink multi-element arrays or 128-bit slots (single scalar slots get promoted by SROA).
            if sl.size % eb != 0 || sl.size < 2 * eb && si.orig_ty != T_I128 {
                continue;
            }
            // Include 0 in the stored range (uninitialized elements read 0 cleanly in both unsigned and signed).
            let rng = r_join(si.orig_ty, si.range, r_const_u64(si.orig_ty, 0));
            let cands = [T_I8, T_I16, T_I32, T_I64];
            for ci in 0..4 {
                let nt = cands[ci];
                if type_bytes(nt, 8) >= eb {
                    break;
                }
                let fm = r_fit_modes(rng, nt);
                if fm != MODE_NONE {
                    let sm = self.slots.index_mut(s);
                    sm.new_ty = nt;
                    sm.mode = ast::pick((fm & MODE_U) != 0, MODE_U, MODE_S);
                    any = true;
                    break;
                }
            }
        }
        return any;
    }

    // Check whether instruction `i` can legally execute at `(tw, mode)`.
    const fn inst_legal_at(self: &Self, b: &Body, k: u32, i: u32, tw: u8, mode: u8, idom: []u32) bool {
        let t = b.insts[i as usize];
        let orig = t.ty;
        if !is_narrow_int(orig) || type_bytes(tw, 8) >= type_bytes(orig, 8) {
            return false;
        }
        let tb = type_bits(tw, 8);
        let ri = self.ranges[i as usize];
        if !fits_mode(ri, tw, mode) {
            return false;
        }
        if t.op == O_ICONST || t.op == O_WCONST {
            return true;
        }
        if t.op == O_ZEXT {
            let st = b.type_of(t.a);
            if !is_narrow_int(st) || type_bytes(tw, 8) < type_bytes(st, 8) {
                return false;
            }
            let ra = self.range_at(b, k, i, t.a, idom);
            return fits_mode(ra, tw, MODE_U);
        }
        if t.op == O_SEXT {
            let st = b.type_of(t.a);
            if !is_narrow_int(st) || type_bytes(tw, 8) < type_bytes(st, 8) {
                return false;
            }
            let ra = self.range_at(b, k, i, t.a, idom);
            return fits_mode(ra, tw, MODE_S);
        }
        if t.op == O_TRUNC {
            return true;
        }
        if t.op == O_ADD || t.op == O_SUB || t.op == O_MUL {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !fits_mode(ra, tw, mode) || !fits_mode(rb_, tw, mode) {
                return false;
            }
            if mode == MODE_U {
                let um = umask(tb);
                if t.op == O_ADD {
                    let (ov, hi) = add_u64_ov(ra.uhi, rb_.uhi);
                    return !ov && hi <= um;
                }
                if t.op == O_SUB {
                    return ra.ulo >= rb_.uhi;
                }
                let (ov, hi) = mul_u64_ov(ra.uhi, rb_.uhi);
                return !ov && hi <= um;
            }
            let smn = smin_of(tb);
            let smx = smax_of(tb);
            if t.op == O_ADD {
                let (o1, lo) = add_i64_ov(ra.slo, rb_.slo);
                let (o2, hi) = add_i64_ov(ra.shi, rb_.shi);
                return !o1 && !o2 && lo >= smn && hi <= smx;
            }
            if t.op == O_SUB {
                let (o1, lo) = sub_i64_ov(ra.slo, rb_.shi);
                let (o2, hi) = sub_i64_ov(ra.shi, rb_.slo);
                return !o1 && !o2 && lo >= smn && hi <= smx;
            }
            let (o0, p0) = mul_i64_ov(ra.slo, rb_.slo);
            let (o1, p1) = mul_i64_ov(ra.slo, rb_.shi);
            let (o2, p2) = mul_i64_ov(ra.shi, rb_.slo);
            let (o3, p3) = mul_i64_ov(ra.shi, rb_.shi);
            if o0 || o1 || o2 || o3 {
                return false;
            }
            let lo = p0.min(p1).min(p2.min(p3));
            let hi = p0.max(p1).max(p2.max(p3));
            return lo >= smn && hi <= smx;
        }
        if t.op == O_AND || t.op == O_OR || t.op == O_XOR {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            return fits_mode(ra, tw, mode) && fits_mode(rb_, tw, mode);
        }
        if t.op == O_NEG {
            let ra = self.range_at(b, k, i, t.a, idom);
            return mode == MODE_S && fits_mode(ra, tw, MODE_S) && ra.slo > smin_of(tb);
        }
        if t.op == O_UDIV || t.op == O_UREM {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            return mode == MODE_U && fits_mode(ra, tw, MODE_U) && fits_mode(rb_, tw, MODE_U);
        }
        if t.op == O_SDIV || t.op == O_SREM {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if mode == MODE_U {
                // Cross-sign rewrite: both operands non-negative in original type and fit unsigned `tw`.
                return ra.s_ok && rb_.s_ok && ra.slo >= 0 && rb_.slo >= 0 && fits_mode(ra, tw, MODE_U) && fits_mode(
                    rb_,
                    tw,
                    MODE_U,
                );
            }
            if !fits_mode(ra, tw, MODE_S) || !fits_mode(rb_, tw, MODE_S) {
                return false;
            }
            // Guard against `smin(tb) / -1` trapping at narrow width when it did not trap at original width.
            return !(ra.slo <= smin_of(tb) && rb_.slo <= -1 && rb_.shi >= -1);
        }
        if t.op == O_LSHR {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            return mode == MODE_U && fits_mode(ra, tw, MODE_U) && rb_.known && rb_.u_ok && rb_.uhi < tb as u64;
        }
        if t.op == O_ASHR {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !rb_.known || !rb_.u_ok || rb_.uhi >= tb as u64 {
                return false;
            }
            if mode == MODE_U {
                return ra.s_ok && ra.slo >= 0 && fits_mode(ra, tw, MODE_U);
            }
            return fits_mode(ra, tw, MODE_S);
        }
        if t.op == O_SHL {
            let ra = self.range_at(b, k, i, t.a, idom);
            let rb_ = self.range_at(b, k, i, t.b, idom);
            if !rb_.known || !rb_.u_ok || rb_.uhi >= tb as u64 || !fits_mode(ra, tw, mode) {
                return false;
            }
            if mode == MODE_U {
                return ra.uhi <= umask(tb) >> rb_.uhi;
            }
            return ra.slo >= smin_of(tb) >> rb_.uhi as i64 && ra.shi <= smax_of(tb) >> rb_.uhi as i64;
        }
        if t.op == O_SELECT {
            let rb_ = self.range_at(b, k, i, t.b, idom);
            let rc = self.range_at(b, k, i, t.c, idom);
            return fits_mode(rb_, tw, mode) && fits_mode(rc, tw, mode);
        }
        return false;
    }

    const fn uf_find(self: &mut Self, mut x: u32) u32 {
        while self.uf[x as usize] != x {
            let p = self.uf[x as usize];
            self.uf[x as usize] = self.uf[p as usize];
            x = p;
        }
        return x;
    }

    const fn uf_union(self: &mut Self, a: u32, b: u32) {
        let ra = self.uf_find(a);
        let rb_ = self.uf_find(b);
        if ra != rb_ {
            self.uf[rb_ as usize] = ra;
        }
    }

    // Whether instruction `cond` (or an `and`/`or`/`xor` tree of it) compares `v` directly.
    const fn cond_mentions(b: &Body, cond: Value, v: Value, depth: u32) bool {
        if depth == 0 || cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[cond as usize];
        if t.op == O_ICMP {
            return t.a == v || t.b == v;
        }
        if t.op == O_AND || t.op == O_OR || t.op == O_XOR {
            return Narrow::cond_mentions(b, t.a, v, depth - 1) || Narrow::cond_mentions(b, t.b, v, depth - 1);
        }
        return false;
    }

    // Mark loop exit-controlling / pointer-indexing induction variables (`is_iv`) so scalar loop
    // counters stay at native register width (`>= T_I32`, or `T_I64` for 64-bit counters) while
    // `T_I128` counters still narrow to `T_I64` and data accumulators narrow freely.
    fn mark_ivs(self: &mut Self, b: &Body, order: []u32, pred_at: []u32, preds: []u32, inner: []u32, lparent: []u32) {
        let ni = self.ni;
        let nv = ni + self.npar;
        fill(&mut self.is_iv, nv, false);
        for oi in 0..order.len() {
            let h = order[oi];
            if inner[h as usize] != h {
                continue;
            }
            let hb = b.blocks[h as usize];
            if hb.param_len == 0 {
                continue;
            }
            let ps = pred_at[h as usize];
            let pe = pred_at[h as usize + 1];
            for q in 0..hb.param_len as u32 {
                let p = VPARAM | hb.param_start + q;
                let px = ni + (hb.param_start + q) as usize;
                let mut has_back = false;
                let mut all_step = true;
                let mut step_val: i64 = 0;
                let mut step_inst = VNONE;
                let mut exit_guard = false;
                // Check header exit branch.
                if hb.len > 0 {
                    let th = b.insts[(hb.start + hb.len - 1) as usize];
                    if th.op == O_BR && Narrow::in_loop(h, b.edge_target(th.b), inner, lparent) != Narrow::in_loop(
                        h,
                        b.edge_target(th.c),
                        inner,
                        lparent,
                    ) {
                        if Narrow::cond_mentions(b, th.a, p, 4) {
                            exit_guard = true;
                        }
                    }
                }
                for pi in ps..pe {
                    let pb = preds[pi as usize];
                    if pi > ps && preds[pi as usize - 1] == pb {
                        continue;
                    }
                    if !Narrow::in_loop(h, pb, inner, lparent) {
                        continue;
                    }
                    let pbk = b.blocks[pb as usize];
                    if pbk.len == 0 {
                        continue;
                    }
                    let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
                    let ne = edge_count(pt);
                    for ei in 0..ne {
                        let ed = edge_of(b, pt, ei);
                        if b.edge_target(ed) != h {
                            continue;
                        }
                        has_back = true;
                        let arg = b.edge_arg(ed, q);
                        let (sok, st, strict) = Narrow::step_delta(b, arg, p);
                        if !sok || !strict || st == 0 {
                            all_step = false;
                        } else if step_val == 0 {
                            step_val = st;
                            step_inst = arg;
                        } else if step_val != st {
                            all_step = false;
                        }
                        if pt.op == O_BR && Narrow::in_loop(h, b.edge_target(pt.b), inner, lparent) != Narrow::in_loop(
                            h,
                            b.edge_target(pt.c),
                            inner,
                            lparent,
                        ) {
                            if Narrow::cond_mentions(b, pt.a, p, 4) || Narrow::cond_mentions(b, pt.a, arg, 4) {
                                exit_guard = true;
                            }
                        }
                    }
                }
                if has_back && all_step && (exit_guard || self.ptr_idx[px]) {
                    self.is_iv[px] = true;
                    if step_inst != VNONE && (step_inst & (VPARAM | VFLAG)) == 0 {
                        self.is_iv[step_inst as usize] = true;
                    }
                }
            }
        }
    }

    // Plan which SSA values should be narrowed based on legality + target-aware profitability.
    @noinline
    fn plan_ssa(
        self: &mut Self,
        b: &Body,
        order: []u32,
        pred_at: []u32,
        preds: []u32,
        inner: []u32,
        lparent: []u32,
        idom: []u32,
        allow_vec_narrow: bool,
    ) bool {
        let ni = self.ni;
        let npar = self.npar;
        let nv = ni + npar;
        fill(&mut self.want_ty, nv, T_NONE);
        fill(&mut self.want_mode, nv, MODE_NONE);
        fill(&mut self.ptr_idx, nv, false);
        fill(&mut self.uses, nv, 0u32);
        fill(&mut self.narrow_touch, nv, false);

        // Scan uses, pointer-index markers, and existing narrow source/sink touches.
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let f = op_form(t.op);
                if t.op == O_PTRADD && t.b != VNONE && (t.b & VFLAG) == 0 {
                    self.ptr_idx[self.vix(t.b)] = true;
                }
                if t.op == O_ZEXT || t.op == O_SEXT {
                    if is_narrow_int(t.ty) && t.a != VNONE && (t.a & VFLAG) == 0 && is_narrow_int(b.type_of(t.a)) {
                        self.narrow_touch[i as usize] = true;
                        self.narrow_touch[self.vix(t.a)] = true;
                    }
                } else if t.op == O_TRUNC && is_narrow_int(t.ty) && t.a != VNONE && (t.a & VFLAG) == 0 {
                    self.narrow_touch[self.vix(t.a)] = true;
                } else if (t.op == O_LOAD || t.op == O_STORE) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize < self.slot_of.len() && self.slot_of[t.a as usize] != 0 {
                    let s = (self.slot_of[t.a as usize] - 1) as usize;
                    if s < self.slots.len() && self.slots[s].new_ty != T_NONE {
                        if t.op == O_LOAD {
                            self.narrow_touch[i as usize] = true;
                        } else if t.b != VNONE && (t.b & VFLAG) == 0 {
                            self.narrow_touch[self.vix(t.b)] = true;
                        }
                    }
                }
                if lv::operand_a(f) && t.a != VNONE && (t.a & VFLAG) == 0 {
                    self.uses[self.vix(t.a)] += 1;
                }
                if lv::operand_b(f) && t.b != VNONE && (t.b & VFLAG) == 0 {
                    self.uses[self.vix(t.b)] += 1;
                }
                if lv::operand_c(f) && t.c != VNONE && (t.c & VFLAG) == 0 {
                    self.uses[self.vix(t.c)] += 1;
                }
                let ne = edge_count(t);
                for ei in 0..ne {
                    let ed = edge_of(b, t, ei);
                    for q in 0..b.edge_nargs(ed) {
                        let a = b.edge_arg(ed, q);
                        if a != VNONE && (a & VFLAG) == 0 {
                            self.uses[self.vix(a)] += 1;
                        }
                    }
                }
            }
        }
        // Propagate `ptr_idx` back through `O_ZEXT`/`O_SEXT`/`O_ADD`/`O_SUB` so address-indexing
        // counters keep native width.
        for _ in 0..2 {
            for oi in 0..order.len() {
                let k = order[oi];
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if (t.op == O_ZEXT || t.op == O_SEXT || t.op == O_ADD || t.op == O_SUB) && self.ptr_idx[i as usize] {
                        if t.a != VNONE && (t.a & VFLAG) == 0 {
                            self.ptr_idx[self.vix(t.a)] = true;
                        }
                        if (t.op == O_ADD || t.op == O_SUB) && t.b != VNONE && (t.b & VFLAG) == 0 && !is_const_int(
                            b,
                            t.b,
                        ) {
                            self.ptr_idx[self.vix(t.b)] = true;
                        }
                    }
                }
            }
        }
        self.mark_ivs(b, order, pred_at, preds, inner, lparent);

        // Step 1: pick narrowest legal `(want_ty, want_mode)` for every candidate instruction & non-entry param.
        let cands = [T_I8, T_I16, T_I32, T_I64];
        let mut any_cand = false;
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            if k != 0 {
                let ps = pred_at[k as usize];
                let pe = pred_at[k as usize + 1];
                for q in 0..bk.param_len as u32 {
                    let p = bk.param_start + q;
                    let px = ni + p as usize;
                    let orig = b.params[p as usize];
                    if !is_narrow_int(orig) || orig == T_I8 || self.is_secret(px) {
                        continue;
                    }
                    if self.is_iv[px] && orig != T_I128 {
                        continue;
                    }
                    let pr = self.ranges[px];
                    if !pr.known {
                        continue;
                    }
                    for ci in 0..4 {
                        let tw = cands[ci];
                        if type_bytes(tw, 8) >= type_bytes(orig, 8) {
                            break;
                        }
                        if (self.ptr_idx[px] || self.is_iv[px]) && type_bytes(tw, 8) < 4 {
                            continue;
                        }
                        let fm = r_fit_modes(pr, tw);
                        if fm == MODE_NONE {
                            continue;
                        }
                        // Check all incoming edge arguments fit at least one shared mode in `fm`.
                        let mut shared = fm;
                        for pi in ps..pe {
                            let pb = preds[pi as usize];
                            if pi > ps && preds[pi as usize - 1] == pb {
                                continue;
                            }
                            let pbk = b.blocks[pb as usize];
                            if pbk.len == 0 {
                                continue;
                            }
                            let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
                            let ne = edge_count(pt);
                            for ei in 0..ne {
                                let ed = edge_of(b, pt, ei);
                                if b.edge_target(ed) != k {
                                    continue;
                                }
                                let arg = b.edge_arg(ed, q);
                                if arg == VNONE || (arg & VFLAG) != 0 || self.is_secret(self.vix(arg)) {
                                    shared = MODE_NONE;
                                    break;
                                }
                                let mut ar = self.range_at(b, pb, NONE, arg, idom);
                                ar = self.refine_on_edge(b, pb, ed, arg, ar, idom);
                                shared &= r_fit_modes(ar, tw);
                            }
                        }
                        if shared != MODE_NONE {
                            self.want_ty[px] = tw;
                            self.want_mode[px] = ast::pick((shared & MODE_U) != 0, MODE_U, MODE_S);
                            any_cand = true;
                            break;
                        }
                    }
                }
            }
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let orig = t.ty;
                // Constants are narrowed on-demand by consumers, not as standalone candidates.
                if !is_narrow_int(orig) || orig == T_I8 || t.op == O_ICONST || t.op == O_WCONST || self.is_secret(
                    i as usize,
                ) {
                    continue;
                }
                if self.is_iv[i as usize] && orig != T_I128 {
                    continue;
                }
                for ci in 0..4 {
                    let tw = cands[ci];
                    if type_bytes(tw, 8) >= type_bytes(orig, 8) {
                        break;
                    }
                    if (self.ptr_idx[i as usize] || self.is_iv[i as usize]) && type_bytes(tw, 8) < 4 {
                        continue;
                    }
                    if self.inst_legal_at(b, k, i, tw, MODE_U, idom) {
                        self.want_ty[i as usize] = tw;
                        self.want_mode[i as usize] = MODE_U;
                        any_cand = true;
                        break;
                    }
                    if self.inst_legal_at(b, k, i, tw, MODE_S, idom) {
                        self.want_ty[i as usize] = tw;
                        self.want_mode[i as usize] = MODE_S;
                        any_cand = true;
                        break;
                    }
                }
            }
        }
        if !any_cand {
            return false;
        }

        // Prevent mixed-width reductions in vectorizable loops: if an innermost vectorizable loop
        // has any non-IV integer header param (`<= T_I64`) that stays un-narrowed, do not narrow
        // sibling non-IV `<= T_I64` reductions in that same header (mixed lane widths block vectorization).
        if allow_vec_narrow {
            for oi in 0..order.len() {
                let h = order[oi];
                if inner[h as usize] != h || !self.vec_loop[h as usize] {
                    continue;
                }
                let hb = b.blocks[h as usize];
                let mut has_wide_red = false;
                for q in 0..hb.param_len as u32 {
                    let p = hb.param_start + q;
                    let px = ni + p as usize;
                    let orig = b.params[p as usize];
                    if is_narrow_int(orig) && orig != T_I128 && !self.is_iv[px] && self.want_ty[px] == T_NONE {
                        has_wide_red = true;
                        break;
                    }
                }
                if has_wide_red {
                    for q in 0..hb.param_len as u32 {
                        let p = hb.param_start + q;
                        let px = ni + p as usize;
                        let orig = b.params[p as usize];
                        if is_narrow_int(orig) && orig != T_I128 && !self.is_iv[px] {
                            self.want_ty[px] = T_NONE;
                        }
                    }
                }
            }
        }

        // Step 2: group connected narrowable SSA values into webs and apply profitability filter.
        self.uf.truncate(0);
        for x in 0..nv {
            self.uf.push(x as u32);
        }
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let f = op_form(t.op);
                if self.want_ty[i as usize] != T_NONE {
                    if lv::operand_a(f) && t.a != VNONE && (t.a & VFLAG) == 0 && self.want_ty[self.vix(t.a)] != T_NONE {
                        self.uf_union(i, self.vix(t.a) as u32);
                    }
                    if lv::operand_b(f) && t.b != VNONE && (t.b & VFLAG) == 0 && self.want_ty[self.vix(t.b)] != T_NONE {
                        self.uf_union(i, self.vix(t.b) as u32);
                    }
                    if lv::operand_c(f) && t.c != VNONE && (t.c & VFLAG) == 0 && self.want_ty[self.vix(t.c)] != T_NONE {
                        self.uf_union(i, self.vix(t.c) as u32);
                    }
                }
                let ne = edge_count(t);
                for ei in 0..ne {
                    let ed = edge_of(b, t, ei);
                    let tk = b.edge_target(ed);
                    let tbk = b.blocks[tk as usize];
                    for q in 0..b.edge_nargs(ed) {
                        let px = ni + (tbk.param_start + q) as usize;
                        let arg = b.edge_arg(ed, q);
                        if self.want_ty[px] != T_NONE && arg != VNONE && (arg & VFLAG) == 0 && self.want_ty[self.vix(
                            arg,
                        )] != T_NONE {
                            self.uf_union(px as u32, self.vix(arg) as u32);
                        }
                    }
                }
            }
        }

        fill(&mut self.comp_ops, nv, 0u32);
        fill(&mut self.comp_real, nv, 0u32);
        fill(&mut self.comp_div, nv, false);
        fill(&mut self.comp_vec, nv, false);
        fill(&mut self.comp_narrow, nv, false);
        fill(&mut self.comp_loop, nv, false);
        fill(&mut self.comp_ptr, nv, false);
        fill(&mut self.comp_ext, nv, 0u32);
        fill(&mut self.comp_loop_ext, nv, 0u32);
        fill(&mut self.comp_i128, nv, false);
        fill(&mut self.comp_drop, nv, false);
        fill(&mut self.comp_tw, nv, T_NONE);

        for x in 0..nv {
            if self.want_ty[x] == T_NONE {
                continue;
            }
            let r = self.uf_find(x as u32) as usize;
            self.comp_ops[r] += 1;
            let orig = if x < ni {
                b.insts[x].ty
            } else {
                b.params[x - ni]
            };
            if orig == T_I128 {
                self.comp_i128[r] = true;
            }
            if self.narrow_touch[x] {
                self.comp_narrow[r] = true;
            }
            if self.ptr_idx[x] {
                self.comp_ptr[r] = true;
            }
            let blk = self.def_blk[x];
            if blk != NONE {
                if inner[blk as usize] != NONE {
                    self.comp_loop[r] = true;
                }
                if allow_vec_narrow && self.vec_loop[blk as usize] {
                    self.comp_vec[r] = true;
                }
            }
            if x >= ni {
                self.comp_real[r] += 1;
            } else {
                let op = b.insts[x].op;
                if op != O_ZEXT && op != O_SEXT && op != O_TRUNC {
                    self.comp_real[r] += 1;
                }
                if op == O_UDIV || op == O_UREM || op == O_SDIV || op == O_SREM {
                    self.comp_div[r] = true;
                }
            }
        }
        // Count wide boundary exits per component (both overall and loop-interior).
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let f = op_form(t.op);
                if self.want_ty[i as usize] == T_NONE && t.op != O_TRUNC && t.op != O_ICMP && t.op != O_ASSUME {
                    // Narrowed-slot store consumes narrow width directly (not a wide exit).
                    let is_narrow_store = t.op == O_STORE && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize < self.slot_of.len() && self.slot_of[t.a as usize] != 0 && self.slots[(self.slot_of[t.a as usize] - 1) as usize].new_ty != T_NONE;
                    if lv::operand_a(f) && t.a != VNONE && (t.a & VFLAG) == 0 && self.want_ty[self.vix(t.a)] != T_NONE {
                        let ax = self.vix(t.a);
                        let r = self.uf_find(ax as u32) as usize;
                        self.comp_ext[r] += 1;
                        let dh = if self.def_blk[ax] != NONE {
                            inner[self.def_blk[ax] as usize]
                        } else {
                            NONE
                        };
                        if dh != NONE && Narrow::in_loop(dh, k, inner, lparent) {
                            self.comp_loop_ext[r] += 1;
                        }
                    }
                    if !is_narrow_store && lv::operand_b(f) && t.b != VNONE && (t.b & VFLAG) == 0 && self.want_ty[self.vix(
                        t.b,
                    )] != T_NONE {
                        let bx = self.vix(t.b);
                        let r = self.uf_find(bx as u32) as usize;
                        self.comp_ext[r] += 1;
                        let dh = if self.def_blk[bx] != NONE {
                            inner[self.def_blk[bx] as usize]
                        } else {
                            NONE
                        };
                        if dh != NONE && Narrow::in_loop(dh, k, inner, lparent) {
                            self.comp_loop_ext[r] += 1;
                        }
                    }
                    if lv::operand_c(f) && t.c != VNONE && (t.c & VFLAG) == 0 && self.want_ty[self.vix(t.c)] != T_NONE {
                        let cx = self.vix(t.c);
                        let r = self.uf_find(cx as u32) as usize;
                        self.comp_ext[r] += 1;
                        let dh = if self.def_blk[cx] != NONE {
                            inner[self.def_blk[cx] as usize]
                        } else {
                            NONE
                        };
                        if dh != NONE && Narrow::in_loop(dh, k, inner, lparent) {
                            self.comp_loop_ext[r] += 1;
                        }
                    }
                }
                // Check edges feeding non-narrowed block parameters (e.g. a narrowed step feeding a wide loop header).
                let ne = edge_count(t);
                for ei in 0..ne {
                    let ed = edge_of(b, t, ei);
                    let tk = b.edge_target(ed);
                    let tbk = b.blocks[tk as usize];
                    for q in 0..b.edge_nargs(ed) {
                        let px = ni + (tbk.param_start + q) as usize;
                        let arg = b.edge_arg(ed, q);
                        if self.want_ty[px] == T_NONE && arg != VNONE && (arg & VFLAG) == 0 && self.want_ty[self.vix(
                            arg,
                        )] != T_NONE {
                            let ax = self.vix(arg);
                            let r = self.uf_find(ax as u32) as usize;
                            self.comp_ext[r] += 1;
                            let dh = if self.def_blk[ax] != NONE {
                                inner[self.def_blk[ax] as usize]
                            } else {
                                NONE
                            };
                            if dh != NONE && Narrow::in_loop(dh, k, inner, lparent) {
                                self.comp_loop_ext[r] += 1;
                            }
                        }
                    }
                }
            }
        }

        // Step 3: apply target-aware profitability policy per value.
        let mut kept_any = false;
        for x in 0..nv {
            let tw = self.want_ty[x];
            if tw == T_NONE {
                continue;
            }
            let r = self.uf_find(x as u32) as usize;
            let orig = if x < ni {
                b.insts[x].ty
            } else {
                b.params[x - ni]
            };
            // Reject components with zero real computation (pure `zext`/`sext`/`trunc` chains)
            // or non-div/non-128 components that re-extend inside the same loop (protects `vdot`/`vabd`/flag-counts).
            if !self.comp_i128[r] && (self.comp_real[r] == 0 || !self.comp_div[r] && self.comp_loop_ext[r] > 0) {
                self.want_ty[x] = T_NONE;
                continue;
            }
            let sub32_ok = self.comp_vec[r] || self.comp_div[r] || self.comp_narrow[r] && self.comp_ext[r] == 0;
            let mut final_ty = tw;

            if orig == T_I128 {
                // Always narrow 128-bit -> <= 64-bit; keep >= 64-bit for IVs and >= 32-bit for pure scalars unless sub32_ok.
                if (self.is_iv[x] || self.ptr_idx[x]) && type_bytes(final_ty, 8) < 8 {
                    final_ty = T_I64;
                } else if type_bytes(final_ty, 8) < 4 && !sub32_ok {
                    final_ty = T_I32;
                }
            } else if orig == T_I64 {
                if type_bytes(final_ty, 8) < 4 && !sub32_ok {
                    final_ty = T_I32;
                }
                // On 64-bit targets, 64 -> 32 pays off for div/rem, SIMD vectorization, or zero-exit narrow webs.
                if final_ty == T_I32 {
                    let prof32 = self.comp_div[r] || self.comp_vec[r] || self.comp_narrow[r] && self.comp_ext[r] == 0;
                    if !prof32 {
                        final_ty = T_NONE;
                    }
                }
            } else {
                // T_I32 / T_I16 -> sub-32-bit: only when SIMD vectorization, div/rem, or zero-exit narrow webs benefit.
                if !sub32_ok {
                    final_ty = T_NONE;
                }
            }

            if final_ty != T_NONE && final_ty != tw {
                if type_bytes(final_ty, 8) >= type_bytes(orig, 8) {
                    final_ty = T_NONE;
                }
            }
            self.want_ty[x] = final_ty;
            if final_ty != T_NONE {
                kept_any = true;
            }
        }
        return kept_any;
    }

    // Read old value `v` in `out` at its original type `b.type_of(v)`.
    fn read_orig(self: &Self, b: &Body, out: &mut Body, i: u32, v: Value) Value {
        if v == VNONE {
            return VNONE;
        }
        if (v & VFLAG) != 0 {
            let base = self.val_n[(v & ~VFLAG) as usize];
            return base | VFLAG;
        }
        let x = self.vix(v);
        let nv = self.val_n[x];
        let wt = self.want_ty[x];
        if wt == T_NONE {
            return nv;
        }
        let orig = b.type_of(v);
        if wt == orig {
            return nv;
        }
        let ext = ast::pick(self.want_mode[x] == MODE_U, O_ZEXT, O_SEXT);
        return rb::un(b, out, i, ext, orig, nv);
    }

    // Read old value `v` in `out` at target width `tw`, using `fallback_mode` when `v` was not itself
    // narrowed (`want_ty == T_NONE`) and needs widening from a smaller original type.
    fn read_as(self: &Self, b: &Body, out: &mut Body, i: u32, v: Value, tw: u8, fallback_mode: u8) Value {
        if v == VNONE {
            return VNONE;
        }
        if (v & VFLAG) != 0 {
            let nv = self.val_n[(v & ~VFLAG) as usize] | VFLAG;
            if tw == T_I8 {
                return nv;
            }
            return rb::un(b, out, i, O_ZEXT, tw, nv);
        }
        if is_const_int(b, v) {
            let raw = const_raw_lo(b, v) & umask(type_bits(tw, 8));
            return rb::iconst(b, out, i, tw, raw);
        }
        let x = self.vix(v);
        let nv = self.val_n[x];
        let cur_ty = if self.want_ty[x] != T_NONE {
            self.want_ty[x]
        } else {
            b.type_of(v)
        };
        if cur_ty == tw {
            return nv;
        }
        if type_bytes(cur_ty, 8) > type_bytes(tw, 8) {
            return rb::un(b, out, i, O_TRUNC, tw, nv);
        }
        if self.want_ty[x] != T_NONE && type_bytes(tw, 8) > type_bytes(b.type_of(v), 8) && self.want_mode[x] != fallback_mode {
            let v_orig = self.read_orig(b, out, i, v);
            let ext2 = ast::pick(fallback_mode == MODE_U, O_ZEXT, O_SEXT);
            return rb::un(b, out, i, ext2, tw, v_orig);
        }
        let m = ast::pick(self.want_ty[x] != T_NONE, self.want_mode[x], fallback_mode);
        let ext = ast::pick(m == MODE_U, O_ZEXT, O_SEXT);
        return rb::un(b, out, i, ext, tw, nv);
    }

    fn rewrite_edge(self: &mut Self, b: &Body, out: &mut Body, i: u32, e: u32) u32 {
        let tk = b.edge_target(e);
        let tbk = b.blocks[tk as usize];
        let na = b.edge_nargs(e);
        self.edge_args.truncate(0);
        for q in 0..na {
            let a = b.edge_arg(e, q);
            let px = self.ni + (tbk.param_start + q) as usize;
            let ptw = self.want_ty[px];
            if tk != 0 && ptw != T_NONE {
                self.edge_args.push(self.read_as(b, out, i, a, ptw, self.want_mode[px]));
            } else {
                self.edge_args.push(self.read_orig(b, out, i, a));
            }
        }
        return out.edge(tk, &self.edge_args);
    }

    fn rewrite_list(self: &mut Self, b: &Body, out: &mut Body, i: u32, at: u32, n: u32) u32 {
        self.edge_args.truncate(0);
        for q in 0..n {
            self.edge_args.push(self.read_orig(b, out, i, b.pool[(at + q) as usize]));
        }
        return out.pool_list(&self.edge_args);
    }

    // Rewrite narrowed private slots + narrowed SSA webs into `out` in RPO.
    @noinline
    fn rewrite(self: &mut Self, b: &Body, order: []u32, rpo: []u32, idom: []u32, slots_changed: bool, out: &mut Body) {
        let ni = self.ni;
        let npar = self.npar;
        fill(&mut self.val_n, ni + npar, VNONE);
        b.copy_meta_into(out);

        // Apply narrowed stack-slot sizes and alignments in `out.slots`.
        if slots_changed {
            for s in 0..self.slots.len() {
                let si = self.slots[s];
                if si.new_ty == T_NONE {
                    continue;
                }
                let ob = type_bytes(si.orig_ty, 8);
                let nb = type_bytes(si.new_ty, 8);
                let al_log2 = nb.trailing_zeros() as u8;
                let sl = out.slots.index_mut(s);
                sl.size = sl.size / ob * nb;
                if sl.align_log2 > al_log2 {
                    sl.align_log2 = al_log2;
                }
            }
        }

        // Create blocks with narrowed non-entry parameter types.
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            self.types_tmp.truncate(0);
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                let pt = if k != 0 && self.want_ty[ni + q as usize] != T_NONE {
                    self.want_ty[ni + q as usize]
                } else {
                    b.params[q as usize]
                };
                self.types_tmp.push(pt);
            }
            let nk = out.add_block(&self.types_tmp) as usize;
            out.blocks.index_mut(nk).flags = bk.flags;
            let p0 = out.blocks[nk].param_start;
            for q in 0..bk.param_len as u32 {
                self.val_n[ni + (bk.param_start + q) as usize] = VPARAM | p0 + q;
            }
        }
        for k in 0..b.blocks.len() {
            if rpo[k] == NONE {
                out.begin(k as u32);
                let loc_i = ast::pick(b.blocks[k].len > 0, b.blocks[k].start, 0u32);
                let _ = rb::put(
                    b,
                    out,
                    loc_i,
                    Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE },
                );
            }
        }

        // Emit instructions in RPO.
        for oi in 0..order.len() {
            let k = order[oi];
            let bk = b.blocks[k as usize];
            out.begin(k);
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];

                // 1. Narrowed private-slot `O_PTRADD`, `O_LOAD`, `O_STORE`.
                if slots_changed && t.op == O_PTRADD && i as usize < self.slot_of.len() && self.slot_of[i as usize] != 0 {
                    let s = (self.slot_of[i as usize] - 1) as usize;
                    let si = self.slots[s];
                    if si.new_ty != T_NONE {
                        let ob = type_bytes(si.orig_ty, 8) as i32;
                        let nb = type_bytes(si.new_ty, 8) as i32;
                        let flags = t.aux & ~PTR_SCALE;
                        let old_sc = (t.aux & PTR_SCALE) as i32;
                        let new_sc = if t.b != VNONE {
                            (old_sc / ob * nb) as u16
                        } else {
                            0u16
                        };
                        let new_off = (t.c as i32 / ob * nb) as u32;
                        let na = self.read_orig(b, out, i, t.a);
                        let nbv = self.read_orig(b, out, i, t.b);
                        self.val_n[i as usize] = rb::put(
                            b,
                            out,
                            i,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: flags | new_sc, a: na, b: nbv, c: new_off },
                        );
                        continue;
                    }
                }
                if slots_changed && (t.op == O_LOAD || t.op == O_STORE) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize < self.slot_of.len() && self.slot_of[t.a as usize] != 0 {
                    let s = (self.slot_of[t.a as usize] - 1) as usize;
                    let si = self.slots[s];
                    if si.new_ty != T_NONE {
                        let ob = type_bytes(si.orig_ty, 8) as i32;
                        let nb = type_bytes(si.new_ty, 8) as i32;
                        let new_off = (t.c as i32 / ob * nb) as u32;
                        let mut aux = t.aux & ~(MEM_TBAA | MEM_RANGE | MEM_BOOL);
                        if (t.aux & MEM_TBAA) != 0 {
                            let tag = tbaa_of(si.new_ty);
                            if tag != 0 {
                                aux |= tag << MEM_TBAA_SHIFT;
                            }
                        }
                        let new_al = (nb as u32).trailing_zeros() as u16;
                        if (aux & 15) > new_al {
                            aux = aux & ~15u16 | new_al;
                        }
                        let na = self.read_orig(b, out, i, t.a);
                        if t.op == O_STORE {
                            let nv = self.read_as(b, out, i, t.b, si.new_ty, si.mode);
                            self.val_n[i as usize] = rb::put(
                                b,
                                out,
                                i,
                                Inst { op: O_STORE, ty: T_NONE, aux: aux, a: na, b: nv, c: new_off },
                            );
                        } else {
                            let ld = rb::put(
                                b,
                                out,
                                i,
                                Inst { op: O_LOAD, ty: si.new_ty, aux: aux, a: na, b: VNONE, c: new_off },
                            );
                            let ext = ast::pick(si.mode == MODE_U, O_ZEXT, O_SEXT);
                            self.val_n[i as usize] = rb::un(b, out, i, ext, si.orig_ty, ld);
                        }
                        continue;
                    }
                }

                if slots_changed && t.op == O_MEMSET && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize < self.slot_of.len() && self.slot_of[t.a as usize] != 0 {
                    let s = (self.slot_of[t.a as usize] - 1) as usize;
                    let si = self.slots[s];
                    if si.new_ty != T_NONE {
                        let ob = type_bytes(si.orig_ty, 8);
                        let nb = type_bytes(si.new_ty, 8);
                        let new_sz = b.slots[s].size / ob * nb;
                        let na = self.read_orig(b, out, i, t.a);
                        let nv = self.read_orig(b, out, i, t.b);
                        let nc = rb::iconst(b, out, i, b.type_of(t.c), new_sz);
                        self.val_n[i as usize] = rb::put(
                            b,
                            out,
                            i,
                            Inst { op: O_MEMSET, ty: T_NONE, aux: t.aux, a: na, b: nv, c: nc },
                        );
                        continue;
                    }
                }

                // 2. Narrowed `O_ICMP`: compare at narrow width when either operand is narrowed and both fit.
                if t.op == O_ICMP && !is_vec(b.type_of(t.a)) && is_narrow_int(b.type_of(t.a)) {
                    let orig = b.type_of(t.a);
                    let wta = if (t.a & VFLAG) == 0 {
                        self.want_ty[self.vix(t.a)]
                    } else {
                        T_NONE
                    };
                    let wtb = if (t.b & VFLAG) == 0 {
                        self.want_ty[self.vix(t.b)]
                    } else {
                        T_NONE
                    };
                    if wta != T_NONE || wtb != T_NONE {
                        let tw = if wta != T_NONE && wtb != T_NONE {
                            ast::pick(type_bytes(wta, 8) >= type_bytes(wtb, 8), wta, wtb)
                        } else if wta != T_NONE {
                            wta
                        } else {
                            wtb
                        };
                        if type_bytes(tw, 8) < type_bytes(orig, 8) {
                            let ra = self.range_at(b, k, i, t.a, idom);
                            let rb_ = self.range_at(b, k, i, t.b, idom);
                            let mut ok_cmp = false;
                            let mut ncc = t.aux;
                            let mut cmode = MODE_U;
                            if is_unsigned_cond(t.aux) || t.aux == C_EQ || t.aux == C_NE {
                                if fits_mode(ra, tw, MODE_U) && fits_mode(rb_, tw, MODE_U) {
                                    ok_cmp = true;
                                    cmode = MODE_U;
                                } else if (t.aux == C_EQ || t.aux == C_NE) && fits_mode(ra, tw, MODE_S) && fits_mode(
                                    rb_,
                                    tw,
                                    MODE_S,
                                ) {
                                    ok_cmp = true;
                                    cmode = MODE_S;
                                }
                            } else if is_signed_cond(t.aux) {
                                if fits_mode(ra, tw, MODE_S) && fits_mode(rb_, tw, MODE_S) {
                                    ok_cmp = true;
                                    cmode = MODE_S;
                                } else if ra.s_ok && rb_.s_ok && ra.slo >= 0 && rb_.slo >= 0 && fits_mode(
                                    ra,
                                    tw,
                                    MODE_U,
                                ) && fits_mode(rb_, tw, MODE_U) {
                                    ok_cmp = true;
                                    ncc = unsigned_cond(t.aux);
                                    cmode = MODE_U;
                                }
                            }
                            if ok_cmp {
                                let na = self.read_as(b, out, i, t.a, tw, cmode);
                                let nb = self.read_as(b, out, i, t.b, tw, cmode);
                                self.val_n[i as usize] = rb::bin_aux(b, out, i, O_ICMP, T_I8, ncc, na, nb);
                                continue;
                            }
                        }
                    }
                }

                // 3. Narrowed instruction definition (`want_ty[i] != T_NONE`).
                let tw = self.want_ty[i as usize];
                if tw != T_NONE {
                    let mode = self.want_mode[i as usize];
                    if t.op == O_ZEXT {
                        self.val_n[i as usize] = self.read_as(b, out, i, t.a, tw, MODE_U);
                        continue;
                    }
                    if t.op == O_SEXT {
                        self.val_n[i as usize] = self.read_as(b, out, i, t.a, tw, MODE_S);
                        continue;
                    }
                    if t.op == O_TRUNC {
                        self.val_n[i as usize] = self.read_as(b, out, i, t.a, tw, mode);
                        continue;
                    }
                    if t.op == O_NEG {
                        let na = self.read_as(b, out, i, t.a, tw, mode);
                        self.val_n[i as usize] = rb::un(b, out, i, O_NEG, tw, na);
                        continue;
                    }
                    if t.op == O_SELECT {
                        let nc = self.read_orig(b, out, i, t.a);
                        let nb = self.read_as(b, out, i, t.b, tw, mode);
                        let nd = self.read_as(b, out, i, t.c, tw, mode);
                        self.val_n[i as usize] = rb::put(
                            b,
                            out,
                            i,
                            Inst { op: O_SELECT, ty: tw, aux: 0, a: nc, b: nb, c: nd },
                        );
                        continue;
                    }
                    // Binary arithmetic / bitwise / shift / div / rem.
                    let mut nop = t.op;
                    let mut naux: u16 = 0;
                    if mode == MODE_U {
                        if t.op == O_SDIV {
                            nop = O_UDIV;
                        } else if t.op == O_SREM {
                            nop = O_UREM;
                        } else if t.op == O_ASHR {
                            nop = O_LSHR;
                        }
                        if t.op == O_ADD || t.op == O_SUB || t.op == O_MUL {
                            naux = ARITH_NUW;
                        }
                    } else if t.op == O_ADD || t.op == O_SUB || t.op == O_MUL {
                        naux = ARITH_NSW;
                    }
                    let na = self.read_as(b, out, i, t.a, tw, mode);
                    let nb = self.read_as(b, out, i, t.b, tw, mode);
                    self.val_n[i as usize] = rb::bin_aux(b, out, i, nop, tw, naux, na, nb);
                    continue;
                }

                // 4. `O_TRUNC` reading a narrowed value: fold directly via `read_as`.
                if t.op == O_TRUNC && is_narrow_int(t.ty) && (t.a & VFLAG) == 0 && t.a != VNONE && self.want_ty[self.vix(
                    t.a,
                )] != T_NONE {
                    let am = self.want_mode[self.vix(t.a)];
                    self.val_n[i as usize] = self.read_as(b, out, i, t.a, t.ty, am);
                    continue;
                }

                // 5. Generic passthrough instruction (remapping operands, pool lists, edges).
                let f = op_form(t.op);
                let mut u = t;
                if lv::operand_a(f) {
                    u.a = self.read_orig(b, out, i, t.a);
                }
                if lv::operand_b(f) {
                    u.b = self.read_orig(b, out, i, t.b);
                }
                if lv::operand_c(f) {
                    u.c = self.read_orig(b, out, i, t.c);
                }
                if f == F_CALL || f == F_CALLIND {
                    u.c = self.rewrite_list(b, out, i, t.c, t.aux);
                } else if f == F_VOP || f == F_ASM {
                    u.a = self.rewrite_list(b, out, i, t.a, t.b);
                } else if f == F_JMP {
                    u.a = self.rewrite_edge(b, out, i, t.a);
                } else if f == F_BR {
                    u.b = self.rewrite_edge(b, out, i, t.b);
                    u.c = self.rewrite_edge(b, out, i, t.c);
                } else if f == F_SWITCH {
                    self.edges_tmp.truncate(0);
                    for q in 0..t.aux as u32 + 1 {
                        self.edges_tmp.push(self.rewrite_edge(b, out, i, b.switch_edge(t, q)));
                    }
                    u.c = out.pool_list(&self.edges_tmp);
                }
                self.val_n[i as usize] = rb::put(b, out, i, u);
            }
        }
        rb::remap_scopes(b, out, ni, &self.val_n);
    }

    /// Run value-range integer narrowing on body `b`. Writes the rewritten body to `out` and returns
    /// `true` when any SSA web or private stack slot was narrowed.
    pub(package) fn run(
        self: &mut Self,
        b: &Body,
        order: []u32,
        rpo: []u32,
        pred_at: []u32,
        preds: []u32,
        inner: []u32,
        lparent: []u32,
        idom: []u32,
        has_csum: []bool,
        csums: []BodySum,
        allow_vec_narrow: bool,
        out: &mut Body,
    ) bool {
        if b.naked || b.blocks.len() == 0 || b.insts.len() == 0 {
            return false;
        }
        // Quick scan: skip bodies with no narrowable integer ops or slots.
        let mut has_int = false;
        for i in 0..b.insts.len() {
            let ty = b.insts[i].ty;
            if ty >= T_I16 && ty <= T_I128 {
                has_int = true;
                break;
            }
        }
        if !has_int {
            return false;
        }
        let ctx = NarrowCtx {
            order: order,
            pred_at: pred_at,
            preds: preds,
            inner: inner,
            lparent: lparent,
            idom: idom,
            has_csum: has_csum,
            csums: csums,
        };
        if !self.analyze(b, &ctx) {
            return false;
        }
        self.mark_secrets(b, order);
        if allow_vec_narrow {
            self.mark_vec_loops(b, order, inner, lparent);
        } else {
            fill(&mut self.vec_loop, b.blocks.len(), false);
        }
        let slots_changed = self.analyze_slots(b, order, idom);
        let ssa_changed = self.plan_ssa(b, order, pred_at, preds, inner, lparent, idom, allow_vec_narrow);
        if !slots_changed && !ssa_changed {
            return false;
        }
        self.rewrite(b, order, rpo, idom, slots_changed, out);
        return true;
    }
}
