// Software arbitrary-format binary floating point (`Float<E, F, FAMILY>`).
// Packs 1 sign bit, `E` exponent bits (`2 <= E <= 30`), and `F` fraction bits into
// `UInt<{1 + E + F}>` with round-to-nearest-even arithmetic. Supports standard `IEEE`
// formats (`f16`, `bf16`, `f128`, `f256`, `f8e5m2`) and `FINITE_ONLY` (`f8e4m3fn`).

import std::spec::seq as *;

/// Semantic family defining how the all-ones exponent field is interpreted.
pub enum FloatFamily {
    /// Standard IEEE 754 semantics: all-ones exponent encodes infinity (zero fraction) or NaN.
    FF_IEEE,
    /// Finite-only semantics (e.g. e4m3fn): no infinities, overflow saturates to `max_finite`, all-ones encoding is NaN.
    FF_FINITE_ONLY,
}

/// Standard IEEE 754 family descriptor with infinities and NaNs.
pub const IEEE: FloatFamily = FF_IEEE;
/// Finite-only family descriptor without infinities (e.g. `f8e4m3fn`).
pub const FINITE_ONLY: FloatFamily = FF_FINITE_ONLY;

/// Classification of a floating-point encoding.
pub enum FpClass {
    /// Positive or negative zero.
    FP_ZERO,
    /// Non-zero value with all-zero exponent field.
    FP_SUBNORMAL,
    /// Finite value with implicit leading significand bit.
    FP_NORMAL,
    /// Positive or negative infinity.
    FP_INFINITE,
    /// Not a number.
    FP_NAN,
}

/// Software binary floating-point value with `E` exponent bits and `F` fraction bits.
///
/// Arithmetic rounds to nearest even. `Eq`, `Ord`, and `Hash` use total-order encoding
/// equality (for `Map`/`Set` keys); use [`Float::ieee_eq`] and [`Float::ieee_lt`] for IEEE comparisons.
pub struct Float<const E: usize, const F: usize, const FAMILY: FloatFamily = IEEE> {
    bits: UInt<{1 + E + F}>,
}

// Native binary128 fast path; `sc_has_f128()` folds to 0 in CTFE so limb code runs at compile time.
extern "C" {
    fn sc_has_f128() i32;
    fn sc_f128_add(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64) void;
    fn sc_f128_mul(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64) void;
    fn sc_f128_div(al: u64, ah: u64, bl: u64, bh: u64, rl: *mut u64, rh: *mut u64) void;
}

// Hardware binary16 conversions; `sc_has_f16()` folds to 0 in CTFE so limb code runs at compile time.
extern "C" {
    fn sc_has_f16() i32;
    fn sc_f16_to_f32(h: u16) f32;
    fn sc_f32_to_f16(v: f32) u16;
}

const fn sq32(x: u32) u64
    ensures |r| r == x as u64 * x as u64
{
    return x as u64 * x as u64;
}

const fn isqrt_u64_guess(head: u64) u32 {
    let mut s = (head as f64).sqrt() as u64;
    if s > 0xFFFFFFFF {
        s = 0xFFFFFFFF;
    }
    for _ in 0..4
        invariant s <= 0xFFFFFFFF
    {
        if sq32(s as u32) <= head {
            break;
        }
        s = s - 1;
    }
    for _ in 0..4
        invariant s <= 0xFFFFFFFF
    {
        if s == 0xFFFFFFFF {
            break;
        }
        let n = (s + 1) as u32;
        if sq32(n) > head {
            break;
        }
        s = n;
    }
    return s as u32;
}

const fn isqrt_u64(head: u64, rem: &mut u64) u32
    ensures |s| sq32(s) <= head && *rem == head - sq32(s) && (s == u32::MAX || sq32(s + 1) > head)
{
    let mut s = isqrt_u64_guess(head);
    if unlikely(sq32(s) > head || s < u32::MAX && sq32(s + 1) <= head) {
        if head >= sq32(u32::MAX) {
            s = u32::MAX;
        } else {
            let mut lo: u32 = 0;
            let mut hi: u32 = u32::MAX;
            while lo + 1 < hi
                invariant lo < hi
                invariant sq32(lo) <= head
                invariant sq32(hi) > head
                decreases hi - lo
            {
                let mid = lo + (hi - lo) / 2;
                if sq32(mid) <= head {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            s = lo;
        }
    }
    *rem = head - sq32(s);
    return s;
}

extend<const W: usize> UInt<W> {
    fn isqrt_rem(self: &UInt<W>, rem: &mut UInt<W>) UInt<W> {
        if W <= 64 {
            let mut r: u64 = 0;
            let s = isqrt_u64(self.limb(0), &mut r);
            *rem = UInt::<W>::from_u64(r);
            return UInt::<W>::from_u64(s);
        }
        let bl = self.bit_length();
        if bl <= 128 {
            let a2 = UInt::<128>::cast_unsigned(self);
            let mut r2 = UInt::<128>::zero();
            let s2 = a2.isqrt_levels(&mut r2);
            *rem = UInt::<W>::cast_unsigned(&r2);
            return UInt::<W>::cast_unsigned(&s2);
        }
        let t = (bl - 1) / 4;
        let high = self.shr(2 * t);
        let top = UInt::<{(W + 5) / 2}>::cast_unsigned(&high);
        let mut r1 = UInt::<{(W + 5) / 2}>::zero();
        let s1 = top.isqrt_levels(&mut r1);
        let mut x = UInt::<W>::cast_unsigned(&s1);
        let mut rm = UInt::<W>::cast_unsigned(&r1);
        x.sqrt_step(&mut rm, self, t);
        *rem = rm;
        return x;
    }

    fn isqrt_levels(self: &UInt<W>, rem: &mut UInt<W>) UInt<W> {
        let mut ks: [usize; 64] = [0; 64];
        let mut levels: usize = 0;
        let bl0 = self.bit_length();
        let mut bl = bl0;
        let mut k: usize = 0;
        for lv in 0usize..64 {
            if bl <= 64 {
                break;
            }
            let t = (bl - 1) / 4;
            k = k + t;
            bl = bl - 2 * t;
            ks[lv] = k;
            levels = lv + 1;
        }
        assert(bl <= 64, "isqrt_levels: the levels end below 64 bits");
        let head = self.shr(2 * k).limb(0);
        let mut r: u64 = 0;
        let s = isqrt_u64(head, &mut r);
        let mut x2 = UInt::<128>::from_u64(s);
        let mut r2 = UInt::<128>::from_u64(r);
        let mut j = levels;
        while j > 0 {
            let kn = if j == 1 {
                0
            } else {
                ks[j - 2]
            };
            if bl0 - 2 * kn > 128 {
                break;
            }
            j = j - 1;
            let b = self.shr(2 * kn);
            let mut lo = UInt::<128>::from_u64(b.limb(0));
            lo.set_limb(1, b.limb(1));
            x2.sqrt_step(&mut r2, &lo, ks[j] - kn);
        }
        let mut x = UInt::<W>::cast_unsigned(&x2);
        let mut rm = UInt::<W>::cast_unsigned(&r2);
        while j > 0 {
            j = j - 1;
            let kn = if j == 0 {
                0
            } else {
                ks[j - 1]
            };
            let b = self.shr(2 * kn);
            x.sqrt_step(&mut rm, &b, ks[j] - kn);
        }
        *rem = rm;
        return x;
    }

    fn sqrt_step(self: &mut UInt<W>, r: &mut UInt<W>, low: &UInt<W>, t: usize) {
        let one = UInt::<W>::one();
        let mask = one.shl(t).wrapping_sub(&one);
        let a1 = low.shr(t).bit_and(&mask);
        let a0 = low.bit_and(&mask);
        let num = r.shl(t).bit_or(&a1);
        let den = self.shl(1);
        let mut u = UInt::<W>::zero();
        let q = num.divmod(&den, &mut u);
        let mut ns = self.shl(t).wrapping_add(&q);
        let mut pos = u.shl(t).bit_or(&a0);
        let qq = q.wrapping_mul(&q);
        if pos < qq {
            ns = ns.wrapping_sub(&one);
            pos = pos.wrapping_add(&ns).wrapping_add(&ns).wrapping_add(&one);
            assert(!(pos < qq), "isqrt_rem: one correction settles the root");
        }
        *self = ns;
        *r = pos.wrapping_sub(&qq);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> {
    /// Returns the total encoded bit width (`1 + E + F`).
    pub const fn bits() usize {
        return 1 + E + F;
    }

    /// Returns the significand precision including the implicit leading bit (`F + 1`).
    pub const fn precision() usize {
        return F + 1;
    }

    const fn bias() i64 {
        static_assert(E >= 2, "a float format needs at least 2 exponent bits");
        static_assert(E <= 30, "exponent fields past 30 bits serve no format and overflow the bias math");
        static_assert(F >= 1, "a float format needs at least 1 fraction bit");
        return (1i64 << (E - 1) as i64) - 1;
    }

    const fn emax() i64 {
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            return Float::<E, F, FAMILY>::bias() + 1;
        }
        return Float::<E, F, FAMILY>::bias();
    }

    const fn emin() i64 {
        return 1 - Float::<E, F, FAMILY>::bias();
    }

    const fn exp_field_max() u64 {
        return (1u64 << E as u64) - 1;
    }

    /// Returns the raw packed bit encoding as `UInt<{1 + E + F}>`.
    pub const fn to_raw(self: &Float<E, F, FAMILY>) UInt<{1 + E + F}> {
        return self.bits;
    }

    /// Constructs a `Float` directly from its raw bit encoding.
    pub const fn from_raw(b: UInt<{1 + E + F}>) Float<E, F, FAMILY> {
        return Float::<E, F, FAMILY> { bits: b };
    }

    fn native() bool {
        return E == 15 && F == 112 && FAMILY == FloatFamily::FF_IEEE && unsafe sc_has_f128() != 0;
    }

    const fn by_f32() bool {
        return FAMILY == FloatFamily::FF_IEEE && E <= 7 && 2 * F + 4 <= 24;
    }

    const fn half() bool {
        return E == 5 && F == 10 && FAMILY == FloatFamily::FF_IEEE && unsafe sc_has_f16() != 0;
    }

    fn in_f32(self: &Float<E, F, FAMILY>) f32 {
        if Float::<E, F, FAMILY>::half() {
            return unsafe sc_f16_to_f32(self.bits.to_u64() as u16);
        }
        return f32_from_bits(self.widen_f32_bits());
    }

    fn of_f32(v: f32) Float<E, F, FAMILY> {
        if Float::<E, F, FAMILY>::half() {
            let h = unsafe sc_f32_to_f16(v);
            if (h & 0x7FFF) > 0x7C00 {
                return Float::<E, F, FAMILY>::nan();
            }
            let mut b = UInt::<{1 + E + F}>::zero();
            b.set_limb(0, h);
            return Float::<E, F, FAMILY> { bits: b };
        }
        if (f32_bits(v) & 0x7FFFFFFF) > 0x7F800000 {
            return Float::<E, F, FAMILY>::nan();
        }
        return Float::<E, F, FAMILY>::from_f32(v);
    }

    fn native_op(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>, op: u32) Float<E, F, FAMILY> {
        let al = self.bits.limb(0);
        let ah = self.bits.limb(1);
        let bl = other.bits.limb(0);
        let bh = other.bits.limb(1);
        let mut lo: u64 = 0;
        let mut hi: u64 = 0;
        if op == 0 {
            unsafe sc_f128_add(al, ah, bl, bh, &mut lo, &mut hi);
        } else if op == 1 {
            unsafe sc_f128_mul(al, ah, bl, bh, &mut lo, &mut hi);
        } else {
            unsafe sc_f128_div(al, ah, bl, bh, &mut lo, &mut hi);
        }
        let mut b = UInt::<{1 + E + F}>::zero();
        b.set_limb(0, lo);
        b.set_limb(1, hi);
        let r = Float::<E, F, FAMILY> { bits: b };
        if r.is_nan() {
            return Float::<E, F, FAMILY>::nan();
        }
        return r;
    }

    const fn sign(self: &Float<E, F, FAMILY>) bool {
        return self.bits.bit(E + F);
    }

    const fn exp_field(self: &Float<E, F, FAMILY>) u64 {
        return self.bits.shr(F).to_u64() & Float::<E, F, FAMILY>::exp_field_max();
    }

    const fn frac_field(self: &Float<E, F, FAMILY>) UInt<{1 + E + F}> {
        let m = UInt::<{1 + E + F}>::max().shr(1 + E);
        return self.bits.bit_and(&m);
    }

    const fn pack(negative: bool, ebits: u64, frac: &UInt<{1 + E + F}>) Float<E, F, FAMILY> {
        let mut b = UInt::<{1 + E + F}>::from_u64(ebits).shl(F).bit_or(frac);
        if negative {
            let s = UInt::<{1 + E + F}>::one().shl(E + F);
            b = b.bit_or(&s);
        }
        return Float::<E, F, FAMILY> { bits: b };
    }

    /// Returns positive zero (`+0.0`).
    pub const fn zero() Float<E, F, FAMILY> {
        return Float::<E, F, FAMILY> { bits: UInt::<{1 + E + F}>::zero() };
    }

    /// Returns negative zero (`-0.0`).
    pub const fn neg_zero() Float<E, F, FAMILY> {
        let z = UInt::<{1 + E + F}>::zero();
        return Float::<E, F, FAMILY>::pack(true, 0, &z);
    }

    /// Returns `1.0`.
    pub const fn one() Float<E, F, FAMILY> {
        let z = UInt::<{1 + E + F}>::zero();
        return Float::<E, F, FAMILY>::pack(false, Float::<E, F, FAMILY>::bias() as u64, &z);
    }

    /// Returns `+inf` (or `-inf` when `negative` is `true`).
    ///
    /// Panics: for `FINITE_ONLY` formats, which have no infinity encoding.
    pub const fn infinity(negative: bool) Float<E, F, FAMILY> {
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            panic("a FINITE_ONLY float format has no infinity");
        }
        let z = UInt::<{1 + E + F}>::zero();
        return Float::<E, F, FAMILY>::pack(negative, Float::<E, F, FAMILY>::exp_field_max(), &z);
    }

    /// Returns the canonical quiet NaN (all-ones encoding for `FINITE_ONLY`).
    pub const fn nan() Float<E, F, FAMILY> {
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            let fr = UInt::<{1 + E + F}>::max().shr(1 + E);
            return Float::<E, F, FAMILY>::pack(false, Float::<E, F, FAMILY>::exp_field_max(), &fr);
        }
        let q = UInt::<{1 + E + F}>::one().shl(F - 1);
        return Float::<E, F, FAMILY>::pack(false, Float::<E, F, FAMILY>::exp_field_max(), &q);
    }

    /// Returns the largest finite value with the requested sign.
    pub fn max_finite(negative: bool) Float<E, F, FAMILY> {
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            let one = UInt::<{1 + E + F}>::one();
            let fr = UInt::<{1 + E + F}>::max().shr(1 + E).wrapping_sub(&one);
            return Float::<E, F, FAMILY>::pack(negative, Float::<E, F, FAMILY>::exp_field_max(), &fr);
        }
        let fr = UInt::<{1 + E + F}>::max().shr(1 + E);
        return Float::<E, F, FAMILY>::pack(negative, Float::<E, F, FAMILY>::exp_field_max() - 1, &fr);
    }

    fn overflow_result(negative: bool) Float<E, F, FAMILY> {
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            return Float::<E, F, FAMILY>::max_finite(negative);
        }
        return Float::<E, F, FAMILY>::infinity(negative);
    }

    /// Returns the smallest positive non-zero value (least positive subnormal).
    pub const fn min_positive() Float<E, F, FAMILY> {
        let fr = UInt::<{1 + E + F}>::one();
        return Float::<E, F, FAMILY>::pack(false, 0, &fr);
    }

    /// Classifies `self` into its [`FpClass`] from its bit encoding.
    pub const fn classify(self: &Float<E, F, FAMILY>) FpClass {
        let eb = self.exp_field();
        let fz = self.frac_field().is_zero();
        if eb == 0 {
            if fz {
                return FP_ZERO;
            }
            return FP_SUBNORMAL;
        }
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            if self.is_nan() {
                return FP_NAN;
            }
            return FP_NORMAL;
        }
        if eb == Float::<E, F, FAMILY>::exp_field_max() {
            if fz {
                return FP_INFINITE;
            }
            return FP_NAN;
        }
        return FP_NORMAL;
    }

    /// Returns `true` if `self` encodes NaN.
    pub const fn is_nan(self: &Float<E, F, FAMILY>) bool {
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            let fm = UInt::<{1 + E + F}>::max().shr(1 + E);
            return self.exp_field() == Float::<E, F, FAMILY>::exp_field_max() && self.frac_field() == fm;
        }
        return self.exp_field() == Float::<E, F, FAMILY>::exp_field_max() && !self.frac_field().is_zero();
    }

    /// Returns `true` if `self` encodes `+inf` or `-inf` (always `false` for `FINITE_ONLY`).
    pub const fn is_infinite(self: &Float<E, F, FAMILY>) bool {
        if FAMILY == FloatFamily::FF_FINITE_ONLY {
            return false;
        }
        return self.exp_field() == Float::<E, F, FAMILY>::exp_field_max() && self.frac_field().is_zero();
    }

    /// Returns `true` if `self` is `+0.0` or `-0.0`.
    pub const fn is_zero(self: &Float<E, F, FAMILY>) bool {
        return self.exp_field() == 0 && self.frac_field().is_zero();
    }

    /// Returns `true` if `self` is neither NaN nor infinite.
    pub const fn is_finite(self: &Float<E, F, FAMILY>) bool {
        return !self.is_nan() && !self.is_infinite();
    }

    /// Returns `true` if the sign bit is set (including `-0.0` and negative NaN).
    pub const fn is_negative(self: &Float<E, F, FAMILY>) bool {
        return self.sign();
    }

    /// Returns `self` with its sign bit flipped.
    pub const fn neg(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        let s = UInt::<{1 + E + F}>::one().shl(E + F);
        return Float::<E, F, FAMILY> { bits: self.bits.bit_xor(&s) };
    }

    /// Returns `self` with its sign bit cleared.
    pub const fn abs(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        let m = UInt::<{1 + E + F}>::max().shr(1);
        return Float::<E, F, FAMILY> { bits: self.bits.bit_and(&m) };
    }

    const fn decode_sig3(self: &Float<E, F, FAMILY>, exp_out: &mut i64) UInt<{F + 8}> {
        let eb = self.exp_field();
        let fr = self.frac_field();
        let mut sig = UInt::<{F + 8}>::zero();
        let mut i: usize = 0;
        while i * 64 < F + 1 {
            sig.set_limb(i, fr.limb(i));
            i = i + 1;
        }
        if unlikely(eb == 0) {
            let mut e = Float::<E, F, FAMILY>::emin();
            let sh = F + 1 - sig.bit_length();
            sig = sig.shl(sh);
            e = e - sh as i64;
            *exp_out = e;
            return sig.shl(3);
        }
        let top = UInt::<{F + 8}>::one().shl(F);
        sig = sig.bit_or(&top);
        *exp_out = eb as i64 - Float::<E, F, FAMILY>::bias();
        return sig.shl(3);
    }

    fn round_pack(negative: bool, exp0: i64, sig0: UInt<{F + 8}>) Float<E, F, FAMILY> {
        let mut exp = exp0;
        let mut sig3 = sig0;
        if unlikely(sig3.is_zero()) {
            if negative {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        if unlikely(exp < Float::<E, F, FAMILY>::emin()) {
            let mut sh = (Float::<E, F, FAMILY>::emin() - exp) as usize;
            if sh > F + 5 {
                sh = F + 5;
            }
            let kept = sig3.shr(sh);
            let back = kept.shl(sh);
            let mut j = kept;
            if !(back == sig3) {
                let one = UInt::<{F + 8}>::one();
                j = kept.bit_or(&one);
            }
            sig3 = j;
            exp = Float::<E, F, FAMILY>::emin();
        }
        let grs = sig3.to_u64() & 7;
        let mut keep = sig3.shr(3);
        let up = grs > 4 || grs == 4 && (keep.to_u64() & 1) == 1;
        if up {
            let one = UInt::<{F + 8}>::one();
            keep = keep.wrapping_add(&one);
        }
        if unlikely(keep.bit(F + 1)) {
            keep = keep.shr(1);
            exp = exp + 1;
        }
        if unlikely(exp > Float::<E, F, FAMILY>::emax()) {
            return Float::<E, F, FAMILY>::overflow_result(negative);
        }
        if FAMILY == FloatFamily::FF_FINITE_ONLY && exp == Float::<E, F, FAMILY>::emax() {
            let one8 = UInt::<{F + 8}>::one();
            let full = one8.shl(F + 1).wrapping_sub(&one8);
            if keep == full {
                return Float::<E, F, FAMILY>::max_finite(negative);
            }
        }
        let mut ebits: u64 = 0;
        if keep.bit(F) {
            ebits = (exp + Float::<E, F, FAMILY>::bias()) as u64;
        }
        let one8 = UInt::<{F + 8}>::one();
        let fm = one8.shl(F).wrapping_sub(&one8);
        let fr8 = keep.bit_and(&fm);
        let mut fr = UInt::<{1 + E + F}>::zero();
        let mut i: usize = 0;
        while i * 64 < F + 1 {
            fr.set_limb(i, fr8.limb(i));
            i = i + 1;
        }
        return Float::<E, F, FAMILY>::pack(negative, ebits, &fr);
    }

    const fn shr_jam(v: &UInt<{F + 8}>, sh: usize) UInt<{F + 8}> {
        if sh == 0 {
            return *v;
        }
        if unlikely(sh >= F + 8) {
            if v.is_zero() {
                return UInt::<{F + 8}>::zero();
            }
            return UInt::<{F + 8}>::one();
        }
        let kept = v.shr(sh);
        let back = kept.shl(sh);
        if back == *v {
            return kept;
        }
        let one = UInt::<{F + 8}>::one();
        return kept.bit_or(&one);
    }

    /// Converts `v` from another `Float` format into this format with a single nearest-even rounding.
    pub fn convert<const E2: usize, const F2: usize, const FAM2: FloatFamily>(v: &Float<E2, F2, FAM2>) Float<
        E,
        F,
        FAMILY
    > {
        if v.is_nan() {
            return Float::<E, F, FAMILY>::nan();
        }
        if v.is_infinite() {
            return Float::<E, F, FAMILY>::overflow_result(v.is_negative());
        }
        if v.is_zero() {
            if v.is_negative() {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        let mut e: i64 = 0;
        let s3 = v.decode_sig3(&mut e);
        let mut sig = UInt::<{F + 8}>::zero();
        if F2 <= F {
            let mut i: usize = 0;
            while i * 64 < F2 + 8 {
                sig.set_limb(i, s3.limb(i));
                i = i + 1;
            }
            sig = sig.shl(F - F2);
        } else {
            let red = Float::<E2, F2, FAM2>::shr_jam(&s3, F2 - F);
            let mut i: usize = 0;
            while i * 64 < F + 8 {
                sig.set_limb(i, red.limb(i));
                i = i + 1;
            }
        }
        return Float::<E, F, FAMILY>::round_pack(v.is_negative(), e, sig);
    }

    /// Returns the correctly rounded square root of `self`.
    pub fn sqrt(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if Float::<E, F, FAMILY>::by_f32() {
            return Float::<E, F, FAMILY>::of_f32(self.in_f32().sqrt());
        }
        if self.is_nan() {
            return Float::<E, F, FAMILY>::nan();
        }
        if self.is_zero() {
            return *self;
        }
        if self.is_negative() {
            return Float::<E, F, FAMILY>::nan();
        }
        if self.is_infinite() {
            return *self;
        }
        let mut e: i64 = 0;
        let s3 = self.decode_sig3(&mut e);
        let sig1 = s3.shr(3);
        let mut k: usize = F + 4;
        if (e - F as i64 - k as i64) % 2 != 0 {
            k = k + 1;
        }
        let mut a = UInt::<{2 * F + 16}>::zero();
        let mut i: usize = 0;
        while i * 64 < F + 8 {
            a.set_limb(i, sig1.limb(i));
            i = i + 1;
        }
        a = a.shl(k);
        let mut sig = UInt::<{F + 8}>::zero();
        if 2 * F + 16 <= 64 {
            let mut r64: u64 = 0;
            let s64 = isqrt_u64(a.limb(0), &mut r64);
            sig = UInt::<{F + 8}>::from_u64(s64).shl(1);
            if r64 != 0 {
                let one8 = UInt::<{F + 8}>::one();
                sig = sig.bit_or(&one8);
            }
        } else {
            let mut num = UInt::<{2 * F + 16}>::zero();
            let res = a.isqrt_rem(&mut num);
            i = 0;
            while i * 64 < F + 8 {
                sig.set_limb(i, res.limb(i));
                i = i + 1;
            }
            sig = sig.shl(1);
            if !num.is_zero() {
                let one8 = UInt::<{F + 8}>::one();
                sig = sig.bit_or(&one8);
            }
        }
        let q = (e - F as i64 - k as i64) / 2;
        return Float::<E, F, FAMILY>::round_pack(false, q + F as i64 + 2, sig);
    }

    /// Computes `self * b + c` with a single nearest-even rounding.
    pub fn fma(self: &Float<E, F, FAMILY>, b: &Float<E, F, FAMILY>, c: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        // 1. Handle IEEE-754 special operands (NaN, infinities, signed zeros).
        if unlikely(self.is_nan() || b.is_nan() || c.is_nan()) {
            return Float::<E, F, FAMILY>::nan();
        }
        let ps = self.sign() != b.sign();
        if unlikely(self.is_infinite() || b.is_infinite()) {
            if self.is_zero() || b.is_zero() {
                return Float::<E, F, FAMILY>::nan();
            }
            if c.is_infinite() && c.sign() != ps {
                return Float::<E, F, FAMILY>::nan();
            }
            return Float::<E, F, FAMILY>::infinity(ps);
        }
        if unlikely(c.is_infinite()) {
            return *c;
        }
        if unlikely(self.is_zero() || b.is_zero()) {
            if c.is_zero() {
                if ps && c.sign() {
                    return Float::<E, F, FAMILY>::neg_zero();
                }
                return Float::<E, F, FAMILY>::zero();
            }
            return *c;
        }
        // 2. Compute exact `4*F + 40`-bit product `a * b` shifted to leave room for sticky alignment.
        let mut ea: i64 = 0;
        let mut eb: i64 = 0;
        let sa = self.decode_sig3(&mut ea).shr(3);
        let sb = b.decode_sig3(&mut eb).shr(3);
        let mut wa = UInt::<{4 * F + 40}>::zero();
        let mut wb = UInt::<{4 * F + 40}>::zero();
        let mut i: usize = 0;
        while i * 64 < F + 8 {
            wa.set_limb(i, sa.limb(i));
            wb.set_limb(i, sb.limb(i));
            i = i + 1;
        }
        let prod = wa.wrapping_mul(&wb).shl(F + 8);
        let ep = ea + eb - 2 * F as i64 - (F as i64 + 8);
        if unlikely(c.is_zero()) {
            let bl0 = prod.bit_length();
            let red0 = Float::<E, F, FAMILY>::grid_to_sig3(&prod, bl0);
            return Float::<E, F, FAMILY>::round_pack(ps, ep + bl0 as i64 - 1, red0);
        }
        // 3. Align addend `c` onto the product grid (recording shifted-out bits in `jam`), combine signs, and round once.
        let mut ec: i64 = 0;
        let sc = c.decode_sig3(&mut ec).shr(3);
        let cs = c.sign();
        let d = ec - F as i64 - ep;
        if d > 3 * F as i64 + 39 {
            let mut s3c = c.decode_sig3(&mut ec);
            let one8 = UInt::<{F + 8}>::one();
            s3c = s3c.bit_or(&one8);
            return Float::<E, F, FAMILY>::round_pack(cs, ec, s3c);
        }
        let mut wc = UInt::<{4 * F + 40}>::zero();
        i = 0;
        while i * 64 < F + 8 {
            wc.set_limb(i, sc.limb(i));
            i = i + 1;
        }
        let mut jam = false;
        if d >= 0 {
            wc = wc.shl(d as usize);
        } else {
            let sh = (0 - d) as usize;
            let kept = wc.shr(sh);
            let back = kept.shl(sh);
            if !(back == wc) {
                jam = true;
            }
            wc = kept;
        }
        let mut sum = UInt::<{4 * F + 40}>::zero();
        let mut neg = ps;
        if ps == cs {
            sum = prod.wrapping_add(&wc);
        } else if !(prod < wc) {
            sum = prod.wrapping_sub(&wc);
            if jam {
                let one = UInt::<{4 * F + 40}>::one();
                sum = sum.wrapping_sub(&one);
            }
        } else {
            sum = wc.wrapping_sub(&prod);
            neg = cs;
        }
        if sum.is_zero() && !jam {
            if ps && cs {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        let bl = sum.bit_length();
        let mut red = Float::<E, F, FAMILY>::grid_to_sig3(&sum, bl);
        if jam {
            let one8 = UInt::<{F + 8}>::one();
            red = red.bit_or(&one8);
        }
        return Float::<E, F, FAMILY>::round_pack(neg, ep + bl as i64 - 1, red);
    }

    const fn grid_to_sig3(w: &UInt<{4 * F + 40}>, bl: usize) UInt<{F + 8}> {
        let mut sig = UInt::<{F + 8}>::zero();
        if bl <= F + 4 {
            let mut i: usize = 0;
            while i * 64 < F + 8 {
                sig.set_limb(i, w.limb(i));
                i = i + 1;
            }
            return sig.shl(F + 4 - bl);
        }
        let sh = bl - (F + 4);
        let kept = w.shr(sh);
        let back = kept.shl(sh);
        let mut i: usize = 0;
        while i * 64 < F + 8 {
            sig.set_limb(i, kept.limb(i));
            i = i + 1;
        }
        if !(back == *w) {
            let one8 = UInt::<{F + 8}>::one();
            sig = sig.bit_or(&one8);
        }
        return sig;
    }

    /// Returns the decimal digit count required to round-trip this format (`ceil(precision * log10(2)) + 1`).
    pub const fn decimal_digits() usize {
        return (F + 1) * 30103 / 100000 + 2;
    }

    fn to_string_wide<const EW: usize>(self: &Float<E, F, FAMILY>) String {
        if self.is_nan() {
            return String::from_str("nan");
        }
        let mut out = String::new();
        if self.is_negative() {
            out.push_str("-");
        }
        if self.is_infinite() {
            out.push_str("inf");
            return out;
        }
        if self.is_zero() {
            out.push_str("0");
            return out;
        }
        let a = self.abs();
        let mut w = Float::<EW, {F + 96}, IEEE>::convert(&a);
        let ten = Float::<EW, {F + 96}, IEEE>::from_f64(10.0);
        let one = Float::<EW, {F + 96}, IEEE>::one();
        let mut eb: i64 = 0;
        let _ = w.decode_sig3(&mut eb);
        let mut d10 = eb * 30103 / 100000;
        let mag = if d10 < 0 {
            (0 - d10) as u64
        } else {
            d10 as u64
        };
        let scale = Float::<EW, {F + 96}, IEEE>::pow10_wide(mag);
        if d10 >= 0 {
            w = w / scale;
        } else {
            w = w * scale;
        }
        while !w.ieee_lt(&ten) {
            w = w / ten;
            d10 = d10 + 1;
        }
        while w.ieee_lt(&one) {
            w = w * ten;
            d10 = d10 - 1;
        }
        let p = Float::<E, F, FAMILY>::decimal_digits();
        let mut whole = UInt::<{F + 96}>::zero();
        let scaled = w * Float::<EW, {F + 96}, IEEE>::pow10_wide(p as u64);
        scaled.to_uint(&mut whole);
        let owned = whole.to_string();
        let text = owned.as_str();
        if text.len() > p + 1 {
            d10 = d10 + 1;
        }
        let mut digits = Vector::<u8>::new();
        let mut i: usize = 0;
        while i <= p {
            digits.push(text.byte_at(i) - b'0');
            i = i + 1;
        }
        if digits[p] >= 5 {
            let mut j = p;
            loop {
                if j == 0 {
                    digits.set(0, 1);
                    d10 = d10 + 1;
                    break;
                }
                j = j - 1;
                if digits[j] == 9 {
                    digits.set(j, 0);
                } else {
                    digits.set(j, digits[j] + 1);
                    break;
                }
            }
        }
        let mut last = p;
        while last > 1 && digits[last - 1] == 0 {
            last = last - 1;
        }
        out.push_byte(b'0' + digits[0]);
        if last > 1 {
            out.push_str(".");
            i = 1;
            while i < last {
                out.push_byte(b'0' + digits[i]);
                i = i + 1;
            }
        }
        out.push_str("e");
        if d10 >= 0 {
            out.push_str("+");
        } else {
            out.push_str("-");
            d10 = 0 - d10;
        }
        out.push_u64(d10 as u64);
        return out;
    }

    /// Formats `self` in scientific notation (`-d.dddde+dd`, `nan`, `inf`, `-inf`, `0`, `-0`).
    ///
    /// Note: intentionally an inherent method rather than a `Format` conformance to avoid recursive format-width instantiation.
    pub fn to_string(self: &Float<E, F, FAMILY>) String {
        static_assert(E <= 28, "decimal text runs in a format at least two exponent bits wider; cap E at 28");
        if E < 18 {
            return self.to_string_wide::<20>();
        }
        return self.to_string_wide::<{E + 2}>();
    }

    /// Parses `[-]ddd[.ddd][e[+-]ddd]`, `nan`, `inf`, or `-inf`, returning `None` on malformed input.
    ///
    /// For `FINITE_ONLY` formats, `inf` and overflow saturate to `max_finite`.
    pub fn from_str(s: str) Option<Float<E, F, FAMILY>> {
        static_assert(E <= 28, "decimal text runs in a format at least two exponent bits wider; cap E at 28");
        if E < 18 {
            return Float::<E, F, FAMILY>::from_str_wide::<20>(s);
        }
        return Float::<E, F, FAMILY>::from_str_wide::<{E + 2}>(s);
    }

    // Parse decimal text into `Float<E, F, FAMILY>` using an extended `EW`-bit exponent / `F + 96`-bit
    // significand IEEE intermediate so decimal scaling rounds cleanly into the target format.
    fn from_str_wide<const EW: usize>(s: str) Option<Float<E, F, FAMILY>> {
        // 1. Parse optional sign and special literals (`nan`, `inf`).
        let n = s.len();
        let mut i: usize = 0;
        let mut negv = false;
        if i < n && (s[i] == b'-' || s[i] == b'+') {
            negv = s[i] == b'-';
            i = i + 1;
        }
        if n - i == 3 {
            if s[i] == b'n' && s[i + 1] == b'a' && s[i + 2] == b'n' {
                return Some(Float::<E, F, FAMILY>::nan());
            }
            if s[i] == b'i' && s[i + 1] == b'n' && s[i + 2] == b'f' {
                return Some(Float::<E, F, FAMILY>::overflow_result(negv));
            }
        }
        // 2. Accumulate significant mantissa digits into `digs` in 19-digit chunks, adjusting `exp_adj`.
        let mut digs = UInt::<{F + 96}>::zero();
        let mut chunk: u64 = 0;
        let mut scale: u64 = 1;
        let maxd = Float::<E, F, FAMILY>::decimal_digits() + 10;
        let mut nsig: usize = 0;
        let mut exp_adj: i64 = 0;
        let mut any = false;
        let mut seen_dot = false;
        while i < n {
            let ch = s[i];
            if ch == b'.' {
                if seen_dot {
                    return None;
                }
                seen_dot = true;
                i = i + 1;
                continue;
            }
            if ch < b'0' || ch > b'9' {
                break;
            }
            any = true;
            if nsig < maxd {
                chunk = chunk * 10 + (ch - b'0') as u64;
                scale = scale * 10;
                if scale == 10000000000000000000 {
                    digs = Float::<E, F, FAMILY>::fold_digits(&digs, scale, chunk);
                    chunk = 0;
                    scale = 1;
                }
                if nsig > 0 || ch != b'0' {
                    nsig = nsig + 1;
                }
                if seen_dot {
                    exp_adj = exp_adj - 1;
                }
            } else if !seen_dot {
                exp_adj = exp_adj + 1;
            }
            i = i + 1;
        }
        digs = Float::<E, F, FAMILY>::fold_digits(&digs, scale, chunk);
        if !any {
            return None;
        }
        // 3. Parse optional decimal exponent and scale `digs` by `10^(e10 + exp_adj)` in wide precision.
        let mut e10: i64 = 0;
        if i < n && (s[i] == b'e' || s[i] == b'E') {
            i = i + 1;
            let mut nege = false;
            if i < n && (s[i] == b'-' || s[i] == b'+') {
                nege = s[i] == b'-';
                i = i + 1;
            }
            if i >= n {
                return None;
            }
            while i < n {
                let ch = s[i];
                if ch < b'0' || ch > b'9' {
                    return None;
                }
                if e10 < 100000000 {
                    e10 = e10 * 10 + (ch - b'0') as i64;
                }
                i = i + 1;
            }
            if nege {
                e10 = 0 - e10;
            }
        }
        if i != n {
            return None;
        }
        if digs.is_zero() {
            if negv {
                return Some(Float::<E, F, FAMILY>::neg_zero());
            }
            return Some(Float::<E, F, FAMILY>::zero());
        }
        let total = e10 + exp_adj;
        let mag = if total < 0 {
            (0 - total) as u64
        } else {
            total as u64
        };
        let p10 = Float::<EW, {F + 96}, IEEE>::pow10_wide(mag);
        let mut acc = Float::<EW, {F + 96}, IEEE>::from_uint(&digs);
        if total >= 0 {
            acc = acc * p10;
        } else {
            acc = acc / p10;
        }
        let mut r = Float::<E, F, FAMILY>::convert(&acc);
        if negv {
            r = r.neg();
        }
        return Some(r);
    }

    fn fold_digits(digs: &UInt<{F + 96}>, scale: u64, chunk: u64) UInt<{F + 96}> {
        let m = UInt::<{F + 96}>::from_u64(scale);
        let c = UInt::<{F + 96}>::from_u64(chunk);
        return digs.wrapping_mul(&m).wrapping_add(&c);
    }

    fn pow10_wide(k: u64) Float<E, F, FAMILY> {
        let mut base = Float::<E, F, FAMILY>::from_f64(10.0);
        let mut r = Float::<E, F, FAMILY>::one();
        let mut kk = k;
        while kk != 0 {
            if (kk & 1) == 1 {
                r = r * base;
            }
            kk = kk >> 1;
            if kk != 0 {
                base = base * base;
            }
        }
        return r;
    }

    /// IEEE 754 equality (`NaN != NaN`, `-0.0 == +0.0`).
    pub const fn ieee_eq(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) bool {
        if self.is_nan() || other.is_nan() {
            return false;
        }
        if self.is_zero() && other.is_zero() {
            return true;
        }
        return self.bits == other.bits;
    }

    /// IEEE 754 less-than (returns `false` if either operand is NaN).
    pub const fn ieee_lt(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) bool {
        if self.is_nan() || other.is_nan() {
            return false;
        }
        if self.is_zero() && other.is_zero() {
            return false;
        }
        let sn = self.sign();
        let on = other.sign();
        if sn != on {
            return sn;
        }
        if sn {
            return other.bits < self.bits;
        }
        return self.bits < other.bits;
    }

    /// IEEE 754 less-than-or-equal (returns `false` if either operand is NaN).
    pub const fn ieee_le(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) bool {
        return self.ieee_lt(other) || self.ieee_eq(other);
    }

    /// Converts a hardware `f64` to this format, rounding to nearest even.
    pub fn from_f64(v: f64) Float<E, F, FAMILY> {
        let vb = f64_bits(v);
        return Float::<E, F, FAMILY>::from_scalar_parts(
            vb >> 63 != 0,
            (vb >> 52 & 0x7FF) as i64,
            vb & 0xFFFFFFFFFFFFF,
            11,
            52,
        );
    }

    /// Converts a hardware `f32` to this format, rounding to nearest even.
    pub fn from_f32(v: f32) Float<E, F, FAMILY> {
        let vb = f32_bits(v) as u64;
        return Float::<E, F, FAMILY>::from_scalar_parts(vb >> 31 != 0, (vb >> 23 & 0xFF) as i64, vb & 0x7FFFFF, 8, 23);
    }

    fn from_scalar_parts(negative: bool, ebits: i64, frac: u64, se: usize, sf: usize) Float<E, F, FAMILY> {
        let emax_src = (1i64 << se as i64) - 1;
        let bias_src = (1i64 << (se - 1) as i64) - 1;
        if ebits == emax_src {
            if frac == 0 {
                return Float::<E, F, FAMILY>::overflow_result(negative);
            }
            return Float::<E, F, FAMILY>::nan();
        }
        if ebits == 0 && frac == 0 {
            if negative {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        let mut sig64 = frac;
        let mut e: i64 = 0;
        if ebits == 0 {
            e = 1 - bias_src;
        } else {
            sig64 = sig64 | 1u64 << sf as u64;
            e = ebits - bias_src;
        }
        let top = 63 - sig64.leading_zeros() as i64;
        let ebit = e + (top - sf as i64);
        let mut sig = UInt::<{F + 8}>::zero();
        if top as usize <= F + 3 {
            sig = UInt::<{F + 8}>::from_u64(sig64).shl(F + 3 - top as usize);
        } else {
            let sh = top as usize - (F + 3);
            let kept = sig64 >> sh as u64;
            let jam = kept << sh as u64 != sig64;
            sig = UInt::<{F + 8}>::from_u64(kept);
            if jam {
                let one = UInt::<{F + 8}>::one();
                sig = sig.bit_or(&one);
            }
        }
        return Float::<E, F, FAMILY>::round_pack(negative, ebit, sig);
    }

    /// Converts `self` to the nearest `f64`.
    pub const fn to_f64(self: &Float<E, F, FAMILY>) f64 {
        if Float::<E, F, FAMILY>::widens(11, 52) {
            return f64_from_bits(self.widen_f64_bits());
        }
        return f64_from_bits(self.to_scalar_bits(11, 52));
    }

    /// Converts `self` to the nearest `f32`.
    pub const fn to_f32(self: &Float<E, F, FAMILY>) f32 {
        if Float::<E, F, FAMILY>::widens(8, 23) {
            return f32_from_bits(self.widen_f32_bits());
        }
        return f32_from_bits(self.to_scalar_bits(8, 23) as u32);
    }

    const fn widens(de: usize, df: usize) bool {
        return FAMILY == FloatFamily::FF_IEEE && E <= de && F <= df;
    }

    const fn widen_f64_bits(self: &Float<E, F, FAMILY>) u64 {
        let r = self.bits.to_u64();
        let mag = r & (1u64 << (E + F) as u64) - 1;
        let inf = Float::<E, F, FAMILY>::exp_field_max() << F as u64;
        let mut v = 0x7FF0000000000000u64 | (mag != inf) as u64 << 51;
        if mag < inf {
            let scale = f64_from_bits((2046 - Float::<E, F, FAMILY>::bias()) as u64 << 52);
            v = f64_bits(f64_from_bits(mag << (52 - F) as u64) * scale);
        }
        return r >> (E + F) as u64 << 63 | v;
    }

    const fn widen_f32_bits(self: &Float<E, F, FAMILY>) u32 {
        let r = self.bits.to_u64() as u32;
        let mag = r & (1u32 << (E + F) as u32) - 1;
        let inf = (Float::<E, F, FAMILY>::exp_field_max() << F as u64) as u32;
        let mut v = 0x7F800000u32 | (mag != inf) as u32 << 22;
        if mag < inf {
            let scale = f32_from_bits((254 - Float::<E, F, FAMILY>::bias()) as u32 << 23);
            v = f32_bits(f32_from_bits(mag << (23 - F) as u32) * scale);
        }
        return r >> (E + F) as u32 << 31 | v;
    }

    const fn to_scalar_bits(self: &Float<E, F, FAMILY>, de: usize, df: usize) u64 {
        let sbit = if self.sign() {
            1u64 << (de + df) as u64
        } else {
            0u64
        };
        let emax_dst = (1u64 << de as u64) - 1;
        if self.is_nan() {
            return sbit | emax_dst << df as u64 | 1u64 << (df - 1) as u64;
        }
        if self.is_infinite() {
            return sbit | emax_dst << df as u64;
        }
        if self.is_zero() {
            return sbit;
        }
        let mut e: i64 = 0;
        let sig3 = self.decode_sig3(&mut e);
        let bl = F + 4;
        let mut kept: u64 = 0;
        let mut jam = false;
        if bl <= df + 4 {
            kept = sig3.to_u64() << (df + 4 - bl) as u64;
        } else {
            let sh = bl - (df + 4);
            let k = sig3.shr(sh);
            let back = k.shl(sh);
            kept = k.to_u64();
            if !(back == sig3) {
                jam = true;
            }
        }
        if jam {
            kept = kept | 1;
        }
        let bias_dst = (1i64 << (de - 1) as i64) - 1;
        let emin_dst = 1 - bias_dst;
        if e < emin_dst {
            let mut sh2 = (emin_dst - e) as u64;
            if sh2 > (df + 5) as u64 {
                sh2 = (df + 5) as u64;
            }
            let low = kept & (1u64 << sh2) - 1;
            kept = kept >> sh2;
            if low != 0 {
                kept = kept | 1;
            }
            e = emin_dst;
        }
        let grs = kept & 7;
        let mut k2 = kept >> 3;
        if grs > 4 || grs == 4 && (k2 & 1) == 1 {
            k2 = k2 + 1;
        }
        if k2 >> (df + 1) as u64 != 0 {
            k2 = k2 >> 1;
            e = e + 1;
        }
        if e > bias_dst {
            return sbit | emax_dst << df as u64;
        }
        let mut ebits: u64 = 0;
        if k2 >> df as u64 != 0 {
            ebits = (e + bias_dst) as u64;
        }
        return sbit | ebits << df as u64 | k2 & (1u64 << df as u64) - 1;
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> {
    /// Rounds `self` toward zero to an integral value.
    pub const fn trunc(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if self.is_nan() || self.is_infinite() {
            return *self;
        }
        let eb = self.exp_field();
        let e = eb as i64 - Float::<E, F, FAMILY>::bias();
        if eb == 0 || e < 0 {
            if self.sign() {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        if e >= F as i64 {
            return *self;
        }
        let drop = (F as i64 - e) as usize;
        return Float::<E, F, FAMILY>::from_raw(self.to_raw().shr(drop).shl(drop));
    }

    /// Rounds `self` downward toward negative infinity to an integral value.
    pub fn floor(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        let t = self.trunc();
        if self.sign() && !(t.to_raw() == self.to_raw()) {
            let one = Float::<E, F, FAMILY>::one();
            return t.sub(&one);
        }
        return t;
    }

    /// Rounds `self` upward toward positive infinity to an integral value.
    pub fn ceil(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        let t = self.trunc();
        if !self.sign() && !(t.to_raw() == self.to_raw()) {
            let one = Float::<E, F, FAMILY>::one();
            return t.add(&one);
        }
        return t;
    }

    const fn round_parts(self: &Float<E, F, FAMILY>, half: &mut bool, rest: &mut bool, odd: &mut bool) i64 {
        let mut e: i64 = 0;
        let sig = self.decode_sig3(&mut e).shr(3);
        *half = false;
        *rest = false;
        *odd = false;
        if e < 0 - 1 || e >= F as i64 {
            return e;
        }
        if e == 0 - 1 {
            *half = true;
            let msb_only = UInt::<{F + 8}>::one().shl(F);
            *rest = !(sig == msb_only);
            return e;
        }
        let hpos = (F as i64 - e - 1) as usize;
        *half = sig.bit(hpos);
        if hpos > 0 {
            let below = sig.shr(hpos).shl(hpos);
            *rest = !(below == sig);
        }
        *odd = sig.bit(hpos + 1);
        return e;
    }

    /// Rounds `self` to the nearest integer, ties away from zero.
    pub fn round(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if self.is_nan() || self.is_infinite() || self.is_zero() {
            return *self;
        }
        let mut half = false;
        let mut rest = false;
        let mut odd = false;
        let e = self.round_parts(&mut half, &mut rest, &mut odd);
        if e >= F as i64 {
            return *self;
        }
        let t = self.trunc();
        if !half {
            return t;
        }
        let one = Float::<E, F, FAMILY>::one();
        if self.sign() {
            return t.sub(&one);
        }
        return t.add(&one);
    }

    /// Rounds `self` to the nearest integer, ties to even.
    pub fn round_ties_even(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if self.is_nan() || self.is_infinite() || self.is_zero() {
            return *self;
        }
        let mut half = false;
        let mut rest = false;
        let mut odd = false;
        let e = self.round_parts(&mut half, &mut rest, &mut odd);
        if e >= F as i64 {
            return *self;
        }
        let t = self.trunc();
        if !half || !rest && !odd {
            return t;
        }
        let one = Float::<E, F, FAMILY>::one();
        if self.sign() {
            return t.sub(&one);
        }
        return t.add(&one);
    }

    /// Returns the exact fractional part `self - self.trunc()` preserving sign (`NaN` for infinities).
    pub fn fract(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        let t = self.trunc();
        return self.sub(&t);
    }

    /// Returns the smaller value, ignoring NaN unless both are NaN (`-0.0 < +0.0`).
    pub const fn min(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) Float<E, F, FAMILY>
        ensures |r| (self.is_nan() ==> r == *other) && (!self.is_nan() && other.is_nan() ==> r == *self) && (!self.is_nan() && !other.is_nan() ==> r == *self || r == *other)
    {
        if self.is_nan() {
            return *other;
        }
        if other.is_nan() {
            return *self;
        }
        if self.ieee_lt(other) {
            return *self;
        }
        if other.ieee_lt(self) {
            return *other;
        }
        if self.is_negative() {
            return *self;
        }
        return *other;
    }

    /// Returns the larger value, ignoring NaN unless both are NaN (`+0.0 > -0.0`).
    pub const fn max(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) Float<E, F, FAMILY>
        ensures |r| (self.is_nan() ==> r == *other) && (!self.is_nan() && other.is_nan() ==> r == *self) && (!self.is_nan() && !other.is_nan() ==> r == *self || r == *other)
    {
        if self.is_nan() {
            return *other;
        }
        if other.is_nan() {
            return *self;
        }
        if self.ieee_lt(other) {
            return *other;
        }
        if other.ieee_lt(self) {
            return *self;
        }
        if self.is_negative() {
            return *other;
        }
        return *self;
    }

    /// Clamps `self` into `[lo, hi]`, passing NaN values through unchanged.
    ///
    /// Panics: if `lo > hi` or either bound is NaN.
    pub const fn clamp(self: &Float<E, F, FAMILY>, lo: &Float<E, F, FAMILY>, hi: &Float<E, F, FAMILY>) Float<
        E,
        F,
        FAMILY
    >
        requires !lo.is_nan() && !hi.is_nan() && !hi.ieee_lt(lo)
        ensures |r| (self.is_nan() ==> r == *self) && (!self.is_nan() ==> !r.is_nan() && (r == *lo || r == *hi || r == *self && !r.ieee_lt(
            lo,
        ) && !hi.ieee_lt(&r)))
    {
        if lo.is_nan() || hi.is_nan() || hi.ieee_lt(lo) {
            panic("clamp requires an ordered, NaN-free range");
        }
        if self.is_nan() {
            return *self;
        }
        if self.ieee_lt(lo) {
            return *lo;
        }
        if hi.ieee_lt(self) {
            return *hi;
        }
        return *self;
    }

    /// Returns a value with the magnitude of `self` and the sign bit of `from`.
    pub const fn copysign(self: &Float<E, F, FAMILY>, from: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if self.sign() == from.sign() {
            return *self;
        }
        return self.neg();
    }

    /// Returns `+1.0` or `-1.0` matching the sign bit (`-0.0` yields `-1.0`), or NaN for NaN.
    pub const fn signum(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY>
        ensures |r| (self.is_nan() ==> r == *self) && (!self.is_nan() ==> r == Float::<E, F, FAMILY>::one().copysign(
            self,
        ))
    {
        if self.is_nan() {
            return *self;
        }
        let one = Float::<E, F, FAMILY>::one();
        return one.copysign(self);
    }

    /// Returns the smallest representable value greater than `self` (returns NaN past `max_finite` in `FINITE_ONLY`).
    pub fn next_up(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if self.is_nan() {
            return *self;
        }
        if self.is_infinite() {
            if !self.sign() {
                return *self;
            }
            return Float::<E, F, FAMILY>::max_finite(true);
        }
        let one = UInt::<{1 + E + F}>::one();
        let r = self.to_raw();
        if self.sign() {
            if self.is_zero() {
                return Float::<E, F, FAMILY>::from_raw(one);
            }
            return Float::<E, F, FAMILY>::from_raw(r.wrapping_sub(&one));
        }
        return Float::<E, F, FAMILY>::from_raw(r.wrapping_add(&one));
    }

    /// Returns the largest representable value less than `self`.
    pub fn next_down(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        return self.neg().next_up().neg();
    }

    /// Returns the unit in the last place (`2^(max(e, emin) - F)`), least subnormal for zero, infinity for infinity, NaN for NaN.
    pub const fn ulp(self: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if self.is_nan() {
            return *self;
        }
        if self.is_infinite() {
            return self.abs();
        }
        let one = UInt::<{1 + E + F}>::one();
        if self.is_zero() {
            return Float::<E, F, FAMILY>::from_raw(one);
        }
        let mut e: i64 = 0;
        let _ = self.decode_sig3(&mut e);
        if e < Float::<E, F, FAMILY>::emin() {
            e = Float::<E, F, FAMILY>::emin();
        }
        let t = e - F as i64;
        if t >= Float::<E, F, FAMILY>::emin() {
            let z = UInt::<{1 + E + F}>::zero();
            return Float::<E, F, FAMILY>::pack(false, (t + Float::<E, F, FAMILY>::bias()) as u64, &z);
        }
        let pos = (t - (Float::<E, F, FAMILY>::emin() - F as i64)) as usize;
        return Float::<E, F, FAMILY>::from_raw(one.shl(pos));
    }

    /// Returns `self * 2^n`, correctly rounded in one step.
    pub fn scalbn(self: &Float<E, F, FAMILY>, n: i64) Float<E, F, FAMILY> {
        if self.is_nan() || self.is_infinite() || self.is_zero() {
            return *self;
        }
        let span = Float::<E, F, FAMILY>::emax() - Float::<E, F, FAMILY>::emin() + F as i64 + 3;
        let mut nn = n;
        if nn > span {
            nn = span;
        }
        if nn < 0 - span {
            nn = 0 - span;
        }
        let mut e: i64 = 0;
        let sig = self.decode_sig3(&mut e);
        return Float::<E, F, FAMILY>::round_pack(self.sign(), e + nn, sig);
    }

    /// Splits the encoding into `(negative, biased_exponent, stored_fraction)` without the implicit leading bit.
    pub const fn to_parts(self: &Float<E, F, FAMILY>) (bool, u64, UInt<{1 + E + F}>) {
        return (self.sign(), self.exp_field(), self.frac_field());
    }

    /// Packs `(negative, biased_exponent, stored_fraction)` into a `Float`, masking fields to width.
    pub const fn from_parts(negative: bool, ebits: u64, frac: &UInt<{1 + E + F}>) Float<E, F, FAMILY> {
        let m = UInt::<{1 + E + F}>::max().shr(1 + E);
        let f = frac.bit_and(&m);
        return Float::<E, F, FAMILY>::pack(negative, ebits & Float::<E, F, FAMILY>::exp_field_max(), &f);
    }

    fn from_mag<const M: usize>(negative: bool, v: &UInt<M>) Float<E, F, FAMILY> {
        if v.is_zero() {
            return Float::<E, F, FAMILY>::zero();
        }
        let n = v.bit_length();
        let mut sig = UInt::<{F + 8}>::zero();
        if n <= F + 4 {
            let mut i: usize = 0;
            while i * 64 < F + 4 {
                sig.set_limb(i, v.limb(i));
                i = i + 1;
            }
            sig = sig.shl(F + 4 - n);
        } else {
            let sh = n - (F + 4);
            let top = v.shr(sh);
            let back = top.shl(sh);
            let mut i: usize = 0;
            while i * 64 < F + 5 {
                sig.set_limb(i, top.limb(i));
                i = i + 1;
            }
            if !(back == *v) {
                let one = UInt::<{F + 8}>::one();
                sig = sig.bit_or(&one);
            }
        }
        return Float::<E, F, FAMILY>::round_pack(negative, (n - 1) as i64, sig);
    }

    /// Converts an arbitrary-width unsigned integer to the nearest `Float`.
    pub fn from_uint<const M: usize>(v: &UInt<M>) Float<E, F, FAMILY> {
        return Float::<E, F, FAMILY>::from_mag(false, v);
    }

    /// Converts an arbitrary-width signed integer to the nearest `Float`.
    pub fn from_int<const M: usize>(v: &Int<M>) Float<E, F, FAMILY> {
        if v.is_negative() {
            let mag = v.wrapping_neg().to_unsigned();
            return Float::<E, F, FAMILY>::from_mag(true, &mag);
        }
        let mag = v.to_unsigned();
        return Float::<E, F, FAMILY>::from_mag(false, &mag);
    }

    /// Truncates `self` into `out`, saturating negatives and NaN to `0` and overflow to `UInt::max()`.
    pub const fn to_uint<const M: usize>(self: &Float<E, F, FAMILY>, out: &mut UInt<M>) {
        *out = UInt::<M>::zero();
        Float::<E, F, FAMILY>::mag_into(self, out);
    }

    const fn mag_into<const M: usize>(v: &Float<E, F, FAMILY>, out: &mut UInt<M>) {
        if v.is_nan() || v.is_zero() || v.sign() {
            return;
        }
        if v.is_infinite() {
            *out = UInt::<M>::max();
            return;
        }
        let mut e: i64 = 0;
        let sig = v.decode_sig3(&mut e).shr(3);
        if e < 0 {
            return;
        }
        if e >= M as i64 {
            *out = UInt::<M>::max();
            return;
        }
        if e < F as i64 {
            let t = sig.shr((F as i64 - e) as usize);
            let mut i: usize = 0;
            while i * 64 < e as usize + 1 {
                out.set_limb(i, t.limb(i));
                i = i + 1;
            }
            return;
        }
        let mut r = UInt::<M>::zero();
        let mut i: usize = 0;
        while i * 64 < F + 1 {
            r.set_limb(i, sig.limb(i));
            i = i + 1;
        }
        *out = r.shl((e - F as i64) as usize);
    }

    /// Truncates `self` into `out`, saturating NaN to `0` and out-of-range values to `Int::min()`/`Int::max()`.
    pub fn to_int<const M: usize>(self: &Float<E, F, FAMILY>, out: &mut Int<M>) {
        if self.is_nan() {
            *out = Int::<M>::zero();
            return;
        }
        let a = self.abs();
        let mut mag = UInt::<M>::zero();
        Float::<E, F, FAMILY>::mag_into(&a, &mut mag);
        let lim = UInt::<M>::one().shl(M - 1);
        if self.sign() {
            if mag.cmp(&lim) >= 0 {
                *out = Int::<M>::min();
                return;
            }
            *out = Int::<M>::from_unsigned(&mag).wrapping_neg();
            return;
        }
        if mag.cmp(&lim) >= 0 {
            *out = Int::<M>::max();
            return;
        }
        *out = Int::<M>::from_unsigned(&mag);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Add {
    type Output = Float<E, F, FAMILY>;

    pub fn add(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if Float::<E, F, FAMILY>::native() {
            return self.native_op(other, 0);
        }
        if Float::<E, F, FAMILY>::by_f32() {
            return Float::<E, F, FAMILY>::of_f32(self.in_f32() + other.in_f32());
        }
        if unlikely(self.is_nan() || other.is_nan()) {
            return Float::<E, F, FAMILY>::nan();
        }
        if unlikely(self.is_infinite()) {
            if other.is_infinite() && self.sign() != other.sign() {
                return Float::<E, F, FAMILY>::nan();
            }
            return *self;
        }
        if unlikely(other.is_infinite()) {
            return *other;
        }
        if unlikely(self.is_zero() && other.is_zero()) {
            if self.sign() && other.sign() {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        if unlikely(self.is_zero()) {
            return *other;
        }
        if unlikely(other.is_zero()) {
            return *self;
        }
        let mut ea: i64 = 0;
        let mut eb: i64 = 0;
        let mut sa = self.decode_sig3(&mut ea);
        let mut sb = other.decode_sig3(&mut eb);
        let mut na = self.sign();
        let nb = other.sign();
        if eb > ea || eb == ea && sb > sa {
            let te = ea;
            ea = eb;
            eb = te;
            let ts = sa;
            sa = sb;
            sb = ts;
            na = nb;
        }
        let d = (ea - eb) as usize;
        sb = Float::<E, F, FAMILY>::shr_jam(&sb, d);
        if self.sign() == other.sign() {
            let mut sum = sa.wrapping_add(&sb);
            if sum.bit(F + 4) {
                sum = Float::<E, F, FAMILY>::shr_jam(&sum, 1);
                return Float::<E, F, FAMILY>::round_pack(na, ea + 1, sum);
            }
            return Float::<E, F, FAMILY>::round_pack(na, ea, sum);
        }
        let diff = sa.wrapping_sub(&sb);
        if unlikely(diff.is_zero()) {
            return Float::<E, F, FAMILY>::zero();
        }
        let mut z = diff;
        let mut e = ea;
        let bl = z.bit_length();
        if bl < F + 4 {
            let sh = F + 4 - bl;
            z = z.shl(sh);
            e = e - sh as i64;
        }
        return Float::<E, F, FAMILY>::round_pack(na, e, z);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Sub {
    type Output = Float<E, F, FAMILY>;

    pub fn sub(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        let n = other.neg();
        return self.add(&n);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Mul {
    type Output = Float<E, F, FAMILY>;

    pub fn mul(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if Float::<E, F, FAMILY>::native() {
            return self.native_op(other, 1);
        }
        if Float::<E, F, FAMILY>::by_f32() {
            return Float::<E, F, FAMILY>::of_f32(self.in_f32() * other.in_f32());
        }
        let neg = self.sign() != other.sign();
        if unlikely(self.is_nan() || other.is_nan()) {
            return Float::<E, F, FAMILY>::nan();
        }
        if unlikely(self.is_infinite() || other.is_infinite()) {
            if self.is_zero() || other.is_zero() {
                return Float::<E, F, FAMILY>::nan();
            }
            return Float::<E, F, FAMILY>::infinity(neg);
        }
        if unlikely(self.is_zero() || other.is_zero()) {
            if neg {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        let mut ea: i64 = 0;
        let mut eb: i64 = 0;
        let sa = self.decode_sig3(&mut ea);
        let sb = other.decode_sig3(&mut eb);
        let mut wa = UInt::<{2 * F + 8}>::zero();
        let mut wb = UInt::<{2 * F + 8}>::zero();
        let a1 = sa.shr(3);
        let b1 = sb.shr(3);
        let mut i: usize = 0;
        while i * 64 < F + 8 {
            wa.set_limb(i, a1.limb(i));
            wb.set_limb(i, b1.limb(i));
            i = i + 1;
        }
        let p = wa.wrapping_mul(&wb);
        let bl = p.bit_length();
        let mut sig = UInt::<{F + 8}>::zero();
        if bl <= F + 4 {
            i = 0;
            while i * 64 < F + 8 {
                sig.set_limb(i, p.limb(i));
                i = i + 1;
            }
            sig = sig.shl(F + 4 - bl);
        } else {
            let sh = bl - (F + 4);
            let kept = p.shr(sh);
            let back = kept.shl(sh);
            i = 0;
            while i * 64 < F + 8 {
                sig.set_limb(i, kept.limb(i));
                i = i + 1;
            }
            if !(back == p) {
                let one = UInt::<{F + 8}>::one();
                sig = sig.bit_or(&one);
            }
        }
        let e = ea + eb + (bl as i64 - 1) - 2 * F as i64;
        return Float::<E, F, FAMILY>::round_pack(neg, e, sig);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Div {
    type Output = Float<E, F, FAMILY>;

    pub fn div(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if Float::<E, F, FAMILY>::native() {
            return self.native_op(other, 2);
        }
        if Float::<E, F, FAMILY>::by_f32() {
            return Float::<E, F, FAMILY>::of_f32(self.in_f32() / other.in_f32());
        }
        let neg = self.sign() != other.sign();
        if self.is_nan() || other.is_nan() {
            return Float::<E, F, FAMILY>::nan();
        }
        if self.is_infinite() {
            if other.is_infinite() {
                return Float::<E, F, FAMILY>::nan();
            }
            return Float::<E, F, FAMILY>::infinity(neg);
        }
        if other.is_infinite() {
            if neg {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        if other.is_zero() {
            if self.is_zero() {
                return Float::<E, F, FAMILY>::nan();
            }
            if FAMILY == FloatFamily::FF_FINITE_ONLY {
                return Float::<E, F, FAMILY>::nan();
            }
            return Float::<E, F, FAMILY>::infinity(neg);
        }
        if self.is_zero() {
            if neg {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        let mut ea: i64 = 0;
        let mut eb: i64 = 0;
        let sa = self.decode_sig3(&mut ea);
        let sb = other.decode_sig3(&mut eb);
        let a1 = sa.shr(3);
        let b1 = sb.shr(3);
        let mut num = UInt::<{2 * F + 16}>::zero();
        let mut den = UInt::<{2 * F + 16}>::zero();
        let mut i: usize = 0;
        while i * 64 < F + 8 {
            num.set_limb(i, a1.limb(i));
            den.set_limb(i, b1.limb(i));
            i = i + 1;
        }
        num = num.shl(F + 4);
        let mut rem = UInt::<{2 * F + 16}>::zero();
        let q = num.divmod(&den, &mut rem);
        let bl = q.bit_length();
        let sh = bl - (F + 4);
        let kept = q.shr(sh);
        let back = kept.shl(sh);
        let mut sig = UInt::<{F + 8}>::zero();
        i = 0;
        while i * 64 < F + 8 {
            sig.set_limb(i, kept.limb(i));
            i = i + 1;
        }
        if !(back == q) || !rem.is_zero() {
            let one = UInt::<{F + 8}>::one();
            sig = sig.bit_or(&one);
        }
        let e = ea - eb + (bl as i64 - 1) - (F as i64 + 4);
        return Float::<E, F, FAMILY>::round_pack(neg, e, sig);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Rem {
    type Output = Float<E, F, FAMILY>;

    pub fn rem(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) Float<E, F, FAMILY> {
        if self.is_nan() || other.is_nan() || self.is_infinite() || other.is_zero() {
            return Float::<E, F, FAMILY>::nan();
        }
        if other.is_infinite() || self.is_zero() {
            return *self;
        }
        let mut ex: i64 = 0;
        let mut ey: i64 = 0;
        let mut ux = self.decode_sig3(&mut ex).shr(3);
        let uy = other.decode_sig3(&mut ey).shr(3);
        if ex < ey {
            return *self;
        }
        let d = (ex - ey) as u64;
        let mut x = UInt::<{2 * F + 16}>::zero();
        let mut y = UInt::<{2 * F + 16}>::zero();
        let mut i: usize = 0;
        while i * 64 < F + 8 {
            x.set_limb(i, ux.limb(i));
            y.set_limb(i, uy.limb(i));
            i = i + 1;
        }
        let mut p = UInt::<{2 * F + 16}>::one();
        let mut bit = 64 - d.leading_zeros();
        while bit > 0 {
            bit = bit - 1;
            p = p.wrapping_mul(&p) % y;
            if (d >> bit as u64 & 1) == 1 {
                p = p.shl(1);
                if !(p < y) {
                    p = p.wrapping_sub(&y);
                }
            }
        }
        let rx = x.wrapping_mul(&p) % y;
        i = 0;
        while i * 64 < F + 8 {
            ux.set_limb(i, rx.limb(i));
            i = i + 1;
        }
        if ux.is_zero() {
            if self.sign() {
                return Float::<E, F, FAMILY>::neg_zero();
            }
            return Float::<E, F, FAMILY>::zero();
        }
        let mut sh = F + 1 - ux.bit_length();
        let mut cap = ey - Float::<E, F, FAMILY>::emin();
        if cap < 0 {
            cap = 0;
        }
        if cap < sh as i64 {
            sh = cap as usize;
        }
        ux = ux.shl(sh);
        return Float::<E, F, FAMILY>::round_pack(self.sign(), ey - sh as i64, ux.shl(3));
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Eq {
    spec fn equiv(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) bool {
        let ka = Float::<E, F, FAMILY>::total_key(self);
        let kb = Float::<E, F, FAMILY>::total_key(other);
        return UInt::<{1 + E + F}>::equiv(&ka, &kb);
    }

    pub fn eq(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) bool {
        return self.bits == other.bits;
    }

    lemma equiv_refl(a: &Float<E, F, FAMILY>) {
        let ka = Float::<E, F, FAMILY>::total_key(a);
        UInt::<{1 + E + F}>::equiv_refl(&ka);
    }

    lemma equiv_sym(a: &Float<E, F, FAMILY>, b: &Float<E, F, FAMILY>) {
        let ka = Float::<E, F, FAMILY>::total_key(a);
        let kb = Float::<E, F, FAMILY>::total_key(b);
        UInt::<{1 + E + F}>::equiv_sym(&ka, &kb);
    }

    lemma equiv_trans(a: &Float<E, F, FAMILY>, b: &Float<E, F, FAMILY>, c: &Float<E, F, FAMILY>) {
        let ka = Float::<E, F, FAMILY>::total_key(a);
        let kb = Float::<E, F, FAMILY>::total_key(b);
        let kc = Float::<E, F, FAMILY>::total_key(c);
        UInt::<{1 + E + F}>::equiv_trans(&ka, &kb, &kc);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Ord {
    spec fn less(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) bool {
        let ka = Float::<E, F, FAMILY>::total_key(self);
        let kb = Float::<E, F, FAMILY>::total_key(other);
        return UInt::<{1 + E + F}>::less(&ka, &kb);
    }

    pub fn cmp(self: &Float<E, F, FAMILY>, other: &Float<E, F, FAMILY>) i32 {
        let ka = Float::<E, F, FAMILY>::total_key(self);
        let kb = Float::<E, F, FAMILY>::total_key(other);
        if ka < kb {
            return -1;
        }
        if kb < ka {
            return 1;
        }
        return 0;
    }

    lemma less_irrefl(a: &Float<E, F, FAMILY>) {
        let ka = Float::<E, F, FAMILY>::total_key(a);
        UInt::<{1 + E + F}>::less_irrefl(&ka);
    }

    lemma less_trans(a: &Float<E, F, FAMILY>, b: &Float<E, F, FAMILY>, c: &Float<E, F, FAMILY>) {
        let ka = Float::<E, F, FAMILY>::total_key(a);
        let kb = Float::<E, F, FAMILY>::total_key(b);
        let kc = Float::<E, F, FAMILY>::total_key(c);
        UInt::<{1 + E + F}>::less_trans(&ka, &kb, &kc);
    }

    lemma less_total(a: &Float<E, F, FAMILY>, b: &Float<E, F, FAMILY>) {
        let ka = Float::<E, F, FAMILY>::total_key(a);
        let kb = Float::<E, F, FAMILY>::total_key(b);
        UInt::<{1 + E + F}>::less_total(&ka, &kb);
    }

    lemma less_equiv(a: &Float<E, F, FAMILY>, b: &Float<E, F, FAMILY>, c: &Float<E, F, FAMILY>) {
        let ka = Float::<E, F, FAMILY>::total_key(a);
        let kb = Float::<E, F, FAMILY>::total_key(b);
        let kc = Float::<E, F, FAMILY>::total_key(c);
        UInt::<{1 + E + F}>::less_equiv(&ka, &kb, &kc);
    }
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> as Hash {
    spec fn hash_chunks(self: &Float<E, F, FAMILY>) Seq<Seq<u8>> {
        return UInt::<{1 + E + F}>::hash_chunks(&self.bits);
    }

    pub fn hash_into<H: Hasher>(self: &Float<E, F, FAMILY>, h: &mut H) {
        UInt::<{1 + E + F}>::hash_into(&self.bits, h);
    }

    lemma hash_equiv(a: &Float<E, F, FAMILY>, b: &Float<E, F, FAMILY>) {}
}

extend<const E: usize, const F: usize, const FAMILY: FloatFamily> Float<E, F, FAMILY> {
    const fn total_key(v: &Float<E, F, FAMILY>) UInt<{1 + E + F}> {
        let top = UInt::<{1 + E + F}>::one().shl(E + F);
        if v.sign() {
            return v.bits.bit_not();
        }
        return v.bits.bit_or(&top);
    }
}

/// IEEE 754 binary16 half-precision float (`Float<5, 10>`).
pub type f16 = Float<5, 10>;
/// Brain floating-point 16-bit format (`Float<8, 7>`).
pub type bf16 = Float<8, 7>;
/// IEEE 754 binary128 quadruple-precision float (`Float<15, 112>`).
pub type f128 = Float<15, 112>;
/// IEEE 754 binary256 octuple-precision float (`Float<19, 236>`).
pub type f256 = Float<19, 236>;
/// IEEE-style 8-bit floating-point format with 5 exponent and 2 fraction bits (`Float<5, 2>`).
pub type f8e5m2 = Float<5, 2>;
/// Finite-only 8-bit floating-point format with 4 exponent and 3 fraction bits (`Float<4, 3, FINITE_ONLY>`).
pub type f8e4m3fn = Float<4, 3, FINITE_ONLY>;

// Bit-cast overlay between IEEE-754 `f64` and its `u64` bit pattern.
union Pun64 {
    pub f: f64,
    pub u: u64,
}

// Bit-cast overlay between IEEE-754 `f32` and its `u32` bit pattern.
union Pun32 {
    pub f: f32,
    pub u: u32,
}

/// Reinterprets an `f64` as its IEEE 754 `u64` bit pattern.
pub const fn f64_bits(v: f64) u64 {
    let p = Pun64 { f: v };
    return p.u;
}

/// Reinterprets a `u64` bit pattern as an IEEE 754 `f64`.
pub const fn f64_from_bits(b: u64) f64 {
    let p = Pun64 { u: b };
    return p.f;
}

/// Reinterprets an `f32` as its IEEE 754 `u32` bit pattern.
pub const fn f32_bits(v: f32) u32 {
    let p = Pun32 { f: v };
    return p.u;
}

/// Reinterprets a `u32` bit pattern as an IEEE 754 `f32`.
pub const fn f32_from_bits(b: u32) f32 {
    let p = Pun32 { u: b };
    return p.f;
}
