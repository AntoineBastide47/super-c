// Compiler-rt builtin arithmetic routines for Linux, Android, Windows, and Wasm native backends:
// 128-bit division/remainder, 128-bit integer/float conversions, Wasm 128-bit multiplication and
// 64-bit checked multiplication, plus Windows UCRT stack-protector and stdio/printf bridge symbols.

// 128-bit unsigned integer split into little-endian 64-bit halves for software div/mod.
@platform(linux | android | windows | wasm)
struct Pair {
    pub lo: u64,
    pub hi: u64,
}

@platform(linux | android | windows | wasm)
extend Pair as Copy {}

// Type-punning union reinterpreting IEEE-754 `f64` bits as `u64`.
@platform(linux | android | windows | wasm)
union F64 {
    pub f: f64,
    pub i: u64,
}

// Type-punning union reinterpreting IEEE-754 `f32` bits as `u32`.
@platform(linux | android | windows | wasm)
union F32 {
    pub f: f32,
    pub i: u32,
}

@platform(linux | android | windows | wasm)
const fn bits(x: f64) u64 {
    let u = F64 { f: x };
    return u.i;
}

@platform(linux | android | windows | wasm)
const fn dbl(i: u64) f64 {
    let u = F64 { i: i };
    return u.f;
}

@platform(linux | android | windows | wasm)
const fn bitsf(x: f32) u32 {
    let u = F32 { f: x };
    return u.i;
}

@platform(linux | android | windows | wasm)
const fn flt(i: u32) f32 {
    let u = F32 { i: i };
    return u.f;
}

@platform(linux | android | windows | wasm)
const fn shl(lo: u64, hi: u64, s: u32) Pair {
    if s == 0 {
        return Pair { lo: lo, hi: hi };
    }
    if s >= 64 {
        return Pair { lo: 0, hi: lo << (s - 64) as u64 };
    }
    return Pair { lo: lo << s as u64, hi: hi << s as u64 | lo >> (64 - s) as u64 };
}

@platform(linux | android | windows | wasm)
const fn shr(lo: u64, hi: u64, s: u32) Pair {
    if s == 0 {
        return Pair { lo: lo, hi: hi };
    }
    if s >= 64 {
        return Pair { lo: hi >> (s - 64) as u64, hi: 0 };
    }
    return Pair { lo: lo >> s as u64 | hi << (64 - s) as u64, hi: hi >> s as u64 };
}

@platform(linux | android | windows | wasm)
const fn neg(x: Pair) Pair {
    return Pair { lo: x.lo.wrapping_neg(), hi: (~x.hi).wrapping_add((x.lo == 0) as u64) };
}

@platform(linux | android | windows | wasm)
const fn mul64(a: u64, b: u64) Pair {
    let a0 = a & 0xFFFFFFFF;
    let a1 = a >> 32;
    let b0 = b & 0xFFFFFFFF;
    let b1 = b >> 32;
    let p00 = a0.wrapping_mul(b0);
    let p01 = a0.wrapping_mul(b1);
    let p10 = a1.wrapping_mul(b0);
    let p11 = a1.wrapping_mul(b1);
    let mid = (p00 >> 32).wrapping_add(p01 & 0xFFFFFFFF).wrapping_add(p10 & 0xFFFFFFFF);
    return Pair {
        lo: p00 & 0xFFFFFFFF | mid << 32,
        hi: p11.wrapping_add(p01 >> 32).wrapping_add(p10 >> 32).wrapping_add(mid >> 32),
    };
}

@platform(linux | android | windows | wasm)
const fn div128_by_64(hi: u64, lo: u64, d: u64) (u64, u64) {
    let s = d.leading_zeros() as u32;
    let dn = d << s as u64;
    let d1 = dn >> 32;
    let d0 = dn & 0xFFFFFFFF;
    let un32 = if s == 0 {
        hi
    } else {
        hi << s as u64 | lo >> (64 - s) as u64
    };
    let un10 = lo << s as u64;
    let un1 = un10 >> 32;
    let un0 = un10 & 0xFFFFFFFF;
    let mut q1 = un32 / d1;
    let mut rhat = un32.wrapping_sub(q1.wrapping_mul(d1));
    for _ in 0..3 {
        if q1 >= 1u64 << 32 || q1.wrapping_mul(d0) > (rhat << 32 | un1) {
            q1 -= 1;
            rhat += d1;
            if rhat >= 1u64 << 32 {
                break;
            }
        } else {
            break;
        }
    }
    let un21 = (un32 << 32 | un1).wrapping_sub(q1.wrapping_mul(dn));
    let mut q0 = un21 / d1;
    let mut rhat0 = un21.wrapping_sub(q0.wrapping_mul(d1));
    for _ in 0..3 {
        if q0 >= 1u64 << 32 || q0.wrapping_mul(d0) > (rhat0 << 32 | un0) {
            q0 -= 1;
            rhat0 += d1;
            if rhat0 >= 1u64 << 32 {
                break;
            }
        } else {
            break;
        }
    }
    let rem = (un21 << 32 | un0).wrapping_sub(q0.wrapping_mul(dn)) >> s as u64;
    return (q1 << 32 | q0, rem);
}

@platform(linux | android | windows | wasm)
fn udivmod(a: Pair, b: Pair, rem: bool) Pair {
    if a.hi == 0 && b.hi == 0 {
        return if rem {
            Pair { lo: a.lo % b.lo, hi: 0 }
        } else {
            Pair { lo: a.lo / b.lo, hi: 0 }
        };
    }
    if b.hi > a.hi || b.hi == a.hi && b.lo > a.lo {
        return if rem {
            a
        } else {
            Pair { lo: 0, hi: 0 }
        };
    }
    if b.hi == 0 {
        let mut qhi: u64 = 0;
        let mut rhi = a.hi;
        if rhi >= b.lo {
            qhi = rhi / b.lo;
            rhi = rhi % b.lo;
        }
        let (qlo, rlo) = div128_by_64(rhi, a.lo, b.lo);
        return if rem {
            Pair { lo: rlo, hi: 0 }
        } else {
            Pair { lo: qlo, hi: qhi }
        };
    }
    let n = b.hi.leading_zeros() as u32;
    let d1 = if n == 0 {
        b.hi
    } else {
        b.hi << n as u64 | b.lo >> (64 - n) as u64
    };
    let a2 = if n == 0 {
        0u64
    } else {
        a.hi >> (64 - n) as u64
    };
    let a1 = if n == 0 {
        a.hi
    } else {
        a.hi << n as u64 | a.lo >> (64 - n) as u64
    };
    let (mut q, _) = div128_by_64(a2, a1, d1);
    let p0 = mul64(q, b.lo);
    let p1 = mul64(q, b.hi);
    let mut plo = p0.lo;
    let mut phi = p1.lo.wrapping_add(p0.hi);
    let mut ptop = p1.hi.wrapping_add((phi < p1.lo) as u64);
    for _ in 0..2 {
        if ptop == 0 && (phi < a.hi || phi == a.hi && plo <= a.lo) {
            break;
        }
        q -= 1;
        let brw = (plo < b.lo) as u64;
        plo = plo.wrapping_sub(b.lo);
        let sub_hi = b.hi.wrapping_add(brw);
        let brw2 = (sub_hi < b.hi || phi < sub_hi) as u64;
        phi = phi.wrapping_sub(sub_hi);
        ptop = ptop.wrapping_sub(brw2);
    }
    if rem {
        let borrow = (a.lo < plo) as u64;
        return Pair { lo: a.lo.wrapping_sub(plo), hi: a.hi.wrapping_sub(phi).wrapping_sub(borrow) };
    }
    return Pair { lo: q, hi: 0 };
}

@platform(linux | android | windows | wasm)
fn magnitude(x: Pair) (Pair, bool) {
    if x.hi >> 63 == 0 {
        return (x, false);
    }
    return (neg(x), true);
}

@platform(linux | android | windows | wasm)
fn signed(u: Pair, negative: bool) Pair {
    if negative {
        return neg(u);
    }
    return u;
}

@platform(linux | android | windows | wasm)
fn sdivmod(a: Pair, b: Pair, rem: bool) Pair {
    let (ua, na) = magnitude(a);
    let (ub, nb) = magnitude(b);
    let r = udivmod(ua, ub, rem);
    return signed(
        r,
        if rem {
            na
        } else {
            na != nb
        },
    );
}

@platform(wasm)
fn mul(a: Pair, b: Pair) Pair {
    let p = mul64(a.lo, b.lo);
    return Pair { lo: p.lo, hi: p.hi.wrapping_add(a.lo.wrapping_mul(b.hi)).wrapping_add(a.hi.wrapping_mul(b.lo)) };
}

@platform(linux | android | windows | wasm)
const fn low_mask(s: u32) u64 {
    if s >= 64 {
        return 0xFFFFFFFFFFFFFFFF;
    }
    return (1u64 << s as u64) - 1;
}

@platform(linux | android | windows | wasm)
fn u_to_f64(x: Pair) f64 {
    if x.hi == 0 {
        return x.lo as f64;
    }
    let s = 64 - x.hi.leading_zeros() as u32;
    let t = shr(x.lo, x.hi, s).lo;
    let sticky = (x.lo & low_mask(s)) != 0;
    return (t | sticky as u64) as f64 * dbl(1023 + s as u64 << 52);
}

@platform(linux | android | windows | wasm)
fn u_to_f32(x: Pair) f32 {
    if x.hi == 0 {
        return x.lo as f32;
    }
    let s = 64 - x.hi.leading_zeros() as u32;
    let t = shr(x.lo, x.hi, s).lo;
    let sticky = (x.lo & low_mask(s)) != 0;
    return (t | sticky as u64) as f32 * flt(127 + s << 23);
}

@platform(linux | android | windows | wasm)
fn s_to_f64(x: Pair) f64 {
    let (u, n) = magnitude(x);
    let r = u_to_f64(u);
    if n {
        return -r;
    }
    return r;
}

@platform(linux | android | windows | wasm)
fn s_to_f32(x: Pair) f32 {
    let (u, n) = magnitude(x);
    let r = u_to_f32(u);
    if n {
        return -r;
    }
    return r;
}

@platform(linux | android | windows | wasm)
fn int_part(m: u64, e: u32, frac: u32) Pair {
    if e < frac {
        return Pair { lo: m >> (frac - e) as u64, hi: 0 };
    }
    return shl(m, 0, e - frac);
}

@platform(linux | android | windows | wasm)
const ONES: Pair = Pair { lo: 0xFFFFFFFFFFFFFFFF, hi: 0xFFFFFFFFFFFFFFFF };
@platform(linux | android | windows | wasm)
const MIN: Pair = Pair { lo: 0, hi: 0x8000000000000000 };
@platform(linux | android | windows | wasm)
const MAX: Pair = Pair { lo: 0xFFFFFFFFFFFFFFFF, hi: 0x7FFFFFFFFFFFFFFF };

@platform(linux | android | windows | wasm)
fn to_int(b: u64, fbits: u32, ebits: u32, sgn: bool) Pair {
    let bias = (1i64 << (ebits - 1) as i64) - 1;
    let e = (b >> fbits as u64 & (1u64 << ebits as u64) - 1) as i64 - bias;
    let negative = b >> (fbits + ebits) as u64 != 0;
    if !sgn && negative || e < 0 {
        return Pair { lo: 0, hi: 0 };
    }
    if !sgn && e >= 128 {
        return ONES;
    }
    if sgn && e >= 127 {
        return if negative {
            MIN
        } else {
            MAX
        };
    }
    let m = b & (1u64 << fbits as u64) - 1 | 1u64 << fbits as u64;
    return signed(int_part(m, e as u32, fbits), negative);
}

@platform(linux | android)
@export("__udivti3")
fn udivti3(alo: u64, ahi: u64, blo: u64, bhi: u64) Pair {
    return udivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, false);
}

@platform(linux | android)
@export("__umodti3")
fn umodti3(alo: u64, ahi: u64, blo: u64, bhi: u64) Pair {
    return udivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, true);
}

@platform(linux | android)
@export("__divti3")
fn divti3(alo: u64, ahi: u64, blo: u64, bhi: u64) Pair {
    return sdivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, false);
}

@platform(linux | android)
@export("__modti3")
fn modti3(alo: u64, ahi: u64, blo: u64, bhi: u64) Pair {
    return sdivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, true);
}

@platform(linux | android)
@export("__floatuntidf")
fn floatuntidf(lo: u64, hi: u64) f64 {
    return u_to_f64(Pair { lo: lo, hi: hi });
}

@platform(linux | android)
@export("__floatuntisf")
fn floatuntisf(lo: u64, hi: u64) f32 {
    return u_to_f32(Pair { lo: lo, hi: hi });
}

@platform(linux | android)
@export("__floattidf")
fn floattidf(lo: u64, hi: u64) f64 {
    return s_to_f64(Pair { lo: lo, hi: hi });
}

@platform(linux | android)
@export("__floattisf")
fn floattisf(lo: u64, hi: u64) f32 {
    return s_to_f32(Pair { lo: lo, hi: hi });
}

@platform(linux | android)
@export("__fixunsdfti")
fn fixunsdfti(a: f64) Pair {
    return to_int(bits(a), 52, 11, false);
}

@platform(linux | android)
@export("__fixunssfti")
fn fixunssfti(a: f32) Pair {
    return to_int(bitsf(a), 23, 8, false);
}

@platform(linux | android)
@export("__fixdfti")
fn fixdfti(a: f64) Pair {
    return to_int(bits(a), 52, 11, true);
}

@platform(linux | android)
@export("__fixsfti")
fn fixsfti(a: f32) Pair {
    return to_int(bitsf(a), 23, 8, true);
}

@platform(wasm)
@export("__udivti3")
fn wasm_udivti3(out: *mut Pair, alo: u64, ahi: u64, blo: u64, bhi: u64) {
    unsafe *out = udivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, false);
}

@platform(wasm)
@export("__umodti3")
fn wasm_umodti3(out: *mut Pair, alo: u64, ahi: u64, blo: u64, bhi: u64) {
    unsafe *out = udivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, true);
}

@platform(wasm)
@export("__divti3")
fn wasm_divti3(out: *mut Pair, alo: u64, ahi: u64, blo: u64, bhi: u64) {
    unsafe *out = sdivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, false);
}

@platform(wasm)
@export("__modti3")
fn wasm_modti3(out: *mut Pair, alo: u64, ahi: u64, blo: u64, bhi: u64) {
    unsafe *out = sdivmod(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi }, true);
}

@platform(wasm)
@export("__multi3")
fn wasm_multi3(out: *mut Pair, alo: u64, ahi: u64, blo: u64, bhi: u64) {
    unsafe *out = mul(Pair { lo: alo, hi: ahi }, Pair { lo: blo, hi: bhi });
}

@platform(wasm)
@export("__floatuntidf")
fn wasm_floatuntidf(lo: u64, hi: u64) f64 {
    return u_to_f64(Pair { lo: lo, hi: hi });
}

@platform(wasm)
@export("__floatuntisf")
fn wasm_floatuntisf(lo: u64, hi: u64) f32 {
    return u_to_f32(Pair { lo: lo, hi: hi });
}

@platform(wasm)
@export("__floattidf")
fn wasm_floattidf(lo: u64, hi: u64) f64 {
    return s_to_f64(Pair { lo: lo, hi: hi });
}

@platform(wasm)
@export("__floattisf")
fn wasm_floattisf(lo: u64, hi: u64) f32 {
    return s_to_f32(Pair { lo: lo, hi: hi });
}

@platform(wasm)
@export("__fixunsdfti")
fn wasm_fixunsdfti(out: *mut Pair, a: f64) {
    unsafe *out = to_int(bits(a), 52, 11, false);
}

@platform(wasm)
@export("__fixunssfti")
fn wasm_fixunssfti(out: *mut Pair, a: f32) {
    unsafe *out = to_int(bitsf(a), 23, 8, false);
}

@platform(wasm)
@export("__fixdfti")
fn wasm_fixdfti(out: *mut Pair, a: f64) {
    unsafe *out = to_int(bits(a), 52, 11, true);
}

@platform(wasm)
@export("__fixsfti")
fn wasm_fixsfti(out: *mut Pair, a: f32) {
    unsafe *out = to_int(bitsf(a), 23, 8, true);
}

@platform(wasm)
@export("__mulodi4")
fn mulodi4(a: i64, b: i64, overflow: *mut i32) i64 {
    let min: i64 = -9223372036854775807 - 1;
    let max: i64 = 9223372036854775807;
    unsafe *overflow = 0;
    let result = a.wrapping_mul(b);
    if a == min {
        if b != 0 && b != 1 {
            unsafe *overflow = 1;
        }
        return result;
    }
    if b == min {
        if a != 0 && a != 1 {
            unsafe *overflow = 1;
        }
        return result;
    }
    let sa = a >> 63;
    let abs_a = (a ^ sa) - sa;
    let sb = b >> 63;
    let abs_b = (b ^ sb) - sb;
    if abs_a < 2 || abs_b < 2 {
        return result;
    }
    if sa == sb {
        if abs_a > max / abs_b {
            unsafe *overflow = 1;
        }
    } else if abs_a > min / -abs_b {
        unsafe *overflow = 1;
    }
    return result;
}

@platform(windows)
@export("__sc_udivti3")
fn win_udivti3(out: *mut Pair, a: *const Pair, b: *const Pair) {
    unsafe *out = udivmod(unsafe *a, unsafe *b, false);
}

@platform(windows)
@export("__sc_umodti3")
fn win_umodti3(out: *mut Pair, a: *const Pair, b: *const Pair) {
    unsafe *out = udivmod(unsafe *a, unsafe *b, true);
}

@platform(windows)
@export("__sc_divti3")
fn win_divti3(out: *mut Pair, a: *const Pair, b: *const Pair) {
    unsafe *out = sdivmod(unsafe *a, unsafe *b, false);
}

@platform(windows)
@export("__sc_modti3")
fn win_modti3(out: *mut Pair, a: *const Pair, b: *const Pair) {
    unsafe *out = sdivmod(unsafe *a, unsafe *b, true);
}

@platform(windows)
@export("__floatuntidf")
fn win_floatuntidf(a: *const Pair) f64 {
    return u_to_f64(unsafe *a);
}

@platform(windows)
@export("__floatuntisf")
fn win_floatuntisf(a: *const Pair) f32 {
    return u_to_f32(unsafe *a);
}

@platform(windows)
@export("__floattidf")
fn win_floattidf(a: *const Pair) f64 {
    return s_to_f64(unsafe *a);
}

@platform(windows)
@export("__floattisf")
fn win_floattisf(a: *const Pair) f32 {
    return s_to_f32(unsafe *a);
}

@platform(windows)
@export("__sc_fixunsdfti")
fn win_fixunsdfti(out: *mut Pair, a: f64) {
    unsafe *out = to_int(bits(a), 52, 11, false);
}

@platform(windows)
@export("__sc_fixunssfti")
fn win_fixunssfti(out: *mut Pair, a: f32) {
    unsafe *out = to_int(bitsf(a), 23, 8, false);
}

@platform(windows)
@export("__sc_fixdfti")
fn win_fixdfti(out: *mut Pair, a: f64) {
    unsafe *out = to_int(bits(a), 52, 11, true);
}

@platform(windows)
@export("__sc_fixsfti")
fn win_fixsfti(out: *mut Pair, a: f32) {
    unsafe *out = to_int(bitsf(a), 23, 8, true);
}

/// Stack-protector canary value initialized by the Windows CRT startup constructor.
@platform(windows)
@export("__sc_ucrt___stack_chk_guard")
pub static mut STACK_CHK_GUARD: u64 = 0;

@platform(windows)
extern "C" {
    fn abort() void;
}

/// Aborts the process when a function's stack-protector canary is corrupted on Windows.
@platform(windows)
@export("__sc_ucrt___stack_chk_fail")
pub fn stack_chk_fail() {
    unsafe abort();
}

@platform(windows)
extern "C" "stdio.h" {
    type FILE;
    fn __stdio_common_vsprintf(options: u64, buf: *mut char, n: usize, fmt: *const char, locale: *mut void, ap: va_list) i32;
    fn __stdio_common_vfprintf(options: u64, f: *mut FILE, fmt: *const char, locale: *mut void, ap: va_list) i32;
    fn __stdio_common_vsscanf(
        options: u64,
        buf: *const char,
        n: usize,
        fmt: *const char,
        locale: *mut void,
        ap: va_list,
    ) i32;
    fn __stdio_common_vfscanf(options: u64, f: *mut FILE, fmt: *const char, locale: *mut void, ap: va_list) i32;
    fn __acrt_iob_func(i: u32) *mut FILE;
}

@platform(windows)
const STANDARD_SNPRINTF: u64 = 2;

@platform(windows)
@export("__sc_ucrt_snprintf")
fn ucrt_snprintf(buf: *mut char, n: usize, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = unsafe __stdio_common_vsprintf(STANDARD_SNPRINTF, buf, n, fmt, null, ap);
    va_end(ap);
    return if r < 0 {
        -1
    } else {
        r
    };
}

@platform(windows)
@export("__sc_ucrt_fprintf")
fn ucrt_fprintf(f: *mut FILE, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = unsafe __stdio_common_vfprintf(0, f, fmt, null, ap);
    va_end(ap);
    return r;
}

@platform(windows)
@export("__sc_ucrt_printf")
fn ucrt_printf(fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = unsafe __stdio_common_vfprintf(0, __acrt_iob_func(1), fmt, null, ap);
    va_end(ap);
    return r;
}

@platform(windows)
@export("__sc_ucrt_sscanf")
fn ucrt_sscanf(buf: *const char, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = unsafe __stdio_common_vsscanf(0, buf, 0xFFFFFFFFFFFFFFFF, fmt, null, ap);
    va_end(ap);
    return r;
}

@platform(windows)
@export("__sc_ucrt_fscanf")
fn ucrt_fscanf(f: *mut FILE, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = unsafe __stdio_common_vfscanf(0, f, fmt, null, ap);
    va_end(ap);
    return r;
}

@platform(windows)
@export("__sc_ucrt_scanf")
fn ucrt_scanf(fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = unsafe __stdio_common_vfscanf(0, __acrt_iob_func(0), fmt, null, ap);
    va_end(ap);
    return r;
}

@platform(windows)
@export("__sc_ucrt_fabsf")
fn ucrt_fabsf(x: f32) f32 {
    return flt(bitsf(x) & 0x7FFFFFFF);
}

@platform(windows)
extern "C" "math.h" {
    fn ldexp(x: f64, e: i32) f64;
    fn frexp(x: f64, e: *mut i32) f64;
}

@platform(windows)
@export("__sc_ucrt_ldexpf")
fn ucrt_ldexpf(x: f32, e: i32) f32 {
    return (unsafe ldexp(x, e)) as f32;
}

@platform(windows)
@export("__sc_ucrt_frexpf")
fn ucrt_frexpf(x: f32, e: *mut i32) f32 {
    return (unsafe frexp(x, e)) as f32;
}
