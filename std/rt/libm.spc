// WebAssembly `<math.h>` library (`std::rt::libm`) paired with `std::rt::libc`.
// Uses native wasm instructions for `sqrt`, `floor`, `ceil`, `trunc`, `rint`, `nearbyint`, `fabs`,
// and `copysign`; transcendental and special functions are ported from musl/msun/ARM routines
// assuming wasm's round-to-nearest mode with no floating-point exceptions.

import std::rt::libm_exp as *;
import std::rt::libm_special as *;

asm(M"(
.globl sqrt
.type sqrt,@function
sqrt:
.functype sqrt (f64) -> (f64)
local.get 0
f64.sqrt
end_function
.globl sqrtf
.type sqrtf,@function
sqrtf:
.functype sqrtf (f32) -> (f32)
local.get 0
f32.sqrt
end_function
.globl floor
.type floor,@function
floor:
.functype floor (f64) -> (f64)
local.get 0
f64.floor
end_function
.globl floorf
.type floorf,@function
floorf:
.functype floorf (f32) -> (f32)
local.get 0
f32.floor
end_function
.globl ceil
.type ceil,@function
ceil:
.functype ceil (f64) -> (f64)
local.get 0
f64.ceil
end_function
.globl ceilf
.type ceilf,@function
ceilf:
.functype ceilf (f32) -> (f32)
local.get 0
f32.ceil
end_function
.globl trunc
.type trunc,@function
trunc:
.functype trunc (f64) -> (f64)
local.get 0
f64.trunc
end_function
.globl truncf
.type truncf,@function
truncf:
.functype truncf (f32) -> (f32)
local.get 0
f32.trunc
end_function
.globl rint
.type rint,@function
rint:
.functype rint (f64) -> (f64)
local.get 0
f64.nearest
end_function
.globl rintf
.type rintf,@function
rintf:
.functype rintf (f32) -> (f32)
local.get 0
f32.nearest
end_function
.globl nearbyint
.type nearbyint,@function
nearbyint:
.functype nearbyint (f64) -> (f64)
local.get 0
f64.nearest
end_function
.globl nearbyintf
.type nearbyintf,@function
nearbyintf:
.functype nearbyintf (f32) -> (f32)
local.get 0
f32.nearest
end_function
.globl fabs
.type fabs,@function
fabs:
.functype fabs (f64) -> (f64)
local.get 0
f64.abs
end_function
.globl fabsf
.type fabsf,@function
fabsf:
.functype fabsf (f32) -> (f32)
local.get 0
f32.abs
end_function
.globl copysign
.type copysign,@function
copysign:
.functype copysign (f64, f64) -> (f64)
local.get 0
local.get 1
f64.copysign
end_function
.globl copysignf
.type copysignf,@function
copysignf:
.functype copysignf (f32, f32) -> (f32)
local.get 0
local.get 1
f32.copysign
end_function
)");

/// Rounds `x0` to the nearest integer `f64`, rounding halfway cases away from zero.
@export("round")
pub const fn round(x0: f64) f64 {
    let mut x = x0;
    let ui = bits(x);
    let e = (ui >> 52 & 0x7ff) as i32;
    if e >= 0x3ff + 52 {
        return x;
    }
    if ui >> 63 != 0 {
        x = -x;
    }
    if e < 0x3ff - 1 {
        return 0.0 * x0;
    }
    let mut y = x + TOINT - TOINT - x;
    if y > 0.5 {
        y = y + x - 1.0;
    } else if y <= -0.5 {
        y = y + x + 1.0;
    } else {
        y = y + x;
    }
    if ui >> 63 != 0 {
        y = -y;
    }
    return y;
}

/// Rounds `x0` to the nearest integer `f32`, rounding halfway cases away from zero.
@export("roundf")
pub const fn roundf(x0: f32) f32 {
    let mut x = x0;
    let ui = bitsf(x);
    let e = (ui >> 23 & 0xff) as i32;
    if e >= 0x7f + 23 {
        return x;
    }
    if ui >> 31 != 0 {
        x = -x;
    }
    if e < 0x7f - 1 {
        return 0.0f32 * x0;
    }
    let mut y = x + TOINTF - TOINTF - x;
    if y > 0.5f32 {
        y = y + x - 1.0f32;
    } else if y <= -0.5f32 {
        y = y + x + 1.0f32;
    } else {
        y = y + x;
    }
    if ui >> 31 != 0 {
        y = -y;
    }
    return y;
}

/// Computes the floating-point remainder of `x / y` truncated toward zero (`f64`).
@export("fmod")
pub const fn fmod(x: f64, y: f64) f64 {
    let ux = bits(x);
    let mut uy = bits(y);
    let mut ex = (ux >> 52 & 0x7ff) as i32;
    let mut ey = (uy >> 52 & 0x7ff) as i32;
    let sx = ux >> 63;
    let mut uxi = ux;
    if uy << 1 == 0 || isnan(y) || ex == 0x7ff {
        return x * y / (x * y);
    }
    if uxi << 1 <= uy << 1 {
        if uxi << 1 == uy << 1 {
            return 0.0 * x;
        }
        return x;
    }
    if ex == 0 {
        let mut i = uxi << 12;
        while i >> 63 == 0 {
            ex -= 1;
            i <<= 1;
        }
        uxi <<= (1 - ex) as u64;
    } else {
        uxi &= ~0u64 >> 12;
        uxi |= 1u64 << 52;
    }
    if ey == 0 {
        let mut i = uy << 12;
        while i >> 63 == 0 {
            ey -= 1;
            i <<= 1;
        }
        uy <<= (1 - ey) as u64;
    } else {
        uy &= ~0u64 >> 12;
        uy |= 1u64 << 52;
    }
    while ex > ey {
        let i = uxi.wrapping_sub(uy);
        if i >> 63 == 0 {
            if i == 0 {
                return 0.0 * x;
            }
            uxi = i;
        }
        uxi <<= 1;
        ex -= 1;
    }
    let i = uxi.wrapping_sub(uy);
    if i >> 63 == 0 {
        if i == 0 {
            return 0.0 * x;
        }
        uxi = i;
    }
    while uxi >> 52 == 0 {
        uxi <<= 1;
        ex -= 1;
    }
    if ex > 0 {
        uxi -= 1u64 << 52;
        uxi |= ex as u64 << 52;
    } else {
        uxi >>= (1 - ex) as u64;
    }
    uxi |= sx << 63;
    return dbl(uxi);
}

/// Computes the floating-point remainder of `x / y` truncated toward zero (`f32`).
@export("fmodf")
pub const fn fmodf(x: f32, y: f32) f32 {
    let ux = bitsf(x);
    let mut uy = bitsf(y);
    let mut ex = (ux >> 23 & 0xff) as i32;
    let mut ey = (uy >> 23 & 0xff) as i32;
    let sx = ux & 0x80000000;
    let mut uxi = ux;
    if uy << 1 == 0 || isnanf(y) || ex == 0xff {
        return x * y / (x * y);
    }
    if uxi << 1 <= uy << 1 {
        if uxi << 1 == uy << 1 {
            return 0.0f32 * x;
        }
        return x;
    }
    if ex == 0 {
        let mut i = uxi << 9;
        while i >> 31 == 0 {
            ex -= 1;
            i <<= 1;
        }
        uxi <<= (1 - ex) as u32;
    } else {
        uxi &= ~0u32 >> 9;
        uxi |= 1u32 << 23;
    }
    if ey == 0 {
        let mut i = uy << 9;
        while i >> 31 == 0 {
            ey -= 1;
            i <<= 1;
        }
        uy <<= (1 - ey) as u32;
    } else {
        uy &= ~0u32 >> 9;
        uy |= 1u32 << 23;
    }
    while ex > ey {
        let i = uxi.wrapping_sub(uy);
        if i >> 31 == 0 {
            if i == 0 {
                return 0.0f32 * x;
            }
            uxi = i;
        }
        uxi <<= 1;
        ex -= 1;
    }
    let i = uxi.wrapping_sub(uy);
    if i >> 31 == 0 {
        if i == 0 {
            return 0.0f32 * x;
        }
        uxi = i;
    }
    while uxi >> 23 == 0 {
        uxi <<= 1;
        ex -= 1;
    }
    if ex > 0 {
        uxi -= 1u32 << 23;
        uxi |= ex as u32 << 23;
    } else {
        uxi >>= (1 - ex) as u32;
    }
    uxi |= sx;
    return flt(uxi);
}

/// Computes IEEE remainder of `x0 / y0` (`f64`) and stores low quotient bits in `*quo`.
@export("remquo")
pub const fn remquo(x0: f64, y0: f64, quo: *mut i32) f64 {
    let mut x = x0;
    let mut y = y0;
    let ux = bits(x);
    let mut uy = bits(y);
    let mut ex = (ux >> 52 & 0x7ff) as i32;
    let mut ey = (uy >> 52 & 0x7ff) as i32;
    let sx = ux >> 63 != 0;
    let sy = uy >> 63 != 0;
    let mut q: u32 = 0;
    let mut uxi = ux;
    unsafe *quo = 0;
    if uy << 1 == 0 || isnan(y) || ex == 0x7ff {
        return x * y / (x * y);
    }
    if ux << 1 == 0 {
        return x;
    }
    if ex == 0 {
        let mut i = uxi << 12;
        while i >> 63 == 0 {
            ex -= 1;
            i <<= 1;
        }
        uxi <<= (1 - ex) as u64;
    } else {
        uxi &= ~0u64 >> 12;
        uxi |= 1u64 << 52;
    }
    if ey == 0 {
        let mut i = uy << 12;
        while i >> 63 == 0 {
            ey -= 1;
            i <<= 1;
        }
        uy <<= (1 - ey) as u64;
    } else {
        uy &= ~0u64 >> 12;
        uy |= 1u64 << 52;
    }
    let mut skip = false;
    if ex < ey {
        if ex + 1 != ey {
            return x;
        }
        skip = true;
    }
    if !skip {
        while ex > ey {
            let i = uxi.wrapping_sub(uy);
            if i >> 63 == 0 {
                uxi = i;
                q += 1;
            }
            uxi <<= 1;
            q <<= 1;
            ex -= 1;
        }
        let i = uxi.wrapping_sub(uy);
        if i >> 63 == 0 {
            uxi = i;
            q += 1;
        }
        if uxi == 0 {
            ex = -60;
        } else {
            while uxi >> 52 == 0 {
                uxi <<= 1;
                ex -= 1;
            }
        }
    }
    if ex > 0 {
        uxi -= 1u64 << 52;
        uxi |= ex as u64 << 52;
    } else {
        uxi >>= (1 - ex) as u64;
    }
    x = dbl(uxi);
    if sy {
        y = -y;
    }
    if ex == ey || ex + 1 == ey && (2.0 * x > y || 2.0 * x == y && q % 2 != 0) {
        x -= y;
        q += 1;
    }
    q &= 0x7fffffff;
    unsafe *quo = if sx != sy {
        0 - q as i32
    } else {
        q as i32
    };
    return if sx {
        -x
    } else {
        x
    };
}

/// Computes IEEE remainder of `x0 / y0` (`f32`) and stores low quotient bits in `*quo`.
@export("remquof")
pub const fn remquof(x0: f32, y0: f32, quo: *mut i32) f32 {
    let mut x = x0;
    let mut y = y0;
    let ux = bitsf(x);
    let mut uy = bitsf(y);
    let mut ex = (ux >> 23 & 0xff) as i32;
    let mut ey = (uy >> 23 & 0xff) as i32;
    let sx = ux >> 31 != 0;
    let sy = uy >> 31 != 0;
    let mut q: u32 = 0;
    let mut uxi = ux;
    unsafe *quo = 0;
    if uy << 1 == 0 || isnanf(y) || ex == 0xff {
        return x * y / (x * y);
    }
    if ux << 1 == 0 {
        return x;
    }
    if ex == 0 {
        let mut i = uxi << 9;
        while i >> 31 == 0 {
            ex -= 1;
            i <<= 1;
        }
        uxi <<= (1 - ex) as u32;
    } else {
        uxi &= ~0u32 >> 9;
        uxi |= 1u32 << 23;
    }
    if ey == 0 {
        let mut i = uy << 9;
        while i >> 31 == 0 {
            ey -= 1;
            i <<= 1;
        }
        uy <<= (1 - ey) as u32;
    } else {
        uy &= ~0u32 >> 9;
        uy |= 1u32 << 23;
    }
    let mut skip = false;
    if ex < ey {
        if ex + 1 != ey {
            return x;
        }
        skip = true;
    }
    if !skip {
        while ex > ey {
            let i = uxi.wrapping_sub(uy);
            if i >> 31 == 0 {
                uxi = i;
                q += 1;
            }
            uxi <<= 1;
            q <<= 1;
            ex -= 1;
        }
        let i = uxi.wrapping_sub(uy);
        if i >> 31 == 0 {
            uxi = i;
            q += 1;
        }
        if uxi == 0 {
            ex = -30;
        } else {
            while uxi >> 23 == 0 {
                uxi <<= 1;
                ex -= 1;
            }
        }
    }
    if ex > 0 {
        uxi -= 1u32 << 23;
        uxi |= ex as u32 << 23;
    } else {
        uxi >>= (1 - ex) as u32;
    }
    x = flt(uxi);
    if sy {
        y = -y;
    }
    if ex == ey || ex + 1 == ey && (2.0f32 * x > y || 2.0f32 * x == y && q % 2 != 0) {
        x -= y;
        q += 1;
    }
    q &= 0x7fffffff;
    unsafe *quo = if sx != sy {
        0 - q as i32
    } else {
        q as i32
    };
    return if sx {
        -x
    } else {
        x
    };
}

/// Computes the IEEE 754 round-to-even remainder of `x / y` (`f64`).
@export("remainder")
pub const fn remainder(x: f64, y: f64) f64 {
    let mut q: i32 = 0;
    return remquo(x, y, &mut q);
}

/// Computes the IEEE 754 round-to-even remainder of `x / y` (`f32`).
@export("remainderf")
pub const fn remainderf(x: f32, y: f32) f32 {
    let mut q: i32 = 0;
    return remquof(x, y, &mut q);
}

/// Returns the smaller of `x` and `y` (`f64`), preferring the non-NaN operand.
@export("fmin")
pub const fn fmin(x: f64, y: f64) f64 {
    if isnan(x) {
        return y;
    }
    if isnan(y) {
        return x;
    }
    let sx = bits(x) >> 63 != 0;
    if sx != (bits(y) >> 63 != 0) {
        return if sx {
            x
        } else {
            y
        };
    }
    return if x < y {
        x
    } else {
        y
    };
}

/// Returns the larger of `x` and `y` (`f64`), preferring the non-NaN operand.
@export("fmax")
pub const fn fmax(x: f64, y: f64) f64 {
    if isnan(x) {
        return y;
    }
    if isnan(y) {
        return x;
    }
    let sx = bits(x) >> 63 != 0;
    if sx != (bits(y) >> 63 != 0) {
        return if sx {
            y
        } else {
            x
        };
    }
    return if x < y {
        y
    } else {
        x
    };
}

/// Returns the smaller of `x` and `y` (`f32`), preferring the non-NaN operand.
@export("fminf")
pub const fn fminf(x: f32, y: f32) f32 {
    if isnanf(x) {
        return y;
    }
    if isnanf(y) {
        return x;
    }
    let sx = bitsf(x) >> 31 != 0;
    if sx != (bitsf(y) >> 31 != 0) {
        return if sx {
            x
        } else {
            y
        };
    }
    return if x < y {
        x
    } else {
        y
    };
}

/// Returns the larger of `x` and `y` (`f32`), preferring the non-NaN operand.
@export("fmaxf")
pub const fn fmaxf(x: f32, y: f32) f32 {
    if isnanf(x) {
        return y;
    }
    if isnanf(y) {
        return x;
    }
    let sx = bitsf(x) >> 31 != 0;
    if sx != (bitsf(y) >> 31 != 0) {
        return if sx {
            y
        } else {
            x
        };
    }
    return if x < y {
        y
    } else {
        x
    };
}

@export("scalbnf")
pub const fn scalbnf(x: f32, n0: i32) f32 {
    let mut n = n0;
    let mut y = x;
    if n > 127 {
        y *= 0x1p127f32;
        n -= 127;
        if n > 127 {
            y *= 0x1p127f32;
            n -= 127;
            if n > 127 {
                n = 127;
            }
        }
    } else if n < -126 {
        y *= 0x1p-126f32 * 0x1p24f32;
        n += 126 - 24;
        if n < -126 {
            y *= 0x1p-126f32 * 0x1p24f32;
            n += 126 - 24;
            if n < -126 {
                n = -126;
            }
        }
    }
    return y * flt((0x7f + n) as u32 << 23);
}

/// Multiplies `x` by `2^n` (`f64`).
@export("ldexp")
pub const fn ldexp(x: f64, n: i32) f64 {
    return scalbn(x, n);
}

/// Multiplies `x` by `2^n` (`f32`).
@export("ldexpf")
pub const fn ldexpf(x: f32, n: i32) f32 {
    return scalbnf(x, n);
}

const ZEROINFNAN: i32 = 0x7ff - 0x3ff - 52 - 1;

// Decomposed `f64` significand and unbiased binary exponent used by exact software `fma`.
struct Num {
    // 54-bit normalized significand shifted left by 1 (`1 << 53` set for finite non-zero).
    pub m: u64,
    // Unbiased exponent (`>= ZEROINFNAN` sentinel for zero, Inf, or NaN).
    pub e: i32,
    // Sign bit extracted from bit 63 (`0x800` when negative, `0` when positive).
    pub sign: i32,
}

const fn normalize(x: f64) Num {
    let mut ix = bits(x);
    let mut e = (ix >> 52) as i32;
    let sign = e & 0x800;
    e &= 0x7ff;
    if e == 0 {
        ix = bits(x * 0x1p63);
        e = (ix >> 52 & 0x7ff) as i32;
        e = if e != 0 {
            e - 63
        } else {
            0x800
        };
    }
    ix &= (1u64 << 52) - 1;
    ix |= 1u64 << 52;
    ix <<= 1;
    e -= 0x3ff + 52 + 1;
    return Num { m: ix, e: e, sign: sign };
}

const fn mul128(hi: &mut u64, lo: &mut u64, x: u64, y: u64) {
    let xlo = x & 0xFFFFFFFF;
    let xhi = x >> 32;
    let ylo = y & 0xFFFFFFFF;
    let yhi = y >> 32;
    let t1 = xlo * ylo;
    let t2 = (xlo * yhi).wrapping_add(xhi * ylo);
    let t3 = xhi * yhi;
    *lo = t1.wrapping_add(t2 << 32);
    *hi = t3.wrapping_add(t2 >> 32).wrapping_add((t1 > *lo) as u64);
}

const fn clz64(x: u64) i32 {
    return x.leading_zeros() as i32;
}

/// Computes fused multiply-add `(x * y) + z` with a single final rounding (`f64`).
@export("fma")
pub const fn fma(x: f64, y: f64, z: f64) f64 {
    let nx = normalize(x);
    let ny = normalize(y);
    let nz = normalize(z);
    if nx.e >= ZEROINFNAN || ny.e >= ZEROINFNAN {
        return x * y + z;
    }
    if nz.e >= ZEROINFNAN {
        if nz.e > ZEROINFNAN {
            return x * y + z;
        }
        return z;
    }
    // Compute exact 128-bit product `nx.m * ny.m` and align `nz.m` with sticky bit tracking.
    let mut rhi: u64 = 0;
    let mut rlo: u64 = 0;
    let mut zhi: u64 = 0;
    let mut zlo: u64 = 0;
    mul128(&mut rhi, &mut rlo, nx.m, ny.m);
    let mut e = nx.e + ny.e;
    let mut d = nz.e - e;
    if d > 0 {
        if d < 64 {
            zlo = nz.m << d as u64;
            zhi = nz.m >> (64 - d) as u64;
        } else {
            zlo = 0;
            zhi = nz.m;
            e = nz.e - 64;
            d -= 64;
            if d == 0 {} else if d < 64 {
                rlo = rhi << (64 - d) as u64 | rlo >> d as u64 | (rlo << (64 - d) as u64 != 0) as u64;
                rhi = rhi >> d as u64;
            } else {
                rlo = 1;
                rhi = 0;
            }
        }
    } else {
        zhi = 0;
        d = 0 - d;
        if d == 0 {
            zlo = nz.m;
        } else if d < 64 {
            zlo = nz.m >> d as u64 | (nz.m << (64 - d) as u64 != 0) as u64;
        } else {
            zlo = 1;
        }
    }
    // Add or subtract the aligned 128-bit significands and normalize with sticky bit preserved.
    let mut sign = nx.sign ^ ny.sign;
    let samesign = (sign ^ nz.sign) == 0;
    let mut nonzero = true;
    if samesign {
        rlo = rlo.wrapping_add(zlo);
        rhi = rhi.wrapping_add(zhi).wrapping_add((rlo < zlo) as u64);
    } else {
        let t = rlo;
        rlo = rlo.wrapping_sub(zlo);
        rhi = rhi.wrapping_sub(zhi).wrapping_sub((t < rlo) as u64);
        if rhi >> 63 != 0 {
            rlo = rlo.wrapping_neg();
            rhi = rhi.wrapping_neg().wrapping_sub((rlo != 0) as u64);
            sign = (sign == 0) as i32;
        }
        nonzero = rhi != 0;
    }
    if nonzero {
        e += 64;
        d = clz64(rhi) - 1;
        rhi = rhi << d as u64 | rlo >> (64 - d) as u64 | (rlo << d as u64 != 0) as u64;
    } else if rlo != 0 {
        d = clz64(rlo) - 1;
        if d < 0 {
            rhi = rlo >> 1 | rlo & 1;
        } else {
            rhi = rlo << d as u64;
        }
    } else {
        return x * y + z;
    }
    e -= d;
    let mut i = rhi as i64;
    if sign != 0 {
        i = 0 - i;
    }
    // Round once into `f64`, guarding subnormal results against double rounding before `scalbn`.
    let mut r = i as f64;
    if e < -1022 - 62 {
        if e == -1022 - 63 {
            let mut c: f64 = 0x1p63;
            if sign != 0 {
                c = -c;
            }
            if r == c {
                let fltmin = (0x0.ffffff8p-63 * 1.17549435e-38f32 as f64 * r) as f32;
                return 2.2250738585072014e-308 / 1.17549435e-38f32 as f64 * fltmin as f64;
            }
            if rhi << 53 != 0 {
                i = (rhi >> 1 | rhi & 1 | 1u64 << 62) as i64;
                if sign != 0 {
                    i = 0 - i;
                }
                r = i as f64;
                r = 2.0 * r - c;
                let tiny = 2.2250738585072014e-308 / 1.17549435e-38f32 as f64 * r;
                r += tiny * tiny * (r - r);
            }
        } else {
            d = 10;
            i = ((rhi >> d as u64 | (rhi << (64 - d) as u64 != 0) as u64) << d as u64) as i64;
            if sign != 0 {
                i = 0 - i;
            }
            r = i as f64;
        }
    }
    return scalbn(r, e);
}

/// Computes fused multiply-add `(x * y) + z` with a single final rounding (`f32`).
@export("fmaf")
pub const fn fmaf(x: f32, y: f32, z: f32) f32 {
    let xy = x as f64 * y as f64;
    let result = xy + z as f64;
    let mut ui = bits(result);
    let e = (ui >> 52 & 0x7ff) as i32;
    if (ui & 0x1fffffff) != 0x10000000 || e == 0x7ff || result - xy == z as f64 && result - z as f64 == xy {
        return result as f32;
    }
    let neg = ui >> 63 != 0;
    let err = if neg == z as f64 > xy {
        xy - result + z as f64
    } else {
        z as f64 - result + xy
    };
    if neg == err < 0.0 {
        ui += 1;
    } else {
        ui -= 1;
    }
    return dbl(ui) as f32;
}
const PIO2_HI: f64 = 1.57079632679489655800e+00;
const PIO2_LO: f64 = 6.12323399573676603587e-17;
const PS0: f64 = 1.66666666666666657415e-01;
const PS1: f64 = -3.25565818622400915405e-01;
const PS2: f64 = 2.01212532134862925881e-01;
const PS3: f64 = -4.00555345006794114027e-02;
const PS4: f64 = 7.91534994289814532176e-04;
const PS5: f64 = 3.47933107596021167570e-05;
const QS1: f64 = -2.40339491173441421878e+00;
const QS2: f64 = 2.02094576023350569471e+00;
const QS3: f64 = -6.88283971605453293030e-01;
const QS4: f64 = 7.70381505559019352791e-02;

const fn asin_r(z: f64) f64 {
    let p = z * (PS0 + z * (PS1 + z * (PS2 + z * (PS3 + z * (PS4 + z * PS5)))));
    let q = 1.0 + z * (QS1 + z * (QS2 + z * (QS3 + z * QS4)));
    return p / q;
}

/// Computes the principal arc sine of `x0` in `[-pi/2, pi/2]` (`f64`).
@export("asin")
pub fn asin(x0: f64) f64 {
    let mut x = x0;
    let hx = hi(x);
    let ix = hx & 0x7fffffff;
    if ix >= 0x3ff00000 {
        let lx = lo(x);
        if (ix - 0x3ff00000 | lx) == 0 {
            return x * PIO2_HI + 0x1p-120;
        }
        return 0.0 / (x - x);
    }
    if ix < 0x3fe00000 {
        if ix < 0x3e500000 && ix >= 0x00100000 {
            return x;
        }
        return x + x * asin_r(x * x);
    }
    let z = (1.0 - fabs(x)) * 0.5;
    let s = sqrt(z);
    let r = asin_r(z);
    if ix >= 0x3fef3333 {
        x = PIO2_HI - (2.0 * (s + s * r) - PIO2_LO);
    } else {
        let f = words(hi(s), 0);
        let c = (z - f * f) / (s + f);
        x = 0.5 * PIO2_HI - (2.0 * s * r - (PIO2_LO - 2.0 * c) - (0.5 * PIO2_HI - 2.0 * f));
    }
    if hx >> 31 != 0 {
        return -x;
    }
    return x;
}

/// Computes the principal arc cosine of `x0` in `[0, pi]` (`f64`).
@export("acos")
pub fn acos(x: f64) f64 {
    let hx = hi(x);
    let ix = hx & 0x7fffffff;
    if ix >= 0x3ff00000 {
        let lx = lo(x);
        if (ix - 0x3ff00000 | lx) == 0 {
            if hx >> 31 != 0 {
                return 2.0 * PIO2_HI + 0x1p-120;
            }
            return 0.0;
        }
        return 0.0 / (x - x);
    }
    if ix < 0x3fe00000 {
        if ix <= 0x3c600000 {
            return PIO2_HI + 0x1p-120;
        }
        return PIO2_HI - (x - (PIO2_LO - x * asin_r(x * x)));
    }
    if hx >> 31 != 0 {
        let z = (1.0 + x) * 0.5;
        let s = sqrt(z);
        let w = asin_r(z) * s - PIO2_LO;
        return 2.0 * (PIO2_HI - (s + w));
    }
    let z = (1.0 - x) * 0.5;
    let s = sqrt(z);
    let df = words(hi(s), 0);
    let c = (z - df * df) / (s + df);
    let w = asin_r(z) * s + c;
    return 2.0 * (df + w);
}

const PS0F: f32 = 1.6666586697e-01f32;
const PS1F: f32 = -4.2743422091e-02f32;
const PS2F: f32 = -8.6563630030e-03f32;
const QS1F: f32 = -7.0662963390e-01f32;

const fn asinf_r(z: f32) f32 {
    let p = z * (PS0F + z * (PS1F + z * PS2F));
    let q = 1.0f32 + z * QS1F;
    return p / q;
}

/// Computes the principal arc sine of `x0` in `[-pi/2, pi/2]` (`f32`).
@export("asinf")
pub fn asinf(x: f32) f32 {
    let pio2: f64 = 1.570796326794896558e+00;
    let hx = bitsf(x);
    let ix = hx & 0x7fffffff;
    if ix >= 0x3f800000 {
        if ix == 0x3f800000 {
            return (x as f64 * pio2 + 0x1p-120) as f32;
        }
        return 0.0f32 / (x - x);
    }
    if ix < 0x3f000000 {
        if ix < 0x39800000 && ix >= 0x00800000 {
            return x;
        }
        return x + x * asinf_r(x * x);
    }
    let z = (1.0f32 - fabsf(x)) * 0.5f32;
    let s = sqrt(z);
    let r = (pio2 - 2.0 * (s + s * asinf_r(z) as f64)) as f32;
    if hx >> 31 != 0 {
        return -r;
    }
    return r;
}

const PIO2F_HI: f32 = 1.5707962513e+00f32;
const PIO2F_LO: f32 = 7.5497894159e-08f32;

/// Computes the principal arc cosine of `x0` in `[0, pi]` (`f32`).
@export("acosf")
pub fn acosf(x: f32) f32 {
    let hx = bitsf(x);
    let ix = hx & 0x7fffffff;
    if ix >= 0x3f800000 {
        if ix == 0x3f800000 {
            if hx >> 31 != 0 {
                return 2.0f32 * PIO2F_HI + 0x1p-120f32;
            }
            return 0.0f32;
        }
        return 0.0f32 / (x - x);
    }
    if ix < 0x3f000000 {
        if ix <= 0x32800000 {
            return PIO2F_HI + 0x1p-120f32;
        }
        return PIO2F_HI - (x - (PIO2F_LO - x * asinf_r(x * x)));
    }
    if hx >> 31 != 0 {
        let z = (1.0f32 + x) * 0.5f32;
        let s = sqrtf(z);
        let w = asinf_r(z) * s - PIO2F_LO;
        return 2.0f32 * (PIO2F_HI - (s + w));
    }
    let z = (1.0f32 - x) * 0.5f32;
    let s = sqrtf(z);
    let df = flt(bitsf(s) & 0xfffff000);
    let c = (z - df * df) / (s + df);
    let w = asinf_r(z) * s + c;
    return 2.0f32 * (df + w);
}

const ATANHI: [f64; 4] = [
    4.63647609000806093515e-01,
    7.85398163397448278999e-01,
    9.82793723247329054082e-01,
    1.57079632679489655800e+00,
];
const ATANLO: [f64; 4] = [
    2.26987774529616870924e-17,
    3.06161699786838301793e-17,
    1.39033110312309984516e-17,
    6.12323399573676603587e-17,
];
const AT: [f64; 11] = [
    3.33333333333329318027e-01,
    -1.99999999998764832476e-01,
    1.42857142725034663711e-01,
    -1.11111104054623557880e-01,
    9.09088713343650656196e-02,
    -7.69187620504482999495e-02,
    6.66107313738753120669e-02,
    -5.83357013379057348645e-02,
    4.97687799461593236017e-02,
    -3.65315727442169155270e-02,
    1.62858201153657823623e-02,
];

/// Computes the principal arc tangent of `x0` in `[-pi/2, pi/2]` (`f64`).
@export("atan")
pub fn atan(x0: f64) f64 {
    let mut x = x0;
    let mut ix = hi(x);
    let sign = ix >> 31;
    ix &= 0x7fffffff;
    if ix >= 0x44100000 {
        if isnan(x) {
            return x;
        }
        let z = ATANHI[3] + 0x1p-120;
        return if sign != 0 {
            -z
        } else {
            z
        };
    }
    let mut id: i32 = -1;
    if ix < 0x3fdc0000 {
        if ix < 0x3e400000 {
            return x;
        }
    } else {
        x = fabs(x);
        if ix < 0x3ff30000 {
            if ix < 0x3fe60000 {
                id = 0;
                x = (2.0 * x - 1.0) / (2.0 + x);
            } else {
                id = 1;
                x = (x - 1.0) / (x + 1.0);
            }
        } else if ix < 0x40038000 {
            id = 2;
            x = (x - 1.5) / (1.0 + 1.5 * x);
        } else {
            id = 3;
            x = -1.0 / x;
        }
    }
    let mut z = x * x;
    let w = z * z;
    let s1 = z * (AT[0] + w * (AT[2] + w * (AT[4] + w * (AT[6] + w * (AT[8] + w * AT[10])))));
    let s2 = w * (AT[1] + w * (AT[3] + w * (AT[5] + w * (AT[7] + w * AT[9]))));
    if id < 0 {
        return x - x * (s1 + s2);
    }
    z = ATANHI[id as usize] - (x * (s1 + s2) - ATANLO[id as usize] - x);
    return if sign != 0 {
        -z
    } else {
        z
    };
}

const PI: f64 = 3.1415926535897931160E+00;
const PI_LO: f64 = 1.2246467991473531772E-16;

/// Computes the quadrant-aware arc tangent of `y / x` in `[-pi, pi]` (`f64`).
@export("atan2")
pub fn atan2(y: f64, x: f64) f64 {
    if isnan(x) || isnan(y) {
        return x + y;
    }
    let mut ix = hi(x);
    let lx = lo(x);
    let mut iy = hi(y);
    let ly = lo(y);
    if (ix.wrapping_sub(0x3ff00000) | lx) == 0 {
        return atan(y);
    }
    let m = iy >> 31 & 1 | ix >> 30 & 2;
    ix = ix & 0x7fffffff;
    iy = iy & 0x7fffffff;
    if (iy | ly) == 0 {
        if m <= 1 {
            return y;
        }
        if m == 2 {
            return PI;
        }
        return -PI;
    }
    if (ix | lx) == 0 {
        return if (m & 1) != 0 {
            -PI / 2.0
        } else {
            PI / 2.0
        };
    }
    if ix == 0x7ff00000 {
        if iy == 0x7ff00000 {
            if m == 0 {
                return PI / 4.0;
            }
            if m == 1 {
                return -PI / 4.0;
            }
            if m == 2 {
                return 3.0 * PI / 4.0;
            }
            return -3.0 * PI / 4.0;
        }
        if m == 0 {
            return 0.0;
        }
        if m == 1 {
            return -0.0;
        }
        if m == 2 {
            return PI;
        }
        return -PI;
    }
    if ix + (64 << 20) < iy || iy == 0x7ff00000 {
        return if (m & 1) != 0 {
            -PI / 2.0
        } else {
            PI / 2.0
        };
    }
    let z = if (m & 2) != 0 && iy + (64 << 20) < ix {
        0.0
    } else {
        atan(fabs(y / x))
    };
    if m == 0 {
        return z;
    }
    if m == 1 {
        return -z;
    }
    if m == 2 {
        return PI - (z - PI_LO);
    }
    return z - PI_LO - PI;
}

const ATANHIF: [f32; 4] = [4.6364760399e-01f32, 7.8539812565e-01f32, 9.8279368877e-01f32, 1.5707962513e+00f32];
const ATANLOF: [f32; 4] = [5.0121582440e-09f32, 3.7748947079e-08f32, 3.4473217170e-08f32, 7.5497894159e-08f32];
const ATF: [f32; 5] = [
    3.3333328366e-01f32,
    -1.9999158382e-01f32,
    1.4253635705e-01f32,
    -1.0648017377e-01f32,
    6.1687607318e-02f32,
];

/// Computes the principal arc tangent of `x0` in `[-pi/2, pi/2]` (`f32`).
@export("atanf")
pub fn atanf(x0: f32) f32 {
    let mut x = x0;
    let mut ix = bitsf(x);
    let sign = ix >> 31;
    ix &= 0x7fffffff;
    if ix >= 0x4c800000 {
        if isnanf(x) {
            return x;
        }
        let z = ATANHIF[3] + 0x1p-120f32;
        return if sign != 0 {
            -z
        } else {
            z
        };
    }
    let mut id: i32 = -1;
    if ix < 0x3ee00000 {
        if ix < 0x39800000 {
            return x;
        }
    } else {
        x = fabsf(x);
        if ix < 0x3f980000 {
            if ix < 0x3f300000 {
                id = 0;
                x = (2.0f32 * x - 1.0f32) / (2.0f32 + x);
            } else {
                id = 1;
                x = (x - 1.0f32) / (x + 1.0f32);
            }
        } else if ix < 0x401c0000 {
            id = 2;
            x = (x - 1.5f32) / (1.0f32 + 1.5f32 * x);
        } else {
            id = 3;
            x = -1.0f32 / x;
        }
    }
    let mut z = x * x;
    let w = z * z;
    let s1 = z * (ATF[0] + w * (ATF[2] + w * ATF[4]));
    let s2 = w * (ATF[1] + w * ATF[3]);
    if id < 0 {
        return x - x * (s1 + s2);
    }
    z = ATANHIF[id as usize] - (x * (s1 + s2) - ATANLOF[id as usize] - x);
    return if sign != 0 {
        -z
    } else {
        z
    };
}

const PIF: f32 = 3.1415927410e+00f32;
const PIF_LO: f32 = -8.7422776573e-08f32;

/// Computes the quadrant-aware arc tangent of `y / x` in `[-pi, pi]` (`f32`).
@export("atan2f")
pub fn atan2f(y: f32, x: f32) f32 {
    if isnanf(x) || isnanf(y) {
        return x + y;
    }
    let mut ix = bitsf(x);
    let mut iy = bitsf(y);
    if ix == 0x3f800000 {
        return atanf(y);
    }
    let m = iy >> 31 & 1 | ix >> 30 & 2;
    ix &= 0x7fffffff;
    iy &= 0x7fffffff;
    if iy == 0 {
        if m <= 1 {
            return y;
        }
        if m == 2 {
            return PIF;
        }
        return -PIF;
    }
    if ix == 0 {
        return if (m & 1) != 0 {
            -PIF / 2.0f32
        } else {
            PIF / 2.0f32
        };
    }
    if ix == 0x7f800000 {
        if iy == 0x7f800000 {
            if m == 0 {
                return PIF / 4.0f32;
            }
            if m == 1 {
                return -PIF / 4.0f32;
            }
            if m == 2 {
                return 3.0f32 * PIF / 4.0f32;
            }
            return -3.0f32 * PIF / 4.0f32;
        }
        if m == 0 {
            return 0.0f32;
        }
        if m == 1 {
            return -0.0f32;
        }
        if m == 2 {
            return PIF;
        }
        return -PIF;
    }
    if ix + (26 << 23) < iy || iy == 0x7f800000 {
        return if (m & 1) != 0 {
            -PIF / 2.0f32
        } else {
            PIF / 2.0f32
        };
    }
    let z = if (m & 2) != 0 && iy + (26 << 23) < ix {
        0.0f32
    } else {
        atanf(fabsf(y / x))
    };
    if m == 0 {
        return z;
    }
    if m == 1 {
        return -z;
    }
    if m == 2 {
        return PIF - (z - PIF_LO);
    }
    return z - PIF_LO - PIF;
}

const O_THRESHOLD: f64 = 7.09782712893383973096e+02;
const LN2_HI: f64 = 6.93147180369123816490e-01;
const LN2_LO: f64 = 1.90821492927058770002e-10;
const INVLN2: f64 = 1.44269504088896338700e+00;
const EQ1: f64 = -3.33333333333331316428e-02;
const EQ2: f64 = 1.58730158725481460165e-03;
const EQ3: f64 = -7.93650757867487942473e-05;
const EQ4: f64 = 4.00821782732936239552e-06;
const EQ5: f64 = -2.01099218183624371326e-07;

/// Computes `e^x0 - 1` accurately for small `x0` (`f64`).
@export("expm1")
pub const fn expm1(x0: f64) f64 {
    let mut x = x0;
    let hx = (bits(x) >> 32 & 0x7fffffff) as u32;
    let sign = bits(x) >> 63 != 0;
    if hx >= 0x4043687A {
        if isnan(x) {
            return x;
        }
        if sign {
            return -1.0;
        }
        if x > O_THRESHOLD {
            x *= 0x1p1023;
            return x;
        }
    }
    let mut k: i32 = 0;
    let mut c: f64 = 0.0;
    if hx > 0x3fd62e42 {
        let mut hi_: f64 = 0.0;
        let mut lo_: f64 = 0.0;
        if hx < 0x3FF0A2B2 {
            if !sign {
                hi_ = x - LN2_HI;
                lo_ = LN2_LO;
                k = 1;
            } else {
                hi_ = x + LN2_HI;
                lo_ = -LN2_LO;
                k = -1;
            }
        } else {
            k = (INVLN2 * x + if sign {
                -0.5
            } else {
                0.5
            }) as i32;
            let t = k as f64;
            hi_ = x - t * LN2_HI;
            lo_ = t * LN2_LO;
        }
        x = hi_ - lo_;
        c = hi_ - x - lo_;
    } else if hx < 0x3c900000 {
        return x;
    }
    let hfx = 0.5 * x;
    let hxs = x * hfx;
    let r1 = 1.0 + hxs * (EQ1 + hxs * (EQ2 + hxs * (EQ3 + hxs * (EQ4 + hxs * EQ5))));
    let t = 3.0 - r1 * hfx;
    let mut e = hxs * ((r1 - t) / (6.0 - x * t));
    if k == 0 {
        return x - (x * e - hxs);
    }
    e = x * (e - c) - c;
    e -= hxs;
    if k == -1 {
        return 0.5 * (x - e) - 0.5;
    }
    if k == 1 {
        if x < -0.25 {
            return -2.0 * (e - (x + 0.5));
        }
        return 1.0 + 2.0 * (x - e);
    }
    let twopk = dbl((0x3ff + k) as u64 << 52);
    if k < 0 || k > 56 {
        let mut y = x - e + 1.0;
        if k == 1024 {
            y = y * 2.0 * 0x1p1023;
        } else {
            y = y * twopk;
        }
        return y - 1.0;
    }
    let u = dbl((0x3ff - k) as u64 << 52);
    if k < 20 {
        return (x - e + (1.0 - u)) * twopk;
    }
    return (x - (e + u) + 1.0) * twopk;
}

const LN2F_HI: f32 = 6.9313812256e-01f32;
const LN2F_LO: f32 = 9.0580006145e-06f32;
const INVLN2F: f32 = 1.4426950216e+00f32;
const EQ1F: f32 = -3.3333212137e-2f32;
const EQ2F: f32 = 1.5807170421e-3f32;

/// Computes `e^x0 - 1` accurately for small `x0` (`f32`).
@export("expm1f")
pub const fn expm1f(x0: f32) f32 {
    let mut x = x0;
    let hx = bitsf(x) & 0x7fffffff;
    let sign = bitsf(x) >> 31 != 0;
    if hx >= 0x4195b844 {
        if hx > 0x7f800000 {
            return x;
        }
        if sign {
            return -1.0f32;
        }
        if hx > 0x42b17217 {
            x *= 0x1p127f32;
            return x;
        }
    }
    let mut k: i32 = 0;
    let mut c: f32 = 0.0f32;
    if hx > 0x3eb17218 {
        let mut hi_: f32 = 0.0f32;
        let mut lo_: f32 = 0.0f32;
        if hx < 0x3F851592 {
            if !sign {
                hi_ = x - LN2F_HI;
                lo_ = LN2F_LO;
                k = 1;
            } else {
                hi_ = x + LN2F_HI;
                lo_ = -LN2F_LO;
                k = -1;
            }
        } else {
            k = (INVLN2F * x + if sign {
                -0.5f32
            } else {
                0.5f32
            }) as i32;
            let t = k as f32;
            hi_ = x - t * LN2F_HI;
            lo_ = t * LN2F_LO;
        }
        x = hi_ - lo_;
        c = hi_ - x - lo_;
    } else if hx < 0x33000000 {
        return x;
    }
    let hfx = 0.5f32 * x;
    let hxs = x * hfx;
    let r1 = 1.0f32 + hxs * (EQ1F + hxs * EQ2F);
    let t = 3.0f32 - r1 * hfx;
    let mut e = hxs * ((r1 - t) / (6.0f32 - x * t));
    if k == 0 {
        return x - (x * e - hxs);
    }
    e = x * (e - c) - c;
    e -= hxs;
    if k == -1 {
        return 0.5f32 * (x - e) - 0.5f32;
    }
    if k == 1 {
        if x < -0.25f32 {
            return -2.0f32 * (e - (x + 0.5f32));
        }
        return 1.0f32 + 2.0f32 * (x - e);
    }
    let twopk = flt((0x7f + k) as u32 << 23);
    if k < 0 || k > 56 {
        let mut y = x - e + 1.0f32;
        if k == 128 {
            y = y * 2.0f32 * 0x1p127f32;
        } else {
            y = y * twopk;
        }
        return y - 1.0f32;
    }
    let u = flt((0x7f - k) as u32 << 23);
    if k < 23 {
        return (x - e + (1.0f32 - u)) * twopk;
    }
    return (x - (e + u) + 1.0f32) * twopk;
}

const LG1: f64 = 6.666666666666735130e-01;
const LG2: f64 = 3.999999999940941908e-01;
const LG3: f64 = 2.857142874366239149e-01;
const LG4: f64 = 2.222219843214978396e-01;
const LG5: f64 = 1.818357216161805012e-01;
const LG6: f64 = 1.531383769920937332e-01;
const LG7: f64 = 1.479819860511658591e-01;

/// Computes `ln(1 + x)` accurately for small `x` (`f64`).
@export("log1p")
pub const fn log1p(x: f64) f64 {
    let hx = hi(x);
    let mut k: i32 = 1;
    let mut c: f64 = 0.0;
    let mut f: f64 = 0.0;
    if hx < 0x3fda827a || hx >> 31 != 0 {
        if hx >= 0xbff00000 {
            if x == -1.0 {
                return x / 0.0;
            }
            return (x - x) / 0.0;
        }
        if hx << 1 < 0x3ca00000u32 << 1 {
            return x;
        }
        if hx <= 0xbfd2bec4 {
            k = 0;
            c = 0.0;
            f = x;
        }
    } else if hx >= 0x7ff00000 {
        return x;
    }
    if k != 0 {
        let uf = 1.0 + x;
        let mut hu = hi(uf);
        hu += 0x3ff00000 - 0x3fe6a09e;
        k = (hu >> 20) as i32 - 0x3ff;
        if k < 54 {
            c = if k >= 2 {
                1.0 - (uf - x)
            } else {
                x - (uf - 1.0)
            };
            c /= uf;
        } else {
            c = 0.0;
        }
        hu = (hu & 0x000fffff) + 0x3fe6a09e;
        f = words(hu, lo(uf)) - 1.0;
    }
    let hfsq = 0.5 * f * f;
    let s = f / (2.0 + f);
    let z = s * s;
    let w = z * z;
    let t1 = w * (LG2 + w * (LG4 + w * LG6));
    let t2 = z * (LG1 + w * (LG3 + w * (LG5 + w * LG7)));
    let r = t2 + t1;
    let dk = k as f64;
    return s * (hfsq + r) + (dk * LN2_LO + c) - hfsq + f + dk * LN2_HI;
}

const LG1F: f32 = 0xaaaaaa.0p-24f32;
const LG2F: f32 = 0xccce13.0p-25f32;
const LG3F: f32 = 0x91e9ee.0p-25f32;
const LG4F: f32 = 0xf89e26.0p-26f32;

/// Computes `ln(1 + x)` accurately for small `x` (`f32`).
@export("log1pf")
pub const fn log1pf(x: f32) f32 {
    let ix = bitsf(x);
    let mut k: i32 = 1;
    let mut c: f32 = 0.0f32;
    let mut f: f32 = 0.0f32;
    if ix < 0x3ed413d0 || ix >> 31 != 0 {
        if ix >= 0xbf800000 {
            if x == -1.0f32 {
                return x / 0.0f32;
            }
            return (x - x) / 0.0f32;
        }
        if ix << 1 < 0x33800000u32 << 1 {
            return x;
        }
        if ix <= 0xbe95f619 {
            k = 0;
            c = 0.0f32;
            f = x;
        }
    } else if ix >= 0x7f800000 {
        return x;
    }
    if k != 0 {
        let uf = 1.0f32 + x;
        let mut iu = bitsf(uf);
        iu += 0x3f800000 - 0x3f3504f3;
        k = (iu >> 23) as i32 - 0x7f;
        if k < 25 {
            c = if k >= 2 {
                1.0f32 - (uf - x)
            } else {
                x - (uf - 1.0f32)
            };
            c /= uf;
        } else {
            c = 0.0f32;
        }
        iu = (iu & 0x007fffff) + 0x3f3504f3;
        f = flt(iu) - 1.0f32;
    }
    let s = f / (2.0f32 + f);
    let z = s * s;
    let w = z * z;
    let t1 = w * (LG2F + w * LG4F);
    let t2 = z * (LG1F + w * LG3F);
    let r = t2 + t1;
    let hfsq = 0.5f32 * f * f;
    let dk = k as f32;
    return s * (hfsq + r) + (dk * LN2F_LO + c) - hfsq + f + dk * LN2F_HI;
}

const IVLN10HI: f64 = 4.34294481878168880939e-01;
const IVLN10LO: f64 = 2.50829467116452752298e-11;
const LOG10_2HI: f64 = 3.01029995663611771306e-01;
const LOG10_2LO: f64 = 3.69423907715893078616e-13;

/// Computes the base-10 logarithm `log10(x0)` (`f64`).
@export("log10")
pub const fn log10(x0: f64) f64 {
    let mut x = x0;
    let mut hx = hi(x);
    let mut k: i32 = 0;
    if hx < 0x00100000 || hx >> 31 != 0 {
        if bits(x) << 1 == 0 {
            return -1.0 / (x * x);
        }
        if hx >> 31 != 0 {
            return (x - x) / 0.0;
        }
        k -= 54;
        x *= 0x1p54;
        hx = hi(x);
    } else if hx >= 0x7ff00000 {
        return x;
    } else if hx == 0x3ff00000 && bits(x) << 32 == 0 {
        return 0.0;
    }
    hx += 0x3ff00000 - 0x3fe6a09e;
    k += (hx >> 20) as i32 - 0x3ff;
    hx = (hx & 0x000fffff) + 0x3fe6a09e;
    x = words(hx, lo(x));
    let f = x - 1.0;
    let hfsq = 0.5 * f * f;
    let s = f / (2.0 + f);
    let z = s * s;
    let mut w = z * z;
    let t1 = w * (LG2 + w * (LG4 + w * LG6));
    let t2 = z * (LG1 + w * (LG3 + w * (LG5 + w * LG7)));
    let r = t2 + t1;
    let hi_ = dbl(bits(f - hfsq) & ~0u64 << 32);
    let lo_ = f - hi_ - hfsq + s * (hfsq + r);
    let mut val_hi = hi_ * IVLN10HI;
    let dk = k as f64;
    let y = dk * LOG10_2HI;
    let mut val_lo = dk * LOG10_2LO + (lo_ + hi_) * IVLN10LO + lo_ * IVLN10HI;
    w = y + val_hi;
    val_lo += y - w + val_hi;
    val_hi = w;
    return val_lo + val_hi;
}

const IVLN10HIF: f32 = 4.3432617188e-01f32;
const IVLN10LOF: f32 = -3.1689971365e-05f32;
const LOG10_2HIF: f32 = 3.0102920532e-01f32;
const LOG10_2LOF: f32 = 7.9034151668e-07f32;

/// Computes the base-10 logarithm `log10(x0)` (`f32`).
@export("log10f")
pub const fn log10f(x0: f32) f32 {
    let mut x = x0;
    let mut ix = bitsf(x);
    let mut k: i32 = 0;
    if ix < 0x00800000 || ix >> 31 != 0 {
        if ix << 1 == 0 {
            return -1.0f32 / (x * x);
        }
        if ix >> 31 != 0 {
            return (x - x) / 0.0f32;
        }
        k -= 25;
        x *= 0x1p25f32;
        ix = bitsf(x);
    } else if ix >= 0x7f800000 {
        return x;
    } else if ix == 0x3f800000 {
        return 0.0f32;
    }
    ix += 0x3f800000 - 0x3f3504f3;
    k += (ix >> 23) as i32 - 0x7f;
    ix = (ix & 0x007fffff) + 0x3f3504f3;
    x = flt(ix);
    let f = x - 1.0f32;
    let s = f / (2.0f32 + f);
    let z = s * s;
    let w = z * z;
    let t1 = w * (LG2F + w * LG4F);
    let t2 = z * (LG1F + w * LG3F);
    let r = t2 + t1;
    let hfsq = 0.5f32 * f * f;
    let hi_ = flt(bitsf(f - hfsq) & 0xfffff000);
    let lo_ = f - hi_ - hfsq + s * (hfsq + r);
    let dk = k as f32;
    return dk * LOG10_2LOF + (lo_ + hi_) * IVLN10LOF + lo_ * IVLN10HIF + hi_ * IVLN10HIF + dk * LOG10_2HIF;
}

const fn expo2(x: f64) f64 {
    let scale = words((0x3ff + 2043 / 2) as u32 << 20, 0);
    return exp(x - 0x1.62066151add8bp+10) * scale * scale;
}

const fn expo2f(x: f32) f32 {
    let scale = flt((0x7f + 235 / 2) as u32 << 23);
    return expf(x - 0x1.45c778p+7f32) * scale * scale;
}

/// Computes the hyperbolic sine of `x` (`f64`).
@export("sinh")
pub const fn sinh(x: f64) f64 {
    let mut h: f64 = 0.5;
    if bits(x) >> 63 != 0 {
        h = -h;
    }
    let ui = bits(x) & 0x7fffffffffffffff;
    let absx = dbl(ui);
    let w = (ui >> 32) as u32;
    if w < 0x40862e42 {
        let t = expm1(absx);
        if w < 0x3ff00000 {
            if w < 0x3ff00000 - (26 << 20) {
                return x;
            }
            return h * (2.0 * t - t * t / (t + 1.0));
        }
        return h * (t + t / (t + 1.0));
    }
    return 2.0 * h * expo2(absx);
}

/// Computes the hyperbolic sine of `x` (`f32`).
@export("sinhf")
pub const fn sinhf(x: f32) f32 {
    let mut h: f32 = 0.5f32;
    if bitsf(x) >> 31 != 0 {
        h = -h;
    }
    let ui = bitsf(x) & 0x7fffffff;
    let absx = flt(ui);
    let w = ui;
    if w < 0x42b17217 {
        let t = expm1f(absx);
        if w < 0x3f800000 {
            if w < 0x3f800000 - (12 << 23) {
                return x;
            }
            return h * (2.0f32 * t - t * t / (t + 1.0f32));
        }
        return h * (t + t / (t + 1.0f32));
    }
    return 2.0f32 * h * expo2f(absx);
}

/// Computes the hyperbolic cosine of `x0` (`f64`).
@export("cosh")
pub const fn cosh(x0: f64) f64 {
    let ui = bits(x0) & 0x7fffffffffffffff;
    let x = dbl(ui);
    let w = (ui >> 32) as u32;
    if w < 0x3fe62e42 {
        if w < 0x3ff00000 - (26 << 20) {
            return 1.0;
        }
        let t = expm1(x);
        return 1.0 + t * t / (2.0 * (1.0 + t));
    }
    if w < 0x40862e42 {
        let t = exp(x);
        return 0.5 * (t + 1.0 / t);
    }
    return expo2(x);
}

/// Computes the hyperbolic cosine of `x0` (`f32`).
@export("coshf")
pub const fn coshf(x0: f32) f32 {
    let ui = bitsf(x0) & 0x7fffffff;
    let x = flt(ui);
    let w = ui;
    if w < 0x3f317217 {
        if w < 0x3f800000 - (12 << 23) {
            return 1.0f32;
        }
        let t = expm1f(x);
        return 1.0f32 + t * t / (2.0f32 * (1.0f32 + t));
    }
    if w < 0x42b17217 {
        let t = expf(x);
        return 0.5f32 * (t + 1.0f32 / t);
    }
    return expo2f(x);
}

/// Computes the hyperbolic tangent of `x0` (`f64`).
@export("tanh")
pub const fn tanh(x0: f64) f64 {
    let sign = bits(x0) >> 63 != 0;
    let ui = bits(x0) & 0x7fffffffffffffff;
    let x = dbl(ui);
    let w = (ui >> 32) as u32;
    let mut t: f64 = 0.0;
    if w > 0x3fe193ea {
        if w > 0x40340000 {
            t = 1.0 - 0.0 / x;
        } else {
            t = expm1(2.0 * x);
            t = 1.0 - 2.0 / (t + 2.0);
        }
    } else if w > 0x3fd058ae {
        t = expm1(2.0 * x);
        t = t / (t + 2.0);
    } else if w >= 0x00100000 {
        t = expm1(-2.0 * x);
        t = -t / (t + 2.0);
    } else {
        t = x;
    }
    return if sign {
        -t
    } else {
        t
    };
}

/// Computes the hyperbolic tangent of `x0` (`f32`).
@export("tanhf")
pub const fn tanhf(x0: f32) f32 {
    let sign = bitsf(x0) >> 31 != 0;
    let ui = bitsf(x0) & 0x7fffffff;
    let x = flt(ui);
    let w = ui;
    let mut t: f32 = 0.0f32;
    if w > 0x3f0c9f54 {
        if w > 0x41200000 {
            t = 1.0f32 + 0.0f32 / x;
        } else {
            t = expm1f(2.0f32 * x);
            t = 1.0f32 - 2.0f32 / (t + 2.0f32);
        }
    } else if w > 0x3e82c578 {
        t = expm1f(2.0f32 * x);
        t = t / (t + 2.0f32);
    } else if w >= 0x00800000 {
        t = expm1f(-2.0f32 * x);
        t = -t / (t + 2.0f32);
    } else {
        t = x;
    }
    return if sign {
        -t
    } else {
        t
    };
}

const LN2: f64 = 0.693147180559945309417232121458176568;
const LN2F: f32 = 0.693147180559945309417232121458176568f32;

/// Computes the inverse hyperbolic sine of `x0` (`f64`).
@export("asinh")
pub fn asinh(x0: f64) f64 {
    let e = (bits(x0) >> 52 & 0x7ff) as u32;
    let s = bits(x0) >> 63 != 0;
    let mut x = dbl(bits(x0) & 0x7fffffffffffffff);
    if e >= 0x3ff + 26 {
        x = log(x) + LN2;
    } else if e >= 0x3ff + 1 {
        x = log(2.0 * x + 1.0 / (sqrt(x * x + 1.0) + x));
    } else if e >= 0x3ff - 26 {
        x = log1p(x + x * x / (sqrt(x * x + 1.0) + 1.0));
    }
    return if s {
        -x
    } else {
        x
    };
}

/// Computes the inverse hyperbolic sine of `x0` (`f32`).
@export("asinhf")
pub fn asinhf(x0: f32) f32 {
    let i = bitsf(x0) & 0x7fffffff;
    let s = bitsf(x0) >> 31 != 0;
    let mut x = flt(i);
    if i >= 0x3f800000 + (12 << 23) {
        x = logf(x) + LN2F;
    } else if i >= 0x3f800000 + (1 << 23) {
        x = logf(2.0f32 * x + 1.0f32 / (sqrtf(x * x + 1.0f32) + x));
    } else if i >= 0x3f800000 - (12 << 23) {
        x = log1pf(x + x * x / (sqrtf(x * x + 1.0f32) + 1.0f32));
    }
    return if s {
        -x
    } else {
        x
    };
}

/// Computes the inverse hyperbolic cosine of `x0` (`NaN` for `x0 < 1`, `f64`).
@export("acosh")
pub fn acosh(x: f64) f64 {
    let se = (bits(x) >> 52) as u32;
    if (se & 0x7ff) < 0x3ff + 1 {
        return log1p(x - 1.0 + sqrt((x - 1.0) * (x - 1.0) + 2.0 * (x - 1.0)));
    }
    if se < 0x3ff + 26 {
        return log(2.0 * x - 1.0 / (x + sqrt(x * x - 1.0)));
    }
    return log(x) + LN2;
}

/// Computes the inverse hyperbolic cosine of `x0` (`NaN` for `x0 < 1`, `f32`).
@export("acoshf")
pub fn acoshf(x: f32) f32 {
    let u = bitsf(x);
    let a = u & 0x7fffffff;
    if a < 0x3f800000 + (1 << 23) {
        return log1pf(x - 1.0f32 + sqrtf((x - 1.0f32) * (x - 1.0f32) + 2.0f32 * (x - 1.0f32)));
    }
    if u < 0x3f800000 + (12 << 23) {
        return logf(2.0f32 * x - 1.0f32 / (x + sqrtf(x * x - 1.0f32)));
    }
    return logf(x) + LN2F;
}

/// Computes the inverse hyperbolic tangent of `x0` (`f64`).
@export("atanh")
pub const fn atanh(x: f64) f64 {
    let e = (bits(x) >> 52 & 0x7ff) as u32;
    let s = bits(x) >> 63 != 0;
    let mut y = dbl(bits(x) & 0x7fffffffffffffff);
    if e < 0x3ff - 1 {
        if e >= 0x3ff - 32 {
            y = 0.5 * log1p(2.0 * y + 2.0 * y * y / (1.0 - y));
        }
    } else {
        y = 0.5 * log1p(2.0 * (y / (1.0 - y)));
    }
    return if s {
        -y
    } else {
        y
    };
}

/// Computes the inverse hyperbolic tangent of `x0` (`f32`).
@export("atanhf")
pub const fn atanhf(x: f32) f32 {
    let s = bitsf(x) >> 31 != 0;
    let u = bitsf(x) & 0x7fffffff;
    let mut y = flt(u);
    if u < 0x3f800000 - (1 << 23) {
        if u >= 0x3f800000 - (32 << 23) {
            y = 0.5f32 * log1pf(2.0f32 * y + 2.0f32 * y * y / (1.0f32 - y));
        }
    } else {
        y = 0.5f32 * log1pf(2.0f32 * (y / (1.0f32 - y)));
    }
    return if s {
        -y
    } else {
        y
    };
}

const CB1: u32 = 715094163;
const CB2: u32 = 696219795;
const CP0: f64 = 1.87595182427177009643;
const CP1: f64 = -1.88497979543377169875;
const CP2: f64 = 1.621429720105354466140;
const CP3: f64 = -0.758397934778766047437;
const CP4: f64 = 0.145996192886612446982;

/// Computes the real cube root of `x` (`f64`).
@export("cbrt")
pub const fn cbrt(x: f64) f64 {
    let mut ui = bits(x);
    let mut hx = (ui >> 32 & 0x7fffffff) as u32;
    if hx >= 0x7ff00000 {
        return x + x;
    }
    if hx < 0x00100000 {
        ui = bits(x * 0x1p54);
        hx = (ui >> 32 & 0x7fffffff) as u32;
        if hx == 0 {
            return x;
        }
        hx = hx / 3 + CB2;
    } else {
        hx = hx / 3 + CB1;
    }
    ui &= 1u64 << 63;
    ui |= hx as u64 << 32;
    let mut t = dbl(ui);
    let mut r = t * t * (t / x);
    t = t * (CP0 + r * (CP1 + r * CP2) + r * r * r * (CP3 + r * CP4));
    t = dbl(bits(t) + 0x80000000 & 0xffffffffc0000000);
    let s = t * t;
    r = x / s;
    let w = t + t;
    r = (r - t) / (w + r);
    t = t + t * r;
    return t;
}

const CB1F: u32 = 709958130;
const CB2F: u32 = 642849266;

/// Computes the real cube root of `x` (`f32`).
@export("cbrtf")
pub const fn cbrtf(x: f32) f32 {
    let mut ui = bitsf(x);
    let mut hx = ui & 0x7fffffff;
    if hx >= 0x7f800000 {
        return x + x;
    }
    if hx < 0x00800000 {
        if hx == 0 {
            return x;
        }
        ui = bitsf(x * 0x1p24f32);
        hx = ui & 0x7fffffff;
        hx = hx / 3 + CB2F;
    } else {
        hx = hx / 3 + CB1F;
    }
    ui &= 0x80000000;
    ui |= hx;
    let xd = x as f64;
    let mut t = flt(ui) as f64;
    let mut r = t * t * t;
    t = t * (xd + xd + r) / (xd + r + r);
    r = t * t * t;
    t = t * (xd + xd + r) / (xd + r + r);
    return t as f32;
}

const fn sq(hi_: &mut f64, lo_: &mut f64, x: f64) {
    let xc = x * (0x1p27 + 1.0);
    let xh = x - xc + xc;
    let xl = x - xh;
    *hi_ = x * x;
    *lo_ = xh * xh - *hi_ + 2.0 * xh * xl + xl * xl;
}

/// Computes `sqrt(x0^2 + y0^2)` without undue intermediate overflow or underflow (`f64`).
@export("hypot")
pub fn hypot(x0: f64, y0: f64) f64 {
    let mut ux = bits(x0) & ~0u64 >> 1;
    let mut uy = bits(y0) & ~0u64 >> 1;
    if ux < uy {
        let ut = ux;
        ux = uy;
        uy = ut;
    }
    let ex = (ux >> 52) as i32;
    let ey = (uy >> 52) as i32;
    let mut x = dbl(ux);
    let mut y = dbl(uy);
    if ey == 0x7ff {
        return y;
    }
    if ex == 0x7ff || uy == 0 {
        return x;
    }
    if ex - ey > 64 {
        return x + y;
    }
    let mut z: f64 = 1.0;
    if ex > 0x3ff + 510 {
        z = 0x1p700;
        x *= 0x1p-700;
        y *= 0x1p-700;
    } else if ey < 0x3ff - 450 {
        z = 0x1p-700;
        x *= 0x1p700;
        y *= 0x1p700;
    }
    let mut hx: f64 = 0.0;
    let mut lx: f64 = 0.0;
    let mut hy: f64 = 0.0;
    let mut ly: f64 = 0.0;
    sq(&mut hx, &mut lx, x);
    sq(&mut hy, &mut ly, y);
    return z * sqrt(ly + lx + hy + hx);
}

/// Computes `sqrt(x0^2 + y0^2)` without undue intermediate overflow or underflow (`f32`).
@export("hypotf")
pub fn hypotf(x0: f32, y0: f32) f32 {
    let mut ux = bitsf(x0) & ~0u32 >> 1;
    let mut uy = bitsf(y0) & ~0u32 >> 1;
    if ux < uy {
        let ut = ux;
        ux = uy;
        uy = ut;
    }
    let mut x = flt(ux);
    let mut y = flt(uy);
    if uy == 0xff << 23 {
        return y;
    }
    if ux >= 0xff << 23 || uy == 0 || ux - uy >= 25 << 23 {
        return x + y;
    }
    let mut z: f32 = 1.0f32;
    if ux >= 0x7f + 60 << 23 {
        z = 0x1p90f32;
        x *= 0x1p-90f32;
        y *= 0x1p-90f32;
    } else if uy < 0x7f - 60 << 23 {
        z = 0x1p-90f32;
        x *= 0x1p90f32;
        y *= 0x1p90f32;
    }
    return z * sqrtf((x as f64 * x as f64 + y as f64 * y as f64) as f32);
}
/// Splits `x` into normalized significand in `[0.5, 1)` and base-2 exponent `*e` (`f64`).
@export("frexp")
pub fn frexp(x: f64, e: *mut i32) f64 {
    let i = bits(x);
    let ee = (i >> 52 & 0x7ff) as i32;
    if ee == 0 {
        if x != 0.0 {
            let y = frexp(x * 0x1p64, e);
            unsafe *e -= 64;
            return y;
        }
        unsafe *e = 0;
        return x;
    }
    if ee == 0x7ff {
        unsafe *e = 0;
        return x;
    }
    unsafe *e = ee - 0x3fe;
    return dbl(i & 0x800fffffffffffff | 0x3fe0000000000000);
}

/// Splits `x` into normalized significand in `[0.5, 1)` and base-2 exponent `*e` (`f32`).
@export("frexpf")
pub fn frexpf(x: f32, e: *mut i32) f32 {
    let i = bitsf(x);
    let ee = (i >> 23 & 0xff) as i32;
    if ee == 0 {
        if x != 0.0f32 {
            let y = frexpf((x as f64 * 0x1p64) as f32, e);
            unsafe *e -= 64;
            return y;
        }
        unsafe *e = 0;
        return x;
    }
    if ee == 0xff {
        unsafe *e = 0;
        return x;
    }
    unsafe *e = ee - 0x7e;
    return flt(i & 0x807fffff | 0x3f000000);
}

/// Splits `x` into signed fractional return value and integer part stored in `*ip` (`f64`).
@export("modf")
pub const fn modf(x: f64, ip: *mut f64) f64 {
    let i = bits(x);
    let e = (i >> 52 & 0x7ff) as i32 - 0x3ff;
    if e >= 52 {
        unsafe *ip = x;
        if e == 0x400 && i << 12 != 0 {
            return x;
        }
        return dbl(i & 1u64 << 63);
    }
    if e < 0 {
        unsafe *ip = dbl(i & 1u64 << 63);
        return x;
    }
    let mask = ~0u64 >> 12 >> e as u64;
    if (i & mask) == 0 {
        unsafe *ip = x;
        return dbl(i & 1u64 << 63);
    }
    let n = dbl(i & ~mask);
    unsafe *ip = n;
    return x - n;
}

/// Splits `x` into signed fractional return value and integer part stored in `*ip` (`f32`).
@export("modff")
pub const fn modff(x: f32, ip: *mut f32) f32 {
    let i = bitsf(x);
    let e = (i >> 23 & 0xff) as i32 - 0x7f;
    if e >= 23 {
        unsafe *ip = x;
        if e == 0x80 && i << 9 != 0 {
            return x;
        }
        return flt(i & 0x80000000);
    }
    if e < 0 {
        unsafe *ip = flt(i & 0x80000000);
        return x;
    }
    let mask = 0x007fffffu32 >> e as u32;
    if (i & mask) == 0 {
        unsafe *ip = x;
        return flt(i & 0x80000000);
    }
    let n = flt(i & ~mask);
    unsafe *ip = n;
    return x - n;
}

/// Returns the next representable `f64` value after `x` in the direction of `y`.
@export("nextafter")
pub const fn nextafter(x: f64, y: f64) f64 {
    if x != x || y != y {
        return x + y;
    }
    let mut ux = bits(x);
    let uy = bits(y);
    if ux == uy {
        return y;
    }
    let ax = ux & ~0u64 >> 1;
    let ay = uy & ~0u64 >> 1;
    if ax == 0 {
        if ay == 0 {
            return y;
        }
        ux = uy & 1u64 << 63 | 1;
    } else if ax > ay || ((ux ^ uy) & 1u64 << 63) != 0 {
        ux -= 1;
    } else {
        ux += 1;
    }
    return dbl(ux);
}

/// Returns the next representable `f32` value after `x` in the direction of `y`.
@export("nextafterf")
pub const fn nextafterf(x: f32, y: f32) f32 {
    if x != x || y != y {
        return x + y;
    }
    let mut ux = bitsf(x);
    let uy = bitsf(y);
    if ux == uy {
        return y;
    }
    let ax = ux & 0x7fffffff;
    let ay = uy & 0x7fffffff;
    if ax == 0 {
        if ay == 0 {
            return y;
        }
        ux = uy & 0x80000000 | 1;
    } else if ax > ay || ((ux ^ uy) & 0x80000000) != 0 {
        ux -= 1;
    } else {
        ux += 1;
    }
    return flt(ux);
}
/// Sign (`+1` or `-1`) of `Gamma(x)` set by the most recent [`lgamma`] or [`lgammaf`] call.
@export("signgam")
pub static mut SIGNGAM: i32 = 0;

/// Scales `x` by `2^n0` efficiently without intermediate overflow where representable.
@export("scalbn")
pub const fn scalbn(x: f64, n0: i32) f64 {
    return scalbn_impl(x, n0);
}

/// Returns `e^x` for `f64`.
@export("exp")
pub const fn exp(x: f64) f64 {
    return exp_impl(x);
}

/// Returns `2^x` for `f64`.
@export("exp2")
pub const fn exp2(x: f64) f64 {
    return exp2_impl(x);
}

/// Returns the natural logarithm `ln(x)` for `f64`.
@export("log")
pub const fn log(x: f64) f64 {
    return log_impl(x);
}

/// Returns the base-2 logarithm `log2(x)` for `f64`.
@export("log2")
pub const fn log2(x: f64) f64 {
    return log2_impl(x);
}

/// Returns `x^y` for `f64`.
@export("pow")
pub fn pow(x: f64, y: f64) f64 {
    return pow_impl(x, y);
}

/// Returns `e^x` for `f32`.
@export("expf")
pub const fn expf(x: f32) f32 {
    return expf_impl(x);
}

/// Returns `2^x` for `f32`.
@export("exp2f")
pub const fn exp2f(x: f32) f32 {
    return exp2f_impl(x);
}

/// Returns the natural logarithm `ln(x)` for `f32`.
@export("logf")
pub const fn logf(x: f32) f32 {
    return logf_impl(x);
}

/// Returns the base-2 logarithm `log2(x)` for `f32`.
@export("log2f")
pub const fn log2f(x: f32) f32 {
    return log2f_impl(x);
}

/// Returns `x^y` for `f32`.
@export("powf")
pub const fn powf(x: f32, y: f32) f32 {
    return powf_impl(x, y);
}

/// Returns `sin(x)` for `f64`.
@export("sin")
pub fn sin(x: f64) f64 {
    return sin_impl(x);
}

/// Returns `cos(x)` for `f64`.
@export("cos")
pub fn cos(x: f64) f64 {
    return cos_impl(x);
}

/// Returns `tan(x)` for `f64`.
@export("tan")
pub fn tan(x: f64) f64 {
    return tan_impl(x);
}

/// Returns `sin(x)` for `f32`.
@export("sinf")
pub fn sinf(x: f32) f32 {
    return sinf_impl(x);
}

/// Returns `cos(x)` for `f32`.
@export("cosf")
pub fn cosf(x: f32) f32 {
    return cosf_impl(x);
}

/// Returns `tan(x)` for `f32`.
@export("tanf")
pub fn tanf(x: f32) f32 {
    return tanf_impl(x);
}

/// Returns the error function `erf(x)` for `f64`.
@export("erf")
pub fn erf(x: f64) f64 {
    return erf_impl(x);
}

/// Returns the error function `erf(x)` for `f32`.
@export("erff")
pub fn erff(x: f32) f32 {
    return erff_impl(x);
}

/// Returns the complementary error function `erfc(x)` for `f64`.
@export("erfc")
pub fn erfc(x: f64) f64 {
    return erfc_impl(x);
}

/// Returns the complementary error function `erfc(x)` for `f32`.
@export("erfcf")
pub fn erfcf(x: f32) f32 {
    return erfcf_impl(x);
}

/// Returns `ln(|gamma(x)|)` for `f64` and stores the sign in `SIGNGAM`.
@export("lgamma")
pub fn lgamma(x: f64) f64 {
    let mut s: i32 = 0;
    let r = lgamma_r(x, &mut s);
    unsafe SIGNGAM = s;
    return r;
}

/// Returns `ln(|gamma(x)|)` for `f32` and stores the sign in `SIGNGAM`.
@export("lgammaf")
pub fn lgammaf(x: f32) f32 {
    let mut s: i32 = 0;
    let r = lgammaf_r(x, &mut s);
    unsafe SIGNGAM = s;
    return r;
}

/// Returns the gamma function `gamma(x0)` for `f64`.
@export("tgamma")
pub fn tgamma(x0: f64) f64 {
    return tgamma_impl(x0);
}

/// Returns the gamma function `gamma(x0)` for `f32`.
@export("tgammaf")
pub fn tgammaf(x0: f32) f32 {
    return tgammaf_impl(x0);
}
