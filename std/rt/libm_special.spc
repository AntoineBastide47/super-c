// WASI libm trigonometric, error, and gamma function kernels.
import std::rt::libm_exp as *;

const IPIO2: [i32; 66] = [
    0xA2F983,
    0x6E4E44,
    0x1529FC,
    0x2757D1,
    0xF534DD,
    0xC0DB62,
    0x95993C,
    0x439041,
    0xFE5163,
    0xABDEBB,
    0xC561B7,
    0x246E3A,
    0x424DD2,
    0xE00649,
    0x2EEA09,
    0xD1921C,
    0xFE1DEB,
    0x1CB129,
    0xA73EE8,
    0x8235F5,
    0x2EBB44,
    0x84E99C,
    0x7026B4,
    0x5F7E41,
    0x3991D6,
    0x398353,
    0x39F49C,
    0x845F8B,
    0xBDF928,
    0x3B1FF8,
    0x97FFDE,
    0x05980F,
    0xEF2F11,
    0x8B5A0A,
    0x6D1F6D,
    0x367ECF,
    0x27CB09,
    0xB74F46,
    0x3F669E,
    0x5FEA2D,
    0x7527BA,
    0xC7EBE5,
    0xF17B3D,
    0x0739F7,
    0x8A5292,
    0xEA6BFB,
    0x5FB11F,
    0x8D5D08,
    0x560330,
    0x46FC7B,
    0x6BABF0,
    0xCFBC20,
    0x9AF436,
    0x1DA9E3,
    0x91615E,
    0xE61B08,
    0x659985,
    0x5F14A0,
    0x68408D,
    0xFFD880,
    0x4D7327,
    0x310606,
    0x1556CA,
    0x73A8C9,
    0x60E27B,
    0xC08C6B,
];

const PIO2: [f64; 8] = [
    1.57079625129699707031e+00,
    7.54978941586159635335e-08,
    5.39030252995776476554e-15,
    3.28200341580791294123e-22,
    1.27065575308067607349e-29,
    1.22933308981111328932e-36,
    2.73370053816464559624e-44,
    2.16741683877804819444e-51,
];

// Payne-Hanek multi-precision range reduction of `x[0..nx]` (24-bit limbs scaled by `2^e0`)
// modulo `pi/2`. Writes reduced remainder into `y[0]` (and correction `y[1]` when `prec != 0`)
// and returns the quadrant `n & 7`.
fn rem_pio2_large(x: &[f64; 3], y: &mut [f64; 2], e0: i32, nx: i32, prec: i32) i32 {
    let mut iq = [0i32; 20];
    let mut f: [f64; 20] = [0.0; 20];
    let mut fq: [f64; 20] = [0.0; 20];
    let mut q: [f64; 20] = [0.0; 20];
    let jk: i32 = if prec == 0 {
        3
    } else {
        4
    };
    let jp = jk;
    let jx = nx - 1;
    let mut jv = (e0 - 3) / 24;
    if jv < 0 {
        jv = 0;
    }
    let mut q0 = e0 - 24 * (jv + 1);
    let mut j = jv - jx;
    let m = jx + jk;
    // Convolve input limbs with the relevant window of `2/pi` (`IPIO2`) in 24-bit base.
    for i in 0..(m + 1) as usize {
        f[i] = if j < 0 {
            0.0
        } else {
            IPIO2[j as usize] as f64
        };
        j += 1;
    }
    for i in 0..(jk + 1) as usize {
        let mut fw: f64 = 0.0;
        for jj in 0..(jx + 1) as usize {
            fw += x[jj] * f[jx as usize + i - jj];
        }
        q[i] = fw;
    }
    // Extract integer quadrant `n`, center the fraction into `[-0.5, 0.5]`, and recompute
    // extra limbs if catastrophic cancellation zeros the leading fractional words.
    let mut jz = jk;
    let mut z: f64 = 0.0;
    let mut n: i32 = 0;
    let mut ih: i32 = 0;
    loop {
        let mut i: usize = 0;
        let mut jj = jz as usize;
        z = q[jz as usize];
        while jj > 0 {
            let fw = ((0x1p-24 * z) as i32) as f64;
            iq[i] = (z - 0x1p24 * fw) as i32;
            z = q[jj - 1] + fw;
            i += 1;
            jj -= 1;
        }
        z = scalbn_impl(z, q0);
        z -= 8.0 * floor(z * 0.125);
        n = z as i32;
        z -= n as f64;
        ih = 0;
        let top = (jz - 1) as usize;
        if q0 > 0 {
            let i2 = iq[top] >> 24 - q0;
            n += i2;
            iq[top] -= i2 << 24 - q0;
            ih = iq[top] >> 23 - q0;
        } else if q0 == 0 {
            ih = iq[top] >> 23;
        } else if z >= 0.5 {
            ih = 2;
        }
        if ih > 0 {
            n += 1;
            let mut carry = 0;
            for k in 0..jz as usize {
                let jw = iq[k];
                if carry == 0 {
                    if jw != 0 {
                        carry = 1;
                        iq[k] = 0x1000000 - jw;
                    }
                } else {
                    iq[k] = 0xffffff - jw;
                }
            }
            if q0 > 0 {
                if q0 == 1 {
                    iq[top] &= 0x7fffff;
                } else if q0 == 2 {
                    iq[top] &= 0x3fffff;
                }
            }
            if ih == 2 {
                z = 1.0 - z;
                if carry != 0 {
                    z -= scalbn_impl(1.0, q0);
                }
            }
        }
        if z == 0.0 {
            let mut jw = 0;
            let mut k = jz - 1;
            while k >= jk {
                jw |= iq[k as usize];
                k -= 1;
            }
            if jw == 0 {
                let mut kk: i32 = 1;
                while iq[(jk - kk) as usize] == 0 {
                    kk += 1;
                }
                for ii in (jz + 1) as usize..(jz + kk + 1) as usize {
                    f[jx as usize + ii] = IPIO2[jv as usize + ii] as f64;
                    let mut fw: f64 = 0.0;
                    for jj2 in 0..(jx + 1) as usize {
                        fw += x[jj2] * f[jx as usize + ii - jj2];
                    }
                    q[ii] = fw;
                }
                jz += kk;
                continue;
            }
        }
        break;
    }
    // Strip leading zeros and multiply the fractional limbs by `pi/2` (`PIO2`) to form `y[0..2]`.
    if z == 0.0 {
        jz -= 1;
        q0 -= 24;
        while iq[jz as usize] == 0 {
            jz -= 1;
            q0 -= 24;
        }
    } else {
        z = scalbn_impl(z, 0 - q0);
        if z >= 0x1p24 {
            let fw = ((0x1p-24 * z) as i32) as f64;
            iq[jz as usize] = (z - 0x1p24 * fw) as i32;
            jz += 1;
            q0 += 24;
            iq[jz as usize] = fw as i32;
        } else {
            iq[jz as usize] = z as i32;
        }
    }
    let mut fw = scalbn_impl(1.0, q0);
    let mut i = jz;
    while i >= 0 {
        q[i as usize] = fw * iq[i as usize] as f64;
        fw *= 0x1p-24;
        i -= 1;
    }
    i = jz;
    while i >= 0 {
        let mut fw2: f64 = 0.0;
        let mut k: i32 = 0;
        while k <= jp && k <= jz - i {
            fw2 += PIO2[k as usize] * q[(i + k) as usize];
            k += 1;
        }
        fq[(jz - i) as usize] = fw2;
        i -= 1;
    }
    let mut fw3: f64 = 0.0;
    i = jz;
    while i >= 0 {
        fw3 += fq[i as usize];
        i -= 1;
    }
    y[0] = if ih == 0 {
        fw3
    } else {
        -fw3
    };
    if prec != 0 {
        fw3 = fq[0] - fw3;
        for ii in 1..(jz + 1) as usize {
            fw3 += fq[ii];
        }
        y[1] = if ih == 0 {
            fw3
        } else {
            -fw3
        };
    }
    return n & 7;
}

const TOINT_R: f64 = 1.5 / 2.220446049250313e-16;
const INVPIO2: f64 = 6.36619772367581382433e-01;
const PIO2_1: f64 = 1.57079632673412561417e+00;
const PIO2_1T: f64 = 6.07710050650619224932e-11;
const PIO2_2: f64 = 6.07710050630396597660e-11;
const PIO2_2T: f64 = 2.02226624879595063154e-21;
const PIO2_3: f64 = 2.02226624871116645580e-21;
const PIO2_3T: f64 = 8.47842766036889956997e-32;

const fn rem_pio2_medium(x: f64, ix: u32, y: &mut [f64; 2]) i32 {
    let fn_ = x * INVPIO2 + TOINT_R - TOINT_R;
    let n = fn_ as i32;
    let mut r = x - fn_ * PIO2_1;
    let mut w = fn_ * PIO2_1T;
    y[0] = r - w;
    let mut ey = (bits(y[0]) >> 52 & 0x7ff) as i32;
    let ex = (ix >> 20) as i32;
    if ex - ey > 16 {
        let mut t = r;
        w = fn_ * PIO2_2;
        r = t - w;
        w = fn_ * PIO2_2T - (t - r - w);
        y[0] = r - w;
        ey = (bits(y[0]) >> 52 & 0x7ff) as i32;
        if ex - ey > 49 {
            t = r;
            w = fn_ * PIO2_3;
            r = t - w;
            w = fn_ * PIO2_3T - (t - r - w);
            y[0] = r - w;
        }
    }
    y[1] = r - y[0] - w;
    return n;
}

fn rem_pio2(x: f64, y: &mut [f64; 2]) i32 {
    let u = bits(x);
    let sign = u >> 63 != 0;
    let ix = (u >> 32 & 0x7fffffff) as u32;
    if ix <= 0x400f6a7a {
        if (ix & 0xfffff) == 0x921fb {
            return rem_pio2_medium(x, ix, y);
        }
        if ix <= 0x4002d97c {
            if !sign {
                let z = x - PIO2_1;
                y[0] = z - PIO2_1T;
                y[1] = z - y[0] - PIO2_1T;
                return 1;
            }
            let z = x + PIO2_1;
            y[0] = z + PIO2_1T;
            y[1] = z - y[0] + PIO2_1T;
            return -1;
        }
        if !sign {
            let z = x - 2.0 * PIO2_1;
            y[0] = z - 2.0 * PIO2_1T;
            y[1] = z - y[0] - 2.0 * PIO2_1T;
            return 2;
        }
        let z = x + 2.0 * PIO2_1;
        y[0] = z + 2.0 * PIO2_1T;
        y[1] = z - y[0] + 2.0 * PIO2_1T;
        return -2;
    }
    if ix <= 0x401c463b {
        if ix <= 0x4015fdbc {
            if ix == 0x4012d97c {
                return rem_pio2_medium(x, ix, y);
            }
            if !sign {
                let z = x - 3.0 * PIO2_1;
                y[0] = z - 3.0 * PIO2_1T;
                y[1] = z - y[0] - 3.0 * PIO2_1T;
                return 3;
            }
            let z = x + 3.0 * PIO2_1;
            y[0] = z + 3.0 * PIO2_1T;
            y[1] = z - y[0] + 3.0 * PIO2_1T;
            return -3;
        }
        if ix == 0x401921fb {
            return rem_pio2_medium(x, ix, y);
        }
        if !sign {
            let z = x - 4.0 * PIO2_1;
            y[0] = z - 4.0 * PIO2_1T;
            y[1] = z - y[0] - 4.0 * PIO2_1T;
            return 4;
        }
        let z = x + 4.0 * PIO2_1;
        y[0] = z + 4.0 * PIO2_1T;
        y[1] = z - y[0] + 4.0 * PIO2_1T;
        return -4;
    }
    if ix < 0x413921fb {
        return rem_pio2_medium(x, ix, y);
    }
    if ix >= 0x7ff00000 {
        y[0] = x - x;
        y[1] = y[0];
        return 0;
    }
    let mut z = dbl(u & ~0u64 >> 12 | (0x3ff + 23) as u64 << 52);
    let mut tx: [f64; 3] = [0.0; 3];
    let mut ty: [f64; 2] = [0.0; 2];
    let mut i: usize = 0;
    while i < 2 {
        tx[i] = (z as i32) as f64;
        z = (z - tx[i]) * 0x1p24;
        i += 1;
    }
    tx[i] = z;
    while tx[i] == 0.0 {
        i -= 1;
    }
    let n = rem_pio2_large(&tx, &mut ty, (ix >> 20) as i32 - (0x3ff + 23), (i + 1) as i32, 1);
    if sign {
        y[0] = -ty[0];
        y[1] = -ty[1];
        return 0 - n;
    }
    y[0] = ty[0];
    y[1] = ty[1];
    return n;
}

const PIO2F_1: f64 = 1.57079631090164184570e+00;
const PIO2F_1T: f64 = 1.58932547735281966916e-08;

fn rem_pio2f(x: f32, y: &mut f64) i32 {
    let u = bitsf(x);
    let ix = u & 0x7fffffff;
    if ix < 0x4dc90fdb {
        let fn_ = x as f64 * INVPIO2 + TOINT_R - TOINT_R;
        let n = fn_ as i32;
        *y = x as f64 - fn_ * PIO2F_1 - fn_ * PIO2F_1T;
        return n;
    }
    if ix >= 0x7f800000 {
        *y = x - x;
        return 0;
    }
    let sign = u >> 31 != 0;
    let e0 = (ix >> 23) as i32 - (0x7f + 23);
    let tx = [flt(ix - (e0 as u32 << 23)) as f64, 0.0, 0.0];
    let mut ty: [f64; 2] = [0.0; 2];
    let n = rem_pio2_large(&tx, &mut ty, e0, 1, 0);
    if sign {
        *y = -ty[0];
        return 0 - n;
    }
    *y = ty[0];
    return n;
}

const S1: f64 = -1.66666666666666324348e-01;
const S2: f64 = 8.33333333332248946124e-03;
const S3: f64 = -1.98412698298579493134e-04;
const S4: f64 = 2.75573137070700676789e-06;
const S5: f64 = -2.50507602534068634195e-08;
const S6: f64 = 1.58969099521155010221e-10;

const fn k_sin(x: f64, y: f64, iy: i32) f64 {
    let z = x * x;
    let w = z * z;
    let r = S2 + z * (S3 + z * S4) + z * w * (S5 + z * S6);
    let v = z * x;
    if iy == 0 {
        return x + v * (S1 + z * r);
    }
    return x - (z * (0.5 * y - v * r) - y - v * S1);
}

const C1: f64 = 4.16666666666666019037e-02;
const C2: f64 = -1.38888888888741095749e-03;
const C3: f64 = 2.48015872894767294178e-05;
const C4: f64 = -2.75573143513906633035e-07;
const C5: f64 = 2.08757232129817482790e-09;
const C6: f64 = -1.13596475577881948265e-11;

const fn k_cos(x: f64, y: f64) f64 {
    let z = x * x;
    let mut w = z * z;
    let r = z * (C1 + z * (C2 + z * C3)) + w * w * (C4 + z * (C5 + z * C6));
    let hz = 0.5 * z;
    w = 1.0 - hz;
    return w + (1.0 - w - hz + (z * r - x * y));
}

const TT: [f64; 13] = [
    3.33333333333334091986e-01,
    1.33333333333201242699e-01,
    5.39682539762260521377e-02,
    2.18694882948595424599e-02,
    8.86323982359930005737e-03,
    3.59207910759131235356e-03,
    1.45620945432529025516e-03,
    5.88041240820264096874e-04,
    2.46463134818469906812e-04,
    7.81794442939557092300e-05,
    7.14072491382608190305e-05,
    -1.85586374855275456654e-05,
    2.59073051863633712884e-05,
];
const PIO4: f64 = 7.85398163397448278999e-01;
const PIO4LO: f64 = 3.06161699786838301793e-17;

const fn k_tan(x0: f64, y0: f64, odd: i32) f64 {
    let mut x = x0;
    let mut y = y0;
    let hx = hi(x);
    let big = (hx & 0x7fffffff) >= 0x3FE59428;
    let sign = hx >> 31 != 0;
    if big {
        if sign {
            x = -x;
            y = -y;
        }
        x = PIO4 - x + (PIO4LO - y);
        y = 0.0;
    }
    let z = x * x;
    let mut w = z * z;
    let mut r = TT[1] + w * (TT[3] + w * (TT[5] + w * (TT[7] + w * (TT[9] + w * TT[11]))));
    let mut v = z * (TT[2] + w * (TT[4] + w * (TT[6] + w * (TT[8] + w * (TT[10] + w * TT[12])))));
    let mut s = z * x;
    r = y + z * (s * (r + v) + y) + s * TT[0];
    w = x + r;
    if big {
        s = (1 - 2 * odd) as f64;
        v = s - 2.0 * (x + (r - w * w / (w + s)));
        return if sign {
            -v
        } else {
            v
        };
    }
    if odd == 0 {
        return w;
    }
    let w0 = dbl(bits(w) & 0xFFFFFFFF00000000);
    v = r - (w0 - x);
    let a = -1.0 / w;
    let a0 = dbl(bits(a) & 0xFFFFFFFF00000000);
    return a0 + a * (1.0 + a0 * w0 + a0 * v);
}

/// Computes the sine of `x` in radians (`f64`).
pub(package) fn sin_impl(x: f64) f64 {
    let ix = hi(x) & 0x7fffffff;
    if ix <= 0x3fe921fb {
        if ix < 0x3e500000 {
            return x;
        }
        return k_sin(x, 0.0, 0);
    }
    if ix >= 0x7ff00000 {
        return x - x;
    }
    let mut y: [f64; 2] = [0.0; 2];
    let n = rem_pio2(x, &mut y) as u32;
    let k = n & 3;
    if k == 0 {
        return k_sin(y[0], y[1], 1);
    }
    if k == 1 {
        return k_cos(y[0], y[1]);
    }
    if k == 2 {
        return -k_sin(y[0], y[1], 1);
    }
    return -k_cos(y[0], y[1]);
}

/// Computes the cosine of `x` in radians (`f64`).
pub(package) fn cos_impl(x: f64) f64 {
    let ix = hi(x) & 0x7fffffff;
    if ix <= 0x3fe921fb {
        if ix < 0x3e46a09e {
            return 1.0;
        }
        return k_cos(x, 0.0);
    }
    if ix >= 0x7ff00000 {
        return x - x;
    }
    let mut y: [f64; 2] = [0.0; 2];
    let n = rem_pio2(x, &mut y) as u32;
    let k = n & 3;
    if k == 0 {
        return k_cos(y[0], y[1]);
    }
    if k == 1 {
        return -k_sin(y[0], y[1], 1);
    }
    if k == 2 {
        return -k_cos(y[0], y[1]);
    }
    return k_sin(y[0], y[1], 1);
}

/// Computes the tangent of `x` in radians (`f64`).
pub(package) fn tan_impl(x: f64) f64 {
    let ix = hi(x) & 0x7fffffff;
    if ix <= 0x3fe921fb {
        if ix < 0x3e400000 {
            return x;
        }
        return k_tan(x, 0.0, 0);
    }
    if ix >= 0x7ff00000 {
        return x - x;
    }
    let mut y: [f64; 2] = [0.0; 2];
    let n = rem_pio2(x, &mut y) as u32;
    return k_tan(y[0], y[1], (n & 1) as i32);
}

const SF1: f64 = -0x15555554cbac77.0p-55;
const SF2: f64 = 0x111110896efbb2.0p-59;
const SF3: f64 = -0x1a00f9e2cae774.0p-65;
const SF4: f64 = 0x16cd878c3b46a7.0p-71;

const fn k_sindf(x: f64) f32 {
    let z = x * x;
    let w = z * z;
    let r = SF3 + z * SF4;
    let s = z * x;
    return (x + s * (SF1 + z * SF2) + s * w * r) as f32;
}

const CF0: f64 = -0x1ffffffd0c5e81.0p-54;
const CF1: f64 = 0x155553e1053a42.0p-57;
const CF2: f64 = -0x16c087e80f1e27.0p-62;
const CF3: f64 = 0x199342e0ee5069.0p-68;

const fn k_cosdf(x: f64) f32 {
    let z = x * x;
    let w = z * z;
    let r = CF2 + z * CF3;
    return (1.0 + z * CF0 + w * CF1 + w * z * r) as f32;
}

const TF: [f64; 6] = [
    0x15554d3418c99f.0p-54,
    0x1112fd38999f72.0p-55,
    0x1b54c91d865afe.0p-57,
    0x191df3908c33ce.0p-58,
    0x185dadfcecf44e.0p-61,
    0x1362b9bf971bcd.0p-59,
];

const fn k_tandf(x: f64, odd: i32) f32 {
    let z = x * x;
    let mut r = TF[4] + z * TF[5];
    let t = TF[2] + z * TF[3];
    let w = z * z;
    let s = z * x;
    let u = TF[0] + z * TF[1];
    r = x + s * u + s * w * (t + w * r);
    return if odd != 0 {
        -1.0 / r
    } else {
        r
    } as f32;
}

const PIO2_D1: f64 = 1.0 * 1.57079632679489661923;
const PIO2_D2: f64 = 2.0 * 1.57079632679489661923;
const PIO2_D3: f64 = 3.0 * 1.57079632679489661923;
const PIO2_D4: f64 = 4.0 * 1.57079632679489661923;

/// Computes the sine of `x` in radians (`f32`).
pub(package) fn sinf_impl(x: f32) f32 {
    let u = bitsf(x);
    let sign = u >> 31 != 0;
    let ix = u & 0x7fffffff;
    let xd = x as f64;
    if ix <= 0x3f490fda {
        if ix < 0x39800000 {
            return x;
        }
        return k_sindf(xd);
    }
    if ix <= 0x407b53d1 {
        if ix <= 0x4016cbe3 {
            if sign {
                return -k_cosdf(xd + PIO2_D1);
            }
            return k_cosdf(xd - PIO2_D1);
        }
        return k_sindf(
            if sign {
                -(xd + PIO2_D2)
            } else {
                -(xd - PIO2_D2)
            },
        );
    }
    if ix <= 0x40e231d5 {
        if ix <= 0x40afeddf {
            if sign {
                return k_cosdf(xd + PIO2_D3);
            }
            return -k_cosdf(xd - PIO2_D3);
        }
        return k_sindf(
            if sign {
                xd + PIO2_D4
            } else {
                xd - PIO2_D4
            },
        );
    }
    if ix >= 0x7f800000 {
        return x - x;
    }
    let mut y: f64 = 0.0;
    let n = rem_pio2f(x, &mut y) as u32;
    let k = n & 3;
    if k == 0 {
        return k_sindf(y);
    }
    if k == 1 {
        return k_cosdf(y);
    }
    if k == 2 {
        return k_sindf(-y);
    }
    return -k_cosdf(y);
}

/// Computes the cosine of `x` in radians (`f32`).
pub(package) fn cosf_impl(x: f32) f32 {
    let u = bitsf(x);
    let sign = u >> 31 != 0;
    let ix = u & 0x7fffffff;
    let xd = x as f64;
    if ix <= 0x3f490fda {
        if ix < 0x39800000 {
            return 1.0f32;
        }
        return k_cosdf(xd);
    }
    if ix <= 0x407b53d1 {
        if ix > 0x4016cbe3 {
            return -k_cosdf(
                if sign {
                    xd + PIO2_D2
                } else {
                    xd - PIO2_D2
                },
            );
        }
        if sign {
            return k_sindf(xd + PIO2_D1);
        }
        return k_sindf(PIO2_D1 - xd);
    }
    if ix <= 0x40e231d5 {
        if ix > 0x40afeddf {
            return k_cosdf(
                if sign {
                    xd + PIO2_D4
                } else {
                    xd - PIO2_D4
                },
            );
        }
        if sign {
            return k_sindf(-xd - PIO2_D3);
        }
        return k_sindf(xd - PIO2_D3);
    }
    if ix >= 0x7f800000 {
        return x - x;
    }
    let mut y: f64 = 0.0;
    let n = rem_pio2f(x, &mut y) as u32;
    let k = n & 3;
    if k == 0 {
        return k_cosdf(y);
    }
    if k == 1 {
        return k_sindf(-y);
    }
    if k == 2 {
        return -k_cosdf(y);
    }
    return k_sindf(y);
}

/// Computes the tangent of `x` in radians (`f32`).
pub(package) fn tanf_impl(x: f32) f32 {
    let u = bitsf(x);
    let sign = u >> 31 != 0;
    let ix = u & 0x7fffffff;
    let xd = x as f64;
    if ix <= 0x3f490fda {
        if ix < 0x39800000 {
            return x;
        }
        return k_tandf(xd, 0);
    }
    if ix <= 0x407b53d1 {
        if ix <= 0x4016cbe3 {
            return k_tandf(
                if sign {
                    xd + PIO2_D1
                } else {
                    xd - PIO2_D1
                },
                1,
            );
        }
        return k_tandf(
            if sign {
                xd + PIO2_D2
            } else {
                xd - PIO2_D2
            },
            0,
        );
    }
    if ix <= 0x40e231d5 {
        if ix <= 0x40afeddf {
            return k_tandf(
                if sign {
                    xd + PIO2_D3
                } else {
                    xd - PIO2_D3
                },
                1,
            );
        }
        return k_tandf(
            if sign {
                xd + PIO2_D4
            } else {
                xd - PIO2_D4
            },
            0,
        );
    }
    if ix >= 0x7f800000 {
        return x - x;
    }
    let mut y: f64 = 0.0;
    let n = rem_pio2f(x, &mut y) as u32;
    return k_tandf(y, (n & 1) as i32);
}
const EERX: f64 = 8.45062911510467529297e-01;
const EEFX8: f64 = 1.02703333676410069053e+00;
const EPP0: f64 = 1.28379167095512558561e-01;
const EPP1: f64 = -3.25042107247001499370e-01;
const EPP2: f64 = -2.84817495755985104766e-02;
const EPP3: f64 = -5.77027029648944159157e-03;
const EPP4: f64 = -2.37630166566501626084e-05;
const EQQ1: f64 = 3.97917223959155352819e-01;
const EQQ2: f64 = 6.50222499887672944485e-02;
const EQQ3: f64 = 5.08130628187576562776e-03;
const EQQ4: f64 = 1.32494738004321644526e-04;
const EQQ5: f64 = -3.96022827877536812320e-06;
const EPA0: f64 = -2.36211856075265944077e-03;
const EPA1: f64 = 4.14856118683748331666e-01;
const EPA2: f64 = -3.72207876035701323847e-01;
const EPA3: f64 = 3.18346619901161753674e-01;
const EPA4: f64 = -1.10894694282396677476e-01;
const EPA5: f64 = 3.54783043256182359371e-02;
const EPA6: f64 = -2.16637559486879084300e-03;
const EQA1: f64 = 1.06420880400844228286e-01;
const EQA2: f64 = 5.40397917702171048937e-01;
const EQA3: f64 = 7.18286544141962662868e-02;
const EQA4: f64 = 1.26171219808761642112e-01;
const EQA5: f64 = 1.36370839120290507362e-02;
const EQA6: f64 = 1.19844998467991074170e-02;
const ERA0: f64 = -9.86494403484714822705e-03;
const ERA1: f64 = -6.93858572707181764372e-01;
const ERA2: f64 = -1.05586262253232909814e+01;
const ERA3: f64 = -6.23753324503260060396e+01;
const ERA4: f64 = -1.62396669462573470355e+02;
const ERA5: f64 = -1.84605092906711035994e+02;
const ERA6: f64 = -8.12874355063065934246e+01;
const ERA7: f64 = -9.81432934416914548592e+00;
const ESA1: f64 = 1.96512716674392571292e+01;
const ESA2: f64 = 1.37657754143519042600e+02;
const ESA3: f64 = 4.34565877475229228821e+02;
const ESA4: f64 = 6.45387271733267880336e+02;
const ESA5: f64 = 4.29008140027567833386e+02;
const ESA6: f64 = 1.08635005541779435134e+02;
const ESA7: f64 = 6.57024977031928170135e+00;
const ESA8: f64 = -6.04244152148580987438e-02;
const ERB0: f64 = -9.86494292470009928597e-03;
const ERB1: f64 = -7.99283237680523006574e-01;
const ERB2: f64 = -1.77579549177547519889e+01;
const ERB3: f64 = -1.60636384855821916062e+02;
const ERB4: f64 = -6.37566443368389627722e+02;
const ERB5: f64 = -1.02509513161107724954e+03;
const ERB6: f64 = -4.83519191608651397019e+02;
const ESB1: f64 = 3.03380607434824582924e+01;
const ESB2: f64 = 3.25792512996573918826e+02;
const ESB3: f64 = 1.53672958608443695994e+03;
const ESB4: f64 = 3.19985821950859553908e+03;
const ESB5: f64 = 2.55305040643316442583e+03;
const ESB6: f64 = 4.74528541206955367215e+02;
const ESB7: f64 = -2.24409524465858183362e+01;

const EERXF: f32 = 8.4506291151e-01f32;
const EEFX8F: f32 = 1.0270333290e+00f32;
const EPP0F: f32 = 1.2837916613e-01f32;
const EPP1F: f32 = -3.2504209876e-01f32;
const EPP2F: f32 = -2.8481749818e-02f32;
const EPP3F: f32 = -5.7702702470e-03f32;
const EPP4F: f32 = -2.3763017452e-05f32;
const EQQ1F: f32 = 3.9791721106e-01f32;
const EQQ2F: f32 = 6.5022252500e-02f32;
const EQQ3F: f32 = 5.0813062117e-03f32;
const EQQ4F: f32 = 1.3249473704e-04f32;
const EQQ5F: f32 = -3.9602282413e-06f32;
const EPA0F: f32 = -2.3621185683e-03f32;
const EPA1F: f32 = 4.1485610604e-01f32;
const EPA2F: f32 = -3.7220788002e-01f32;
const EPA3F: f32 = 3.1834661961e-01f32;
const EPA4F: f32 = -1.1089469492e-01f32;
const EPA5F: f32 = 3.5478305072e-02f32;
const EPA6F: f32 = -2.1663755178e-03f32;
const EQA1F: f32 = 1.0642088205e-01f32;
const EQA2F: f32 = 5.4039794207e-01f32;
const EQA3F: f32 = 7.1828655899e-02f32;
const EQA4F: f32 = 1.2617121637e-01f32;
const EQA5F: f32 = 1.3637083583e-02f32;
const EQA6F: f32 = 1.1984500103e-02f32;
const ERA0F: f32 = -9.8649440333e-03f32;
const ERA1F: f32 = -6.9385856390e-01f32;
const ERA2F: f32 = -1.0558626175e+01f32;
const ERA3F: f32 = -6.2375331879e+01f32;
const ERA4F: f32 = -1.6239666748e+02f32;
const ERA5F: f32 = -1.8460508728e+02f32;
const ERA6F: f32 = -8.1287437439e+01f32;
const ERA7F: f32 = -9.8143291473e+00f32;
const ESA1F: f32 = 1.9651271820e+01f32;
const ESA2F: f32 = 1.3765776062e+02f32;
const ESA3F: f32 = 4.3456588745e+02f32;
const ESA4F: f32 = 6.4538726807e+02f32;
const ESA5F: f32 = 4.2900814819e+02f32;
const ESA6F: f32 = 1.0863500214e+02f32;
const ESA7F: f32 = 6.5702495575e+00f32;
const ESA8F: f32 = -6.0424413532e-02f32;
const ERB0F: f32 = -9.8649431020e-03f32;
const ERB1F: f32 = -7.9928326607e-01f32;
const ERB2F: f32 = -1.7757955551e+01f32;
const ERB3F: f32 = -1.6063638306e+02f32;
const ERB4F: f32 = -6.3756646729e+02f32;
const ERB5F: f32 = -1.0250950928e+03f32;
const ERB6F: f32 = -4.8351919556e+02f32;
const ESB1F: f32 = 3.0338060379e+01f32;
const ESB2F: f32 = 3.2579251099e+02f32;
const ESB3F: f32 = 1.5367296143e+03f32;
const ESB4F: f32 = 3.1998581543e+03f32;
const ESB5F: f32 = 2.5530502930e+03f32;
const ESB6F: f32 = 4.7452853394e+02f32;
const ESB7F: f32 = -2.2440952301e+01f32;

fn erfc1(x: f64) f64 {
    let s = fabs(x) - 1.0;
    let p = EPA0 + s * (EPA1 + s * (EPA2 + s * (EPA3 + s * (EPA4 + s * (EPA5 + s * EPA6)))));
    let q = 1.0 + s * (EQA1 + s * (EQA2 + s * (EQA3 + s * (EQA4 + s * (EQA5 + s * EQA6)))));
    return 1.0 - EERX - p / q;
}

fn erfc2(ix: u32, x0: f64) f64 {
    if ix < 0x3ff40000 {
        return erfc1(x0);
    }
    let x = fabs(x0);
    let s = 1.0 / (x * x);
    let mut r: f64 = 0.0;
    let mut ss: f64 = 0.0;
    if ix < 0x4006db6d {
        r = ERA0 + s * (ERA1 + s * (ERA2 + s * (ERA3 + s * (ERA4 + s * (ERA5 + s * (ERA6 + s * ERA7))))));
        ss = 1.0 + s * (ESA1 + s * (ESA2 + s * (ESA3 + s * (ESA4 + s * (ESA5 + s * (ESA6 + s * (ESA7 + s * ESA8)))))));
    } else {
        r = ERB0 + s * (ERB1 + s * (ERB2 + s * (ERB3 + s * (ERB4 + s * (ERB5 + s * ERB6)))));
        ss = 1.0 + s * (ESB1 + s * (ESB2 + s * (ESB3 + s * (ESB4 + s * (ESB5 + s * (ESB6 + s * ESB7))))));
    }
    let z = words(hi(x), 0);
    return exp_impl(-z * z - 0.5625) * exp_impl((z - x) * (z + x) + r / ss) / x;
}

/// Computes the Gauss error function `erf_impl(x)` (`f64`).
pub(package) fn erf_impl(x: f64) f64 {
    let mut ix = hi(x);
    let sign = (ix >> 31) as i32;
    ix &= 0x7fffffff;
    if ix >= 0x7ff00000 {
        return (1 - 2 * sign) as f64 + 1.0 / x;
    }
    if ix < 0x3feb0000 {
        if ix < 0x3e300000 {
            return 0.125 * (8.0 * x + EEFX8 * x);
        }
        let z = x * x;
        let r = EPP0 + z * (EPP1 + z * (EPP2 + z * (EPP3 + z * EPP4)));
        let s = 1.0 + z * (EQQ1 + z * (EQQ2 + z * (EQQ3 + z * (EQQ4 + z * EQQ5))));
        let y = r / s;
        return x + x * y;
    }
    let y = if ix < 0x40180000 {
        1.0 - erfc2(ix, x)
    } else {
        1.0 - 0x1p-1022
    };
    return if sign != 0 {
        -y
    } else {
        y
    };
}

fn erfc1f(x: f32) f32 {
    let s = fabsf(x) - 1.0f32;
    let p = EPA0F + s * (EPA1F + s * (EPA2F + s * (EPA3F + s * (EPA4F + s * (EPA5F + s * EPA6F)))));
    let q = 1.0f32 + s * (EQA1F + s * (EQA2F + s * (EQA3F + s * (EQA4F + s * (EQA5F + s * EQA6F)))));
    return 1.0f32 - EERXF - p / q;
}

fn erfc2f(ix: u32, x0: f32) f32 {
    if ix < 0x3fa00000 {
        return erfc1f(x0);
    }
    let x = fabsf(x0);
    let s = 1.0f32 / (x * x);
    let mut r: f32 = 0.0f32;
    let mut ss: f32 = 0.0f32;
    if ix < 0x4036db6d {
        r = ERA0F + s * (ERA1F + s * (ERA2F + s * (ERA3F + s * (ERA4F + s * (ERA5F + s * (ERA6F + s * ERA7F))))));
        ss = 1.0f32 + s * (ESA1F + s * (ESA2F + s * (ESA3F + s * (ESA4F + s * (ESA5F + s * (ESA6F + s * (ESA7F + s * ESA8F)))))));
    } else {
        r = ERB0F + s * (ERB1F + s * (ERB2F + s * (ERB3F + s * (ERB4F + s * (ERB5F + s * ERB6F)))));
        ss = 1.0f32 + s * (ESB1F + s * (ESB2F + s * (ESB3F + s * (ESB4F + s * (ESB5F + s * (ESB6F + s * ESB7F))))));
    }
    let z = flt(bitsf(x) & 0xffffe000);
    return expf_impl(-z * z - 0.5625f32) * expf_impl((z - x) * (z + x) + r / ss) / x;
}

/// Computes the Gauss error function `erf_impl(x)` (`f32`).
pub(package) fn erff_impl(x: f32) f32 {
    let mut ix = bitsf(x);
    let sign = (ix >> 31) as i32;
    ix &= 0x7fffffff;
    if ix >= 0x7f800000 {
        return (1 - 2 * sign) as f32 + 1.0f32 / x;
    }
    if ix < 0x3f580000 {
        if ix < 0x31800000 {
            return 0.125f32 * (8.0f32 * x + EEFX8F * x);
        }
        let z = x * x;
        let r = EPP0F + z * (EPP1F + z * (EPP2F + z * (EPP3F + z * EPP4F)));
        let s = 1.0f32 + z * (EQQ1F + z * (EQQ2F + z * (EQQ3F + z * (EQQ4F + z * EQQ5F))));
        let y = r / s;
        return x + x * y;
    }
    let y = if ix < 0x40c00000 {
        1.0f32 - erfc2f(ix, x)
    } else {
        1.0f32 - 0x1p-120f32
    };
    return if sign != 0 {
        -y
    } else {
        y
    };
}

/// Computes the complementary error function `1 - erf_impl(x)` (`f64`).
pub(package) fn erfc_impl(x: f64) f64 {
    let mut ix = hi(x);
    let sign = (ix >> 31) as i32;
    ix &= 0x7fffffff;
    if ix >= 0x7ff00000 {
        return (2 * sign) as f64 + 1.0 / x;
    }
    if ix < 0x3feb0000 {
        if ix < 0x3c700000 {
            return 1.0 - x;
        }
        let z = x * x;
        let r = EPP0 + z * (EPP1 + z * (EPP2 + z * (EPP3 + z * EPP4)));
        let s = 1.0 + z * (EQQ1 + z * (EQQ2 + z * (EQQ3 + z * (EQQ4 + z * EQQ5))));
        let y = r / s;
        if sign != 0 || ix < 0x3fd00000 {
            return 1.0 - (x + x * y);
        }
        return 0.5 - (x - 0.5 + x * y);
    }
    if ix < 0x403c0000 {
        return if sign != 0 {
            2.0 - erfc2(ix, x)
        } else {
            erfc2(ix, x)
        };
    }
    return if sign != 0 {
        2.0 - 0x1p-1022
    } else {
        0x1p-1022 * 0x1p-1022
    };
}

/// Computes the complementary error function `1 - erf_impl(x)` (`f32`).
pub(package) fn erfcf_impl(x: f32) f32 {
    let mut ix = bitsf(x);
    let sign = (ix >> 31) as i32;
    ix &= 0x7fffffff;
    if ix >= 0x7f800000 {
        return (2 * sign) as f32 + 1.0f32 / x;
    }
    if ix < 0x3f580000 {
        if ix < 0x23800000 {
            return 1.0f32 - x;
        }
        let z = x * x;
        let r = EPP0F + z * (EPP1F + z * (EPP2F + z * (EPP3F + z * EPP4F)));
        let s = 1.0f32 + z * (EQQ1F + z * (EQQ2F + z * (EQQ3F + z * (EQQ4F + z * EQQ5F))));
        let y = r / s;
        if sign != 0 || ix < 0x3e800000 {
            return 1.0f32 - (x + x * y);
        }
        return 0.5f32 - (x - 0.5f32 + x * y);
    }
    if ix < 0x41e00000 {
        return if sign != 0 {
            2.0f32 - erfc2f(ix, x)
        } else {
            erfc2f(ix, x)
        };
    }
    return if sign != 0 {
        2.0f32 - 0x1p-120f32
    } else {
        0x1p-120f32 * 0x1p-120f32
    };
}

const LG_PI: f64 = 3.14159265358979311600e+00;
const LG_A0: f64 = 7.72156649015328655494e-02;
const LG_A1: f64 = 3.22467033424113591611e-01;
const LG_A2: f64 = 6.73523010531292681824e-02;
const LG_A3: f64 = 2.05808084325167332806e-02;
const LG_A4: f64 = 7.38555086081402883957e-03;
const LG_A5: f64 = 2.89051383673415629091e-03;
const LG_A6: f64 = 1.19270763183362067845e-03;
const LG_A7: f64 = 5.10069792153511336608e-04;
const LG_A8: f64 = 2.20862790713908385557e-04;
const LG_A9: f64 = 1.08011567247583939954e-04;
const LG_A10: f64 = 2.52144565451257326939e-05;
const LG_A11: f64 = 4.48640949618915160150e-05;
const LG_TC: f64 = 1.46163214496836224576e+00;
const LG_TF: f64 = -1.21486290535849611461e-01;
const LG_TT: f64 = -3.63867699703950536541e-18;
const LG_T0: f64 = 4.83836122723810047042e-01;
const LG_T1: f64 = -1.47587722994593911752e-01;
const LG_T2: f64 = 6.46249402391333854778e-02;
const LG_T3: f64 = -3.27885410759859649565e-02;
const LG_T4: f64 = 1.79706750811820387126e-02;
const LG_T5: f64 = -1.03142241298341437450e-02;
const LG_T6: f64 = 6.10053870246291332635e-03;
const LG_T7: f64 = -3.68452016781138256760e-03;
const LG_T8: f64 = 2.25964780900612472250e-03;
const LG_T9: f64 = -1.40346469989232843813e-03;
const LG_T10: f64 = 8.81081882437654011382e-04;
const LG_T11: f64 = -5.38595305356740546715e-04;
const LG_T12: f64 = 3.15632070903625950361e-04;
const LG_T13: f64 = -3.12754168375120860518e-04;
const LG_T14: f64 = 3.35529192635519073543e-04;
const LG_U0: f64 = -7.72156649015328655494e-02;
const LG_U1: f64 = 6.32827064025093366517e-01;
const LG_U2: f64 = 1.45492250137234768737e+00;
const LG_U3: f64 = 9.77717527963372745603e-01;
const LG_U4: f64 = 2.28963728064692451092e-01;
const LG_U5: f64 = 1.33810918536787660377e-02;
const LG_V1: f64 = 2.45597793713041134822e+00;
const LG_V2: f64 = 2.12848976379893395361e+00;
const LG_V3: f64 = 7.69285150456672783825e-01;
const LG_V4: f64 = 1.04222645593369134254e-01;
const LG_V5: f64 = 3.21709242282423911810e-03;
const LG_S0: f64 = -7.72156649015328655494e-02;
const LG_S1: f64 = 2.14982415960608852501e-01;
const LG_S2: f64 = 3.25778796408930981787e-01;
const LG_S3: f64 = 1.46350472652464452805e-01;
const LG_S4: f64 = 2.66422703033638609560e-02;
const LG_S5: f64 = 1.84028451407337715652e-03;
const LG_S6: f64 = 3.19475326584100867617e-05;
const LG_R1: f64 = 1.39200533467621045958e+00;
const LG_R2: f64 = 7.21935547567138069525e-01;
const LG_R3: f64 = 1.71933865632803078993e-01;
const LG_R4: f64 = 1.86459191715652901344e-02;
const LG_R5: f64 = 7.77942496381893596434e-04;
const LG_R6: f64 = 7.32668430744625636189e-06;
const LG_W0: f64 = 4.18938533204672725052e-01;
const LG_W1: f64 = 8.33333333333329678849e-02;
const LG_W2: f64 = -2.77777777728775536470e-03;
const LG_W3: f64 = 7.93650558643019558500e-04;
const LG_W4: f64 = -5.95187557450339963135e-04;
const LG_W5: f64 = 8.36339918996282139126e-04;
const LG_W6: f64 = -1.63092934096575273989e-03;

const LGF_PI: f32 = 3.1415927410e+00f32;
const LGF_A0: f32 = 7.7215664089e-02f32;
const LGF_A1: f32 = 3.2246702909e-01f32;
const LGF_A2: f32 = 6.7352302372e-02f32;
const LGF_A3: f32 = 2.0580807701e-02f32;
const LGF_A4: f32 = 7.3855509982e-03f32;
const LGF_A5: f32 = 2.8905137442e-03f32;
const LGF_A6: f32 = 1.1927076848e-03f32;
const LGF_A7: f32 = 5.1006977446e-04f32;
const LGF_A8: f32 = 2.2086278477e-04f32;
const LGF_A9: f32 = 1.0801156895e-04f32;
const LGF_A10: f32 = 2.5214456400e-05f32;
const LGF_A11: f32 = 4.4864096708e-05f32;
const LGF_TC: f32 = 1.4616321325e+00f32;
const LGF_TF: f32 = -1.2148628384e-01f32;
const LGF_TT: f32 = 6.6971006518e-09f32;
const LGF_T0: f32 = 4.8383611441e-01f32;
const LGF_T1: f32 = -1.4758771658e-01f32;
const LGF_T2: f32 = 6.4624942839e-02f32;
const LGF_T3: f32 = -3.2788541168e-02f32;
const LGF_T4: f32 = 1.7970675603e-02f32;
const LGF_T5: f32 = -1.0314224288e-02f32;
const LGF_T6: f32 = 6.1005386524e-03f32;
const LGF_T7: f32 = -3.6845202558e-03f32;
const LGF_T8: f32 = 2.2596477065e-03f32;
const LGF_T9: f32 = -1.4034647029e-03f32;
const LGF_T10: f32 = 8.8108185446e-04f32;
const LGF_T11: f32 = -5.3859531181e-04f32;
const LGF_T12: f32 = 3.1563205994e-04f32;
const LGF_T13: f32 = -3.1275415677e-04f32;
const LGF_T14: f32 = 3.3552918467e-04f32;
const LGF_U0: f32 = -7.7215664089e-02f32;
const LGF_U1: f32 = 6.3282704353e-01f32;
const LGF_U2: f32 = 1.4549225569e+00f32;
const LGF_U3: f32 = 9.7771751881e-01f32;
const LGF_U4: f32 = 2.2896373272e-01f32;
const LGF_U5: f32 = 1.3381091878e-02f32;
const LGF_V1: f32 = 2.4559779167e+00f32;
const LGF_V2: f32 = 2.1284897327e+00f32;
const LGF_V3: f32 = 7.6928514242e-01f32;
const LGF_V4: f32 = 1.0422264785e-01f32;
const LGF_V5: f32 = 3.2170924824e-03f32;
const LGF_S0: f32 = -7.7215664089e-02f32;
const LGF_S1: f32 = 2.1498242021e-01f32;
const LGF_S2: f32 = 3.2577878237e-01f32;
const LGF_S3: f32 = 1.4635047317e-01f32;
const LGF_S4: f32 = 2.6642270386e-02f32;
const LGF_S5: f32 = 1.8402845599e-03f32;
const LGF_S6: f32 = 3.1947532989e-05f32;
const LGF_R1: f32 = 1.3920053244e+00f32;
const LGF_R2: f32 = 7.2193557024e-01f32;
const LGF_R3: f32 = 1.7193385959e-01f32;
const LGF_R4: f32 = 1.8645919859e-02f32;
const LGF_R5: f32 = 7.7794247773e-04f32;
const LGF_R6: f32 = 7.3266842264e-06f32;
const LGF_W0: f32 = 4.1893854737e-01f32;
const LGF_W1: f32 = 8.3333335817e-02f32;
const LGF_W2: f32 = -2.7777778450e-03f32;
const LGF_W3: f32 = 7.9365057172e-04f32;
const LGF_W4: f32 = -5.9518753551e-04f32;
const LGF_W5: f32 = 8.3633989561e-04f32;
const LGF_W6: f32 = -1.6309292987e-03f32;

fn sin_pi(x0: f64) f64 {
    let mut x = 2.0 * (x0 * 0.5 - floor(x0 * 0.5));
    let mut n = (x * 4.0) as i32;
    n = (n + 1) / 2;
    x -= n as f64 * 0.5;
    x *= LG_PI;
    if n == 1 {
        return k_cos(x, 0.0);
    }
    if n == 2 {
        return k_sin(-x, 0.0, 0);
    }
    if n == 3 {
        return -k_cos(x, 0.0);
    }
    return k_sin(x, 0.0, 0);
}

// Reentrant `ln(|Gamma(x0)|)` (`f64`) storing `sign(Gamma(x0))` (`+1` or `-1`) in `signgamp`.
// Uses Euler reflection for `x0 < 0`, piecewise rational/polynomial approximations on `(0, 8)`,
// and Stirling's asymptotic series for `x0 >= 8`.
pub(package) fn lgamma_r(x0: f64, signgamp: &mut i32) f64 {
    let mut x = x0;
    let u = bits(x);
    let mut t: f64 = 0.0;
    let mut nadj: f64 = 0.0;
    let mut r: f64 = 0.0;
    *signgamp = 1;
    let sign = u >> 63 != 0;
    let ix = (u >> 32 & 0x7fffffff) as u32;
    if ix >= 0x7ff00000 {
        return x * x;
    }
    if ix < 0x3ff - 70 << 20 {
        if sign {
            x = -x;
            *signgamp = -1;
        }
        return -log_impl(x);
    }
    // Negative inputs: apply reflection `Gamma(-x) = -pi / (x * sin_impl(pi*x) * Gamma(x))`.
    if sign {
        x = -x;
        t = sin_pi(x);
        if t == 0.0 {
            return 1.0 / (x - x);
        }
        if t > 0.0 {
            *signgamp = -1;
        } else {
            t = -t;
        }
        nadj = log_impl(LG_PI / (t * x));
    }
    // Piecewise evaluation: exact zeros at 1,2; rational fits on `(0, 2)` and `[2, 8)`; Stirling `>= 8`.
    if (ix == 0x3ff00000 || ix == 0x40000000) && u as u32 == 0 {
        r = 0.0;
    } else if ix < 0x40000000 {
        let mut y: f64 = 0.0;
        let mut i: i32 = 0;
        if ix <= 0x3feccccc {
            r = -log_impl(x);
            if ix >= 0x3FE76944 {
                y = 1.0 - x;
                i = 0;
            } else if ix >= 0x3FCDA661 {
                y = x - (LG_TC - 1.0);
                i = 1;
            } else {
                y = x;
                i = 2;
            }
        } else {
            r = 0.0;
            if ix >= 0x3FFBB4C3 {
                y = 2.0 - x;
                i = 0;
            } else if ix >= 0x3FF3B4C4 {
                y = x - LG_TC;
                i = 1;
            } else {
                y = x - 1.0;
                i = 2;
            }
        }
        if i == 0 {
            let z = y * y;
            let p1 = LG_A0 + z * (LG_A2 + z * (LG_A4 + z * (LG_A6 + z * (LG_A8 + z * LG_A10))));
            let p2 = z * (LG_A1 + z * (LG_A3 + z * (LG_A5 + z * (LG_A7 + z * (LG_A9 + z * LG_A11)))));
            let p = y * p1 + p2;
            r += p - 0.5 * y;
        } else if i == 1 {
            let z = y * y;
            let w = z * y;
            let p1 = LG_T0 + w * (LG_T3 + w * (LG_T6 + w * (LG_T9 + w * LG_T12)));
            let p2 = LG_T1 + w * (LG_T4 + w * (LG_T7 + w * (LG_T10 + w * LG_T13)));
            let p3 = LG_T2 + w * (LG_T5 + w * (LG_T8 + w * (LG_T11 + w * LG_T14)));
            let p = z * p1 - (LG_TT - w * (p2 + y * p3));
            r += LG_TF + p;
        } else {
            let p1 = y * (LG_U0 + y * (LG_U1 + y * (LG_U2 + y * (LG_U3 + y * (LG_U4 + y * LG_U5)))));
            let p2 = 1.0 + y * (LG_V1 + y * (LG_V2 + y * (LG_V3 + y * (LG_V4 + y * LG_V5))));
            r += -0.5 * y + p1 / p2;
        }
    } else if ix < 0x40200000 {
        let i = x as i32;
        let y = x - i as f64;
        let p = y * (LG_S0 + y * (LG_S1 + y * (LG_S2 + y * (LG_S3 + y * (LG_S4 + y * (LG_S5 + y * LG_S6))))));
        let q = 1.0 + y * (LG_R1 + y * (LG_R2 + y * (LG_R3 + y * (LG_R4 + y * (LG_R5 + y * LG_R6)))));
        r = 0.5 * y + p / q;
        if i >= 3 {
            let mut z: f64 = 1.0;
            let mut k = i;
            while k >= 3 {
                z *= y + (k - 1) as f64;
                k -= 1;
            }
            r += log_impl(z);
        }
    } else if ix < 0x43900000 {
        t = log_impl(x);
        let z = 1.0 / x;
        let y = z * z;
        let w = LG_W0 + z * (LG_W1 + y * (LG_W2 + y * (LG_W3 + y * (LG_W4 + y * (LG_W5 + y * LG_W6)))));
        r = (x - 0.5) * (t - 1.0) + w;
    } else {
        r = x * (log_impl(x) - 1.0);
    }
    if sign {
        r = nadj - r;
    }
    return r;
}

fn sin_pif(x0: f32) f32 {
    let x = 2.0f32 * (x0 * 0.5f32 - floorf(x0 * 0.5f32));
    let mut n = (x * 4.0f32) as i32;
    n = (n + 1) / 2;
    let mut y = (x - n as f32 * 0.5f32) as f64;
    y *= 3.14159265358979323846;
    if n == 1 {
        return k_cosdf(y);
    }
    if n == 2 {
        return k_sindf(-y);
    }
    if n == 3 {
        return -k_cosdf(y);
    }
    return k_sindf(y);
}

// Reentrant `ln(|Gamma(x0)|)` (`f32`) storing `sign(Gamma(x0))` (`+1` or `-1`) in `signgamp`.
// Mirrors `lgamma_r` with single-precision reflection, rational intervals on `(0, 8)`, and Stirling.
pub(package) fn lgammaf_r(x0: f32, signgamp: &mut i32) f32 {
    let mut x = x0;
    let u = bitsf(x);
    let mut t: f32 = 0.0f32;
    let mut nadj: f32 = 0.0f32;
    let mut r: f32 = 0.0f32;
    *signgamp = 1;
    let sign = u >> 31 != 0;
    let ix = u & 0x7fffffff;
    if ix >= 0x7f800000 {
        return x * x;
    }
    if ix < 0x35000000 {
        if sign {
            *signgamp = -1;
            x = -x;
        }
        return -logf_impl(x);
    }
    // Negative inputs: apply reflection `Gamma(-x) = -pi / (x * sin_impl(pi*x) * Gamma(x))`.
    if sign {
        x = -x;
        t = sin_pif(x);
        if t == 0.0f32 {
            return 1.0f32 / (x - x);
        }
        if t > 0.0f32 {
            *signgamp = -1;
        } else {
            t = -t;
        }
        nadj = logf_impl(LGF_PI / (t * x));
    }
    // Piecewise evaluation: exact zeros at 1,2; rational fits on `(0, 2)` and `[2, 8)`; Stirling `>= 8`.
    if ix == 0x3f800000 || ix == 0x40000000 {
        r = 0.0f32;
    } else if ix < 0x40000000 {
        let mut y: f32 = 0.0f32;
        let mut i: i32 = 0;
        if ix <= 0x3f666666 {
            r = -logf_impl(x);
            if ix >= 0x3f3b4a20 {
                y = 1.0f32 - x;
                i = 0;
            } else if ix >= 0x3e6d3308 {
                y = x - (LGF_TC - 1.0f32);
                i = 1;
            } else {
                y = x;
                i = 2;
            }
        } else {
            r = 0.0f32;
            if ix >= 0x3fdda618 {
                y = 2.0f32 - x;
                i = 0;
            } else if ix >= 0x3F9da620 {
                y = x - LGF_TC;
                i = 1;
            } else {
                y = x - 1.0f32;
                i = 2;
            }
        }
        if i == 0 {
            let z = y * y;
            let p1 = LGF_A0 + z * (LGF_A2 + z * (LGF_A4 + z * (LGF_A6 + z * (LGF_A8 + z * LGF_A10))));
            let p2 = z * (LGF_A1 + z * (LGF_A3 + z * (LGF_A5 + z * (LGF_A7 + z * (LGF_A9 + z * LGF_A11)))));
            let p = y * p1 + p2;
            r += p - 0.5f32 * y;
        } else if i == 1 {
            let z = y * y;
            let w = z * y;
            let p1 = LGF_T0 + w * (LGF_T3 + w * (LGF_T6 + w * (LGF_T9 + w * LGF_T12)));
            let p2 = LGF_T1 + w * (LGF_T4 + w * (LGF_T7 + w * (LGF_T10 + w * LGF_T13)));
            let p3 = LGF_T2 + w * (LGF_T5 + w * (LGF_T8 + w * (LGF_T11 + w * LGF_T14)));
            let p = z * p1 - (LGF_TT - w * (p2 + y * p3));
            r += LGF_TF + p;
        } else {
            let p1 = y * (LGF_U0 + y * (LGF_U1 + y * (LGF_U2 + y * (LGF_U3 + y * (LGF_U4 + y * LGF_U5)))));
            let p2 = 1.0f32 + y * (LGF_V1 + y * (LGF_V2 + y * (LGF_V3 + y * (LGF_V4 + y * LGF_V5))));
            r += -0.5f32 * y + p1 / p2;
        }
    } else if ix < 0x41000000 {
        let i = x as i32;
        let y = x - i as f32;
        let p = y * (LGF_S0 + y * (LGF_S1 + y * (LGF_S2 + y * (LGF_S3 + y * (LGF_S4 + y * (LGF_S5 + y * LGF_S6))))));
        let q = 1.0f32 + y * (LGF_R1 + y * (LGF_R2 + y * (LGF_R3 + y * (LGF_R4 + y * (LGF_R5 + y * LGF_R6)))));
        r = 0.5f32 * y + p / q;
        if i >= 3 {
            let mut z: f32 = 1.0f32;
            let mut k = i;
            while k >= 3 {
                z *= y + (k - 1) as f32;
                k -= 1;
            }
            r += logf_impl(z);
        }
    } else if ix < 0x5c800000 {
        t = logf_impl(x);
        let z = 1.0f32 / x;
        let y = z * z;
        let w = LGF_W0 + z * (LGF_W1 + y * (LGF_W2 + y * (LGF_W3 + y * (LGF_W4 + y * (LGF_W5 + y * LGF_W6)))));
        r = (x - 0.5f32) * (t - 1.0f32) + w;
    } else {
        r = x * (logf_impl(x) - 1.0f32);
    }
    if sign {
        r = nadj - r;
    }
    return r;
}

const GMHALF: f64 = 5.524680040776729583740234375;
const SNUM: [f64; 13] = [
    23531376880.410759688572007674451636754734846804940,
    42919803642.649098768957899047001988850926355848959,
    35711959237.355668049440185451547166705960488635843,
    17921034426.037209699919755754458931112671403265390,
    6039542586.3520280050642916443072979210699388420708,
    1439720407.3117216736632230727949123939715485786772,
    248874557.86205415651146038641322942321632125127801,
    31426415.585400194380614231628318205362874684987640,
    2876370.6289353724412254090516208496135991145378768,
    186056.26539522349504029498971604569928220784236328,
    8071.6720023658162106380029022722506138218516325024,
    210.82427775157934587250973392071336271166969580291,
    2.5066282746310002701649081771338373386264310793408,
];
const SDEN: [f64; 13] = [
    0.0,
    39916800.0,
    120543840.0,
    150917976.0,
    105258076.0,
    45995730.0,
    13339535.0,
    2637558.0,
    357423.0,
    32670.0,
    1925.0,
    66.0,
    1.0,
];
const FACT: [f64; 23] = [
    1.0,
    1.0,
    2.0,
    6.0,
    24.0,
    120.0,
    720.0,
    5040.0,
    40320.0,
    362880.0,
    3628800.0,
    39916800.0,
    479001600.0,
    6227020800.0,
    87178291200.0,
    1307674368000.0,
    20922789888000.0,
    355687428096000.0,
    6402373705728000.0,
    121645100408832000.0,
    2432902008176640000.0,
    51090942171709440000.0,
    1124000727777607680000.0,
];

const fn lanczos_s(x: f64) f64 {
    let mut num: f64 = 0.0;
    let mut den: f64 = 0.0;
    if x < 8.0 {
        let mut i: usize = 13;
        while i > 0 {
            i -= 1;
            num = num * x + SNUM[i];
            den = den * x + SDEN[i];
        }
    } else {
        for i in 0..13 {
            num = num / x + SNUM[i];
            den = den / x + SDEN[i];
        }
    }
    return num / den;
}

/// Computes the gamma function `Gamma(x0)` (`f64`).
pub(package) fn tgamma_impl(x0: f64) f64 {
    let mut x = x0;
    let ui = bits(x);
    let ix = (ui >> 32 & 0x7fffffff) as u32;
    let sign = ui >> 63 != 0;
    if ix >= 0x7ff00000 {
        return x + INF;
    }
    if ix < 0x3ff - 54 << 20 {
        return 1.0 / x;
    }
    if x == floor(x) {
        if sign {
            return 0.0 / 0.0;
        }
        if x <= 23.0 {
            return FACT[x as usize - 1];
        }
    }
    if ix >= 0x40670000 {
        if sign {
            if floor(x) * 0.5 == floor(x * 0.5) {
                return 0.0;
            }
            return -0.0;
        }
        x *= 0x1p1023;
        return x;
    }
    let absx = if sign {
        -x
    } else {
        x
    };
    let mut y = absx + GMHALF;
    let mut dy: f64 = 0.0;
    if absx > GMHALF {
        dy = y - absx;
        dy -= GMHALF;
    } else {
        dy = y - GMHALF;
        dy -= absx;
    }
    let mut z = absx - 0.5;
    let mut r = lanczos_s(absx) * exp_impl(-y);
    if x < 0.0 {
        r = -LG_PI / (sin_pi(absx) * absx * r);
        dy = -dy;
        z = -z;
    }
    r += dy * (GMHALF + 0.5) * r / y;
    z = pow_impl(y, 0.5 * z);
    y = r * z * z;
    return y;
}

/// Computes the gamma function `Gamma(x0)` (`f32`).
pub(package) fn tgammaf_impl(x: f32) f32 {
    return tgamma_impl(x) as f32;
}
