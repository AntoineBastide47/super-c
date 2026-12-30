// WASI libm IEEE-754 bit helpers and exponential, logarithm, and power kernels.

extern "C" {
    @import("sqrt")
    fn sqrt_i(x: f64) f64;
    @import("sqrtf")
    fn sqrtf_i(x: f32) f32;
    @import("floor")
    fn floor_i(x: f64) f64;
    @import("floorf")
    fn floorf_i(x: f32) f32;
    @import("fabs")
    fn fabs_i(x: f64) f64;
    @import("fabsf")
    fn fabsf_i(x: f32) f32;
}

// Type-punning union reinterpreting IEEE-754 `f64` bits as `u64`.
pub(package) union U64 {
    pub(package) f: f64,
    pub i: u64,
}

// Type-punning union reinterpreting IEEE-754 `f32` bits as `u32`.
pub(package) union U32 {
    pub(package) f: f32,
    pub i: u32,
}

pub(package) const fn bits(x: f64) u64 {
    let u = U64 { f: x };
    return u.i;
}

pub(package) const fn dbl(i: u64) f64 {
    let u = U64 { i: i };
    return u.f;
}

pub(package) const fn bitsf(x: f32) u32 {
    let u = U32 { f: x };
    return u.i;
}

pub(package) const fn flt(i: u32) f32 {
    let u = U32 { i: i };
    return u.f;
}

pub(package) const fn hi(x: f64) u32 {
    return (bits(x) >> 32) as u32;
}

pub(package) const fn lo(x: f64) u32 {
    return bits(x) as u32;
}

pub(package) const fn words(h: u32, l: u32) f64 {
    return dbl(h as u64 << 32 | l as u64);
}

pub(package) fn sqrt(x: f64) f64 {
    return unsafe sqrt_i(x);
}

pub(package) fn sqrtf(x: f32) f32 {
    return unsafe sqrtf_i(x);
}

pub(package) fn floor(x: f64) f64 {
    return unsafe floor_i(x);
}

pub(package) fn floorf(x: f32) f32 {
    return unsafe floorf_i(x);
}

pub(package) fn fabs(x: f64) f64 {
    return unsafe fabs_i(x);
}

pub(package) fn fabsf(x: f32) f32 {
    return unsafe fabsf_i(x);
}

pub(package) const INF: f64 = dbl(0x7ff0000000000000);
const INFF: f32 = flt(0x7f800000);

pub(package) const fn isnan(x: f64) bool {
    return x != x;
}

pub(package) const fn isnanf(x: f32) bool {
    return x != x;
}

const fn xflow(sign: u32, y: f64) f64 {
    return if sign != 0 {
        -y
    } else {
        y
    } * y;
}

const fn oflow(sign: u32) f64 {
    return xflow(sign, 0x1p769);
}

const fn uflow(sign: u32) f64 {
    return xflow(sign, 0x1p-767);
}

const fn invalid(x: f64) f64 {
    return (x - x) / (x - x);
}

const fn divzero(sign: u32) f64 {
    return if sign != 0 {
        -1.0
    } else {
        1.0
    } / 0.0;
}

const fn xflowf(sign: u32, y: f32) f32 {
    return if sign != 0 {
        -y
    } else {
        y
    } * y;
}

const fn oflowf(sign: u32) f32 {
    return xflowf(sign, 0x1p97f32);
}

const fn uflowf(sign: u32) f32 {
    return xflowf(sign, 0x1p-95f32);
}

const fn invalidf(x: f32) f32 {
    return (x - x) / (x - x);
}

const fn divzerof(sign: u32) f32 {
    return if sign != 0 {
        -1.0f32
    } else {
        1.0f32
    } / 0.0f32;
}

pub(package) const TOINT: f64 = 1.0 / 2.220446049250313e-16;
pub(package) const TOINTF: f32 = 1.0f32 / 1.1920929e-7f32;

/// Scales `x` by `2^n0` efficiently via exponent adjustment (`f64`).
pub(package) const fn scalbn_impl(x: f64, n0: i32) f64 {
    let mut n = n0;
    let mut y = x;
    if n > 1023 {
        y *= 0x1p1023;
        n -= 1023;
        if n > 1023 {
            y *= 0x1p1023;
            n -= 1023;
            if n > 1023 {
                n = 1023;
            }
        }
    } else if n < -1022 {
        y *= 0x1p-1022 * 0x1p53;
        n += 1022 - 53;
        if n < -1022 {
            y *= 0x1p-1022 * 0x1p53;
            n += 1022 - 53;
            if n < -1022 {
                n = -1022;
            }
        }
    }
    return y * dbl((0x3ff + n) as u64 << 52);
}

/// Scales `x` by `2^n0` efficiently via exponent adjustment (`f32`).
const EXP_INVLN2N: f64 = 0x1.71547652b82fep+7;
const EXP_SHIFT: f64 = 0x1.8000000000000p+52;
const EXP_NEGLN2HIN: f64 = -0x1.62e42fefa0000p-8;
const EXP_NEGLN2LON: f64 = -0x1.cf79abc9e3b3ap-47;
const EXP_EXP2_SHIFT: f64 = 0x1.8000000000000p+45;
const EXP_POLY: [f64; 4] = [0x1.ffffffffffdbdp-2, 0x1.555555555543cp-3, 0x1.55555cf172b91p-5, 0x1.1111167a4d017p-7];
const EXP2_POLY: [f64; 5] = [
    0x1.62e42fefa39efp-1,
    0x1.ebfbdff82c424p-3,
    0x1.c6b08d70cf4b5p-5,
    0x1.3b2abd24650ccp-7,
    0x1.5d7e09b4e3a84p-10,
];
const EXP_TAB: [u64; 256] = [
    0x0,
    0x3ff0000000000000,
    0x3c9b3b4f1a88bf6e,
    0x3feff63da9fb3335,
    0xbc7160139cd8dc5d,
    0x3fefec9a3e778061,
    0xbc905e7a108766d1,
    0x3fefe315e86e7f85,
    0x3c8cd2523567f613,
    0x3fefd9b0d3158574,
    0xbc8bce8023f98efa,
    0x3fefd06b29ddf6de,
    0x3c60f74e61e6c861,
    0x3fefc74518759bc8,
    0x3c90a3e45b33d399,
    0x3fefbe3ecac6f383,
    0x3c979aa65d837b6d,
    0x3fefb5586cf9890f,
    0x3c8eb51a92fdeffc,
    0x3fefac922b7247f7,
    0x3c3ebe3d702f9cd1,
    0x3fefa3ec32d3d1a2,
    0xbc6a033489906e0b,
    0x3fef9b66affed31b,
    0xbc9556522a2fbd0e,
    0x3fef9301d0125b51,
    0xbc5080ef8c4eea55,
    0x3fef8abdc06c31cc,
    0xbc91c923b9d5f416,
    0x3fef829aaea92de0,
    0x3c80d3e3e95c55af,
    0x3fef7a98c8a58e51,
    0xbc801b15eaa59348,
    0x3fef72b83c7d517b,
    0xbc8f1ff055de323d,
    0x3fef6af9388c8dea,
    0x3c8b898c3f1353bf,
    0x3fef635beb6fcb75,
    0xbc96d99c7611eb26,
    0x3fef5be084045cd4,
    0x3c9aecf73e3a2f60,
    0x3fef54873168b9aa,
    0xbc8fe782cb86389d,
    0x3fef4d5022fcd91d,
    0x3c8a6f4144a6c38d,
    0x3fef463b88628cd6,
    0x3c807a05b0e4047d,
    0x3fef3f49917ddc96,
    0x3c968efde3a8a894,
    0x3fef387a6e756238,
    0x3c875e18f274487d,
    0x3fef31ce4fb2a63f,
    0x3c80472b981fe7f2,
    0x3fef2b4565e27cdd,
    0xbc96b87b3f71085e,
    0x3fef24dfe1f56381,
    0x3c82f7e16d09ab31,
    0x3fef1e9df51fdee1,
    0xbc3d219b1a6fbffa,
    0x3fef187fd0dad990,
    0x3c8b3782720c0ab4,
    0x3fef1285a6e4030b,
    0x3c6e149289cecb8f,
    0x3fef0cafa93e2f56,
    0x3c834d754db0abb6,
    0x3fef06fe0a31b715,
    0x3c864201e2ac744c,
    0x3fef0170fc4cd831,
    0x3c8fdd395dd3f84a,
    0x3feefc08b26416ff,
    0xbc86a3803b8e5b04,
    0x3feef6c55f929ff1,
    0xbc924aedcc4b5068,
    0x3feef1a7373aa9cb,
    0xbc9907f81b512d8e,
    0x3feeecae6d05d866,
    0xbc71d1e83e9436d2,
    0x3feee7db34e59ff7,
    0xbc991919b3ce1b15,
    0x3feee32dc313a8e5,
    0x3c859f48a72a4c6d,
    0x3feedea64c123422,
    0xbc9312607a28698a,
    0x3feeda4504ac801c,
    0xbc58a78f4817895b,
    0x3feed60a21f72e2a,
    0xbc7c2c9b67499a1b,
    0x3feed1f5d950a897,
    0x3c4363ed60c2ac11,
    0x3feece086061892d,
    0x3c9666093b0664ef,
    0x3feeca41ed1d0057,
    0x3c6ecce1daa10379,
    0x3feec6a2b5c13cd0,
    0x3c93ff8e3f0f1230,
    0x3feec32af0d7d3de,
    0x3c7690cebb7aafb0,
    0x3feebfdad5362a27,
    0x3c931dbdeb54e077,
    0x3feebcb299fddd0d,
    0xbc8f94340071a38e,
    0x3feeb9b2769d2ca7,
    0xbc87deccdc93a349,
    0x3feeb6daa2cf6642,
    0xbc78dec6bd0f385f,
    0x3feeb42b569d4f82,
    0xbc861246ec7b5cf6,
    0x3feeb1a4ca5d920f,
    0x3c93350518fdd78e,
    0x3feeaf4736b527da,
    0x3c7b98b72f8a9b05,
    0x3feead12d497c7fd,
    0x3c9063e1e21c5409,
    0x3feeab07dd485429,
    0x3c34c7855019c6ea,
    0x3feea9268a5946b7,
    0x3c9432e62b64c035,
    0x3feea76f15ad2148,
    0xbc8ce44a6199769f,
    0x3feea5e1b976dc09,
    0xbc8c33c53bef4da8,
    0x3feea47eb03a5585,
    0xbc845378892be9ae,
    0x3feea34634ccc320,
    0xbc93cedd78565858,
    0x3feea23882552225,
    0x3c5710aa807e1964,
    0x3feea155d44ca973,
    0xbc93b3efbf5e2228,
    0x3feea09e667f3bcd,
    0xbc6a12ad8734b982,
    0x3feea012750bdabf,
    0xbc6367efb86da9ee,
    0x3fee9fb23c651a2f,
    0xbc80dc3d54e08851,
    0x3fee9f7df9519484,
    0xbc781f647e5a3ecf,
    0x3fee9f75e8ec5f74,
    0xbc86ee4ac08b7db0,
    0x3fee9f9a48a58174,
    0xbc8619321e55e68a,
    0x3fee9feb564267c9,
    0x3c909ccb5e09d4d3,
    0x3feea0694fde5d3f,
    0xbc7b32dcb94da51d,
    0x3feea11473eb0187,
    0x3c94ecfd5467c06b,
    0x3feea1ed0130c132,
    0x3c65ebe1abd66c55,
    0x3feea2f336cf4e62,
    0xbc88a1c52fb3cf42,
    0x3feea427543e1a12,
    0xbc9369b6f13b3734,
    0x3feea589994cce13,
    0xbc805e843a19ff1e,
    0x3feea71a4623c7ad,
    0xbc94d450d872576e,
    0x3feea8d99b4492ed,
    0x3c90ad675b0e8a00,
    0x3feeaac7d98a6699,
    0x3c8db72fc1f0eab4,
    0x3feeace5422aa0db,
    0xbc65b6609cc5e7ff,
    0x3feeaf3216b5448c,
    0x3c7bf68359f35f44,
    0x3feeb1ae99157736,
    0xbc93091fa71e3d83,
    0x3feeb45b0b91ffc6,
    0xbc5da9b88b6c1e29,
    0x3feeb737b0cdc5e5,
    0xbc6c23f97c90b959,
    0x3feeba44cbc8520f,
    0xbc92434322f4f9aa,
    0x3feebd829fde4e50,
    0xbc85ca6cd7668e4b,
    0x3feec0f170ca07ba,
    0x3c71affc2b91ce27,
    0x3feec49182a3f090,
    0x3c6dd235e10a73bb,
    0x3feec86319e32323,
    0xbc87c50422622263,
    0x3feecc667b5de565,
    0x3c8b1c86e3e231d5,
    0x3feed09bec4a2d33,
    0xbc91bbd1d3bcbb15,
    0x3feed503b23e255d,
    0x3c90cc319cee31d2,
    0x3feed99e1330b358,
    0x3c8469846e735ab3,
    0x3feede6b5579fdbf,
    0xbc82dfcd978e9db4,
    0x3feee36bbfd3f37a,
    0x3c8c1a7792cb3387,
    0x3feee89f995ad3ad,
    0xbc907b8f4ad1d9fa,
    0x3feeee07298db666,
    0xbc55c3d956dcaeba,
    0x3feef3a2b84f15fb,
    0xbc90a40e3da6f640,
    0x3feef9728de5593a,
    0xbc68d6f438ad9334,
    0x3feeff76f2fb5e47,
    0xbc91eee26b588a35,
    0x3fef05b030a1064a,
    0x3c74ffd70a5fddcd,
    0x3fef0c1e904bc1d2,
    0xbc91bdfbfa9298ac,
    0x3fef12c25bd71e09,
    0x3c736eae30af0cb3,
    0x3fef199bdd85529c,
    0x3c8ee3325c9ffd94,
    0x3fef20ab5fffd07a,
    0x3c84e08fd10959ac,
    0x3fef27f12e57d14b,
    0x3c63cdaf384e1a67,
    0x3fef2f6d9406e7b5,
    0x3c676b2c6c921968,
    0x3fef3720dcef9069,
    0xbc808a1883ccb5d2,
    0x3fef3f0b555dc3fa,
    0xbc8fad5d3ffffa6f,
    0x3fef472d4a07897c,
    0xbc900dae3875a949,
    0x3fef4f87080d89f2,
    0x3c74a385a63d07a7,
    0x3fef5818dcfba487,
    0xbc82919e2040220f,
    0x3fef60e316c98398,
    0x3c8e5a50d5c192ac,
    0x3fef69e603db3285,
    0x3c843a59ac016b4b,
    0x3fef7321f301b460,
    0xbc82d52107b43e1f,
    0x3fef7c97337b9b5f,
    0xbc892ab93b470dc9,
    0x3fef864614f5a129,
    0x3c74b604603a88d3,
    0x3fef902ee78b3ff6,
    0x3c83c5ec519d7271,
    0x3fef9a51fbc74c83,
    0xbc8ff7128fd391f0,
    0x3fefa4afa2a490da,
    0xbc8dae98e223747d,
    0x3fefaf482d8e67f1,
    0x3c8ec3bc41aa2008,
    0x3fefba1bee615a27,
    0x3c842b94c3a9eb32,
    0x3fefc52b376bba97,
    0x3c8a64a931d185ee,
    0x3fefd0765b6e4540,
    0xbc8e37bae43be3ed,
    0x3fefdbfdad9cbe14,
    0x3c77893b4d91cd9d,
    0x3fefe7c1819e90d8,
    0x3c5305c14160cc89,
    0x3feff3c22b8f71f1,
];

const fn top12(x: f64) u32 {
    return (bits(x) >> 52) as u32;
}

const fn exp_special(tmp: f64, sbits0: u64, ki: u64) f64 {
    let mut sbits = sbits0;
    if (ki & 0x80000000) == 0 {
        sbits = sbits.wrapping_sub(1009u64 << 52);
        let scale = dbl(sbits);
        return 0x1p1009 * (scale + scale * tmp);
    }
    sbits = sbits.wrapping_add(1022u64 << 52);
    let scale = dbl(sbits);
    let mut y = scale + scale * tmp;
    if y < 1.0 {
        let mut lo = scale - y + scale * tmp;
        let hi = 1.0 + y;
        lo = 1.0 - hi + y + lo;
        y = hi + lo - 1.0;
    }
    return 0x1p-1022 * y;
}

/// Computes the base-`e` exponential `e^x` (`f64`).
pub(package) const fn exp_impl(x: f64) f64 {
    let mut abstop = top12(x) & 0x7ff;
    if abstop.wrapping_sub(top12(0x1p-54)) >= top12(512.0) - top12(0x1p-54) {
        if abstop.wrapping_sub(top12(0x1p-54)) >= 0x80000000 {
            return 1.0;
        }
        if abstop >= top12(1024.0) {
            if bits(x) == bits(-INF) {
                return 0.0;
            }
            if abstop >= top12(INF) {
                return 1.0 + x;
            }
            if bits(x) >> 63 != 0 {
                return uflow(0);
            }
            return oflow(0);
        }
        abstop = 0;
    }
    let z = EXP_INVLN2N * x;
    let mut kd = z + EXP_SHIFT;
    let ki = bits(kd);
    kd -= EXP_SHIFT;
    let r = x + kd * EXP_NEGLN2HIN + kd * EXP_NEGLN2LON;
    let idx = (2 * (ki % 128)) as usize;
    let top = ki << 52 - 7;
    let tail = dbl(EXP_TAB[idx]);
    let sbits = EXP_TAB[idx + 1].wrapping_add(top);
    let r2 = r * r;
    let tmp = tail + r + r2 * (EXP_POLY[0] + r * EXP_POLY[1]) + r2 * r2 * (EXP_POLY[2] + r * EXP_POLY[3]);
    if abstop == 0 {
        return exp_special(tmp, sbits, ki);
    }
    let scale = dbl(sbits);
    return scale + scale * tmp;
}

const fn exp2_special(tmp: f64, sbits0: u64, ki: u64) f64 {
    let mut sbits = sbits0;
    if (ki & 0x80000000) == 0 {
        sbits = sbits.wrapping_sub(1u64 << 52);
        let scale = dbl(sbits);
        return 2.0 * (scale + scale * tmp);
    }
    sbits = sbits.wrapping_add(1022u64 << 52);
    let scale = dbl(sbits);
    let mut y = scale + scale * tmp;
    if y < 1.0 {
        let mut lo = scale - y + scale * tmp;
        let hi = 1.0 + y;
        lo = 1.0 - hi + y + lo;
        y = hi + lo - 1.0;
    }
    return 0x1p-1022 * y;
}

/// Computes the base-2 exponential `2^x` (`f64`).
pub(package) const fn exp2_impl(x: f64) f64 {
    let mut abstop = top12(x) & 0x7ff;
    if abstop.wrapping_sub(top12(0x1p-54)) >= top12(512.0) - top12(0x1p-54) {
        if abstop.wrapping_sub(top12(0x1p-54)) >= 0x80000000 {
            return 1.0;
        }
        if abstop >= top12(1024.0) {
            if bits(x) == bits(-INF) {
                return 0.0;
            }
            if abstop >= top12(INF) {
                return 1.0 + x;
            }
            if bits(x) >> 63 == 0 {
                return oflow(0);
            } else if bits(x) >= bits(-1075.0) {
                return uflow(0);
            }
        }
        if bits(x) << 1 > bits(928.0) << 1 {
            abstop = 0;
        }
    }
    let mut kd = x + EXP_EXP2_SHIFT;
    let ki = bits(kd);
    kd -= EXP_EXP2_SHIFT;
    let r = x - kd;
    let idx = (2 * (ki % 128)) as usize;
    let top = ki << 52 - 7;
    let tail = dbl(EXP_TAB[idx]);
    let sbits = EXP_TAB[idx + 1].wrapping_add(top);
    let r2 = r * r;
    let tmp = tail + r * EXP2_POLY[0] + r2 * (EXP2_POLY[1] + r * EXP2_POLY[2]) + r2 * r2 * (EXP2_POLY[3] + r * EXP2_POLY[4]);
    if abstop == 0 {
        return exp2_special(tmp, sbits, ki);
    }
    let scale = dbl(sbits);
    return scale + scale * tmp;
}

const LOG_LN2HI: f64 = 0x1.62e42fefa3800p-1;
const LOG_LN2LO: f64 = 0x1.ef35793c76730p-45;
const LOG_POLY: [f64; 5] = [
    -0x1.0000000000001p-1,
    0x1.555555551305bp-2,
    -0x1.fffffffeb4590p-3,
    0x1.999b324f10111p-3,
    -0x1.55575e506c89fp-3,
];
const LOG_POLY1: [f64; 11] = [
    -0x1.0000000000000p-1,
    0x1.5555555555577p-2,
    -0x1.ffffffffffdcbp-3,
    0x1.999999995dd0cp-3,
    -0x1.55555556745a7p-3,
    0x1.24924a344de30p-3,
    -0x1.fffffa4423d65p-4,
    0x1.c7184282ad6cap-4,
    -0x1.999eb43b068ffp-4,
    0x1.78182f7afd085p-4,
    -0x1.5521375d145cdp-4,
];
const LOG_TAB: [f64; 256] = [
    0x1.734f0c3e0de9fp+0,
    -0x1.7cc7f79e69000p-2,
    0x1.713786a2ce91fp+0,
    -0x1.76feec20d0000p-2,
    0x1.6f26008fab5a0p+0,
    -0x1.713e31351e000p-2,
    0x1.6d1a61f138c7dp+0,
    -0x1.6b85b38287800p-2,
    0x1.6b1490bc5b4d1p+0,
    -0x1.65d5590807800p-2,
    0x1.69147332f0cbap+0,
    -0x1.602d076180000p-2,
    0x1.6719f18224223p+0,
    -0x1.5a8ca86909000p-2,
    0x1.6524f99a51ed9p+0,
    -0x1.54f4356035000p-2,
    0x1.63356aa8f24c4p+0,
    -0x1.4f637c36b4000p-2,
    0x1.614b36b9ddc14p+0,
    -0x1.49da7fda85000p-2,
    0x1.5f66452c65c4cp+0,
    -0x1.445923989a800p-2,
    0x1.5d867b5912c4fp+0,
    -0x1.3edf439b0b800p-2,
    0x1.5babccb5b90dep+0,
    -0x1.396ce448f7000p-2,
    0x1.59d61f2d91a78p+0,
    -0x1.3401e17bda000p-2,
    0x1.5805612465687p+0,
    -0x1.2e9e2ef468000p-2,
    0x1.56397cee76bd3p+0,
    -0x1.2941b3830e000p-2,
    0x1.54725e2a77f93p+0,
    -0x1.23ec58cda8800p-2,
    0x1.52aff42064583p+0,
    -0x1.1e9e129279000p-2,
    0x1.50f22dbb2bddfp+0,
    -0x1.1956d2b48f800p-2,
    0x1.4f38f4734ded7p+0,
    -0x1.141679ab9f800p-2,
    0x1.4d843cfde2840p+0,
    -0x1.0edd094ef9800p-2,
    0x1.4bd3ec078a3c8p+0,
    -0x1.09aa518db1000p-2,
    0x1.4a27fc3e0258ap+0,
    -0x1.047e65263b800p-2,
    0x1.4880524d48434p+0,
    -0x1.feb224586f000p-3,
    0x1.46dce1b192d0bp+0,
    -0x1.f474a7517b000p-3,
    0x1.453d9d3391854p+0,
    -0x1.ea4443d103000p-3,
    0x1.43a2744b4845ap+0,
    -0x1.e020d44e9b000p-3,
    0x1.420b54115f8fbp+0,
    -0x1.d60a22977f000p-3,
    0x1.40782da3ef4b1p+0,
    -0x1.cc00104959000p-3,
    0x1.3ee8f5d57fe8fp+0,
    -0x1.c202956891000p-3,
    0x1.3d5d9a00b4ce9p+0,
    -0x1.b81178d811000p-3,
    0x1.3bd60c010c12bp+0,
    -0x1.ae2c9ccd3d000p-3,
    0x1.3a5242b75dab8p+0,
    -0x1.a45402e129000p-3,
    0x1.38d22cd9fd002p+0,
    -0x1.9a877681df000p-3,
    0x1.3755bc5847a1cp+0,
    -0x1.90c6d69483000p-3,
    0x1.35dce49ad36e2p+0,
    -0x1.87120a645c000p-3,
    0x1.34679984dd440p+0,
    -0x1.7d68fb4143000p-3,
    0x1.32f5cceffcb24p+0,
    -0x1.73cb83c627000p-3,
    0x1.3187775a10d49p+0,
    -0x1.6a39a9b376000p-3,
    0x1.301c8373e3990p+0,
    -0x1.60b3154b7a000p-3,
    0x1.2eb4ebb95f841p+0,
    -0x1.5737d76243000p-3,
    0x1.2d50a0219a9d1p+0,
    -0x1.4dc7b8fc23000p-3,
    0x1.2bef9a8b7fd2ap+0,
    -0x1.4462c51d20000p-3,
    0x1.2a91c7a0c1babp+0,
    -0x1.3b08abc830000p-3,
    0x1.293726014b530p+0,
    -0x1.31b996b490000p-3,
    0x1.27dfa5757a1f5p+0,
    -0x1.2875490a44000p-3,
    0x1.268b39b1d3bbfp+0,
    -0x1.1f3b9f879a000p-3,
    0x1.2539d838ff5bdp+0,
    -0x1.160c8252ca000p-3,
    0x1.23eb7aac9083bp+0,
    -0x1.0ce7f57f72000p-3,
    0x1.22a012ba940b6p+0,
    -0x1.03cdc49fea000p-3,
    0x1.2157996cc4132p+0,
    -0x1.f57bdbc4b8000p-4,
    0x1.201201dd2fc9bp+0,
    -0x1.e370896404000p-4,
    0x1.1ecf4494d480bp+0,
    -0x1.d17983ef94000p-4,
    0x1.1d8f5528f6569p+0,
    -0x1.bf9674ed8a000p-4,
    0x1.1c52311577e7cp+0,
    -0x1.adc79202f6000p-4,
    0x1.1b17c74cb26e9p+0,
    -0x1.9c0c3e7288000p-4,
    0x1.19e010c2c1ab6p+0,
    -0x1.8a646b372c000p-4,
    0x1.18ab07bb670bdp+0,
    -0x1.78d01b3ac0000p-4,
    0x1.1778a25efbcb6p+0,
    -0x1.674f145380000p-4,
    0x1.1648d354c31dap+0,
    -0x1.55e0e6d878000p-4,
    0x1.151b990275fddp+0,
    -0x1.4485cdea1e000p-4,
    0x1.13f0ea432d24cp+0,
    -0x1.333d94d6aa000p-4,
    0x1.12c8b7210f9dap+0,
    -0x1.22079f8c56000p-4,
    0x1.11a3028ecb531p+0,
    -0x1.10e4698622000p-4,
    0x1.107fbda8434afp+0,
    -0x1.ffa6c6ad20000p-5,
    0x1.0f5ee0f4e6bb3p+0,
    -0x1.dda8d4a774000p-5,
    0x1.0e4065d2a9fcep+0,
    -0x1.bbcece4850000p-5,
    0x1.0d244632ca521p+0,
    -0x1.9a1894012c000p-5,
    0x1.0c0a77ce2981ap+0,
    -0x1.788583302c000p-5,
    0x1.0af2f83c636d1p+0,
    -0x1.5715e67d68000p-5,
    0x1.09ddb98a01339p+0,
    -0x1.35c8a49658000p-5,
    0x1.08cabaf52e7dfp+0,
    -0x1.149e364154000p-5,
    0x1.07b9f2f4e28fbp+0,
    -0x1.e72c082eb8000p-6,
    0x1.06ab58c358f19p+0,
    -0x1.a55f152528000p-6,
    0x1.059eea5ecf92cp+0,
    -0x1.63d62cf818000p-6,
    0x1.04949cdd12c90p+0,
    -0x1.228fb8caa0000p-6,
    0x1.038c6c6f0ada9p+0,
    -0x1.c317b20f90000p-7,
    0x1.02865137932a9p+0,
    -0x1.419355daa0000p-7,
    0x1.0182427ea7348p+0,
    -0x1.81203c2ec0000p-8,
    0x1.008040614b195p+0,
    -0x1.0040979240000p-9,
    0x1.fe01ff726fa1ap-1,
    0x1.feff384900000p-9,
    0x1.fa11cc261ea74p-1,
    0x1.7dc41353d0000p-7,
    0x1.f6310b081992ep-1,
    0x1.3cea3c4c28000p-6,
    0x1.f25f63ceeadcdp-1,
    0x1.b9fc114890000p-6,
    0x1.ee9c8039113e7p-1,
    0x1.1b0d8ce110000p-5,
    0x1.eae8078cbb1abp-1,
    0x1.58a5bd001c000p-5,
    0x1.e741aa29d0c9bp-1,
    0x1.95c8340d88000p-5,
    0x1.e3a91830a99b5p-1,
    0x1.d276aef578000p-5,
    0x1.e01e009609a56p-1,
    0x1.07598e598c000p-4,
    0x1.dca01e577bb98p-1,
    0x1.253f5e30d2000p-4,
    0x1.d92f20b7c9103p-1,
    0x1.42edd8b380000p-4,
    0x1.d5cac66fb5ccep-1,
    0x1.606598757c000p-4,
    0x1.d272caa5ede9dp-1,
    0x1.7da76356a0000p-4,
    0x1.cf26e3e6b2ccdp-1,
    0x1.9ab434e1c6000p-4,
    0x1.cbe6da2a77902p-1,
    0x1.b78c7bb0d6000p-4,
    0x1.c8b266d37086dp-1,
    0x1.d431332e72000p-4,
    0x1.c5894bd5d5804p-1,
    0x1.f0a3171de6000p-4,
    0x1.c26b533bb9f8cp-1,
    0x1.067152b914000p-3,
    0x1.bf583eeece73fp-1,
    0x1.147858292b000p-3,
    0x1.bc4fd75db96c1p-1,
    0x1.2266ecdca3000p-3,
    0x1.b951e0c864a28p-1,
    0x1.303d7a6c55000p-3,
    0x1.b65e2c5ef3e2cp-1,
    0x1.3dfc33c331000p-3,
    0x1.b374867c9888bp-1,
    0x1.4ba366b7a8000p-3,
    0x1.b094b211d304ap-1,
    0x1.5933928d1f000p-3,
    0x1.adbe885f2ef7ep-1,
    0x1.66acd2418f000p-3,
    0x1.aaf1d31603da2p-1,
    0x1.740f8ec669000p-3,
    0x1.a82e63fd358a7p-1,
    0x1.815c0f51af000p-3,
    0x1.a5740ef09738bp-1,
    0x1.8e92954f68000p-3,
    0x1.a2c2a90ab4b27p-1,
    0x1.9bb3602f84000p-3,
    0x1.a01a01393f2d1p-1,
    0x1.a8bed1c2c0000p-3,
    0x1.9d79f24db3c1bp-1,
    0x1.b5b515c01d000p-3,
    0x1.9ae2505c7b190p-1,
    0x1.c2967ccbcc000p-3,
    0x1.9852ef297ce2fp-1,
    0x1.cf635d5486000p-3,
    0x1.95cbaeea44b75p-1,
    0x1.dc1bd3446c000p-3,
    0x1.934c69de74838p-1,
    0x1.e8c01b8cfe000p-3,
    0x1.90d4f2f6752e6p-1,
    0x1.f5509c0179000p-3,
    0x1.8e6528effd79dp-1,
    0x1.00e6c121fb800p-2,
    0x1.8bfce9fcc007cp-1,
    0x1.071b80e93d000p-2,
    0x1.899c0dabec30ep-1,
    0x1.0d46b9e867000p-2,
    0x1.87427aa2317fbp-1,
    0x1.13687334bd000p-2,
    0x1.84f00acb39a08p-1,
    0x1.1980d67234800p-2,
    0x1.82a49e8653e55p-1,
    0x1.1f8ffe0cc8000p-2,
    0x1.8060195f40260p-1,
    0x1.2595fd7636800p-2,
    0x1.7e22563e0a329p-1,
    0x1.2b9300914a800p-2,
    0x1.7beb377dcb5adp-1,
    0x1.3187210436000p-2,
    0x1.79baa679725c2p-1,
    0x1.377266dec1800p-2,
    0x1.77907f2170657p-1,
    0x1.3d54ffbaf3000p-2,
    0x1.756cadbd6130cp-1,
    0x1.432eee32fe000p-2,
];
const LOG_TAB2: [f64; 256] = [
    0x1.61000014fb66bp-1,
    0x1.e026c91425b3cp-56,
    0x1.63000034db495p-1,
    0x1.dbfea48005d41p-55,
    0x1.650000d94d478p-1,
    0x1.e7fa786d6a5b7p-55,
    0x1.67000074e6fadp-1,
    0x1.1fcea6b54254cp-57,
    0x1.68ffffedf0faep-1,
    -0x1.c7e274c590efdp-56,
    0x1.6b0000763c5bcp-1,
    -0x1.ac16848dcda01p-55,
    0x1.6d0001e5cc1f6p-1,
    0x1.33f1c9d499311p-55,
    0x1.6efffeb05f63ep-1,
    -0x1.e80041ae22d53p-56,
    0x1.710000e869780p-1,
    0x1.bff6671097952p-56,
    0x1.72ffffc67e912p-1,
    0x1.c00e226bd8724p-55,
    0x1.74fffdf81116ap-1,
    -0x1.e02916ef101d2p-57,
    0x1.770000f679c90p-1,
    -0x1.7fc71cd549c74p-57,
    0x1.78ffffa7ec835p-1,
    0x1.1bec19ef50483p-55,
    0x1.7affffe20c2e6p-1,
    -0x1.07e1729cc6465p-56,
    0x1.7cfffed3fc900p-1,
    -0x1.08072087b8b1cp-55,
    0x1.7efffe9261a76p-1,
    0x1.dc0286d9df9aep-55,
    0x1.81000049ca3e8p-1,
    0x1.97fd251e54c33p-55,
    0x1.8300017932c8fp-1,
    -0x1.afee9b630f381p-55,
    0x1.850000633739cp-1,
    0x1.9bfbf6b6535bcp-55,
    0x1.87000204289c6p-1,
    -0x1.bbf65f3117b75p-55,
    0x1.88fffebf57904p-1,
    -0x1.9006ea23dcb57p-55,
    0x1.8b00022bc04dfp-1,
    -0x1.d00df38e04b0ap-56,
    0x1.8cfffe50c1b8ap-1,
    -0x1.8007146ff9f05p-55,
    0x1.8effffc918e43p-1,
    0x1.3817bd07a7038p-55,
    0x1.910001efa5fc7p-1,
    0x1.93e9176dfb403p-55,
    0x1.9300013467bb9p-1,
    0x1.f804e4b980276p-56,
    0x1.94fffe6ee076fp-1,
    -0x1.f7ef0d9ff622ep-55,
    0x1.96fffde3c12d1p-1,
    -0x1.082aa962638bap-56,
    0x1.98ffff4458a0dp-1,
    -0x1.7801b9164a8efp-55,
    0x1.9afffdd982e3ep-1,
    -0x1.740e08a5a9337p-55,
    0x1.9cfffed49fb66p-1,
    0x1.fce08c19be000p-60,
    0x1.9f00020f19c51p-1,
    -0x1.a3faa27885b0ap-55,
    0x1.a10001145b006p-1,
    0x1.4ff489958da56p-56,
    0x1.a300007bbf6fap-1,
    0x1.cbeab8a2b6d18p-55,
    0x1.a500010971d79p-1,
    0x1.8fecadd787930p-55,
    0x1.a70001df52e48p-1,
    -0x1.f41763dd8abdbp-55,
    0x1.a90001c593352p-1,
    -0x1.ebf0284c27612p-55,
    0x1.ab0002a4f3e4bp-1,
    -0x1.9fd043cff3f5fp-57,
    0x1.acfffd7ae1ed1p-1,
    -0x1.23ee7129070b4p-55,
    0x1.aefffee510478p-1,
    0x1.a063ee00edea3p-57,
    0x1.b0fffdb650d5bp-1,
    0x1.a06c8381f0ab9p-58,
    0x1.b2ffffeaaca57p-1,
    -0x1.9011e74233c1dp-56,
    0x1.b4fffd995badcp-1,
    -0x1.9ff1068862a9fp-56,
    0x1.b7000249e659cp-1,
    0x1.aff45d0864f3ep-55,
    0x1.b8ffff9871640p-1,
    0x1.cfe7796c2c3f9p-56,
    0x1.bafffd204cb4fp-1,
    -0x1.3ff27eef22bc4p-57,
    0x1.bcfffd2415c45p-1,
    -0x1.cffb7ee3bea21p-57,
    0x1.beffff86309dfp-1,
    -0x1.14103972e0b5cp-55,
    0x1.c0fffe1b57653p-1,
    0x1.bc16494b76a19p-55,
    0x1.c2ffff1fa57e3p-1,
    -0x1.4feef8d30c6edp-57,
    0x1.c4fffdcbfe424p-1,
    -0x1.43f68bcec4775p-55,
    0x1.c6fffed54b9f7p-1,
    0x1.47ea3f053e0ecp-55,
    0x1.c8fffeb998fd5p-1,
    0x1.383068df992f1p-56,
    0x1.cb0002125219ap-1,
    -0x1.8fd8e64180e04p-57,
    0x1.ccfffdd94469cp-1,
    0x1.e7ebe1cc7ea72p-55,
    0x1.cefffeafdc476p-1,
    0x1.ebe39ad9f88fep-55,
    0x1.d1000169af82bp-1,
    0x1.57d91a8b95a71p-56,
    0x1.d30000d0ff71dp-1,
    0x1.9c1906970c7dap-55,
    0x1.d4fffea790fc4p-1,
    -0x1.80e37c558fe0cp-58,
    0x1.d70002edc87e5p-1,
    -0x1.f80d64dc10f44p-56,
    0x1.d900021dc82aap-1,
    -0x1.47c8f94fd5c5cp-56,
    0x1.dafffd86b0283p-1,
    0x1.c7f1dc521617ep-55,
    0x1.dd000296c4739p-1,
    0x1.8019eb2ffb153p-55,
    0x1.defffe54490f5p-1,
    0x1.e00d2c652cc89p-57,
    0x1.e0fffcdabf694p-1,
    -0x1.f8340202d69d2p-56,
    0x1.e2fffdb52c8ddp-1,
    0x1.b00c1ca1b0864p-56,
    0x1.e4ffff24216efp-1,
    0x1.2ffa8b094ab51p-56,
    0x1.e6fffe88a5e11p-1,
    -0x1.7f673b1efbe59p-58,
    0x1.e9000119eff0dp-1,
    -0x1.4808d5e0bc801p-55,
    0x1.eafffdfa51744p-1,
    0x1.80006d54320b5p-56,
    0x1.ed0001a127fa1p-1,
    -0x1.002f860565c92p-58,
    0x1.ef00007babcc4p-1,
    -0x1.540445d35e611p-55,
    0x1.f0ffff57a8d02p-1,
    -0x1.ffb3139ef9105p-59,
    0x1.f30001ee58ac7p-1,
    0x1.a81acf2731155p-55,
    0x1.f4ffff5823494p-1,
    0x1.a3f41d4d7c743p-55,
    0x1.f6ffffca94c6bp-1,
    -0x1.202f41c987875p-57,
    0x1.f8fffe1f9c441p-1,
    0x1.77dd1f477e74bp-56,
    0x1.fafffd2e0e37ep-1,
    -0x1.f01199a7ca331p-57,
    0x1.fd0001c77e49ep-1,
    0x1.181ee4bceacb1p-56,
    0x1.feffff7e0c331p-1,
    -0x1.e05370170875ap-57,
    0x1.00ffff465606ep+0,
    -0x1.a7ead491c0adap-55,
    0x1.02ffff3867a58p+0,
    -0x1.77f69c3fcb2e0p-54,
    0x1.04ffffdfc0d17p+0,
    0x1.7bffe34cb945bp-54,
    0x1.0700003cd4d82p+0,
    0x1.20083c0e456cbp-55,
    0x1.08ffff9f2cbe8p+0,
    -0x1.dffdfbe37751ap-57,
    0x1.0b000010cda65p+0,
    -0x1.13f7faee626ebp-54,
    0x1.0d00001a4d338p+0,
    0x1.07dfa79489ff7p-55,
    0x1.0effffadafdfdp+0,
    -0x1.7040570d66bc0p-56,
    0x1.110000bbafd96p+0,
    0x1.e80d4846d0b62p-55,
    0x1.12ffffae5f45dp+0,
    0x1.dbffa64fd36efp-54,
    0x1.150000dd59ad9p+0,
    0x1.a0077701250aep-54,
    0x1.170000f21559ap+0,
    0x1.dfdf9e2e3deeep-55,
    0x1.18ffffc275426p+0,
    0x1.10030dc3b7273p-54,
    0x1.1b000123d3c59p+0,
    0x1.97f7980030188p-54,
    0x1.1cffff8299eb7p+0,
    -0x1.5f932ab9f8c67p-57,
    0x1.1effff48ad400p+0,
    0x1.37fbf9da75bebp-54,
    0x1.210000c8b86a4p+0,
    0x1.f806b91fd5b22p-54,
    0x1.2300003854303p+0,
    0x1.3ffc2eb9fbf33p-54,
    0x1.24fffffbcf684p+0,
    0x1.601e77e2e2e72p-56,
    0x1.26ffff52921d9p+0,
    0x1.ffcbb767f0c61p-56,
    0x1.2900014933a3cp+0,
    -0x1.202ca3c02412bp-56,
    0x1.2b00014556313p+0,
    -0x1.2808233f21f02p-54,
    0x1.2cfffebfe523bp+0,
    -0x1.8ff7e384fdcf2p-55,
    0x1.2f0000bb8ad96p+0,
    -0x1.5ff51503041c5p-55,
    0x1.30ffffb7ae2afp+0,
    -0x1.10071885e289dp-55,
    0x1.32ffffeac5f7fp+0,
    -0x1.1ff5d3fb7b715p-54,
    0x1.350000ca66756p+0,
    0x1.57f82228b82bdp-54,
    0x1.3700011fbf721p+0,
    0x1.000bac40dd5ccp-55,
    0x1.38ffff9592fb9p+0,
    -0x1.43f9d2db2a751p-54,
    0x1.3b00004ddd242p+0,
    0x1.57f6b707638e1p-55,
    0x1.3cffff5b2c957p+0,
    0x1.a023a10bf1231p-56,
    0x1.3efffeab0b418p+0,
    0x1.87f6d66b152b0p-54,
    0x1.410001532aff4p+0,
    0x1.7f8375f198524p-57,
    0x1.4300017478b29p+0,
    0x1.301e672dc5143p-55,
    0x1.44fffe795b463p+0,
    0x1.9ff69b8b2895ap-55,
    0x1.46fffe80475e0p+0,
    -0x1.5c0b19bc2f254p-54,
    0x1.48fffef6fc1e7p+0,
    0x1.b4009f23a2a72p-54,
    0x1.4afffe5bea704p+0,
    -0x1.4ffb7bf0d7d45p-54,
    0x1.4d000171027dep+0,
    -0x1.9c06471dc6a3dp-54,
    0x1.4f0000ff03ee2p+0,
    0x1.77f890b85531cp-54,
    0x1.5100012dc4bd1p+0,
    0x1.004657166a436p-57,
    0x1.530001605277ap+0,
    -0x1.6bfcece233209p-54,
    0x1.54fffecdb704cp+0,
    -0x1.902720505a1d7p-55,
    0x1.56fffef5f54a9p+0,
    0x1.bbfe60ec96412p-54,
    0x1.5900017e61012p+0,
    0x1.87ec581afef90p-55,
    0x1.5b00003c93e92p+0,
    -0x1.f41080abf0cc0p-54,
    0x1.5d0001d4919bcp+0,
    -0x1.8812afb254729p-54,
    0x1.5efffe7b87a89p+0,
    -0x1.47eb780ed6904p-54,
];

const fn top16(x: f64) u32 {
    return (bits(x) >> 48) as u32;
}

/// Computes the natural logarithm `ln(x)` (`f64`).
pub(package) const fn log_impl(x: f64) f64 {
    let mut ix = bits(x);
    let top = top16(x);
    let lo_b = bits(1.0 - 0x1p-4);
    let hi_b = bits(1.0 + 0x1.09p-4);
    if ix.wrapping_sub(lo_b) < hi_b - lo_b {
        let r = x - 1.0;
        let r2 = r * r;
        let r3 = r * r2;
        let mut y = r3 * (LOG_POLY1[1] + r * LOG_POLY1[2] + r2 * LOG_POLY1[3] + r3 * (LOG_POLY1[4] + r * LOG_POLY1[5] + r2 * LOG_POLY1[6] + r3 * (LOG_POLY1[7] + r * LOG_POLY1[8] + r2 * LOG_POLY1[9] + r3 * LOG_POLY1[10])));
        let mut w = r * 0x1p27;
        let rhi = r + w - w;
        let rlo = r - rhi;
        w = rhi * rhi * LOG_POLY1[0];
        let hi = r + w;
        let mut lo = r - hi + w;
        lo += LOG_POLY1[0] * rlo * (rhi + r);
        y += lo;
        y += hi;
        return y;
    }
    if top.wrapping_sub(0x0010) >= 0x7ff0 - 0x0010 {
        if ix << 1 == 0 {
            return divzero(1);
        }
        if ix == bits(INF) {
            return x;
        }
        if (top & 0x8000) != 0 || (top & 0x7ff0) == 0x7ff0 {
            return invalid(x);
        }
        ix = bits(x * 0x1p52);
        ix = ix.wrapping_sub(52u64 << 52);
    }
    let tmp = ix.wrapping_sub(0x3fe6000000000000);
    let i = ((tmp >> 52 - 7) % 128) as usize;
    let k = (tmp as i64 >> 52) as i32;
    let iz = ix.wrapping_sub(tmp & 0xfffu64 << 52);
    let invc = LOG_TAB[2 * i];
    let logc = LOG_TAB[2 * i + 1];
    let z = dbl(iz);
    let r = (z - LOG_TAB2[2 * i] - LOG_TAB2[2 * i + 1]) * invc;
    let kd = k as f64;
    let w = kd * LOG_LN2HI + logc;
    let hi = w + r;
    let lo = w - hi + r + kd * LOG_LN2LO;
    let r2 = r * r;
    return lo + r2 * LOG_POLY[0] + r * r2 * (LOG_POLY[1] + r * LOG_POLY[2] + r2 * (LOG_POLY[3] + r * LOG_POLY[4])) + hi;
}

const LOG2_INVLN2HI: f64 = 0x1.7154765200000p+0;
const LOG2_INVLN2LO: f64 = 0x1.705fc2eefa200p-33;
const LOG2_POLY: [f64; 6] = [
    -0x1.71547652b8339p-1,
    0x1.ec709dc3a04bep-2,
    -0x1.7154764702ffbp-2,
    0x1.2776c50034c48p-2,
    -0x1.ec7b328ea92bcp-3,
    0x1.a6225e117f92ep-3,
];
const LOG2_POLY1: [f64; 10] = [
    -0x1.71547652b82fep-1,
    0x1.ec709dc3a03f7p-2,
    -0x1.71547652b7c3fp-2,
    0x1.2776c50f05be4p-2,
    -0x1.ec709dd768fe5p-3,
    0x1.a61761ec4e736p-3,
    -0x1.7153fbc64a79bp-3,
    0x1.484d154f01b4ap-3,
    -0x1.289e4a72c383cp-3,
    0x1.0b32f285aee66p-3,
];
const LOG2_TAB: [f64; 128] = [
    0x1.724286bb1acf8p+0,
    -0x1.1095feecdb000p-1,
    0x1.6e1f766d2cca1p+0,
    -0x1.08494bd76d000p-1,
    0x1.6a13d0e30d48ap+0,
    -0x1.00143aee8f800p-1,
    0x1.661ec32d06c85p+0,
    -0x1.efec5360b4000p-2,
    0x1.623fa951198f8p+0,
    -0x1.dfdd91ab7e000p-2,
    0x1.5e75ba4cf026cp+0,
    -0x1.cffae0cc79000p-2,
    0x1.5ac055a214fb8p+0,
    -0x1.c043811fda000p-2,
    0x1.571ed0f166e1ep+0,
    -0x1.b0b67323ae000p-2,
    0x1.53909590bf835p+0,
    -0x1.a152f5a2db000p-2,
    0x1.5014fed61adddp+0,
    -0x1.9217f5af86000p-2,
    0x1.4cab88e487bd0p+0,
    -0x1.8304db0719000p-2,
    0x1.49539b4334feep+0,
    -0x1.74189f9a9e000p-2,
    0x1.460cbdfafd569p+0,
    -0x1.6552bb5199000p-2,
    0x1.42d664ee4b953p+0,
    -0x1.56b23a29b1000p-2,
    0x1.3fb01111dd8a6p+0,
    -0x1.483650f5fa000p-2,
    0x1.3c995b70c5836p+0,
    -0x1.39de937f6a000p-2,
    0x1.3991c4ab6fd4ap+0,
    -0x1.2baa1538d6000p-2,
    0x1.3698e0ce099b5p+0,
    -0x1.1d98340ca4000p-2,
    0x1.33ae48213e7b2p+0,
    -0x1.0fa853a40e000p-2,
    0x1.30d191985bdb1p+0,
    -0x1.01d9c32e73000p-2,
    0x1.2e025cab271d7p+0,
    -0x1.e857da2fa6000p-3,
    0x1.2b404cf13cd82p+0,
    -0x1.cd3c8633d8000p-3,
    0x1.288b02c7ccb50p+0,
    -0x1.b26034c14a000p-3,
    0x1.25e2263944de5p+0,
    -0x1.97c1c2f4fe000p-3,
    0x1.234563d8615b1p+0,
    -0x1.7d6023f800000p-3,
    0x1.20b46e33eaf38p+0,
    -0x1.633a71a05e000p-3,
    0x1.1e2eefdcda3ddp+0,
    -0x1.494f5e9570000p-3,
    0x1.1bb4a580b3930p+0,
    -0x1.2f9e424e0a000p-3,
    0x1.19453847f2200p+0,
    -0x1.162595afdc000p-3,
    0x1.16e06c0d5d73cp+0,
    -0x1.f9c9a75bd8000p-4,
    0x1.1485f47b7e4c2p+0,
    -0x1.c7b575bf9c000p-4,
    0x1.12358ad0085d1p+0,
    -0x1.960c60ff48000p-4,
    0x1.0fef00f532227p+0,
    -0x1.64ce247b60000p-4,
    0x1.0db2077d03a8fp+0,
    -0x1.33f78b2014000p-4,
    0x1.0b7e6d65980d9p+0,
    -0x1.0387d1a42c000p-4,
    0x1.0953efe7b408dp+0,
    -0x1.a6f9208b50000p-5,
    0x1.07325cac53b83p+0,
    -0x1.47a954f770000p-5,
    0x1.05197e40d1b5cp+0,
    -0x1.d23a8c50c0000p-6,
    0x1.03091c1208ea2p+0,
    -0x1.16a2629780000p-6,
    0x1.0101025b37e21p+0,
    -0x1.720f8d8e80000p-8,
    0x1.fc07ef9caa76bp-1,
    0x1.6fe53b1500000p-7,
    0x1.f4465d3f6f184p-1,
    0x1.11ccce10f8000p-5,
    0x1.ecc079f84107fp-1,
    0x1.c4dfc8c8b8000p-5,
    0x1.e573a99975ae8p-1,
    0x1.3aa321e574000p-4,
    0x1.de5d6f0bd3de6p-1,
    0x1.918a0d08b8000p-4,
    0x1.d77b681ff38b3p-1,
    0x1.e72e9da044000p-4,
    0x1.d0cb5724de943p-1,
    0x1.1dcd2507f6000p-3,
    0x1.ca4b2dc0e7563p-1,
    0x1.476ab03dea000p-3,
    0x1.c3f8ee8d6cb51p-1,
    0x1.7074377e22000p-3,
    0x1.bdd2b4f020c4cp-1,
    0x1.98ede8ba94000p-3,
    0x1.b7d6c006015cap-1,
    0x1.c0db86ad2e000p-3,
    0x1.b20366e2e338fp-1,
    0x1.e840aafcee000p-3,
    0x1.ac57026295039p-1,
    0x1.0790ab4678000p-2,
    0x1.a6d01bc2731ddp-1,
    0x1.1ac056801c000p-2,
    0x1.a16d3bc3ff18bp-1,
    0x1.2db11d4fee000p-2,
    0x1.9c2d14967feadp-1,
    0x1.406464ec58000p-2,
    0x1.970e4f47c9902p-1,
    0x1.52dbe093af000p-2,
    0x1.920fb3982bcf2p-1,
    0x1.651902050d000p-2,
    0x1.8d30187f759f1p-1,
    0x1.771d2cdeaf000p-2,
    0x1.886e5ebb9f66dp-1,
    0x1.88e9c857d9000p-2,
    0x1.83c97b658b994p-1,
    0x1.9a80155e16000p-2,
    0x1.7f405ffc61022p-1,
    0x1.abe186ed3d000p-2,
    0x1.7ad22181415cap-1,
    0x1.bd0f2aea0e000p-2,
    0x1.767dcf99eff8cp-1,
    0x1.ce0a43dbf4000p-2,
];
const LOG2_TAB2: [f64; 128] = [
    0x1.6200012b90a8ep-1,
    0x1.904ab0644b605p-55,
    0x1.66000045734a6p-1,
    0x1.1ff9bea62f7a9p-57,
    0x1.69fffc325f2c5p-1,
    0x1.27ecfcb3c90bap-55,
    0x1.6e00038b95a04p-1,
    0x1.8ff8856739326p-55,
    0x1.71fffe09994e3p-1,
    0x1.afd40275f82b1p-55,
    0x1.7600015590e10p-1,
    -0x1.2fd75b4238341p-56,
    0x1.7a00012655bd5p-1,
    0x1.808e67c242b76p-56,
    0x1.7e0003259e9a6p-1,
    -0x1.208e426f622b7p-57,
    0x1.81fffedb4b2d2p-1,
    -0x1.402461ea5c92fp-55,
    0x1.860002dfafcc3p-1,
    0x1.df7f4a2f29a1fp-57,
    0x1.89ffff78c6b50p-1,
    -0x1.e0453094995fdp-55,
    0x1.8e00039671566p-1,
    -0x1.a04f3bec77b45p-55,
    0x1.91fffe2bf1745p-1,
    -0x1.7fa34400e203cp-56,
    0x1.95fffcc5c9fd1p-1,
    -0x1.6ff8005a0695dp-56,
    0x1.9a0003bba4767p-1,
    0x1.0f8c4c4ec7e03p-56,
    0x1.9dfffe7b92da5p-1,
    0x1.e7fd9478c4602p-55,
    0x1.a1fffd72efdafp-1,
    -0x1.a0c554dcdae7ep-57,
    0x1.a5fffde04ff95p-1,
    0x1.67da98ce9b26bp-55,
    0x1.a9fffca5e8d2bp-1,
    -0x1.284c9b54c13dep-55,
    0x1.adfffddad03eap-1,
    0x1.812c8ea602e3cp-58,
    0x1.b1ffff10d3d4dp-1,
    -0x1.efaddad27789cp-55,
    0x1.b5fffce21165ap-1,
    0x1.3cb1719c61237p-58,
    0x1.b9fffd950e674p-1,
    0x1.3f7d94194ce00p-56,
    0x1.be000139ca8afp-1,
    0x1.50ac4215d9bc0p-56,
    0x1.c20005b46df99p-1,
    0x1.beea653e9c1c9p-57,
    0x1.c600040b9f7aep-1,
    -0x1.c079f274a70d6p-56,
    0x1.ca0006255fd8ap-1,
    -0x1.a0b4076e84c1fp-56,
    0x1.cdfffd94c095dp-1,
    0x1.8f933f99ab5d7p-55,
    0x1.d1ffff975d6cfp-1,
    -0x1.82c08665fe1bep-58,
    0x1.d5fffa2561c93p-1,
    -0x1.b04289bd295f3p-56,
    0x1.d9fff9d228b0cp-1,
    0x1.70251340fa236p-55,
    0x1.de00065bc7e16p-1,
    -0x1.5011e16a4d80cp-56,
    0x1.e200002f64791p-1,
    0x1.9802f09ef62e0p-55,
    0x1.e600057d7a6d8p-1,
    -0x1.e0b75580cf7fap-56,
    0x1.ea00027edc00cp-1,
    -0x1.c848309459811p-55,
    0x1.ee0006cf5cb7cp-1,
    -0x1.f8027951576f4p-55,
    0x1.f2000782b7dccp-1,
    -0x1.f81d97274538fp-55,
    0x1.f6000260c450ap-1,
    -0x1.071002727ffdcp-59,
    0x1.f9fffe88cd533p-1,
    -0x1.81bdce1fda8b0p-58,
    0x1.fdfffd50f8689p-1,
    0x1.7f91acb918e6ep-55,
    0x1.0200004292367p+0,
    0x1.b7ff365324681p-54,
    0x1.05fffe3e3d668p+0,
    0x1.6fa08ddae957bp-55,
    0x1.0a0000a85a757p+0,
    -0x1.7e2de80d3fb91p-58,
    0x1.0e0001a5f3fccp+0,
    -0x1.1823305c5f014p-54,
    0x1.11ffff8afbaf5p+0,
    -0x1.bfabb6680bac2p-55,
    0x1.15fffe54d91adp+0,
    -0x1.d7f121737e7efp-54,
    0x1.1a00011ac36e1p+0,
    0x1.c000a0516f5ffp-54,
    0x1.1e00019c84248p+0,
    -0x1.082fbe4da5da0p-54,
    0x1.220000ffe5e6ep+0,
    -0x1.8fdd04c9cfb43p-55,
    0x1.26000269fd891p+0,
    0x1.cfe2a7994d182p-55,
    0x1.2a00029a6e6dap+0,
    -0x1.00273715e8bc5p-56,
    0x1.2dfffe0293e39p+0,
    0x1.b7c39dab2a6f9p-54,
    0x1.31ffff7dcf082p+0,
    0x1.df1336edc5254p-56,
    0x1.35ffff05a8b60p+0,
    -0x1.e03564ccd31ebp-54,
    0x1.3a0002e0eaeccp+0,
    0x1.5f0e74bd3a477p-56,
    0x1.3e000043bb236p+0,
    0x1.c7dcb149d8833p-54,
    0x1.4200002d187ffp+0,
    0x1.e08afcf2d3d28p-56,
    0x1.460000d387cb1p+0,
    0x1.20837856599a6p-55,
    0x1.4a00004569f89p+0,
    -0x1.9fa5c904fbcd2p-55,
    0x1.4e000043543f3p+0,
    -0x1.81125ed175329p-56,
    0x1.51fffcc027f0fp+0,
    0x1.883d8847754dcp-54,
    0x1.55ffffd87b36fp+0,
    -0x1.709e731d02807p-55,
    0x1.59ffff21df7bap+0,
    0x1.7f79f68727b02p-55,
    0x1.5dfffebfc3481p+0,
    -0x1.180902e30e93ep-54,
];

/// Computes the base-2 logarithm `log2_impl(x)` (`f64`).
pub(package) const fn log2_impl(x: f64) f64 {
    let mut ix = bits(x);
    let top = top16(x);
    let lo_b = bits(1.0 - 0x1.5b51p-5);
    let hi_b = bits(1.0 + 0x1.6ab2p-5);
    if ix.wrapping_sub(lo_b) < hi_b - lo_b {
        let r = x - 1.0;
        let rhi = dbl(bits(r) & ~0u64 << 32);
        let rlo = r - rhi;
        let hi = rhi * LOG2_INVLN2HI;
        let mut lo = rlo * LOG2_INVLN2HI + r * LOG2_INVLN2LO;
        let r2 = r * r;
        let r4 = r2 * r2;
        let p = r2 * (LOG2_POLY1[0] + r * LOG2_POLY1[1]);
        let mut y = hi + p;
        lo += hi - y + p;
        lo += r4 * (LOG2_POLY1[2] + r * LOG2_POLY1[3] + r2 * (LOG2_POLY1[4] + r * LOG2_POLY1[5]) + r4 * (LOG2_POLY1[6] + r * LOG2_POLY1[7] + r2 * (LOG2_POLY1[8] + r * LOG2_POLY1[9])));
        y += lo;
        return y;
    }
    if top.wrapping_sub(0x0010) >= 0x7ff0 - 0x0010 {
        if ix << 1 == 0 {
            return divzero(1);
        }
        if ix == bits(INF) {
            return x;
        }
        if (top & 0x8000) != 0 || (top & 0x7ff0) == 0x7ff0 {
            return invalid(x);
        }
        ix = bits(x * 0x1p52);
        ix = ix.wrapping_sub(52u64 << 52);
    }
    let tmp = ix.wrapping_sub(0x3fe6000000000000);
    let i = ((tmp >> 52 - 6) % 64) as usize;
    let k = (tmp as i64 >> 52) as i32;
    let iz = ix.wrapping_sub(tmp & 0xfffu64 << 52);
    let invc = LOG2_TAB[2 * i];
    let logc = LOG2_TAB[2 * i + 1];
    let z = dbl(iz);
    let kd = k as f64;
    let r = (z - LOG2_TAB2[2 * i] - LOG2_TAB2[2 * i + 1]) * invc;
    let rhi = dbl(bits(r) & ~0u64 << 32);
    let rlo = r - rhi;
    let t1 = rhi * LOG2_INVLN2HI;
    let t2 = rlo * LOG2_INVLN2HI + r * LOG2_INVLN2LO;
    let t3 = kd + logc;
    let hi = t3 + t1;
    let lo = t3 - hi + t1 + t2;
    let r2 = r * r;
    let r4 = r2 * r2;
    let p = LOG2_POLY[0] + r * LOG2_POLY[1] + r2 * (LOG2_POLY[2] + r * LOG2_POLY[3]) + r4 * (LOG2_POLY[4] + r * LOG2_POLY[5]);
    return lo + r2 * p + hi;
}

const POW_LN2HI: f64 = 0x1.62e42fefa3800p-1;
const POW_LN2LO: f64 = 0x1.ef35793c76730p-45;
const POW_POLY: [f64; 7] = [
    -0x1.0000000000000p-1,
    -0x1.5555555555560p-1,
    0x1.0000000000006p-1,
    0x1.999999959554ep-1,
    -0x1.555555529a47ap-1,
    -0x1.2495b9b4845e9p+0,
    0x1.0002b8b263fc3p+0,
];
const POW_TAB: [f64; 512] = [
    0x1.6a00000000000p+0,
    0.0,
    -0x1.62c82f2b9c800p-2,
    0x1.ab42428375680p-48,
    0x1.6800000000000p+0,
    0.0,
    -0x1.5d1bdbf580800p-2,
    -0x1.ca508d8e0f720p-46,
    0x1.6600000000000p+0,
    0.0,
    -0x1.5767717455800p-2,
    -0x1.362a4d5b6506dp-45,
    0x1.6400000000000p+0,
    0.0,
    -0x1.51aad872df800p-2,
    -0x1.684e49eb067d5p-49,
    0x1.6200000000000p+0,
    0.0,
    -0x1.4be5f95777800p-2,
    -0x1.41b6993293ee0p-47,
    0x1.6000000000000p+0,
    0.0,
    -0x1.4618bc21c6000p-2,
    0x1.3d82f484c84ccp-46,
    0x1.5e00000000000p+0,
    0.0,
    -0x1.404308686a800p-2,
    0x1.c42f3ed820b3ap-50,
    0x1.5c00000000000p+0,
    0.0,
    -0x1.3a64c55694800p-2,
    0x1.0b1c686519460p-45,
    0x1.5a00000000000p+0,
    0.0,
    -0x1.347dd9a988000p-2,
    0x1.5594dd4c58092p-45,
    0x1.5800000000000p+0,
    0.0,
    -0x1.2e8e2bae12000p-2,
    0x1.67b1e99b72bd8p-45,
    0x1.5600000000000p+0,
    0.0,
    -0x1.2895a13de8800p-2,
    0x1.5ca14b6cfb03fp-46,
    0x1.5600000000000p+0,
    0.0,
    -0x1.2895a13de8800p-2,
    0x1.5ca14b6cfb03fp-46,
    0x1.5400000000000p+0,
    0.0,
    -0x1.22941fbcf7800p-2,
    -0x1.65a242853da76p-46,
    0x1.5200000000000p+0,
    0.0,
    -0x1.1c898c1699800p-2,
    -0x1.fafbc68e75404p-46,
    0x1.5000000000000p+0,
    0.0,
    -0x1.1675cababa800p-2,
    0x1.f1fc63382a8f0p-46,
    0x1.4e00000000000p+0,
    0.0,
    -0x1.1058bf9ae4800p-2,
    -0x1.6a8c4fd055a66p-45,
    0x1.4c00000000000p+0,
    0.0,
    -0x1.0a324e2739000p-2,
    -0x1.c6bee7ef4030ep-47,
    0x1.4a00000000000p+0,
    0.0,
    -0x1.0402594b4d000p-2,
    -0x1.036b89ef42d7fp-48,
    0x1.4a00000000000p+0,
    0.0,
    -0x1.0402594b4d000p-2,
    -0x1.036b89ef42d7fp-48,
    0x1.4800000000000p+0,
    0.0,
    -0x1.fb9186d5e4000p-3,
    0x1.d572aab993c87p-47,
    0x1.4600000000000p+0,
    0.0,
    -0x1.ef0adcbdc6000p-3,
    0x1.b26b79c86af24p-45,
    0x1.4400000000000p+0,
    0.0,
    -0x1.e27076e2af000p-3,
    -0x1.72f4f543fff10p-46,
    0x1.4200000000000p+0,
    0.0,
    -0x1.d5c216b4fc000p-3,
    0x1.1ba91bbca681bp-45,
    0x1.4000000000000p+0,
    0.0,
    -0x1.c8ff7c79aa000p-3,
    0x1.7794f689f8434p-45,
    0x1.4000000000000p+0,
    0.0,
    -0x1.c8ff7c79aa000p-3,
    0x1.7794f689f8434p-45,
    0x1.3e00000000000p+0,
    0.0,
    -0x1.bc286742d9000p-3,
    0x1.94eb0318bb78fp-46,
    0x1.3c00000000000p+0,
    0.0,
    -0x1.af3c94e80c000p-3,
    0x1.a4e633fcd9066p-52,
    0x1.3a00000000000p+0,
    0.0,
    -0x1.a23bc1fe2b000p-3,
    -0x1.58c64dc46c1eap-45,
    0x1.3a00000000000p+0,
    0.0,
    -0x1.a23bc1fe2b000p-3,
    -0x1.58c64dc46c1eap-45,
    0x1.3800000000000p+0,
    0.0,
    -0x1.9525a9cf45000p-3,
    -0x1.ad1d904c1d4e3p-45,
    0x1.3600000000000p+0,
    0.0,
    -0x1.87fa06520d000p-3,
    0x1.bbdbf7fdbfa09p-45,
    0x1.3400000000000p+0,
    0.0,
    -0x1.7ab890210e000p-3,
    0x1.bdb9072534a58p-45,
    0x1.3400000000000p+0,
    0.0,
    -0x1.7ab890210e000p-3,
    0x1.bdb9072534a58p-45,
    0x1.3200000000000p+0,
    0.0,
    -0x1.6d60fe719d000p-3,
    -0x1.0e46aa3b2e266p-46,
    0x1.3000000000000p+0,
    0.0,
    -0x1.5ff3070a79000p-3,
    -0x1.e9e439f105039p-46,
    0x1.3000000000000p+0,
    0.0,
    -0x1.5ff3070a79000p-3,
    -0x1.e9e439f105039p-46,
    0x1.2e00000000000p+0,
    0.0,
    -0x1.526e5e3a1b000p-3,
    -0x1.0de8b90075b8fp-45,
    0x1.2c00000000000p+0,
    0.0,
    -0x1.44d2b6ccb8000p-3,
    0x1.70cc16135783cp-46,
    0x1.2c00000000000p+0,
    0.0,
    -0x1.44d2b6ccb8000p-3,
    0x1.70cc16135783cp-46,
    0x1.2a00000000000p+0,
    0.0,
    -0x1.371fc201e9000p-3,
    0x1.178864d27543ap-48,
    0x1.2800000000000p+0,
    0.0,
    -0x1.29552f81ff000p-3,
    -0x1.48d301771c408p-45,
    0x1.2600000000000p+0,
    0.0,
    -0x1.1b72ad52f6000p-3,
    -0x1.e80a41811a396p-45,
    0x1.2600000000000p+0,
    0.0,
    -0x1.1b72ad52f6000p-3,
    -0x1.e80a41811a396p-45,
    0x1.2400000000000p+0,
    0.0,
    -0x1.0d77e7cd09000p-3,
    0x1.a699688e85bf4p-47,
    0x1.2400000000000p+0,
    0.0,
    -0x1.0d77e7cd09000p-3,
    0x1.a699688e85bf4p-47,
    0x1.2200000000000p+0,
    0.0,
    -0x1.fec9131dbe000p-4,
    -0x1.575545ca333f2p-45,
    0x1.2000000000000p+0,
    0.0,
    -0x1.e27076e2b0000p-4,
    0x1.a342c2af0003cp-45,
    0x1.2000000000000p+0,
    0.0,
    -0x1.e27076e2b0000p-4,
    0x1.a342c2af0003cp-45,
    0x1.1e00000000000p+0,
    0.0,
    -0x1.c5e548f5bc000p-4,
    -0x1.d0c57585fbe06p-46,
    0x1.1c00000000000p+0,
    0.0,
    -0x1.a926d3a4ae000p-4,
    0x1.53935e85baac8p-45,
    0x1.1c00000000000p+0,
    0.0,
    -0x1.a926d3a4ae000p-4,
    0x1.53935e85baac8p-45,
    0x1.1a00000000000p+0,
    0.0,
    -0x1.8c345d631a000p-4,
    0x1.37c294d2f5668p-46,
    0x1.1a00000000000p+0,
    0.0,
    -0x1.8c345d631a000p-4,
    0x1.37c294d2f5668p-46,
    0x1.1800000000000p+0,
    0.0,
    -0x1.6f0d28ae56000p-4,
    -0x1.69737c93373dap-45,
    0x1.1600000000000p+0,
    0.0,
    -0x1.51b073f062000p-4,
    0x1.f025b61c65e57p-46,
    0x1.1600000000000p+0,
    0.0,
    -0x1.51b073f062000p-4,
    0x1.f025b61c65e57p-46,
    0x1.1400000000000p+0,
    0.0,
    -0x1.341d7961be000p-4,
    0x1.c5edaccf913dfp-45,
    0x1.1400000000000p+0,
    0.0,
    -0x1.341d7961be000p-4,
    0x1.c5edaccf913dfp-45,
    0x1.1200000000000p+0,
    0.0,
    -0x1.16536eea38000p-4,
    0x1.47c5e768fa309p-46,
    0x1.1000000000000p+0,
    0.0,
    -0x1.f0a30c0118000p-5,
    0x1.d599e83368e91p-45,
    0x1.1000000000000p+0,
    0.0,
    -0x1.f0a30c0118000p-5,
    0x1.d599e83368e91p-45,
    0x1.0e00000000000p+0,
    0.0,
    -0x1.b42dd71198000p-5,
    0x1.c827ae5d6704cp-46,
    0x1.0e00000000000p+0,
    0.0,
    -0x1.b42dd71198000p-5,
    0x1.c827ae5d6704cp-46,
    0x1.0c00000000000p+0,
    0.0,
    -0x1.77458f632c000p-5,
    -0x1.cfc4634f2a1eep-45,
    0x1.0c00000000000p+0,
    0.0,
    -0x1.77458f632c000p-5,
    -0x1.cfc4634f2a1eep-45,
    0x1.0a00000000000p+0,
    0.0,
    -0x1.39e87b9fec000p-5,
    0x1.502b7f526feaap-48,
    0x1.0a00000000000p+0,
    0.0,
    -0x1.39e87b9fec000p-5,
    0x1.502b7f526feaap-48,
    0x1.0800000000000p+0,
    0.0,
    -0x1.f829b0e780000p-6,
    -0x1.980267c7e09e4p-45,
    0x1.0800000000000p+0,
    0.0,
    -0x1.f829b0e780000p-6,
    -0x1.980267c7e09e4p-45,
    0x1.0600000000000p+0,
    0.0,
    -0x1.7b91b07d58000p-6,
    -0x1.88d5493faa639p-45,
    0x1.0400000000000p+0,
    0.0,
    -0x1.fc0a8b0fc0000p-7,
    -0x1.f1e7cf6d3a69cp-50,
    0x1.0400000000000p+0,
    0.0,
    -0x1.fc0a8b0fc0000p-7,
    -0x1.f1e7cf6d3a69cp-50,
    0x1.0200000000000p+0,
    0.0,
    -0x1.fe02a6b100000p-8,
    -0x1.9e23f0dda40e4p-46,
    0x1.0200000000000p+0,
    0.0,
    -0x1.fe02a6b100000p-8,
    -0x1.9e23f0dda40e4p-46,
    0x1.0000000000000p+0,
    0.0,
    0.0,
    0.0,
    0x1.0000000000000p+0,
    0.0,
    0.0,
    0.0,
    0x1.fc00000000000p-1,
    0.0,
    0x1.0101575890000p-7,
    -0x1.0c76b999d2be8p-46,
    0x1.f800000000000p-1,
    0.0,
    0x1.0205658938000p-6,
    -0x1.3dc5b06e2f7d2p-45,
    0x1.f400000000000p-1,
    0.0,
    0x1.8492528c90000p-6,
    -0x1.aa0ba325a0c34p-45,
    0x1.f000000000000p-1,
    0.0,
    0x1.0415d89e74000p-5,
    0x1.111c05cf1d753p-47,
    0x1.ec00000000000p-1,
    0.0,
    0x1.466aed42e0000p-5,
    -0x1.c167375bdfd28p-45,
    0x1.e800000000000p-1,
    0.0,
    0x1.894aa149fc000p-5,
    -0x1.97995d05a267dp-46,
    0x1.e400000000000p-1,
    0.0,
    0x1.ccb73cdddc000p-5,
    -0x1.a68f247d82807p-46,
    0x1.e200000000000p-1,
    0.0,
    0x1.eea31c006c000p-5,
    -0x1.e113e4fc93b7bp-47,
    0x1.de00000000000p-1,
    0.0,
    0x1.1973bd1466000p-4,
    -0x1.5325d560d9e9bp-45,
    0x1.da00000000000p-1,
    0.0,
    0x1.3bdf5a7d1e000p-4,
    0x1.cc85ea5db4ed7p-45,
    0x1.d600000000000p-1,
    0.0,
    0x1.5e95a4d97a000p-4,
    -0x1.c69063c5d1d1ep-45,
    0x1.d400000000000p-1,
    0.0,
    0x1.700d30aeac000p-4,
    0x1.c1e8da99ded32p-49,
    0x1.d000000000000p-1,
    0.0,
    0x1.9335e5d594000p-4,
    0x1.3115c3abd47dap-45,
    0x1.cc00000000000p-1,
    0.0,
    0x1.b6ac88dad6000p-4,
    -0x1.390802bf768e5p-46,
    0x1.ca00000000000p-1,
    0.0,
    0x1.c885801bc4000p-4,
    0x1.646d1c65aacd3p-45,
    0x1.c600000000000p-1,
    0.0,
    0x1.ec739830a2000p-4,
    -0x1.dc068afe645e0p-45,
    0x1.c400000000000p-1,
    0.0,
    0x1.fe89139dbe000p-4,
    -0x1.534d64fa10afdp-45,
    0x1.c000000000000p-1,
    0.0,
    0x1.1178e8227e000p-3,
    0x1.1ef78ce2d07f2p-45,
    0x1.be00000000000p-1,
    0.0,
    0x1.1aa2b7e23f000p-3,
    0x1.ca78e44389934p-45,
    0x1.ba00000000000p-1,
    0.0,
    0x1.2d1610c868000p-3,
    0x1.39d6ccb81b4a1p-47,
    0x1.b800000000000p-1,
    0.0,
    0x1.365fcb0159000p-3,
    0x1.62fa8234b7289p-51,
    0x1.b400000000000p-1,
    0.0,
    0x1.4913d8333b000p-3,
    0x1.5837954fdb678p-45,
    0x1.b200000000000p-1,
    0.0,
    0x1.527e5e4a1b000p-3,
    0x1.633e8e5697dc7p-45,
    0x1.ae00000000000p-1,
    0.0,
    0x1.6574ebe8c1000p-3,
    0x1.9cf8b2c3c2e78p-46,
    0x1.ac00000000000p-1,
    0.0,
    0x1.6f0128b757000p-3,
    -0x1.5118de59c21e1p-45,
    0x1.aa00000000000p-1,
    0.0,
    0x1.7898d85445000p-3,
    -0x1.c661070914305p-46,
    0x1.a600000000000p-1,
    0.0,
    0x1.8beafeb390000p-3,
    -0x1.73d54aae92cd1p-47,
    0x1.a400000000000p-1,
    0.0,
    0x1.95a5adcf70000p-3,
    0x1.7f22858a0ff6fp-47,
    0x1.a000000000000p-1,
    0.0,
    0x1.a93ed3c8ae000p-3,
    -0x1.8724350562169p-45,
    0x1.9e00000000000p-1,
    0.0,
    0x1.b31d8575bd000p-3,
    -0x1.c358d4eace1aap-47,
    0x1.9c00000000000p-1,
    0.0,
    0x1.bd087383be000p-3,
    -0x1.d4bc4595412b6p-45,
    0x1.9a00000000000p-1,
    0.0,
    0x1.c6ffbc6f01000p-3,
    -0x1.1ec72c5962bd2p-48,
    0x1.9600000000000p-1,
    0.0,
    0x1.db13db0d49000p-3,
    -0x1.aff2af715b035p-45,
    0x1.9400000000000p-1,
    0.0,
    0x1.e530effe71000p-3,
    0x1.212276041f430p-51,
    0x1.9200000000000p-1,
    0.0,
    0x1.ef5ade4dd0000p-3,
    -0x1.a211565bb8e11p-51,
    0x1.9000000000000p-1,
    0.0,
    0x1.f991c6cb3b000p-3,
    0x1.bcbecca0cdf30p-46,
    0x1.8c00000000000p-1,
    0.0,
    0x1.07138604d5800p-2,
    0x1.89cdb16ed4e91p-48,
    0x1.8a00000000000p-1,
    0.0,
    0x1.0c42d67616000p-2,
    0x1.7188b163ceae9p-45,
    0x1.8800000000000p-1,
    0.0,
    0x1.1178e8227e800p-2,
    -0x1.c210e63a5f01cp-45,
    0x1.8600000000000p-1,
    0.0,
    0x1.16b5ccbacf800p-2,
    0x1.b9acdf7a51681p-45,
    0x1.8400000000000p-1,
    0.0,
    0x1.1bf99635a6800p-2,
    0x1.ca6ed5147bdb7p-45,
    0x1.8200000000000p-1,
    0.0,
    0x1.214456d0eb800p-2,
    0x1.a87deba46baeap-47,
    0x1.7e00000000000p-1,
    0.0,
    0x1.2bef07cdc9000p-2,
    0x1.a9cfa4a5004f4p-45,
    0x1.7c00000000000p-1,
    0.0,
    0x1.314f1e1d36000p-2,
    -0x1.8e27ad3213cb8p-45,
    0x1.7a00000000000p-1,
    0.0,
    0x1.36b6776be1000p-2,
    0x1.16ecdb0f177c8p-46,
    0x1.7800000000000p-1,
    0.0,
    0x1.3c25277333000p-2,
    0x1.83b54b606bd5cp-46,
    0x1.7600000000000p-1,
    0.0,
    0x1.419b423d5e800p-2,
    0x1.8e436ec90e09dp-47,
    0x1.7400000000000p-1,
    0.0,
    0x1.4718dc271c800p-2,
    -0x1.f27ce0967d675p-45,
    0x1.7200000000000p-1,
    0.0,
    0x1.4c9e09e173000p-2,
    -0x1.e20891b0ad8a4p-45,
    0x1.7000000000000p-1,
    0.0,
    0x1.522ae0738a000p-2,
    0x1.ebe708164c759p-45,
    0x1.6e00000000000p-1,
    0.0,
    0x1.57bf753c8d000p-2,
    0x1.fadedee5d40efp-46,
    0x1.6c00000000000p-1,
    0.0,
    0x1.5d5bddf596000p-2,
    -0x1.a0b2a08a465dcp-47,
];

const fn pow_log(ix: u64, tail: &mut f64) f64 {
    let tmp = ix.wrapping_sub(0x3fe6955500000000);
    let i = ((tmp >> 52 - 7) % 128) as usize;
    let k = (tmp as i64 >> 52) as i32;
    let iz = ix.wrapping_sub(tmp & 0xfffu64 << 52);
    let z = dbl(iz);
    let kd = k as f64;
    let invc = POW_TAB[4 * i];
    let logc = POW_TAB[4 * i + 2];
    let logctail = POW_TAB[4 * i + 3];
    let zhi = dbl(iz.wrapping_add(1u64 << 31) & ~0u64 << 32);
    let zlo = z - zhi;
    let rhi = zhi * invc - 1.0;
    let rlo = zlo * invc;
    let r = rhi + rlo;
    let t1 = kd * POW_LN2HI + logc;
    let t2 = t1 + r;
    let lo1 = kd * POW_LN2LO + logctail;
    let lo2 = t1 - t2 + r;
    let ar = POW_POLY[0] * r;
    let ar2 = r * ar;
    let ar3 = r * ar2;
    let arhi = POW_POLY[0] * rhi;
    let arhi2 = rhi * arhi;
    let hi = t2 + arhi2;
    let lo3 = rlo * (ar + arhi);
    let lo4 = t2 - hi + arhi2;
    let p = ar3 * (POW_POLY[1] + r * POW_POLY[2] + ar2 * (POW_POLY[3] + r * POW_POLY[4] + ar2 * (POW_POLY[5] + r * POW_POLY[6])));
    let lo = lo1 + lo2 + lo3 + lo4 + p;
    let y = hi + lo;
    *tail = hi - y + lo;
    return y;
}

fn pow_special(tmp: f64, sbits0: u64, ki: u64) f64 {
    let mut sbits = sbits0;
    if (ki & 0x80000000) == 0 {
        sbits = sbits.wrapping_sub(1009u64 << 52);
        let scale = dbl(sbits);
        return 0x1p1009 * (scale + scale * tmp);
    }
    sbits = sbits.wrapping_add(1022u64 << 52);
    let scale = dbl(sbits);
    let mut y = scale + scale * tmp;
    if fabs(y) < 1.0 {
        let one = if y < 0.0 {
            -1.0
        } else {
            1.0
        };
        let mut lo = scale - y + scale * tmp;
        let hi = one + y;
        lo = one - hi + y + lo;
        y = hi + lo - one;
        if y == 0.0 {
            y = dbl(sbits & 0x8000000000000000);
        }
    }
    return 0x1p-1022 * y;
}

const SIGN_BIAS: u32 = 0x800 << 7;

fn pow_exp(x: f64, xtail: f64, sign_bias: u32) f64 {
    let mut abstop = top12(x) & 0x7ff;
    if abstop.wrapping_sub(top12(0x1p-54)) >= top12(512.0) - top12(0x1p-54) {
        if abstop.wrapping_sub(top12(0x1p-54)) >= 0x80000000 {
            return if sign_bias != 0 {
                -1.0
            } else {
                1.0
            };
        }
        if abstop >= top12(1024.0) {
            if bits(x) >> 63 != 0 {
                return uflow(sign_bias);
            }
            return oflow(sign_bias);
        }
        abstop = 0;
    }
    let z = EXP_INVLN2N * x;
    let mut kd = z + EXP_SHIFT;
    let ki = bits(kd);
    kd -= EXP_SHIFT;
    let mut r = x + kd * EXP_NEGLN2HIN + kd * EXP_NEGLN2LON;
    r += xtail;
    let idx = (2 * (ki % 128)) as usize;
    let top = ki.wrapping_add(sign_bias) << 52 - 7;
    let tail = dbl(EXP_TAB[idx]);
    let sbits = EXP_TAB[idx + 1].wrapping_add(top);
    let r2 = r * r;
    let tmp = tail + r + r2 * (EXP_POLY[0] + r * EXP_POLY[1]) + r2 * r2 * (EXP_POLY[2] + r * EXP_POLY[3]);
    if abstop == 0 {
        return pow_special(tmp, sbits, ki);
    }
    let scale = dbl(sbits);
    return scale + scale * tmp;
}

const fn checkint(iy: u64) i32 {
    let e = (iy >> 52 & 0x7ff) as i32;
    if e < 0x3ff {
        return 0;
    }
    if e > 0x3ff + 52 {
        return 2;
    }
    if (iy & (1u64 << (0x3ff + 52 - e) as u64) - 1) != 0 {
        return 0;
    }
    if (iy & 1u64 << (0x3ff + 52 - e) as u64) != 0 {
        return 1;
    }
    return 2;
}

const fn zeroinfnan(i: u64) bool {
    return (i << 1).wrapping_sub(1) >= (bits(INF) << 1) - 1;
}

/// Computes `x` raised to the power `y` (`f64`).
pub(package) fn pow_impl(x: f64, y: f64) f64 {
    let mut sign_bias: u32 = 0;
    let mut ix = bits(x);
    let iy = bits(y);
    let mut topx = top12(x);
    let topy = top12(y);
    if topx.wrapping_sub(0x001) >= 0x7ff - 0x001 || (topy & 0x7ff).wrapping_sub(0x3be) >= 0x43e - 0x3be {
        if zeroinfnan(iy) {
            if iy << 1 == 0 {
                return 1.0;
            }
            if ix == bits(1.0) {
                return 1.0;
            }
            if ix << 1 > bits(INF) << 1 || iy << 1 > bits(INF) << 1 {
                return x + y;
            }
            if ix << 1 == bits(1.0) << 1 {
                return 1.0;
            }
            if ix << 1 < bits(1.0) << 1 == (iy >> 63 == 0) {
                return 0.0;
            }
            return y * y;
        }
        if zeroinfnan(ix) {
            let mut x2 = x * x;
            if ix >> 63 != 0 && checkint(iy) == 1 {
                x2 = -x2;
            }
            return if iy >> 63 != 0 {
                1.0 / x2
            } else {
                x2
            };
        }
        if ix >> 63 != 0 {
            let yint = checkint(iy);
            if yint == 0 {
                return invalid(x);
            }
            if yint == 1 {
                sign_bias = SIGN_BIAS;
            }
            ix &= 0x7fffffffffffffff;
            topx &= 0x7ff;
        }
        if (topy & 0x7ff).wrapping_sub(0x3be) >= 0x43e - 0x3be {
            if ix == bits(1.0) {
                return 1.0;
            }
            if (topy & 0x7ff) < 0x3be {
                return 1.0;
            }
            return if ix > bits(1.0) == topy < 0x800 {
                oflow(0)
            } else {
                uflow(0)
            };
        }
        if topx == 0 {
            ix = bits(x * 0x1p52);
            ix &= 0x7fffffffffffffff;
            ix = ix.wrapping_sub(52u64 << 52);
        }
    }
    let mut lo: f64 = 0.0;
    let hi = pow_log(ix, &mut lo);
    let yhi = dbl(iy & ~0u64 << 27);
    let ylo = y - yhi;
    let lhi = dbl(bits(hi) & ~0u64 << 27);
    let llo = hi - lhi + lo;
    let ehi = yhi * lhi;
    let elo = ylo * lhi + y * llo;
    return pow_exp(ehi, elo, sign_bias);
}

const EXP2F_TAB: [u64; 32] = [
    0x3ff0000000000000,
    0x3fefd9b0d3158574,
    0x3fefb5586cf9890f,
    0x3fef9301d0125b51,
    0x3fef72b83c7d517b,
    0x3fef54873168b9aa,
    0x3fef387a6e756238,
    0x3fef1e9df51fdee1,
    0x3fef06fe0a31b715,
    0x3feef1a7373aa9cb,
    0x3feedea64c123422,
    0x3feece086061892d,
    0x3feebfdad5362a27,
    0x3feeb42b569d4f82,
    0x3feeab07dd485429,
    0x3feea47eb03a5585,
    0x3feea09e667f3bcd,
    0x3fee9f75e8ec5f74,
    0x3feea11473eb0187,
    0x3feea589994cce13,
    0x3feeace5422aa0db,
    0x3feeb737b0cdc5e5,
    0x3feec49182a3f090,
    0x3feed503b23e255d,
    0x3feee89f995ad3ad,
    0x3feeff76f2fb5e47,
    0x3fef199bdd85529c,
    0x3fef3720dcef9069,
    0x3fef5818dcfba487,
    0x3fef7c97337b9b5f,
    0x3fefa4afa2a490da,
    0x3fefd0765b6e4540,
];
const EXP2F_SHIFT_SCALED: f64 = 0x1.8000000000000p+47;
const EXP2F_SHIFT: f64 = 0x1.8000000000000p+52;
const EXP2F_INVLN2_SCALED: f64 = 0x1.71547652b82fep+5;
const EXP2F_POLY: [f64; 3] = [0x1.c6af84b912394p-5, 0x1.ebfce50fac4f3p-3, 0x1.62e42ff0c52d6p-1];
const EXP2F_POLY_SCALED: [f64; 3] = [0x1.c6af84b912394p-20, 0x1.ebfce50fac4f3p-13, 0x1.62e42ff0c52d6p-6];

const fn top12f(x: f32) u32 {
    return bitsf(x) >> 20;
}

/// Computes the base-`e` exponential `e^x` (`f32`).
pub(package) const fn expf_impl(x: f32) f32 {
    let xd = x as f64;
    let abstop = top12f(x) & 0x7ff;
    if abstop >= top12f(88.0f32) {
        if bitsf(x) == bitsf(-INFF) {
            return 0.0f32;
        }
        if abstop >= top12f(INFF) {
            return x + x;
        }
        if x > 0x1.62e42ep6f32 {
            return oflowf(0);
        }
        if x < -0x1.9fe368p6f32 {
            return uflowf(0);
        }
    }
    let mut z = EXP2F_INVLN2_SCALED * xd;
    let mut kd = z + EXP2F_SHIFT;
    let ki = bits(kd);
    kd -= EXP2F_SHIFT;
    let r = z - kd;
    let mut t = EXP2F_TAB[(ki % 32) as usize];
    t = t.wrapping_add(ki << 52 - 5);
    let s = dbl(t);
    z = EXP2F_POLY_SCALED[0] * r + EXP2F_POLY_SCALED[1];
    let r2 = r * r;
    let mut y = EXP2F_POLY_SCALED[2] * r + 1.0;
    y = z * r2 + y;
    y = y * s;
    return y as f32;
}

/// Computes the base-2 exponential `2^x` (`f32`).
pub(package) const fn exp2f_impl(x: f32) f32 {
    let xd = x as f64;
    let abstop = top12f(x) & 0x7ff;
    if abstop >= top12f(128.0f32) {
        if bitsf(x) == bitsf(-INFF) {
            return 0.0f32;
        }
        if abstop >= top12f(INFF) {
            return x + x;
        }
        if x > 0.0f32 {
            return oflowf(0);
        }
        if x <= -150.0f32 {
            return uflowf(0);
        }
    }
    let mut kd = xd + EXP2F_SHIFT_SCALED;
    let ki = bits(kd);
    kd -= EXP2F_SHIFT_SCALED;
    let r = xd - kd;
    let mut t = EXP2F_TAB[(ki % 32) as usize];
    t = t.wrapping_add(ki << 52 - 5);
    let s = dbl(t);
    let z = EXP2F_POLY[0] * r + EXP2F_POLY[1];
    let r2 = r * r;
    let mut y = EXP2F_POLY[2] * r + 1.0;
    y = z * r2 + y;
    y = y * s;
    return y as f32;
}

const LOGF_TAB: [f64; 32] = [
    0x1.661ec79f8f3bep+0,
    -0x1.57bf7808caadep-2,
    0x1.571ed4aaf883dp+0,
    -0x1.2bef0a7c06ddbp-2,
    0x1.49539f0f010b0p+0,
    -0x1.01eae7f513a67p-2,
    0x1.3c995b0b80385p+0,
    -0x1.b31d8a68224e9p-3,
    0x1.30d190c8864a5p+0,
    -0x1.6574f0ac07758p-3,
    0x1.25e227b0b8ea0p+0,
    -0x1.1aa2bc79c8100p-3,
    0x1.1bb4a4a1a343fp+0,
    -0x1.a4e76ce8c0e5ep-4,
    0x1.12358f08ae5bap+0,
    -0x1.1973c5a611cccp-4,
    0x1.0953f419900a7p+0,
    -0x1.252f438e10c1ep-5,
    0x1.0000000000000p+0,
    0.0,
    0x1.e608cfd9a47acp-1,
    0x1.aa5aa5df25984p-5,
    0x1.ca4b31f026aa0p-1,
    0x1.c5e53aa362eb4p-4,
    0x1.b2036576afce6p-1,
    0x1.526e57720db08p-3,
    0x1.9c2d163a1aa2dp-1,
    0x1.bc2860d224770p-3,
    0x1.886e6037841edp-1,
    0x1.1058bc8a07ee1p-2,
    0x1.767dcf5534862p-1,
    0x1.4043057b6ee09p-2,
];
const LOGF_LN2: f64 = 0x1.62e42fefa39efp-1;
const LOGF_POLY: [f64; 3] = [-0x1.00ea348b88334p-2, 0x1.5575b0be00b6ap-2, -0x1.ffffef20a4123p-2];

/// Computes the natural logarithm `ln(x)` (`f32`).
pub(package) const fn logf_impl(x: f32) f32 {
    let mut ix = bitsf(x);
    if ix.wrapping_sub(0x00800000) >= 0x7f800000 - 0x00800000 {
        if ix << 1 == 0 {
            return divzerof(1);
        }
        if ix == 0x7f800000 {
            return x;
        }
        if (ix & 0x80000000) != 0 || ix << 1 >= 0xff000000 {
            return invalidf(x);
        }
        ix = bitsf(x * 0x1p23f32);
        ix = ix.wrapping_sub(23 << 23);
    }
    let tmp = ix.wrapping_sub(0x3f330000);
    let i = ((tmp >> 23 - 4) % 16) as usize;
    let k = tmp as i32 >> 23;
    let iz = ix.wrapping_sub(tmp & 0x1ff << 23);
    let invc = LOGF_TAB[2 * i];
    let logc = LOGF_TAB[2 * i + 1];
    let z = flt(iz) as f64;
    let r = z * invc - 1.0;
    let y0 = logc + k as f64 * LOGF_LN2;
    let r2 = r * r;
    let mut y = LOGF_POLY[1] * r + LOGF_POLY[2];
    y = LOGF_POLY[0] * r2 + y;
    y = y * r2 + (y0 + r);
    return y as f32;
}

const LOG2F_TAB: [f64; 32] = [
    0x1.661ec79f8f3bep+0,
    -0x1.efec65b963019p-2,
    0x1.571ed4aaf883dp+0,
    -0x1.b0b6832d4fca4p-2,
    0x1.49539f0f010b0p+0,
    -0x1.7418b0a1fb77bp-2,
    0x1.3c995b0b80385p+0,
    -0x1.39de91a6dcf7bp-2,
    0x1.30d190c8864a5p+0,
    -0x1.01d9bf3f2b631p-2,
    0x1.25e227b0b8ea0p+0,
    -0x1.97c1d1b3b7af0p-3,
    0x1.1bb4a4a1a343fp+0,
    -0x1.2f9e393af3c9fp-3,
    0x1.12358f08ae5bap+0,
    -0x1.960cbbf788d5cp-4,
    0x1.0953f419900a7p+0,
    -0x1.a6f9db6475fcep-5,
    0x1.0000000000000p+0,
    0.0,
    0x1.e608cfd9a47acp-1,
    0x1.338ca9f24f53dp-4,
    0x1.ca4b31f026aa0p-1,
    0x1.476a9543891bap-3,
    0x1.b2036576afce6p-1,
    0x1.e840b4ac4e4d2p-3,
    0x1.9c2d163a1aa2dp-1,
    0x1.40645f0c6651cp-2,
    0x1.886e6037841edp-1,
    0x1.88e9c2c1b9ff8p-2,
    0x1.767dcf5534862p-1,
    0x1.ce0a44eb17bccp-2,
];
const LOG2F_POLY: [f64; 4] = [-0x1.712b6f70a7e4dp-2, 0x1.ecabf496832e0p-2, -0x1.715479ffae3dep-1, 0x1.715475f35c8b8p+0];

/// Computes the base-2 logarithm `log2_impl(x)` (`f32`).
pub(package) const fn log2f_impl(x: f32) f32 {
    let mut ix = bitsf(x);
    if ix.wrapping_sub(0x00800000) >= 0x7f800000 - 0x00800000 {
        if ix << 1 == 0 {
            return divzerof(1);
        }
        if ix == 0x7f800000 {
            return x;
        }
        if (ix & 0x80000000) != 0 || ix << 1 >= 0xff000000 {
            return invalidf(x);
        }
        ix = bitsf(x * 0x1p23f32);
        ix = ix.wrapping_sub(23 << 23);
    }
    let tmp = ix.wrapping_sub(0x3f330000);
    let i = ((tmp >> 23 - 4) % 16) as usize;
    let top = tmp & 0xff800000;
    let iz = ix.wrapping_sub(top);
    let k = tmp as i32 >> 23;
    let invc = LOG2F_TAB[2 * i];
    let logc = LOG2F_TAB[2 * i + 1];
    let z = flt(iz) as f64;
    let r = z * invc - 1.0;
    let y0 = logc + k as f64;
    let r2 = r * r;
    let mut y = LOG2F_POLY[1] * r + LOG2F_POLY[2];
    y = LOG2F_POLY[0] * r2 + y;
    let p = LOG2F_POLY[3] * r + y0;
    y = y * r2 + p;
    return y as f32;
}

const POWF_POLY: [f64; 5] = [
    0x1.27616c9496e0bp-2,
    -0x1.71969a075c67ap-2,
    0x1.ec70a6ca7baddp-2,
    -0x1.7154748bef6c8p-1,
    0x1.71547652ab82bp+0,
];

const fn powf_log2(ix: u32) f64 {
    let tmp = ix.wrapping_sub(0x3f330000);
    let i = ((tmp >> 23 - 4) % 16) as usize;
    let top = tmp & 0xff800000;
    let iz = ix.wrapping_sub(top);
    let k = top as i32 >> 23;
    let invc = LOG2F_TAB[2 * i];
    let logc = LOG2F_TAB[2 * i + 1];
    let z = flt(iz) as f64;
    let r = z * invc - 1.0;
    let y0 = logc + k as f64;
    let r2 = r * r;
    let mut y = POWF_POLY[0] * r + POWF_POLY[1];
    let p = POWF_POLY[2] * r + POWF_POLY[3];
    let r4 = r2 * r2;
    let mut q = POWF_POLY[4] * r + y0;
    q = p * r2 + q;
    y = y * r4 + q;
    return y;
}

const SIGN_BIASF: u32 = 1 << 5 + 11;

const fn powf_exp2(xd: f64, sign_bias: u32) f32 {
    let mut kd = xd + EXP2F_SHIFT_SCALED;
    let ki = bits(kd);
    kd -= EXP2F_SHIFT_SCALED;
    let r = xd - kd;
    let mut t = EXP2F_TAB[(ki % 32) as usize];
    let ski = ki.wrapping_add(sign_bias);
    t = t.wrapping_add(ski << 52 - 5);
    let s = dbl(t);
    let z = EXP2F_POLY[0] * r + EXP2F_POLY[1];
    let r2 = r * r;
    let mut y = EXP2F_POLY[2] * r + 1.0;
    y = z * r2 + y;
    y = y * s;
    return y as f32;
}

const fn checkintf(iy: u32) i32 {
    let e = (iy >> 23 & 0xff) as i32;
    if e < 0x7f {
        return 0;
    }
    if e > 0x7f + 23 {
        return 2;
    }
    if (iy & (1u32 << (0x7f + 23 - e) as u32) - 1) != 0 {
        return 0;
    }
    if (iy & 1u32 << (0x7f + 23 - e) as u32) != 0 {
        return 1;
    }
    return 2;
}

const fn zeroinfnanf(ix: u32) bool {
    return (ix << 1).wrapping_sub(1) >= (0x7f800000u32 << 1) - 1;
}

/// Computes `x` raised to the power `y` (`f32`).
pub(package) const fn powf_impl(x: f32, y: f32) f32 {
    let mut sign_bias: u32 = 0;
    let mut ix = bitsf(x);
    let iy = bitsf(y);
    if ix.wrapping_sub(0x00800000) >= 0x7f800000 - 0x00800000 || zeroinfnanf(iy) {
        if zeroinfnanf(iy) {
            if iy << 1 == 0 {
                return 1.0f32;
            }
            if ix == 0x3f800000 {
                return 1.0f32;
            }
            if ix << 1 > 0x7f800000u32 << 1 || iy << 1 > 0x7f800000u32 << 1 {
                return x + y;
            }
            if ix << 1 == 0x3f800000u32 << 1 {
                return 1.0f32;
            }
            if ix << 1 < 0x3f800000u32 << 1 == ((iy & 0x80000000) == 0) {
                return 0.0f32;
            }
            return y * y;
        }
        if zeroinfnanf(ix) {
            let mut x2 = x * x;
            if (ix & 0x80000000) != 0 && checkintf(iy) == 1 {
                x2 = -x2;
            }
            return if (iy & 0x80000000) != 0 {
                1.0f32 / x2
            } else {
                x2
            };
        }
        if (ix & 0x80000000) != 0 {
            let yint = checkintf(iy);
            if yint == 0 {
                return invalidf(x);
            }
            if yint == 1 {
                sign_bias = SIGN_BIASF;
            }
            ix &= 0x7fffffff;
        }
        if ix < 0x00800000 {
            ix = bitsf(x * 0x1p23f32);
            ix &= 0x7fffffff;
            ix = ix.wrapping_sub(23 << 23);
        }
    }
    let logx = powf_log2(ix);
    let ylogx = y as f64 * logx;
    if (bits(ylogx) >> 47 & 0xffff) >= bits(126.0) >> 47 {
        if ylogx > 0x1.fffffffd1d571p+6 {
            return oflowf(sign_bias);
        }
        if ylogx <= -150.0 {
            return uflowf(sign_bias);
        }
    }
    return powf_exp2(ylogx, sign_bias);
}
