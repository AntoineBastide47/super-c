// The CPU feature table: one row per feature the compiler knows, the source of truth for
// `std::cpu::Feature` (same order: a variant's discriminant is its row, which is its bit in a
// `CpuFeatureSet`). A feature selects instructions only: no language result depends on it.

import ast::ast as ast;
import driver_shim as shim;
import std::cpu::detect as detect;
import target::table as tgt;
import utils::persist as *;

/// A set of features: bit `i` is row `i` of `CPU_FEATURES`. 128 features at most.
pub(package) struct CpuFeatureSet {
    pub(package) w: [u64; 2],
}

extend CpuFeatureSet as PlainPersist {}

/// One feature: the spelling of `--target-feature` and `target-features`, the `cpu::Feature`
/// variant, its instruction set (a `target::table::ISAS` index), the features it implies (direct;
/// `implied` closes them), the C compiler flag that enables it (on aarch64 the `-march`/`-mcpu`
/// extension, `push_c_flags`), and for aarch64 its architecture level (`L_*`). Which builds have it by default is the target table's.
pub(package) struct CpuFeature {
    pub(package) name: str<'static>,
    pub(package) variant: str<'static>,
    pub(package) arch: i32,
    pub(package) implies: CpuFeatureSet,
    pub(package) c_flag: str<'static>,
    pub(package) level: u8,
}

pub(package) const FEATURE_COUNT: usize = 61;
pub(package) const F_SIMD128: usize = 0;
pub(package) const F_RELAXED_SIMD: usize = 1;
pub(package) const F_SSE2: usize = 2;
pub(package) const F_NEON: usize = 3;
pub(package) const F_DOTPROD: usize = 5;
pub(package) const F_SVE: usize = 14;
pub(package) const F_SVE2: usize = 15;
pub(package) const F_AVX: usize = 23;
pub(package) const F_AVX2: usize = 24;
pub(package) const F_AVX512F: usize = 31;

/// The native SIMD register width in bits for features `fs` and preferred width `width` (`--simd-width`):
/// 512 on AVX-512 when `width >= 512`, 256 on AVX2 (and default AVX-512), 128 otherwise.
pub(package) const fn native_bits(fs: CpuFeatureSet, width: u32) u32 {
    if has(fs, F_AVX512F) && width >= 512 {
        return 512;
    }
    if has(fs, F_AVX2) || has(fs, F_AVX512F) {
        return 256;
    }
    return 128;
}

/// Element size in bytes of a `SimdElement` builtin type (`ptr_bytes` is 4 or 8).
pub(package) const fn simd_elem_bytes(bt: ast::BuiltinType, ptr_bytes: u32) u32 {
    return switch bt {
        ast::BuiltinType::BT_I8 | ast::BuiltinType::BT_U8 => 1,
        ast::BuiltinType::BT_I16 | ast::BuiltinType::BT_U16 => 2,
        ast::BuiltinType::BT_I32 | ast::BuiltinType::BT_U32 | ast::BuiltinType::BT_F32 => 4,
        ast::BuiltinType::BT_I64 | ast::BuiltinType::BT_U64 | ast::BuiltinType::BT_F64 => 8,
        ast::BuiltinType::BT_ISIZE | ast::BuiltinType::BT_USIZE => ptr_bytes,
        _ => 4,
    };
}

/// The native lane count for an element of `elem_bytes` bytes (`1, 2, 4, 8`) under `fs` and `width`:
/// `native_bits(fs, width) / (8 * elem_bytes)`, clamped to `[2, 64]`.
pub(package) const fn native_lanes(fs: CpuFeatureSet, width: u32, elem_bytes: u32) u32 {
    if elem_bytes == 0 {
        return 2;
    }
    let n = native_bits(fs, width) / (8 * elem_bytes);
    if n < 2 {
        return 2;
    }
    if n > 64 {
        return 64;
    }
    return n;
}

const NONE: CpuFeatureSet = CpuFeatureSet { w: [0, 0] };
const NEON: CpuFeatureSet = CpuFeatureSet { w: [8, 0] };
// `level`: part of Armv8.1-A (`-march=armv8.1-a` has it: `rdm`, `crc`, `lse`); needs Armv8.1-A (Clang
// guards `rdm`'s intrinsics with it); needs Armv8.2-A (binutils takes `dotprod`, `i8mm`, `sha3` only
// there, and only Armv8.2 cores have `fp16`, `dotprod`, `i8mm`, `bf16`, `sha3`, `sve`). A flag at a
// level enables the Armv8.1-A features, so each feature that needs one implies `rdm`, which implies
// `crc` and `lse`.
const L_IN81: u8 = 1;
const L_NEED81: u8 = 2;
const L_NEED82: u8 = 4;
const V81: CpuFeatureSet = CpuFeatureSet { w: [8 | 1 << 12 | 1 << 13, 0] };
const V82: CpuFeatureSet = CpuFeatureSet { w: [8 | 1 << 6, 0] };
// The x86-64 psABI levels beyond the baseline (`x86-64`, SSE2): `x86-64-v2` adds rows 16 to 22,
// `x86-64-v3` rows 23 to 30, `x86-64-v4` rows 31 to 35 (AVX-512 F, BW, CD, DQ, VL). The `+` levels add
// the extensions real processors ship with: `v2+`/`v3+` add AES-NI and PCLMULQDQ (rows 45, 46); `v4+`
// adds Ice Lake / Zen 4 AVX-512 extensions (rows 36 to 40, 42 to 46, and 60: VBMI, VBMI2, BITALG,
// VPOPCNTDQ, VNNI, GFNI, VAES, VPCLMULQDQ, AES, PCLMULQDQ, IFMA).
const X2: u64 = 0x7F << 16;
const X3: u64 = X2 | 0xFF << 23;
const X4: u64 = X3 | 0x1F << 31;
const X2P: u64 = X2 | 1u64 << 45 | 1u64 << 46;
const X3P: u64 = X3 | 1u64 << 45 | 1u64 << 46;
const X4P: u64 = X4 | 0x1Fu64 << 36 | 0x1Fu64 << 42 | 1u64 << 60;
const X_LEVELS: [u64; 4] = [0, X2, X3, X4];
const fn x(m: u64) CpuFeatureSet {
    return CpuFeatureSet { w: [m, 0] };
}

/// Append-only, in step with `std::cpu::Feature`.
pub(package) const CPU_FEATURES: [CpuFeature; FEATURE_COUNT] = [
    CpuFeature { name: "simd128", variant: "Simd128", arch: 2, implies: NONE, c_flag: "-msimd128", level: 0 },
    CpuFeature {
        name: "relaxed-simd",
        variant: "RelaxedSimd",
        arch: 2,
        implies: CpuFeatureSet { w: [1, 0] },
        c_flag: "-mrelaxed-simd",
        level: 0,
    },
    CpuFeature { name: "sse2", variant: "Sse2", arch: 0, implies: NONE, c_flag: "", level: 0 },
    CpuFeature { name: "neon", variant: "Neon", arch: 1, implies: NONE, c_flag: "", level: 0 },
    CpuFeature { name: "fp16", variant: "Fp16", arch: 1, implies: V82, c_flag: "+fp16", level: L_NEED82 },
    CpuFeature { name: "dotprod", variant: "Dotprod", arch: 1, implies: V82, c_flag: "+dotprod", level: L_NEED82 },
    CpuFeature { name: "rdm", variant: "Rdm", arch: 1, implies: V81, c_flag: "+rdm", level: L_IN81 | L_NEED81 },
    CpuFeature { name: "i8mm", variant: "I8mm", arch: 1, implies: V82, c_flag: "+i8mm", level: L_NEED82 },
    CpuFeature { name: "bf16", variant: "Bf16", arch: 1, implies: V82, c_flag: "+bf16", level: L_NEED82 },
    CpuFeature { name: "aes", variant: "Aes", arch: 1, implies: NEON, c_flag: "+aes", level: 0 },
    CpuFeature { name: "sha2", variant: "Sha2", arch: 1, implies: NEON, c_flag: "+sha2", level: 0 },
    CpuFeature {
        name: "sha3",
        variant: "Sha3",
        arch: 1,
        implies: CpuFeatureSet { w: [8 | 1 << 6 | 1 << 10, 0] },
        c_flag: "+sha3",
        level: L_NEED82,
    },
    CpuFeature { name: "crc", variant: "Crc", arch: 1, implies: NONE, c_flag: "+crc", level: L_IN81 },
    CpuFeature { name: "lse", variant: "Lse", arch: 1, implies: NONE, c_flag: "+lse", level: L_IN81 },
    // GCC and Clang enable `fp16` with `sve`.
    CpuFeature {
        name: "sve",
        variant: "Sve",
        arch: 1,
        implies: CpuFeatureSet { w: [8 | 1 << 4 | 1 << 6, 0] },
        c_flag: "+sve",
        level: L_NEED82,
    },
    CpuFeature {
        name: "sve2",
        variant: "Sve2",
        arch: 1,
        implies: CpuFeatureSet { w: [1u64 << 14, 0] },
        c_flag: "+sve2",
        level: L_NEED82,
    },
    CpuFeature { name: "sse3", variant: "Sse3", arch: 0, implies: x(1 << 2), c_flag: "-msse3", level: 0 },
    CpuFeature { name: "ssse3", variant: "Ssse3", arch: 0, implies: x(1 << 16), c_flag: "-mssse3", level: 0 },
    CpuFeature { name: "sse4.1", variant: "Sse41", arch: 0, implies: x(1 << 17), c_flag: "-msse4.1", level: 0 },
    CpuFeature {
        name: "sse4.2",
        variant: "Sse42",
        arch: 0,
        implies: x(1 << 18 | 1 << 20), // GCC's `-msse4.2` enables `popcnt` too
        c_flag: "-msse4.2",
        level: 0,
    },
    CpuFeature { name: "popcnt", variant: "Popcnt", arch: 0, implies: NONE, c_flag: "-mpopcnt", level: 0 },
    CpuFeature { name: "cx16", variant: "Cx16", arch: 0, implies: NONE, c_flag: "-mcx16", level: 0 },
    CpuFeature { name: "lahf-sahf", variant: "LahfSahf", arch: 0, implies: NONE, c_flag: "-msahf", level: 0 },
    CpuFeature { name: "avx", variant: "Avx", arch: 0, implies: x(1 << 19), c_flag: "-mavx", level: 0 },
    CpuFeature { name: "avx2", variant: "Avx2", arch: 0, implies: x(1 << 23), c_flag: "-mavx2", level: 0 },
    CpuFeature { name: "fma", variant: "Fma", arch: 0, implies: x(1 << 23), c_flag: "-mfma", level: 0 },
    CpuFeature { name: "bmi1", variant: "Bmi1", arch: 0, implies: NONE, c_flag: "-mbmi", level: 0 },
    CpuFeature { name: "bmi2", variant: "Bmi2", arch: 0, implies: NONE, c_flag: "-mbmi2", level: 0 },
    CpuFeature { name: "f16c", variant: "F16c", arch: 0, implies: x(1 << 23), c_flag: "-mf16c", level: 0 },
    CpuFeature { name: "lzcnt", variant: "Lzcnt", arch: 0, implies: NONE, c_flag: "-mlzcnt", level: 0 },
    CpuFeature { name: "movbe", variant: "Movbe", arch: 0, implies: NONE, c_flag: "-mmovbe", level: 0 },
    CpuFeature {
        name: "avx512f",
        variant: "Avx512f",
        arch: 0,
        implies: x(1 << 24 | 1 << 25 | 1 << 28),
        c_flag: "-mavx512f",
        level: 0,
    },
    CpuFeature {
        name: "avx512bw",
        variant: "Avx512bw",
        arch: 0,
        implies: x(1u64 << 31),
        c_flag: "-mavx512bw",
        level: 0,
    },
    CpuFeature {
        name: "avx512cd",
        variant: "Avx512cd",
        arch: 0,
        implies: x(1u64 << 31),
        c_flag: "-mavx512cd",
        level: 0,
    },
    CpuFeature {
        name: "avx512dq",
        variant: "Avx512dq",
        arch: 0,
        implies: x(1u64 << 31),
        c_flag: "-mavx512dq",
        level: 0,
    },
    CpuFeature {
        name: "avx512vl",
        variant: "Avx512vl",
        arch: 0,
        implies: x(1u64 << 31),
        c_flag: "-mavx512vl",
        level: 0,
    },
    CpuFeature {
        name: "avx512vbmi",
        variant: "Avx512vbmi",
        arch: 0,
        implies: x(1u64 << 32),
        c_flag: "-mavx512vbmi",
        level: 0,
    },
    CpuFeature {
        name: "avx512vbmi2",
        variant: "Avx512vbmi2",
        arch: 0,
        implies: x(1u64 << 32),
        c_flag: "-mavx512vbmi2",
        level: 0,
    },
    CpuFeature {
        name: "avx512bitalg",
        variant: "Avx512bitalg",
        arch: 0,
        implies: x(1u64 << 32),
        c_flag: "-mavx512bitalg",
        level: 0,
    },
    CpuFeature {
        name: "avx512vpopcntdq",
        variant: "Avx512vpopcntdq",
        arch: 0,
        implies: x(1u64 << 31),
        c_flag: "-mavx512vpopcntdq",
        level: 0,
    },
    CpuFeature {
        name: "avx512vnni",
        variant: "Avx512vnni",
        arch: 0,
        implies: x(1u64 << 31),
        c_flag: "-mavx512vnni",
        level: 0,
    },
    CpuFeature {
        name: "avx512fp16",
        variant: "Avx512fp16",
        arch: 0,
        implies: x(1u64 << 32),
        c_flag: "-mavx512fp16",
        level: 0,
    },
    CpuFeature { name: "gfni", variant: "Gfni", arch: 0, implies: x(1 << 2), c_flag: "-mgfni", level: 0 },
    CpuFeature {
        name: "vaes",
        variant: "Vaes",
        arch: 0,
        implies: x(1u64 << 24 | 1u64 << 45),
        c_flag: "-mvaes",
        level: 0,
    },
    CpuFeature {
        name: "vpclmulqdq",
        variant: "Vpclmulqdq",
        arch: 0,
        implies: x(1u64 << 23 | 1u64 << 46),
        c_flag: "-mvpclmulqdq",
        level: 0,
    },
    CpuFeature { name: "aes", variant: "Aesni", arch: 0, implies: x(1 << 2), c_flag: "-maes", level: 0 },
    CpuFeature { name: "pclmulqdq", variant: "Pclmulqdq", arch: 0, implies: x(1 << 2), c_flag: "-mpclmul", level: 0 },
    // AVX10 has no 256-bit-only form: `avx10.1` is `x86-64-v4` with the AVX-512 extensions above.
    CpuFeature {
        name: "avx10.1",
        variant: "Avx101",
        arch: 0,
        implies: x(X4 | 0x3Fu64 << 36),
        c_flag: "-mavx10.1",
        level: 0,
    },
    CpuFeature { name: "avx10.2", variant: "Avx102", arch: 0, implies: x(1u64 << 47), c_flag: "-mavx10.2", level: 0 },
    // The Scalable Matrix Extension: the ZA tiles, outer products and streaming SVE mode. Code that
    // uses it enters streaming mode itself (a C kernel's `__arm_locally_streaming`); outside it, a core
    // may have no SVE at all (Apple M4 and M5).
    CpuFeature { name: "sme", variant: "Sme", arch: 1, implies: V82, c_flag: "+sme", level: L_NEED82 },
    CpuFeature {
        name: "sme2",
        variant: "Sme2",
        arch: 1,
        implies: CpuFeatureSet { w: [1u64 << 49, 0] },
        c_flag: "+sme2",
        level: L_NEED82,
    },
    CpuFeature {
        name: "sme-f64f64",
        variant: "SmeF64f64",
        arch: 1,
        implies: CpuFeatureSet { w: [1u64 << 49, 0] },
        c_flag: "+sme-f64f64",
        level: L_NEED82,
    },
    // FEAT_LRCPC: `ldapr`, the acquire load weaker than `ldar` (no order against an earlier release store).
    CpuFeature { name: "rcpc", variant: "Rcpc", arch: 1, implies: V82, c_flag: "+rcpc", level: L_NEED82 },
    // FEAT_CSSC (optional from Armv8.7-A, mandatory from Armv8.9-A): CTZ, CNT, ABS, SMIN, SMAX, UMIN and
    // UMAX of general registers.
    CpuFeature { name: "cssc", variant: "Cssc", arch: 1, implies: V82, c_flag: "+cssc", level: L_NEED82 },
    // The SHA extensions (SHA-NI): SHA-1 and SHA-256 rounds and message schedules.
    CpuFeature { name: "sha", variant: "Sha", arch: 0, implies: x(1 << 2), c_flag: "-msha", level: 0 },
    // FEAT_SHA512 (implies FEAT_SHA256); GCC's and Clang's `+sha3` enables it with FEAT_SHA3.
    CpuFeature {
        name: "sha512",
        variant: "Sha512",
        arch: 1,
        implies: CpuFeatureSet { w: [8 | 1 << 10, 0] },
        c_flag: "+sha3",
        level: L_NEED82,
    },
    // FEAT_PMULL: the 64-bit carry-less product into 128 bits (implies FEAT_AES; `+aes` enables both).
    CpuFeature {
        name: "pmull",
        variant: "Pmull",
        arch: 1,
        implies: CpuFeatureSet { w: [8 | 1 << 9, 0] },
        c_flag: "+aes",
        level: 0,
    },
    // The SHA512 extension (VSHA512RNDS2, VSHA512MSG1, VSHA512MSG2: VEX.256): SHA-512 rounds and message
    // schedules; GCC's and Clang's `-msha512` implies AVX2.
    CpuFeature { name: "sha512", variant: "Sha512ni", arch: 0, implies: x(1 << 24), c_flag: "-msha512", level: 0 },
    // AMX-TILE: the eight tile registers, their configuration, loads and stores (XCR0's tile state; on
    // Linux a process asks for it, `arch_prctl(ARCH_REQ_XCOMP_PERM)`).
    CpuFeature { name: "amx-tile", variant: "AmxTile", arch: 0, implies: NONE, c_flag: "-mamx-tile", level: 0 },
    // AMX-INT8: the byte dot products of tiles into 32-bit sums (`tdpbssd`, `tdpbusd` ..).
    CpuFeature { name: "amx-int8", variant: "AmxInt8", arch: 0, implies: x(1 << 58), c_flag: "-mamx-int8", level: 0 },
    // AVX-512 Integer Fused Multiply-Add (`vpmadd52luq`, `vpmadd52huq`).
    CpuFeature {
        name: "avx512ifma",
        variant: "Avx512ifma",
        arch: 0,
        implies: x(1u64 << 31),
        c_flag: "-mavx512ifma",
        level: 0,
    },
];

// Each row's implied set closed under `implies`, the row itself included (Warshall): after step `k`,
// every row that reaches row `k` holds row `k`, so the last step leaves every row closed. The bit test
// and the join are spelled inline: every compile-time evaluation of `IMPLIED` would interpret each call.
const fn closure() [CpuFeatureSet; FEATURE_COUNT] {
    let t: []CpuFeature = CPU_FEATURES;
    let mut c: [CpuFeatureSet; FEATURE_COUNT] = [NONE; FEATURE_COUNT];
    for i in 0..FEATURE_COUNT {
        c[i] = with(t[i].implies, i);
    }
    for k in 0..FEATURE_COUNT {
        let kw = k / 64;
        let kb = (k % 64) as u64;
        for i in 0..FEATURE_COUNT {
            if (c[i].w[kw] >> kb & 1) != 0 {
                c[i].w[0] |= c[k].w[0];
                c[i].w[1] |= c[k].w[1];
            }
        }
    }
    return c;
}

const IMPLIED: [CpuFeatureSet; FEATURE_COUNT] = closure();

/// Row `i` of the table.
pub(package) const fn row(i: usize) CpuFeature {
    let t: []CpuFeature = CPU_FEATURES;
    return t[i];
}

pub(package) const fn has(s: CpuFeatureSet, i: usize) bool {
    return (s.w[i / 64] >> (i % 64) as u64 & 1) != 0;
}

pub(package) const fn with(s: CpuFeatureSet, i: usize) CpuFeatureSet {
    let mut r = s;
    r.w[i / 64] |= 1u64 << (i % 64) as u64;
    return r;
}

pub(package) const fn join(a: CpuFeatureSet, b: CpuFeatureSet) CpuFeatureSet {
    return CpuFeatureSet { w: [a.w[0] | b.w[0], a.w[1] | b.w[1]] };
}

/// Whether `a` holds every feature of `b`.
pub(package) const fn contains(a: CpuFeatureSet, b: CpuFeatureSet) bool {
    return (b.w[0] & ~a.w[0]) == 0 && (b.w[1] & ~a.w[1]) == 0;
}

pub(package) const fn is_empty(s: CpuFeatureSet) bool {
    return (s.w[0] | s.w[1]) == 0;
}

/// The number of features in `s`.
pub(package) const fn count(s: CpuFeatureSet) u32 {
    return (s.w[0].count_ones() + s.w[1].count_ones()) as u32;
}

/// `s` with every feature its members imply.
pub(package) const fn close(s: CpuFeatureSet) CpuFeatureSet {
    let mut r = s;
    for i in 0..FEATURE_COUNT {
        if has(s, i) {
            r = join(r, IMPLIED[i]);
        }
    }
    return r;
}

/// The row named `name`, of instruction set `arch` when one is (`aes` names one on x86_64 and one on
/// aarch64), or -1.
pub(package) const fn find(name: str, arch: i32) i32 {
    let t: []CpuFeature = CPU_FEATURES;
    let mut r: i32 = -1;
    for i in 0..FEATURE_COUNT {
        if t[i].name == name && (r < 0 || t[i].arch == arch) {
            r = i as i32;
        }
    }
    return r;
}

/// Add the features of CPU level `name` (`native`, or x86-64 levels `x86-64`, `x86-64-v2`, `x86-64-v2+`,
/// `x86-64-v3`, `x86-64-v3+`, `x86-64-v4`, `x86-64-v4+`; empty: none) to `s` (`--target-cpu`, `-march`,
/// `-mcpu`, the `target-cpu` key, or a level in a feature list). Another instruction set skips a level,
/// unless `strict` (the command line); another name is an error. On an error the diagnostic goes to `err`
/// and the result is false.
pub(package) fn level(name: str, arch: i32, strict: bool, s: &mut CpuFeatureSet, err: &mut String) bool {
    if name == "native" {
        let host = unsafe shim::sc_host_arch();
        if arch >= 0 && arch != host {
            if strict {
                err.format_into(
                    "target CPU 'native' requires the host instruction set ({}); the build is for {}",
                    isa_name(host),
                    isa_name(arch),
                );
                return false;
            }
            return true;
        }
        let det = detect::features();
        let mut never = NONE;
        if let Some(r) = tgt::target_of(unsafe shim::sc_host_platform(), host) {
            never = r.never;
        }
        let t: []CpuFeature = CPU_FEATURES;
        let mut nat = NONE;
        for i in 0..FEATURE_COUNT {
            if t[i].arch != host {
                continue;
            }
            let bit = det.bits[i >> 6] >> (i & 63) as u64 & 1;
            let forbid = never.w[i >> 6] >> (i & 63) as u64 & 1;
            if bit != 0 && forbid == 0 {
                nat.w[i >> 6] |= 1u64 << (i & 63) as u64;
            }
        }
        *s = join(*s, close(nat));
        return true;
    }
    let ns: []str<'static> = ["x86-64", "x86-64-v2", "x86-64-v2+", "x86-64-v3", "x86-64-v3+", "x86-64-v4", "x86-64-v4+"];
    let xl: []u64 = [0, X2, X2P, X3, X3P, X4, X4P];
    for i in 0..ns.len() {
        if ns[i] == name {
            if arch >= 0 && tgt::isa(arch).levels {
                *s = join(*s, x(xl[i]));
            } else if strict {
                err.format_into("target CPU '{}' is an x86_64 level; the build is for {}", name, isa_name(arch));
                return false;
            }
            return true;
        }
    }
    if name.len() == 0 {
        return true;
    }
    err.format_into(
        "unknown target CPU '{}'; valid values are: native, x86-64, x86-64-v2, x86-64-v2+, x86-64-v3, x86-64-v3+, x86-64-v4, x86-64-v4+",
        name,
    );
    return false;
}

/// Whether `spec` is a `--simd-dispatch` / `simd-dispatch` value: `off`, or x86-64 level names
/// separated by commas; else the diagnostic goes to `err`.
pub(package) fn dispatch_ok(spec: str, err: &mut String) bool {
    if spec == "off" {
        return true;
    }
    let mut at: usize = 0;
    while at <= spec.len() {
        let mut end = at;
        while end < spec.len() && spec[end] != b',' {
            end += 1;
        }
        let mut s = CpuFeatureSet { w: [0, 0] };
        let part = spec.slice(at, end);
        if end == at || part == "native" || !level(part, 0, true, &mut s, err) {
            if err.len() == 0 {
                if part == "native" {
                    err.push_str("'native' is not a fixed x86-64 dispatch level");
                } else {
                    err.push_str("an empty level");
                }
            }
            err.insert_str(0, "simd dispatch: ");
            err.push_str(" (or `off`)");
            return false;
        }
        at = end + 1;
    }
    return true;
}

// The name of instruction set `arch`, for a diagnostic.
const fn isa_name(arch: i32) str<'static> {
    if arch < 0 {
        return "this instruction set";
    }
    return tgt::isa(arch).name;
}

/// The row whose `cpu::Feature` variant is `name`, or -1.
pub(package) const fn find_variant(name: str) i32 {
    let t: []CpuFeature = CPU_FEATURES;
    for i in 0..FEATURE_COUNT {
        if t[i].variant == name {
            return i as i32;
        }
    }
    return -1;
}

/// The feature names of instruction set `arch`, comma-separated, for a diagnostic.
fn names_of(arch: i32) String {
    let t: []CpuFeature = CPU_FEATURES;
    let mut out = String::new();
    for i in 0..FEATURE_COUNT {
        if t[i].arch == arch {
            if out.len() != 0 {
                out.push_str(", ");
            }
            out.push_str(t[i].name);
        }
    }
    return out;
}

/// Apply the comma list `spec` to `s` in order: `+name` or `name` enables, `-name` disables, a level
/// name (`x86-64-v3`) enables the level's features, for
/// platform `target` and instruction set `arch` (`target::table` indexes, -1 unknown). An unknown
/// name, a feature no machine of the target has, the disabling of a baseline feature, or (when
/// `strict`) a feature of another instruction set puts the diagnostic in `err` and returns false; a
/// lenient list skips another instruction set's features.
pub(package) fn apply(spec: str, target: i32, arch: i32, strict: bool, s: &mut CpuFeatureSet, err: &mut String) bool {
    let t: []CpuFeature = CPU_FEATURES;
    let aname = isa_name(arch);
    let mut never = NONE;
    let mut base = NONE;
    if let Some(r) = tgt::target_of(target, arch) {
        never = r.never;
        base = r.features;
    }
    let mut a: usize = 0;
    for i in 0..spec.len() + 1 {
        if i < spec.len() && spec.byte_at(i) != b',' {
            continue;
        }
        let item = spec.slice(a, i).trim();
        a = i + 1;
        if item.len() == 0 {
            continue;
        }
        if item.starts_with("x86-64") {
            // A level: its features.
            if !level(item, arch, strict, s, err) {
                return false;
            }
            continue;
        }
        let off = item.byte_at(0) == b'-';
        let name = item.slice(ast::pick(off || item.byte_at(0) == b'+', 1usize, 0), item.len());
        let k = find(name, arch);
        if k >= 0 && t[k as usize].arch != arch && !strict {
            continue;
        }
        if k < 0 || t[k as usize].arch != arch {
            err.format_into("{} target feature '{}' for {}; ", ast::pick(k < 0, "unknown", "no"), name, aname);
            let names = names_of(arch);
            if names.len() == 0 {
                err.push_str("it has none");
            } else {
                err.format_into("the {} features are: {}", aname, names.as_str());
            }
            return false;
        }
        if !off && has(never, k as usize) {
            err.format_into("target feature '{}' exists on no {} machine", name, tgt::os(target).name);
            return false;
        }
        if off && has(base, k as usize) {
            err.format_into("target feature '{}' is part of every {} build", name, aname);
            if !tgt::baseline_everywhere(k as usize, arch) {
                err.format_into(" for {}", tgt::os(target).name);
            }
            return false;
        }
        if off {
            s.w[k as usize / 64] &= ~(1u64 << (k % 64) as u64);
        } else {
            *s = with(*s, k as usize);
        }
    }
    return true;
}

/// The C flags of the features of `s` for platform `target` and instruction set `arch`, in table order,
/// each after a space. An
/// x86_64 set names its level, never the C compiler's default (Ubuntu 26.04's GCC on the hosted runners
/// defaults to `x86-64-v3`): `-march=x86-64-vN` for the largest level it holds, else `-march=x86-64`,
/// then `-m<feature>` for each other feature, the platform baseline's included. The
/// aarch64 features beyond the target's baseline make one flag: the target's `-mcpu` when it has one
/// (macOS: a plain `-march` lowers the tuning) and each extra extension; elsewhere `-march=` the lowest architecture
/// every feature's `level` allows (`armv8.2-a`, `armv8.1-a` or `armv8-a`), then each enabled extension
/// that architecture lacks.
pub(package) fn push_c_flags(s: CpuFeatureSet, target: i32, arch: i32, out: &mut String) {
    let t: []CpuFeature = CPU_FEATURES;
    let mut b = NONE;
    let mut mcpu = "";
    if let Some(r) = tgt::target_of(target, arch) {
        b = r.features;
        mcpu = r.mcpu;
    }
    // x86_64: `-march=` the largest psABI level the set holds (the base level for a set with the
    // baseline), then the flag of each other feature.
    let xl: []u64 = X_LEVELS;
    let mut lv: usize = 3;
    while lv > 0 && (s.w[0] & xl[lv]) != xl[lv] {
        lv -= 1;
    }
    if lv > 0 {
        out.format_into(" -march=x86-64-v{}", lv + 1);
    } else if has(s, F_SSE2) {
        out.push_str(" -march=x86-64");
    }
    let mut extra = false;
    let mut need: u8 = 0;
    for i in 0..FEATURE_COUNT {
        if !has(s, i) || t[i].c_flag.len() == 0 || tgt::isa(t[i].arch).levels && has(x(xl[lv]), i) {
            continue;
        }
        if !tgt::isa(t[i].arch).ext_flags {
            if !flag_before(s, i) {
                out.push_byte(b' ');
                out.push_str(t[i].c_flag);
            }
            continue;
        }
        extra = extra || !has(b, i);
        need |= t[i].level;
    }
    if !extra {
        return;
    }
    let mac = mcpu.len() != 0;
    let v81 = !mac && (need & (L_NEED81 | L_NEED82)) != 0;
    if mac {
        out.format_into(" -mcpu={}", mcpu);
    }
    out.push_str(
        if mac {
            ""
        } else if (need & L_NEED82) != 0 {
            " -march=armv8.2-a"
        } else if v81 {
            " -march=armv8.1-a"
        } else {
            " -march=armv8-a"
        },
    );
    for i in 0..FEATURE_COUNT {
        let in_arch = mac && has(b, i) || v81 && (t[i].level & L_IN81) != 0;
        if has(s, i) && tgt::isa(t[i].arch).ext_flags && t[i].c_flag.len() != 0 && !in_arch && !flag_before(s, i) {
            out.push_str(t[i].c_flag);
        }
    }
}

// Whether a feature of `s` before row `i` has row `i`'s C flag (FEAT_PMULL and FEAT_AES share `+aes`): the
// flag is out once.
const fn flag_before(s: CpuFeatureSet, i: usize) bool {
    let t: []CpuFeature = CPU_FEATURES;
    for j in 0..i {
        if has(s, j) && t[j].arch == t[i].arch && t[j].c_flag == t[i].c_flag {
            return true;
        }
    }
    return false;
}

/// The C `target` attribute argument of a function whose effective features are `s` (closed) in a
/// build of features `build` for platform `target`, for each of `s`'s features the build lacks;
/// nothing when it lacks none. x86_64: `target("sse4.2,avx,avx2")`, the flags' names. aarch64:
/// clang adds `+dotprod`; GCC names the architecture level of the build flag for `s` too
/// (binutils assembles an extension only at its level; `SC_TGT_A64` of the runtime header chooses).
pub(package) fn push_target_attr(s: CpuFeatureSet, build: CpuFeatureSet, target: i32, out: &mut String) {
    let t: []CpuFeature = CPU_FEATURES;
    let mut a64 = false;
    let mut arch: i32 = -1;
    let mut names = String::new();
    for i in 0..FEATURE_COUNT {
        if !has(s, i) || has(build, i) || t[i].c_flag.len() == 0 || flag_before(s, i) {
            continue;
        }
        arch = t[i].arch;
        a64 = tgt::isa(arch).ext_flags;
        if !a64 && names.len() != 0 {
            names.push_byte(b',');
        }
        names.push_str(t[i].c_flag.slice(ast::pick(a64, 0usize, 2usize), t[i].c_flag.len()));
    }
    if names.len() == 0 {
        return;
    }
    if !a64 {
        out.format_into("target(\"{}\")", names.as_str());
        return;
    }
    let sa = CpuFeatureSet { w: [s.w[0] & arch_mask(arch), s.w[1]] };
    let mut g = String::new();
    let sme = find("sme", arch);
    if sme >= 0 && has(sa, sme as usize) {
        // GCC 13 has no SME: its form (`g13`) leaves the SME features out, as std's SME kernels are
        // assembly and the attribute only lets the C compiler use the features. `SC_TGT_A64_SME` adds
        // the SVE2 that GCC 15 requires beside SME.
        push_c_flags(sa, target, arch, &mut g);
        let mut rest = sa;
        for i in 0..FEATURE_COUNT {
            if has(IMPLIED[i], sme as usize) {
                rest.w[i / 64] &= ~(1u64 << (i % 64) as u64);
            }
        }
        let mut g13 = String::new();
        push_c_flags(rest, target, arch, &mut g13);
        out.format_into(
            "target(SC_TGT_A64_SME(\"{}\", \"{}\", \"{}\"))",
            names.as_str(),
            g.as_str().slice(3, g.len()),
            if g13.len() == 0 {
                "arch=armv8-a"
            } else {
                g13.as_str().slice(3, g13.len())
            },
        );
        return;
    }
    push_c_flags(sa, target, arch, &mut g);
    out.format_into("target(SC_TGT_A64(\"{}\", \"{}\"))", names.as_str(), g.as_str().slice(3, g.len()));
}

// The rows of instruction set `arch`, as a mask of the first word.
const fn arch_mask(arch: i32) u64 {
    let t: []CpuFeature = CPU_FEATURES;
    let mut m: u64 = 0;
    for i in 0..FEATURE_COUNT {
        if t[i].arch == arch {
            m |= 1u64 << i as u64;
        }
    }
    return m;
}

/// One row of a package's backend table: a `@simd_impl` function `module`/`node` and its key, `op |
/// T << 16 | R << 24 | N << 32` (`ir::OP_*`, the vector operand's lane builtin `T` and lanes `N`,
/// the result's lane or scalar builtin `R`, the index lanes' for a run-time index), with the
/// feature set it needs, closed under `implies`.
pub(package) struct SimdEntry {
    pub(package) key: u64,
    pub(package) fs: CpuFeatureSet,
    pub(package) module: u16,
    pub(package) node: u32,
}
