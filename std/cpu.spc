// Target CPU feature flags (`Feature`), x86-64 microarchitecture levels (`Level`), and bitsets (`CpuFeatures`).
// Features select emitted instructions only; pair with `std::cpu::detect` for runtime detection.
// Variant discriminants match the compiler's internal feature table row order.

/// Single target CPU instruction-set feature; discriminants match the compiler feature table.
pub enum Feature {
    Simd128, /// WebAssembly 128-bit SIMD (`simd128`)
    RelaxedSimd, /// WebAssembly relaxed SIMD (`relaxed-simd`; implies `simd128`)
    Sse2, /// x86_64 SSE2 (`sse2`; x86_64 baseline)
    Neon, /// aarch64 Advanced SIMD (`neon`; aarch64 baseline)
    Fp16, /// aarch64 half-precision float (`fp16`)
    Dotprod, /// aarch64 8-bit dot product `sdot`/`udot` (`dotprod`)
    Rdm, /// aarch64 rounding doubling multiply-accumulate (`rdm`)
    I8mm, /// aarch64 8-bit matrix multiply (`i8mm`)
    Bf16, /// aarch64 brain floating point (`bf16`)
    Aes, /// aarch64 AES instructions (`aes`)
    Sha2, /// aarch64 SHA-256 instructions (`sha2`)
    Sha3, /// aarch64 SHA-3 instructions (`sha3`)
    Crc, /// aarch64 CRC-32 instructions (`crc`)
    Lse, /// aarch64 Armv8.1 atomics (`lse`)
    Sve, /// aarch64 Scalable Vector Extension (`sve`; implies `fp16`)
    Sve2, /// aarch64 SVE2 (`sve2`; implies `sve`)
    Sse3, /// x86_64 SSE3 (`sse3`)
    Ssse3, /// x86_64 SSSE3 (`ssse3`)
    Sse41, /// x86_64 SSE4.1 (`sse4.1`)
    Sse42, /// x86_64 SSE4.2 (`sse4.2`)
    Popcnt, /// x86_64 POPCNT (`popcnt`)
    Cx16, /// x86_64 16-byte compare-exchange `cmpxchg16b` (`cx16`)
    LahfSahf, /// x86_64 LAHF/SAHF in 64-bit mode (`lahf-sahf`)
    Avx, /// x86_64 AVX (`avx`)
    Avx2, /// x86_64 AVX2 (`avx2`)
    Fma, /// x86_64 FMA3 (`fma`)
    Bmi1, /// x86_64 BMI1 (`bmi1`)
    Bmi2, /// x86_64 BMI2 (`bmi2`)
    F16c, /// x86_64 half-precision conversion F16C (`f16c`)
    Lzcnt, /// x86_64 LZCNT (`lzcnt`)
    Movbe, /// x86_64 MOVBE (`movbe`)
    Avx512f, /// x86_64 AVX-512 Foundation (`avx512f`)
    Avx512bw, /// x86_64 AVX-512 byte and word (`avx512bw`)
    Avx512cd, /// x86_64 AVX-512 conflict detection (`avx512cd`)
    Avx512dq, /// x86_64 AVX-512 doubleword and quadword (`avx512dq`)
    Avx512vl, /// x86_64 AVX-512 128/256-bit vector length (`avx512vl`)
    Avx512vbmi, /// x86_64 AVX-512 byte permutes (`avx512vbmi`)
    Avx512vbmi2, /// x86_64 AVX-512 byte/word compress and shift (`avx512vbmi2`)
    Avx512bitalg, /// x86_64 AVX-512 bit algorithms (`avx512bitalg`)
    Avx512vpopcntdq, /// x86_64 AVX-512 32/64-bit popcount (`avx512vpopcntdq`)
    Avx512vnni, /// x86_64 AVX-512 vector neural network (`avx512vnni`)
    Avx512fp16, /// x86_64 AVX-512 half precision (`avx512fp16`)
    Gfni, /// x86_64 Galois field instructions (`gfni`)
    Vaes, /// x86_64 256/512-bit AES (`vaes`)
    Vpclmulqdq, /// x86_64 256/512-bit carry-less multiply (`vpclmulqdq`)
    Aesni, /// x86_64 AES-NI (`aes`)
    Pclmulqdq, /// x86_64 carry-less multiply (`pclmulqdq`)
    Avx101, /// x86_64 AVX10.1 (`avx10.1`)
    Avx102, /// x86_64 AVX10.2 (`avx10.2`)
    Sme, /// aarch64 Scalable Matrix Extension (`sme`)
    Sme2, /// aarch64 SME2 (`sme2`; implies `sme`)
    SmeF64f64, /// aarch64 SME `f64` outer products (`sme-f64f64`; implies `sme`)
    Rcpc, /// aarch64 acquire load `ldapr` (`rcpc`)
    Cssc, /// aarch64 Common Short Sequence Compression (`cssc`)
    Sha, /// x86_64 SHA-NI (`sha`)
    Sha512, /// aarch64 SHA-512 (`sha512`; implies `sha2`)
    Pmull, /// aarch64 64-bit carry-less multiply `pmull` (`pmull`; implies `aes`)
    Sha512ni, /// x86_64 AVX-512/AVX2 SHA-512 (`sha512`; implies `avx2`)
    AmxTile, /// x86_64 AMX tile configuration, loads, and stores (`amx-tile`)
    AmxInt8, /// x86_64 AMX 8-bit integer dot products (`amx-int8`; implies `amx-tile`)
    Avx512ifma, /// x86_64 AVX-512 integer fused multiply-add (`avx512ifma`)
    Atomics, /// WebAssembly threads and atomics (`atomics`)
}

/// Features of x86-64 psABI level `x86-64-v2` beyond the baseline.
pub const X86_64_V2: [Feature; 7] = [
    Feature::Sse3,
    Feature::Ssse3,
    Feature::Sse41,
    Feature::Sse42,
    Feature::Popcnt,
    Feature::Cx16,
    Feature::LahfSahf,
];
/// Features of x86-64 psABI level `x86-64-v3` (`x86-64-v2` plus AVX2, FMA, BMI1/2, F16C, LZCNT, MOVBE).
pub const X86_64_V3: [Feature; 15] = [
    Feature::Sse3,
    Feature::Ssse3,
    Feature::Sse41,
    Feature::Sse42,
    Feature::Popcnt,
    Feature::Cx16,
    Feature::LahfSahf,
    Feature::Avx,
    Feature::Avx2,
    Feature::Fma,
    Feature::Bmi1,
    Feature::Bmi2,
    Feature::F16c,
    Feature::Lzcnt,
    Feature::Movbe,
];
/// Features of x86-64 psABI level `x86-64-v4` (`x86-64-v3` plus AVX-512 F/BW/CD/DQ/VL).
pub const X86_64_V4: [Feature; 20] = [
    Feature::Sse3,
    Feature::Ssse3,
    Feature::Sse41,
    Feature::Sse42,
    Feature::Popcnt,
    Feature::Cx16,
    Feature::LahfSahf,
    Feature::Avx,
    Feature::Avx2,
    Feature::Fma,
    Feature::Bmi1,
    Feature::Bmi2,
    Feature::F16c,
    Feature::Lzcnt,
    Feature::Movbe,
    Feature::Avx512f,
    Feature::Avx512bw,
    Feature::Avx512cd,
    Feature::Avx512dq,
    Feature::Avx512vl,
];

/// Features of `x86-64-v2+`: [`X86_64_V2`] with AES-NI and PCLMULQDQ.
pub const X86_64_V2_PLUS: [Feature; 9] = [
    Feature::Sse3,
    Feature::Ssse3,
    Feature::Sse41,
    Feature::Sse42,
    Feature::Popcnt,
    Feature::Cx16,
    Feature::LahfSahf,
    Feature::Aesni,
    Feature::Pclmulqdq,
];
/// Features of `x86-64-v3+`: [`X86_64_V3`] with AES-NI and PCLMULQDQ.
pub const X86_64_V3_PLUS: [Feature; 17] = [
    Feature::Sse3,
    Feature::Ssse3,
    Feature::Sse41,
    Feature::Sse42,
    Feature::Popcnt,
    Feature::Cx16,
    Feature::LahfSahf,
    Feature::Avx,
    Feature::Avx2,
    Feature::Fma,
    Feature::Bmi1,
    Feature::Bmi2,
    Feature::F16c,
    Feature::Lzcnt,
    Feature::Movbe,
    Feature::Aesni,
    Feature::Pclmulqdq,
];
/// Features of `x86-64-v4+`: [`X86_64_V4`] with Ice Lake / Zen 4 AVX-512 extensions, AES-NI, and PCLMULQDQ.
pub const X86_64_V4_PLUS: [Feature; 31] = [
    Feature::Sse3,
    Feature::Ssse3,
    Feature::Sse41,
    Feature::Sse42,
    Feature::Popcnt,
    Feature::Cx16,
    Feature::LahfSahf,
    Feature::Avx,
    Feature::Avx2,
    Feature::Fma,
    Feature::Bmi1,
    Feature::Bmi2,
    Feature::F16c,
    Feature::Lzcnt,
    Feature::Movbe,
    Feature::Avx512f,
    Feature::Avx512bw,
    Feature::Avx512cd,
    Feature::Avx512dq,
    Feature::Avx512vl,
    Feature::Avx512vbmi,
    Feature::Avx512vbmi2,
    Feature::Avx512bitalg,
    Feature::Avx512vpopcntdq,
    Feature::Avx512vnni,
    Feature::Gfni,
    Feature::Vaes,
    Feature::Vpclmulqdq,
    Feature::Aesni,
    Feature::Pclmulqdq,
    Feature::Avx512ifma,
];

/// Named x86-64 microarchitecture feature level.
pub enum Level {
    V2, /// `x86-64-v2`
    V3, /// `x86-64-v3`
    V4, /// `x86-64-v4`
    V2Plus, /// `x86-64-v2+`
    V3Plus, /// `x86-64-v3+`
    V4Plus, /// `x86-64-v4+`
}

extend Level {
    /// Return the static slice of [`Feature`]s belonging to this level beyond the baseline.
    pub const fn features(self: Level) []'static Feature {
        return switch self {
            V2 => X86_64_V2,
            V3 => X86_64_V3,
            V4 => X86_64_V4,
            V2Plus => X86_64_V2_PLUS,
            V3Plus => X86_64_V3_PLUS,
            V4Plus => X86_64_V4_PLUS,
        };
    }
}

/// Bitset of up to 128 [`Feature`]s indexed by discriminant.
pub struct CpuFeatures {
    pub bits: [u64; 2], /// bit `f as u64` indicates presence of feature `f`
}

extend CpuFeatures {
    /// Return true if feature `f` is enabled in `self`.
    pub const fn has(self: &Self, f: Feature) bool
        panics if false
    {
        let i = f as u64;
        return i < 128 && (self.bits[(i / 64) as usize] >> i % 64 & 1) != 0;
    }

    /// Return true if every feature in `o` is also enabled in `self`.
    pub const fn contains(self: &Self, o: CpuFeatures) bool {
        return (o.bits[0] & ~self.bits[0]) == 0 && (o.bits[1] & ~self.bits[1]) == 0;
    }
}
