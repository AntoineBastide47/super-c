// x86-64 ISA-specific SIMD and crypto intrinsics over portable `Simd` types.
// Callers must enable each function's `@target_feature` statically or guard the call
// inside `unsafe` after a run-time `std::cpu::detect::has` check. Immediate operands
// are compile-time `const` parameters checked to fit in `[0, 255]`; none run at CTFE.
import std::cpu;
import immintrin as *;

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xi<T: SimdElement, const N: usize>(x: Simd<T, N>) __m128i {
    return unsafe _mm_loadu_si128(((&x) as *const Simd<T, N>) as *const __m128i_u);
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xiv<T: SimdElement, const N: usize>(r: __m128i) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm_storeu_si128(((&mut x) as *mut Simd<T, N>) as *mut __m128i_u, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn yi<T: SimdElement, const N: usize>(x: Simd<T, N>) __m256i {
    return unsafe _mm256_loadu_si256(((&x) as *const Simd<T, N>) as *const __m256i_u);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn yiv<T: SimdElement, const N: usize>(r: __m256i) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm256_storeu_si256(((&mut x) as *mut Simd<T, N>) as *mut __m256i_u, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zi<T: SimdElement, const N: usize>(x: Simd<T, N>) __m512i {
    return unsafe _mm512_loadu_si512(&x);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn ziv<T: SimdElement, const N: usize>(r: __m512i) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm512_storeu_si512(&mut x, r);
    return x;
}

/// Multiply unsigned bytes of `a` by signed bytes of `b` and sum adjacent pairs with `i16` saturation.
///
/// Note: requires `x86_64` with `ssse3`.
@arch(x86_64)
@target_feature([cpu::Feature::Ssse3])
pub fn maddubs(a: u8x16, b: i8x16) i16x8 {
    return xiv::<i16, 8>(_mm_maddubs_epi16(xi(a), xi(b)));
}

/// Multiply signed `i16` lanes and add adjacent pairs into 4 `i32` lanes.
///
/// Note: requires `x86_64` with `sse2`.
@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
pub fn madd(a: i16x8, b: i16x8) i32x4 {
    return xiv::<i32, 4>(_mm_madd_epi16(xi(a), xi(b)));
}

/// Compute sums of absolute differences of 8-byte halves of `a` and `b` into 2 `u64` lanes.
///
/// Note: requires `x86_64` with `sse2`.
@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
pub fn sad_u8(a: u8x16, b: u8x16) u64x2 {
    return xiv::<u64, 2>(_mm_sad_epu8(xi(a), xi(b)));
}

/// Perform carryless 64x64->128-bit polynomial multiplication selecting halves via `IMM` (bits 0 and 4).
///
/// Note: requires `x86_64` with `pclmulqdq` and `0 <= IMM < 256`.
@arch(x86_64)
@target_feature([cpu::Feature::Pclmulqdq])
pub fn clmul<const IMM: i32>(a: u64x2, b: u64x2) u64x2 {
    static_assert(IMM >= 0 && IMM < 256, "clmul: the selector fits in 8 bits");
    return xiv::<u64, 2>(unsafe _mm_clmulepi64_si128(xi(a), xi(b), IMM));
}

/// Perform one 128-bit AES encryption round (`ShiftRows`, `SubBytes`, `MixColumns`, `AddRoundKey`).
///
/// Note: requires `x86_64` with `aes`.
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesenc(state: u8x16, key: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_aesenc_si128(xi(state), xi(key)));
}

/// Perform the final 128-bit AES encryption round (`ShiftRows`, `SubBytes`, `AddRoundKey`).
///
/// Note: requires `x86_64` with `aes`.
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesenclast(state: u8x16, key: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_aesenclast_si128(xi(state), xi(key)));
}

/// Perform one 128-bit AES decryption round (`InvShiftRows`, `InvSubBytes`, `InvMixColumns`, `AddRoundKey`).
///
/// Note: requires `x86_64` with `aes`.
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesdec(state: u8x16, key: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_aesdec_si128(xi(state), xi(key)));
}

/// Perform the final 128-bit AES decryption round (`InvShiftRows`, `InvSubBytes`, `AddRoundKey`).
///
/// Note: requires `x86_64` with `aes`.
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesdeclast(state: u8x16, key: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_aesdeclast_si128(xi(state), xi(key)));
}

/// Perform one AES encryption round on two independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes])
pub fn aesenc_x2(state: u8x32, key: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_aesenc_epi128(yi(state), yi(key)));
}

/// Perform one AES encryption round on four independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes` and `avx512f`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes, cpu::Feature::Avx512f])
pub fn aesenc_x4(state: u8x64, key: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_aesenc_epi128(zi(state), zi(key)));
}

/// Perform the final AES encryption round on two independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes])
pub fn aesenclast_x2(state: u8x32, key: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_aesenclast_epi128(yi(state), yi(key)));
}

/// Perform the final AES encryption round on four independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes` and `avx512f`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes, cpu::Feature::Avx512f])
pub fn aesenclast_x4(state: u8x64, key: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_aesenclast_epi128(zi(state), zi(key)));
}

/// Perform one AES decryption round on two independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes])
pub fn aesdec_x2(state: u8x32, key: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_aesdec_epi128(yi(state), yi(key)));
}

/// Perform one AES decryption round on four independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes` and `avx512f`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes, cpu::Feature::Avx512f])
pub fn aesdec_x4(state: u8x64, key: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_aesdec_epi128(zi(state), zi(key)));
}

/// Perform the final AES decryption round on two independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes])
pub fn aesdeclast_x2(state: u8x32, key: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_aesdeclast_epi128(yi(state), yi(key)));
}

/// Perform the final AES decryption round on four independent 128-bit lanes in parallel.
///
/// Note: requires `x86_64` with `vaes` and `avx512f`.
@arch(x86_64)
@target_feature([cpu::Feature::Vaes, cpu::Feature::Avx512f])
pub fn aesdeclast_x4(state: u8x64, key: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_aesdeclast_epi128(zi(state), zi(key)));
}

/// Apply the GF(2) 8x8 bit-matrix affine transformation `a * x ^ B` to each byte of `x`.
///
/// Note: requires `x86_64` with `gfni` and `0 <= B < 256`.
@arch(x86_64)
@target_feature([cpu::Feature::Gfni])
pub fn gf2p8affine<const B: i32>(x: u8x16, a: u64x2) u8x16 {
    static_assert(B >= 0 && B < 256, "gf2p8affine: the constant is a byte");
    return xiv::<u8, 16>(unsafe _mm_gf2p8affine_epi64_epi8(xi(x), xi(a), B));
}

/// Multiply bytes of `a` and `b` in GF(2^8) modulo the AES polynomial `x^8 + x^4 + x^3 + x + 1`.
///
/// Note: requires `x86_64` with `gfni`.
@arch(x86_64)
@target_feature([cpu::Feature::Gfni])
pub fn gf2p8mul(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_gf2p8mul_epi8(xi(a), xi(b)));
}

/// Accumulate 4-way dot products of unsigned bytes `a` and signed bytes `b` into 16 `i32` lanes.
///
/// Note: requires `x86_64` with `avx512vnni`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512vnni])
pub fn dpbusd(acc: i32x16, a: u8x64, b: i8x64) i32x16 {
    return ziv::<i32, 16>(_mm512_dpbusd_epi32(zi(acc), zi(a), zi(b)));
}

/// Accumulate 2-way dot products of signed `i16` pairs from `a` and `b` into 16 `i32` lanes.
///
/// Note: requires `x86_64` with `avx512vnni`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512vnni])
pub fn dpwssd(acc: i32x16, a: i16x32, b: i16x32) i32x16 {
    return ziv::<i32, 16>(_mm512_dpwssd_epi32(zi(acc), zi(a), zi(b)));
}

/// Gather 16 `i32` lanes from concatenated `(a, b)` using the low 5 bits of each `idx` lane.
///
/// Note: requires `x86_64` with `avx512f`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
pub fn permutex2var_i32(a: i32x16, idx: u32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_permutex2var_epi32(zi(a), zi(idx), zi(b)));
}

/// Gather 8 `i64` lanes from concatenated `(a, b)` using the low 4 bits of each `idx` lane.
///
/// Note: requires `x86_64` with `avx512f`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
pub fn permutex2var_i64(a: i64x8, idx: u64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_permutex2var_epi64(zi(a), zi(idx), zi(b)));
}

/// Gather 32 `i16` lanes from concatenated `(a, b)` using the low 6 bits of each `idx` lane.
///
/// Note: requires `x86_64` with `avx512bw`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512bw])
pub fn permutex2var_i16(a: i16x32, idx: u16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_permutex2var_epi16(zi(a), zi(idx), zi(b)));
}

/// Gather 64 `u8` lanes from concatenated `(a, b)` using the low 7 bits of each `idx` lane.
///
/// Note: requires `x86_64` with `avx512vbmi`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512vbmi])
pub fn permutex2var_u8(a: u8x64, idx: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_permutex2var_epi8(zi(a), zi(idx), zi(b)));
}

/// Evaluate the 3-input bitwise truth table `IMM` across all 512 bits of `(a, b, c)`.
///
/// Note: requires `x86_64` with `avx512f` and `0 <= IMM < 256`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
pub fn ternarylogic<const IMM: i32>(a: u32x16, b: u32x16, c: u32x16) u32x16 {
    static_assert(IMM >= 0 && IMM < 256, "ternarylogic: the truth table fits in 8 bits");
    return ziv::<u32, 16>(unsafe _mm512_ternarylogic_epi32(zi(a), zi(b), zi(c), IMM));
}

/// Compute per-lane bitmasks of earlier equal `u32` lanes in `a` (`VPCONFLICTD`).
///
/// Note: requires `x86_64` with `avx512cd`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512cd])
pub fn conflict_u32(a: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_conflict_epi32(zi(a)));
}

/// Compute per-lane bitmasks of earlier equal `u64` lanes in `a` (`VPCONFLICTQ`).
///
/// Note: requires `x86_64` with `avx512cd`.
@arch(x86_64)
@target_feature([cpu::Feature::Avx512cd])
pub fn conflict_u64(a: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_conflict_epi64(zi(a)));
}
