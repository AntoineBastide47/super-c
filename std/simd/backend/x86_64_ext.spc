// Extended x86-64 entries (`@simd_impl`) for operations beyond the original 96 codes.
import std::cpu;
import std::simd;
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
@target_feature([cpu::Feature::Avx512f])
fn zi<T: SimdElement, const N: usize>(x: Simd<T, N>) __m512i {
    return unsafe _mm512_loadu_si512(((&x) as *const Simd<T, N>) as *const void);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn ziv<T: SimdElement, const N: usize>(r: __m512i) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm512_storeu_si512(((&mut x) as *mut Simd<T, N>) as *mut void, r);
    return x;
}

// ---- Swizzle2OrZero -----------------------------------------------------------------------------------

@arch(x86_64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Ssse3])
fn swizzle2_or_zero_i8x16(a: i8x16, b: i8x16, idx: u8x16) i8x16 {
    let i = xi(idx);
    let lo = _mm_shuffle_epi8(xi(a), _mm_adds_epu8(i, _mm_set1_epi8(112)));
    let hi = _mm_shuffle_epi8(xi(b), _mm_adds_epu8(_mm_sub_epi8(i, _mm_set1_epi8(16)), _mm_set1_epi8(112)));
    return xiv::<i8, 16>(_mm_or_si128(lo, hi));
}

@arch(x86_64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Ssse3])
fn swizzle2_or_zero_u8x16(a: u8x16, b: u8x16, idx: u8x16) u8x16 {
    let i = xi(idx);
    let lo = _mm_shuffle_epi8(xi(a), _mm_adds_epu8(i, _mm_set1_epi8(112)));
    let hi = _mm_shuffle_epi8(xi(b), _mm_adds_epu8(_mm_sub_epi8(i, _mm_set1_epi8(16)), _mm_set1_epi8(112)));
    return xiv::<u8, 16>(_mm_or_si128(lo, hi));
}

@arch(x86_64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Avx512vbmi, cpu::Feature::Avx512bw])
fn swizzle2_or_zero_i8x64(a: i8x64, b: i8x64, idx: u8x64) i8x64 {
    let i = zi(idx);
    let m = unsafe _mm512_cmp_epu8_mask(i, _mm512_set1_epi8(-128), 1);
    return ziv::<i8, 64>(_mm512_mask_blend_epi8(m, _mm512_setzero_si512(), _mm512_permutex2var_epi8(zi(a), i, zi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Avx512vbmi, cpu::Feature::Avx512bw])
fn swizzle2_or_zero_u8x64(a: u8x64, b: u8x64, idx: u8x64) u8x64 {
    let i = zi(idx);
    let m = unsafe _mm512_cmp_epu8_mask(i, _mm512_set1_epi8(-128), 1);
    return ziv::<u8, 64>(_mm512_mask_blend_epi8(m, _mm512_setzero_si512(), _mm512_permutex2var_epi8(zi(a), i, zi(b))));
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn hi64(x: __m128i) __m128i {
    return _mm_unpackhi_epi64(x, x);
}

// ---- Widening add/mul ---------------------------------------------------------------------------------

@arch(x86_64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Sse41])
fn widen_add_lo_i8x16(a: i8x16, b: i8x16) i16x8 {
    return xiv::<i16, 8>(_mm_add_epi16(_mm_cvtepi8_epi16(xi(a)), _mm_cvtepi8_epi16(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Sse41])
fn widen_add_hi_i8x16(a: i8x16, b: i8x16) i16x8 {
    return xiv::<i16, 8>(_mm_add_epi16(_mm_cvtepi8_epi16(hi64(xi(a))), _mm_cvtepi8_epi16(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Sse41])
fn widen_add_lo_u8x16(a: u8x16, b: u8x16) u16x8 {
    return xiv::<u16, 8>(_mm_add_epi16(_mm_cvtepu8_epi16(xi(a)), _mm_cvtepu8_epi16(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Sse41])
fn widen_add_hi_u8x16(a: u8x16, b: u8x16) u16x8 {
    return xiv::<u16, 8>(_mm_add_epi16(_mm_cvtepu8_epi16(hi64(xi(a))), _mm_cvtepu8_epi16(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Sse41])
fn widen_add_lo_i16x8(a: i16x8, b: i16x8) i32x4 {
    return xiv::<i32, 4>(_mm_add_epi32(_mm_cvtepi16_epi32(xi(a)), _mm_cvtepi16_epi32(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Sse41])
fn widen_add_hi_i16x8(a: i16x8, b: i16x8) i32x4 {
    return xiv::<i32, 4>(_mm_add_epi32(_mm_cvtepi16_epi32(hi64(xi(a))), _mm_cvtepi16_epi32(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Sse41])
fn widen_add_lo_u16x8(a: u16x8, b: u16x8) u32x4 {
    return xiv::<u32, 4>(_mm_add_epi32(_mm_cvtepu16_epi32(xi(a)), _mm_cvtepu16_epi32(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Sse41])
fn widen_add_hi_u16x8(a: u16x8, b: u16x8) u32x4 {
    return xiv::<u32, 4>(_mm_add_epi32(_mm_cvtepu16_epi32(hi64(xi(a))), _mm_cvtepu16_epi32(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Sse41])
fn widen_add_lo_i32x4(a: i32x4, b: i32x4) i64x2 {
    return xiv::<i64, 2>(_mm_add_epi64(_mm_cvtepi32_epi64(xi(a)), _mm_cvtepi32_epi64(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Sse41])
fn widen_add_hi_i32x4(a: i32x4, b: i32x4) i64x2 {
    return xiv::<i64, 2>(_mm_add_epi64(_mm_cvtepi32_epi64(hi64(xi(a))), _mm_cvtepi32_epi64(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Sse41])
fn widen_add_lo_u32x4(a: u32x4, b: u32x4) u64x2 {
    return xiv::<u64, 2>(_mm_add_epi64(_mm_cvtepu32_epi64(xi(a)), _mm_cvtepu32_epi64(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Sse41])
fn widen_add_hi_u32x4(a: u32x4, b: u32x4) u64x2 {
    return xiv::<u64, 2>(_mm_add_epi64(_mm_cvtepu32_epi64(hi64(xi(a))), _mm_cvtepu32_epi64(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Sse41])
fn widen_mul_lo_i8x16(a: i8x16, b: i8x16) i16x8 {
    return xiv::<i16, 8>(_mm_mullo_epi16(_mm_cvtepi8_epi16(xi(a)), _mm_cvtepi8_epi16(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Sse41])
fn widen_mul_hi_i8x16(a: i8x16, b: i8x16) i16x8 {
    return xiv::<i16, 8>(_mm_mullo_epi16(_mm_cvtepi8_epi16(hi64(xi(a))), _mm_cvtepi8_epi16(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Sse41])
fn widen_mul_lo_u8x16(a: u8x16, b: u8x16) u16x8 {
    return xiv::<u16, 8>(_mm_mullo_epi16(_mm_cvtepu8_epi16(xi(a)), _mm_cvtepu8_epi16(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Sse41])
fn widen_mul_hi_u8x16(a: u8x16, b: u8x16) u16x8 {
    return xiv::<u16, 8>(_mm_mullo_epi16(_mm_cvtepu8_epi16(hi64(xi(a))), _mm_cvtepu8_epi16(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Sse41])
fn widen_mul_lo_i16x8(a: i16x8, b: i16x8) i32x4 {
    return xiv::<i32, 4>(_mm_mullo_epi32(_mm_cvtepi16_epi32(xi(a)), _mm_cvtepi16_epi32(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Sse41])
fn widen_mul_hi_i16x8(a: i16x8, b: i16x8) i32x4 {
    return xiv::<i32, 4>(_mm_mullo_epi32(_mm_cvtepi16_epi32(hi64(xi(a))), _mm_cvtepi16_epi32(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Sse41])
fn widen_mul_lo_u16x8(a: u16x8, b: u16x8) u32x4 {
    return xiv::<u32, 4>(_mm_mullo_epi32(_mm_cvtepu16_epi32(xi(a)), _mm_cvtepu16_epi32(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Sse41])
fn widen_mul_hi_u16x8(a: u16x8, b: u16x8) u32x4 {
    return xiv::<u32, 4>(_mm_mullo_epi32(_mm_cvtepu16_epi32(hi64(xi(a))), _mm_cvtepu16_epi32(hi64(xi(b)))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Sse41])
fn widen_mul_lo_u32x4(a: u32x4, b: u32x4) u64x2 {
    return xiv::<u64, 2>(_mm_mul_epu32(_mm_cvtepu32_epi64(xi(a)), _mm_cvtepu32_epi64(xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Sse41])
fn widen_mul_hi_u32x4(a: u32x4, b: u32x4) u64x2 {
    return xiv::<u64, 2>(_mm_mul_epu32(_mm_cvtepu32_epi64(hi64(xi(a))), _mm_cvtepu32_epi64(hi64(xi(b)))));
}

// ---- Pairwise widen & dot -----------------------------------------------------------------------------

@arch(x86_64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Sse2])
fn pairwise_add_widen_i8x16(a: i8x16) i16x8 {
    let x = xi(a);
    return xiv::<i16, 8>(_mm_add_epi16(_mm_srai_epi16(_mm_slli_epi16(x, 8), 8), _mm_srai_epi16(x, 8)));
}

@arch(x86_64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Ssse3])
fn pairwise_add_widen_u8x16(a: u8x16) u16x8 {
    return xiv::<u16, 8>(_mm_maddubs_epi16(xi(a), _mm_set1_epi8(1)));
}

@arch(x86_64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Sse2])
fn pairwise_add_widen_i16x8(a: i16x8) i32x4 {
    return xiv::<i32, 4>(_mm_madd_epi16(xi(a), _mm_set1_epi16(1)));
}

@arch(x86_64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Sse2])
fn pairwise_add_widen_u16x8(a: u16x8) u32x4 {
    let x = xi(a);
    return xiv::<u32, 4>(_mm_add_epi32(_mm_and_si128(x, _mm_set1_epi32(65535)), _mm_srli_epi32(x, 16)));
}

@arch(x86_64)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Sse2])
fn pairwise_dot_i16x8(a: i16x8, b: i16x8) i32x4 {
    return xiv::<i32, 4>(_mm_madd_epi16(xi(a), xi(b)));
}

// ---- Dot4Add ------------------------------------------------------------------------------------------

@arch(x86_64)
@simd_impl(simd::Op::Dot4Add, [cpu::Feature::Avx512vnni])
fn dot4_add_u8x64_i8x64(acc: i32x16, a: u8x64, b: i8x64) i32x16 {
    return ziv::<i32, 16>(_mm512_dpbusd_epi32(zi(acc), zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Dot4Add, [cpu::Feature::Avx512vnni])
fn dot4_add_i8x64_u8x64(acc: i32x16, a: i8x64, b: u8x64) i32x16 {
    return ziv::<i32, 16>(_mm512_dpbusd_epi32(zi(acc), zi(b), zi(a)));
}

// ---- Approx float ops ---------------------------------------------------------------------------------

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xps(x: f32x4) __m128 {
    return unsafe _mm_loadu_ps(((&x) as *const f32x4) as *const f32);
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xpsv(r: __m128) f32x4 {
    let mut x = unsafe zeroed::<f32x4>();
    unsafe _mm_storeu_ps(((&mut x) as *mut f32x4) as *mut f32, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xpd(x: f64x2) __m128d {
    return unsafe _mm_loadu_pd(((&x) as *const f64x2) as *const f64);
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xpdv(r: __m128d) f64x2 {
    let mut x = unsafe zeroed::<f64x2>();
    unsafe _mm_storeu_pd(((&mut x) as *mut f64x2) as *mut f64, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn yps(x: f32x8) __m256 {
    return unsafe _mm256_loadu_ps(((&x) as *const f32x8) as *const f32);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn ypsv(r: __m256) f32x8 {
    let mut x = unsafe zeroed::<f32x8>();
    unsafe _mm256_storeu_ps(((&mut x) as *mut f32x8) as *mut f32, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn ypd(x: f64x4) __m256d {
    return unsafe _mm256_loadu_pd(((&x) as *const f64x4) as *const f64);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn ypdv(r: __m256d) f64x4 {
    let mut x = unsafe zeroed::<f64x4>();
    unsafe _mm256_storeu_pd(((&mut x) as *mut f64x4) as *mut f64, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zps(x: f32x16) __m512 {
    return unsafe _mm512_loadu_ps(((&x) as *const f32x16) as *const void);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zpsv(r: __m512) f32x16 {
    let mut x = unsafe zeroed::<f32x16>();
    unsafe _mm512_storeu_ps(((&mut x) as *mut f32x16) as *mut void, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zpd(x: f64x8) __m512d {
    return unsafe _mm512_loadu_pd(((&x) as *const f64x8) as *const void);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zpdv(r: __m512d) f64x8 {
    let mut x = unsafe zeroed::<f64x8>();
    unsafe _mm512_storeu_pd(((&mut x) as *mut f64x8) as *mut void, r);
    return x;
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Sse2])
fn approx_min_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xpsv(_mm_min_ps(xps(a), xps(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Sse2])
fn approx_min_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xpdv(_mm_min_pd(xpd(a), xpd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Avx])
fn approx_min_f32x8(a: f32x8, b: f32x8) f32x8 {
    return ypsv(_mm256_min_ps(yps(a), yps(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Avx])
fn approx_min_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ypdv(_mm256_min_pd(ypd(a), ypd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Avx512f])
fn approx_min_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zpsv(_mm512_min_ps(zps(a), zps(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Avx512f])
fn approx_min_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zpdv(_mm512_min_pd(zpd(a), zpd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Sse2])
fn approx_max_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xpsv(_mm_max_ps(xps(a), xps(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Sse2])
fn approx_max_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xpdv(_mm_max_pd(xpd(a), xpd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Avx])
fn approx_max_f32x8(a: f32x8, b: f32x8) f32x8 {
    return ypsv(_mm256_max_ps(yps(a), yps(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Avx])
fn approx_max_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ypdv(_mm256_max_pd(ypd(a), ypd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Avx512f])
fn approx_max_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zpsv(_mm512_max_ps(zps(a), zps(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Avx512f])
fn approx_max_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zpdv(_mm512_max_pd(zpd(a), zpd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Fma])
fn approx_mul_add_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return xpsv(_mm_fmadd_ps(xps(a), xps(b), xps(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Fma])
fn approx_mul_add_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return xpdv(_mm_fmadd_pd(xpd(a), xpd(b), xpd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Avx, cpu::Feature::Fma])
fn approx_mul_add_f32x8(a: f32x8, b: f32x8, c: f32x8) f32x8 {
    return ypsv(_mm256_fmadd_ps(yps(a), yps(b), yps(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Avx, cpu::Feature::Fma])
fn approx_mul_add_f64x4(a: f64x4, b: f64x4, c: f64x4) f64x4 {
    return ypdv(_mm256_fmadd_pd(ypd(a), ypd(b), ypd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Avx512f])
fn approx_mul_add_f32x16(a: f32x16, b: f32x16, c: f32x16) f32x16 {
    return zpsv(_mm512_fmadd_ps(zps(a), zps(b), zps(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Avx512f])
fn approx_mul_add_f64x8(a: f64x8, b: f64x8, c: f64x8) f64x8 {
    return zpdv(_mm512_fmadd_pd(zpd(a), zpd(b), zpd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Fma])
fn approx_mul_sub_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return xpsv(_mm_fmsub_ps(xps(a), xps(b), xps(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Fma])
fn approx_mul_sub_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return xpdv(_mm_fmsub_pd(xpd(a), xpd(b), xpd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Avx, cpu::Feature::Fma])
fn approx_mul_sub_f32x8(a: f32x8, b: f32x8, c: f32x8) f32x8 {
    return ypsv(_mm256_fmsub_ps(yps(a), yps(b), yps(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Avx, cpu::Feature::Fma])
fn approx_mul_sub_f64x4(a: f64x4, b: f64x4, c: f64x4) f64x4 {
    return ypdv(_mm256_fmsub_pd(ypd(a), ypd(b), ypd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Avx512f])
fn approx_mul_sub_f32x16(a: f32x16, b: f32x16, c: f32x16) f32x16 {
    return zpsv(_mm512_fmsub_ps(zps(a), zps(b), zps(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Avx512f])
fn approx_mul_sub_f64x8(a: f64x8, b: f64x8, c: f64x8) f64x8 {
    return zpdv(_mm512_fmsub_pd(zpd(a), zpd(b), zpd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcp, [cpu::Feature::Sse2])
fn approx_rcp_f32x4(a: f32x4) f32x4 {
    return xpsv(_mm_rcp_ps(xps(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcp, [cpu::Feature::Avx])
fn approx_rcp_f32x8(a: f32x8) f32x8 {
    return ypsv(_mm256_rcp_ps(yps(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcp, [cpu::Feature::Avx512f])
fn approx_rcp_f32x16(a: f32x16) f32x16 {
    return zpsv(_mm512_rcp14_ps(zps(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcp, [cpu::Feature::Avx512f])
fn approx_rcp_f64x8(a: f64x8) f64x8 {
    return zpdv(_mm512_rcp14_pd(zpd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcpNr, [cpu::Feature::Sse2])
fn approx_rcp_nr_f32x4(a: f32x4) f32x4 {
    let x = xps(a);
    let e = _mm_rcp_ps(x);
    return xpsv(_mm_mul_ps(e, _mm_sub_ps(xps(f32x4::splat(2.0)), _mm_mul_ps(x, e))));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcpNr, [cpu::Feature::Avx])
fn approx_rcp_nr_f32x8(a: f32x8) f32x8 {
    let x = yps(a);
    let e = _mm256_rcp_ps(x);
    return ypsv(_mm256_mul_ps(e, _mm256_sub_ps(yps(f32x8::splat(2.0)), _mm256_mul_ps(x, e))));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcpNr, [cpu::Feature::Avx512f])
fn approx_rcp_nr_f32x16(a: f32x16) f32x16 {
    let x = zps(a);
    let e = _mm512_rcp14_ps(x);
    return zpsv(_mm512_mul_ps(e, _mm512_sub_ps(zps(f32x16::splat(2.0)), _mm512_mul_ps(x, e))));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRcpNr, [cpu::Feature::Avx512f])
fn approx_rcp_nr_f64x8(a: f64x8) f64x8 {
    let x = zpd(a);
    let e = _mm512_rcp14_pd(x);
    return zpdv(_mm512_mul_pd(e, _mm512_sub_pd(zpd(f64x8::splat(2.0)), _mm512_mul_pd(x, e))));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrt, [cpu::Feature::Sse2])
fn approx_rsqrt_f32x4(a: f32x4) f32x4 {
    return xpsv(_mm_rsqrt_ps(xps(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrt, [cpu::Feature::Avx])
fn approx_rsqrt_f32x8(a: f32x8) f32x8 {
    return ypsv(_mm256_rsqrt_ps(yps(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrt, [cpu::Feature::Avx512f])
fn approx_rsqrt_f32x16(a: f32x16) f32x16 {
    return zpsv(_mm512_rsqrt14_ps(zps(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrt, [cpu::Feature::Avx512f])
fn approx_rsqrt_f64x8(a: f64x8) f64x8 {
    return zpdv(_mm512_rsqrt14_pd(zpd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrtNr, [cpu::Feature::Sse2])
fn approx_rsqrt_nr_f32x4(a: f32x4) f32x4 {
    let x = xps(a);
    let e = _mm_rsqrt_ps(x);
    let half_e = _mm_mul_ps(xps(f32x4::splat(0.5)), e);
    return xpsv(_mm_mul_ps(half_e, _mm_sub_ps(xps(f32x4::splat(3.0)), _mm_mul_ps(_mm_mul_ps(x, e), e))));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrtNr, [cpu::Feature::Avx])
fn approx_rsqrt_nr_f32x8(a: f32x8) f32x8 {
    let x = yps(a);
    let e = _mm256_rsqrt_ps(x);
    let half_e = _mm256_mul_ps(yps(f32x8::splat(0.5)), e);
    return ypsv(_mm256_mul_ps(half_e, _mm256_sub_ps(yps(f32x8::splat(3.0)), _mm256_mul_ps(_mm256_mul_ps(x, e), e))));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrtNr, [cpu::Feature::Avx512f])
fn approx_rsqrt_nr_f32x16(a: f32x16) f32x16 {
    let x = zps(a);
    let e = _mm512_rsqrt14_ps(x);
    let half_e = _mm512_mul_ps(zps(f32x16::splat(0.5)), e);
    return zpsv(_mm512_mul_ps(half_e, _mm512_sub_ps(zps(f32x16::splat(3.0)), _mm512_mul_ps(_mm512_mul_ps(x, e), e))));
}

@arch(x86_64)
@simd_impl(simd::Op::ApproxRsqrtNr, [cpu::Feature::Avx512f])
fn approx_rsqrt_nr_f64x8(a: f64x8) f64x8 {
    let x = zpd(a);
    let e = _mm512_rsqrt14_pd(x);
    let half_e = _mm512_mul_pd(zpd(f64x8::splat(0.5)), e);
    return zpdv(_mm512_mul_pd(half_e, _mm512_sub_pd(zpd(f64x8::splat(3.0)), _mm512_mul_pd(_mm512_mul_pd(x, e), e))));
}
