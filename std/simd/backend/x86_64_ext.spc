// Extended x86-64 `@simd_impl` lowerings for swizzle, widening arithmetic, dot products,
// and opt-in approximate floating-point operations beyond the core op table.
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

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xf<T: SimdElement, const N: usize>(x: Simd<T, N>) __m128 {
    return unsafe _mm_loadu_ps(((&x) as *const Simd<T, N>) as *const f32);
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xfv<T: SimdElement, const N: usize>(r: __m128) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm_storeu_ps(((&mut x) as *mut Simd<T, N>) as *mut f32, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xd<T: SimdElement, const N: usize>(x: Simd<T, N>) __m128d {
    return unsafe _mm_loadu_pd(((&x) as *const Simd<T, N>) as *const f64);
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xdv<T: SimdElement, const N: usize>(r: __m128d) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm_storeu_pd(((&mut x) as *mut Simd<T, N>) as *mut f64, r);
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
@target_feature([cpu::Feature::Avx])
fn yf<T: SimdElement, const N: usize>(x: Simd<T, N>) __m256 {
    return unsafe _mm256_loadu_ps(((&x) as *const Simd<T, N>) as *const f32);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn yfv<T: SimdElement, const N: usize>(r: __m256) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm256_storeu_ps(((&mut x) as *mut Simd<T, N>) as *mut f32, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn yd<T: SimdElement, const N: usize>(x: Simd<T, N>) __m256d {
    return unsafe _mm256_loadu_pd(((&x) as *const Simd<T, N>) as *const f64);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx])
fn ydv<T: SimdElement, const N: usize>(r: __m256d) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm256_storeu_pd(((&mut x) as *mut Simd<T, N>) as *mut f64, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xli<T: SimdElement, const N: usize>(x: Simd<T, N>) __m128i {
    return unsafe _mm_loadl_epi64(((&x) as *const Simd<T, N>) as *const __m128i_u);
}

// Convert to `void *` so C accepts the pointer for `long long *` intrinsics (`int64_t *` is `long *` on LP64).
@arch(x86_64)
fn vc<T>(p: *const T) *const void {
    return p;
}

@arch(x86_64)
fn vm<T>(p: *mut T) *mut void {
    return p;
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_i8x32(p: *const i8) i8x32 {
    return yiv::<i8, 32>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_i8x32(p: *mut i8, v: i8x32) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_u8x32(p: *const u8) u8x32 {
    return yiv::<u8, 32>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_u8x32(p: *mut u8, v: u8x32) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_i16x16(p: *const i16) i16x16 {
    return yiv::<i16, 16>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_i16x16(p: *mut i16, v: i16x16) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_u16x16(p: *const u16) u16x16 {
    return yiv::<u16, 16>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_u16x16(p: *mut u16, v: u16x16) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_i32x8(p: *const i32) i32x8 {
    return yiv::<i32, 8>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_i32x8(p: *mut i32, v: i32x8) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_u32x8(p: *const u32) u32x8 {
    return yiv::<u32, 8>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_u32x8(p: *mut u32, v: u32x8) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_i64x4(p: *const i64) i64x4 {
    return yiv::<i64, 4>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_i64x4(p: *mut i64, v: i64x4) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_u64x4(p: *const u64) u64x4 {
    return yiv::<u64, 4>(unsafe _mm256_loadu_si256(p as *const __m256i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_u64x4(p: *mut u64, v: u64x4) {
    unsafe _mm256_storeu_si256(p as *mut __m256i_u, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_f32x8(p: *const f32) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_loadu_ps(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_f32x8(p: *mut f32, v: f32x8) {
    unsafe _mm256_storeu_ps(p, yf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx])
fn load_f64x4(p: *const f64) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_loadu_pd(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx])
fn store_f64x4(p: *mut f64, v: f64x4) {
    unsafe _mm256_storeu_pd(p, yd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_add_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_sub_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_i8x32(a: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_sub_epi8(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_i8x32(a: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_add_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_sub_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_u8x32(a: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_sub_epi8(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_u8x32(a: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_add_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_sub_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_i16x16(a: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_sub_epi16(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_i16x16(a: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_add_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_sub_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_u16x16(a: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_sub_epi16(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_u16x16(a: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_add_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_sub_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_i32x8(a: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_sub_epi32(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_i32x8(a: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_add_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_sub_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_u32x8(a: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_sub_epi32(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_u32x8(a: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_add_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_sub_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_i64x4(a: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_sub_epi64(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_i64x4(a: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx2])
fn wrapping_add_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_add_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx2])
fn wrapping_sub_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_sub_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx2])
fn wrapping_neg_u64x4(a: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_sub_epi64(_mm256_setzero_si256(), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx2])
fn and_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_and_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx2])
fn or_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_or_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx2])
fn xor_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_xor_si256(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx2])
fn not_u64x4(a: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_xor_si256(yi(a), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_i8x32(a: i8x32, b: i8x32) i8x32 {
    let x = yi(a);
    let y = yi(b);
    let ev = _mm256_and_si256(_mm256_mullo_epi16(x, y), _mm256_set1_epi16(255));
    let od = _mm256_slli_epi16(_mm256_mullo_epi16(_mm256_srli_epi16(x, 8), _mm256_srli_epi16(y, 8)), 8);
    return yiv::<i8, 32>(_mm256_or_si256(ev, od));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    let ev = _mm256_and_si256(_mm256_mullo_epi16(x, y), _mm256_set1_epi16(255));
    let od = _mm256_slli_epi16(_mm256_mullo_epi16(_mm256_srli_epi16(x, 8), _mm256_srli_epi16(y, 8)), 8);
    return yiv::<u8, 32>(_mm256_or_si256(ev, od));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_mullo_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_mullo_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_mullo_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_mullo_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_i64x4_avx2(a: i64x4, b: i64x4) i64x4 {
    let x = yi(a);
    let y = yi(b);
    let lo = _mm256_mul_epu32(x, y);
    let c = _mm256_add_epi64(
        _mm256_mul_epu32(_mm256_srli_epi64(x, 32), y),
        _mm256_mul_epu32(x, _mm256_srli_epi64(y, 32)),
    );
    return yiv::<i64, 4>(_mm256_add_epi64(lo, _mm256_slli_epi64(c, 32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx2])
fn wrapping_mul_u64x4_avx2(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    let lo = _mm256_mul_epu32(x, y);
    let c = _mm256_add_epi64(
        _mm256_mul_epu32(_mm256_srli_epi64(x, 32), y),
        _mm256_mul_epu32(x, _mm256_srli_epi64(y, 32)),
    );
    return yiv::<u64, 4>(_mm256_add_epi64(lo, _mm256_slli_epi64(c, 32)));
}

@arch(x86_64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Fma])
fn fma_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_fmadd_ps(xf(a), xf(b), xf(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Fma])
fn fma_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_fmadd_pd(xd(a), xd(b), xd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::Add, [cpu::Feature::Avx])
fn add_f32x8(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_add_ps(yf(a), yf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Avx])
fn sub_f32x8(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_sub_ps(yf(a), yf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Avx])
fn mul_f32x8(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_mul_ps(yf(a), yf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Div, [cpu::Feature::Avx])
fn div_f32x8(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_div_ps(yf(a), yf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Avx])
fn sqrt_f32x8(a: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_sqrt_ps(yf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Fma])
fn fma_f32x8(a: f32x8, b: f32x8, c: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_fmadd_ps(yf(a), yf(b), yf(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Avx])
fn neg_f32x8(a: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_xor_ps(yf(a), _mm256_set1_ps(-0.0)));
}

@arch(x86_64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Avx])
fn abs_f32x8(a: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_andnot_ps(_mm256_set1_ps(-0.0), yf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Avx])
fn copysign_f32x8(a: f32x8, b: f32x8) f32x8 {
    let s = _mm256_set1_ps(-0.0);
    return yfv::<f32, 8>(_mm256_or_ps(_mm256_andnot_ps(s, yf(a)), _mm256_and_ps(s, yf(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Avx])
fn round_even_f32x8(a: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_round_ps(yf(a), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Avx])
fn floor_f32x8(a: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_round_ps(yf(a), 9));
}

@arch(x86_64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Avx])
fn ceil_f32x8(a: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_round_ps(yf(a), 10));
}

@arch(x86_64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Avx])
fn trunc_f32x8(a: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_round_ps(yf(a), 11));
}

@arch(x86_64)
@simd_impl(simd::Op::Add, [cpu::Feature::Avx])
fn add_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_add_pd(yd(a), yd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Avx])
fn sub_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_sub_pd(yd(a), yd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Avx])
fn mul_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_mul_pd(yd(a), yd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Div, [cpu::Feature::Avx])
fn div_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_div_pd(yd(a), yd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Avx])
fn sqrt_f64x4(a: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_sqrt_pd(yd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Fma])
fn fma_f64x4(a: f64x4, b: f64x4, c: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_fmadd_pd(yd(a), yd(b), yd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Avx])
fn neg_f64x4(a: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_xor_pd(yd(a), _mm256_set1_pd(-0.0)));
}

@arch(x86_64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Avx])
fn abs_f64x4(a: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_andnot_pd(_mm256_set1_pd(-0.0), yd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Avx])
fn copysign_f64x4(a: f64x4, b: f64x4) f64x4 {
    let s = _mm256_set1_pd(-0.0);
    return ydv::<f64, 4>(_mm256_or_pd(_mm256_andnot_pd(s, yd(a)), _mm256_and_pd(s, yd(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Avx])
fn round_even_f64x4(a: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_round_pd(yd(a), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Avx])
fn floor_f64x4(a: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_round_pd(yd(a), 9));
}

@arch(x86_64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Avx])
fn ceil_f64x4(a: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_round_pd(yd(a), 10));
}

@arch(x86_64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Avx])
fn trunc_f64x4(a: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_round_pd(yd(a), 11));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_min_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_max_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx2])
fn wrapping_abs_i8x32(a: i8x32) i8x32 {
    let x = yi(a);
    return yiv::<i8, 32>(_mm256_sign_epi8(x, x));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx2])
fn saturating_add_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_adds_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx2])
fn saturating_sub_i8x32(a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_subs_epi8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_i8x32(a: i8x32, b: i8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_sub_epi8(_mm256_max_epi8(x, y), _mm256_min_epi8(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_min_epu8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_max_epu8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx2])
fn saturating_add_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_adds_epu8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx2])
fn saturating_sub_u8x32(a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_subs_epu8(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_sub_epi8(_mm256_max_epu8(x, y), _mm256_min_epu8(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_min_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_max_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx2])
fn wrapping_abs_i16x16(a: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_abs_epi16(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx2])
fn saturating_add_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_adds_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx2])
fn saturating_sub_i16x16(a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_subs_epi16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_i16x16(a: i16x16, b: i16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_sub_epi16(_mm256_max_epi16(x, y), _mm256_min_epi16(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_min_epu16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_max_epu16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx2])
fn saturating_add_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_adds_epu16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx2])
fn saturating_sub_u16x16(a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_subs_epu16(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_u16x16(a: u16x16, b: u16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_sub_epi16(_mm256_max_epu16(x, y), _mm256_min_epu16(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_min_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_i32x8(a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_max_epi32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx2])
fn wrapping_abs_i32x8(a: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_abs_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_i32x8(a: i32x8, b: i32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_sub_epi32(_mm256_max_epi32(x, y), _mm256_min_epi32(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_min_epu32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_u32x8(a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_max_epu32(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_u32x8(a: u32x8, b: u32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_sub_epi32(_mm256_max_epu32(x, y), _mm256_min_epu32(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_i64x4_avx2(a: i64x4, b: i64x4) i64x4 {
    let x = yi(a);
    let y = yi(b);
    let g = _mm256_cmpgt_epi64(x, y);
    return yiv::<i64, 4>(_mm256_or_si256(_mm256_and_si256(g, y), _mm256_andnot_si256(g, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_i64x4_avx2(a: i64x4, b: i64x4) i64x4 {
    let x = yi(a);
    let y = yi(b);
    let g = _mm256_cmpgt_epi64(x, y);
    return yiv::<i64, 4>(_mm256_or_si256(_mm256_and_si256(g, x), _mm256_andnot_si256(g, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx2])
fn min_u64x4_avx2(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    let g = _mm256_cmpgt_epi64(
        _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
        _mm256_xor_si256(y, _mm256_set1_epi64x(-9223372036854775807 - 1)),
    );
    return yiv::<u64, 4>(_mm256_or_si256(_mm256_and_si256(g, y), _mm256_andnot_si256(g, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx2])
fn max_u64x4_avx2(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    let g = _mm256_cmpgt_epi64(
        _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
        _mm256_xor_si256(y, _mm256_set1_epi64x(-9223372036854775807 - 1)),
    );
    return yiv::<u64, 4>(_mm256_or_si256(_mm256_and_si256(g, x), _mm256_andnot_si256(g, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_i8x32(a: i8x32, b: i8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_cmpeq_epi8(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_i8x32(a: i8x32, b: i8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_xor_si256(_mm256_cmpeq_epi8(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_i8x32(a: i8x32, b: i8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_cmpgt_epi8(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_i8x32(a: i8x32, b: i8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_xor_si256(_mm256_cmpgt_epi8(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_i8x32(a: i8x32, b: i8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_cmpgt_epi8(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_i8x32(a: i8x32, b: i8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_xor_si256(_mm256_cmpgt_epi8(y, x), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_i8x32(m: u8x32, a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_cmpeq_epi8(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(_mm256_xor_si256(_mm256_cmpeq_epi8(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(
        _mm256_cmpgt_epi8(_mm256_xor_si256(y, _mm256_set1_epi8(-128)), _mm256_xor_si256(x, _mm256_set1_epi8(-128))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi8(_mm256_xor_si256(x, _mm256_set1_epi8(-128)), _mm256_xor_si256(y, _mm256_set1_epi8(-128))),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(
        _mm256_cmpgt_epi8(_mm256_xor_si256(x, _mm256_set1_epi8(-128)), _mm256_xor_si256(y, _mm256_set1_epi8(-128))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_u8x32(a: u8x32, b: u8x32) u8x32 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u8, 32>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi8(_mm256_xor_si256(y, _mm256_set1_epi8(-128)), _mm256_xor_si256(x, _mm256_set1_epi8(-128))),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_u8x32(m: u8x32, a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Avx2])
fn lanes_to_mask_u8x32(m: u8x32) mask32 {
    return (_mm256_movemask_epi8(yi(m)) as u64 & 4294967295) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Avx2])
fn any_lanes_u8x32(m: u8x32) bool {
    return _mm256_movemask_epi8(yi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Avx2])
fn all_lanes_u8x32(m: u8x32) bool {
    return _mm256_movemask_epi8(yi(m)) == -1;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Avx2])
fn mask_to_lanes_u8x32(m: mask32) u8x32 {
    let b = _mm256_set1_epi64x(-9205322385119247871);
    return yiv::<u8, 32>(
        _mm256_cmpeq_epi8(
            _mm256_and_si256(
                _mm256_shuffle_epi8(
                    _mm256_set1_epi32((m as u64) as i32),
                    _mm256_setr_epi8(
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        1,
                        1,
                        1,
                        1,
                        1,
                        1,
                        1,
                        1,
                        2,
                        2,
                        2,
                        2,
                        2,
                        2,
                        2,
                        2,
                        3,
                        3,
                        3,
                        3,
                        3,
                        3,
                        3,
                        3,
                    ),
                ),
                b,
            ),
            b,
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_i16x16(a: i16x16, b: i16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_cmpeq_epi16(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_i16x16(a: i16x16, b: i16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_xor_si256(_mm256_cmpeq_epi16(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_i16x16(a: i16x16, b: i16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_cmpgt_epi16(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_i16x16(a: i16x16, b: i16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_xor_si256(_mm256_cmpgt_epi16(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_i16x16(a: i16x16, b: i16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_cmpgt_epi16(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_i16x16(a: i16x16, b: i16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_xor_si256(_mm256_cmpgt_epi16(y, x), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_i16x16(m: u16x16, a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_u16x16(a: u16x16, b: u16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_cmpeq_epi16(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_u16x16(a: u16x16, b: u16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(_mm256_xor_si256(_mm256_cmpeq_epi16(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_u16x16(a: u16x16, b: u16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(
        _mm256_cmpgt_epi16(
            _mm256_xor_si256(y, _mm256_set1_epi16(-32768)),
            _mm256_xor_si256(x, _mm256_set1_epi16(-32768)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_u16x16(a: u16x16, b: u16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi16(
                _mm256_xor_si256(x, _mm256_set1_epi16(-32768)),
                _mm256_xor_si256(y, _mm256_set1_epi16(-32768)),
            ),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_u16x16(a: u16x16, b: u16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(
        _mm256_cmpgt_epi16(
            _mm256_xor_si256(x, _mm256_set1_epi16(-32768)),
            _mm256_xor_si256(y, _mm256_set1_epi16(-32768)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_u16x16(a: u16x16, b: u16x16) u16x16 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u16, 16>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi16(
                _mm256_xor_si256(y, _mm256_set1_epi16(-32768)),
                _mm256_xor_si256(x, _mm256_set1_epi16(-32768)),
            ),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_u16x16(m: u16x16, a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Avx2])
fn lanes_to_mask_u16x16(m: u16x16) mask16 {
    let r = yi(m);
    return (_mm_movemask_epi8(_mm_packs_epi16(_mm256_castsi256_si128(r), unsafe _mm256_extracti128_si256(r, 1))) as u64 & 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Avx2])
fn any_lanes_u16x16(m: u16x16) bool {
    return _mm256_movemask_epi8(yi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Avx2])
fn all_lanes_u16x16(m: u16x16) bool {
    return _mm256_movemask_epi8(yi(m)) == -1;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Avx2])
fn mask_to_lanes_u16x16(m: mask16) u16x16 {
    let b = _mm256_setr_epi16(1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, -32768);
    return yiv::<u16, 16>(_mm256_cmpeq_epi16(_mm256_and_si256(_mm256_set1_epi16((m as u64) as i16), b), b));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_i32x8(a: i32x8, b: i32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_cmpeq_epi32(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_i32x8(a: i32x8, b: i32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_xor_si256(_mm256_cmpeq_epi32(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_i32x8(a: i32x8, b: i32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_cmpgt_epi32(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_i32x8(a: i32x8, b: i32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_xor_si256(_mm256_cmpgt_epi32(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_i32x8(a: i32x8, b: i32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_cmpgt_epi32(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_i32x8(a: i32x8, b: i32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_xor_si256(_mm256_cmpgt_epi32(y, x), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_i32x8(m: u32x8, a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_u32x8(a: u32x8, b: u32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_cmpeq_epi32(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_u32x8(a: u32x8, b: u32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(_mm256_xor_si256(_mm256_cmpeq_epi32(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_u32x8(a: u32x8, b: u32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(
        _mm256_cmpgt_epi32(
            _mm256_xor_si256(y, _mm256_set1_epi32(-2147483648)),
            _mm256_xor_si256(x, _mm256_set1_epi32(-2147483648)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_u32x8(a: u32x8, b: u32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi32(
                _mm256_xor_si256(x, _mm256_set1_epi32(-2147483648)),
                _mm256_xor_si256(y, _mm256_set1_epi32(-2147483648)),
            ),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_u32x8(a: u32x8, b: u32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(
        _mm256_cmpgt_epi32(
            _mm256_xor_si256(x, _mm256_set1_epi32(-2147483648)),
            _mm256_xor_si256(y, _mm256_set1_epi32(-2147483648)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_u32x8(a: u32x8, b: u32x8) u32x8 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u32, 8>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi32(
                _mm256_xor_si256(y, _mm256_set1_epi32(-2147483648)),
                _mm256_xor_si256(x, _mm256_set1_epi32(-2147483648)),
            ),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_u32x8(m: u32x8, a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Avx])
fn lanes_to_mask_u32x8(m: u32x8) mask8 {
    return (_mm256_movemask_ps(_mm256_castsi256_ps(yi(m))) as u64 & 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Avx2])
fn any_lanes_u32x8(m: u32x8) bool {
    return _mm256_movemask_epi8(yi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Avx2])
fn all_lanes_u32x8(m: u32x8) bool {
    return _mm256_movemask_epi8(yi(m)) == -1;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Avx2])
fn mask_to_lanes_u32x8(m: mask8) u32x8 {
    let b = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    return yiv::<u32, 8>(_mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((m as u64) as i32), b), b));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_i64x4(a: i64x4, b: i64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_cmpeq_epi64(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_i64x4(a: i64x4, b: i64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_xor_si256(_mm256_cmpeq_epi64(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_i64x4(a: i64x4, b: i64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_cmpgt_epi64(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_i64x4(a: i64x4, b: i64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_xor_si256(_mm256_cmpgt_epi64(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_i64x4(a: i64x4, b: i64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_cmpgt_epi64(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_i64x4(a: i64x4, b: i64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_xor_si256(_mm256_cmpgt_epi64(y, x), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_i64x4(m: u64x4, a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx2])
fn cmp_eq_lanes_u64x4(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_cmpeq_epi64(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx2])
fn cmp_ne_lanes_u64x4(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_xor_si256(_mm256_cmpeq_epi64(x, y), _mm256_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx2])
fn cmp_lt_lanes_u64x4(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(
        _mm256_cmpgt_epi64(
            _mm256_xor_si256(y, _mm256_set1_epi64x(-9223372036854775807 - 1)),
            _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx2])
fn cmp_le_lanes_u64x4(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi64(
                _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
                _mm256_xor_si256(y, _mm256_set1_epi64x(-9223372036854775807 - 1)),
            ),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx2])
fn cmp_gt_lanes_u64x4(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(
        _mm256_cmpgt_epi64(
            _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
            _mm256_xor_si256(y, _mm256_set1_epi64x(-9223372036854775807 - 1)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx2])
fn cmp_ge_lanes_u64x4(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(
        _mm256_xor_si256(
            _mm256_cmpgt_epi64(
                _mm256_xor_si256(y, _mm256_set1_epi64x(-9223372036854775807 - 1)),
                _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
            ),
            _mm256_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_u64x4(m: u64x4, a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_blendv_epi8(yi(b), yi(a), yi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Avx])
fn lanes_to_mask_u64x4(m: u64x4) mask4 {
    return (_mm256_movemask_pd(_mm256_castsi256_pd(yi(m))) as u64 & 15) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Avx2])
fn any_lanes_u64x4(m: u64x4) bool {
    return _mm256_movemask_epi8(yi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Avx2])
fn all_lanes_u64x4(m: u64x4) bool {
    return _mm256_movemask_epi8(yi(m)) == -1;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Avx2])
fn mask_to_lanes_u64x4(m: mask4) u64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    return yiv::<u64, 4>(_mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx])
fn cmp_eq_lanes_f32x8(a: f32x8, b: f32x8) u32x8 {
    let x = yf(a);
    let y = yf(b);
    return yiv::<u32, 8>(_mm256_castps_si256(unsafe _mm256_cmp_ps(x, y, 0)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx])
fn cmp_ne_lanes_f32x8(a: f32x8, b: f32x8) u32x8 {
    let x = yf(a);
    let y = yf(b);
    return yiv::<u32, 8>(_mm256_castps_si256(unsafe _mm256_cmp_ps(x, y, 4)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx])
fn cmp_lt_lanes_f32x8(a: f32x8, b: f32x8) u32x8 {
    let x = yf(a);
    let y = yf(b);
    return yiv::<u32, 8>(_mm256_castps_si256(unsafe _mm256_cmp_ps(x, y, 17)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx])
fn cmp_le_lanes_f32x8(a: f32x8, b: f32x8) u32x8 {
    let x = yf(a);
    let y = yf(b);
    return yiv::<u32, 8>(_mm256_castps_si256(unsafe _mm256_cmp_ps(x, y, 18)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx])
fn cmp_gt_lanes_f32x8(a: f32x8, b: f32x8) u32x8 {
    let x = yf(a);
    let y = yf(b);
    return yiv::<u32, 8>(_mm256_castps_si256(unsafe _mm256_cmp_ps(x, y, 30)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx])
fn cmp_ge_lanes_f32x8(a: f32x8, b: f32x8) u32x8 {
    let x = yf(a);
    let y = yf(b);
    return yiv::<u32, 8>(_mm256_castps_si256(unsafe _mm256_cmp_ps(x, y, 29)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_f32x8(m: u32x8, a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_blendv_ps(yf(b), yf(a), _mm256_castsi256_ps(yi(m))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Avx])
fn cmp_eq_lanes_f64x4(a: f64x4, b: f64x4) u64x4 {
    let x = yd(a);
    let y = yd(b);
    return yiv::<u64, 4>(_mm256_castpd_si256(unsafe _mm256_cmp_pd(x, y, 0)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Avx])
fn cmp_ne_lanes_f64x4(a: f64x4, b: f64x4) u64x4 {
    let x = yd(a);
    let y = yd(b);
    return yiv::<u64, 4>(_mm256_castpd_si256(unsafe _mm256_cmp_pd(x, y, 4)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Avx])
fn cmp_lt_lanes_f64x4(a: f64x4, b: f64x4) u64x4 {
    let x = yd(a);
    let y = yd(b);
    return yiv::<u64, 4>(_mm256_castpd_si256(unsafe _mm256_cmp_pd(x, y, 17)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Avx])
fn cmp_le_lanes_f64x4(a: f64x4, b: f64x4) u64x4 {
    let x = yd(a);
    let y = yd(b);
    return yiv::<u64, 4>(_mm256_castpd_si256(unsafe _mm256_cmp_pd(x, y, 18)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Avx])
fn cmp_gt_lanes_f64x4(a: f64x4, b: f64x4) u64x4 {
    let x = yd(a);
    let y = yd(b);
    return yiv::<u64, 4>(_mm256_castpd_si256(unsafe _mm256_cmp_pd(x, y, 30)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Avx])
fn cmp_ge_lanes_f64x4(a: f64x4, b: f64x4) u64x4 {
    let x = yd(a);
    let y = yd(b);
    return yiv::<u64, 4>(_mm256_castpd_si256(unsafe _mm256_cmp_pd(x, y, 29)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Avx2])
fn choose_lanes_f64x4(m: u64x4, a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_blendv_pd(yd(b), yd(a), _mm256_castsi256_pd(yi(m))));
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_i8x32(a: i8x32, b: i8x32) mask32 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_add_epi8(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, r), _mm256_xor_si256(y, r));
    return (_mm256_movemask_epi8(o) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_i8x32(a: i8x32, b: i8x32) mask32 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_sub_epi8(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, y), _mm256_xor_si256(x, r));
    return (_mm256_movemask_epi8(o) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_u8x32(a: u8x32, b: u8x32) mask32 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi8(
        _mm256_xor_si256(x, _mm256_set1_epi8(-128)),
        _mm256_xor_si256(_mm256_add_epi8(x, y), _mm256_set1_epi8(-128)),
    );
    return (_mm256_movemask_epi8(o) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_u8x32(a: u8x32, b: u8x32) mask32 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi8(_mm256_xor_si256(y, _mm256_set1_epi8(-128)), _mm256_xor_si256(x, _mm256_set1_epi8(-128)));
    return (_mm256_movemask_epi8(o) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_i16x16(a: i16x16, b: i16x16) mask16 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_add_epi16(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, r), _mm256_xor_si256(y, r));
    return (_mm_movemask_epi8(_mm_packs_epi16(_mm256_castsi256_si128(o), unsafe _mm256_extracti128_si256(o, 1))) as u64 & 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_i16x16(a: i16x16, b: i16x16) mask16 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_sub_epi16(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, y), _mm256_xor_si256(x, r));
    return (_mm_movemask_epi8(_mm_packs_epi16(_mm256_castsi256_si128(o), unsafe _mm256_extracti128_si256(o, 1))) as u64 & 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Avx2])
fn overflow_mul_i16x16(a: i16x16, b: i16x16) mask16 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_xor_si256(_mm256_mulhi_epi16(x, y), _mm256_srai_epi16(_mm256_mullo_epi16(x, y), 15));
    return (_mm_movemask_epi8(
        _mm_packs_epi16(
            _mm256_castsi256_si128(_mm256_cmpeq_epi16(o, _mm256_setzero_si256())),
            unsafe _mm256_extracti128_si256(_mm256_cmpeq_epi16(o, _mm256_setzero_si256()), 1),
        ),
    ) as u64 & 65535 ^ 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_u16x16(a: u16x16, b: u16x16) mask16 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi16(
        _mm256_xor_si256(x, _mm256_set1_epi16(-32768)),
        _mm256_xor_si256(_mm256_add_epi16(x, y), _mm256_set1_epi16(-32768)),
    );
    return (_mm_movemask_epi8(_mm_packs_epi16(_mm256_castsi256_si128(o), unsafe _mm256_extracti128_si256(o, 1))) as u64 & 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_u16x16(a: u16x16, b: u16x16) mask16 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi16(
        _mm256_xor_si256(y, _mm256_set1_epi16(-32768)),
        _mm256_xor_si256(x, _mm256_set1_epi16(-32768)),
    );
    return (_mm_movemask_epi8(_mm_packs_epi16(_mm256_castsi256_si128(o), unsafe _mm256_extracti128_si256(o, 1))) as u64 & 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Avx2])
fn overflow_mul_u16x16(a: u16x16, b: u16x16) mask16 {
    let o = _mm256_mulhi_epu16(yi(a), yi(b));
    return (_mm_movemask_epi8(
        _mm_packs_epi16(
            _mm256_castsi256_si128(_mm256_cmpeq_epi16(o, _mm256_setzero_si256())),
            unsafe _mm256_extracti128_si256(_mm256_cmpeq_epi16(o, _mm256_setzero_si256()), 1),
        ),
    ) as u64 & 65535 ^ 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_i32x8(a: i32x8, b: i32x8) mask8 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_add_epi32(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, r), _mm256_xor_si256(y, r));
    return (_mm256_movemask_ps(_mm256_castsi256_ps(o)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_i32x8(a: i32x8, b: i32x8) mask8 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_sub_epi32(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, y), _mm256_xor_si256(x, r));
    return (_mm256_movemask_ps(_mm256_castsi256_ps(o)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_u32x8(a: u32x8, b: u32x8) mask8 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi32(
        _mm256_xor_si256(x, _mm256_set1_epi32(-2147483648)),
        _mm256_xor_si256(_mm256_add_epi32(x, y), _mm256_set1_epi32(-2147483648)),
    );
    return (_mm256_movemask_ps(_mm256_castsi256_ps(o)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_u32x8(a: u32x8, b: u32x8) mask8 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi32(
        _mm256_xor_si256(y, _mm256_set1_epi32(-2147483648)),
        _mm256_xor_si256(x, _mm256_set1_epi32(-2147483648)),
    );
    return (_mm256_movemask_ps(_mm256_castsi256_ps(o)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_i64x4(a: i64x4, b: i64x4) mask4 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_add_epi64(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, r), _mm256_xor_si256(y, r));
    return (_mm256_movemask_pd(_mm256_castsi256_pd(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_i64x4(a: i64x4, b: i64x4) mask4 {
    let x = yi(a);
    let y = yi(b);
    let r = _mm256_sub_epi64(x, y);
    let o = _mm256_and_si256(_mm256_xor_si256(x, y), _mm256_xor_si256(x, r));
    return (_mm256_movemask_pd(_mm256_castsi256_pd(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Avx2])
fn overflow_add_u64x4(a: u64x4, b: u64x4) mask4 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi64(
        _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
        _mm256_xor_si256(_mm256_add_epi64(x, y), _mm256_set1_epi64x(-9223372036854775807 - 1)),
    );
    return (_mm256_movemask_pd(_mm256_castsi256_pd(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Avx2])
fn overflow_sub_u64x4(a: u64x4, b: u64x4) mask4 {
    let x = yi(a);
    let y = yi(b);
    let o = _mm256_cmpgt_epi64(
        _mm256_xor_si256(y, _mm256_set1_epi64x(-9223372036854775807 - 1)),
        _mm256_xor_si256(x, _mm256_set1_epi64x(-9223372036854775807 - 1)),
    );
    return (_mm256_movemask_pd(_mm256_castsi256_pd(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_i32x4(a: i32x4, n: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_sllv_epi32(xi(a), _mm_and_si128(xi(n), _mm_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_i32x4(a: i32x4, n: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_srav_epi32(xi(a), _mm_and_si128(xi(n), _mm_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_u32x4(a: u32x4, n: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_sllv_epi32(xi(a), _mm_and_si128(xi(n), _mm_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_u32x4(a: u32x4, n: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_srlv_epi32(xi(a), _mm_and_si128(xi(n), _mm_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_i64x2(a: i64x2, n: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_sllv_epi64(xi(a), _mm_and_si128(xi(n), _mm_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_u64x2(a: u64x2, n: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_sllv_epi64(xi(a), _mm_and_si128(xi(n), _mm_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_u64x2(a: u64x2, n: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_srlv_epi64(xi(a), _mm_and_si128(xi(n), _mm_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_i8x32(a: i8x32, n: i8) i8x32 {
    return yiv::<i8, 32>(
        _mm256_and_si256(
            _mm256_sll_epi16(yi(a), _mm_cvtsi32_si128(n)),
            _mm256_set1_epi8(((255u32 << n as u32) as u8) as i8),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_i8x32(a: i8x32, n: i8) i8x32 {
    let m = _mm256_set1_epi8(((128u32 >> n as u32) as u8) as i8);
    return yiv::<i8, 32>(
        _mm256_sub_epi8(
            _mm256_xor_si256(
                _mm256_and_si256(
                    _mm256_srl_epi16(yi(a), _mm_cvtsi32_si128(n)),
                    _mm256_set1_epi8(((255u32 >> n as u32) as u8) as i8),
                ),
                m,
            ),
            m,
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_u8x32(a: u8x32, n: u8) u8x32 {
    return yiv::<u8, 32>(
        _mm256_and_si256(
            _mm256_sll_epi16(yi(a), _mm_cvtsi32_si128(n)),
            _mm256_set1_epi8(((255u32 << n as u32) as u8) as i8),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_u8x32(a: u8x32, n: u8) u8x32 {
    return yiv::<u8, 32>(
        _mm256_and_si256(
            _mm256_srl_epi16(yi(a), _mm_cvtsi32_si128(n)),
            _mm256_set1_epi8(((255u32 >> n as u32) as u8) as i8),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_i16x16(a: i16x16, n: i16) i16x16 {
    return yiv::<i16, 16>(_mm256_sll_epi16(yi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_i16x16(a: i16x16, n: i16) i16x16 {
    return yiv::<i16, 16>(_mm256_sra_epi16(yi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_u16x16(a: u16x16, n: u16) u16x16 {
    return yiv::<u16, 16>(_mm256_sll_epi16(yi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_u16x16(a: u16x16, n: u16) u16x16 {
    return yiv::<u16, 16>(_mm256_srl_epi16(yi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_i32x8(a: i32x8, n: i32) i32x8 {
    return yiv::<i32, 8>(_mm256_sll_epi32(yi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_i32x8(a: i32x8, n: i32) i32x8 {
    return yiv::<i32, 8>(_mm256_sra_epi32(yi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_i32x8(a: i32x8, n: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_sllv_epi32(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_i32x8(a: i32x8, n: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_srav_epi32(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_u32x8(a: u32x8, n: u32) u32x8 {
    return yiv::<u32, 8>(_mm256_sll_epi32(yi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_u32x8(a: u32x8, n: u32) u32x8 {
    return yiv::<u32, 8>(_mm256_srl_epi32(yi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_u32x8(a: u32x8, n: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_sllv_epi32(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_u32x8(a: u32x8, n: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_srlv_epi32(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_i64x4(a: i64x4, n: i64) i64x4 {
    return yiv::<i64, 4>(_mm256_sll_epi64(yi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_i64x4_avx2(a: i64x4, n: i64) i64x4 {
    let m = _mm256_set1_epi64x((1u64 << (63 - n) as u64) as i64);
    return yiv::<i64, 4>(_mm256_sub_epi64(_mm256_xor_si256(_mm256_srl_epi64(yi(a), _mm_cvtsi32_si128(n as i32)), m), m));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_i64x4(a: i64x4, n: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_sllv_epi64(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx2])
fn shl_scalar_u64x4(a: u64x4, n: u64) u64x4 {
    return yiv::<u64, 4>(_mm256_sll_epi64(yi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx2])
fn shr_scalar_u64x4(a: u64x4, n: u64) u64x4 {
    return yiv::<u64, 4>(_mm256_srl_epi64(yi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx2])
fn wrapping_shl_u64x4(a: u64x4, n: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_sllv_epi64(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_u64x4(a: u64x4, n: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_srlv_epi64(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_i8x32_avx2(a: i8x32) i8x32 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    return yiv::<i8, 32>(c);
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_u8x32_avx2(a: u8x32) u8x32 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    return yiv::<u8, 32>(c);
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_i16x16_avx2(a: i16x16) i16x16 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    return yiv::<i16, 16>(_mm256_add_epi16(_mm256_and_si256(c, _mm256_set1_epi16(255)), _mm256_srli_epi16(c, 8)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_u16x16_avx2(a: u16x16) u16x16 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    return yiv::<u16, 16>(_mm256_add_epi16(_mm256_and_si256(c, _mm256_set1_epi16(255)), _mm256_srli_epi16(c, 8)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_i32x8_avx2(a: i32x8) i32x8 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    let h = _mm256_add_epi16(_mm256_and_si256(c, _mm256_set1_epi16(255)), _mm256_srli_epi16(c, 8));
    return yiv::<i32, 8>(_mm256_add_epi32(_mm256_and_si256(h, _mm256_set1_epi32(65535)), _mm256_srli_epi32(h, 16)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_u32x8_avx2(a: u32x8) u32x8 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    let h = _mm256_add_epi16(_mm256_and_si256(c, _mm256_set1_epi16(255)), _mm256_srli_epi16(c, 8));
    return yiv::<u32, 8>(_mm256_add_epi32(_mm256_and_si256(h, _mm256_set1_epi32(65535)), _mm256_srli_epi32(h, 16)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_i64x4_avx2(a: i64x4) i64x4 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    return yiv::<i64, 4>(_mm256_sad_epu8(c, _mm256_setzero_si256()));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx2])
fn count_ones_u64x4_avx2(a: u64x4) u64x4 {
    let x = yi(a);
    let lo = _mm256_set1_epi8(15);
    let tab = _mm256_setr_epi8(
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
        0,
        1,
        1,
        2,
        1,
        2,
        2,
        3,
        1,
        2,
        2,
        3,
        2,
        3,
        3,
        4,
    );
    let c = _mm256_add_epi8(
        _mm256_shuffle_epi8(tab, _mm256_and_si256(x, lo)),
        _mm256_shuffle_epi8(tab, _mm256_and_si256(_mm256_srli_epi16(x, 4), lo)),
    );
    return yiv::<u64, 4>(_mm256_sad_epu8(c, _mm256_setzero_si256()));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx])
fn min_f32x8(a: f32x8, b: f32x8) f32x8 {
    let x = yf(a);
    let y = yf(b);
    let r = _mm256_or_ps(
        _mm256_and_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_or_ps(x, y)),
        _mm256_andnot_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_min_ps(x, y)),
    );
    let xq = _mm256_or_ps(
        x,
        _mm256_and_ps(unsafe _mm256_cmp_ps(x, x, 3), _mm256_castsi256_ps(_mm256_set1_epi32(0x00400000))),
    );
    return yfv::<f32, 8>(
        _mm256_or_ps(
            _mm256_and_ps(unsafe _mm256_cmp_ps(y, y, 3), xq),
            _mm256_andnot_ps(unsafe _mm256_cmp_ps(y, y, 3), r),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx])
fn max_f32x8(a: f32x8, b: f32x8) f32x8 {
    let x = yf(a);
    let y = yf(b);
    let r = _mm256_or_ps(
        _mm256_and_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_and_ps(x, y)),
        _mm256_andnot_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_max_ps(x, y)),
    );
    let xq = _mm256_or_ps(
        x,
        _mm256_and_ps(unsafe _mm256_cmp_ps(x, x, 3), _mm256_castsi256_ps(_mm256_set1_epi32(0x00400000))),
    );
    return yfv::<f32, 8>(
        _mm256_or_ps(
            _mm256_and_ps(unsafe _mm256_cmp_ps(y, y, 3), xq),
            _mm256_andnot_ps(unsafe _mm256_cmp_ps(y, y, 3), r),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx])
fn minimum_f32x8(a: f32x8, b: f32x8) f32x8 {
    let x = yf(a);
    let y = yf(b);
    let r = _mm256_or_ps(
        _mm256_and_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_or_ps(x, y)),
        _mm256_andnot_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_min_ps(x, y)),
    );
    return yfv::<f32, 8>(_mm256_or_ps(r, unsafe _mm256_cmp_ps(x, y, 3)));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx])
fn maximum_f32x8(a: f32x8, b: f32x8) f32x8 {
    let x = yf(a);
    let y = yf(b);
    let r = _mm256_or_ps(
        _mm256_and_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_and_ps(x, y)),
        _mm256_andnot_ps(unsafe _mm256_cmp_ps(x, y, 0), _mm256_max_ps(x, y)),
    );
    return yfv::<f32, 8>(_mm256_or_ps(r, unsafe _mm256_cmp_ps(x, y, 3)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx])
fn min_f64x4(a: f64x4, b: f64x4) f64x4 {
    let x = yd(a);
    let y = yd(b);
    let r = _mm256_or_pd(
        _mm256_and_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_or_pd(x, y)),
        _mm256_andnot_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_min_pd(x, y)),
    );
    let xq = _mm256_or_pd(
        x,
        _mm256_and_pd(unsafe _mm256_cmp_pd(x, x, 3), _mm256_castsi256_pd(_mm256_set1_epi64x(0x0008000000000000))),
    );
    return ydv::<f64, 4>(
        _mm256_or_pd(
            _mm256_and_pd(unsafe _mm256_cmp_pd(y, y, 3), xq),
            _mm256_andnot_pd(unsafe _mm256_cmp_pd(y, y, 3), r),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx])
fn max_f64x4(a: f64x4, b: f64x4) f64x4 {
    let x = yd(a);
    let y = yd(b);
    let r = _mm256_or_pd(
        _mm256_and_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_and_pd(x, y)),
        _mm256_andnot_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_max_pd(x, y)),
    );
    let xq = _mm256_or_pd(
        x,
        _mm256_and_pd(unsafe _mm256_cmp_pd(x, x, 3), _mm256_castsi256_pd(_mm256_set1_epi64x(0x0008000000000000))),
    );
    return ydv::<f64, 4>(
        _mm256_or_pd(
            _mm256_and_pd(unsafe _mm256_cmp_pd(y, y, 3), xq),
            _mm256_andnot_pd(unsafe _mm256_cmp_pd(y, y, 3), r),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx])
fn minimum_f64x4(a: f64x4, b: f64x4) f64x4 {
    let x = yd(a);
    let y = yd(b);
    let r = _mm256_or_pd(
        _mm256_and_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_or_pd(x, y)),
        _mm256_andnot_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_min_pd(x, y)),
    );
    return ydv::<f64, 4>(_mm256_or_pd(r, unsafe _mm256_cmp_pd(x, y, 3)));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx])
fn maximum_f64x4(a: f64x4, b: f64x4) f64x4 {
    let x = yd(a);
    let y = yd(b);
    let r = _mm256_or_pd(
        _mm256_and_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_and_pd(x, y)),
        _mm256_andnot_pd(unsafe _mm256_cmp_pd(x, y, 0), _mm256_max_pd(x, y)),
    );
    return ydv::<f64, 4>(_mm256_or_pd(r, unsafe _mm256_cmp_pd(x, y, 3)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_i8x32_u8x32(a: i8x32) u8x32 {
    return yiv::<u8, 32>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_u8x32_i8x32(a: u8x32) i8x32 {
    return yiv::<i8, 32>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_i16x16_u16x16(a: i16x16) u16x16 {
    return yiv::<u16, 16>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_u16x16_i16x16(a: u16x16) i16x16 {
    return yiv::<i16, 16>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_i32x8_u32x8(a: i32x8) u32x8 {
    return yiv::<u32, 8>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_u32x8_i32x8(a: u32x8) i32x8 {
    return yiv::<i32, 8>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_i64x4_u64x4(a: i64x4) u64x4 {
    return yiv::<u64, 4>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_u64x4_i64x4(a: u64x4) i64x4 {
    return yiv::<i64, 4>(yi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_i32x8_f32x8(a: i32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_cvtepi32_ps(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_f32x8_i32x8(a: f32x8) i32x8 {
    let x = yf(a);
    let r = _mm256_cvttps_epi32(x);
    let big = _mm256_castps_si256(unsafe _mm256_cmp_ps(x, _mm256_castsi256_ps(_mm256_set1_epi32(1325400064)), 29));
    let ord = _mm256_castps_si256(unsafe _mm256_cmp_ps(x, x, 7));
    return yiv::<i32, 8>(_mm256_and_si256(_mm256_xor_si256(r, big), ord));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_f32x8_u32x8(a: f32x8) u32x8 {
    let x = _mm256_max_ps(yf(a), _mm256_setzero_ps());
    let h = _mm256_castsi256_ps(_mm256_set1_epi32(1325400064));
    let big = _mm256_castps_si256(unsafe _mm256_cmp_ps(x, h, 29));
    let lo = _mm256_cvttps_epi32(x);
    let up = _mm256_xor_si256(_mm256_cvttps_epi32(_mm256_sub_ps(x, h)), _mm256_set1_epi32(-2147483648));
    let r = _mm256_or_si256(_mm256_and_si256(big, up), _mm256_andnot_si256(big, lo));
    return yiv::<u32, 8>(
        _mm256_or_si256(
            r,
            _mm256_castps_si256(unsafe _mm256_cmp_ps(x, _mm256_castsi256_ps(_mm256_set1_epi32(1333788672)), 29)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u32x8_f32x8(a: u32x8) f32x8 {
    let x = yi(a);
    let hi = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_srli_epi32(x, 16)), _mm256_set1_ps(65536.0));
    return yfv::<f32, 8>(_mm256_add_ps(hi, _mm256_cvtepi32_ps(_mm256_and_si256(x, _mm256_set1_epi32(65535)))));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i8x16_i16x16(a: i8x16) i16x16 {
    return yiv::<i16, 16>(_mm256_cvtepi8_epi16(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i8x16_u16x16(a: i8x16) u16x16 {
    return yiv::<u16, 16>(_mm256_cvtepi8_epi16(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u8x16_i16x16(a: u8x16) i16x16 {
    return yiv::<i16, 16>(_mm256_cvtepu8_epi16(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u8x16_u16x16(a: u8x16) u16x16 {
    return yiv::<u16, 16>(_mm256_cvtepu8_epi16(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i8x8_i32x8(a: Simd<i8, 8>) i32x8 {
    return yiv::<i32, 8>(_mm256_cvtepi8_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i8x8_u32x8(a: Simd<i8, 8>) u32x8 {
    return yiv::<u32, 8>(_mm256_cvtepi8_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u8x8_i32x8(a: Simd<u8, 8>) i32x8 {
    return yiv::<i32, 8>(_mm256_cvtepu8_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u8x8_u32x8(a: Simd<u8, 8>) u32x8 {
    return yiv::<u32, 8>(_mm256_cvtepu8_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i16x8_i32x8(a: i16x8) i32x8 {
    return yiv::<i32, 8>(_mm256_cvtepi16_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i16x8_u32x8(a: i16x8) u32x8 {
    return yiv::<u32, 8>(_mm256_cvtepi16_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u16x8_i32x8(a: u16x8) i32x8 {
    return yiv::<i32, 8>(_mm256_cvtepu16_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u16x8_u32x8(a: u16x8) u32x8 {
    return yiv::<u32, 8>(_mm256_cvtepu16_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i16x4_i64x4(a: Simd<i16, 4>) i64x4 {
    return yiv::<i64, 4>(_mm256_cvtepi16_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i16x4_u64x4(a: Simd<i16, 4>) u64x4 {
    return yiv::<u64, 4>(_mm256_cvtepi16_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u16x4_i64x4(a: Simd<u16, 4>) i64x4 {
    return yiv::<i64, 4>(_mm256_cvtepu16_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u16x4_u64x4(a: Simd<u16, 4>) u64x4 {
    return yiv::<u64, 4>(_mm256_cvtepu16_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i32x4_i64x4(a: i32x4) i64x4 {
    return yiv::<i64, 4>(_mm256_cvtepi32_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i32x4_u64x4(a: i32x4) u64x4 {
    return yiv::<u64, 4>(_mm256_cvtepi32_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u32x4_i64x4(a: u32x4) i64x4 {
    return yiv::<i64, 4>(_mm256_cvtepu32_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u32x4_u64x4(a: u32x4) u64x4 {
    return yiv::<u64, 4>(_mm256_cvtepu32_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i16x16_i8x16(a: i16x16) i8x16 {
    let x = yi(a);
    let k = _mm_set1_epi16(255);
    return xiv::<i8, 16>(
        _mm_packus_epi16(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i16x16_u8x16(a: i16x16) u8x16 {
    let x = yi(a);
    let k = _mm_set1_epi16(255);
    return xiv::<u8, 16>(
        _mm_packus_epi16(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u16x16_i8x16(a: u16x16) i8x16 {
    let x = yi(a);
    let k = _mm_set1_epi16(255);
    return xiv::<i8, 16>(
        _mm_packus_epi16(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u16x16_u8x16(a: u16x16) u8x16 {
    let x = yi(a);
    let k = _mm_set1_epi16(255);
    return xiv::<u8, 16>(
        _mm_packus_epi16(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx2])
fn narrow_saturating_i16x16_i8x16(a: i16x16) i8x16 {
    let x = yi(a);
    return xiv::<i8, 16>(_mm_packs_epi16(_mm256_castsi256_si128(x), unsafe _mm256_extracti128_si256(x, 1)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx2])
fn narrow_saturating_i16x16_u8x16(a: i16x16) u8x16 {
    let x = yi(a);
    return xiv::<u8, 16>(_mm_packus_epi16(_mm256_castsi256_si128(x), unsafe _mm256_extracti128_si256(x, 1)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx2])
fn narrow_saturating_u16x16_u8x16(a: u16x16) u8x16 {
    let x = yi(a);
    return xiv::<u8, 16>(
        _mm_packus_epi16(
            _mm_min_epu16(_mm256_castsi256_si128(x), _mm_set1_epi16(255)),
            _mm_min_epu16(unsafe _mm256_extracti128_si256(x, 1), _mm_set1_epi16(255)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i32x8_i16x8(a: i32x8) i16x8 {
    let x = yi(a);
    let k = _mm_set1_epi32(65535);
    return xiv::<i16, 8>(
        _mm_packus_epi32(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i32x8_u16x8(a: i32x8) u16x8 {
    let x = yi(a);
    let k = _mm_set1_epi32(65535);
    return xiv::<u16, 8>(
        _mm_packus_epi32(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u32x8_i16x8(a: u32x8) i16x8 {
    let x = yi(a);
    let k = _mm_set1_epi32(65535);
    return xiv::<i16, 8>(
        _mm_packus_epi32(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u32x8_u16x8(a: u32x8) u16x8 {
    let x = yi(a);
    let k = _mm_set1_epi32(65535);
    return xiv::<u16, 8>(
        _mm_packus_epi32(
            _mm_and_si128(_mm256_castsi256_si128(x), k),
            _mm_and_si128(unsafe _mm256_extracti128_si256(x, 1), k),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx2])
fn narrow_saturating_i32x8_i16x8(a: i32x8) i16x8 {
    let x = yi(a);
    return xiv::<i16, 8>(_mm_packs_epi32(_mm256_castsi256_si128(x), unsafe _mm256_extracti128_si256(x, 1)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx2])
fn narrow_saturating_i32x8_u16x8(a: i32x8) u16x8 {
    let x = yi(a);
    return xiv::<u16, 8>(_mm_packus_epi32(_mm256_castsi256_si128(x), unsafe _mm256_extracti128_si256(x, 1)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx2])
fn narrow_saturating_u32x8_u16x8(a: u32x8) u16x8 {
    let x = yi(a);
    return xiv::<u16, 8>(
        _mm_packus_epi32(
            _mm_min_epu32(_mm256_castsi256_si128(x), _mm_set1_epi32(65535)),
            _mm_min_epu32(unsafe _mm256_extracti128_si256(x, 1), _mm_set1_epi32(65535)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i64x4_i32x4(a: i64x4) i32x4 {
    return xiv::<i32, 4>(
        _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(yi(a), _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_i64x4_u32x4(a: i64x4) u32x4 {
    return xiv::<u32, 4>(
        _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(yi(a), _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u64x4_i32x4(a: u64x4) i32x4 {
    return xiv::<i32, 4>(
        _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(yi(a), _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx2])
fn cast_u64x4_u32x4(a: u64x4) u32x4 {
    return xiv::<u32, 4>(
        _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(yi(a), _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_f32x4_f64x4(a: f32x4) f64x4 {
    return ydv::<f64, 4>(_mm256_cvtps_pd(xf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx])
fn cast_f64x4_f32x4(a: f64x4) f32x4 {
    return xfv::<f32, 4>(_mm256_cvtpd_ps(yd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_i32x4_avx2(p: *const i32, m: mask4, fb: i32x4) i32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    let r = unsafe _mm_maskload_epi32(p, s);
    return xiv::<i32, 4>(_mm_blendv_epi8(xi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_i32x4_avx2(p: *mut i32, m: mask4, v: i32x4) {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    unsafe _mm_maskstore_epi32(p, s, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_u32x4_avx2(p: *const u32, m: mask4, fb: u32x4) u32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    let r = unsafe _mm_maskload_epi32(p as *const i32, s);
    return xiv::<u32, 4>(_mm_blendv_epi8(xi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_u32x4_avx2(p: *mut u32, m: mask4, v: u32x4) {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    unsafe _mm_maskstore_epi32(p as *mut i32, s, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_i64x2_avx2(p: *const i64, m: mask2, fb: i64x2) i64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    let r = unsafe _mm_maskload_epi64(vc(p), s);
    return xiv::<i64, 2>(_mm_blendv_epi8(xi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_i64x2_avx2(p: *mut i64, m: mask2, v: i64x2) {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    unsafe _mm_maskstore_epi64(vm(p), s, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_u64x2_avx2(p: *const u64, m: mask2, fb: u64x2) u64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    let r = unsafe _mm_maskload_epi64(vc(p), s);
    return xiv::<u64, 2>(_mm_blendv_epi8(xi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_u64x2_avx2(p: *mut u64, m: mask2, v: u64x2) {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    unsafe _mm_maskstore_epi64(vm(p), s, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_f32x4_avx2(p: *const f32, m: mask4, fb: f32x4) f32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    let r = unsafe _mm_maskload_ps(p, s);
    return xfv::<f32, 4>(_mm_blendv_ps(xf(fb), r, _mm_castsi128_ps(s)));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_f32x4_avx2(p: *mut f32, m: mask4, v: f32x4) {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    unsafe _mm_maskstore_ps(p, s, xf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_f64x2_avx2(p: *const f64, m: mask2, fb: f64x2) f64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    let r = unsafe _mm_maskload_pd(p, s);
    return xdv::<f64, 2>(_mm_blendv_pd(xd(fb), r, _mm_castsi128_pd(s)));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_f64x2_avx2(p: *mut f64, m: mask2, v: f64x2) {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    unsafe _mm_maskstore_pd(p, s, xd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_i32x8_avx2(p: *const i32, m: mask8, fb: i32x8) i32x8 {
    let b = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    let s = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((m as u64) as i32), b), b);
    let r = unsafe _mm256_maskload_epi32(p, s);
    return yiv::<i32, 8>(_mm256_blendv_epi8(yi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_i32x8_avx2(p: *mut i32, m: mask8, v: i32x8) {
    let b = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    let s = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((m as u64) as i32), b), b);
    unsafe _mm256_maskstore_epi32(p, s, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_u32x8_avx2(p: *const u32, m: mask8, fb: u32x8) u32x8 {
    let b = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    let s = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((m as u64) as i32), b), b);
    let r = unsafe _mm256_maskload_epi32(p as *const i32, s);
    return yiv::<u32, 8>(_mm256_blendv_epi8(yi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_u32x8_avx2(p: *mut u32, m: mask8, v: u32x8) {
    let b = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    let s = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((m as u64) as i32), b), b);
    unsafe _mm256_maskstore_epi32(p as *mut i32, s, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_i64x4_avx2(p: *const i64, m: mask4, fb: i64x4) i64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    let r = unsafe _mm256_maskload_epi64(vc(p), s);
    return yiv::<i64, 4>(_mm256_blendv_epi8(yi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_i64x4_avx2(p: *mut i64, m: mask4, v: i64x4) {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    unsafe _mm256_maskstore_epi64(vm(p), s, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_u64x4_avx2(p: *const u64, m: mask4, fb: u64x4) u64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    let r = unsafe _mm256_maskload_epi64(vc(p), s);
    return yiv::<u64, 4>(_mm256_blendv_epi8(yi(fb), r, s));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_u64x4_avx2(p: *mut u64, m: mask4, v: u64x4) {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    unsafe _mm256_maskstore_epi64(vm(p), s, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_f32x8_avx2(p: *const f32, m: mask8, fb: f32x8) f32x8 {
    let b = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    let s = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((m as u64) as i32), b), b);
    let r = unsafe _mm256_maskload_ps(p, s);
    return yfv::<f32, 8>(_mm256_blendv_ps(yf(fb), r, _mm256_castsi256_ps(s)));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_f32x8_avx2(p: *mut f32, m: mask8, v: f32x8) {
    let b = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    let s = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((m as u64) as i32), b), b);
    unsafe _mm256_maskstore_ps(p, s, yf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx2])
fn load_masked_f64x4_avx2(p: *const f64, m: mask4, fb: f64x4) f64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    let r = unsafe _mm256_maskload_pd(p, s);
    return ydv::<f64, 4>(_mm256_blendv_pd(yd(fb), r, _mm256_castsi256_pd(s)));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx2])
fn store_masked_f64x4_avx2(p: *mut f64, m: mask4, v: f64x4) {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    unsafe _mm256_maskstore_pd(p, s, yd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i32x4_u32(p: *const i32, idx: u32x4, m: mask4, fb: i32x4) i32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    return xiv::<i32, 4>(unsafe _mm256_mask_i64gather_epi32(xi(fb), p, _mm256_cvtepu32_epi64(xi(idx)), s, 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i32x8_u32(p: *const i32, idx: u32x8, m: mask8, fb: i32x8) i32x8 {
    let x = yi(idx);
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let lo = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.low_half()),
        p,
        _mm256_cvtepu32_epi64(_mm256_castsi256_si128(x)),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 & 15) as i32), b), b),
        4,
    );
    let hi = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.high_half()),
        p,
        _mm256_cvtepu32_epi64(unsafe _mm256_extracti128_si256(x, 1)),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 >> 4) as i32), b), b),
        4,
    );
    return yiv::<i32, 8>(_mm256_set_m128i(hi, lo));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i32x4_u64(p: *const i32, idx: u64x4, m: mask4, fb: i32x4) i32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    return xiv::<i32, 4>(unsafe _mm256_mask_i64gather_epi32(xi(fb), p, yi(idx), s, 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i32x8_u64(p: *const i32, idx: u64x8, m: mask8, fb: i32x8) i32x8 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let lo = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.low_half()),
        p,
        yi(idx.low_half()),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 & 15) as i32), b), b),
        4,
    );
    let hi = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.high_half()),
        p,
        yi(idx.high_half()),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 >> 4) as i32), b), b),
        4,
    );
    return yiv::<i32, 8>(_mm256_set_m128i(hi, lo));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u32x4_u32(p: *const u32, idx: u32x4, m: mask4, fb: u32x4) u32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    return xiv::<u32, 4>(
        unsafe _mm256_mask_i64gather_epi32(xi(fb), p as *const i32, _mm256_cvtepu32_epi64(xi(idx)), s, 4),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u32x8_u32(p: *const u32, idx: u32x8, m: mask8, fb: u32x8) u32x8 {
    let x = yi(idx);
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let lo = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.low_half()),
        p as *const i32,
        _mm256_cvtepu32_epi64(_mm256_castsi256_si128(x)),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 & 15) as i32), b), b),
        4,
    );
    let hi = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.high_half()),
        p as *const i32,
        _mm256_cvtepu32_epi64(unsafe _mm256_extracti128_si256(x, 1)),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 >> 4) as i32), b), b),
        4,
    );
    return yiv::<u32, 8>(_mm256_set_m128i(hi, lo));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u32x4_u64(p: *const u32, idx: u64x4, m: mask4, fb: u32x4) u32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    return xiv::<u32, 4>(unsafe _mm256_mask_i64gather_epi32(xi(fb), p as *const i32, yi(idx), s, 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u32x8_u64(p: *const u32, idx: u64x8, m: mask8, fb: u32x8) u32x8 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let lo = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.low_half()),
        p as *const i32,
        yi(idx.low_half()),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 & 15) as i32), b), b),
        4,
    );
    let hi = unsafe _mm256_mask_i64gather_epi32(
        xi(fb.high_half()),
        p as *const i32,
        yi(idx.high_half()),
        _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 >> 4) as i32), b), b),
        4,
    );
    return yiv::<u32, 8>(_mm256_set_m128i(hi, lo));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f32x4_u32(p: *const f32, idx: u32x4, m: mask4, fb: f32x4) f32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    return xfv::<f32, 4>(
        unsafe _mm256_mask_i64gather_ps(xf(fb), p, _mm256_cvtepu32_epi64(xi(idx)), _mm_castsi128_ps(s), 4),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f32x8_u32(p: *const f32, idx: u32x8, m: mask8, fb: f32x8) f32x8 {
    let x = yi(idx);
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let lo = unsafe _mm256_mask_i64gather_ps(
        xf(fb.low_half()),
        p,
        _mm256_cvtepu32_epi64(_mm256_castsi256_si128(x)),
        _mm_castsi128_ps(_mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 & 15) as i32), b), b)),
        4,
    );
    let hi = unsafe _mm256_mask_i64gather_ps(
        xf(fb.high_half()),
        p,
        _mm256_cvtepu32_epi64(unsafe _mm256_extracti128_si256(x, 1)),
        _mm_castsi128_ps(_mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 >> 4) as i32), b), b)),
        4,
    );
    return yfv::<f32, 8>(_mm256_set_m128(hi, lo));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f32x4_u64(p: *const f32, idx: u64x4, m: mask4, fb: f32x4) f32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let s = _mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b);
    return xfv::<f32, 4>(unsafe _mm256_mask_i64gather_ps(xf(fb), p, yi(idx), _mm_castsi128_ps(s), 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f32x8_u64(p: *const f32, idx: u64x8, m: mask8, fb: f32x8) f32x8 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    let lo = unsafe _mm256_mask_i64gather_ps(
        xf(fb.low_half()),
        p,
        yi(idx.low_half()),
        _mm_castsi128_ps(_mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 & 15) as i32), b), b)),
        4,
    );
    let hi = unsafe _mm256_mask_i64gather_ps(
        xf(fb.high_half()),
        p,
        yi(idx.high_half()),
        _mm_castsi128_ps(_mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64 >> 4) as i32), b), b)),
        4,
    );
    return yfv::<f32, 8>(_mm256_set_m128(hi, lo));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i64x2_u32(p: *const i64, idx: Simd<u32, 2>, m: mask2, fb: i64x2) i64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    return xiv::<i64, 2>(unsafe _mm_mask_i64gather_epi64(xi(fb), vc(p), _mm_cvtepu32_epi64(xli(idx)), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i64x4_u32(p: *const i64, idx: u32x4, m: mask4, fb: i64x4) i64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    return yiv::<i64, 4>(unsafe _mm256_mask_i64gather_epi64(yi(fb), vc(p), _mm256_cvtepu32_epi64(xi(idx)), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i64x2_u64(p: *const i64, idx: u64x2, m: mask2, fb: i64x2) i64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    return xiv::<i64, 2>(unsafe _mm_mask_i64gather_epi64(xi(fb), vc(p), xi(idx), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_i64x4_u64(p: *const i64, idx: u64x4, m: mask4, fb: i64x4) i64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    return yiv::<i64, 4>(unsafe _mm256_mask_i64gather_epi64(yi(fb), vc(p), yi(idx), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u64x2_u32(p: *const u64, idx: Simd<u32, 2>, m: mask2, fb: u64x2) u64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    return xiv::<u64, 2>(unsafe _mm_mask_i64gather_epi64(xi(fb), vc(p), _mm_cvtepu32_epi64(xli(idx)), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u64x4_u32(p: *const u64, idx: u32x4, m: mask4, fb: u64x4) u64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    return yiv::<u64, 4>(unsafe _mm256_mask_i64gather_epi64(yi(fb), vc(p), _mm256_cvtepu32_epi64(xi(idx)), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u64x2_u64(p: *const u64, idx: u64x2, m: mask2, fb: u64x2) u64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    return xiv::<u64, 2>(unsafe _mm_mask_i64gather_epi64(xi(fb), vc(p), xi(idx), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_u64x4_u64(p: *const u64, idx: u64x4, m: mask4, fb: u64x4) u64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    return yiv::<u64, 4>(unsafe _mm256_mask_i64gather_epi64(yi(fb), vc(p), yi(idx), s, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f64x2_u32(p: *const f64, idx: Simd<u32, 2>, m: mask2, fb: f64x2) f64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    return xdv::<f64, 2>(unsafe _mm_mask_i64gather_pd(xd(fb), p, _mm_cvtepu32_epi64(xli(idx)), _mm_castsi128_pd(s), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f64x4_u32(p: *const f64, idx: u32x4, m: mask4, fb: f64x4) f64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    return ydv::<f64, 4>(
        unsafe _mm256_mask_i64gather_pd(yd(fb), p, _mm256_cvtepu32_epi64(xi(idx)), _mm256_castsi256_pd(s), 8),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f64x2_u64(p: *const f64, idx: u64x2, m: mask2, fb: f64x2) f64x2 {
    let b = _mm_set_epi64x(2, 1);
    let s = _mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b);
    return xdv::<f64, 2>(unsafe _mm_mask_i64gather_pd(xd(fb), p, xi(idx), _mm_castsi128_pd(s), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx2])
fn gather_f64x4_u64(p: *const f64, idx: u64x4, m: mask4, fb: f64x4) f64x4 {
    let b = _mm256_set_epi64x(8, 4, 2, 1);
    let s = _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x((m as u64) as i64), b), b);
    return ydv::<f64, 4>(unsafe _mm256_mask_i64gather_pd(yd(fb), p, yi(idx), _mm256_castsi256_pd(s), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_i64x2_avx2(a: i64x2, n: i64x2) i64x2 {
    let x = xi(a);
    let s = _mm_cmpgt_epi64(_mm_setzero_si128(), x);
    let c = _mm_and_si128(xi(n), _mm_set1_epi64x(63));
    return xiv::<i64, 2>(_mm_xor_si128(_mm_srlv_epi64(_mm_xor_si128(x, s), c), s));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_i64x4_avx2(a: i64x4, b: i64x4) u64x4 {
    let m = _mm256_cmpgt_epi64(yi(b), yi(a));
    let p = _mm256_sub_epi64(yi(a), yi(b));
    let q = _mm256_sub_epi64(yi(b), yi(a));
    return yiv::<u64, 4>(_mm256_or_si256(_mm256_and_si256(m, q), _mm256_andnot_si256(m, p)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx2])
fn abs_diff_u64x4_avx2(a: u64x4, b: u64x4) u64x4 {
    let m = _mm256_cmpgt_epi64(
        _mm256_xor_si256(yi(b), _mm256_set1_epi64x(-9223372036854775807 - 1)),
        _mm256_xor_si256(yi(a), _mm256_set1_epi64x(-9223372036854775807 - 1)),
    );
    let p = _mm256_sub_epi64(yi(a), yi(b));
    let q = _mm256_sub_epi64(yi(b), yi(a));
    return yiv::<u64, 4>(_mm256_or_si256(_mm256_and_si256(m, q), _mm256_andnot_si256(m, p)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx2])
fn wrapping_abs_i64x4_avx2(a: i64x4) i64x4 {
    let x = yi(a);
    let s = _mm256_cmpgt_epi64(_mm256_setzero_si256(), x);
    return yiv::<i64, 4>(_mm256_sub_epi64(_mm256_xor_si256(x, s), s));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx2])
fn wrapping_shr_i64x4_avx2(a: i64x4, n: i64x4) i64x4 {
    let x = yi(a);
    let s = _mm256_cmpgt_epi64(_mm256_setzero_si256(), x);
    let c = _mm256_and_si256(yi(n), _mm256_set1_epi64x(63));
    return yiv::<i64, 4>(_mm256_xor_si256(_mm256_srlv_epi64(_mm256_xor_si256(x, s), c), s));
}
