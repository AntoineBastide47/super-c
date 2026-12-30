// AVX-512 and AVX10.2 x86-64 `@simd_impl` lowerings.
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
@target_feature([cpu::Feature::Sse2])
fn xli<T: SimdElement, const N: usize>(x: Simd<T, N>) __m128i {
    return unsafe _mm_loadl_epi64(((&x) as *const Simd<T, N>) as *const __m128i_u);
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse2])
fn xliv<T: SimdElement, const N: usize>(r: __m128i) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm_storel_epi64(((&mut x) as *mut Simd<T, N>) as *mut __m128i_u, r);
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

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zf<T: SimdElement, const N: usize>(x: Simd<T, N>) __m512 {
    return unsafe _mm512_loadu_ps(&x);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zfv<T: SimdElement, const N: usize>(r: __m512) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm512_storeu_ps(&mut x, r);
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zd<T: SimdElement, const N: usize>(x: Simd<T, N>) __m512d {
    return unsafe _mm512_loadu_pd(&x);
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx512f])
fn zdv<T: SimdElement, const N: usize>(r: __m512d) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe _mm512_storeu_pd(&mut x, r);
    return x;
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_i8x64(p: *const i8) i8x64 {
    return ziv::<i8, 64>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_i8x64(p: *mut i8, v: i8x64) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_u8x64(p: *const u8) u8x64 {
    return ziv::<u8, 64>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_u8x64(p: *mut u8, v: u8x64) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_i16x32(p: *const i16) i16x32 {
    return ziv::<i16, 32>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_i16x32(p: *mut i16, v: i16x32) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_u16x32(p: *const u16) u16x32 {
    return ziv::<u16, 32>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_u16x32(p: *mut u16, v: u16x32) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_i32x16(p: *const i32) i32x16 {
    return ziv::<i32, 16>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_i32x16(p: *mut i32, v: i32x16) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_u32x16(p: *const u32) u32x16 {
    return ziv::<u32, 16>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_u32x16(p: *mut u32, v: u32x16) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_i64x8(p: *const i64) i64x8 {
    return ziv::<i64, 8>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_i64x8(p: *mut i64, v: i64x8) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_u64x8(p: *const u64) u64x8 {
    return ziv::<u64, 8>(unsafe _mm512_loadu_si512(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_u64x8(p: *mut u64, v: u64x8) {
    unsafe _mm512_storeu_si512(p, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_f32x16(p: *const f32) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_loadu_ps(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_f32x16(p: *mut f32, v: f32x16) {
    unsafe _mm512_storeu_ps(p, zf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Avx512f])
fn load_f64x8(p: *const f64) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_loadu_pd(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Avx512f])
fn store_f64x8(p: *mut f64, v: f64x8) {
    unsafe _mm512_storeu_pd(p, zd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512bw])
fn wrapping_add_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_add_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512bw])
fn wrapping_sub_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_sub_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512bw])
fn wrapping_neg_i8x64(a: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_sub_epi8(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_i8x64(a: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512bw])
fn wrapping_add_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_add_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512bw])
fn wrapping_sub_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_sub_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512bw])
fn wrapping_neg_u8x64(a: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_sub_epi8(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_u8x64(a: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512bw])
fn wrapping_add_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_add_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512bw])
fn wrapping_sub_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_sub_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512bw])
fn wrapping_neg_i16x32(a: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_sub_epi16(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_i16x32(a: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512bw])
fn wrapping_add_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_add_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512bw])
fn wrapping_sub_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_sub_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512bw])
fn wrapping_neg_u16x32(a: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_sub_epi16(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_u16x32(a: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512f])
fn wrapping_add_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_add_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512f])
fn wrapping_sub_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_sub_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512f])
fn wrapping_neg_i32x16(a: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_sub_epi32(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_i32x16(a: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512f])
fn wrapping_add_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_add_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512f])
fn wrapping_sub_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_sub_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512f])
fn wrapping_neg_u32x16(a: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_sub_epi32(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_u32x16(a: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512f])
fn wrapping_add_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_add_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512f])
fn wrapping_sub_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_sub_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512f])
fn wrapping_neg_i64x8(a: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_sub_epi64(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_i64x8(a: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Avx512f])
fn wrapping_add_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_add_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Avx512f])
fn wrapping_sub_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_sub_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Avx512f])
fn wrapping_neg_u64x8(a: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_sub_epi64(_mm512_setzero_si512(), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Avx512f])
fn and_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_and_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Avx512f])
fn or_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_or_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Avx512f])
fn xor_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_xor_si512(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Avx512f])
fn not_u64x8(a: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_xor_si512(zi(a), _mm512_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn wrapping_mul_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_mullo_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn wrapping_mul_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_mullo_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512bw])
fn wrapping_mul_i8x64(a: i8x64, b: i8x64) i8x64 {
    let x = zi(a);
    let y = zi(b);
    let ev = _mm512_and_si512(_mm512_mullo_epi16(x, y), _mm512_set1_epi16(255));
    let od = unsafe _mm512_slli_epi16(
        _mm512_mullo_epi16(unsafe _mm512_srli_epi16(x, 8), unsafe _mm512_srli_epi16(y, 8)),
        8,
    );
    return ziv::<i8, 64>(_mm512_or_si512(ev, od));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512bw])
fn wrapping_mul_u8x64(a: u8x64, b: u8x64) u8x64 {
    let x = zi(a);
    let y = zi(b);
    let ev = _mm512_and_si512(_mm512_mullo_epi16(x, y), _mm512_set1_epi16(255));
    let od = unsafe _mm512_slli_epi16(
        _mm512_mullo_epi16(unsafe _mm512_srli_epi16(x, 8), unsafe _mm512_srli_epi16(y, 8)),
        8,
    );
    return ziv::<u8, 64>(_mm512_or_si512(ev, od));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512bw])
fn wrapping_mul_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_mullo_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512bw])
fn wrapping_mul_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_mullo_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512f])
fn wrapping_mul_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_mullo_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512f])
fn wrapping_mul_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_mullo_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512dq])
fn wrapping_mul_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_mullo_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512f])
fn wrapping_mul_i64x8_avx512f(a: i64x8, b: i64x8) i64x8 {
    let x = zi(a);
    let y = zi(b);
    let lo = _mm512_mul_epu32(x, y);
    let c = _mm512_add_epi64(
        _mm512_mul_epu32(_mm512_srli_epi64(x, 32), y),
        _mm512_mul_epu32(x, _mm512_srli_epi64(y, 32)),
    );
    return ziv::<i64, 8>(_mm512_add_epi64(lo, _mm512_slli_epi64(c, 32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512dq])
fn wrapping_mul_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_mullo_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512f])
fn wrapping_mul_u64x8_avx512f(a: u64x8, b: u64x8) u64x8 {
    let x = zi(a);
    let y = zi(b);
    let lo = _mm512_mul_epu32(x, y);
    let c = _mm512_add_epi64(
        _mm512_mul_epu32(_mm512_srli_epi64(x, 32), y),
        _mm512_mul_epu32(x, _mm512_srli_epi64(y, 32)),
    );
    return ziv::<u64, 8>(_mm512_add_epi64(lo, _mm512_slli_epi64(c, 32)));
}

@arch(x86_64)
@simd_impl(simd::Op::Add, [cpu::Feature::Avx512f])
fn add_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_add_ps(zf(a), zf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Avx512f])
fn sub_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_sub_ps(zf(a), zf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Avx512f])
fn mul_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_mul_ps(zf(a), zf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Div, [cpu::Feature::Avx512f])
fn div_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_div_ps(zf(a), zf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Avx512f])
fn sqrt_f32x16(a: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_sqrt_ps(zf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Avx512f])
fn fma_f32x16(a: f32x16, b: f32x16, c: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_fmadd_ps(zf(a), zf(b), zf(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Avx512f])
fn neg_f32x16(a: f32x16) f32x16 {
    return zfv::<f32, 16>(
        _mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(zf(a)), _mm512_set1_epi32(-2147483648))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Avx512f])
fn abs_f32x16(a: f32x16) f32x16 {
    return zfv::<f32, 16>(
        _mm512_castsi512_ps(_mm512_andnot_si512(_mm512_set1_epi32(-2147483648), _mm512_castps_si512(zf(a)))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Avx512f])
fn copysign_f32x16(a: f32x16, b: f32x16) f32x16 {
    let s = _mm512_set1_epi32(-2147483648);
    return zfv::<f32, 16>(
        _mm512_castsi512_ps(
            _mm512_or_si512(
                _mm512_andnot_si512(s, _mm512_castps_si512(zf(a))),
                _mm512_and_si512(s, _mm512_castps_si512(zf(b))),
            ),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Avx512f])
fn round_even_f32x16(a: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_roundscale_ps(zf(a), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Avx512f])
fn floor_f32x16(a: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_roundscale_ps(zf(a), 9));
}

@arch(x86_64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Avx512f])
fn ceil_f32x16(a: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_roundscale_ps(zf(a), 10));
}

@arch(x86_64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Avx512f])
fn trunc_f32x16(a: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_roundscale_ps(zf(a), 11));
}

@arch(x86_64)
@simd_impl(simd::Op::Add, [cpu::Feature::Avx512f])
fn add_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_add_pd(zd(a), zd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Avx512f])
fn sub_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_sub_pd(zd(a), zd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Avx512f])
fn mul_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_mul_pd(zd(a), zd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Div, [cpu::Feature::Avx512f])
fn div_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_div_pd(zd(a), zd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Avx512f])
fn sqrt_f64x8(a: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_sqrt_pd(zd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Avx512f])
fn fma_f64x8(a: f64x8, b: f64x8, c: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_fmadd_pd(zd(a), zd(b), zd(c)));
}

@arch(x86_64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Avx512f])
fn neg_f64x8(a: f64x8) f64x8 {
    return zdv::<f64, 8>(
        _mm512_castsi512_pd(_mm512_xor_si512(_mm512_castpd_si512(zd(a)), _mm512_set1_epi64(-9223372036854775807 - 1))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Avx512f])
fn abs_f64x8(a: f64x8) f64x8 {
    return zdv::<f64, 8>(
        _mm512_castsi512_pd(
            _mm512_andnot_si512(_mm512_set1_epi64(-9223372036854775807 - 1), _mm512_castpd_si512(zd(a))),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Avx512f])
fn copysign_f64x8(a: f64x8, b: f64x8) f64x8 {
    let s = _mm512_set1_epi64(-9223372036854775807 - 1);
    return zdv::<f64, 8>(
        _mm512_castsi512_pd(
            _mm512_or_si512(
                _mm512_andnot_si512(s, _mm512_castpd_si512(zd(a))),
                _mm512_and_si512(s, _mm512_castpd_si512(zd(b))),
            ),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Avx512f])
fn round_even_f64x8(a: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_roundscale_pd(zd(a), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Avx512f])
fn floor_f64x8(a: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_roundscale_pd(zd(a), 9));
}

@arch(x86_64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Avx512f])
fn ceil_f64x8(a: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_roundscale_pd(zd(a), 10));
}

@arch(x86_64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Avx512f])
fn trunc_f64x8(a: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_roundscale_pd(zd(a), 11));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn min_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_min_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn max_i64x4(a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_max_epi64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn wrapping_abs_i64x4(a: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_abs_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn abs_diff_i64x4(a: i64x4, b: i64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_sub_epi64(_mm256_max_epi64(x, y), _mm256_min_epi64(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn min_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_min_epu64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn max_u64x4(a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_max_epu64(yi(a), yi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn abs_diff_u64x4(a: u64x4, b: u64x4) u64x4 {
    let x = yi(a);
    let y = yi(b);
    return yiv::<u64, 4>(_mm256_sub_epi64(_mm256_max_epu64(x, y), _mm256_min_epu64(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512bw])
fn min_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_min_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512bw])
fn max_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_max_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx512bw])
fn wrapping_abs_i8x64(a: i8x64) i8x64 {
    let x = zi(a);
    return ziv::<i8, 64>(_mm512_min_epu8(x, _mm512_sub_epi8(_mm512_setzero_si512(), x)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx512bw])
fn saturating_add_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_adds_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx512bw])
fn saturating_sub_i8x64(a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_subs_epi8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512bw])
fn abs_diff_i8x64(a: i8x64, b: i8x64) u8x64 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u8, 64>(_mm512_sub_epi8(_mm512_max_epi8(x, y), _mm512_min_epi8(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512bw])
fn min_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_min_epu8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512bw])
fn max_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_max_epu8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx512bw])
fn saturating_add_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_adds_epu8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx512bw])
fn saturating_sub_u8x64(a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_subs_epu8(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512bw])
fn abs_diff_u8x64(a: u8x64, b: u8x64) u8x64 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u8, 64>(_mm512_sub_epi8(_mm512_max_epu8(x, y), _mm512_min_epu8(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512bw])
fn min_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_min_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512bw])
fn max_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_max_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx512bw])
fn wrapping_abs_i16x32(a: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_abs_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx512bw])
fn saturating_add_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_adds_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx512bw])
fn saturating_sub_i16x32(a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_subs_epi16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512bw])
fn abs_diff_i16x32(a: i16x32, b: i16x32) u16x32 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u16, 32>(_mm512_sub_epi16(_mm512_max_epi16(x, y), _mm512_min_epi16(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512bw])
fn min_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_min_epu16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512bw])
fn max_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_max_epu16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Avx512bw])
fn saturating_add_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_adds_epu16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Avx512bw])
fn saturating_sub_u16x32(a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_subs_epu16(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512bw])
fn abs_diff_u16x32(a: u16x32, b: u16x32) u16x32 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u16, 32>(_mm512_sub_epi16(_mm512_max_epu16(x, y), _mm512_min_epu16(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f])
fn min_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_min_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f])
fn max_i32x16(a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_max_epi32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx512f])
fn wrapping_abs_i32x16(a: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_abs_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f])
fn abs_diff_i32x16(a: i32x16, b: i32x16) u32x16 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u32, 16>(_mm512_sub_epi32(_mm512_max_epi32(x, y), _mm512_min_epi32(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f])
fn min_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_min_epu32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f])
fn max_u32x16(a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_max_epu32(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f])
fn abs_diff_u32x16(a: u32x16, b: u32x16) u32x16 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u32, 16>(_mm512_sub_epi32(_mm512_max_epu32(x, y), _mm512_min_epu32(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f])
fn min_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_min_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f])
fn max_i64x8(a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_max_epi64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx512f])
fn wrapping_abs_i64x8(a: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_abs_epi64(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f])
fn abs_diff_i64x8(a: i64x8, b: i64x8) u64x8 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u64, 8>(_mm512_sub_epi64(_mm512_max_epi64(x, y), _mm512_min_epi64(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f])
fn min_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_min_epu64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f])
fn max_u64x8(a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_max_epu64(zi(a), zi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f])
fn abs_diff_u64x8(a: u64x8, b: u64x8) u64x8 {
    let x = zi(a);
    let y = zi(b);
    return ziv::<u64, 8>(_mm512_sub_epi64(_mm512_max_epu64(x, y), _mm512_min_epu64(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_i8x32(a: i8x32, b: i8x32) mask32 {
    return ((unsafe _mm256_cmp_epi8_mask(yi(a), yi(b), 0)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_i8x32(a: i8x32, b: i8x32) mask32 {
    return ((unsafe _mm256_cmp_epi8_mask(yi(a), yi(b), 4)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_i8x32(a: i8x32, b: i8x32) mask32 {
    return ((unsafe _mm256_cmp_epi8_mask(yi(a), yi(b), 1)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_i8x32(a: i8x32, b: i8x32) mask32 {
    return ((unsafe _mm256_cmp_epi8_mask(yi(a), yi(b), 2)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_i8x32(a: i8x32, b: i8x32) mask32 {
    return ((unsafe _mm256_cmp_epi8_mask(yi(a), yi(b), 6)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_i8x32(a: i8x32, b: i8x32) mask32 {
    return ((unsafe _mm256_cmp_epi8_mask(yi(a), yi(b), 5)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_i8x32(m: mask32, a: i8x32, b: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_mask_blend_epi8((m as u64) as u32, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_u8x32(a: u8x32, b: u8x32) mask32 {
    return ((unsafe _mm256_cmp_epu8_mask(yi(a), yi(b), 0)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_u8x32(a: u8x32, b: u8x32) mask32 {
    return ((unsafe _mm256_cmp_epu8_mask(yi(a), yi(b), 4)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_u8x32(a: u8x32, b: u8x32) mask32 {
    return ((unsafe _mm256_cmp_epu8_mask(yi(a), yi(b), 1)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_u8x32(a: u8x32, b: u8x32) mask32 {
    return ((unsafe _mm256_cmp_epu8_mask(yi(a), yi(b), 2)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_u8x32(a: u8x32, b: u8x32) mask32 {
    return ((unsafe _mm256_cmp_epu8_mask(yi(a), yi(b), 6)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_u8x32(a: u8x32, b: u8x32) mask32 {
    return ((unsafe _mm256_cmp_epu8_mask(yi(a), yi(b), 5)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_u8x32(m: mask32, a: u8x32, b: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_mask_blend_epi8((m as u64) as u32, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_i16x16(a: i16x16, b: i16x16) mask16 {
    return ((unsafe _mm256_cmp_epi16_mask(yi(a), yi(b), 0)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_i16x16(a: i16x16, b: i16x16) mask16 {
    return ((unsafe _mm256_cmp_epi16_mask(yi(a), yi(b), 4)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_i16x16(a: i16x16, b: i16x16) mask16 {
    return ((unsafe _mm256_cmp_epi16_mask(yi(a), yi(b), 1)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_i16x16(a: i16x16, b: i16x16) mask16 {
    return ((unsafe _mm256_cmp_epi16_mask(yi(a), yi(b), 2)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_i16x16(a: i16x16, b: i16x16) mask16 {
    return ((unsafe _mm256_cmp_epi16_mask(yi(a), yi(b), 6)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_i16x16(a: i16x16, b: i16x16) mask16 {
    return ((unsafe _mm256_cmp_epi16_mask(yi(a), yi(b), 5)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_i16x16(m: mask16, a: i16x16, b: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_mask_blend_epi16((m as u64) as u16, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_u16x16(a: u16x16, b: u16x16) mask16 {
    return ((unsafe _mm256_cmp_epu16_mask(yi(a), yi(b), 0)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_u16x16(a: u16x16, b: u16x16) mask16 {
    return ((unsafe _mm256_cmp_epu16_mask(yi(a), yi(b), 4)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_u16x16(a: u16x16, b: u16x16) mask16 {
    return ((unsafe _mm256_cmp_epu16_mask(yi(a), yi(b), 1)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_u16x16(a: u16x16, b: u16x16) mask16 {
    return ((unsafe _mm256_cmp_epu16_mask(yi(a), yi(b), 2)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_u16x16(a: u16x16, b: u16x16) mask16 {
    return ((unsafe _mm256_cmp_epu16_mask(yi(a), yi(b), 6)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_u16x16(a: u16x16, b: u16x16) mask16 {
    return ((unsafe _mm256_cmp_epu16_mask(yi(a), yi(b), 5)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_u16x16(m: mask16, a: u16x16, b: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_mask_blend_epi16((m as u64) as u16, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_i32x8(a: i32x8, b: i32x8) mask8 {
    return ((unsafe _mm256_cmp_epi32_mask(yi(a), yi(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_i32x8(a: i32x8, b: i32x8) mask8 {
    return ((unsafe _mm256_cmp_epi32_mask(yi(a), yi(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_i32x8(a: i32x8, b: i32x8) mask8 {
    return ((unsafe _mm256_cmp_epi32_mask(yi(a), yi(b), 1)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_i32x8(a: i32x8, b: i32x8) mask8 {
    return ((unsafe _mm256_cmp_epi32_mask(yi(a), yi(b), 2)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_i32x8(a: i32x8, b: i32x8) mask8 {
    return ((unsafe _mm256_cmp_epi32_mask(yi(a), yi(b), 6)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_i32x8(a: i32x8, b: i32x8) mask8 {
    return ((unsafe _mm256_cmp_epi32_mask(yi(a), yi(b), 5)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_i32x8(m: mask8, a: i32x8, b: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_mask_blend_epi32((m as u64) as u8, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_u32x8(a: u32x8, b: u32x8) mask8 {
    return ((unsafe _mm256_cmp_epu32_mask(yi(a), yi(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_u32x8(a: u32x8, b: u32x8) mask8 {
    return ((unsafe _mm256_cmp_epu32_mask(yi(a), yi(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_u32x8(a: u32x8, b: u32x8) mask8 {
    return ((unsafe _mm256_cmp_epu32_mask(yi(a), yi(b), 1)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_u32x8(a: u32x8, b: u32x8) mask8 {
    return ((unsafe _mm256_cmp_epu32_mask(yi(a), yi(b), 2)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_u32x8(a: u32x8, b: u32x8) mask8 {
    return ((unsafe _mm256_cmp_epu32_mask(yi(a), yi(b), 6)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_u32x8(a: u32x8, b: u32x8) mask8 {
    return ((unsafe _mm256_cmp_epu32_mask(yi(a), yi(b), 5)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_u32x8(m: mask8, a: u32x8, b: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_mask_blend_epi32((m as u64) as u8, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_i64x4(a: i64x4, b: i64x4) mask4 {
    return ((unsafe _mm256_cmp_epi64_mask(yi(a), yi(b), 0)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_i64x4(a: i64x4, b: i64x4) mask4 {
    return ((unsafe _mm256_cmp_epi64_mask(yi(a), yi(b), 4)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_i64x4(a: i64x4, b: i64x4) mask4 {
    return ((unsafe _mm256_cmp_epi64_mask(yi(a), yi(b), 1)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_i64x4(a: i64x4, b: i64x4) mask4 {
    return ((unsafe _mm256_cmp_epi64_mask(yi(a), yi(b), 2)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_i64x4(a: i64x4, b: i64x4) mask4 {
    return ((unsafe _mm256_cmp_epi64_mask(yi(a), yi(b), 6)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_i64x4(a: i64x4, b: i64x4) mask4 {
    return ((unsafe _mm256_cmp_epi64_mask(yi(a), yi(b), 5)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_i64x4(m: mask4, a: i64x4, b: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_mask_blend_epi64((m as u64) as u8, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_u64x4(a: u64x4, b: u64x4) mask4 {
    return ((unsafe _mm256_cmp_epu64_mask(yi(a), yi(b), 0)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_u64x4(a: u64x4, b: u64x4) mask4 {
    return ((unsafe _mm256_cmp_epu64_mask(yi(a), yi(b), 4)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_u64x4(a: u64x4, b: u64x4) mask4 {
    return ((unsafe _mm256_cmp_epu64_mask(yi(a), yi(b), 1)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_u64x4(a: u64x4, b: u64x4) mask4 {
    return ((unsafe _mm256_cmp_epu64_mask(yi(a), yi(b), 2)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_u64x4(a: u64x4, b: u64x4) mask4 {
    return ((unsafe _mm256_cmp_epu64_mask(yi(a), yi(b), 6)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_u64x4(a: u64x4, b: u64x4) mask4 {
    return ((unsafe _mm256_cmp_epu64_mask(yi(a), yi(b), 5)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_u64x4(m: mask4, a: u64x4, b: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_mask_blend_epi64((m as u64) as u8, yi(b), yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_f32x8(a: f32x8, b: f32x8) mask8 {
    return ((unsafe _mm256_cmp_ps_mask(yf(a), yf(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_f32x8(a: f32x8, b: f32x8) mask8 {
    return ((unsafe _mm256_cmp_ps_mask(yf(a), yf(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_f32x8(a: f32x8, b: f32x8) mask8 {
    return ((unsafe _mm256_cmp_ps_mask(yf(a), yf(b), 17)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_f32x8(a: f32x8, b: f32x8) mask8 {
    return ((unsafe _mm256_cmp_ps_mask(yf(a), yf(b), 18)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_f32x8(a: f32x8, b: f32x8) mask8 {
    return ((unsafe _mm256_cmp_ps_mask(yf(a), yf(b), 30)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_f32x8(a: f32x8, b: f32x8) mask8 {
    return ((unsafe _mm256_cmp_ps_mask(yf(a), yf(b), 29)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_f32x8(m: mask8, a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_mask_blend_ps((m as u64) as u8, yf(b), yf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_f64x4(a: f64x4, b: f64x4) mask4 {
    return ((unsafe _mm256_cmp_pd_mask(yd(a), yd(b), 0)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_f64x4(a: f64x4, b: f64x4) mask4 {
    return ((unsafe _mm256_cmp_pd_mask(yd(a), yd(b), 4)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_f64x4(a: f64x4, b: f64x4) mask4 {
    return ((unsafe _mm256_cmp_pd_mask(yd(a), yd(b), 17)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_f64x4(a: f64x4, b: f64x4) mask4 {
    return ((unsafe _mm256_cmp_pd_mask(yd(a), yd(b), 18)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_f64x4(a: f64x4, b: f64x4) mask4 {
    return ((unsafe _mm256_cmp_pd_mask(yd(a), yd(b), 30)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_f64x4(a: f64x4, b: f64x4) mask4 {
    return ((unsafe _mm256_cmp_pd_mask(yd(a), yd(b), 29)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_f64x4(m: mask4, a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_mask_blend_pd((m as u64) as u8, yd(b), yd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512bw])
fn cmp_eq_i8x64(a: i8x64, b: i8x64) mask64 {
    return (unsafe _mm512_cmp_epi8_mask(zi(a), zi(b), 0)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512bw])
fn cmp_ne_i8x64(a: i8x64, b: i8x64) mask64 {
    return (unsafe _mm512_cmp_epi8_mask(zi(a), zi(b), 4)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512bw])
fn cmp_lt_i8x64(a: i8x64, b: i8x64) mask64 {
    return (unsafe _mm512_cmp_epi8_mask(zi(a), zi(b), 1)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512bw])
fn cmp_le_i8x64(a: i8x64, b: i8x64) mask64 {
    return (unsafe _mm512_cmp_epi8_mask(zi(a), zi(b), 2)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512bw])
fn cmp_gt_i8x64(a: i8x64, b: i8x64) mask64 {
    return (unsafe _mm512_cmp_epi8_mask(zi(a), zi(b), 6)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512bw])
fn cmp_ge_i8x64(a: i8x64, b: i8x64) mask64 {
    return (unsafe _mm512_cmp_epi8_mask(zi(a), zi(b), 5)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512bw])
fn choose_i8x64(m: mask64, a: i8x64, b: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_mask_blend_epi8(m as u64, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512bw])
fn cmp_eq_u8x64(a: u8x64, b: u8x64) mask64 {
    return (unsafe _mm512_cmp_epu8_mask(zi(a), zi(b), 0)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512bw])
fn cmp_ne_u8x64(a: u8x64, b: u8x64) mask64 {
    return (unsafe _mm512_cmp_epu8_mask(zi(a), zi(b), 4)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512bw])
fn cmp_lt_u8x64(a: u8x64, b: u8x64) mask64 {
    return (unsafe _mm512_cmp_epu8_mask(zi(a), zi(b), 1)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512bw])
fn cmp_le_u8x64(a: u8x64, b: u8x64) mask64 {
    return (unsafe _mm512_cmp_epu8_mask(zi(a), zi(b), 2)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512bw])
fn cmp_gt_u8x64(a: u8x64, b: u8x64) mask64 {
    return (unsafe _mm512_cmp_epu8_mask(zi(a), zi(b), 6)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512bw])
fn cmp_ge_u8x64(a: u8x64, b: u8x64) mask64 {
    return (unsafe _mm512_cmp_epu8_mask(zi(a), zi(b), 5)) as mask64;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512bw])
fn choose_u8x64(m: mask64, a: u8x64, b: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_mask_blend_epi8(m as u64, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512bw])
fn cmp_eq_i16x32(a: i16x32, b: i16x32) mask32 {
    return ((unsafe _mm512_cmp_epi16_mask(zi(a), zi(b), 0)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512bw])
fn cmp_ne_i16x32(a: i16x32, b: i16x32) mask32 {
    return ((unsafe _mm512_cmp_epi16_mask(zi(a), zi(b), 4)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512bw])
fn cmp_lt_i16x32(a: i16x32, b: i16x32) mask32 {
    return ((unsafe _mm512_cmp_epi16_mask(zi(a), zi(b), 1)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512bw])
fn cmp_le_i16x32(a: i16x32, b: i16x32) mask32 {
    return ((unsafe _mm512_cmp_epi16_mask(zi(a), zi(b), 2)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512bw])
fn cmp_gt_i16x32(a: i16x32, b: i16x32) mask32 {
    return ((unsafe _mm512_cmp_epi16_mask(zi(a), zi(b), 6)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512bw])
fn cmp_ge_i16x32(a: i16x32, b: i16x32) mask32 {
    return ((unsafe _mm512_cmp_epi16_mask(zi(a), zi(b), 5)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512bw])
fn choose_i16x32(m: mask32, a: i16x32, b: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_mask_blend_epi16((m as u64) as u32, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512bw])
fn cmp_eq_u16x32(a: u16x32, b: u16x32) mask32 {
    return ((unsafe _mm512_cmp_epu16_mask(zi(a), zi(b), 0)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512bw])
fn cmp_ne_u16x32(a: u16x32, b: u16x32) mask32 {
    return ((unsafe _mm512_cmp_epu16_mask(zi(a), zi(b), 4)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512bw])
fn cmp_lt_u16x32(a: u16x32, b: u16x32) mask32 {
    return ((unsafe _mm512_cmp_epu16_mask(zi(a), zi(b), 1)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512bw])
fn cmp_le_u16x32(a: u16x32, b: u16x32) mask32 {
    return ((unsafe _mm512_cmp_epu16_mask(zi(a), zi(b), 2)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512bw])
fn cmp_gt_u16x32(a: u16x32, b: u16x32) mask32 {
    return ((unsafe _mm512_cmp_epu16_mask(zi(a), zi(b), 6)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512bw])
fn cmp_ge_u16x32(a: u16x32, b: u16x32) mask32 {
    return ((unsafe _mm512_cmp_epu16_mask(zi(a), zi(b), 5)) as u64) as mask32;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512bw])
fn choose_u16x32(m: mask32, a: u16x32, b: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_mask_blend_epi16((m as u64) as u32, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f])
fn cmp_eq_i32x16(a: i32x16, b: i32x16) mask16 {
    return ((unsafe _mm512_cmp_epi32_mask(zi(a), zi(b), 0)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f])
fn cmp_ne_i32x16(a: i32x16, b: i32x16) mask16 {
    return ((unsafe _mm512_cmp_epi32_mask(zi(a), zi(b), 4)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f])
fn cmp_lt_i32x16(a: i32x16, b: i32x16) mask16 {
    return ((unsafe _mm512_cmp_epi32_mask(zi(a), zi(b), 1)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f])
fn cmp_le_i32x16(a: i32x16, b: i32x16) mask16 {
    return ((unsafe _mm512_cmp_epi32_mask(zi(a), zi(b), 2)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f])
fn cmp_gt_i32x16(a: i32x16, b: i32x16) mask16 {
    return ((unsafe _mm512_cmp_epi32_mask(zi(a), zi(b), 6)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f])
fn cmp_ge_i32x16(a: i32x16, b: i32x16) mask16 {
    return ((unsafe _mm512_cmp_epi32_mask(zi(a), zi(b), 5)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f])
fn choose_i32x16(m: mask16, a: i32x16, b: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_mask_blend_epi32((m as u64) as u16, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f])
fn cmp_eq_u32x16(a: u32x16, b: u32x16) mask16 {
    return ((unsafe _mm512_cmp_epu32_mask(zi(a), zi(b), 0)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f])
fn cmp_ne_u32x16(a: u32x16, b: u32x16) mask16 {
    return ((unsafe _mm512_cmp_epu32_mask(zi(a), zi(b), 4)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f])
fn cmp_lt_u32x16(a: u32x16, b: u32x16) mask16 {
    return ((unsafe _mm512_cmp_epu32_mask(zi(a), zi(b), 1)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f])
fn cmp_le_u32x16(a: u32x16, b: u32x16) mask16 {
    return ((unsafe _mm512_cmp_epu32_mask(zi(a), zi(b), 2)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f])
fn cmp_gt_u32x16(a: u32x16, b: u32x16) mask16 {
    return ((unsafe _mm512_cmp_epu32_mask(zi(a), zi(b), 6)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f])
fn cmp_ge_u32x16(a: u32x16, b: u32x16) mask16 {
    return ((unsafe _mm512_cmp_epu32_mask(zi(a), zi(b), 5)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f])
fn choose_u32x16(m: mask16, a: u32x16, b: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_mask_blend_epi32((m as u64) as u16, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f])
fn cmp_eq_i64x8(a: i64x8, b: i64x8) mask8 {
    return ((unsafe _mm512_cmp_epi64_mask(zi(a), zi(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f])
fn cmp_ne_i64x8(a: i64x8, b: i64x8) mask8 {
    return ((unsafe _mm512_cmp_epi64_mask(zi(a), zi(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f])
fn cmp_lt_i64x8(a: i64x8, b: i64x8) mask8 {
    return ((unsafe _mm512_cmp_epi64_mask(zi(a), zi(b), 1)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f])
fn cmp_le_i64x8(a: i64x8, b: i64x8) mask8 {
    return ((unsafe _mm512_cmp_epi64_mask(zi(a), zi(b), 2)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f])
fn cmp_gt_i64x8(a: i64x8, b: i64x8) mask8 {
    return ((unsafe _mm512_cmp_epi64_mask(zi(a), zi(b), 6)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f])
fn cmp_ge_i64x8(a: i64x8, b: i64x8) mask8 {
    return ((unsafe _mm512_cmp_epi64_mask(zi(a), zi(b), 5)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f])
fn choose_i64x8(m: mask8, a: i64x8, b: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_mask_blend_epi64((m as u64) as u8, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f])
fn cmp_eq_u64x8(a: u64x8, b: u64x8) mask8 {
    return ((unsafe _mm512_cmp_epu64_mask(zi(a), zi(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f])
fn cmp_ne_u64x8(a: u64x8, b: u64x8) mask8 {
    return ((unsafe _mm512_cmp_epu64_mask(zi(a), zi(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f])
fn cmp_lt_u64x8(a: u64x8, b: u64x8) mask8 {
    return ((unsafe _mm512_cmp_epu64_mask(zi(a), zi(b), 1)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f])
fn cmp_le_u64x8(a: u64x8, b: u64x8) mask8 {
    return ((unsafe _mm512_cmp_epu64_mask(zi(a), zi(b), 2)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f])
fn cmp_gt_u64x8(a: u64x8, b: u64x8) mask8 {
    return ((unsafe _mm512_cmp_epu64_mask(zi(a), zi(b), 6)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f])
fn cmp_ge_u64x8(a: u64x8, b: u64x8) mask8 {
    return ((unsafe _mm512_cmp_epu64_mask(zi(a), zi(b), 5)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f])
fn choose_u64x8(m: mask8, a: u64x8, b: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_mask_blend_epi64((m as u64) as u8, zi(b), zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f])
fn cmp_eq_f32x16(a: f32x16, b: f32x16) mask16 {
    return ((unsafe _mm512_cmp_ps_mask(zf(a), zf(b), 0)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f])
fn cmp_ne_f32x16(a: f32x16, b: f32x16) mask16 {
    return ((unsafe _mm512_cmp_ps_mask(zf(a), zf(b), 4)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f])
fn cmp_lt_f32x16(a: f32x16, b: f32x16) mask16 {
    return ((unsafe _mm512_cmp_ps_mask(zf(a), zf(b), 17)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f])
fn cmp_le_f32x16(a: f32x16, b: f32x16) mask16 {
    return ((unsafe _mm512_cmp_ps_mask(zf(a), zf(b), 18)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f])
fn cmp_gt_f32x16(a: f32x16, b: f32x16) mask16 {
    return ((unsafe _mm512_cmp_ps_mask(zf(a), zf(b), 30)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f])
fn cmp_ge_f32x16(a: f32x16, b: f32x16) mask16 {
    return ((unsafe _mm512_cmp_ps_mask(zf(a), zf(b), 29)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f])
fn choose_f32x16(m: mask16, a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_mask_blend_ps((m as u64) as u16, zf(b), zf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f])
fn cmp_eq_f64x8(a: f64x8, b: f64x8) mask8 {
    return ((unsafe _mm512_cmp_pd_mask(zd(a), zd(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f])
fn cmp_ne_f64x8(a: f64x8, b: f64x8) mask8 {
    return ((unsafe _mm512_cmp_pd_mask(zd(a), zd(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f])
fn cmp_lt_f64x8(a: f64x8, b: f64x8) mask8 {
    return ((unsafe _mm512_cmp_pd_mask(zd(a), zd(b), 17)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f])
fn cmp_le_f64x8(a: f64x8, b: f64x8) mask8 {
    return ((unsafe _mm512_cmp_pd_mask(zd(a), zd(b), 18)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f])
fn cmp_gt_f64x8(a: f64x8, b: f64x8) mask8 {
    return ((unsafe _mm512_cmp_pd_mask(zd(a), zd(b), 30)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f])
fn cmp_ge_f64x8(a: f64x8, b: f64x8) mask8 {
    return ((unsafe _mm512_cmp_pd_mask(zd(a), zd(b), 29)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f])
fn choose_f64x8(m: mask8, a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_mask_blend_pd((m as u64) as u8, zd(b), zd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shl_i16x16(a: i16x16, n: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_sllv_epi16(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shr_i16x16(a: i16x16, n: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_srav_epi16(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shl_u16x16(a: u16x16, n: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_sllv_epi16(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shr_u16x16(a: u16x16, n: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_srlv_epi16(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_i32x8(a: i32x8, n: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_rolv_epi32(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_i32x8(a: i32x8, n: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_rorv_epi32(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_u32x8(a: u32x8, n: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_rolv_epi32(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_u32x8(a: u32x8, n: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_rorv_epi32(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn shr_scalar_i64x4(a: i64x4, n: i64) i64x4 {
    return yiv::<i64, 4>(_mm256_sra_epi64(yi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn wrapping_shr_i64x4(a: i64x4, n: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_srav_epi64(yi(a), _mm256_and_si256(yi(n), _mm256_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_i64x4(a: i64x4, n: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_rolv_epi64(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_i64x4(a: i64x4, n: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_rorv_epi64(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_u64x4(a: u64x4, n: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_rolv_epi64(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_u64x4(a: u64x4, n: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_rorv_epi64(yi(a), yi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512bw])
fn shl_scalar_i8x64(a: i8x64, n: i8) i8x64 {
    return ziv::<i8, 64>(
        _mm512_and_si512(
            _mm512_sll_epi16(zi(a), _mm_cvtsi32_si128(n)),
            _mm512_set1_epi8(((255u32 << n as u32) as u8) as i8),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512bw])
fn shr_scalar_i8x64(a: i8x64, n: i8) i8x64 {
    let m = _mm512_set1_epi8(((128u32 >> n as u32) as u8) as i8);
    return ziv::<i8, 64>(
        _mm512_sub_epi8(
            _mm512_xor_si512(
                _mm512_and_si512(
                    _mm512_srl_epi16(zi(a), _mm_cvtsi32_si128(n)),
                    _mm512_set1_epi8(((255u32 >> n as u32) as u8) as i8),
                ),
                m,
            ),
            m,
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512bw])
fn shl_scalar_u8x64(a: u8x64, n: u8) u8x64 {
    return ziv::<u8, 64>(
        _mm512_and_si512(
            _mm512_sll_epi16(zi(a), _mm_cvtsi32_si128(n)),
            _mm512_set1_epi8(((255u32 << n as u32) as u8) as i8),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512bw])
fn shr_scalar_u8x64(a: u8x64, n: u8) u8x64 {
    return ziv::<u8, 64>(
        _mm512_and_si512(
            _mm512_srl_epi16(zi(a), _mm_cvtsi32_si128(n)),
            _mm512_set1_epi8(((255u32 >> n as u32) as u8) as i8),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512bw])
fn shl_scalar_i16x32(a: i16x32, n: i16) i16x32 {
    return ziv::<i16, 32>(_mm512_sll_epi16(zi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512bw])
fn shr_scalar_i16x32(a: i16x32, n: i16) i16x32 {
    return ziv::<i16, 32>(_mm512_sra_epi16(zi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512bw])
fn wrapping_shl_i16x32(a: i16x32, n: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_sllv_epi16(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512bw])
fn wrapping_shr_i16x32(a: i16x32, n: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_srav_epi16(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512bw])
fn shl_scalar_u16x32(a: u16x32, n: u16) u16x32 {
    return ziv::<u16, 32>(_mm512_sll_epi16(zi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512bw])
fn shr_scalar_u16x32(a: u16x32, n: u16) u16x32 {
    return ziv::<u16, 32>(_mm512_srl_epi16(zi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512bw])
fn wrapping_shl_u16x32(a: u16x32, n: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_sllv_epi16(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512bw])
fn wrapping_shr_u16x32(a: u16x32, n: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_srlv_epi16(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512f])
fn shl_scalar_i32x16(a: i32x16, n: i32) i32x16 {
    return ziv::<i32, 16>(_mm512_sll_epi32(zi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512f])
fn shr_scalar_i32x16(a: i32x16, n: i32) i32x16 {
    return ziv::<i32, 16>(_mm512_sra_epi32(zi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512f])
fn wrapping_shl_i32x16(a: i32x16, n: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_sllv_epi32(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512f])
fn wrapping_shr_i32x16(a: i32x16, n: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_srav_epi32(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f])
fn rotate_left_i32x16(a: i32x16, n: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_rolv_epi32(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f])
fn rotate_right_i32x16(a: i32x16, n: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_rorv_epi32(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512f])
fn shl_scalar_u32x16(a: u32x16, n: u32) u32x16 {
    return ziv::<u32, 16>(_mm512_sll_epi32(zi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512f])
fn shr_scalar_u32x16(a: u32x16, n: u32) u32x16 {
    return ziv::<u32, 16>(_mm512_srl_epi32(zi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512f])
fn wrapping_shl_u32x16(a: u32x16, n: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_sllv_epi32(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512f])
fn wrapping_shr_u32x16(a: u32x16, n: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_srlv_epi32(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi32(31))));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f])
fn rotate_left_u32x16(a: u32x16, n: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_rolv_epi32(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f])
fn rotate_right_u32x16(a: u32x16, n: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_rorv_epi32(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512f])
fn shl_scalar_i64x8(a: i64x8, n: i64) i64x8 {
    return ziv::<i64, 8>(_mm512_sll_epi64(zi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512f])
fn shr_scalar_i64x8(a: i64x8, n: i64) i64x8 {
    return ziv::<i64, 8>(_mm512_sra_epi64(zi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512f])
fn wrapping_shl_i64x8(a: i64x8, n: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_sllv_epi64(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi64(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512f])
fn wrapping_shr_i64x8(a: i64x8, n: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_srav_epi64(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi64(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f])
fn rotate_left_i64x8(a: i64x8, n: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_rolv_epi64(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f])
fn rotate_right_i64x8(a: i64x8, n: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_rorv_epi64(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Avx512f])
fn shl_scalar_u64x8(a: u64x8, n: u64) u64x8 {
    return ziv::<u64, 8>(_mm512_sll_epi64(zi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512f])
fn shr_scalar_u64x8(a: u64x8, n: u64) u64x8 {
    return ziv::<u64, 8>(_mm512_srl_epi64(zi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512f])
fn wrapping_shl_u64x8(a: u64x8, n: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_sllv_epi64(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi64(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512f])
fn wrapping_shr_u64x8(a: u64x8, n: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_srlv_epi64(zi(a), _mm512_and_si512(zi(n), _mm512_set1_epi64(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f])
fn rotate_left_u64x8(a: u64x8, n: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_rolv_epi64(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f])
fn rotate_right_u64x8(a: u64x8, n: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_rorv_epi64(zi(a), zi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_i8x32(a: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_popcnt_epi8(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_u8x32(a: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_popcnt_epi8(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_i16x16(a: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_popcnt_epi16(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_u16x16(a: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_popcnt_epi16(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_i32x8(a: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_popcnt_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_i32x8(a: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_lzcnt_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_u32x8(a: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_popcnt_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_u32x8(a: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_lzcnt_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_i64x4(a: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_popcnt_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_i64x4(a: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_lzcnt_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_u64x4(a: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_popcnt_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_u64x4(a: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_lzcnt_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg])
fn count_ones_i8x64(a: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_popcnt_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg])
fn count_ones_u8x64(a: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_popcnt_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg])
fn count_ones_i16x32(a: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_popcnt_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg])
fn count_ones_u16x32(a: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_popcnt_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq])
fn count_ones_i32x16(a: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_popcnt_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd])
fn leading_zeros_i32x16(a: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_lzcnt_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq])
fn count_ones_u32x16(a: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_popcnt_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd])
fn leading_zeros_u32x16(a: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_lzcnt_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq])
fn count_ones_i64x8(a: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_popcnt_epi64(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd])
fn leading_zeros_i64x8(a: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_lzcnt_epi64(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq])
fn count_ones_u64x8(a: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_popcnt_epi64(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd])
fn leading_zeros_u64x8(a: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_lzcnt_epi64(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f])
fn min_f32x16(a: f32x16, b: f32x16) f32x16 {
    let x = zf(a);
    let y = zf(b);
    let z = _mm512_castsi512_ps(_mm512_or_si512(_mm512_castps_si512(x), _mm512_castps_si512(y)));
    let r = _mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(x, y, 0), _mm512_min_ps(x, y), z);
    let xq = _mm512_castsi512_ps(
        _mm512_mask_or_epi32(
            _mm512_castps_si512(x),
            unsafe _mm512_cmp_ps_mask(x, x, 3),
            _mm512_castps_si512(x),
            _mm512_set1_epi32(0x00400000),
        ),
    );
    return zfv::<f32, 16>(_mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(y, y, 3), r, xq));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f])
fn max_f32x16(a: f32x16, b: f32x16) f32x16 {
    let x = zf(a);
    let y = zf(b);
    let z = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(x), _mm512_castps_si512(y)));
    let r = _mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(x, y, 0), _mm512_max_ps(x, y), z);
    let xq = _mm512_castsi512_ps(
        _mm512_mask_or_epi32(
            _mm512_castps_si512(x),
            unsafe _mm512_cmp_ps_mask(x, x, 3),
            _mm512_castps_si512(x),
            _mm512_set1_epi32(0x00400000),
        ),
    );
    return zfv::<f32, 16>(_mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(y, y, 3), r, xq));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx512f])
fn minimum_f32x16(a: f32x16, b: f32x16) f32x16 {
    let x = zf(a);
    let y = zf(b);
    let z = _mm512_castsi512_ps(_mm512_or_si512(_mm512_castps_si512(x), _mm512_castps_si512(y)));
    let r = _mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(x, y, 0), _mm512_min_ps(x, y), z);
    return zfv::<f32, 16>(
        _mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(x, y, 3), r, _mm512_castsi512_ps(_mm512_set1_epi32(-1))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx512f])
fn maximum_f32x16(a: f32x16, b: f32x16) f32x16 {
    let x = zf(a);
    let y = zf(b);
    let z = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(x), _mm512_castps_si512(y)));
    let r = _mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(x, y, 0), _mm512_max_ps(x, y), z);
    return zfv::<f32, 16>(
        _mm512_mask_blend_ps(unsafe _mm512_cmp_ps_mask(x, y, 3), r, _mm512_castsi512_ps(_mm512_set1_epi32(-1))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f])
fn min_f64x8(a: f64x8, b: f64x8) f64x8 {
    let x = zd(a);
    let y = zd(b);
    let z = _mm512_castsi512_pd(_mm512_or_si512(_mm512_castpd_si512(x), _mm512_castpd_si512(y)));
    let r = _mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(x, y, 0), _mm512_min_pd(x, y), z);
    let xq = _mm512_castsi512_pd(
        _mm512_mask_or_epi64(
            _mm512_castpd_si512(x),
            unsafe _mm512_cmp_pd_mask(x, x, 3),
            _mm512_castpd_si512(x),
            _mm512_set1_epi64(0x0008000000000000),
        ),
    );
    return zdv::<f64, 8>(_mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(y, y, 3), r, xq));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f])
fn max_f64x8(a: f64x8, b: f64x8) f64x8 {
    let x = zd(a);
    let y = zd(b);
    let z = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(x), _mm512_castpd_si512(y)));
    let r = _mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(x, y, 0), _mm512_max_pd(x, y), z);
    let xq = _mm512_castsi512_pd(
        _mm512_mask_or_epi64(
            _mm512_castpd_si512(x),
            unsafe _mm512_cmp_pd_mask(x, x, 3),
            _mm512_castpd_si512(x),
            _mm512_set1_epi64(0x0008000000000000),
        ),
    );
    return zdv::<f64, 8>(_mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(y, y, 3), r, xq));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx512f])
fn minimum_f64x8(a: f64x8, b: f64x8) f64x8 {
    let x = zd(a);
    let y = zd(b);
    let z = _mm512_castsi512_pd(_mm512_or_si512(_mm512_castpd_si512(x), _mm512_castpd_si512(y)));
    let r = _mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(x, y, 0), _mm512_min_pd(x, y), z);
    return zdv::<f64, 8>(
        _mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(x, y, 3), r, _mm512_castsi512_pd(_mm512_set1_epi64(-1))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx512f])
fn maximum_f64x8(a: f64x8, b: f64x8) f64x8 {
    let x = zd(a);
    let y = zd(b);
    let z = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(x), _mm512_castpd_si512(y)));
    let r = _mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(x, y, 0), _mm512_max_pd(x, y), z);
    return zdv::<f64, 8>(
        _mm512_mask_blend_pd(unsafe _mm512_cmp_pd_mask(x, y, 3), r, _mm512_castsi512_pd(_mm512_set1_epi64(-1))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cast_u32x8_f32x8_avx512vl(a: u32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_cvtepu32_ps(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn cast_i64x4_f64x4(a: i64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_cvtepi64_pd(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn cast_u64x4_f64x4(a: u64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_cvtepu64_pd(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i8x64_u8x64(a: i8x64) u8x64 {
    return ziv::<u8, 64>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u8x64_i8x64(a: u8x64) i8x64 {
    return ziv::<i8, 64>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i16x32_u16x32(a: i16x32) u16x32 {
    return ziv::<u16, 32>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u16x32_i16x32(a: u16x32) i16x32 {
    return ziv::<i16, 32>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x16_u32x16(a: i32x16) u32x16 {
    return ziv::<u32, 16>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x16_i32x16(a: u32x16) i32x16 {
    return ziv::<i32, 16>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i64x8_u64x8(a: i64x8) u64x8 {
    return ziv::<u64, 8>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u64x8_i64x8(a: u64x8) i64x8 {
    return ziv::<i64, 8>(zi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x16_f32x16(a: i32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_cvtepi32_ps(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x16_f32x16(a: u32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_cvtepu32_ps(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_f32x16_i32x16(a: f32x16) i32x16 {
    let x = zf(a);
    let r = _mm512_cvttps_epi32(x);
    let r1 = _mm512_mask_mov_epi32(
        r,
        unsafe _mm512_cmp_ps_mask(x, _mm512_castsi512_ps(_mm512_set1_epi32(1325400064)), 29),
        _mm512_set1_epi32(2147483647),
    );
    return ziv::<i32, 16>(_mm512_maskz_mov_epi32(unsafe _mm512_cmp_ps_mask(x, x, 7), r1));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_f32x16_u32x16(a: f32x16) u32x16 {
    let x = zf(a);
    let r = _mm512_cvttps_epu32(x);
    let r1 = _mm512_mask_mov_epi32(
        r,
        unsafe _mm512_cmp_ps_mask(x, _mm512_castsi512_ps(_mm512_set1_epi32(1333788672)), 29),
        _mm512_set1_epi32(-1),
    );
    let r2 = _mm512_mask_mov_epi32(r1, unsafe _mm512_cmp_ps_mask(x, _mm512_setzero_ps(), 17), _mm512_set1_epi32(0));
    return ziv::<u32, 16>(_mm512_maskz_mov_epi32(unsafe _mm512_cmp_ps_mask(x, x, 7), r2));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512dq])
fn cast_i64x8_f64x8(a: i64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_cvtepi64_pd(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512dq])
fn cast_u64x8_f64x8(a: u64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_cvtepu64_pd(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_i8x32_i16x32(a: i8x32) i16x32 {
    return ziv::<i16, 32>(_mm512_cvtepi8_epi16(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_i8x32_u16x32(a: i8x32) u16x32 {
    return ziv::<u16, 32>(_mm512_cvtepi8_epi16(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_u8x32_i16x32(a: u8x32) i16x32 {
    return ziv::<i16, 32>(_mm512_cvtepu8_epi16(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_u8x32_u16x32(a: u8x32) u16x32 {
    return ziv::<u16, 32>(_mm512_cvtepu8_epi16(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i8x16_i32x16(a: i8x16) i32x16 {
    return ziv::<i32, 16>(_mm512_cvtepi8_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i8x16_u32x16(a: i8x16) u32x16 {
    return ziv::<u32, 16>(_mm512_cvtepi8_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u8x16_i32x16(a: u8x16) i32x16 {
    return ziv::<i32, 16>(_mm512_cvtepu8_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u8x16_u32x16(a: u8x16) u32x16 {
    return ziv::<u32, 16>(_mm512_cvtepu8_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i8x8_i64x8(a: Simd<i8, 8>) i64x8 {
    return ziv::<i64, 8>(_mm512_cvtepi8_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i8x8_u64x8(a: Simd<i8, 8>) u64x8 {
    return ziv::<u64, 8>(_mm512_cvtepi8_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u8x8_i64x8(a: Simd<u8, 8>) i64x8 {
    return ziv::<i64, 8>(_mm512_cvtepu8_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u8x8_u64x8(a: Simd<u8, 8>) u64x8 {
    return ziv::<u64, 8>(_mm512_cvtepu8_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i16x16_i32x16(a: i16x16) i32x16 {
    return ziv::<i32, 16>(_mm512_cvtepi16_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i16x16_u32x16(a: i16x16) u32x16 {
    return ziv::<u32, 16>(_mm512_cvtepi16_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u16x16_i32x16(a: u16x16) i32x16 {
    return ziv::<i32, 16>(_mm512_cvtepu16_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u16x16_u32x16(a: u16x16) u32x16 {
    return ziv::<u32, 16>(_mm512_cvtepu16_epi32(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i16x8_i64x8(a: i16x8) i64x8 {
    return ziv::<i64, 8>(_mm512_cvtepi16_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i16x8_u64x8(a: i16x8) u64x8 {
    return ziv::<u64, 8>(_mm512_cvtepi16_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u16x8_i64x8(a: u16x8) i64x8 {
    return ziv::<i64, 8>(_mm512_cvtepu16_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u16x8_u64x8(a: u16x8) u64x8 {
    return ziv::<u64, 8>(_mm512_cvtepu16_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x8_i64x8(a: i32x8) i64x8 {
    return ziv::<i64, 8>(_mm512_cvtepi32_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x8_u64x8(a: i32x8) u64x8 {
    return ziv::<u64, 8>(_mm512_cvtepi32_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x8_i64x8(a: u32x8) i64x8 {
    return ziv::<i64, 8>(_mm512_cvtepu32_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x8_u64x8(a: u32x8) u64x8 {
    return ziv::<u64, 8>(_mm512_cvtepu32_epi64(yi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_i16x32_i8x32(a: i16x32) i8x32 {
    return yiv::<i8, 32>(_mm512_cvtepi16_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512bw])
fn narrow_saturating_i16x32_i8x32(a: i16x32) i8x32 {
    return yiv::<i8, 32>(_mm512_cvtsepi16_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_i16x32_u8x32(a: i16x32) u8x32 {
    return yiv::<u8, 32>(_mm512_cvtepi16_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_u16x32_i8x32(a: u16x32) i8x32 {
    return yiv::<i8, 32>(_mm512_cvtepi16_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512bw])
fn cast_u16x32_u8x32(a: u16x32) u8x32 {
    return yiv::<u8, 32>(_mm512_cvtepi16_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512bw])
fn narrow_saturating_u16x32_u8x32(a: u16x32) u8x32 {
    return yiv::<u8, 32>(_mm512_cvtusepi16_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x16_i8x16(a: i32x16) i8x16 {
    return xiv::<i8, 16>(_mm512_cvtepi32_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_i32x16_i8x16(a: i32x16) i8x16 {
    return xiv::<i8, 16>(_mm512_cvtsepi32_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x16_u8x16(a: i32x16) u8x16 {
    return xiv::<u8, 16>(_mm512_cvtepi32_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x16_i8x16(a: u32x16) i8x16 {
    return xiv::<i8, 16>(_mm512_cvtepi32_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x16_u8x16(a: u32x16) u8x16 {
    return xiv::<u8, 16>(_mm512_cvtepi32_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_u32x16_u8x16(a: u32x16) u8x16 {
    return xiv::<u8, 16>(_mm512_cvtusepi32_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x16_i16x16(a: i32x16) i16x16 {
    return yiv::<i16, 16>(_mm512_cvtepi32_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_i32x16_i16x16(a: i32x16) i16x16 {
    return yiv::<i16, 16>(_mm512_cvtsepi32_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i32x16_u16x16(a: i32x16) u16x16 {
    return yiv::<u16, 16>(_mm512_cvtepi32_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x16_i16x16(a: u32x16) i16x16 {
    return yiv::<i16, 16>(_mm512_cvtepi32_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u32x16_u16x16(a: u32x16) u16x16 {
    return yiv::<u16, 16>(_mm512_cvtepi32_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_u32x16_u16x16(a: u32x16) u16x16 {
    return yiv::<u16, 16>(_mm512_cvtusepi32_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i64x8_i8x8(a: i64x8) Simd<i8, 8> {
    return xliv::<i8, 8>(_mm512_cvtepi64_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_i64x8_i8x8(a: i64x8) Simd<i8, 8> {
    return xliv::<i8, 8>(_mm512_cvtsepi64_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i64x8_u8x8(a: i64x8) Simd<u8, 8> {
    return xliv::<u8, 8>(_mm512_cvtepi64_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u64x8_i8x8(a: u64x8) Simd<i8, 8> {
    return xliv::<i8, 8>(_mm512_cvtepi64_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u64x8_u8x8(a: u64x8) Simd<u8, 8> {
    return xliv::<u8, 8>(_mm512_cvtepi64_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_u64x8_u8x8(a: u64x8) Simd<u8, 8> {
    return xliv::<u8, 8>(_mm512_cvtusepi64_epi8(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i64x8_i16x8(a: i64x8) i16x8 {
    return xiv::<i16, 8>(_mm512_cvtepi64_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_i64x8_i16x8(a: i64x8) i16x8 {
    return xiv::<i16, 8>(_mm512_cvtsepi64_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i64x8_u16x8(a: i64x8) u16x8 {
    return xiv::<u16, 8>(_mm512_cvtepi64_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u64x8_i16x8(a: u64x8) i16x8 {
    return xiv::<i16, 8>(_mm512_cvtepi64_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u64x8_u16x8(a: u64x8) u16x8 {
    return xiv::<u16, 8>(_mm512_cvtepi64_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_u64x8_u16x8(a: u64x8) u16x8 {
    return xiv::<u16, 8>(_mm512_cvtusepi64_epi16(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i64x8_i32x8(a: i64x8) i32x8 {
    return yiv::<i32, 8>(_mm512_cvtepi64_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_i64x8_i32x8(a: i64x8) i32x8 {
    return yiv::<i32, 8>(_mm512_cvtsepi64_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_i64x8_u32x8(a: i64x8) u32x8 {
    return yiv::<u32, 8>(_mm512_cvtepi64_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u64x8_i32x8(a: u64x8) i32x8 {
    return yiv::<i32, 8>(_mm512_cvtepi64_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_u64x8_u32x8(a: u64x8) u32x8 {
    return yiv::<u32, 8>(_mm512_cvtepi64_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Avx512f])
fn narrow_saturating_u64x8_u32x8(a: u64x8) u32x8 {
    return yiv::<u32, 8>(_mm512_cvtusepi64_epi32(zi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_f32x8_f64x8(a: f32x8) f64x8 {
    return zdv::<f64, 8>(_mm512_cvtps_pd(yf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f])
fn cast_f64x8_f32x8(a: f64x8) f32x8 {
    return yfv::<f32, 8>(_mm512_cvtpd_ps(zd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_i8x32(p: *const i8, m: mask32, fb: i8x32) i8x32 {
    return yiv::<i8, 32>(unsafe _mm256_mask_loadu_epi8(yi(fb), (m as u64) as u32, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_i8x32(p: *mut i8, m: mask32, v: i8x32) {
    unsafe _mm256_mask_storeu_epi8(p, (m as u64) as u32, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_i8x32(m: mask32, v: i8x32, fill: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_mask_compress_epi8(yi(fill), (m as u64) as u32, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_i8x32(m: mask32, v: i8x32, fill: i8x32) i8x32 {
    return yiv::<i8, 32>(_mm256_mask_expand_epi8(yi(fill), (m as u64) as u32, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_u8x32(p: *const u8, m: mask32, fb: u8x32) u8x32 {
    return yiv::<u8, 32>(unsafe _mm256_mask_loadu_epi8(yi(fb), (m as u64) as u32, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_u8x32(p: *mut u8, m: mask32, v: u8x32) {
    unsafe _mm256_mask_storeu_epi8(p, (m as u64) as u32, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_u8x32(m: mask32, v: u8x32, fill: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_mask_compress_epi8(yi(fill), (m as u64) as u32, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_u8x32(m: mask32, v: u8x32, fill: u8x32) u8x32 {
    return yiv::<u8, 32>(_mm256_mask_expand_epi8(yi(fill), (m as u64) as u32, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_i16x16(p: *const i16, m: mask16, fb: i16x16) i16x16 {
    return yiv::<i16, 16>(unsafe _mm256_mask_loadu_epi16(yi(fb), (m as u64) as u16, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_i16x16(p: *mut i16, m: mask16, v: i16x16) {
    unsafe _mm256_mask_storeu_epi16(p, (m as u64) as u16, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_i16x16(m: mask16, v: i16x16, fill: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_mask_compress_epi16(yi(fill), (m as u64) as u16, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_i16x16(m: mask16, v: i16x16, fill: i16x16) i16x16 {
    return yiv::<i16, 16>(_mm256_mask_expand_epi16(yi(fill), (m as u64) as u16, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_u16x16(p: *const u16, m: mask16, fb: u16x16) u16x16 {
    return yiv::<u16, 16>(unsafe _mm256_mask_loadu_epi16(yi(fb), (m as u64) as u16, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_u16x16(p: *mut u16, m: mask16, v: u16x16) {
    unsafe _mm256_mask_storeu_epi16(p, (m as u64) as u16, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_u16x16(m: mask16, v: u16x16, fill: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_mask_compress_epi16(yi(fill), (m as u64) as u16, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_u16x16(m: mask16, v: u16x16, fill: u16x16) u16x16 {
    return yiv::<u16, 16>(_mm256_mask_expand_epi16(yi(fill), (m as u64) as u16, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_i32x8(p: *const i32, m: mask8, fb: i32x8) i32x8 {
    return yiv::<i32, 8>(unsafe _mm256_mask_loadu_epi32(yi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_i32x8(p: *mut i32, m: mask8, v: i32x8) {
    unsafe _mm256_mask_storeu_epi32(p, (m as u64) as u8, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_i32x8(m: mask8, v: i32x8, fill: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_mask_compress_epi32(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_i32x8(m: mask8, v: i32x8, fill: i32x8) i32x8 {
    return yiv::<i32, 8>(_mm256_mask_expand_epi32(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_u32x8(p: *const u32, m: mask8, fb: u32x8) u32x8 {
    return yiv::<u32, 8>(unsafe _mm256_mask_loadu_epi32(yi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_u32x8(p: *mut u32, m: mask8, v: u32x8) {
    unsafe _mm256_mask_storeu_epi32(p, (m as u64) as u8, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_u32x8(m: mask8, v: u32x8, fill: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_mask_compress_epi32(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_u32x8(m: mask8, v: u32x8, fill: u32x8) u32x8 {
    return yiv::<u32, 8>(_mm256_mask_expand_epi32(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_i64x4(p: *const i64, m: mask4, fb: i64x4) i64x4 {
    return yiv::<i64, 4>(unsafe _mm256_mask_loadu_epi64(yi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_i64x4(p: *mut i64, m: mask4, v: i64x4) {
    unsafe _mm256_mask_storeu_epi64(p, (m as u64) as u8, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_i64x4(m: mask4, v: i64x4, fill: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_mask_compress_epi64(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_i64x4(m: mask4, v: i64x4, fill: i64x4) i64x4 {
    return yiv::<i64, 4>(_mm256_mask_expand_epi64(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_u64x4(p: *const u64, m: mask4, fb: u64x4) u64x4 {
    return yiv::<u64, 4>(unsafe _mm256_mask_loadu_epi64(yi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_u64x4(p: *mut u64, m: mask4, v: u64x4) {
    unsafe _mm256_mask_storeu_epi64(p, (m as u64) as u8, yi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_u64x4(m: mask4, v: u64x4, fill: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_mask_compress_epi64(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_u64x4(m: mask4, v: u64x4, fill: u64x4) u64x4 {
    return yiv::<u64, 4>(_mm256_mask_expand_epi64(yi(fill), (m as u64) as u8, yi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_f32x8(p: *const f32, m: mask8, fb: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_mask_loadu_ps(yf(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_f32x8(p: *mut f32, m: mask8, v: f32x8) {
    unsafe _mm256_mask_storeu_ps(p, (m as u64) as u8, yf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_f32x8(m: mask8, v: f32x8, fill: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_mask_compress_ps(yf(fill), (m as u64) as u8, yf(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_f32x8(m: mask8, v: f32x8, fill: f32x8) f32x8 {
    return yfv::<f32, 8>(_mm256_mask_expand_ps(yf(fill), (m as u64) as u8, yf(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_f64x4(p: *const f64, m: mask4, fb: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_mask_loadu_pd(yd(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_f64x4(p: *mut f64, m: mask4, v: f64x4) {
    unsafe _mm256_mask_storeu_pd(p, (m as u64) as u8, yd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_f64x4(m: mask4, v: f64x4, fill: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_mask_compress_pd(yd(fill), (m as u64) as u8, yd(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_f64x4(m: mask4, v: f64x4, fill: f64x4) f64x4 {
    return ydv::<f64, 4>(_mm256_mask_expand_pd(yd(fill), (m as u64) as u8, yd(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512bw])
fn load_masked_i8x64(p: *const i8, m: mask64, fb: i8x64) i8x64 {
    return ziv::<i8, 64>(unsafe _mm512_mask_loadu_epi8(zi(fb), m as u64, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512bw])
fn store_masked_i8x64(p: *mut i8, m: mask64, v: i8x64) {
    unsafe _mm512_mask_storeu_epi8(p, m as u64, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2])
fn compress_i8x64(m: mask64, v: i8x64, fill: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_mask_compress_epi8(zi(fill), m as u64, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2])
fn expand_i8x64(m: mask64, v: i8x64, fill: i8x64) i8x64 {
    return ziv::<i8, 64>(_mm512_mask_expand_epi8(zi(fill), m as u64, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512bw])
fn load_masked_u8x64(p: *const u8, m: mask64, fb: u8x64) u8x64 {
    return ziv::<u8, 64>(unsafe _mm512_mask_loadu_epi8(zi(fb), m as u64, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512bw])
fn store_masked_u8x64(p: *mut u8, m: mask64, v: u8x64) {
    unsafe _mm512_mask_storeu_epi8(p, m as u64, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2])
fn compress_u8x64(m: mask64, v: u8x64, fill: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_mask_compress_epi8(zi(fill), m as u64, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2])
fn expand_u8x64(m: mask64, v: u8x64, fill: u8x64) u8x64 {
    return ziv::<u8, 64>(_mm512_mask_expand_epi8(zi(fill), m as u64, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512bw])
fn load_masked_i16x32(p: *const i16, m: mask32, fb: i16x32) i16x32 {
    return ziv::<i16, 32>(unsafe _mm512_mask_loadu_epi16(zi(fb), (m as u64) as u32, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512bw])
fn store_masked_i16x32(p: *mut i16, m: mask32, v: i16x32) {
    unsafe _mm512_mask_storeu_epi16(p, (m as u64) as u32, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2])
fn compress_i16x32(m: mask32, v: i16x32, fill: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_mask_compress_epi16(zi(fill), (m as u64) as u32, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2])
fn expand_i16x32(m: mask32, v: i16x32, fill: i16x32) i16x32 {
    return ziv::<i16, 32>(_mm512_mask_expand_epi16(zi(fill), (m as u64) as u32, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512bw])
fn load_masked_u16x32(p: *const u16, m: mask32, fb: u16x32) u16x32 {
    return ziv::<u16, 32>(unsafe _mm512_mask_loadu_epi16(zi(fb), (m as u64) as u32, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512bw])
fn store_masked_u16x32(p: *mut u16, m: mask32, v: u16x32) {
    unsafe _mm512_mask_storeu_epi16(p, (m as u64) as u32, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2])
fn compress_u16x32(m: mask32, v: u16x32, fill: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_mask_compress_epi16(zi(fill), (m as u64) as u32, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2])
fn expand_u16x32(m: mask32, v: u16x32, fill: u16x32) u16x32 {
    return ziv::<u16, 32>(_mm512_mask_expand_epi16(zi(fill), (m as u64) as u32, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f])
fn load_masked_i32x16(p: *const i32, m: mask16, fb: i32x16) i32x16 {
    return ziv::<i32, 16>(unsafe _mm512_mask_loadu_epi32(zi(fb), (m as u64) as u16, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f])
fn store_masked_i32x16(p: *mut i32, m: mask16, v: i32x16) {
    unsafe _mm512_mask_storeu_epi32(p, (m as u64) as u16, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f])
fn compress_i32x16(m: mask16, v: i32x16, fill: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_mask_compress_epi32(zi(fill), (m as u64) as u16, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f])
fn expand_i32x16(m: mask16, v: i32x16, fill: i32x16) i32x16 {
    return ziv::<i32, 16>(_mm512_mask_expand_epi32(zi(fill), (m as u64) as u16, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f])
fn load_masked_u32x16(p: *const u32, m: mask16, fb: u32x16) u32x16 {
    return ziv::<u32, 16>(unsafe _mm512_mask_loadu_epi32(zi(fb), (m as u64) as u16, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f])
fn store_masked_u32x16(p: *mut u32, m: mask16, v: u32x16) {
    unsafe _mm512_mask_storeu_epi32(p, (m as u64) as u16, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f])
fn compress_u32x16(m: mask16, v: u32x16, fill: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_mask_compress_epi32(zi(fill), (m as u64) as u16, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f])
fn expand_u32x16(m: mask16, v: u32x16, fill: u32x16) u32x16 {
    return ziv::<u32, 16>(_mm512_mask_expand_epi32(zi(fill), (m as u64) as u16, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f])
fn load_masked_i64x8(p: *const i64, m: mask8, fb: i64x8) i64x8 {
    return ziv::<i64, 8>(unsafe _mm512_mask_loadu_epi64(zi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f])
fn store_masked_i64x8(p: *mut i64, m: mask8, v: i64x8) {
    unsafe _mm512_mask_storeu_epi64(p, (m as u64) as u8, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f])
fn compress_i64x8(m: mask8, v: i64x8, fill: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_mask_compress_epi64(zi(fill), (m as u64) as u8, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f])
fn expand_i64x8(m: mask8, v: i64x8, fill: i64x8) i64x8 {
    return ziv::<i64, 8>(_mm512_mask_expand_epi64(zi(fill), (m as u64) as u8, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f])
fn load_masked_u64x8(p: *const u64, m: mask8, fb: u64x8) u64x8 {
    return ziv::<u64, 8>(unsafe _mm512_mask_loadu_epi64(zi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f])
fn store_masked_u64x8(p: *mut u64, m: mask8, v: u64x8) {
    unsafe _mm512_mask_storeu_epi64(p, (m as u64) as u8, zi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f])
fn compress_u64x8(m: mask8, v: u64x8, fill: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_mask_compress_epi64(zi(fill), (m as u64) as u8, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f])
fn expand_u64x8(m: mask8, v: u64x8, fill: u64x8) u64x8 {
    return ziv::<u64, 8>(_mm512_mask_expand_epi64(zi(fill), (m as u64) as u8, zi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f])
fn load_masked_f32x16(p: *const f32, m: mask16, fb: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_mask_loadu_ps(zf(fb), (m as u64) as u16, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f])
fn store_masked_f32x16(p: *mut f32, m: mask16, v: f32x16) {
    unsafe _mm512_mask_storeu_ps(p, (m as u64) as u16, zf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f])
fn compress_f32x16(m: mask16, v: f32x16, fill: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_mask_compress_ps(zf(fill), (m as u64) as u16, zf(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f])
fn expand_f32x16(m: mask16, v: f32x16, fill: f32x16) f32x16 {
    return zfv::<f32, 16>(_mm512_mask_expand_ps(zf(fill), (m as u64) as u16, zf(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f])
fn load_masked_f64x8(p: *const f64, m: mask8, fb: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_mask_loadu_pd(zd(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f])
fn store_masked_f64x8(p: *mut f64, m: mask8, v: f64x8) {
    unsafe _mm512_mask_storeu_pd(p, (m as u64) as u8, zd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f])
fn compress_f64x8(m: mask8, v: f64x8, fill: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_mask_compress_pd(zd(fill), (m as u64) as u8, zd(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f])
fn expand_f64x8(m: mask8, v: f64x8, fill: f64x8) f64x8 {
    return zdv::<f64, 8>(_mm512_mask_expand_pd(zd(fill), (m as u64) as u8, zd(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_i32x8_u32_avx512f(p: *const i32, idx: u32x8, m: mask8, fb: i32x8) i32x8 {
    return yiv::<i32, 8>(
        unsafe _mm512_mask_i64gather_epi32(yi(fb), (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), p, 4),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_i32x8_u32(p: *mut i32, idx: u32x8, m: mask8, v: i32x8) {
    unsafe _mm512_mask_i64scatter_epi32(p, (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), yi(v), 4);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_i32x16_u32(p: *const i32, idx: u32x16, m: mask16, fb: i32x16) i32x16 {
    let x = zi(idx);
    let lo = unsafe _mm512_mask_i64gather_epi32(
        yi(fb.low_half()),
        (m as u64 & 255) as u8,
        _mm512_cvtepu32_epi64(_mm512_castsi512_si256(x)),
        p,
        4,
    );
    let hi = unsafe _mm512_mask_i64gather_epi32(
        yi(fb.high_half()),
        (m as u64 >> 8) as u8,
        _mm512_cvtepu32_epi64(unsafe _mm512_extracti64x4_epi64(x, 1)),
        p,
        4,
    );
    return ziv::<i32, 16>(unsafe _mm512_inserti64x4(_mm512_castsi256_si512(lo), hi, 1));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_i32x16_u32(p: *mut i32, idx: u32x16, m: mask16, v: i32x16) {
    let x = zi(idx);
    unsafe _mm512_mask_i64scatter_epi32(
        p,
        (m as u64 & 255) as u8,
        _mm512_cvtepu32_epi64(_mm512_castsi512_si256(x)),
        yi(v.low_half()),
        4,
    );
    unsafe _mm512_mask_i64scatter_epi32(
        p,
        (m as u64 >> 8) as u8,
        _mm512_cvtepu32_epi64(unsafe _mm512_extracti64x4_epi64(x, 1)),
        yi(v.high_half()),
        4,
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_i32x8_u64_avx512f(p: *const i32, idx: u64x8, m: mask8, fb: i32x8) i32x8 {
    return yiv::<i32, 8>(unsafe _mm512_mask_i64gather_epi32(yi(fb), (m as u64) as u8, zi(idx), p, 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_i32x8_u64(p: *mut i32, idx: u64x8, m: mask8, v: i32x8) {
    unsafe _mm512_mask_i64scatter_epi32(p, (m as u64) as u8, zi(idx), yi(v), 4);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_u32x8_u32_avx512f(p: *const u32, idx: u32x8, m: mask8, fb: u32x8) u32x8 {
    return yiv::<u32, 8>(
        unsafe _mm512_mask_i64gather_epi32(yi(fb), (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), p, 4),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_u32x8_u32(p: *mut u32, idx: u32x8, m: mask8, v: u32x8) {
    unsafe _mm512_mask_i64scatter_epi32(p, (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), yi(v), 4);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_u32x16_u32(p: *const u32, idx: u32x16, m: mask16, fb: u32x16) u32x16 {
    let x = zi(idx);
    let lo = unsafe _mm512_mask_i64gather_epi32(
        yi(fb.low_half()),
        (m as u64 & 255) as u8,
        _mm512_cvtepu32_epi64(_mm512_castsi512_si256(x)),
        p,
        4,
    );
    let hi = unsafe _mm512_mask_i64gather_epi32(
        yi(fb.high_half()),
        (m as u64 >> 8) as u8,
        _mm512_cvtepu32_epi64(unsafe _mm512_extracti64x4_epi64(x, 1)),
        p,
        4,
    );
    return ziv::<u32, 16>(unsafe _mm512_inserti64x4(_mm512_castsi256_si512(lo), hi, 1));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_u32x16_u32(p: *mut u32, idx: u32x16, m: mask16, v: u32x16) {
    let x = zi(idx);
    unsafe _mm512_mask_i64scatter_epi32(
        p,
        (m as u64 & 255) as u8,
        _mm512_cvtepu32_epi64(_mm512_castsi512_si256(x)),
        yi(v.low_half()),
        4,
    );
    unsafe _mm512_mask_i64scatter_epi32(
        p,
        (m as u64 >> 8) as u8,
        _mm512_cvtepu32_epi64(unsafe _mm512_extracti64x4_epi64(x, 1)),
        yi(v.high_half()),
        4,
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_u32x8_u64_avx512f(p: *const u32, idx: u64x8, m: mask8, fb: u32x8) u32x8 {
    return yiv::<u32, 8>(unsafe _mm512_mask_i64gather_epi32(yi(fb), (m as u64) as u8, zi(idx), p, 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_u32x8_u64(p: *mut u32, idx: u64x8, m: mask8, v: u32x8) {
    unsafe _mm512_mask_i64scatter_epi32(p, (m as u64) as u8, zi(idx), yi(v), 4);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_f32x8_u32_avx512f(p: *const f32, idx: u32x8, m: mask8, fb: f32x8) f32x8 {
    return yfv::<f32, 8>(
        unsafe _mm512_mask_i64gather_ps(yf(fb), (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), p, 4),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_f32x8_u32(p: *mut f32, idx: u32x8, m: mask8, v: f32x8) {
    unsafe _mm512_mask_i64scatter_ps(p, (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), yf(v), 4);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_f32x16_u32(p: *const f32, idx: u32x16, m: mask16, fb: f32x16) f32x16 {
    let x = zi(idx);
    let lo = unsafe _mm512_mask_i64gather_ps(
        yf(fb.low_half()),
        (m as u64 & 255) as u8,
        _mm512_cvtepu32_epi64(_mm512_castsi512_si256(x)),
        p,
        4,
    );
    let hi = unsafe _mm512_mask_i64gather_ps(
        yf(fb.high_half()),
        (m as u64 >> 8) as u8,
        _mm512_cvtepu32_epi64(unsafe _mm512_extracti64x4_epi64(x, 1)),
        p,
        4,
    );
    return zfv::<f32, 16>(
        _mm512_castpd_ps(
            unsafe _mm512_insertf64x4(_mm512_castps_pd(_mm512_castps256_ps512(lo)), _mm256_castps_pd(hi), 1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_f32x16_u32(p: *mut f32, idx: u32x16, m: mask16, v: f32x16) {
    let x = zi(idx);
    unsafe _mm512_mask_i64scatter_ps(
        p,
        (m as u64 & 255) as u8,
        _mm512_cvtepu32_epi64(_mm512_castsi512_si256(x)),
        yf(v.low_half()),
        4,
    );
    unsafe _mm512_mask_i64scatter_ps(
        p,
        (m as u64 >> 8) as u8,
        _mm512_cvtepu32_epi64(unsafe _mm512_extracti64x4_epi64(x, 1)),
        yf(v.high_half()),
        4,
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_f32x8_u64_avx512f(p: *const f32, idx: u64x8, m: mask8, fb: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm512_mask_i64gather_ps(yf(fb), (m as u64) as u8, zi(idx), p, 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_f32x8_u64(p: *mut f32, idx: u64x8, m: mask8, v: f32x8) {
    unsafe _mm512_mask_i64scatter_ps(p, (m as u64) as u8, zi(idx), yf(v), 4);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_i64x8_u32(p: *const i64, idx: u32x8, m: mask8, fb: i64x8) i64x8 {
    return ziv::<i64, 8>(
        unsafe _mm512_mask_i64gather_epi64(zi(fb), (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), p, 8),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_i64x8_u32(p: *mut i64, idx: u32x8, m: mask8, v: i64x8) {
    unsafe _mm512_mask_i64scatter_epi64(p, (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), zi(v), 8);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_i64x8_u64(p: *const i64, idx: u64x8, m: mask8, fb: i64x8) i64x8 {
    return ziv::<i64, 8>(unsafe _mm512_mask_i64gather_epi64(zi(fb), (m as u64) as u8, zi(idx), p, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_i64x8_u64(p: *mut i64, idx: u64x8, m: mask8, v: i64x8) {
    unsafe _mm512_mask_i64scatter_epi64(p, (m as u64) as u8, zi(idx), zi(v), 8);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_u64x8_u32(p: *const u64, idx: u32x8, m: mask8, fb: u64x8) u64x8 {
    return ziv::<u64, 8>(
        unsafe _mm512_mask_i64gather_epi64(zi(fb), (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), p, 8),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_u64x8_u32(p: *mut u64, idx: u32x8, m: mask8, v: u64x8) {
    unsafe _mm512_mask_i64scatter_epi64(p, (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), zi(v), 8);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_u64x8_u64(p: *const u64, idx: u64x8, m: mask8, fb: u64x8) u64x8 {
    return ziv::<u64, 8>(unsafe _mm512_mask_i64gather_epi64(zi(fb), (m as u64) as u8, zi(idx), p, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_u64x8_u64(p: *mut u64, idx: u64x8, m: mask8, v: u64x8) {
    unsafe _mm512_mask_i64scatter_epi64(p, (m as u64) as u8, zi(idx), zi(v), 8);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_f64x8_u32(p: *const f64, idx: u32x8, m: mask8, fb: f64x8) f64x8 {
    return zdv::<f64, 8>(
        unsafe _mm512_mask_i64gather_pd(zd(fb), (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), p, 8),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_f64x8_u32(p: *mut f64, idx: u32x8, m: mask8, v: f64x8) {
    unsafe _mm512_mask_i64scatter_pd(p, (m as u64) as u8, _mm512_cvtepu32_epi64(yi(idx)), zd(v), 8);
}

@arch(x86_64)
@simd_impl(simd::Op::Gather, [cpu::Feature::Avx512f])
fn gather_f64x8_u64(p: *const f64, idx: u64x8, m: mask8, fb: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_mask_i64gather_pd(zd(fb), (m as u64) as u8, zi(idx), p, 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Scatter, [cpu::Feature::Avx512f])
fn scatter_f64x8_u64(p: *mut f64, idx: u64x8, m: mask8, v: f64x8) {
    unsafe _mm512_mask_i64scatter_pd(p, (m as u64) as u8, zi(idx), zd(v), 8);
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx102])
fn min_num_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_minmax_ps(xf(a), xf(b), 20));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx102])
fn max_num_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_minmax_ps(xf(a), xf(b), 21));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx102])
fn minimum_f32x4_avx102(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_minmax_ps(xf(a), xf(b), 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx102])
fn maximum_f32x4_avx102(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_minmax_ps(xf(a), xf(b), 5));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx102])
fn min_num_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_minmax_pd(xd(a), xd(b), 20));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx102])
fn max_num_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_minmax_pd(xd(a), xd(b), 21));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx102])
fn minimum_f64x2_avx102(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_minmax_pd(xd(a), xd(b), 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx102])
fn maximum_f64x2_avx102(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_minmax_pd(xd(a), xd(b), 5));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx102])
fn min_num_f32x8(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_minmax_ps(yf(a), yf(b), 20));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx102])
fn max_num_f32x8(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_minmax_ps(yf(a), yf(b), 21));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx102])
fn minimum_f32x8_avx102(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_minmax_ps(yf(a), yf(b), 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx102])
fn maximum_f32x8_avx102(a: f32x8, b: f32x8) f32x8 {
    return yfv::<f32, 8>(unsafe _mm256_minmax_ps(yf(a), yf(b), 5));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx102])
fn min_num_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_minmax_pd(yd(a), yd(b), 20));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx102])
fn max_num_f64x4(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_minmax_pd(yd(a), yd(b), 21));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx102])
fn minimum_f64x4_avx102(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_minmax_pd(yd(a), yd(b), 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx102])
fn maximum_f64x4_avx102(a: f64x4, b: f64x4) f64x4 {
    return ydv::<f64, 4>(unsafe _mm256_minmax_pd(yd(a), yd(b), 5));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx102])
fn min_num_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_minmax_ps(zf(a), zf(b), 20));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx102])
fn max_num_f32x16(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_minmax_ps(zf(a), zf(b), 21));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx102])
fn minimum_f32x16_avx102(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_minmax_ps(zf(a), zf(b), 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx102])
fn maximum_f32x16_avx102(a: f32x16, b: f32x16) f32x16 {
    return zfv::<f32, 16>(unsafe _mm512_minmax_ps(zf(a), zf(b), 5));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx102])
fn min_num_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_minmax_pd(zd(a), zd(b), 20));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx102])
fn max_num_f64x8(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_minmax_pd(zd(a), zd(b), 21));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Avx102])
fn minimum_f64x8_avx102(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_minmax_pd(zd(a), zd(b), 4));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Avx102])
fn maximum_f64x8_avx102(a: f64x8, b: f64x8) f64x8 {
    return zdv::<f64, 8>(unsafe _mm512_minmax_pd(zd(a), zd(b), 5));
}
