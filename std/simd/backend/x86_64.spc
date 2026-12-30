// x86-64 `@simd_impl` lowerings for portable `Simd` operations across SSE2 through
// AVX-512VL (128, 256, and 512 bits). The lowering planner selects the richest enabled
// feature set and splits wider vectors into preferred-width chunks, keeping scalar loops
// when no entry matches. Every entry matches portable semantics bit-for-bit; memory ops
// use unaligned intrinsics because `Simd` alignment is at most 16 bytes.
import std::cpu;
import std::simd;
import immintrin as *;
import std::simd::backend::x86_64_avx512;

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
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_i8x16(p: *const i8) i8x16 {
    return xiv::<i8, 16>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_i8x16(p: *mut i8, v: i8x16) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_u8x16(p: *const u8) u8x16 {
    return xiv::<u8, 16>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_u8x16(p: *mut u8, v: u8x16) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_i16x8(p: *const i16) i16x8 {
    return xiv::<i16, 8>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_i16x8(p: *mut i16, v: i16x8) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_u16x8(p: *const u16) u16x8 {
    return xiv::<u16, 8>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_u16x8(p: *mut u16, v: u16x8) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_i32x4(p: *const i32) i32x4 {
    return xiv::<i32, 4>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_i32x4(p: *mut i32, v: i32x4) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_u32x4(p: *const u32) u32x4 {
    return xiv::<u32, 4>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_u32x4(p: *mut u32, v: u32x4) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_i64x2(p: *const i64) i64x2 {
    return xiv::<i64, 2>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_i64x2(p: *mut i64, v: i64x2) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_u64x2(p: *const u64) u64x2 {
    return xiv::<u64, 2>(unsafe _mm_loadu_si128(p as *const __m128i_u));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_u64x2(p: *mut u64, v: u64x2) {
    unsafe _mm_storeu_si128(p as *mut __m128i_u, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_f32x4(p: *const f32) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_loadu_ps(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_f32x4(p: *mut f32, v: f32x4) {
    unsafe _mm_storeu_ps(p, xf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Load, [cpu::Feature::Sse2])
fn load_f64x2(p: *const f64) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_loadu_pd(p));
}

@arch(x86_64)
@simd_impl(simd::Op::Store, [cpu::Feature::Sse2])
fn store_f64x2(p: *mut f64, v: f64x2) {
    unsafe _mm_storeu_pd(p, xd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_add_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_sub_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_i8x16(a: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_sub_epi8(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_i8x16(a: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_add_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_sub_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_u8x16(a: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_sub_epi8(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_u8x16(a: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_add_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_sub_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_i16x8(a: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_sub_epi16(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_i16x8(a: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_add_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_sub_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_u16x8(a: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_sub_epi16(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_u16x8(a: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_add_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_sub_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_i32x4(a: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_sub_epi32(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_i32x4(a: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_add_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_sub_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_u32x4(a: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_sub_epi32(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_u32x4(a: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_add_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_sub_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_i64x2(a: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_sub_epi64(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_i64x2(a: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Sse2])
fn wrapping_add_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_add_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Sse2])
fn wrapping_sub_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_sub_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Sse2])
fn wrapping_neg_u64x2(a: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_sub_epi64(_mm_setzero_si128(), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::And, [cpu::Feature::Sse2])
fn and_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_and_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Or, [cpu::Feature::Sse2])
fn or_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_or_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Sse2])
fn xor_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_xor_si128(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Not, [cpu::Feature::Sse2])
fn not_u64x2(a: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_xor_si128(xi(a), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_i8x16(a: i8x16, b: i8x16) i8x16 {
    let x = xi(a);
    let y = xi(b);
    let ev = _mm_and_si128(_mm_mullo_epi16(x, y), _mm_set1_epi16(255));
    let od = _mm_slli_epi16(_mm_mullo_epi16(_mm_srli_epi16(x, 8), _mm_srli_epi16(y, 8)), 8);
    return xiv::<i8, 16>(_mm_or_si128(ev, od));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    let ev = _mm_and_si128(_mm_mullo_epi16(x, y), _mm_set1_epi16(255));
    let od = _mm_slli_epi16(_mm_mullo_epi16(_mm_srli_epi16(x, 8), _mm_srli_epi16(y, 8)), 8);
    return xiv::<u8, 16>(_mm_or_si128(ev, od));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_mullo_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_mullo_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse41])
fn wrapping_mul_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_mullo_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_i32x4_sse2(a: i32x4, b: i32x4) i32x4 {
    let x = xi(a);
    let y = xi(b);
    let ev = _mm_mul_epu32(x, y);
    let od = _mm_mul_epu32(_mm_srli_epi64(x, 32), _mm_srli_epi64(y, 32));
    return xiv::<i32, 4>(_mm_unpacklo_epi32(_mm_shuffle_epi32(ev, 8), _mm_shuffle_epi32(od, 8)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse41])
fn wrapping_mul_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_mullo_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_u32x4_sse2(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    let ev = _mm_mul_epu32(x, y);
    let od = _mm_mul_epu32(_mm_srli_epi64(x, 32), _mm_srli_epi64(y, 32));
    return xiv::<u32, 4>(_mm_unpacklo_epi32(_mm_shuffle_epi32(ev, 8), _mm_shuffle_epi32(od, 8)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn wrapping_mul_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_mullo_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_i64x2_sse2(a: i64x2, b: i64x2) i64x2 {
    let x = xi(a);
    let y = xi(b);
    let lo = _mm_mul_epu32(x, y);
    let c = _mm_add_epi64(_mm_mul_epu32(_mm_srli_epi64(x, 32), y), _mm_mul_epu32(x, _mm_srli_epi64(y, 32)));
    return xiv::<i64, 2>(_mm_add_epi64(lo, _mm_slli_epi64(c, 32)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn wrapping_mul_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_mullo_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Sse2])
fn wrapping_mul_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let lo = _mm_mul_epu32(x, y);
    let c = _mm_add_epi64(_mm_mul_epu32(_mm_srli_epi64(x, 32), y), _mm_mul_epu32(x, _mm_srli_epi64(y, 32)));
    return xiv::<u64, 2>(_mm_add_epi64(lo, _mm_slli_epi64(c, 32)));
}

@arch(x86_64)
@simd_impl(simd::Op::Add, [cpu::Feature::Sse2])
fn add_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_add_ps(xf(a), xf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Sse2])
fn sub_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_sub_ps(xf(a), xf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Sse2])
fn mul_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_mul_ps(xf(a), xf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Div, [cpu::Feature::Sse2])
fn div_f32x4(a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_div_ps(xf(a), xf(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Sse2])
fn sqrt_f32x4(a: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_sqrt_ps(xf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Sse2])
fn neg_f32x4(a: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_xor_ps(xf(a), _mm_set1_ps(-0.0)));
}

@arch(x86_64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Sse2])
fn abs_f32x4(a: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_andnot_ps(_mm_set1_ps(-0.0), xf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Sse2])
fn copysign_f32x4(a: f32x4, b: f32x4) f32x4 {
    let s = _mm_set1_ps(-0.0);
    return xfv::<f32, 4>(_mm_or_ps(_mm_andnot_ps(s, xf(a)), _mm_and_ps(s, xf(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Sse41])
fn round_even_f32x4(a: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_round_ps(xf(a), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Sse41])
fn floor_f32x4(a: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_round_ps(xf(a), 9));
}

@arch(x86_64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Sse41])
fn ceil_f32x4(a: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_round_ps(xf(a), 10));
}

@arch(x86_64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Sse41])
fn trunc_f32x4(a: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_round_ps(xf(a), 11));
}

@arch(x86_64)
@simd_impl(simd::Op::Add, [cpu::Feature::Sse2])
fn add_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_add_pd(xd(a), xd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Sse2])
fn sub_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_sub_pd(xd(a), xd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Sse2])
fn mul_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_mul_pd(xd(a), xd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Div, [cpu::Feature::Sse2])
fn div_f64x2(a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_div_pd(xd(a), xd(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Sse2])
fn sqrt_f64x2(a: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_sqrt_pd(xd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Sse2])
fn neg_f64x2(a: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_xor_pd(xd(a), _mm_set1_pd(-0.0)));
}

@arch(x86_64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Sse2])
fn abs_f64x2(a: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_andnot_pd(_mm_set1_pd(-0.0), xd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Sse2])
fn copysign_f64x2(a: f64x2, b: f64x2) f64x2 {
    let s = _mm_set1_pd(-0.0);
    return xdv::<f64, 2>(_mm_or_pd(_mm_andnot_pd(s, xd(a)), _mm_and_pd(s, xd(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Sse41])
fn round_even_f64x2(a: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_round_pd(xd(a), 8));
}

@arch(x86_64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Sse41])
fn floor_f64x2(a: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_round_pd(xd(a), 9));
}

@arch(x86_64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Sse41])
fn ceil_f64x2(a: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_round_pd(xd(a), 10));
}

@arch(x86_64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Sse41])
fn trunc_f64x2(a: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_round_pd(xd(a), 11));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse41])
fn min_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_min_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_i8x16_sse2(a: i8x16, b: i8x16) i8x16 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi8(x, y);
    return xiv::<i8, 16>(_mm_or_si128(_mm_and_si128(g, y), _mm_andnot_si128(g, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse41])
fn max_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_max_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_i8x16_sse2(a: i8x16, b: i8x16) i8x16 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi8(x, y);
    return xiv::<i8, 16>(_mm_or_si128(_mm_and_si128(g, x), _mm_andnot_si128(g, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Ssse3])
fn wrapping_abs_i8x16(a: i8x16) i8x16 {
    let x = xi(a);
    return xiv::<i8, 16>(_mm_sign_epi8(x, x));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Sse2])
fn wrapping_abs_i8x16_sse2(a: i8x16) i8x16 {
    let x = xi(a);
    let s = _mm_cmpgt_epi8(_mm_setzero_si128(), x);
    return xiv::<i8, 16>(_mm_sub_epi8(_mm_xor_si128(x, s), s));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Sse2])
fn saturating_add_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_adds_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Sse2])
fn saturating_sub_i8x16(a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_subs_epi8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse41])
fn abs_diff_i8x16(a: i8x16, b: i8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_sub_epi8(_mm_max_epi8(x, y), _mm_min_epi8(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_min_epu8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_max_epu8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Sse2])
fn saturating_add_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_adds_epu8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Sse2])
fn saturating_sub_u8x16(a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_subs_epu8(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse2])
fn abs_diff_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_sub_epi8(_mm_max_epu8(x, y), _mm_min_epu8(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_min_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_max_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Ssse3])
fn wrapping_abs_i16x8(a: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_abs_epi16(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Sse2])
fn wrapping_abs_i16x8_sse2(a: i16x8) i16x8 {
    let x = xi(a);
    let s = _mm_srai_epi16(x, 15);
    return xiv::<i16, 8>(_mm_sub_epi16(_mm_xor_si128(x, s), s));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Sse2])
fn saturating_add_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_adds_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Sse2])
fn saturating_sub_i16x8(a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_subs_epi16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse2])
fn abs_diff_i16x8(a: i16x8, b: i16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_sub_epi16(_mm_max_epi16(x, y), _mm_min_epi16(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse41])
fn min_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_min_epu16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_u16x8_sse2(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let d = _mm_subs_epu16(x, xi(b));
    return xiv::<u16, 8>(_mm_sub_epi16(x, d));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse41])
fn max_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_max_epu16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_u16x8_sse2(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let d = _mm_subs_epu16(x, xi(b));
    return xiv::<u16, 8>(_mm_add_epi16(xi(b), d));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Sse2])
fn saturating_add_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_adds_epu16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Sse2])
fn saturating_sub_u16x8(a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_subs_epu16(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse41])
fn abs_diff_u16x8(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_sub_epi16(_mm_max_epu16(x, y), _mm_min_epu16(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse41])
fn min_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_min_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_i32x4_sse2(a: i32x4, b: i32x4) i32x4 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi32(x, y);
    return xiv::<i32, 4>(_mm_or_si128(_mm_and_si128(g, y), _mm_andnot_si128(g, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse41])
fn max_i32x4(a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_max_epi32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_i32x4_sse2(a: i32x4, b: i32x4) i32x4 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi32(x, y);
    return xiv::<i32, 4>(_mm_or_si128(_mm_and_si128(g, x), _mm_andnot_si128(g, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Ssse3])
fn wrapping_abs_i32x4(a: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_abs_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Sse2])
fn wrapping_abs_i32x4_sse2(a: i32x4) i32x4 {
    let x = xi(a);
    let s = _mm_srai_epi32(x, 31);
    return xiv::<i32, 4>(_mm_sub_epi32(_mm_xor_si128(x, s), s));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse41])
fn abs_diff_i32x4(a: i32x4, b: i32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_sub_epi32(_mm_max_epi32(x, y), _mm_min_epi32(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse41])
fn min_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_min_epu32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_u32x4_sse2(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi32(
        _mm_xor_si128(x, _mm_set1_epi32(-2147483648)),
        _mm_xor_si128(y, _mm_set1_epi32(-2147483648)),
    );
    return xiv::<u32, 4>(_mm_or_si128(_mm_and_si128(g, y), _mm_andnot_si128(g, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse41])
fn max_u32x4(a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_max_epu32(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_u32x4_sse2(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi32(
        _mm_xor_si128(x, _mm_set1_epi32(-2147483648)),
        _mm_xor_si128(y, _mm_set1_epi32(-2147483648)),
    );
    return xiv::<u32, 4>(_mm_or_si128(_mm_and_si128(g, x), _mm_andnot_si128(g, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse41])
fn abs_diff_u32x4(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_sub_epi32(_mm_max_epu32(x, y), _mm_min_epu32(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn min_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_min_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse42])
fn min_i64x2_sse42(a: i64x2, b: i64x2) i64x2 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi64(x, y);
    return xiv::<i64, 2>(_mm_or_si128(_mm_and_si128(g, y), _mm_andnot_si128(g, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn max_i64x2(a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_max_epi64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse42])
fn max_i64x2_sse42(a: i64x2, b: i64x2) i64x2 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi64(x, y);
    return xiv::<i64, 2>(_mm_or_si128(_mm_and_si128(g, x), _mm_andnot_si128(g, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn wrapping_abs_i64x2(a: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_abs_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn abs_diff_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_sub_epi64(_mm_max_epi64(x, y), _mm_min_epi64(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn min_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_min_epu64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse42])
fn min_u64x2_sse42(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi64(
        _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
        _mm_xor_si128(y, _mm_set1_epi64x(-9223372036854775807 - 1)),
    );
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(g, y), _mm_andnot_si128(g, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn max_u64x2(a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_max_epu64(xi(a), xi(b)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse42])
fn max_u64x2_sse42(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let g = _mm_cmpgt_epi64(
        _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
        _mm_xor_si128(y, _mm_set1_epi64x(-9223372036854775807 - 1)),
    );
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(g, x), _mm_andnot_si128(g, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn abs_diff_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_sub_epi64(_mm_max_epu64(x, y), _mm_min_epu64(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_cmpeq_epi8(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_xor_si128(_mm_cmpeq_epi8(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_cmpgt_epi8(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_xor_si128(_mm_cmpgt_epi8(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_cmpgt_epi8(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_xor_si128(_mm_cmpgt_epi8(y, x), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_i8x16(m: u8x16, a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_i8x16_sse2(m: u8x16, a: i8x16, b: i8x16) i8x16 {
    let k = xi(m);
    return xiv::<i8, 16>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_i8x16(a: i8x16, b: i8x16) mask16 {
    return ((unsafe _mm_cmp_epi8_mask(xi(a), xi(b), 0)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_i8x16(a: i8x16, b: i8x16) mask16 {
    return ((unsafe _mm_cmp_epi8_mask(xi(a), xi(b), 4)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_i8x16(a: i8x16, b: i8x16) mask16 {
    return ((unsafe _mm_cmp_epi8_mask(xi(a), xi(b), 1)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_i8x16(a: i8x16, b: i8x16) mask16 {
    return ((unsafe _mm_cmp_epi8_mask(xi(a), xi(b), 2)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_i8x16(a: i8x16, b: i8x16) mask16 {
    return ((unsafe _mm_cmp_epi8_mask(xi(a), xi(b), 6)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_i8x16(a: i8x16, b: i8x16) mask16 {
    return ((unsafe _mm_cmp_epi8_mask(xi(a), xi(b), 5)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_i8x16(m: mask16, a: i8x16, b: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_mask_blend_epi8((m as u64) as u16, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_cmpeq_epi8(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_xor_si128(_mm_cmpeq_epi8(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_cmpgt_epi8(_mm_xor_si128(y, _mm_set1_epi8(-128)), _mm_xor_si128(x, _mm_set1_epi8(-128))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(
        _mm_xor_si128(
            _mm_cmpgt_epi8(_mm_xor_si128(x, _mm_set1_epi8(-128)), _mm_xor_si128(y, _mm_set1_epi8(-128))),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(_mm_cmpgt_epi8(_mm_xor_si128(x, _mm_set1_epi8(-128)), _mm_xor_si128(y, _mm_set1_epi8(-128))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u8, 16>(
        _mm_xor_si128(
            _mm_cmpgt_epi8(_mm_xor_si128(y, _mm_set1_epi8(-128)), _mm_xor_si128(x, _mm_set1_epi8(-128))),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_u8x16(m: u8x16, a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_u8x16_sse2(m: u8x16, a: u8x16, b: u8x16) u8x16 {
    let k = xi(m);
    return xiv::<u8, 16>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Sse2])
fn lanes_to_mask_u8x16(m: u8x16) mask16 {
    return (_mm_movemask_epi8(xi(m)) as u64 & 65535) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Sse2])
fn any_lanes_u8x16(m: u8x16) bool {
    return _mm_movemask_epi8(xi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Sse2])
fn all_lanes_u8x16(m: u8x16) bool {
    return _mm_movemask_epi8(xi(m)) == 65535;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Ssse3])
fn mask_to_lanes_u8x16(m: mask16) u8x16 {
    let b = _mm_set1_epi64x(-9205322385119247871);
    return xiv::<u8, 16>(
        _mm_cmpeq_epi8(
            _mm_and_si128(
                _mm_shuffle_epi8(
                    _mm_set1_epi16((m as u64) as i16),
                    _mm_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1),
                ),
                b,
            ),
            b,
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_u8x16(a: u8x16, b: u8x16) mask16 {
    return ((unsafe _mm_cmp_epu8_mask(xi(a), xi(b), 0)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_u8x16(a: u8x16, b: u8x16) mask16 {
    return ((unsafe _mm_cmp_epu8_mask(xi(a), xi(b), 4)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_u8x16(a: u8x16, b: u8x16) mask16 {
    return ((unsafe _mm_cmp_epu8_mask(xi(a), xi(b), 1)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_u8x16(a: u8x16, b: u8x16) mask16 {
    return ((unsafe _mm_cmp_epu8_mask(xi(a), xi(b), 2)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_u8x16(a: u8x16, b: u8x16) mask16 {
    return ((unsafe _mm_cmp_epu8_mask(xi(a), xi(b), 6)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_u8x16(a: u8x16, b: u8x16) mask16 {
    return ((unsafe _mm_cmp_epu8_mask(xi(a), xi(b), 5)) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_u8x16(m: mask16, a: u8x16, b: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_mask_blend_epi8((m as u64) as u16, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_cmpeq_epi16(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_xor_si128(_mm_cmpeq_epi16(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_cmpgt_epi16(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_xor_si128(_mm_cmpgt_epi16(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_cmpgt_epi16(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_xor_si128(_mm_cmpgt_epi16(y, x), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_i16x8(m: u16x8, a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_i16x8_sse2(m: u16x8, a: i16x8, b: i16x8) i16x8 {
    let k = xi(m);
    return xiv::<i16, 8>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_i16x8(a: i16x8, b: i16x8) mask8 {
    return ((unsafe _mm_cmp_epi16_mask(xi(a), xi(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_i16x8(a: i16x8, b: i16x8) mask8 {
    return ((unsafe _mm_cmp_epi16_mask(xi(a), xi(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_i16x8(a: i16x8, b: i16x8) mask8 {
    return ((unsafe _mm_cmp_epi16_mask(xi(a), xi(b), 1)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_i16x8(a: i16x8, b: i16x8) mask8 {
    return ((unsafe _mm_cmp_epi16_mask(xi(a), xi(b), 2)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_i16x8(a: i16x8, b: i16x8) mask8 {
    return ((unsafe _mm_cmp_epi16_mask(xi(a), xi(b), 6)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_i16x8(a: i16x8, b: i16x8) mask8 {
    return ((unsafe _mm_cmp_epi16_mask(xi(a), xi(b), 5)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_i16x8(m: mask8, a: i16x8, b: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_mask_blend_epi16((m as u64) as u8, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_cmpeq_epi16(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(_mm_xor_si128(_mm_cmpeq_epi16(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(
        _mm_cmpgt_epi16(_mm_xor_si128(y, _mm_set1_epi16(-32768)), _mm_xor_si128(x, _mm_set1_epi16(-32768))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(
        _mm_xor_si128(
            _mm_cmpgt_epi16(_mm_xor_si128(x, _mm_set1_epi16(-32768)), _mm_xor_si128(y, _mm_set1_epi16(-32768))),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(
        _mm_cmpgt_epi16(_mm_xor_si128(x, _mm_set1_epi16(-32768)), _mm_xor_si128(y, _mm_set1_epi16(-32768))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u16, 8>(
        _mm_xor_si128(
            _mm_cmpgt_epi16(_mm_xor_si128(y, _mm_set1_epi16(-32768)), _mm_xor_si128(x, _mm_set1_epi16(-32768))),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_u16x8(m: u16x8, a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_u16x8_sse2(m: u16x8, a: u16x8, b: u16x8) u16x8 {
    let k = xi(m);
    return xiv::<u16, 8>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Sse2])
fn lanes_to_mask_u16x8(m: u16x8) mask8 {
    return (_mm_movemask_epi8(_mm_packs_epi16(xi(m), _mm_setzero_si128())) as u64 & 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Sse2])
fn any_lanes_u16x8(m: u16x8) bool {
    return _mm_movemask_epi8(xi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Sse2])
fn all_lanes_u16x8(m: u16x8) bool {
    return _mm_movemask_epi8(xi(m)) == 65535;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Sse2])
fn mask_to_lanes_u16x8(m: mask8) u16x8 {
    let b = _mm_setr_epi16(1, 2, 4, 8, 16, 32, 64, 128);
    return xiv::<u16, 8>(_mm_cmpeq_epi16(_mm_and_si128(_mm_set1_epi16((m as u64) as i16), b), b));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_eq_u16x8(a: u16x8, b: u16x8) mask8 {
    return ((unsafe _mm_cmp_epu16_mask(xi(a), xi(b), 0)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ne_u16x8(a: u16x8, b: u16x8) mask8 {
    return ((unsafe _mm_cmp_epu16_mask(xi(a), xi(b), 4)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_lt_u16x8(a: u16x8, b: u16x8) mask8 {
    return ((unsafe _mm_cmp_epu16_mask(xi(a), xi(b), 1)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_le_u16x8(a: u16x8, b: u16x8) mask8 {
    return ((unsafe _mm_cmp_epu16_mask(xi(a), xi(b), 2)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_gt_u16x8(a: u16x8, b: u16x8) mask8 {
    return ((unsafe _mm_cmp_epu16_mask(xi(a), xi(b), 6)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn cmp_ge_u16x8(a: u16x8, b: u16x8) mask8 {
    return ((unsafe _mm_cmp_epu16_mask(xi(a), xi(b), 5)) as u64) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn choose_u16x8(m: mask8, a: u16x8, b: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_mask_blend_epi16((m as u64) as u8, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_cmpeq_epi32(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_xor_si128(_mm_cmpeq_epi32(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_cmpgt_epi32(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_xor_si128(_mm_cmpgt_epi32(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_cmpgt_epi32(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_xor_si128(_mm_cmpgt_epi32(y, x), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_i32x4(m: u32x4, a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_i32x4_sse2(m: u32x4, a: i32x4, b: i32x4) i32x4 {
    let k = xi(m);
    return xiv::<i32, 4>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_i32x4(a: i32x4, b: i32x4) mask4 {
    return ((unsafe _mm_cmp_epi32_mask(xi(a), xi(b), 0)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_i32x4(a: i32x4, b: i32x4) mask4 {
    return ((unsafe _mm_cmp_epi32_mask(xi(a), xi(b), 4)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_i32x4(a: i32x4, b: i32x4) mask4 {
    return ((unsafe _mm_cmp_epi32_mask(xi(a), xi(b), 1)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_i32x4(a: i32x4, b: i32x4) mask4 {
    return ((unsafe _mm_cmp_epi32_mask(xi(a), xi(b), 2)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_i32x4(a: i32x4, b: i32x4) mask4 {
    return ((unsafe _mm_cmp_epi32_mask(xi(a), xi(b), 6)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_i32x4(a: i32x4, b: i32x4) mask4 {
    return ((unsafe _mm_cmp_epi32_mask(xi(a), xi(b), 5)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_i32x4(m: mask4, a: i32x4, b: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_mask_blend_epi32((m as u64) as u8, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_cmpeq_epi32(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(_mm_xor_si128(_mm_cmpeq_epi32(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(
        _mm_cmpgt_epi32(_mm_xor_si128(y, _mm_set1_epi32(-2147483648)), _mm_xor_si128(x, _mm_set1_epi32(-2147483648))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(
        _mm_xor_si128(
            _mm_cmpgt_epi32(
                _mm_xor_si128(x, _mm_set1_epi32(-2147483648)),
                _mm_xor_si128(y, _mm_set1_epi32(-2147483648)),
            ),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(
        _mm_cmpgt_epi32(_mm_xor_si128(x, _mm_set1_epi32(-2147483648)), _mm_xor_si128(y, _mm_set1_epi32(-2147483648))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u32, 4>(
        _mm_xor_si128(
            _mm_cmpgt_epi32(
                _mm_xor_si128(y, _mm_set1_epi32(-2147483648)),
                _mm_xor_si128(x, _mm_set1_epi32(-2147483648)),
            ),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_u32x4(m: u32x4, a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_u32x4_sse2(m: u32x4, a: u32x4, b: u32x4) u32x4 {
    let k = xi(m);
    return xiv::<u32, 4>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Sse2])
fn lanes_to_mask_u32x4(m: u32x4) mask4 {
    return (_mm_movemask_ps(_mm_castsi128_ps(xi(m))) as u64 & 15) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Sse2])
fn any_lanes_u32x4(m: u32x4) bool {
    return _mm_movemask_epi8(xi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Sse2])
fn all_lanes_u32x4(m: u32x4) bool {
    return _mm_movemask_epi8(xi(m)) == 65535;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Sse2])
fn mask_to_lanes_u32x4(m: mask4) u32x4 {
    let b = _mm_setr_epi32(1, 2, 4, 8);
    return xiv::<u32, 4>(_mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_u32x4(a: u32x4, b: u32x4) mask4 {
    return ((unsafe _mm_cmp_epu32_mask(xi(a), xi(b), 0)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_u32x4(a: u32x4, b: u32x4) mask4 {
    return ((unsafe _mm_cmp_epu32_mask(xi(a), xi(b), 4)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_u32x4(a: u32x4, b: u32x4) mask4 {
    return ((unsafe _mm_cmp_epu32_mask(xi(a), xi(b), 1)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_u32x4(a: u32x4, b: u32x4) mask4 {
    return ((unsafe _mm_cmp_epu32_mask(xi(a), xi(b), 2)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_u32x4(a: u32x4, b: u32x4) mask4 {
    return ((unsafe _mm_cmp_epu32_mask(xi(a), xi(b), 6)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_u32x4(a: u32x4, b: u32x4) mask4 {
    return ((unsafe _mm_cmp_epu32_mask(xi(a), xi(b), 5)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_u32x4(m: mask4, a: u32x4, b: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_mask_blend_epi32((m as u64) as u8, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse41])
fn cmp_eq_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_cmpeq_epi64(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse41])
fn cmp_ne_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_xor_si128(_mm_cmpeq_epi64(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse42])
fn cmp_lt_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_cmpgt_epi64(y, x));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse42])
fn cmp_le_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_xor_si128(_mm_cmpgt_epi64(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse42])
fn cmp_gt_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_cmpgt_epi64(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse42])
fn cmp_ge_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_xor_si128(_mm_cmpgt_epi64(y, x), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_i64x2(m: u64x2, a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_i64x2_sse2(m: u64x2, a: i64x2, b: i64x2) i64x2 {
    let k = xi(m);
    return xiv::<i64, 2>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_i64x2(a: i64x2, b: i64x2) mask2 {
    return ((unsafe _mm_cmp_epi64_mask(xi(a), xi(b), 0)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_i64x2(a: i64x2, b: i64x2) mask2 {
    return ((unsafe _mm_cmp_epi64_mask(xi(a), xi(b), 4)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_i64x2(a: i64x2, b: i64x2) mask2 {
    return ((unsafe _mm_cmp_epi64_mask(xi(a), xi(b), 1)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_i64x2(a: i64x2, b: i64x2) mask2 {
    return ((unsafe _mm_cmp_epi64_mask(xi(a), xi(b), 2)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_i64x2(a: i64x2, b: i64x2) mask2 {
    return ((unsafe _mm_cmp_epi64_mask(xi(a), xi(b), 6)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_i64x2(a: i64x2, b: i64x2) mask2 {
    return ((unsafe _mm_cmp_epi64_mask(xi(a), xi(b), 5)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_i64x2(m: mask2, a: i64x2, b: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_mask_blend_epi64((m as u64) as u8, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse41])
fn cmp_eq_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_cmpeq_epi64(x, y));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse41])
fn cmp_ne_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(_mm_xor_si128(_mm_cmpeq_epi64(x, y), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse42])
fn cmp_lt_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(
        _mm_cmpgt_epi64(
            _mm_xor_si128(y, _mm_set1_epi64x(-9223372036854775807 - 1)),
            _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse42])
fn cmp_le_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(
        _mm_xor_si128(
            _mm_cmpgt_epi64(
                _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
                _mm_xor_si128(y, _mm_set1_epi64x(-9223372036854775807 - 1)),
            ),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse42])
fn cmp_gt_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(
        _mm_cmpgt_epi64(
            _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
            _mm_xor_si128(y, _mm_set1_epi64x(-9223372036854775807 - 1)),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse42])
fn cmp_ge_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    return xiv::<u64, 2>(
        _mm_xor_si128(
            _mm_cmpgt_epi64(
                _mm_xor_si128(y, _mm_set1_epi64x(-9223372036854775807 - 1)),
                _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
            ),
            _mm_set1_epi32(-1),
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_u64x2(m: u64x2, a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_blendv_epi8(xi(b), xi(a), xi(m)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_u64x2_sse2(m: u64x2, a: u64x2, b: u64x2) u64x2 {
    let k = xi(m);
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Sse2])
fn lanes_to_mask_u64x2(m: u64x2) mask2 {
    return (_mm_movemask_pd(_mm_castsi128_pd(xi(m))) as u64 & 3) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Sse2])
fn any_lanes_u64x2(m: u64x2) bool {
    return _mm_movemask_epi8(xi(m)) != 0;
}

@arch(x86_64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Sse2])
fn all_lanes_u64x2(m: u64x2) bool {
    return _mm_movemask_epi8(xi(m)) == 65535;
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Sse41])
fn mask_to_lanes_u64x2(m: mask2) u64x2 {
    let b = _mm_set_epi64x(2, 1);
    return xiv::<u64, 2>(_mm_cmpeq_epi64(_mm_and_si128(_mm_set1_epi64x((m as u64) as i64), b), b));
}

@arch(x86_64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Sse2])
fn mask_to_lanes_u64x2_sse2(m: mask2) u64x2 {
    let b = _mm_set_epi32(0, 2, 0, 1);
    return xiv::<u64, 2>(
        _mm_shuffle_epi32(_mm_cmpeq_epi32(_mm_and_si128(_mm_set1_epi32((m as u64) as i32), b), b), 160),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_u64x2(a: u64x2, b: u64x2) mask2 {
    return ((unsafe _mm_cmp_epu64_mask(xi(a), xi(b), 0)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_u64x2(a: u64x2, b: u64x2) mask2 {
    return ((unsafe _mm_cmp_epu64_mask(xi(a), xi(b), 4)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_u64x2(a: u64x2, b: u64x2) mask2 {
    return ((unsafe _mm_cmp_epu64_mask(xi(a), xi(b), 1)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_u64x2(a: u64x2, b: u64x2) mask2 {
    return ((unsafe _mm_cmp_epu64_mask(xi(a), xi(b), 2)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_u64x2(a: u64x2, b: u64x2) mask2 {
    return ((unsafe _mm_cmp_epu64_mask(xi(a), xi(b), 6)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_u64x2(a: u64x2, b: u64x2) mask2 {
    return ((unsafe _mm_cmp_epu64_mask(xi(a), xi(b), 5)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_u64x2(m: mask2, a: u64x2, b: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_mask_blend_epi64((m as u64) as u8, xi(b), xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    let x = xf(a);
    let y = xf(b);
    return xiv::<u32, 4>(_mm_castps_si128(_mm_cmpeq_ps(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    let x = xf(a);
    let y = xf(b);
    return xiv::<u32, 4>(_mm_castps_si128(_mm_cmpneq_ps(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    let x = xf(a);
    let y = xf(b);
    return xiv::<u32, 4>(_mm_castps_si128(_mm_cmplt_ps(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    let x = xf(a);
    let y = xf(b);
    return xiv::<u32, 4>(_mm_castps_si128(_mm_cmple_ps(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    let x = xf(a);
    let y = xf(b);
    return xiv::<u32, 4>(_mm_castps_si128(_mm_cmplt_ps(y, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    let x = xf(a);
    let y = xf(b);
    return xiv::<u32, 4>(_mm_castps_si128(_mm_cmple_ps(y, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_f32x4(m: u32x4, a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_blendv_ps(xf(b), xf(a), _mm_castsi128_ps(xi(m))));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_f32x4_sse2(m: u32x4, a: f32x4, b: f32x4) f32x4 {
    let k = xi(m);
    return xiv::<f32, 4>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_f32x4(a: f32x4, b: f32x4) mask4 {
    return ((unsafe _mm_cmp_ps_mask(xf(a), xf(b), 0)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_f32x4(a: f32x4, b: f32x4) mask4 {
    return ((unsafe _mm_cmp_ps_mask(xf(a), xf(b), 4)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_f32x4(a: f32x4, b: f32x4) mask4 {
    return ((unsafe _mm_cmp_ps_mask(xf(a), xf(b), 17)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_f32x4(a: f32x4, b: f32x4) mask4 {
    return ((unsafe _mm_cmp_ps_mask(xf(a), xf(b), 18)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_f32x4(a: f32x4, b: f32x4) mask4 {
    return ((unsafe _mm_cmp_ps_mask(xf(a), xf(b), 30)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_f32x4(a: f32x4, b: f32x4) mask4 {
    return ((unsafe _mm_cmp_ps_mask(xf(a), xf(b), 29)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_f32x4(m: mask4, a: f32x4, b: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_mask_blend_ps((m as u64) as u8, xf(b), xf(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    let x = xd(a);
    let y = xd(b);
    return xiv::<u64, 2>(_mm_castpd_si128(_mm_cmpeq_pd(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    let x = xd(a);
    let y = xd(b);
    return xiv::<u64, 2>(_mm_castpd_si128(_mm_cmpneq_pd(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    let x = xd(a);
    let y = xd(b);
    return xiv::<u64, 2>(_mm_castpd_si128(_mm_cmplt_pd(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    let x = xd(a);
    let y = xd(b);
    return xiv::<u64, 2>(_mm_castpd_si128(_mm_cmple_pd(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    let x = xd(a);
    let y = xd(b);
    return xiv::<u64, 2>(_mm_castpd_si128(_mm_cmplt_pd(y, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    let x = xd(a);
    let y = xd(b);
    return xiv::<u64, 2>(_mm_castpd_si128(_mm_cmple_pd(y, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse41])
fn choose_lanes_f64x2(m: u64x2, a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_blendv_pd(xd(b), xd(a), _mm_castsi128_pd(xi(m))));
}

@arch(x86_64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Sse2])
fn choose_lanes_f64x2_sse2(m: u64x2, a: f64x2, b: f64x2) f64x2 {
    let k = xi(m);
    return xiv::<f64, 2>(_mm_or_si128(_mm_and_si128(k, xi(a)), _mm_andnot_si128(k, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEq, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_eq_f64x2(a: f64x2, b: f64x2) mask2 {
    return ((unsafe _mm_cmp_pd_mask(xd(a), xd(b), 0)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ne_f64x2(a: f64x2, b: f64x2) mask2 {
    return ((unsafe _mm_cmp_pd_mask(xd(a), xd(b), 4)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_lt_f64x2(a: f64x2, b: f64x2) mask2 {
    return ((unsafe _mm_cmp_pd_mask(xd(a), xd(b), 17)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_le_f64x2(a: f64x2, b: f64x2) mask2 {
    return ((unsafe _mm_cmp_pd_mask(xd(a), xd(b), 18)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGt, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_gt_f64x2(a: f64x2, b: f64x2) mask2 {
    return ((unsafe _mm_cmp_pd_mask(xd(a), xd(b), 30)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGe, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cmp_ge_f64x2(a: f64x2, b: f64x2) mask2 {
    return ((unsafe _mm_cmp_pd_mask(xd(a), xd(b), 29)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::Choose, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn choose_f64x2(m: mask2, a: f64x2, b: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_mask_blend_pd((m as u64) as u8, xd(b), xd(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse2])
fn overflow_add_i8x16(a: i8x16, b: i8x16) mask16 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_add_epi8(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, r), _mm_xor_si128(y, r));
    return (_mm_movemask_epi8(o) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse2])
fn overflow_sub_i8x16(a: i8x16, b: i8x16) mask16 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_sub_epi8(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(x, r));
    return (_mm_movemask_epi8(o) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse2])
fn overflow_add_u8x16(a: u8x16, b: u8x16) mask16 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi8(
        _mm_xor_si128(x, _mm_set1_epi8(-128)),
        _mm_xor_si128(_mm_add_epi8(x, y), _mm_set1_epi8(-128)),
    );
    return (_mm_movemask_epi8(o) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse2])
fn overflow_sub_u8x16(a: u8x16, b: u8x16) mask16 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi8(_mm_xor_si128(y, _mm_set1_epi8(-128)), _mm_xor_si128(x, _mm_set1_epi8(-128)));
    return (_mm_movemask_epi8(o) as u64) as mask16;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse2])
fn overflow_add_i16x8(a: i16x8, b: i16x8) mask8 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_add_epi16(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, r), _mm_xor_si128(y, r));
    return (_mm_movemask_epi8(_mm_packs_epi16(o, _mm_setzero_si128())) as u64 & 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse2])
fn overflow_sub_i16x8(a: i16x8, b: i16x8) mask8 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_sub_epi16(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(x, r));
    return (_mm_movemask_epi8(_mm_packs_epi16(o, _mm_setzero_si128())) as u64 & 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Sse2])
fn overflow_mul_i16x8(a: i16x8, b: i16x8) mask8 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_xor_si128(_mm_mulhi_epi16(x, y), _mm_srai_epi16(_mm_mullo_epi16(x, y), 15));
    return (_mm_movemask_epi8(_mm_packs_epi16(_mm_cmpeq_epi16(o, _mm_setzero_si128()), _mm_setzero_si128())) as u64 & 255 ^ 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse2])
fn overflow_add_u16x8(a: u16x8, b: u16x8) mask8 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi16(
        _mm_xor_si128(x, _mm_set1_epi16(-32768)),
        _mm_xor_si128(_mm_add_epi16(x, y), _mm_set1_epi16(-32768)),
    );
    return (_mm_movemask_epi8(_mm_packs_epi16(o, _mm_setzero_si128())) as u64 & 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse2])
fn overflow_sub_u16x8(a: u16x8, b: u16x8) mask8 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi16(_mm_xor_si128(y, _mm_set1_epi16(-32768)), _mm_xor_si128(x, _mm_set1_epi16(-32768)));
    return (_mm_movemask_epi8(_mm_packs_epi16(o, _mm_setzero_si128())) as u64 & 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Sse2])
fn overflow_mul_u16x8(a: u16x8, b: u16x8) mask8 {
    let o = _mm_mulhi_epu16(xi(a), xi(b));
    return (_mm_movemask_epi8(_mm_packs_epi16(_mm_cmpeq_epi16(o, _mm_setzero_si128()), _mm_setzero_si128())) as u64 & 255 ^ 255) as mask8;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse2])
fn overflow_add_i32x4(a: i32x4, b: i32x4) mask4 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_add_epi32(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, r), _mm_xor_si128(y, r));
    return (_mm_movemask_ps(_mm_castsi128_ps(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse2])
fn overflow_sub_i32x4(a: i32x4, b: i32x4) mask4 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_sub_epi32(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(x, r));
    return (_mm_movemask_ps(_mm_castsi128_ps(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse2])
fn overflow_add_u32x4(a: u32x4, b: u32x4) mask4 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi32(
        _mm_xor_si128(x, _mm_set1_epi32(-2147483648)),
        _mm_xor_si128(_mm_add_epi32(x, y), _mm_set1_epi32(-2147483648)),
    );
    return (_mm_movemask_ps(_mm_castsi128_ps(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse2])
fn overflow_sub_u32x4(a: u32x4, b: u32x4) mask4 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi32(
        _mm_xor_si128(y, _mm_set1_epi32(-2147483648)),
        _mm_xor_si128(x, _mm_set1_epi32(-2147483648)),
    );
    return (_mm_movemask_ps(_mm_castsi128_ps(o)) as u64) as mask4;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse2])
fn overflow_add_i64x2(a: i64x2, b: i64x2) mask2 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_add_epi64(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, r), _mm_xor_si128(y, r));
    return (_mm_movemask_pd(_mm_castsi128_pd(o)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse2])
fn overflow_sub_i64x2(a: i64x2, b: i64x2) mask2 {
    let x = xi(a);
    let y = xi(b);
    let r = _mm_sub_epi64(x, y);
    let o = _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(x, r));
    return (_mm_movemask_pd(_mm_castsi128_pd(o)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Sse42])
fn overflow_add_u64x2(a: u64x2, b: u64x2) mask2 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi64(
        _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
        _mm_xor_si128(_mm_add_epi64(x, y), _mm_set1_epi64x(-9223372036854775807 - 1)),
    );
    return (_mm_movemask_pd(_mm_castsi128_pd(o)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Sse42])
fn overflow_sub_u64x2(a: u64x2, b: u64x2) mask2 {
    let x = xi(a);
    let y = xi(b);
    let o = _mm_cmpgt_epi64(
        _mm_xor_si128(y, _mm_set1_epi64x(-9223372036854775807 - 1)),
        _mm_xor_si128(x, _mm_set1_epi64x(-9223372036854775807 - 1)),
    );
    return (_mm_movemask_pd(_mm_castsi128_pd(o)) as u64) as mask2;
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_i8x16(a: i8x16, n: i8) i8x16 {
    return xiv::<i8, 16>(
        _mm_and_si128(_mm_sll_epi16(xi(a), _mm_cvtsi32_si128(n)), _mm_set1_epi8(((255u32 << n as u32) as u8) as i8)),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_i8x16(a: i8x16, n: i8) i8x16 {
    let m = _mm_set1_epi8(((128u32 >> n as u32) as u8) as i8);
    return xiv::<i8, 16>(
        _mm_sub_epi8(
            _mm_xor_si128(
                _mm_and_si128(
                    _mm_srl_epi16(xi(a), _mm_cvtsi32_si128(n)),
                    _mm_set1_epi8(((255u32 >> n as u32) as u8) as i8),
                ),
                m,
            ),
            m,
        ),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_u8x16(a: u8x16, n: u8) u8x16 {
    return xiv::<u8, 16>(
        _mm_and_si128(_mm_sll_epi16(xi(a), _mm_cvtsi32_si128(n)), _mm_set1_epi8(((255u32 << n as u32) as u8) as i8)),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_u8x16(a: u8x16, n: u8) u8x16 {
    return xiv::<u8, 16>(
        _mm_and_si128(_mm_srl_epi16(xi(a), _mm_cvtsi32_si128(n)), _mm_set1_epi8(((255u32 >> n as u32) as u8) as i8)),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_i16x8(a: i16x8, n: i16) i16x8 {
    return xiv::<i16, 8>(_mm_sll_epi16(xi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_i16x8(a: i16x8, n: i16) i16x8 {
    return xiv::<i16, 8>(_mm_sra_epi16(xi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shl_i16x8(a: i16x8, n: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_sllv_epi16(xi(a), _mm_and_si128(xi(n), _mm_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shr_i16x8(a: i16x8, n: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_srav_epi16(xi(a), _mm_and_si128(xi(n), _mm_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_u16x8(a: u16x8, n: u16) u16x8 {
    return xiv::<u16, 8>(_mm_sll_epi16(xi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_u16x8(a: u16x8, n: u16) u16x8 {
    return xiv::<u16, 8>(_mm_srl_epi16(xi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shl_u16x8(a: u16x8, n: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_sllv_epi16(xi(a), _mm_and_si128(xi(n), _mm_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512bw, cpu::Feature::Avx512vl])
fn wrapping_shr_u16x8(a: u16x8, n: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_srlv_epi16(xi(a), _mm_and_si128(xi(n), _mm_set1_epi16(15))));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_i32x4(a: i32x4, n: i32) i32x4 {
    return xiv::<i32, 4>(_mm_sll_epi32(xi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_i32x4(a: i32x4, n: i32) i32x4 {
    return xiv::<i32, 4>(_mm_sra_epi32(xi(a), _mm_cvtsi32_si128(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_i32x4(a: i32x4, n: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_rolv_epi32(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_i32x4(a: i32x4, n: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_rorv_epi32(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_u32x4(a: u32x4, n: u32) u32x4 {
    return xiv::<u32, 4>(_mm_sll_epi32(xi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_u32x4(a: u32x4, n: u32) u32x4 {
    return xiv::<u32, 4>(_mm_srl_epi32(xi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_u32x4(a: u32x4, n: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_rolv_epi32(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_u32x4(a: u32x4, n: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_rorv_epi32(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_i64x2(a: i64x2, n: i64) i64x2 {
    return xiv::<i64, 2>(_mm_sll_epi64(xi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn shr_scalar_i64x2(a: i64x2, n: i64) i64x2 {
    return xiv::<i64, 2>(_mm_sra_epi64(xi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_i64x2_sse2(a: i64x2, n: i64) i64x2 {
    let m = _mm_set1_epi64x((1u64 << (63 - n) as u64) as i64);
    return xiv::<i64, 2>(_mm_sub_epi64(_mm_xor_si128(_mm_srl_epi64(xi(a), _mm_cvtsi32_si128(n as i32)), m), m));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn wrapping_shr_i64x2(a: i64x2, n: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_srav_epi64(xi(a), _mm_and_si128(xi(n), _mm_set1_epi64x(63))));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_i64x2(a: i64x2, n: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_rolv_epi64(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_i64x2(a: i64x2, n: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_rorv_epi64(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Sse2])
fn shl_scalar_u64x2(a: u64x2, n: u64) u64x2 {
    return xiv::<u64, 2>(_mm_sll_epi64(xi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Sse2])
fn shr_scalar_u64x2(a: u64x2, n: u64) u64x2 {
    return xiv::<u64, 2>(_mm_srl_epi64(xi(a), _mm_cvtsi32_si128(n as i32)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_left_u64x2(a: u64x2, n: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_rolv_epi64(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn rotate_right_u64x2(a: u64x2, n: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_rorv_epi64(xi(a), xi(n)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_i8x16(a: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_popcnt_epi8(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_i8x16_ssse3(a: i8x16) i8x16 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    return xiv::<i8, 16>(c);
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_u8x16(a: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_popcnt_epi8(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_u8x16_ssse3(a: u8x16) u8x16 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    return xiv::<u8, 16>(c);
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_i16x8(a: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_popcnt_epi16(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_i16x8_ssse3(a: i16x8) i16x8 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    return xiv::<i16, 8>(_mm_add_epi16(_mm_and_si128(c, _mm_set1_epi16(255)), _mm_srli_epi16(c, 8)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512bitalg, cpu::Feature::Avx512vl])
fn count_ones_u16x8(a: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_popcnt_epi16(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_u16x8_ssse3(a: u16x8) u16x8 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    return xiv::<u16, 8>(_mm_add_epi16(_mm_and_si128(c, _mm_set1_epi16(255)), _mm_srli_epi16(c, 8)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_i32x4(a: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_popcnt_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_i32x4(a: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_lzcnt_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_i32x4_ssse3(a: i32x4) i32x4 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    let h = _mm_add_epi16(_mm_and_si128(c, _mm_set1_epi16(255)), _mm_srli_epi16(c, 8));
    return xiv::<i32, 4>(_mm_add_epi32(_mm_and_si128(h, _mm_set1_epi32(65535)), _mm_srli_epi32(h, 16)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_u32x4(a: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_popcnt_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_u32x4(a: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_lzcnt_epi32(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_u32x4_ssse3(a: u32x4) u32x4 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    let h = _mm_add_epi16(_mm_and_si128(c, _mm_set1_epi16(255)), _mm_srli_epi16(c, 8));
    return xiv::<u32, 4>(_mm_add_epi32(_mm_and_si128(h, _mm_set1_epi32(65535)), _mm_srli_epi32(h, 16)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_i64x2(a: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_popcnt_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_i64x2(a: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_lzcnt_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_i64x2_ssse3(a: i64x2) i64x2 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    return xiv::<i64, 2>(_mm_sad_epu8(c, _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Avx512vpopcntdq, cpu::Feature::Avx512vl])
fn count_ones_u64x2(a: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_popcnt_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Avx512cd, cpu::Feature::Avx512vl])
fn leading_zeros_u64x2(a: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_lzcnt_epi64(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Ssse3])
fn count_ones_u64x2_ssse3(a: u64x2) u64x2 {
    let x = xi(a);
    let lo = _mm_set1_epi8(15);
    let tab = _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    let c = _mm_add_epi8(
        _mm_shuffle_epi8(tab, _mm_and_si128(x, lo)),
        _mm_shuffle_epi8(tab, _mm_and_si128(_mm_srli_epi16(x, 4), lo)),
    );
    return xiv::<u64, 2>(_mm_sad_epu8(c, _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_f32x4(a: f32x4, b: f32x4) f32x4 {
    let x = xf(a);
    let y = xf(b);
    let r = _mm_or_ps(
        _mm_and_ps(_mm_cmpeq_ps(x, y), _mm_or_ps(x, y)),
        _mm_andnot_ps(_mm_cmpeq_ps(x, y), _mm_min_ps(x, y)),
    );
    let xq = _mm_or_ps(x, _mm_and_ps(_mm_cmpunord_ps(x, x), _mm_castsi128_ps(_mm_set1_epi32(0x00400000))));
    return xfv::<f32, 4>(_mm_or_ps(_mm_and_ps(_mm_cmpunord_ps(y, y), xq), _mm_andnot_ps(_mm_cmpunord_ps(y, y), r)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_f32x4(a: f32x4, b: f32x4) f32x4 {
    let x = xf(a);
    let y = xf(b);
    let r = _mm_or_ps(
        _mm_and_ps(_mm_cmpeq_ps(x, y), _mm_and_ps(x, y)),
        _mm_andnot_ps(_mm_cmpeq_ps(x, y), _mm_max_ps(x, y)),
    );
    let xq = _mm_or_ps(x, _mm_and_ps(_mm_cmpunord_ps(x, x), _mm_castsi128_ps(_mm_set1_epi32(0x00400000))));
    return xfv::<f32, 4>(_mm_or_ps(_mm_and_ps(_mm_cmpunord_ps(y, y), xq), _mm_andnot_ps(_mm_cmpunord_ps(y, y), r)));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Sse2])
fn minimum_f32x4(a: f32x4, b: f32x4) f32x4 {
    let x = xf(a);
    let y = xf(b);
    let r = _mm_or_ps(
        _mm_and_ps(_mm_cmpeq_ps(x, y), _mm_or_ps(x, y)),
        _mm_andnot_ps(_mm_cmpeq_ps(x, y), _mm_min_ps(x, y)),
    );
    return xfv::<f32, 4>(_mm_or_ps(r, _mm_cmpunord_ps(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Sse2])
fn maximum_f32x4(a: f32x4, b: f32x4) f32x4 {
    let x = xf(a);
    let y = xf(b);
    let r = _mm_or_ps(
        _mm_and_ps(_mm_cmpeq_ps(x, y), _mm_and_ps(x, y)),
        _mm_andnot_ps(_mm_cmpeq_ps(x, y), _mm_max_ps(x, y)),
    );
    return xfv::<f32, 4>(_mm_or_ps(r, _mm_cmpunord_ps(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_f64x2(a: f64x2, b: f64x2) f64x2 {
    let x = xd(a);
    let y = xd(b);
    let r = _mm_or_pd(
        _mm_and_pd(_mm_cmpeq_pd(x, y), _mm_or_pd(x, y)),
        _mm_andnot_pd(_mm_cmpeq_pd(x, y), _mm_min_pd(x, y)),
    );
    let xq = _mm_or_pd(x, _mm_and_pd(_mm_cmpunord_pd(x, x), _mm_castsi128_pd(_mm_set1_epi64x(0x0008000000000000))));
    return xdv::<f64, 2>(_mm_or_pd(_mm_and_pd(_mm_cmpunord_pd(y, y), xq), _mm_andnot_pd(_mm_cmpunord_pd(y, y), r)));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_f64x2(a: f64x2, b: f64x2) f64x2 {
    let x = xd(a);
    let y = xd(b);
    let r = _mm_or_pd(
        _mm_and_pd(_mm_cmpeq_pd(x, y), _mm_and_pd(x, y)),
        _mm_andnot_pd(_mm_cmpeq_pd(x, y), _mm_max_pd(x, y)),
    );
    let xq = _mm_or_pd(x, _mm_and_pd(_mm_cmpunord_pd(x, x), _mm_castsi128_pd(_mm_set1_epi64x(0x0008000000000000))));
    return xdv::<f64, 2>(_mm_or_pd(_mm_and_pd(_mm_cmpunord_pd(y, y), xq), _mm_andnot_pd(_mm_cmpunord_pd(y, y), r)));
}

@arch(x86_64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Sse2])
fn minimum_f64x2(a: f64x2, b: f64x2) f64x2 {
    let x = xd(a);
    let y = xd(b);
    let r = _mm_or_pd(
        _mm_and_pd(_mm_cmpeq_pd(x, y), _mm_or_pd(x, y)),
        _mm_andnot_pd(_mm_cmpeq_pd(x, y), _mm_min_pd(x, y)),
    );
    return xdv::<f64, 2>(_mm_or_pd(r, _mm_cmpunord_pd(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Sse2])
fn maximum_f64x2(a: f64x2, b: f64x2) f64x2 {
    let x = xd(a);
    let y = xd(b);
    let r = _mm_or_pd(
        _mm_and_pd(_mm_cmpeq_pd(x, y), _mm_and_pd(x, y)),
        _mm_andnot_pd(_mm_cmpeq_pd(x, y), _mm_max_pd(x, y)),
    );
    return xdv::<f64, 2>(_mm_or_pd(r, _mm_cmpunord_pd(x, y)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_i8x16_u8x16(a: i8x16) u8x16 {
    return xiv::<u8, 16>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_u8x16_i8x16(a: u8x16) i8x16 {
    return xiv::<i8, 16>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_i16x8_u16x8(a: i16x8) u16x8 {
    return xiv::<u16, 8>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_u16x8_i16x8(a: u16x8) i16x8 {
    return xiv::<i16, 8>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_i32x4_u32x4(a: i32x4) u32x4 {
    return xiv::<u32, 4>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_u32x4_i32x4(a: u32x4) i32x4 {
    return xiv::<i32, 4>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_i64x2_u64x2(a: i64x2) u64x2 {
    return xiv::<u64, 2>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_u64x2_i64x2(a: u64x2) i64x2 {
    return xiv::<i64, 2>(xi(a));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_i32x4_f32x4(a: i32x4) f32x4 {
    return xfv::<f32, 4>(_mm_cvtepi32_ps(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_f32x4_i32x4(a: f32x4) i32x4 {
    let x = xf(a);
    let r = _mm_cvttps_epi32(x);
    let big = _mm_castps_si128(_mm_cmpge_ps(x, _mm_castsi128_ps(_mm_set1_epi32(1325400064))));
    let ord = _mm_castps_si128(_mm_cmpord_ps(x, x));
    return xiv::<i32, 4>(_mm_and_si128(_mm_xor_si128(r, big), ord));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_f32x4_u32x4(a: f32x4) u32x4 {
    let x = _mm_max_ps(xf(a), _mm_setzero_ps());
    let h = _mm_castsi128_ps(_mm_set1_epi32(1325400064));
    let big = _mm_castps_si128(_mm_cmpge_ps(x, h));
    let lo = _mm_cvttps_epi32(x);
    let up = _mm_xor_si128(_mm_cvttps_epi32(_mm_sub_ps(x, h)), _mm_set1_epi32(-2147483648));
    let r = _mm_or_si128(_mm_and_si128(big, up), _mm_andnot_si128(big, lo));
    return xiv::<u32, 4>(
        _mm_or_si128(r, _mm_castps_si128(_mm_cmpge_ps(x, _mm_castsi128_ps(_mm_set1_epi32(1333788672))))),
    );
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_u32x4_f32x4(a: u32x4) f32x4 {
    let x = xi(a);
    let hi = _mm_mul_ps(_mm_cvtepi32_ps(_mm_srli_epi32(x, 16)), _mm_set1_ps(65536.0));
    return xfv::<f32, 4>(_mm_add_ps(hi, _mm_cvtepi32_ps(_mm_and_si128(x, _mm_set1_epi32(65535)))));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn cast_u32x4_f32x4_avx512vl(a: u32x4) f32x4 {
    return xfv::<f32, 4>(_mm_cvtepu32_ps(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn cast_i64x2_f64x2(a: i64x2) f64x2 {
    return xdv::<f64, 2>(_mm_cvtepi64_pd(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Avx512dq, cpu::Feature::Avx512vl])
fn cast_u64x2_f64x2(a: u64x2) f64x2 {
    return xdv::<f64, 2>(_mm_cvtepu64_pd(xi(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i8x8_i16x8(a: Simd<i8, 8>) i16x8 {
    return xiv::<i16, 8>(_mm_cvtepi8_epi16(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i8x8_u16x8(a: Simd<i8, 8>) u16x8 {
    return xiv::<u16, 8>(_mm_cvtepi8_epi16(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u8x8_i16x8(a: Simd<u8, 8>) i16x8 {
    return xiv::<i16, 8>(_mm_cvtepu8_epi16(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u8x8_u16x8(a: Simd<u8, 8>) u16x8 {
    return xiv::<u16, 8>(_mm_cvtepu8_epi16(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i16x4_i32x4(a: Simd<i16, 4>) i32x4 {
    return xiv::<i32, 4>(_mm_cvtepi16_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i16x4_u32x4(a: Simd<i16, 4>) u32x4 {
    return xiv::<u32, 4>(_mm_cvtepi16_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u16x4_i32x4(a: Simd<u16, 4>) i32x4 {
    return xiv::<i32, 4>(_mm_cvtepu16_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u16x4_u32x4(a: Simd<u16, 4>) u32x4 {
    return xiv::<u32, 4>(_mm_cvtepu16_epi32(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i32x2_i64x2(a: Simd<i32, 2>) i64x2 {
    return xiv::<i64, 2>(_mm_cvtepi32_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i32x2_u64x2(a: Simd<i32, 2>) u64x2 {
    return xiv::<u64, 2>(_mm_cvtepi32_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u32x2_i64x2(a: Simd<u32, 2>) i64x2 {
    return xiv::<i64, 2>(_mm_cvtepu32_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u32x2_u64x2(a: Simd<u32, 2>) u64x2 {
    return xiv::<u64, 2>(_mm_cvtepu32_epi64(xli(a)));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_i16x8_i8x8(a: i16x8) Simd<i8, 8> {
    return xliv::<i8, 8>(_mm_packus_epi16(_mm_and_si128(xi(a), _mm_set1_epi16(255)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_i16x8_u8x8(a: i16x8) Simd<u8, 8> {
    return xliv::<u8, 8>(_mm_packus_epi16(_mm_and_si128(xi(a), _mm_set1_epi16(255)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_u16x8_i8x8(a: u16x8) Simd<i8, 8> {
    return xliv::<i8, 8>(_mm_packus_epi16(_mm_and_si128(xi(a), _mm_set1_epi16(255)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_u16x8_u8x8(a: u16x8) Simd<u8, 8> {
    return xliv::<u8, 8>(_mm_packus_epi16(_mm_and_si128(xi(a), _mm_set1_epi16(255)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Sse2])
fn narrow_saturating_i16x8_i8x8(a: i16x8) Simd<i8, 8> {
    return xliv::<i8, 8>(_mm_packs_epi16(xi(a), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Sse2])
fn narrow_saturating_i16x8_u8x8(a: i16x8) Simd<u8, 8> {
    return xliv::<u8, 8>(_mm_packus_epi16(xi(a), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Sse41])
fn narrow_saturating_u16x8_u8x8(a: u16x8) Simd<u8, 8> {
    return xliv::<u8, 8>(_mm_packus_epi16(_mm_min_epu16(xi(a), _mm_set1_epi16(255)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i32x4_i16x4(a: i32x4) Simd<i16, 4> {
    return xliv::<i16, 4>(_mm_packus_epi32(_mm_and_si128(xi(a), _mm_set1_epi32(65535)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_i32x4_u16x4(a: i32x4) Simd<u16, 4> {
    return xliv::<u16, 4>(_mm_packus_epi32(_mm_and_si128(xi(a), _mm_set1_epi32(65535)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u32x4_i16x4(a: u32x4) Simd<i16, 4> {
    return xliv::<i16, 4>(_mm_packus_epi32(_mm_and_si128(xi(a), _mm_set1_epi32(65535)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse41])
fn cast_u32x4_u16x4(a: u32x4) Simd<u16, 4> {
    return xliv::<u16, 4>(_mm_packus_epi32(_mm_and_si128(xi(a), _mm_set1_epi32(65535)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Sse2])
fn narrow_saturating_i32x4_i16x4(a: i32x4) Simd<i16, 4> {
    return xliv::<i16, 4>(_mm_packs_epi32(xi(a), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Sse41])
fn narrow_saturating_i32x4_u16x4(a: i32x4) Simd<u16, 4> {
    return xliv::<u16, 4>(_mm_packus_epi32(xi(a), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Sse41])
fn narrow_saturating_u32x4_u16x4(a: u32x4) Simd<u16, 4> {
    return xliv::<u16, 4>(_mm_packus_epi32(_mm_min_epu32(xi(a), _mm_set1_epi32(65535)), _mm_setzero_si128()));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_f32x2_f64x2(a: Simd<f32, 2>) f64x2 {
    return xdv::<f64, 2>(_mm_cvtps_pd(_mm_castsi128_ps(xli(a))));
}

@arch(x86_64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Sse2])
fn cast_f64x2_f32x2(a: f64x2) Simd<f32, 2> {
    return xliv::<f32, 2>(_mm_castps_si128(_mm_cvtpd_ps(xd(a))));
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_i8x16(v: i8x16) i8 {
    let x = xi(v);
    let s = _mm_sad_epu8(x, _mm_setzero_si128());
    return _mm_cvtsi128_si32(_mm_add_epi64(s, _mm_unpackhi_epi64(s, s))) as i8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_i8x16(v: i8x16) i8 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_and_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_and_si128(s, _mm_srli_epi32(s, 16));
    s = _mm_and_si128(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as i8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_i8x16(v: i8x16) i8 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_or_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_or_si128(s, _mm_srli_epi32(s, 16));
    s = _mm_or_si128(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as i8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_i8x16(v: i8x16) i8 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_xor_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_xor_si128(s, _mm_srli_epi32(s, 16));
    s = _mm_xor_si128(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as i8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Sse41])
fn reduce_min_i8x16(v: i8x16) i8 {
    let mut s = xi(v);
    s = _mm_min_epi8(s, _mm_unpackhi_epi64(s, s));
    s = _mm_min_epi8(s, _mm_shuffle_epi32(s, 177));
    s = _mm_min_epi8(s, _mm_srli_epi32(s, 16));
    s = _mm_min_epi8(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as i8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Sse41])
fn reduce_max_i8x16(v: i8x16) i8 {
    let mut s = xi(v);
    s = _mm_max_epi8(s, _mm_unpackhi_epi64(s, s));
    s = _mm_max_epi8(s, _mm_shuffle_epi32(s, 177));
    s = _mm_max_epi8(s, _mm_srli_epi32(s, 16));
    s = _mm_max_epi8(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as i8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_u8x16(v: u8x16) u8 {
    let x = xi(v);
    let s = _mm_sad_epu8(x, _mm_setzero_si128());
    return _mm_cvtsi128_si32(_mm_add_epi64(s, _mm_unpackhi_epi64(s, s))) as u8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_u8x16(v: u8x16) u8 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_and_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_and_si128(s, _mm_srli_epi32(s, 16));
    s = _mm_and_si128(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as u8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_u8x16(v: u8x16) u8 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_or_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_or_si128(s, _mm_srli_epi32(s, 16));
    s = _mm_or_si128(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as u8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_u8x16(v: u8x16) u8 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_xor_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_xor_si128(s, _mm_srli_epi32(s, 16));
    s = _mm_xor_si128(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as u8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Sse2])
fn reduce_min_u8x16(v: u8x16) u8 {
    let mut s = xi(v);
    s = _mm_min_epu8(s, _mm_unpackhi_epi64(s, s));
    s = _mm_min_epu8(s, _mm_shuffle_epi32(s, 177));
    s = _mm_min_epu8(s, _mm_srli_epi32(s, 16));
    s = _mm_min_epu8(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as u8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Sse2])
fn reduce_max_u8x16(v: u8x16) u8 {
    let mut s = xi(v);
    s = _mm_max_epu8(s, _mm_unpackhi_epi64(s, s));
    s = _mm_max_epu8(s, _mm_shuffle_epi32(s, 177));
    s = _mm_max_epu8(s, _mm_srli_epi32(s, 16));
    s = _mm_max_epu8(s, _mm_srli_epi16(s, 8));
    return _mm_cvtsi128_si32(s) as u8;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_i16x8(v: i16x8) i16 {
    let x = xi(v);
    let s = _mm_madd_epi16(x, _mm_set1_epi16(1));
    let s2 = _mm_add_epi32(s, _mm_shuffle_epi32(s, 78));
    return _mm_cvtsi128_si32(_mm_add_epi32(s2, _mm_shuffle_epi32(s2, 177))) as i16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_i16x8(v: i16x8) i16 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_and_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_and_si128(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as i16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_i16x8(v: i16x8) i16 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_or_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_or_si128(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as i16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_i16x8(v: i16x8) i16 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_xor_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_xor_si128(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as i16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Sse2])
fn reduce_min_i16x8(v: i16x8) i16 {
    let mut s = xi(v);
    s = _mm_min_epi16(s, _mm_unpackhi_epi64(s, s));
    s = _mm_min_epi16(s, _mm_shuffle_epi32(s, 177));
    s = _mm_min_epi16(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as i16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Sse2])
fn reduce_max_i16x8(v: i16x8) i16 {
    let mut s = xi(v);
    s = _mm_max_epi16(s, _mm_unpackhi_epi64(s, s));
    s = _mm_max_epi16(s, _mm_shuffle_epi32(s, 177));
    s = _mm_max_epi16(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as i16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_u16x8(v: u16x8) u16 {
    let x = xi(v);
    let s = _mm_madd_epi16(x, _mm_set1_epi16(1));
    let s2 = _mm_add_epi32(s, _mm_shuffle_epi32(s, 78));
    return _mm_cvtsi128_si32(_mm_add_epi32(s2, _mm_shuffle_epi32(s2, 177))) as u16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_u16x8(v: u16x8) u16 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_and_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_and_si128(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as u16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_u16x8(v: u16x8) u16 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_or_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_or_si128(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as u16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_u16x8(v: u16x8) u16 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_xor_si128(s, _mm_shuffle_epi32(s, 177));
    s = _mm_xor_si128(s, _mm_srli_epi32(s, 16));
    return _mm_cvtsi128_si32(s) as u16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Sse41])
fn reduce_min_u16x8(v: u16x8) u16 {
    return _mm_cvtsi128_si32(_mm_minpos_epu16(xi(v))) as u16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Sse41])
fn reduce_max_u16x8(v: u16x8) u16 {
    return 65535 - _mm_cvtsi128_si32(_mm_minpos_epu16(_mm_xor_si128(xi(v), _mm_set1_epi32(-1)))) as u16;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_i32x4(v: i32x4) i32 {
    let x = xi(v);
    let s = _mm_add_epi32(x, _mm_shuffle_epi32(x, 78));
    return _mm_cvtsi128_si32(_mm_add_epi32(s, _mm_shuffle_epi32(s, 177)));
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_i32x4(v: i32x4) i32 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_and_si128(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_i32x4(v: i32x4) i32 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_or_si128(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_i32x4(v: i32x4) i32 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_xor_si128(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Sse41])
fn reduce_min_i32x4(v: i32x4) i32 {
    let mut s = xi(v);
    s = _mm_min_epi32(s, _mm_unpackhi_epi64(s, s));
    s = _mm_min_epi32(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Sse41])
fn reduce_max_i32x4(v: i32x4) i32 {
    let mut s = xi(v);
    s = _mm_max_epi32(s, _mm_unpackhi_epi64(s, s));
    s = _mm_max_epi32(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_u32x4(v: u32x4) u32 {
    let x = xi(v);
    let s = _mm_add_epi32(x, _mm_shuffle_epi32(x, 78));
    return _mm_cvtsi128_si32(_mm_add_epi32(s, _mm_shuffle_epi32(s, 177))) as u32;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_u32x4(v: u32x4) u32 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_and_si128(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s) as u32;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_u32x4(v: u32x4) u32 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_or_si128(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s) as u32;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_u32x4(v: u32x4) u32 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    s = _mm_xor_si128(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s) as u32;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Sse41])
fn reduce_min_u32x4(v: u32x4) u32 {
    let mut s = xi(v);
    s = _mm_min_epu32(s, _mm_unpackhi_epi64(s, s));
    s = _mm_min_epu32(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s) as u32;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Sse41])
fn reduce_max_u32x4(v: u32x4) u32 {
    let mut s = xi(v);
    s = _mm_max_epu32(s, _mm_unpackhi_epi64(s, s));
    s = _mm_max_epu32(s, _mm_shuffle_epi32(s, 177));
    return _mm_cvtsi128_si32(s) as u32;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_i64x2(v: i64x2) i64 {
    let x = xi(v);
    return _mm_cvtsi128_si64(_mm_add_epi64(x, _mm_unpackhi_epi64(x, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_i64x2(v: i64x2) i64 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    return _mm_cvtsi128_si64(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_i64x2(v: i64x2) i64 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    return _mm_cvtsi128_si64(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_i64x2(v: i64x2) i64 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    return _mm_cvtsi128_si64(s);
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Sse2])
fn reduce_add_u64x2(v: u64x2) u64 {
    let x = xi(v);
    return _mm_cvtsi128_si64(_mm_add_epi64(x, _mm_unpackhi_epi64(x, x))) as u64;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAnd, [cpu::Feature::Sse2])
fn reduce_and_u64x2(v: u64x2) u64 {
    let mut s = xi(v);
    s = _mm_and_si128(s, _mm_unpackhi_epi64(s, s));
    return _mm_cvtsi128_si64(s) as u64;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceOr, [cpu::Feature::Sse2])
fn reduce_or_u64x2(v: u64x2) u64 {
    let mut s = xi(v);
    s = _mm_or_si128(s, _mm_unpackhi_epi64(s, s));
    return _mm_cvtsi128_si64(s) as u64;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceXor, [cpu::Feature::Sse2])
fn reduce_xor_u64x2(v: u64x2) u64 {
    let mut s = xi(v);
    s = _mm_xor_si128(s, _mm_unpackhi_epi64(s, s));
    return _mm_cvtsi128_si64(s) as u64;
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAddTree, [cpu::Feature::Sse2])
fn reduce_add_tree_f32x4(v: f32x4) f32 {
    let x = xf(v);
    let h = _mm_add_ps(x, _mm_movehl_ps(x, x));
    return _mm_cvtss_f32(_mm_add_ss(h, _mm_shuffle_ps(h, h, 85)));
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMulTree, [cpu::Feature::Sse2])
fn reduce_mul_tree_f32x4(v: f32x4) f32 {
    let x = xf(v);
    let h = _mm_mul_ps(x, _mm_movehl_ps(x, x));
    return _mm_cvtss_f32(_mm_mul_ss(h, _mm_shuffle_ps(h, h, 85)));
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceAddTree, [cpu::Feature::Sse2])
fn reduce_add_tree_f64x2(v: f64x2) f64 {
    let x = xd(v);
    return _mm_cvtsd_f64(_mm_add_sd(x, _mm_unpackhi_pd(x, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::ReduceMulTree, [cpu::Feature::Sse2])
fn reduce_mul_tree_f64x2(v: f64x2) f64 {
    let x = xd(v);
    return _mm_cvtsd_f64(_mm_mul_sd(x, _mm_unpackhi_pd(x, x)));
}

@arch(x86_64)
@simd_impl(simd::Op::Dot, [cpu::Feature::Sse2])
fn dot_i16x8_i32(a: i16x8, b: i16x8) i32 {
    let s = _mm_madd_epi16(xi(a), xi(b));
    let s2 = _mm_add_epi32(s, _mm_shuffle_epi32(s, 78));
    return _mm_cvtsi128_si32(_mm_add_epi32(s2, _mm_shuffle_epi32(s2, 177)));
}

@arch(x86_64)
@simd_impl(simd::Op::SwizzleOrZero, [cpu::Feature::Ssse3])
fn swizzle_or_zero_i8x16(a: i8x16, idx: u8x16) i8x16 {
    return xiv::<i8, 16>(_mm_shuffle_epi8(xi(a), _mm_adds_epu8(xi(idx), _mm_set1_epi8(112))));
}

@arch(x86_64)
@simd_impl(simd::Op::SwizzleOrZero, [cpu::Feature::Ssse3])
fn swizzle_or_zero_u8x16(a: u8x16, idx: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_shuffle_epi8(xi(a), _mm_adds_epu8(xi(idx), _mm_set1_epi8(112))));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_i8x16(p: *const i8, m: mask16, fb: i8x16) i8x16 {
    return xiv::<i8, 16>(unsafe _mm_mask_loadu_epi8(xi(fb), (m as u64) as u16, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_i8x16(p: *mut i8, m: mask16, v: i8x16) {
    unsafe _mm_mask_storeu_epi8(p, (m as u64) as u16, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_i8x16(m: mask16, v: i8x16, fill: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_mask_compress_epi8(xi(fill), (m as u64) as u16, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_i8x16(m: mask16, v: i8x16, fill: i8x16) i8x16 {
    return xiv::<i8, 16>(_mm_mask_expand_epi8(xi(fill), (m as u64) as u16, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_u8x16(p: *const u8, m: mask16, fb: u8x16) u8x16 {
    return xiv::<u8, 16>(unsafe _mm_mask_loadu_epi8(xi(fb), (m as u64) as u16, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_u8x16(p: *mut u8, m: mask16, v: u8x16) {
    unsafe _mm_mask_storeu_epi8(p, (m as u64) as u16, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_u8x16(m: mask16, v: u8x16, fill: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_mask_compress_epi8(xi(fill), (m as u64) as u16, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_u8x16(m: mask16, v: u8x16, fill: u8x16) u8x16 {
    return xiv::<u8, 16>(_mm_mask_expand_epi8(xi(fill), (m as u64) as u16, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_i16x8(p: *const i16, m: mask8, fb: i16x8) i16x8 {
    return xiv::<i16, 8>(unsafe _mm_mask_loadu_epi16(xi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_i16x8(p: *mut i16, m: mask8, v: i16x8) {
    unsafe _mm_mask_storeu_epi16(p, (m as u64) as u8, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_i16x8(m: mask8, v: i16x8, fill: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_mask_compress_epi16(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_i16x8(m: mask8, v: i16x8, fill: i16x8) i16x8 {
    return xiv::<i16, 8>(_mm_mask_expand_epi16(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn load_masked_u16x8(p: *const u16, m: mask8, fb: u16x8) u16x8 {
    return xiv::<u16, 8>(unsafe _mm_mask_loadu_epi16(xi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl, cpu::Feature::Avx512bw])
fn store_masked_u16x8(p: *mut u16, m: mask8, v: u16x8) {
    unsafe _mm_mask_storeu_epi16(p, (m as u64) as u8, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn compress_u16x8(m: mask8, v: u16x8, fill: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_mask_compress_epi16(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512vbmi2, cpu::Feature::Avx512vl])
fn expand_u16x8(m: mask8, v: u16x8, fill: u16x8) u16x8 {
    return xiv::<u16, 8>(_mm_mask_expand_epi16(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_i32x4(p: *const i32, m: mask4, fb: i32x4) i32x4 {
    return xiv::<i32, 4>(unsafe _mm_mask_loadu_epi32(xi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_i32x4(p: *mut i32, m: mask4, v: i32x4) {
    unsafe _mm_mask_storeu_epi32(p, (m as u64) as u8, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_i32x4(m: mask4, v: i32x4, fill: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_mask_compress_epi32(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_i32x4(m: mask4, v: i32x4, fill: i32x4) i32x4 {
    return xiv::<i32, 4>(_mm_mask_expand_epi32(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_u32x4(p: *const u32, m: mask4, fb: u32x4) u32x4 {
    return xiv::<u32, 4>(unsafe _mm_mask_loadu_epi32(xi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_u32x4(p: *mut u32, m: mask4, v: u32x4) {
    unsafe _mm_mask_storeu_epi32(p, (m as u64) as u8, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_u32x4(m: mask4, v: u32x4, fill: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_mask_compress_epi32(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_u32x4(m: mask4, v: u32x4, fill: u32x4) u32x4 {
    return xiv::<u32, 4>(_mm_mask_expand_epi32(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_i64x2(p: *const i64, m: mask2, fb: i64x2) i64x2 {
    return xiv::<i64, 2>(unsafe _mm_mask_loadu_epi64(xi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_i64x2(p: *mut i64, m: mask2, v: i64x2) {
    unsafe _mm_mask_storeu_epi64(p, (m as u64) as u8, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_i64x2(m: mask2, v: i64x2, fill: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_mask_compress_epi64(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_i64x2(m: mask2, v: i64x2, fill: i64x2) i64x2 {
    return xiv::<i64, 2>(_mm_mask_expand_epi64(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_u64x2(p: *const u64, m: mask2, fb: u64x2) u64x2 {
    return xiv::<u64, 2>(unsafe _mm_mask_loadu_epi64(xi(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_u64x2(p: *mut u64, m: mask2, v: u64x2) {
    unsafe _mm_mask_storeu_epi64(p, (m as u64) as u8, xi(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_u64x2(m: mask2, v: u64x2, fill: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_mask_compress_epi64(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_u64x2(m: mask2, v: u64x2, fill: u64x2) u64x2 {
    return xiv::<u64, 2>(_mm_mask_expand_epi64(xi(fill), (m as u64) as u8, xi(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_f32x4(p: *const f32, m: mask4, fb: f32x4) f32x4 {
    return xfv::<f32, 4>(unsafe _mm_mask_loadu_ps(xf(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_f32x4(p: *mut f32, m: mask4, v: f32x4) {
    unsafe _mm_mask_storeu_ps(p, (m as u64) as u8, xf(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_f32x4(m: mask4, v: f32x4, fill: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_mask_compress_ps(xf(fill), (m as u64) as u8, xf(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_f32x4(m: mask4, v: f32x4, fill: f32x4) f32x4 {
    return xfv::<f32, 4>(_mm_mask_expand_ps(xf(fill), (m as u64) as u8, xf(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn load_masked_f64x2(p: *const f64, m: mask2, fb: f64x2) f64x2 {
    return xdv::<f64, 2>(unsafe _mm_mask_loadu_pd(xd(fb), (m as u64) as u8, p));
}

@arch(x86_64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn store_masked_f64x2(p: *mut f64, m: mask2, v: f64x2) {
    unsafe _mm_mask_storeu_pd(p, (m as u64) as u8, xd(v));
}

@arch(x86_64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn compress_f64x2(m: mask2, v: f64x2, fill: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_mask_compress_pd(xd(fill), (m as u64) as u8, xd(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Avx512f, cpu::Feature::Avx512vl])
fn expand_f64x2(m: mask2, v: f64x2, fill: f64x2) f64x2 {
    return xdv::<f64, 2>(_mm_mask_expand_pd(xd(fill), (m as u64) as u8, xd(v)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_i64x2_sse2(a: i64x2, b: i64x2) u64x2 {
    let c = _mm_cmpeq_epi32(xi(a), xi(b));
    return xiv::<u64, 2>(_mm_and_si128(c, _mm_shuffle_epi32(c, 177)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_i64x2_sse2(a: i64x2, b: i64x2) u64x2 {
    let c = _mm_cmpeq_epi32(xi(a), xi(b));
    return xiv::<u64, 2>(_mm_xor_si128(_mm_and_si128(c, _mm_shuffle_epi32(c, 177)), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_i64x2_sse2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(m);
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_i64x2_sse2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let d = _mm_sub_epi64(y, x);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(y, x), _mm_xor_si128(d, y)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(m);
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_i64x2_sse2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let d = _mm_sub_epi64(y, x);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(y, x), _mm_xor_si128(d, y)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(_mm_xor_si128(m, _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_i64x2_sse2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(_mm_xor_si128(m, _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_i64x2_sse2(a: i64x2, b: i64x2) i64x2 {
    let x = xi(a);
    let y = xi(b);
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<i64, 2>(_mm_or_si128(_mm_and_si128(m, xi(a)), _mm_andnot_si128(m, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_i64x2_sse2(a: i64x2, b: i64x2) i64x2 {
    let x = xi(a);
    let y = xi(b);
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<i64, 2>(_mm_or_si128(_mm_and_si128(m, xi(b)), _mm_andnot_si128(m, xi(a))));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse2])
fn abs_diff_i64x2_sse2(a: i64x2, b: i64x2) u64x2 {
    let x = xi(a);
    let y = xi(b);
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    let p = _mm_sub_epi64(xi(a), xi(b));
    let q = _mm_sub_epi64(xi(b), xi(a));
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(m, q), _mm_andnot_si128(m, p)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Sse2])
fn wrapping_abs_i64x2_sse2(a: i64x2) i64x2 {
    let x = xi(a);
    let s = _mm_shuffle_epi32(_mm_srai_epi32(x, 31), 245);
    return xiv::<i64, 2>(_mm_sub_epi64(_mm_xor_si128(x, s), s));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Sse2])
fn cmp_eq_lanes_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let c = _mm_cmpeq_epi32(xi(a), xi(b));
    return xiv::<u64, 2>(_mm_and_si128(c, _mm_shuffle_epi32(c, 177)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Sse2])
fn cmp_ne_lanes_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let c = _mm_cmpeq_epi32(xi(a), xi(b));
    return xiv::<u64, 2>(_mm_xor_si128(_mm_and_si128(c, _mm_shuffle_epi32(c, 177)), _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Sse2])
fn cmp_lt_lanes_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1));
    let y = _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1));
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(m);
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Sse2])
fn cmp_gt_lanes_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1));
    let y = _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1));
    let d = _mm_sub_epi64(y, x);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(y, x), _mm_xor_si128(d, y)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(m);
}

@arch(x86_64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Sse2])
fn cmp_le_lanes_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1));
    let y = _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1));
    let d = _mm_sub_epi64(y, x);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(y, x), _mm_xor_si128(d, y)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(_mm_xor_si128(m, _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Sse2])
fn cmp_ge_lanes_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1));
    let y = _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1));
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(_mm_xor_si128(m, _mm_set1_epi32(-1)));
}

@arch(x86_64)
@simd_impl(simd::Op::Min, [cpu::Feature::Sse2])
fn min_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1));
    let y = _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1));
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(m, xi(a)), _mm_andnot_si128(m, xi(b))));
}

@arch(x86_64)
@simd_impl(simd::Op::Max, [cpu::Feature::Sse2])
fn max_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1));
    let y = _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1));
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(m, xi(b)), _mm_andnot_si128(m, xi(a))));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse2])
fn abs_diff_u64x2_sse2(a: u64x2, b: u64x2) u64x2 {
    let x = _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1));
    let y = _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1));
    let d = _mm_sub_epi64(x, y);
    let o = _mm_xor_si128(d, _mm_and_si128(_mm_xor_si128(x, y), _mm_xor_si128(d, x)));
    let m = _mm_shuffle_epi32(_mm_srai_epi32(o, 31), 245);
    let p = _mm_sub_epi64(xi(a), xi(b));
    let q = _mm_sub_epi64(xi(b), xi(a));
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(m, q), _mm_andnot_si128(m, p)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse42])
fn abs_diff_i64x2_sse42(a: i64x2, b: i64x2) u64x2 {
    let m = _mm_cmpgt_epi64(xi(b), xi(a));
    let p = _mm_sub_epi64(xi(a), xi(b));
    let q = _mm_sub_epi64(xi(b), xi(a));
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(m, q), _mm_andnot_si128(m, p)));
}

@arch(x86_64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Sse42])
fn abs_diff_u64x2_sse42(a: u64x2, b: u64x2) u64x2 {
    let m = _mm_cmpgt_epi64(
        _mm_xor_si128(xi(b), _mm_set1_epi64x(-9223372036854775807 - 1)),
        _mm_xor_si128(xi(a), _mm_set1_epi64x(-9223372036854775807 - 1)),
    );
    let p = _mm_sub_epi64(xi(a), xi(b));
    let q = _mm_sub_epi64(xi(b), xi(a));
    return xiv::<u64, 2>(_mm_or_si128(_mm_and_si128(m, q), _mm_andnot_si128(m, p)));
}

@arch(x86_64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Sse42])
fn wrapping_abs_i64x2_sse42(a: i64x2) i64x2 {
    let x = xi(a);
    let s = _mm_cmpgt_epi64(_mm_setzero_si128(), x);
    return xiv::<i64, 2>(_mm_sub_epi64(_mm_xor_si128(x, s), s));
}
