// Opt-in approximate and raw-hardware SIMD operations over portable `Simd` vectors.
// Every function is safe, trap-free, and UB-free, including under `--emit-c`.
// Edge-case bits (NaNs, signed zeros, out-of-range conversions, out-of-bounds swizzles,
// FMA contraction, reciprocal estimates, horizontal association) depend on the target ISA
// and CPU features; none run in compile-time evaluation.

/// Compute per-lane minimum using raw hardware instructions.
///
/// Note: NaN and signed-zero selection is target-dependent.
///
/// ```superc
/// # import std::simd::approx;
/// # fn main() i32 {
/// let a = f32x4::splat(2.0);
/// let b = f32x4::splat(4.0);
/// let m = approx::min(a, b);
/// assert(m[0] == 2.0);
/// # return 0;
/// # }
/// ```
@intrinsic("simd.approx_min")
pub fn min<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Compute per-lane maximum using raw hardware instructions.
///
/// Note: NaN and signed-zero selection is target-dependent.
@intrinsic("simd.approx_max")
pub fn max<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Clamp each lane of `x` to `[lo, hi]` via [`min`] and [`max`].
///
/// Note: NaN and signed-zero behavior is target-dependent.
pub fn clamp<T: SimdFloat, const N: usize>(x: Simd<T, N>, lo: Simd<T, N>, hi: Simd<T, N>) Simd<T, N>
    panics if false
{
    return max(min(x, hi), lo);
}

/// Compute `a * b + c` per lane, using hardware FMA when available or separate multiply-add.
///
/// Note: contraction and rounding depend on the target ISA and CPU features.
@intrinsic("simd.approx_mul_add")
pub fn mul_add<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>, c: Simd<T, N>) Simd<T, N>;

/// Compute `a * b - c` per lane, using hardware FMS when available or separate multiply-subtract.
///
/// Note: contraction and rounding depend on the target ISA and CPU features.
@intrinsic("simd.approx_mul_sub")
pub fn mul_sub<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>, c: Simd<T, N>) Simd<T, N>;

/// Estimate `1.0 / a` per lane with raw hardware reciprocal precision (typically 8–14 bits).
///
/// Note: exact bits and special-value outputs depend on the target ISA.
@intrinsic("simd.approx_rcp")
pub fn rcp<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Estimate `1.0 / a` per lane refined with one Newton-Raphson step (~22–23 bits on `f32`).
///
/// Note: non-finite or zero inputs produce target-defined results without trapping.
@intrinsic("simd.approx_rcp_nr")
pub fn rcp_nr<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Estimate `1.0 / sqrt(a)` per lane with raw hardware precision (typically 8–14 bits).
///
/// Note: exact bits and negative/zero outputs depend on the target ISA.
@intrinsic("simd.approx_rsqrt")
pub fn rsqrt<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Estimate `1.0 / sqrt(a)` per lane refined with one Newton-Raphson step (~22–23 bits on `f32`).
///
/// Note: non-positive or non-finite inputs produce target-defined results without trapping.
@intrinsic("simd.approx_rsqrt_nr")
pub fn rsqrt_nr<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Approximate per-lane division `a / b` as `a * rcp_nr(b)`.
///
/// Note: inherits the precision and special-value behavior of [`rcp_nr`].
pub fn div<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>
    panics if false
{
    return a * rcp_nr(b);
}

/// Truncate each floating-point lane toward zero to `i32`.
///
/// Note: NaN and out-of-range lanes produce target-defined values without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_i32<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<i32, N>;

/// Truncate each floating-point lane toward zero to `u32`.
///
/// Note: NaN and out-of-range lanes produce target-defined values without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_u32<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<u32, N>;

/// Truncate each floating-point lane toward zero to `i64`.
///
/// Note: NaN and out-of-range lanes produce target-defined values without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_i64<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<i64, N>;

/// Truncate each floating-point lane toward zero to `u64`.
///
/// Note: NaN and out-of-range lanes produce target-defined values without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_u64<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<u64, N>;

/// Reduce all lanes to their minimum using raw hardware pairwise instructions.
///
/// Note: NaN and signed-zero propagation is target-dependent.
@intrinsic("simd.approx_reduce_min")
pub fn reduce_min<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Reduce all lanes to their maximum using raw hardware pairwise instructions.
///
/// Note: NaN and signed-zero propagation is target-dependent.
@intrinsic("simd.approx_reduce_max")
pub fn reduce_max<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Sum all lanes in target-defined tree-association order.
///
/// Note: floating-point rounding differs from left-to-right summation across ISAs.
@intrinsic("simd.approx_reduce_add")
pub fn reduce_add<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Multiply all lanes in target-defined tree-association order.
///
/// Note: floating-point rounding differs from left-to-right multiplication across ISAs.
@intrinsic("simd.approx_reduce_mul")
pub fn reduce_mul<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Truncate each integer lane to narrower integer type `U` by keeping its low bits.
///
/// Note: requires `sizeof(U) < sizeof(T)` at compile time.
@no_const
pub fn narrow<T: SimdInt, U: SimdInt, const N: usize>(a: Simd<T, N>) Simd<U, N>
    panics if false
{
    static_assert(sizeof(U) < sizeof(T), "approx::narrow: U must be a narrower integer type than T");
    return a.narrow_wrapping::<U>();
}

@intrinsic("simd.approx_swizzle")
fn swizzle_raw<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) Simd<T, M>;

/// Permute lanes of `v` by unsigned lane indices `idx` using raw hardware shuffle.
///
/// Note: lanes where `idx[i] >= N` yield target-defined values (zero or wrapped) without trapping.
pub fn swizzle<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) Simd<T, M>
    panics if false
{
    static_assert(type_info::<U>().kind == type_info::<u8>().kind, "approx::swizzle: the indexes must be unsigned");
    return swizzle_raw(v, idx);
}
