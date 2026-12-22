// Opt-in approximate and raw-hardware SIMD operations.
//
// Every function in this module is safe, trap-free, and free of undefined behavior (including under
// `--emit-c`), but its results on edge cases (NaNs, signed zeros, out-of-range conversions,
// out-of-bounds swizzles, FMA contraction, reciprocal estimates, or horizontal association order)
// depend on the target ISA and CPU features. None are `const fn` and none run in compile-time
// evaluation.

/// Lane-wise hardware minimum. Matches exact minimum on finite non-zero inputs; NaN and +/-0.0
/// tie-breaking follow the target instruction (`fmin`, `minps`/`minpd`, `pmin`/`relaxed_min`).
@intrinsic("simd.approx_min")
pub fn min<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Lane-wise hardware maximum. Matches exact maximum on finite non-zero inputs; NaN and +/-0.0
/// tie-breaking follow the target instruction (`fmax`, `maxps`/`maxpd`, `pmax`/`relaxed_max`).
@intrinsic("simd.approx_max")
pub fn max<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Lane-wise clamp via `max(min(x, hi), lo)` with no `lo <= hi` check.
pub fn clamp<T: SimdFloat, const N: usize>(x: Simd<T, N>, lo: Simd<T, N>, hi: Simd<T, N>) Simd<T, N>
    panics if false
{
    return max(min(x, hi), lo);
}

/// Fused or unfused `a * b + c` depending on target FMA support (`vfmaq`, `vfmadd213`,
/// `relaxed_madd`, or separate multiply and add).
@intrinsic("simd.approx_mul_add")
pub fn mul_add<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>, c: Simd<T, N>) Simd<T, N>;

/// Fused or unfused `a * b - c` depending on target FMA support (`vfmaq`, `vfmsub213`,
/// `relaxed_madd`, or separate multiply and subtract).
@intrinsic("simd.approx_mul_sub")
pub fn mul_sub<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>, c: Simd<T, N>) Simd<T, N>;

/// Fast reciprocal estimate (~1 / a). Precision is ISA-defined (~8-14 bits on hardware estimate
/// instructions, exact division where no estimate instruction exists).
@intrinsic("simd.approx_rcp")
pub fn rcp<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Reciprocal estimate refined by one Newton-Raphson step (~16-23 bits for `f32`, ~16-28 bits for
/// `f64`, exact division where no estimate instruction exists).
@intrinsic("simd.approx_rcp_nr")
pub fn rcp_nr<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Fast reciprocal square root estimate (~1 / sqrt(a)). Precision is ISA-defined (~8-14 bits on
/// hardware estimate instructions, exact `1 / sqrt(a)` where no estimate instruction exists).
@intrinsic("simd.approx_rsqrt")
pub fn rsqrt<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Reciprocal square root estimate refined by one Newton-Raphson step.
@intrinsic("simd.approx_rsqrt_nr")
pub fn rsqrt_nr<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Fast division computed as `a * rcp_nr(b)`.
pub fn div<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>
    panics if false
{
    return a * rcp_nr(b);
}

/// Trap-free float-to-`i32` truncation toward zero. Exact when the lane fits in `i32`; NaN and
/// out-of-range lanes produce a target-defined `i32` value without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_i32<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<i32, N>;

/// Trap-free float-to-`u32` truncation toward zero. Exact when the lane fits in `u32`; NaN and
/// out-of-range lanes produce a target-defined `u32` value without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_u32<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<u32, N>;

/// Trap-free float-to-`i64` truncation toward zero. Exact when the lane fits in `i64`; NaN and
/// out-of-range lanes produce a target-defined `i64` value without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_i64<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<i64, N>;

/// Trap-free float-to-`u64` truncation toward zero. Exact when the lane fits in `u64`; NaN and
/// out-of-range lanes produce a target-defined `u64` value without trapping or UB.
@intrinsic("simd.approx_trunc")
pub fn trunc_to_u64<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<u64, N>;

/// Fast horizontal float minimum across lanes. NaN and +/-0.0 handling follow the target (`fminv`,
/// pairwise `minps`/`minpd`, or tree compare).
@intrinsic("simd.approx_reduce_min")
pub fn reduce_min<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Fast horizontal float maximum across lanes. NaN and +/-0.0 handling follow the target (`fmaxv`,
/// pairwise `maxps`/`maxpd`, or tree compare).
@intrinsic("simd.approx_reduce_max")
pub fn reduce_max<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Unordered horizontal float sum across lanes (association order is target-defined).
@intrinsic("simd.approx_reduce_add")
pub fn reduce_add<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Unordered horizontal float product across lanes (association order is target-defined).
@intrinsic("simd.approx_reduce_mul")
pub fn reduce_mul<T: SimdFloat, const N: usize>(a: Simd<T, N>) T;

/// Unchecked wrapping integer lane narrowing (truncates high bits without overflow checks).
@no_const
pub fn narrow<T: SimdInt, U: SimdInt, const N: usize>(a: Simd<T, N>) Simd<U, N>
    panics if false
{
    static_assert(sizeof(U) < sizeof(T), "approx::narrow: U must be a narrower integer type than T");
    return a.narrow_wrapping::<U>();
}

@intrinsic("simd.approx_swizzle")
fn swizzle_raw<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) Simd<T, M>;

/// Raw hardware dynamic lane lookup (`tbl`, `pshufb`, `i8x16.relaxed_swizzle`). Exact when
/// `idx[k] < N`; out-of-bounds lanes produce a target-defined value without clamping or trapping.
pub fn swizzle<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) Simd<T, M>
    panics if false
{
    static_assert(type_info::<U>().kind == type_info::<u8>().kind, "approx::swizzle: the indexes must be unsigned");
    return swizzle_raw(v, idx);
}
