// WebAssembly SIMD128 and Relaxed-SIMD intrinsics over portable `Simd` types.
// Every function requires its declared `@target_feature` (`+simd128` or `+relaxed-simd`);
// calling without the required feature is a compile error. Relaxed operations have
// engine-dependent edge-case semantics and are never used by portable `std::simd` ops.
import std::cpu;
import std::simd;
import wasm_simd128 as *;

@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
fn reg<T: SimdElement, const N: usize>(x: Simd<T, N>) v128_t {
    return unsafe wasm_v128_load((&x) as *const Simd<T, N>);
}

@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
fn vec<T: SimdElement, const N: usize>(r: v128_t) Simd<T, N> {
    let mut x = unsafe zeroed::<Simd<T, N>>();
    unsafe wasm_v128_store((&mut x) as *mut Simd<T, N>, r);
    return x;
}

/// Compute relaxed `a * b + c` across 4 `f32` lanes (fused or unfused per engine).
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_madd_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_madd(reg(a), reg(b), reg(c)));
}

/// Compute relaxed `a * b + c` across 2 `f64` lanes (fused or unfused per engine).
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_madd_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_madd(reg(a), reg(b), reg(c)));
}

/// Compute relaxed `-(a * b) + c` across 4 `f32` lanes (fused or unfused per engine).
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_nmadd_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_nmadd(reg(a), reg(b), reg(c)));
}

/// Compute relaxed `-(a * b) + c` across 2 `f64` lanes (fused or unfused per engine).
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_nmadd_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_nmadd(reg(a), reg(b), reg(c)));
}

/// Compute relaxed per-lane minimum of 4 `f32` lanes with engine-dependent NaN and `-0.0` handling.
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_min_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_min(reg(a), reg(b)));
}

/// Compute relaxed per-lane minimum of 2 `f64` lanes with engine-dependent NaN and `-0.0` handling.
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_min_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_min(reg(a), reg(b)));
}

/// Compute relaxed per-lane maximum of 4 `f32` lanes with engine-dependent NaN and `-0.0` handling.
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_max_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_max(reg(a), reg(b)));
}

/// Compute relaxed per-lane maximum of 2 `f64` lanes with engine-dependent NaN and `-0.0` handling.
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_max_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_max(reg(a), reg(b)));
}

/// Permute bytes of `a` by `idx`, with engine-dependent results for indices `>= 16`.
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_swizzle(a: u8x16, idx: u8x16) u8x16 {
    return vec::<u8, 16>(wasm_i8x16_relaxed_swizzle(reg(a), reg(idx)));
}

/// Truncate 4 `f32` lanes to `i32`, with engine-dependent results on NaN or overflow.
///
/// Note: requires `wasm32` with `relaxed-simd`.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_trunc(a: f32x4) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_relaxed_trunc_f32x4(reg(a)));
}

/// Accumulate 4-way dot products of signed `a` and non-negative `b` bytes into `c`.
///
/// Note: requires `wasm32` with `relaxed-simd`; lanes of `b` with bit 7 set have engine-dependent sign.
@arch(wasm32)
@target_feature([cpu::Feature::RelaxedSimd])
pub fn relaxed_dot_i8x16_i7x16_add(a: i8x16, b: i8x16, c: i32x4) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_relaxed_dot_i8x16_i7x16_add(reg(a), reg(b), reg(c)));
}

/// Compute pseudo-minimum `b < a ? b : a` across 4 `f32` lanes.
///
/// Note: requires `wasm32` with `simd128`.
@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
pub fn pmin_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_pmin(reg(a), reg(b)));
}

/// Compute pseudo-minimum `b < a ? b : a` across 2 `f64` lanes.
///
/// Note: requires `wasm32` with `simd128`.
@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
pub fn pmin_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_pmin(reg(a), reg(b)));
}

/// Compute pseudo-maximum `a < b ? b : a` across 4 `f32` lanes.
///
/// Note: requires `wasm32` with `simd128`.
@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
pub fn pmax_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_pmax(reg(a), reg(b)));
}

/// Compute pseudo-maximum `a < b ? b : a` across 2 `f64` lanes.
///
/// Note: requires `wasm32` with `simd128`.
@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
pub fn pmax_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_pmax(reg(a), reg(b)));
}

/// Compute saturating Q15 fixed-point rounding multiply `sat((a * b + 0x4000) >> 15)` per `i16` lane.
///
/// Note: requires `wasm32` with `simd128`.
@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
pub fn q15mulr_sat(a: i16x8, b: i16x8) i16x8 {
    return vec::<i16, 8>(wasm_i16x8_q15mulr_sat(reg(a), reg(b)));
}

/// Multiply adjacent `i16` lane pairs and sum each pair into 4 `i32` lanes.
///
/// Note: requires `wasm32` with `simd128`.
@arch(wasm32)
@target_feature([cpu::Feature::Simd128])
pub fn dot_i16x8(a: i16x8, b: i16x8) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_dot_i16x8(reg(a), reg(b)));
}
