// Extended WebAssembly SIMD128 entries (`@simd_impl`) for operations beyond the original 96 codes.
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

// ---- Swizzle2OrZero -----------------------------------------------------------------------------------

@arch(wasm32)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Simd128])
fn swizzle2_or_zero_i8x16(a: i8x16, b: i8x16, idx: u8x16) i8x16 {
    let i = reg(idx);
    let lo = wasm_i8x16_swizzle(reg(a), i);
    let hi = wasm_i8x16_swizzle(reg(b), wasm_i8x16_sub(i, reg(u8x16::splat(16))));
    return vec::<i8, 16>(wasm_v128_or(lo, hi));
}

@arch(wasm32)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Simd128])
fn swizzle2_or_zero_u8x16(a: u8x16, b: u8x16, idx: u8x16) u8x16 {
    let i = reg(idx);
    let lo = wasm_i8x16_swizzle(reg(a), i);
    let hi = wasm_i8x16_swizzle(reg(b), wasm_i8x16_sub(i, reg(u8x16::splat(16))));
    return vec::<u8, 16>(wasm_v128_or(lo, hi));
}

// ---- Widening add/mul ---------------------------------------------------------------------------------

@arch(wasm32)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Simd128])
fn widen_add_lo_i8x16(a: i8x16, b: i8x16) i16x8 {
    return vec::<i16, 8>(wasm_i16x8_add(wasm_i16x8_extend_low_i8x16(reg(a)), wasm_i16x8_extend_low_i8x16(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Simd128])
fn widen_add_hi_i8x16(a: i8x16, b: i8x16) i16x8 {
    return vec::<i16, 8>(wasm_i16x8_add(wasm_i16x8_extend_high_i8x16(reg(a)), wasm_i16x8_extend_high_i8x16(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Simd128])
fn widen_add_lo_u8x16(a: u8x16, b: u8x16) u16x8 {
    return vec::<u16, 8>(wasm_i16x8_add(wasm_u16x8_extend_low_u8x16(reg(a)), wasm_u16x8_extend_low_u8x16(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Simd128])
fn widen_add_hi_u8x16(a: u8x16, b: u8x16) u16x8 {
    return vec::<u16, 8>(wasm_i16x8_add(wasm_u16x8_extend_high_u8x16(reg(a)), wasm_u16x8_extend_high_u8x16(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Simd128])
fn widen_add_lo_i16x8(a: i16x8, b: i16x8) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_add(wasm_i32x4_extend_low_i16x8(reg(a)), wasm_i32x4_extend_low_i16x8(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Simd128])
fn widen_add_hi_i16x8(a: i16x8, b: i16x8) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_add(wasm_i32x4_extend_high_i16x8(reg(a)), wasm_i32x4_extend_high_i16x8(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Simd128])
fn widen_add_lo_u16x8(a: u16x8, b: u16x8) u32x4 {
    return vec::<u32, 4>(wasm_i32x4_add(wasm_u32x4_extend_low_u16x8(reg(a)), wasm_u32x4_extend_low_u16x8(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Simd128])
fn widen_add_hi_u16x8(a: u16x8, b: u16x8) u32x4 {
    return vec::<u32, 4>(wasm_i32x4_add(wasm_u32x4_extend_high_u16x8(reg(a)), wasm_u32x4_extend_high_u16x8(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Simd128])
fn widen_add_lo_i32x4(a: i32x4, b: i32x4) i64x2 {
    return vec::<i64, 2>(wasm_i64x2_add(wasm_i64x2_extend_low_i32x4(reg(a)), wasm_i64x2_extend_low_i32x4(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Simd128])
fn widen_add_hi_i32x4(a: i32x4, b: i32x4) i64x2 {
    return vec::<i64, 2>(wasm_i64x2_add(wasm_i64x2_extend_high_i32x4(reg(a)), wasm_i64x2_extend_high_i32x4(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Simd128])
fn widen_add_lo_u32x4(a: u32x4, b: u32x4) u64x2 {
    return vec::<u64, 2>(wasm_i64x2_add(wasm_u64x2_extend_low_u32x4(reg(a)), wasm_u64x2_extend_low_u32x4(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Simd128])
fn widen_add_hi_u32x4(a: u32x4, b: u32x4) u64x2 {
    return vec::<u64, 2>(wasm_i64x2_add(wasm_u64x2_extend_high_u32x4(reg(a)), wasm_u64x2_extend_high_u32x4(reg(b))));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Simd128])
fn widen_mul_lo_i8x16(a: i8x16, b: i8x16) i16x8 {
    return vec::<i16, 8>(wasm_i16x8_extmul_low_i8x16(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Simd128])
fn widen_mul_hi_i8x16(a: i8x16, b: i8x16) i16x8 {
    return vec::<i16, 8>(wasm_i16x8_extmul_high_i8x16(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Simd128])
fn widen_mul_lo_u8x16(a: u8x16, b: u8x16) u16x8 {
    return vec::<u16, 8>(wasm_u16x8_extmul_low_u8x16(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Simd128])
fn widen_mul_hi_u8x16(a: u8x16, b: u8x16) u16x8 {
    return vec::<u16, 8>(wasm_u16x8_extmul_high_u8x16(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Simd128])
fn widen_mul_lo_i16x8(a: i16x8, b: i16x8) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_extmul_low_i16x8(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Simd128])
fn widen_mul_hi_i16x8(a: i16x8, b: i16x8) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_extmul_high_i16x8(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Simd128])
fn widen_mul_lo_u16x8(a: u16x8, b: u16x8) u32x4 {
    return vec::<u32, 4>(wasm_u32x4_extmul_low_u16x8(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Simd128])
fn widen_mul_hi_u16x8(a: u16x8, b: u16x8) u32x4 {
    return vec::<u32, 4>(wasm_u32x4_extmul_high_u16x8(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Simd128])
fn widen_mul_lo_i32x4(a: i32x4, b: i32x4) i64x2 {
    return vec::<i64, 2>(wasm_i64x2_extmul_low_i32x4(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Simd128])
fn widen_mul_hi_i32x4(a: i32x4, b: i32x4) i64x2 {
    return vec::<i64, 2>(wasm_i64x2_extmul_high_i32x4(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Simd128])
fn widen_mul_lo_u32x4(a: u32x4, b: u32x4) u64x2 {
    return vec::<u64, 2>(wasm_u64x2_extmul_low_u32x4(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Simd128])
fn widen_mul_hi_u32x4(a: u32x4, b: u32x4) u64x2 {
    return vec::<u64, 2>(wasm_u64x2_extmul_high_u32x4(reg(a), reg(b)));
}

// ---- Pairwise widen & dot -----------------------------------------------------------------------------

@arch(wasm32)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Simd128])
fn pairwise_add_widen_u8x16(a: u8x16) u16x8 {
    return vec::<u16, 8>(wasm_u16x8_extadd_pairwise_u8x16(reg(a)));
}

@arch(wasm32)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Simd128])
fn pairwise_add_widen_u16x8(a: u16x8) u32x4 {
    return vec::<u32, 4>(wasm_u32x4_extadd_pairwise_u16x8(reg(a)));
}

@arch(wasm32)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Simd128])
fn pairwise_dot_i16x8(a: i16x8, b: i16x8) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_dot_i16x8(reg(a), reg(b)));
}

// ---- Approx float & relaxed-SIMD ops ------------------------------------------------------------------

@arch(wasm32)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Simd128])
fn approx_min_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_pmin(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Simd128])
fn approx_min_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_pmin(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_min_relaxed_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_min(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_min_relaxed_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_min(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Simd128])
fn approx_max_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_pmax(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Simd128])
fn approx_max_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_pmax(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_max_relaxed_f32x4(a: f32x4, b: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_max(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_max_relaxed_f64x2(a: f64x2, b: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_max(reg(a), reg(b)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_mul_add_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_madd(reg(a), reg(b), reg(c)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_mul_add_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_madd(reg(a), reg(b), reg(c)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_mul_sub_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return vec::<f32, 4>(wasm_f32x4_relaxed_madd(reg(a), reg(b), wasm_f32x4_neg(reg(c))));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_mul_sub_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return vec::<f64, 2>(wasm_f64x2_relaxed_madd(reg(a), reg(b), wasm_f64x2_neg(reg(c))));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxTrunc, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_trunc_f32x4_i32x4(a: f32x4) i32x4 {
    return vec::<i32, 4>(wasm_i32x4_relaxed_trunc_f32x4(reg(a)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxSwizzle, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_swizzle_i8x16(v: i8x16, idx: u8x16) i8x16 {
    return vec::<i8, 16>(wasm_i8x16_relaxed_swizzle(reg(v), reg(idx)));
}

@arch(wasm32)
@simd_impl(simd::Op::ApproxSwizzle, [cpu::Feature::Simd128, cpu::Feature::RelaxedSimd])
fn approx_swizzle_u8x16(v: u8x16, idx: u8x16) u8x16 {
    return vec::<u8, 16>(wasm_i8x16_relaxed_swizzle(reg(v), reg(idx)));
}
