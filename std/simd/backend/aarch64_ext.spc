// Extended Advanced SIMD (Neon) entries (`@simd_impl`) for operations beyond the original 96 codes.
import std::cpu;
import std::simd;
import arm_neon as *;

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_s8(x: i8x16) int8x16_t {
    return unsafe vld1q_s8(((&x) as *const i8x16) as *const i8);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_s8(r: int8x16_t) i8x16 {
    let mut x = unsafe zeroed::<i8x16>();
    unsafe vst1q_s8(((&mut x) as *mut i8x16) as *mut i8, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_u8(x: u8x16) uint8x16_t {
    return unsafe vld1q_u8(((&x) as *const u8x16) as *const u8);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_u8(r: uint8x16_t) u8x16 {
    let mut x = unsafe zeroed::<u8x16>();
    unsafe vst1q_u8(((&mut x) as *mut u8x16) as *mut u8, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_s16(x: i16x8) int16x8_t {
    return unsafe vld1q_s16(((&x) as *const i16x8) as *const i16);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_s16(r: int16x8_t) i16x8 {
    let mut x = unsafe zeroed::<i16x8>();
    unsafe vst1q_s16(((&mut x) as *mut i16x8) as *mut i16, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_u16(x: u16x8) uint16x8_t {
    return unsafe vld1q_u16(((&x) as *const u16x8) as *const u16);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_u16(r: uint16x8_t) u16x8 {
    let mut x = unsafe zeroed::<u16x8>();
    unsafe vst1q_u16(((&mut x) as *mut u16x8) as *mut u16, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_s32(x: i32x4) int32x4_t {
    return unsafe vld1q_s32(((&x) as *const i32x4) as *const i32);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_s32(r: int32x4_t) i32x4 {
    let mut x = unsafe zeroed::<i32x4>();
    unsafe vst1q_s32(((&mut x) as *mut i32x4) as *mut i32, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_u32(x: u32x4) uint32x4_t {
    return unsafe vld1q_u32(((&x) as *const u32x4) as *const u32);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_u32(r: uint32x4_t) u32x4 {
    let mut x = unsafe zeroed::<u32x4>();
    unsafe vst1q_u32(((&mut x) as *mut u32x4) as *mut u32, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_s64(r: int64x2_t) i64x2 {
    let mut x = unsafe zeroed::<i64x2>();
    unsafe vst1q_s64(((&mut x) as *mut i64x2) as *mut i64, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_u64(r: uint64x2_t) u64x2 {
    let mut x = unsafe zeroed::<u64x2>();
    unsafe vst1q_u64(((&mut x) as *mut u64x2) as *mut u64, r);
    return x;
}

// ---- Swizzle2OrZero -----------------------------------------------------------------------------------

@arch(aarch64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Neon])
fn swizzle2_or_zero_i8x16(a: i8x16, b: i8x16, idx: u8x16) i8x16 {
    let pair = [a, b];
    let t = unsafe vld1q_u8_x2(((&pair) as *const [i8x16; 2]) as *const u8);
    return v_s8(vreinterpretq_s8_u8(vqtbl2q_u8(t, q_u8(idx))));
}

@arch(aarch64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Neon])
fn swizzle2_or_zero_u8x16(a: u8x16, b: u8x16, idx: u8x16) u8x16 {
    let pair = [a, b];
    let t = unsafe vld1q_u8_x2(((&pair) as *const [u8x16; 2]) as *const u8);
    return v_u8(vqtbl2q_u8(t, q_u8(idx)));
}

@arch(aarch64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Neon])
fn swizzle2_or_zero_i8x32(a: i8x32, b: i8x32, idx: u8x32) i8x32 {
    let pair = [a, b];
    let t = unsafe vld1q_u8_x4(((&pair) as *const [i8x32; 2]) as *const u8);
    let i = ((&idx) as *const u8x32) as *const u8;
    let mut r = unsafe zeroed::<i8x32>();
    let o = ((&mut r) as *mut i8x32) as *mut i8;
    unsafe vst1q_s8(o + 0, vreinterpretq_s8_u8(vqtbl4q_u8(t, vld1q_u8(i + 0))));
    unsafe vst1q_s8(o + 16, vreinterpretq_s8_u8(vqtbl4q_u8(t, vld1q_u8(i + 16))));
    return r;
}

@arch(aarch64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Neon])
fn swizzle2_or_zero_u8x32(a: u8x32, b: u8x32, idx: u8x32) u8x32 {
    let pair = [a, b];
    let t = unsafe vld1q_u8_x4(((&pair) as *const [u8x32; 2]) as *const u8);
    let i = ((&idx) as *const u8x32) as *const u8;
    let mut r = unsafe zeroed::<u8x32>();
    let o = ((&mut r) as *mut u8x32) as *mut u8;
    unsafe vst1q_u8(o + 0, vqtbl4q_u8(t, vld1q_u8(i + 0)));
    unsafe vst1q_u8(o + 16, vqtbl4q_u8(t, vld1q_u8(i + 16)));
    return r;
}

// ---- Widening add/mul ---------------------------------------------------------------------------------

@arch(aarch64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Neon])
fn widen_add_lo_i8x16(a: i8x16, b: i8x16) i16x8 {
    return v_s16(vmovl_s8(vget_low_s8(q_s8(a)))).wrapping_add(v_s16(vmovl_s8(vget_low_s8(q_s8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Neon])
fn widen_add_hi_i8x16(a: i8x16, b: i8x16) i16x8 {
    return v_s16(vmovl_high_s8(q_s8(a))).wrapping_add(v_s16(vmovl_high_s8(q_s8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Neon])
fn widen_add_lo_u8x16(a: u8x16, b: u8x16) u16x8 {
    return v_u16(vaddq_u16(vmovl_u8(vget_low_u8(q_u8(a))), vmovl_u8(vget_low_u8(q_u8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Neon])
fn widen_add_hi_u8x16(a: u8x16, b: u8x16) u16x8 {
    return v_u16(vaddq_u16(vmovl_high_u8(q_u8(a)), vmovl_high_u8(q_u8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Neon])
fn widen_add_lo_i16x8(a: i16x8, b: i16x8) i32x4 {
    return v_s32(vmovl_s16(vget_low_s16(q_s16(a)))).wrapping_add(v_s32(vmovl_s16(vget_low_s16(q_s16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Neon])
fn widen_add_hi_i16x8(a: i16x8, b: i16x8) i32x4 {
    return v_s32(vmovl_high_s16(q_s16(a))).wrapping_add(v_s32(vmovl_high_s16(q_s16(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Neon])
fn widen_add_lo_u16x8(a: u16x8, b: u16x8) u32x4 {
    return v_u32(vaddq_u32(vmovl_u16(vget_low_u16(q_u16(a))), vmovl_u16(vget_low_u16(q_u16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Neon])
fn widen_add_hi_u16x8(a: u16x8, b: u16x8) u32x4 {
    return v_u32(vaddq_u32(vmovl_high_u16(q_u16(a)), vmovl_high_u16(q_u16(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Neon])
fn widen_add_lo_i32x4(a: i32x4, b: i32x4) i64x2 {
    return v_s64(vmovl_s32(vget_low_s32(q_s32(a)))).wrapping_add(v_s64(vmovl_s32(vget_low_s32(q_s32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Neon])
fn widen_add_hi_i32x4(a: i32x4, b: i32x4) i64x2 {
    return v_s64(vmovl_high_s32(q_s32(a))).wrapping_add(v_s64(vmovl_high_s32(q_s32(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddLo, [cpu::Feature::Neon])
fn widen_add_lo_u32x4(a: u32x4, b: u32x4) u64x2 {
    return v_u64(vaddq_u64(vmovl_u32(vget_low_u32(q_u32(a))), vmovl_u32(vget_low_u32(q_u32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenAddHi, [cpu::Feature::Neon])
fn widen_add_hi_u32x4(a: u32x4, b: u32x4) u64x2 {
    return v_u64(vaddq_u64(vmovl_high_u32(q_u32(a)), vmovl_high_u32(q_u32(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Neon])
fn widen_mul_lo_i8x16(a: i8x16, b: i8x16) i16x8 {
    return v_s16(vmull_s8(vget_low_s8(q_s8(a)), vget_low_s8(q_s8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Neon])
fn widen_mul_hi_i8x16(a: i8x16, b: i8x16) i16x8 {
    return v_s16(vmull_high_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Neon])
fn widen_mul_lo_u8x16(a: u8x16, b: u8x16) u16x8 {
    return v_u16(vmull_u8(vget_low_u8(q_u8(a)), vget_low_u8(q_u8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Neon])
fn widen_mul_hi_u8x16(a: u8x16, b: u8x16) u16x8 {
    return v_u16(vmull_high_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Neon])
fn widen_mul_lo_i16x8(a: i16x8, b: i16x8) i32x4 {
    return v_s32(vmull_s16(vget_low_s16(q_s16(a)), vget_low_s16(q_s16(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Neon])
fn widen_mul_hi_i16x8(a: i16x8, b: i16x8) i32x4 {
    return v_s32(vmull_high_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Neon])
fn widen_mul_lo_u16x8(a: u16x8, b: u16x8) u32x4 {
    return v_u32(vmull_u16(vget_low_u16(q_u16(a)), vget_low_u16(q_u16(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Neon])
fn widen_mul_hi_u16x8(a: u16x8, b: u16x8) u32x4 {
    return v_u32(vmull_high_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Neon])
fn widen_mul_lo_i32x4(a: i32x4, b: i32x4) i64x2 {
    return v_s64(vmull_s32(vget_low_s32(q_s32(a)), vget_low_s32(q_s32(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Neon])
fn widen_mul_hi_i32x4(a: i32x4, b: i32x4) i64x2 {
    return v_s64(vmull_high_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulLo, [cpu::Feature::Neon])
fn widen_mul_lo_u32x4(a: u32x4, b: u32x4) u64x2 {
    return v_u64(vmull_u32(vget_low_u32(q_u32(a)), vget_low_u32(q_u32(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::WidenMulHi, [cpu::Feature::Neon])
fn widen_mul_hi_u32x4(a: u32x4, b: u32x4) u64x2 {
    return v_u64(vmull_high_u32(q_u32(a), q_u32(b)));
}

// ---- Pairwise widen & dot -----------------------------------------------------------------------------

@arch(aarch64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Neon])
fn pairwise_add_widen_i8x16(a: i8x16) i16x8 {
    return v_s16(vpaddlq_s8(q_s8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Neon])
fn pairwise_add_widen_u8x16(a: u8x16) u16x8 {
    return v_u16(vpaddlq_u8(q_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Neon])
fn pairwise_add_widen_i16x8(a: i16x8) i32x4 {
    return v_s32(vpaddlq_s16(q_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Neon])
fn pairwise_add_widen_u16x8(a: u16x8) u32x4 {
    return v_u32(vpaddlq_u16(q_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Neon])
fn pairwise_add_widen_i32x4(a: i32x4) i64x2 {
    return v_s64(vpaddlq_s32(q_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseAddWiden, [cpu::Feature::Neon])
fn pairwise_add_widen_u32x4(a: u32x4) u64x2 {
    return v_u64(vpaddlq_u32(q_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Neon])
fn pairwise_dot_i8x16(a: i8x16, b: i8x16) i16x8 {
    let qa = q_s8(a);
    let qb = q_s8(b);
    return v_s16(vpaddq_s16(vmull_s8(vget_low_s8(qa), vget_low_s8(qb)), vmull_high_s8(qa, qb)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Neon])
fn pairwise_dot_u8x16(a: u8x16, b: u8x16) u16x8 {
    let qa = q_u8(a);
    let qb = q_u8(b);
    return v_u16(vpaddq_u16(vmull_u8(vget_low_u8(qa), vget_low_u8(qb)), vmull_high_u8(qa, qb)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Neon])
fn pairwise_dot_i16x8(a: i16x8, b: i16x8) i32x4 {
    let qa = q_s16(a);
    let qb = q_s16(b);
    return v_s32(vpaddq_s32(vmull_s16(vget_low_s16(qa), vget_low_s16(qb)), vmull_high_s16(qa, qb)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Neon])
fn pairwise_dot_u16x8(a: u16x8, b: u16x8) u32x4 {
    let qa = q_u16(a);
    let qb = q_u16(b);
    return v_u32(vpaddq_u32(vmull_u16(vget_low_u16(qa), vget_low_u16(qb)), vmull_high_u16(qa, qb)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Neon])
fn pairwise_dot_i32x4(a: i32x4, b: i32x4) i64x2 {
    let qa = q_s32(a);
    let qb = q_s32(b);
    return v_s64(vpaddq_s64(vmull_s32(vget_low_s32(qa), vget_low_s32(qb)), vmull_high_s32(qa, qb)));
}

@arch(aarch64)
@simd_impl(simd::Op::PairwiseDot, [cpu::Feature::Neon])
fn pairwise_dot_u32x4(a: u32x4, b: u32x4) u64x2 {
    let qa = q_u32(a);
    let qb = q_u32(b);
    return v_u64(vpaddq_u64(vmull_u32(vget_low_u32(qa), vget_low_u32(qb)), vmull_high_u32(qa, qb)));
}

// ---- Dot4Add ------------------------------------------------------------------------------------------

@arch(aarch64)
@simd_impl(simd::Op::Dot4Add, [cpu::Feature::Dotprod])
fn dot4_add_i8x16_i8x16(acc: i32x4, a: i8x16, b: i8x16) i32x4 {
    return v_s32(vdotq_s32(q_s32(acc), q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Dot4Add, [cpu::Feature::Dotprod])
fn dot4_add_u8x16_u8x16(acc: i32x4, a: u8x16, b: u8x16) i32x4 {
    return v_s32(vreinterpretq_s32_u32(vdotq_u32(vreinterpretq_u32_s32(q_s32(acc)), q_u8(a), q_u8(b))));
}

// ---- Approx float ops ---------------------------------------------------------------------------------

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_f32(x: f32x4) float32x4_t {
    return unsafe vld1q_f32(((&x) as *const f32x4) as *const f32);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_f32(r: float32x4_t) f32x4 {
    let mut x = unsafe zeroed::<f32x4>();
    unsafe vst1q_f32(((&mut x) as *mut f32x4) as *mut f32, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_f64(x: f64x2) float64x2_t {
    return unsafe vld1q_f64(((&x) as *const f64x2) as *const f64);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_f64(r: float64x2_t) f64x2 {
    let mut x = unsafe zeroed::<f64x2>();
    unsafe vst1q_f64(((&mut x) as *mut f64x2) as *mut f64, r);
    return x;
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Neon])
fn approx_min_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vminq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMin, [cpu::Feature::Neon])
fn approx_min_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vminq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Neon])
fn approx_max_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vmaxq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMax, [cpu::Feature::Neon])
fn approx_max_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vmaxq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Neon])
fn approx_mul_add_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return v_f32(vfmaq_f32(q_f32(c), q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMulAdd, [cpu::Feature::Neon])
fn approx_mul_add_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return v_f64(vfmaq_f64(q_f64(c), q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Neon])
fn approx_mul_sub_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return v_f32(vfmaq_f32(vnegq_f32(q_f32(c)), q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxMulSub, [cpu::Feature::Neon])
fn approx_mul_sub_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return v_f64(vfmaq_f64(vnegq_f64(q_f64(c)), q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRcp, [cpu::Feature::Neon])
fn approx_rcp_f32x4(a: f32x4) f32x4 {
    return v_f32(vrecpeq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRcp, [cpu::Feature::Neon])
fn approx_rcp_f64x2(a: f64x2) f64x2 {
    return v_f64(vrecpeq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRcpNr, [cpu::Feature::Neon])
fn approx_rcp_nr_f32x4(a: f32x4) f32x4 {
    let x = q_f32(a);
    let e = vrecpeq_f32(x);
    return v_f32(vmulq_f32(e, vrecpsq_f32(x, e)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRcpNr, [cpu::Feature::Neon])
fn approx_rcp_nr_f64x2(a: f64x2) f64x2 {
    let x = q_f64(a);
    let e = vrecpeq_f64(x);
    return v_f64(vmulq_f64(e, vrecpsq_f64(x, e)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRsqrt, [cpu::Feature::Neon])
fn approx_rsqrt_f32x4(a: f32x4) f32x4 {
    return v_f32(vrsqrteq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRsqrt, [cpu::Feature::Neon])
fn approx_rsqrt_f64x2(a: f64x2) f64x2 {
    return v_f64(vrsqrteq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRsqrtNr, [cpu::Feature::Neon])
fn approx_rsqrt_nr_f32x4(a: f32x4) f32x4 {
    let x = q_f32(a);
    let e = vrsqrteq_f32(x);
    return v_f32(vmulq_f32(e, vrsqrtsq_f32(vmulq_f32(x, e), e)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxRsqrtNr, [cpu::Feature::Neon])
fn approx_rsqrt_nr_f64x2(a: f64x2) f64x2 {
    let x = q_f64(a);
    let e = vrsqrteq_f64(x);
    return v_f64(vmulq_f64(e, vrsqrtsq_f64(vmulq_f64(x, e), e)));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxReduceMin, [cpu::Feature::Neon])
fn approx_reduce_min_f32x4(a: f32x4) f32 {
    return vminvq_f32(q_f32(a));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxReduceMin, [cpu::Feature::Neon])
fn approx_reduce_min_f64x2(a: f64x2) f64 {
    return vminvq_f64(q_f64(a));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxReduceMax, [cpu::Feature::Neon])
fn approx_reduce_max_f32x4(a: f32x4) f32 {
    return vmaxvq_f32(q_f32(a));
}

@arch(aarch64)
@simd_impl(simd::Op::ApproxReduceMax, [cpu::Feature::Neon])
fn approx_reduce_max_f64x2(a: f64x2) f64 {
    return vmaxvq_f64(q_f64(a));
}
