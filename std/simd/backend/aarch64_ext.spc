// Extended AArch64 Neon `@simd_impl` lowerings for swizzle, widening arithmetic, dot
// products, and opt-in approximate floating-point operations beyond the core op table.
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

@arch(aarch64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Neon])
fn swizzle2_or_zero_i8x16(a: i8x16, b: i8x16, idx: u8x16) i8x16 {
    let i = q_u8(idx);
    let r0 = vqtbl1q_u8(vreinterpretq_u8_s8(q_s8(a)), i);
    let i1 = vsubq_u8(i, vdupq_n_u8(16));
    return v_s8(vreinterpretq_s8_u8(vqtbx1q_u8(r0, vreinterpretq_u8_s8(q_s8(b)), i1)));
}

@arch(aarch64)
@simd_impl(simd::Op::Swizzle2OrZero, [cpu::Feature::Neon])
fn swizzle2_or_zero_u8x16(a: u8x16, b: u8x16, idx: u8x16) u8x16 {
    let i = q_u8(idx);
    let r0 = vqtbl1q_u8(q_u8(a), i);
    let i1 = vsubq_u8(i, vdupq_n_u8(16));
    return v_u8(vqtbx1q_u8(r0, q_u8(b), i1));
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

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_s64(x: i64x2) int64x2_t {
    return unsafe vld1q_s64(((&x) as *const i64x2) as *const i64);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn q_u64(x: u64x2) uint64x2_t {
    return unsafe vld1q_u64(((&x) as *const u64x2) as *const u64);
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vreinterpretq_s8_u8(vaddq_u8(vreinterpretq_u8_s8(q_s8(a)), vreinterpretq_u8_s8(q_s8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vreinterpretq_s8_u8(vsubq_u8(vreinterpretq_u8_s8(q_s8(a)), vreinterpretq_u8_s8(q_s8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vreinterpretq_s8_u8(vmulq_u8(vreinterpretq_u8_s8(q_s8(a)), vreinterpretq_u8_s8(q_s8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vaddq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vsubq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vmulq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vreinterpretq_s16_u16(vaddq_u16(vreinterpretq_u16_s16(q_s16(a)), vreinterpretq_u16_s16(q_s16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vreinterpretq_s16_u16(vsubq_u16(vreinterpretq_u16_s16(q_s16(a)), vreinterpretq_u16_s16(q_s16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vreinterpretq_s16_u16(vmulq_u16(vreinterpretq_u16_s16(q_s16(a)), vreinterpretq_u16_s16(q_s16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vaddq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vsubq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vmulq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vreinterpretq_s32_u32(vaddq_u32(vreinterpretq_u32_s32(q_s32(a)), vreinterpretq_u32_s32(q_s32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vreinterpretq_s32_u32(vsubq_u32(vreinterpretq_u32_s32(q_s32(a)), vreinterpretq_u32_s32(q_s32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vreinterpretq_s32_u32(vmulq_u32(vreinterpretq_u32_s32(q_s32(a)), vreinterpretq_u32_s32(q_s32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vaddq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vsubq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vmulq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_i64x2(a: i64x2, b: i64x2) i64x2 {
    return v_s64(vreinterpretq_s64_u64(vaddq_u64(vreinterpretq_u64_s64(q_s64(a)), vreinterpretq_u64_s64(q_s64(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_i64x2(a: i64x2, b: i64x2) i64x2 {
    return v_s64(vreinterpretq_s64_u64(vsubq_u64(vreinterpretq_u64_s64(q_s64(a)), vreinterpretq_u64_s64(q_s64(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vaddq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vsubq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Add, [cpu::Feature::Neon])
fn add_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vaddq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Neon])
fn sub_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vsubq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Neon])
fn mul_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vmulq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Div, [cpu::Feature::Neon])
fn div_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vdivq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Add, [cpu::Feature::Neon])
fn add_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vaddq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Neon])
fn sub_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vsubq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Neon])
fn mul_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vmulq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Div, [cpu::Feature::Neon])
fn div_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vdivq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_i8x16(a: i8x16) i8x16 {
    return v_s8(vreinterpretq_s8_u8(vsubq_u8(vreinterpretq_u8_s8(vdupq_n_s8(0)), vreinterpretq_u8_s8(q_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vqaddq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vqsubq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vandq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vorrq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(veorq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_i8x16(a: i8x16) i8x16 {
    return v_s8(vreinterpretq_s8_u8(vmvnq_u8(vreinterpretq_u8_s8(q_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vminq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_i8x16(a: i8x16, b: i8x16) i8x16 {
    return v_s8(vmaxq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_i8x16(a: i8x16, b: i8x16) u8x16 {
    return v_u8(vreinterpretq_u8_s8(vabdq_s8(q_s8(a), q_s8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_i8x16(a: i8x16) i8x16 {
    return v_s8(vclzq_s8(q_s8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Neon])
fn wrapping_abs_i8x16(a: i8x16) i8x16 {
    return v_s8(vabsq_s8(q_s8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_i8x16(a: i8x16) i8x16 {
    return v_s8(vreinterpretq_s8_u8(vcntq_u8(vreinterpretq_u8_s8(q_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_i8x16(a: i8x16) i8x16 {
    return v_s8(vreinterpretq_s8_u8(vrbitq_u8(vreinterpretq_u8_s8(q_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_i8x16(a: i8x16) i8x16 {
    return v_s8(vclzq_s8(vreinterpretq_s8_u8(vrbitq_u8(vreinterpretq_u8_s8(q_s8(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_i8x16(a: i8x16, n: i8) i8x16 {
    return v_s8(vshlq_s8(q_s8(a), vdupq_n_s8(n)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_i8x16(a: i8x16, n: i8) i8x16 {
    return v_s8(vshlq_s8(q_s8(a), vdupq_n_s8(-n)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_i8x16(a: i8x16, n: i8x16) i8x16 {
    return v_s8(vshlq_s8(q_s8(a), vandq_s8(q_s8(n), vdupq_n_s8(7))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_i8x16(a: i8x16, n: i8x16) i8x16 {
    return v_s8(vshlq_s8(q_s8(a), vnegq_s8(vandq_s8(q_s8(n), vdupq_n_s8(7)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_i8x16(a: i8x16, n: i8x16) i8x16 {
    let k = vandq_s8(q_s8(n), vdupq_n_s8(7));
    let x = vreinterpretq_u8_s8(q_s8(a));
    return v_s8(vreinterpretq_s8_u8(vorrq_u8(vshlq_u8(x, k), vshlq_u8(x, vnegq_s8(vsubq_s8(vdupq_n_s8(8), k))))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_i8x16(a: i8x16, n: i8x16) i8x16 {
    let k = vandq_s8(q_s8(n), vdupq_n_s8(7));
    let x = vreinterpretq_u8_s8(q_s8(a));
    return v_s8(vreinterpretq_s8_u8(vorrq_u8(vshlq_u8(x, vsubq_s8(vdupq_n_s8(8), k)), vshlq_u8(x, vnegq_s8(k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_u8x16(a: u8x16) u8x16 {
    return v_u8(vsubq_u8(vdupq_n_u8(0), q_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vqaddq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vqsubq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vandq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vorrq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(veorq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_u8x16(a: u8x16) u8x16 {
    return v_u8(vmvnq_u8(q_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vminq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vmaxq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vabdq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_u8x16(a: u8x16) u8x16 {
    return v_u8(vclzq_u8(q_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_u8x16(a: u8x16) u8x16 {
    return v_u8(vcntq_u8(q_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_u8x16(a: u8x16) u8x16 {
    return v_u8(vrbitq_u8(q_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_u8x16(a: u8x16) u8x16 {
    return v_u8(vclzq_u8(vrbitq_u8(q_u8(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_u8x16(a: u8x16, n: u8) u8x16 {
    return v_u8(vshlq_u8(q_u8(a), vdupq_n_s8(n as i8)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_u8x16(a: u8x16, n: u8) u8x16 {
    return v_u8(vshlq_u8(q_u8(a), vdupq_n_s8(-(n as i8))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_u8x16(a: u8x16, n: u8x16) u8x16 {
    return v_u8(vshlq_u8(q_u8(a), vandq_s8(vreinterpretq_s8_u8(q_u8(n)), vdupq_n_s8(7))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_u8x16(a: u8x16, n: u8x16) u8x16 {
    return v_u8(vshlq_u8(q_u8(a), vnegq_s8(vandq_s8(vreinterpretq_s8_u8(q_u8(n)), vdupq_n_s8(7)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_u8x16(a: u8x16, n: u8x16) u8x16 {
    let k = vandq_s8(vreinterpretq_s8_u8(q_u8(n)), vdupq_n_s8(7));
    let x = q_u8(a);
    return v_u8(vorrq_u8(vshlq_u8(x, k), vshlq_u8(x, vnegq_s8(vsubq_s8(vdupq_n_s8(8), k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_u8x16(a: u8x16, n: u8x16) u8x16 {
    let k = vandq_s8(vreinterpretq_s8_u8(q_u8(n)), vdupq_n_s8(7));
    let x = q_u8(a);
    return v_u8(vorrq_u8(vshlq_u8(x, vsubq_s8(vdupq_n_s8(8), k)), vshlq_u8(x, vnegq_s8(k))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_i16x8(a: i16x8) i16x8 {
    return v_s16(
        vreinterpretq_s16_u16(vsubq_u16(vreinterpretq_u16_s16(vdupq_n_s16(0)), vreinterpretq_u16_s16(q_s16(a)))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vqaddq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vqsubq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vandq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vorrq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(veorq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_i16x8(a: i16x8) i16x8 {
    return v_s16(vreinterpretq_s16_u8(vmvnq_u8(vreinterpretq_u8_s16(q_s16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vminq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_i16x8(a: i16x8, b: i16x8) i16x8 {
    return v_s16(vmaxq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_i16x8(a: i16x8, b: i16x8) u16x8 {
    return v_u16(vreinterpretq_u16_s16(vabdq_s16(q_s16(a), q_s16(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_i16x8(a: i16x8) i16x8 {
    return v_s16(vclzq_s16(q_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Neon])
fn wrapping_abs_i16x8(a: i16x8) i16x8 {
    return v_s16(vabsq_s16(q_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_i16x8(a: i16x8) i16x8 {
    return v_s16(vreinterpretq_s16_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_s16(q_s16(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_i16x8(a: i16x8) i16x8 {
    return v_s16(vreinterpretq_s16_u8(vrev16q_u8(vrbitq_u8(vreinterpretq_u8_s16(q_s16(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_i16x8(a: i16x8) i16x8 {
    return v_s16(vreinterpretq_s16_u8(vrev16q_u8(vreinterpretq_u8_s16(q_s16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_i16x8(a: i16x8) i16x8 {
    return v_s16(vclzq_s16(vreinterpretq_s16_u8(vrev16q_u8(vrbitq_u8(vreinterpretq_u8_s16(q_s16(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_i16x8(a: i16x8, n: i16) i16x8 {
    return v_s16(vshlq_s16(q_s16(a), vdupq_n_s16(n)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_i16x8(a: i16x8, n: i16) i16x8 {
    return v_s16(vshlq_s16(q_s16(a), vdupq_n_s16(-n)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_i16x8(a: i16x8, n: i16x8) i16x8 {
    return v_s16(vshlq_s16(q_s16(a), vandq_s16(q_s16(n), vdupq_n_s16(15))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_i16x8(a: i16x8, n: i16x8) i16x8 {
    return v_s16(vshlq_s16(q_s16(a), vnegq_s16(vandq_s16(q_s16(n), vdupq_n_s16(15)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_i16x8(a: i16x8, n: i16x8) i16x8 {
    let k = vandq_s16(q_s16(n), vdupq_n_s16(15));
    let x = vreinterpretq_u16_s16(q_s16(a));
    return v_s16(
        vreinterpretq_s16_u16(vorrq_u16(vshlq_u16(x, k), vshlq_u16(x, vnegq_s16(vsubq_s16(vdupq_n_s16(16), k))))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_i16x8(a: i16x8, n: i16x8) i16x8 {
    let k = vandq_s16(q_s16(n), vdupq_n_s16(15));
    let x = vreinterpretq_u16_s16(q_s16(a));
    return v_s16(
        vreinterpretq_s16_u16(vorrq_u16(vshlq_u16(x, vsubq_s16(vdupq_n_s16(16), k)), vshlq_u16(x, vnegq_s16(k)))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_u16x8(a: u16x8) u16x8 {
    return v_u16(vsubq_u16(vdupq_n_u16(0), q_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vqaddq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vqsubq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vandq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vorrq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(veorq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_u16x8(a: u16x8) u16x8 {
    return v_u16(vreinterpretq_u16_u8(vmvnq_u8(vreinterpretq_u8_u16(q_u16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vminq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vmaxq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vabdq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_u16x8(a: u16x8) u16x8 {
    return v_u16(vclzq_u16(q_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_u16x8(a: u16x8) u16x8 {
    return v_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u16(q_u16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_u16x8(a: u16x8) u16x8 {
    return v_u16(vreinterpretq_u16_u8(vrev16q_u8(vrbitq_u8(vreinterpretq_u8_u16(q_u16(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_u16x8(a: u16x8) u16x8 {
    return v_u16(vreinterpretq_u16_u8(vrev16q_u8(vreinterpretq_u8_u16(q_u16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_u16x8(a: u16x8) u16x8 {
    return v_u16(vclzq_u16(vreinterpretq_u16_u8(vrev16q_u8(vrbitq_u8(vreinterpretq_u8_u16(q_u16(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_u16x8(a: u16x8, n: u16) u16x8 {
    return v_u16(vshlq_u16(q_u16(a), vdupq_n_s16(n as i16)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_u16x8(a: u16x8, n: u16) u16x8 {
    return v_u16(vshlq_u16(q_u16(a), vdupq_n_s16(-(n as i16))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_u16x8(a: u16x8, n: u16x8) u16x8 {
    return v_u16(vshlq_u16(q_u16(a), vandq_s16(vreinterpretq_s16_u16(q_u16(n)), vdupq_n_s16(15))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_u16x8(a: u16x8, n: u16x8) u16x8 {
    return v_u16(vshlq_u16(q_u16(a), vnegq_s16(vandq_s16(vreinterpretq_s16_u16(q_u16(n)), vdupq_n_s16(15)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_u16x8(a: u16x8, n: u16x8) u16x8 {
    let k = vandq_s16(vreinterpretq_s16_u16(q_u16(n)), vdupq_n_s16(15));
    let x = q_u16(a);
    return v_u16(vorrq_u16(vshlq_u16(x, k), vshlq_u16(x, vnegq_s16(vsubq_s16(vdupq_n_s16(16), k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_u16x8(a: u16x8, n: u16x8) u16x8 {
    let k = vandq_s16(vreinterpretq_s16_u16(q_u16(n)), vdupq_n_s16(15));
    let x = q_u16(a);
    return v_u16(vorrq_u16(vshlq_u16(x, vsubq_s16(vdupq_n_s16(16), k)), vshlq_u16(x, vnegq_s16(k))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_i32x4(a: i32x4) i32x4 {
    return v_s32(
        vreinterpretq_s32_u32(vsubq_u32(vreinterpretq_u32_s32(vdupq_n_s32(0)), vreinterpretq_u32_s32(q_s32(a)))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vqaddq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vqsubq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vandq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vorrq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(veorq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_i32x4(a: i32x4) i32x4 {
    return v_s32(vreinterpretq_s32_u8(vmvnq_u8(vreinterpretq_u8_s32(q_s32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vminq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_i32x4(a: i32x4, b: i32x4) i32x4 {
    return v_s32(vmaxq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_i32x4(a: i32x4, b: i32x4) u32x4 {
    return v_u32(vreinterpretq_u32_s32(vabdq_s32(q_s32(a), q_s32(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_i32x4(a: i32x4) i32x4 {
    return v_s32(vclzq_s32(q_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Neon])
fn wrapping_abs_i32x4(a: i32x4) i32x4 {
    return v_s32(vabsq_s32(q_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_i32x4(a: i32x4) i32x4 {
    return v_s32(vreinterpretq_s32_u32(vpaddlq_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_s32(q_s32(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_i32x4(a: i32x4) i32x4 {
    return v_s32(vreinterpretq_s32_u8(vrev32q_u8(vrbitq_u8(vreinterpretq_u8_s32(q_s32(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_i32x4(a: i32x4) i32x4 {
    return v_s32(vreinterpretq_s32_u8(vrev32q_u8(vreinterpretq_u8_s32(q_s32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_i32x4(a: i32x4) i32x4 {
    return v_s32(vclzq_s32(vreinterpretq_s32_u8(vrev32q_u8(vrbitq_u8(vreinterpretq_u8_s32(q_s32(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_i32x4(a: i32x4, n: i32) i32x4 {
    return v_s32(vshlq_s32(q_s32(a), vdupq_n_s32(n)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_i32x4(a: i32x4, n: i32) i32x4 {
    return v_s32(vshlq_s32(q_s32(a), vdupq_n_s32(-n)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_i32x4(a: i32x4, n: i32x4) i32x4 {
    return v_s32(vshlq_s32(q_s32(a), vandq_s32(q_s32(n), vdupq_n_s32(31))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_i32x4(a: i32x4, n: i32x4) i32x4 {
    return v_s32(vshlq_s32(q_s32(a), vnegq_s32(vandq_s32(q_s32(n), vdupq_n_s32(31)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_i32x4(a: i32x4, n: i32x4) i32x4 {
    let k = vandq_s32(q_s32(n), vdupq_n_s32(31));
    let x = vreinterpretq_u32_s32(q_s32(a));
    return v_s32(
        vreinterpretq_s32_u32(vorrq_u32(vshlq_u32(x, k), vshlq_u32(x, vnegq_s32(vsubq_s32(vdupq_n_s32(32), k))))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_i32x4(a: i32x4, n: i32x4) i32x4 {
    let k = vandq_s32(q_s32(n), vdupq_n_s32(31));
    let x = vreinterpretq_u32_s32(q_s32(a));
    return v_s32(
        vreinterpretq_s32_u32(vorrq_u32(vshlq_u32(x, vsubq_s32(vdupq_n_s32(32), k)), vshlq_u32(x, vnegq_s32(k)))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_u32x4(a: u32x4) u32x4 {
    return v_u32(vsubq_u32(vdupq_n_u32(0), q_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vqaddq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vqsubq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vandq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vorrq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(veorq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_u32x4(a: u32x4) u32x4 {
    return v_u32(vreinterpretq_u32_u8(vmvnq_u8(vreinterpretq_u8_u32(q_u32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vminq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vmaxq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vabdq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_u32x4(a: u32x4) u32x4 {
    return v_u32(vclzq_u32(q_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_u32x4(a: u32x4) u32x4 {
    return v_u32(vpaddlq_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u32(q_u32(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_u32x4(a: u32x4) u32x4 {
    return v_u32(vreinterpretq_u32_u8(vrev32q_u8(vrbitq_u8(vreinterpretq_u8_u32(q_u32(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_u32x4(a: u32x4) u32x4 {
    return v_u32(vreinterpretq_u32_u8(vrev32q_u8(vreinterpretq_u8_u32(q_u32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_u32x4(a: u32x4) u32x4 {
    return v_u32(vclzq_u32(vreinterpretq_u32_u8(vrev32q_u8(vrbitq_u8(vreinterpretq_u8_u32(q_u32(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_u32x4(a: u32x4, n: u32) u32x4 {
    return v_u32(vshlq_u32(q_u32(a), vdupq_n_s32(n as i32)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_u32x4(a: u32x4, n: u32) u32x4 {
    return v_u32(vshlq_u32(q_u32(a), vdupq_n_s32(-(n as i32))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_u32x4(a: u32x4, n: u32x4) u32x4 {
    return v_u32(vshlq_u32(q_u32(a), vandq_s32(vreinterpretq_s32_u32(q_u32(n)), vdupq_n_s32(31))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_u32x4(a: u32x4, n: u32x4) u32x4 {
    return v_u32(vshlq_u32(q_u32(a), vnegq_s32(vandq_s32(vreinterpretq_s32_u32(q_u32(n)), vdupq_n_s32(31)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_u32x4(a: u32x4, n: u32x4) u32x4 {
    let k = vandq_s32(vreinterpretq_s32_u32(q_u32(n)), vdupq_n_s32(31));
    let x = q_u32(a);
    return v_u32(vorrq_u32(vshlq_u32(x, k), vshlq_u32(x, vnegq_s32(vsubq_s32(vdupq_n_s32(32), k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_u32x4(a: u32x4, n: u32x4) u32x4 {
    let k = vandq_s32(vreinterpretq_s32_u32(q_u32(n)), vdupq_n_s32(31));
    let x = q_u32(a);
    return v_u32(vorrq_u32(vshlq_u32(x, vsubq_s32(vdupq_n_s32(32), k)), vshlq_u32(x, vnegq_s32(k))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_i64x2(a: i64x2) i64x2 {
    return v_s64(
        vreinterpretq_s64_u64(vsubq_u64(vreinterpretq_u64_s64(vdupq_n_s64(0)), vreinterpretq_u64_s64(q_s64(a)))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_i64x2(a: i64x2, b: i64x2) i64x2 {
    return v_s64(vqaddq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_i64x2(a: i64x2, b: i64x2) i64x2 {
    return v_s64(vqsubq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_i64x2(a: i64x2, b: i64x2) i64x2 {
    return v_s64(vandq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_i64x2(a: i64x2, b: i64x2) i64x2 {
    return v_s64(vorrq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_i64x2(a: i64x2, b: i64x2) i64x2 {
    return v_s64(veorq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_i64x2(a: i64x2) i64x2 {
    return v_s64(vreinterpretq_s64_u8(vmvnq_u8(vreinterpretq_u8_s64(q_s64(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_i64x2(a: i64x2, b: i64x2) i64x2 {
    let x = q_s64(a);
    let y = q_s64(b);
    let g = vcgtq_s64(x, y);
    return v_s64(vbslq_s64(g, y, x));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_i64x2(a: i64x2, b: i64x2) i64x2 {
    let x = q_s64(a);
    let y = q_s64(b);
    let g = vcgtq_s64(x, y);
    return v_s64(vbslq_s64(g, x, y));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_i64x2(a: i64x2, b: i64x2) u64x2 {
    let x = q_s64(a);
    let y = q_s64(b);
    let g = vcgtq_s64(x, y);
    return v_u64(
        vreinterpretq_u64_s64(
            vreinterpretq_s64_u64(
                vsubq_u64(vreinterpretq_u64_s64(vbslq_s64(g, x, y)), vreinterpretq_u64_s64(vbslq_s64(g, y, x))),
            ),
        ),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Neon])
fn wrapping_abs_i64x2(a: i64x2) i64x2 {
    return v_s64(vabsq_s64(q_s64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_i64x2(a: i64x2) i64x2 {
    return v_s64(vreinterpretq_s64_u64(vpaddlq_u32(vpaddlq_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_s64(q_s64(a))))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_i64x2(a: i64x2) i64x2 {
    return v_s64(vreinterpretq_s64_u8(vrev64q_u8(vrbitq_u8(vreinterpretq_u8_s64(q_s64(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_i64x2(a: i64x2) i64x2 {
    return v_s64(vreinterpretq_s64_u8(vrev64q_u8(vreinterpretq_u8_s64(q_s64(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_i64x2(a: i64x2, n: i64) i64x2 {
    return v_s64(vshlq_s64(q_s64(a), vdupq_n_s64(n)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_i64x2(a: i64x2, n: i64) i64x2 {
    return v_s64(vshlq_s64(q_s64(a), vdupq_n_s64(-n)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_i64x2(a: i64x2, n: i64x2) i64x2 {
    return v_s64(vshlq_s64(q_s64(a), vandq_s64(q_s64(n), vdupq_n_s64(63))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_i64x2(a: i64x2, n: i64x2) i64x2 {
    return v_s64(vshlq_s64(q_s64(a), vnegq_s64(vandq_s64(q_s64(n), vdupq_n_s64(63)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_i64x2(a: i64x2, n: i64x2) i64x2 {
    let k = vandq_s64(q_s64(n), vdupq_n_s64(63));
    let x = vreinterpretq_u64_s64(q_s64(a));
    return v_s64(
        vreinterpretq_s64_u64(vorrq_u64(vshlq_u64(x, k), vshlq_u64(x, vnegq_s64(vsubq_s64(vdupq_n_s64(64), k))))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_i64x2(a: i64x2, n: i64x2) i64x2 {
    let k = vandq_s64(q_s64(n), vdupq_n_s64(63));
    let x = vreinterpretq_u64_s64(q_s64(a));
    return v_s64(
        vreinterpretq_s64_u64(vorrq_u64(vshlq_u64(x, vsubq_s64(vdupq_n_s64(64), k)), vshlq_u64(x, vnegq_s64(k)))),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_u64x2(a: u64x2) u64x2 {
    return v_u64(vsubq_u64(vdupq_n_u64(0), q_u64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vqaddq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vqsubq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vandq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vorrq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(veorq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_u64x2(a: u64x2) u64x2 {
    return v_u64(vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(q_u64(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = q_u64(a);
    let y = q_u64(b);
    let g = vcgtq_u64(x, y);
    return v_u64(vbslq_u64(g, y, x));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = q_u64(a);
    let y = q_u64(b);
    let g = vcgtq_u64(x, y);
    return v_u64(vbslq_u64(g, x, y));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_u64x2(a: u64x2, b: u64x2) u64x2 {
    let x = q_u64(a);
    let y = q_u64(b);
    let g = vcgtq_u64(x, y);
    return v_u64(vsubq_u64(vbslq_u64(g, x, y), vbslq_u64(g, y, x)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_u64x2(a: u64x2) u64x2 {
    return v_u64(vpaddlq_u32(vpaddlq_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u64(q_u64(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_u64x2(a: u64x2) u64x2 {
    return v_u64(vreinterpretq_u64_u8(vrev64q_u8(vrbitq_u8(vreinterpretq_u8_u64(q_u64(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_u64x2(a: u64x2) u64x2 {
    return v_u64(vreinterpretq_u64_u8(vrev64q_u8(vreinterpretq_u8_u64(q_u64(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_u64x2(a: u64x2, n: u64) u64x2 {
    return v_u64(vshlq_u64(q_u64(a), vdupq_n_s64(n as i64)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_u64x2(a: u64x2, n: u64) u64x2 {
    return v_u64(vshlq_u64(q_u64(a), vdupq_n_s64(-(n as i64))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_u64x2(a: u64x2, n: u64x2) u64x2 {
    return v_u64(vshlq_u64(q_u64(a), vandq_s64(vreinterpretq_s64_u64(q_u64(n)), vdupq_n_s64(63))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_u64x2(a: u64x2, n: u64x2) u64x2 {
    return v_u64(vshlq_u64(q_u64(a), vnegq_s64(vandq_s64(vreinterpretq_s64_u64(q_u64(n)), vdupq_n_s64(63)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_u64x2(a: u64x2, n: u64x2) u64x2 {
    let k = vandq_s64(vreinterpretq_s64_u64(q_u64(n)), vdupq_n_s64(63));
    let x = q_u64(a);
    return v_u64(vorrq_u64(vshlq_u64(x, k), vshlq_u64(x, vnegq_s64(vsubq_s64(vdupq_n_s64(64), k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_u64x2(a: u64x2, n: u64x2) u64x2 {
    let k = vandq_s64(vreinterpretq_s64_u64(q_u64(n)), vdupq_n_s64(63));
    let x = q_u64(a);
    return v_u64(vorrq_u64(vshlq_u64(x, vsubq_s64(vdupq_n_s64(64), k)), vshlq_u64(x, vnegq_s64(k))));
}

@arch(aarch64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Neon])
fn neg_f32x4(a: f32x4) f32x4 {
    return v_f32(vnegq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Neon])
fn abs_f32x4(a: f32x4) f32x4 {
    return v_f32(vabsq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Neon])
fn sqrt_f32x4(a: f32x4) f32x4 {
    return v_f32(vsqrtq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Neon])
fn ceil_f32x4(a: f32x4) f32x4 {
    return v_f32(vrndpq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Neon])
fn floor_f32x4(a: f32x4) f32x4 {
    return v_f32(vrndmq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Neon])
fn trunc_f32x4(a: f32x4) f32x4 {
    return v_f32(vrndq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Neon])
fn round_even_f32x4(a: f32x4) f32x4 {
    return v_f32(vrndnq_f32(q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Neon])
fn fma_f32x4(a: f32x4, b: f32x4, c: f32x4) f32x4 {
    return v_f32(vfmaq_f32(q_f32(c), q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Neon])
fn minimum_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vminq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Neon])
fn maximum_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vmaxq_f32(q_f32(a), q_f32(b)));
}

// `vmaxq_f32(x, x)` quiets signaling NaNs because Clang/GCC fold `x * 1.0` and `fminnm(x, x)`.
// Selecting `qx` when `y` is NaN preserves first-NaN preference even if the compiler swaps `fminnm` operands.
@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_num_f32x4(a: f32x4, b: f32x4) f32x4 {
    let x = q_f32(a);
    let y = q_f32(b);
    let qx = vmaxq_f32(x, x);
    return v_f32(vbslq_f32(vceqq_f32(y, y), vminnmq_f32(qx, y), qx));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_num_f32x4(a: f32x4, b: f32x4) f32x4 {
    let x = q_f32(a);
    let y = q_f32(b);
    let qx = vmaxq_f32(x, x);
    return v_f32(vbslq_f32(vceqq_f32(y, y), vmaxnmq_f32(qx, y), qx));
}

@arch(aarch64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Neon])
fn copysign_f32x4(a: f32x4, b: f32x4) f32x4 {
    return v_f32(vbslq_f32(vreinterpretq_u32_f32(vdupq_n_f32(-0.0)), q_f32(b), q_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Neon])
fn neg_f64x2(a: f64x2) f64x2 {
    return v_f64(vnegq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Neon])
fn abs_f64x2(a: f64x2) f64x2 {
    return v_f64(vabsq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Neon])
fn sqrt_f64x2(a: f64x2) f64x2 {
    return v_f64(vsqrtq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Neon])
fn ceil_f64x2(a: f64x2) f64x2 {
    return v_f64(vrndpq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Neon])
fn floor_f64x2(a: f64x2) f64x2 {
    return v_f64(vrndmq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Neon])
fn trunc_f64x2(a: f64x2) f64x2 {
    return v_f64(vrndq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Neon])
fn round_even_f64x2(a: f64x2) f64x2 {
    return v_f64(vrndnq_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Neon])
fn fma_f64x2(a: f64x2, b: f64x2, c: f64x2) f64x2 {
    return v_f64(vfmaq_f64(q_f64(c), q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Neon])
fn minimum_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vminq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Neon])
fn maximum_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vmaxq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_num_f64x2(a: f64x2, b: f64x2) f64x2 {
    let x = q_f64(a);
    let y = q_f64(b);
    let qx = vmaxq_f64(x, x);
    return v_f64(vbslq_f64(vceqq_f64(y, y), vminnmq_f64(qx, y), qx));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_num_f64x2(a: f64x2, b: f64x2) f64x2 {
    let x = q_f64(a);
    let y = q_f64(b);
    let qx = vmaxq_f64(x, x);
    return v_f64(vbslq_f64(vceqq_f64(y, y), vmaxnmq_f64(qx, y), qx));
}

@arch(aarch64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Neon])
fn copysign_f64x2(a: f64x2, b: f64x2) f64x2 {
    return v_f64(vbslq_f64(vreinterpretq_u64_f64(vdupq_n_f64(-0.0)), q_f64(b), q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    return v_u8(vceqq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    return v_u8(vcltq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    return v_u8(vcleq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    return v_u8(vcgtq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    return v_u8(vcgeq_s8(q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_i8x16(a: i8x16, b: i8x16) u8x16 {
    return v_u8(vmvnq_u8(vceqq_s8(q_s8(a), q_s8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_i8x16(m: u8x16, a: i8x16, b: i8x16) i8x16 {
    return v_s8(vbslq_s8(q_u8(m), q_s8(a), q_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vceqq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vcltq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vcleq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vcgtq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vcgeq_u8(q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_u8x16(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vmvnq_u8(vceqq_u8(q_u8(a), q_u8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_u8x16(m: u8x16, a: u8x16, b: u8x16) u8x16 {
    return v_u8(vbslq_u8(q_u8(m), q_u8(a), q_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    return v_u16(vceqq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    return v_u16(vcltq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    return v_u16(vcleq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    return v_u16(vcgtq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    return v_u16(vcgeq_s16(q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_i16x8(a: i16x8, b: i16x8) u16x8 {
    return v_u16(vreinterpretq_u16_u8(vmvnq_u8(vreinterpretq_u8_u16(vceqq_s16(q_s16(a), q_s16(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_i16x8(m: u16x8, a: i16x8, b: i16x8) i16x8 {
    return v_s16(vbslq_s16(q_u16(m), q_s16(a), q_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vceqq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vcltq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vcleq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vcgtq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vcgeq_u16(q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_u16x8(a: u16x8, b: u16x8) u16x8 {
    return v_u16(vreinterpretq_u16_u8(vmvnq_u8(vreinterpretq_u8_u16(vceqq_u16(q_u16(a), q_u16(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_u16x8(m: u16x8, a: u16x8, b: u16x8) u16x8 {
    return v_u16(vbslq_u16(q_u16(m), q_u16(a), q_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    return v_u32(vceqq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    return v_u32(vcltq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    return v_u32(vcleq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    return v_u32(vcgtq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    return v_u32(vcgeq_s32(q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_i32x4(a: i32x4, b: i32x4) u32x4 {
    return v_u32(vreinterpretq_u32_u8(vmvnq_u8(vreinterpretq_u8_u32(vceqq_s32(q_s32(a), q_s32(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_i32x4(m: u32x4, a: i32x4, b: i32x4) i32x4 {
    return v_s32(vbslq_s32(q_u32(m), q_s32(a), q_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vceqq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vcltq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vcleq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vcgtq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vcgeq_u32(q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_u32x4(a: u32x4, b: u32x4) u32x4 {
    return v_u32(vreinterpretq_u32_u8(vmvnq_u8(vreinterpretq_u8_u32(vceqq_u32(q_u32(a), q_u32(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_u32x4(m: u32x4, a: u32x4, b: u32x4) u32x4 {
    return v_u32(vbslq_u32(q_u32(m), q_u32(a), q_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    return v_u64(vceqq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    return v_u64(vcltq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    return v_u64(vcleq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    return v_u64(vcgtq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    return v_u64(vcgeq_s64(q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_i64x2(a: i64x2, b: i64x2) u64x2 {
    return v_u64(vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(vceqq_s64(q_s64(a), q_s64(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_i64x2(m: u64x2, a: i64x2, b: i64x2) i64x2 {
    return v_s64(vbslq_s64(q_u64(m), q_s64(a), q_s64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vceqq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vcltq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vcleq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vcgtq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vcgeq_u64(q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_u64x2(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(vceqq_u64(q_u64(a), q_u64(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_u64x2(m: u64x2, a: u64x2, b: u64x2) u64x2 {
    return v_u64(vbslq_u64(q_u64(m), q_u64(a), q_u64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    return v_u32(vceqq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    return v_u32(vcltq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    return v_u32(vcleq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    return v_u32(vcgtq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    return v_u32(vcgeq_f32(q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_f32x4(a: f32x4, b: f32x4) u32x4 {
    return v_u32(vreinterpretq_u32_u8(vmvnq_u8(vreinterpretq_u8_u32(vceqq_f32(q_f32(a), q_f32(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_f32x4(m: u32x4, a: f32x4, b: f32x4) f32x4 {
    return v_f32(vbslq_f32(q_u32(m), q_f32(a), q_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    return v_u64(vceqq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    return v_u64(vcltq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    return v_u64(vcleq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    return v_u64(vcgtq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    return v_u64(vcgeq_f64(q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_f64x2(a: f64x2, b: f64x2) u64x2 {
    return v_u64(vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(vceqq_f64(q_f64(a), q_f64(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_f64x2(m: u64x2, a: f64x2, b: f64x2) f64x2 {
    return v_f64(vbslq_f64(q_u64(m), q_f64(a), q_f64(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Neon])
fn lanes_to_mask_u8x16(m: u8x16) mask16 {
    let t = vandq_u8(q_u8(m), q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
    let p = vpaddq_u8(t, t);
    let q = vpaddq_u8(p, p);
    let r = vpaddq_u8(q, q);
    return ((unsafe vgetq_lane_u16(vreinterpretq_u16_u8(r), 0)) as u64) as mask16;
}

@arch(aarch64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Neon])
fn any_lanes_u8x16(m: u8x16) bool {
    return vmaxvq_u32(vreinterpretq_u32_u8(q_u8(m))) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Neon])
fn all_lanes_u8x16(m: u8x16) bool {
    return vminvq_u8(q_u8(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Neon])
fn mask_to_lanes_u8x16(m: mask16) u8x16 {
    return v_u8(
        vtstq_u8(
            vcombine_u8(vdup_n_u8((m as u64) as u8), vdup_n_u8((m as u64 >> 8) as u8)),
            q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]),
        ),
    );
}

@arch(aarch64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Neon])
fn lanes_to_mask_u16x8(m: u16x8) mask8 {
    let t = vandq_u16(q_u16(m), q_u16([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddvq_u16(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Neon])
fn any_lanes_u16x8(m: u16x8) bool {
    return vmaxvq_u32(vreinterpretq_u32_u16(q_u16(m))) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Neon])
fn all_lanes_u16x8(m: u16x8) bool {
    return vminvq_u16(q_u16(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Neon])
fn mask_to_lanes_u16x8(m: mask8) u16x8 {
    return v_u16(vtstq_u16(vdupq_n_u16((m as u64) as u16), q_u16([1, 2, 4, 8, 16, 32, 64, 128])));
}

@arch(aarch64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Neon])
fn lanes_to_mask_u32x4(m: u32x4) mask4 {
    let t = vandq_u32(q_u32(m), q_u32([1, 2, 4, 8]));
    return (vaddvq_u32(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Neon])
fn any_lanes_u32x4(m: u32x4) bool {
    return vmaxvq_u32(q_u32(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Neon])
fn all_lanes_u32x4(m: u32x4) bool {
    return vminvq_u32(q_u32(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Neon])
fn mask_to_lanes_u32x4(m: mask4) u32x4 {
    return v_u32(vtstq_u32(vdupq_n_u32((m as u64) as u32), q_u32([1, 2, 4, 8])));
}

@arch(aarch64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Neon])
fn lanes_to_mask_u64x2(m: u64x2) mask2 {
    let t = vandq_u64(q_u64(m), q_u64([1, 2]));
    return vaddvq_u64(t) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Neon])
fn any_lanes_u64x2(m: u64x2) bool {
    return vmaxvq_u32(vreinterpretq_u32_u64(q_u64(m))) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Neon])
fn all_lanes_u64x2(m: u64x2) bool {
    return vminvq_u32(vreinterpretq_u32_u64(q_u64(m))) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Neon])
fn mask_to_lanes_u64x2(m: mask2) u64x2 {
    return v_u64(vtstq_u64(vdupq_n_u64(m as u64), q_u64([1, 2])));
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_i8x16(a: i8x16, b: i8x16) mask16 {
    let x = q_s8(a);
    let y = q_s8(b);
    let bad = vmvnq_u8(
        vceqq_s8(vqaddq_s8(x, y), vreinterpretq_s8_u8(vaddq_u8(vreinterpretq_u8_s8(x), vreinterpretq_u8_s8(y)))),
    );
    let t = vandq_u8(bad, q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
    let p = vpaddq_u8(t, t);
    let q = vpaddq_u8(p, p);
    let r = vpaddq_u8(q, q);
    return ((unsafe vgetq_lane_u16(vreinterpretq_u16_u8(r), 0)) as u64) as mask16;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_i8x16(a: i8x16, b: i8x16) mask16 {
    let x = q_s8(a);
    let y = q_s8(b);
    let bad = vmvnq_u8(
        vceqq_s8(vqsubq_s8(x, y), vreinterpretq_s8_u8(vsubq_u8(vreinterpretq_u8_s8(x), vreinterpretq_u8_s8(y)))),
    );
    let t = vandq_u8(bad, q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
    let p = vpaddq_u8(t, t);
    let q = vpaddq_u8(p, p);
    let r = vpaddq_u8(q, q);
    return ((unsafe vgetq_lane_u16(vreinterpretq_u16_u8(r), 0)) as u64) as mask16;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_i8x16(a: i8x16, b: i8x16) mask16 {
    let x = q_s8(a);
    let y = q_s8(b);
    let lo = vmull_s8(vget_low_s8(x), vget_low_s8(y));
    let hi = vmull_high_s8(x, y);
    let bad = vmvnq_u8(
        vuzp1q_u8(
            vreinterpretq_u8_u16(vceqq_s16(vmovl_s8(vqmovn_s16(lo)), lo)),
            vreinterpretq_u8_u16(vceqq_s16(vmovl_s8(vqmovn_s16(hi)), hi)),
        ),
    );
    let t = vandq_u8(bad, q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
    let p = vpaddq_u8(t, t);
    let q = vpaddq_u8(p, p);
    let r = vpaddq_u8(q, q);
    return ((unsafe vgetq_lane_u16(vreinterpretq_u16_u8(r), 0)) as u64) as mask16;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_u8x16(a: u8x16, b: u8x16) mask16 {
    let x = q_u8(a);
    let y = q_u8(b);
    let bad = vmvnq_u8(vceqq_u8(vqaddq_u8(x, y), vaddq_u8(x, y)));
    let t = vandq_u8(bad, q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
    let p = vpaddq_u8(t, t);
    let q = vpaddq_u8(p, p);
    let r = vpaddq_u8(q, q);
    return ((unsafe vgetq_lane_u16(vreinterpretq_u16_u8(r), 0)) as u64) as mask16;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_u8x16(a: u8x16, b: u8x16) mask16 {
    let x = q_u8(a);
    let y = q_u8(b);
    let bad = vmvnq_u8(vceqq_u8(vqsubq_u8(x, y), vsubq_u8(x, y)));
    let t = vandq_u8(bad, q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
    let p = vpaddq_u8(t, t);
    let q = vpaddq_u8(p, p);
    let r = vpaddq_u8(q, q);
    return ((unsafe vgetq_lane_u16(vreinterpretq_u16_u8(r), 0)) as u64) as mask16;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_u8x16(a: u8x16, b: u8x16) mask16 {
    let x = q_u8(a);
    let y = q_u8(b);
    let lo = vmull_u8(vget_low_u8(x), vget_low_u8(y));
    let hi = vmull_high_u8(x, y);
    let bad = vmvnq_u8(
        vuzp1q_u8(
            vreinterpretq_u8_u16(vceqq_u16(vmovl_u8(vqmovn_u16(lo)), lo)),
            vreinterpretq_u8_u16(vceqq_u16(vmovl_u8(vqmovn_u16(hi)), hi)),
        ),
    );
    let t = vandq_u8(bad, q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]));
    let p = vpaddq_u8(t, t);
    let q = vpaddq_u8(p, p);
    let r = vpaddq_u8(q, q);
    return ((unsafe vgetq_lane_u16(vreinterpretq_u16_u8(r), 0)) as u64) as mask16;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_i16x8(a: i16x8, b: i16x8) mask8 {
    let x = q_s16(a);
    let y = q_s16(b);
    let bad = vreinterpretq_u16_u8(
        vmvnq_u8(
            vreinterpretq_u8_u16(
                vceqq_s16(
                    vqaddq_s16(x, y),
                    vreinterpretq_s16_u16(vaddq_u16(vreinterpretq_u16_s16(x), vreinterpretq_u16_s16(y))),
                ),
            ),
        ),
    );
    let t = vandq_u16(bad, q_u16([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddvq_u16(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_i16x8(a: i16x8, b: i16x8) mask8 {
    let x = q_s16(a);
    let y = q_s16(b);
    let bad = vreinterpretq_u16_u8(
        vmvnq_u8(
            vreinterpretq_u8_u16(
                vceqq_s16(
                    vqsubq_s16(x, y),
                    vreinterpretq_s16_u16(vsubq_u16(vreinterpretq_u16_s16(x), vreinterpretq_u16_s16(y))),
                ),
            ),
        ),
    );
    let t = vandq_u16(bad, q_u16([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddvq_u16(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_i16x8(a: i16x8, b: i16x8) mask8 {
    let x = q_s16(a);
    let y = q_s16(b);
    let lo = vmull_s16(vget_low_s16(x), vget_low_s16(y));
    let hi = vmull_high_s16(x, y);
    let bad = vreinterpretq_u16_u8(
        vmvnq_u8(
            vreinterpretq_u8_u16(
                vuzp1q_u16(
                    vreinterpretq_u16_u32(vceqq_s32(vmovl_s16(vqmovn_s32(lo)), lo)),
                    vreinterpretq_u16_u32(vceqq_s32(vmovl_s16(vqmovn_s32(hi)), hi)),
                ),
            ),
        ),
    );
    let t = vandq_u16(bad, q_u16([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddvq_u16(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_u16x8(a: u16x8, b: u16x8) mask8 {
    let x = q_u16(a);
    let y = q_u16(b);
    let bad = vreinterpretq_u16_u8(vmvnq_u8(vreinterpretq_u8_u16(vceqq_u16(vqaddq_u16(x, y), vaddq_u16(x, y)))));
    let t = vandq_u16(bad, q_u16([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddvq_u16(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_u16x8(a: u16x8, b: u16x8) mask8 {
    let x = q_u16(a);
    let y = q_u16(b);
    let bad = vreinterpretq_u16_u8(vmvnq_u8(vreinterpretq_u8_u16(vceqq_u16(vqsubq_u16(x, y), vsubq_u16(x, y)))));
    let t = vandq_u16(bad, q_u16([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddvq_u16(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_u16x8(a: u16x8, b: u16x8) mask8 {
    let x = q_u16(a);
    let y = q_u16(b);
    let lo = vmull_u16(vget_low_u16(x), vget_low_u16(y));
    let hi = vmull_high_u16(x, y);
    let bad = vreinterpretq_u16_u8(
        vmvnq_u8(
            vreinterpretq_u8_u16(
                vuzp1q_u16(
                    vreinterpretq_u16_u32(vceqq_u32(vmovl_u16(vqmovn_u32(lo)), lo)),
                    vreinterpretq_u16_u32(vceqq_u32(vmovl_u16(vqmovn_u32(hi)), hi)),
                ),
            ),
        ),
    );
    let t = vandq_u16(bad, q_u16([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddvq_u16(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_i32x4(a: i32x4, b: i32x4) mask4 {
    let x = q_s32(a);
    let y = q_s32(b);
    let bad = vreinterpretq_u32_u8(
        vmvnq_u8(
            vreinterpretq_u8_u32(
                vceqq_s32(
                    vqaddq_s32(x, y),
                    vreinterpretq_s32_u32(vaddq_u32(vreinterpretq_u32_s32(x), vreinterpretq_u32_s32(y))),
                ),
            ),
        ),
    );
    let t = vandq_u32(bad, q_u32([1, 2, 4, 8]));
    return (vaddvq_u32(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_i32x4(a: i32x4, b: i32x4) mask4 {
    let x = q_s32(a);
    let y = q_s32(b);
    let bad = vreinterpretq_u32_u8(
        vmvnq_u8(
            vreinterpretq_u8_u32(
                vceqq_s32(
                    vqsubq_s32(x, y),
                    vreinterpretq_s32_u32(vsubq_u32(vreinterpretq_u32_s32(x), vreinterpretq_u32_s32(y))),
                ),
            ),
        ),
    );
    let t = vandq_u32(bad, q_u32([1, 2, 4, 8]));
    return (vaddvq_u32(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_i32x4(a: i32x4, b: i32x4) mask4 {
    let x = q_s32(a);
    let y = q_s32(b);
    let lo = vmull_s32(vget_low_s32(x), vget_low_s32(y));
    let hi = vmull_high_s32(x, y);
    let bad = vreinterpretq_u32_u8(
        vmvnq_u8(
            vreinterpretq_u8_u32(
                vuzp1q_u32(
                    vreinterpretq_u32_u64(vceqq_s64(vmovl_s32(vqmovn_s64(lo)), lo)),
                    vreinterpretq_u32_u64(vceqq_s64(vmovl_s32(vqmovn_s64(hi)), hi)),
                ),
            ),
        ),
    );
    let t = vandq_u32(bad, q_u32([1, 2, 4, 8]));
    return (vaddvq_u32(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_u32x4(a: u32x4, b: u32x4) mask4 {
    let x = q_u32(a);
    let y = q_u32(b);
    let bad = vreinterpretq_u32_u8(vmvnq_u8(vreinterpretq_u8_u32(vceqq_u32(vqaddq_u32(x, y), vaddq_u32(x, y)))));
    let t = vandq_u32(bad, q_u32([1, 2, 4, 8]));
    return (vaddvq_u32(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_u32x4(a: u32x4, b: u32x4) mask4 {
    let x = q_u32(a);
    let y = q_u32(b);
    let bad = vreinterpretq_u32_u8(vmvnq_u8(vreinterpretq_u8_u32(vceqq_u32(vqsubq_u32(x, y), vsubq_u32(x, y)))));
    let t = vandq_u32(bad, q_u32([1, 2, 4, 8]));
    return (vaddvq_u32(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_u32x4(a: u32x4, b: u32x4) mask4 {
    let x = q_u32(a);
    let y = q_u32(b);
    let lo = vmull_u32(vget_low_u32(x), vget_low_u32(y));
    let hi = vmull_high_u32(x, y);
    let bad = vreinterpretq_u32_u8(
        vmvnq_u8(
            vreinterpretq_u8_u32(
                vuzp1q_u32(
                    vreinterpretq_u32_u64(vceqq_u64(vmovl_u32(vqmovn_u64(lo)), lo)),
                    vreinterpretq_u32_u64(vceqq_u64(vmovl_u32(vqmovn_u64(hi)), hi)),
                ),
            ),
        ),
    );
    let t = vandq_u32(bad, q_u32([1, 2, 4, 8]));
    return (vaddvq_u32(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_i64x2(a: i64x2, b: i64x2) mask2 {
    let x = q_s64(a);
    let y = q_s64(b);
    let bad = vreinterpretq_u64_u8(
        vmvnq_u8(
            vreinterpretq_u8_u64(
                vceqq_s64(
                    vqaddq_s64(x, y),
                    vreinterpretq_s64_u64(vaddq_u64(vreinterpretq_u64_s64(x), vreinterpretq_u64_s64(y))),
                ),
            ),
        ),
    );
    let t = vandq_u64(bad, q_u64([1, 2]));
    return vaddvq_u64(t) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_i64x2(a: i64x2, b: i64x2) mask2 {
    let x = q_s64(a);
    let y = q_s64(b);
    let bad = vreinterpretq_u64_u8(
        vmvnq_u8(
            vreinterpretq_u8_u64(
                vceqq_s64(
                    vqsubq_s64(x, y),
                    vreinterpretq_s64_u64(vsubq_u64(vreinterpretq_u64_s64(x), vreinterpretq_u64_s64(y))),
                ),
            ),
        ),
    );
    let t = vandq_u64(bad, q_u64([1, 2]));
    return vaddvq_u64(t) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_u64x2(a: u64x2, b: u64x2) mask2 {
    let x = q_u64(a);
    let y = q_u64(b);
    let bad = vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(vceqq_u64(vqaddq_u64(x, y), vaddq_u64(x, y)))));
    let t = vandq_u64(bad, q_u64([1, 2]));
    return vaddvq_u64(t) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_u64x2(a: u64x2, b: u64x2) mask2 {
    let x = q_u64(a);
    let y = q_u64(b);
    let bad = vreinterpretq_u64_u8(vmvnq_u8(vreinterpretq_u8_u64(vceqq_u64(vqsubq_u64(x, y), vsubq_u64(x, y)))));
    let t = vandq_u64(bad, q_u64([1, 2]));
    return vaddvq_u64(t) as mask2;
}
