// 64-bit AArch64 Neon `@simd_impl` lowerings (`Simd<T, 8/4/2>`).
import std::cpu;
import std::simd;
import arm_neon as *;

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
fn q_s64(x: i64x2) int64x2_t {
    return unsafe vld1q_s64(((&x) as *const i64x2) as *const i64);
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
fn q_u64(x: u64x2) uint64x2_t {
    return unsafe vld1q_u64(((&x) as *const u64x2) as *const u64);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn v_u64(r: uint64x2_t) u64x2 {
    let mut x = unsafe zeroed::<u64x2>();
    unsafe vst1q_u64(((&mut x) as *mut u64x2) as *mut u64, r);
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
@target_feature([cpu::Feature::Neon])
fn d_s8(x: Simd<i8, 8>) int8x8_t {
    return unsafe vld1_s8(((&x) as *const Simd<i8, 8>) as *const i8);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn w_s8(r: int8x8_t) Simd<i8, 8> {
    let mut x = unsafe zeroed::<Simd<i8, 8>>();
    unsafe vst1_s8(((&mut x) as *mut Simd<i8, 8>) as *mut i8, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn d_u8(x: Simd<u8, 8>) uint8x8_t {
    return unsafe vld1_u8(((&x) as *const Simd<u8, 8>) as *const u8);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn w_u8(r: uint8x8_t) Simd<u8, 8> {
    let mut x = unsafe zeroed::<Simd<u8, 8>>();
    unsafe vst1_u8(((&mut x) as *mut Simd<u8, 8>) as *mut u8, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn d_s16(x: Simd<i16, 4>) int16x4_t {
    return unsafe vld1_s16(((&x) as *const Simd<i16, 4>) as *const i16);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn w_s16(r: int16x4_t) Simd<i16, 4> {
    let mut x = unsafe zeroed::<Simd<i16, 4>>();
    unsafe vst1_s16(((&mut x) as *mut Simd<i16, 4>) as *mut i16, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn d_u16(x: Simd<u16, 4>) uint16x4_t {
    return unsafe vld1_u16(((&x) as *const Simd<u16, 4>) as *const u16);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn w_u16(r: uint16x4_t) Simd<u16, 4> {
    let mut x = unsafe zeroed::<Simd<u16, 4>>();
    unsafe vst1_u16(((&mut x) as *mut Simd<u16, 4>) as *mut u16, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn d_s32(x: Simd<i32, 2>) int32x2_t {
    return unsafe vld1_s32(((&x) as *const Simd<i32, 2>) as *const i32);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn w_s32(r: int32x2_t) Simd<i32, 2> {
    let mut x = unsafe zeroed::<Simd<i32, 2>>();
    unsafe vst1_s32(((&mut x) as *mut Simd<i32, 2>) as *mut i32, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn d_u32(x: Simd<u32, 2>) uint32x2_t {
    return unsafe vld1_u32(((&x) as *const Simd<u32, 2>) as *const u32);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn w_u32(r: uint32x2_t) Simd<u32, 2> {
    let mut x = unsafe zeroed::<Simd<u32, 2>>();
    unsafe vst1_u32(((&mut x) as *mut Simd<u32, 2>) as *mut u32, r);
    return x;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn d_f32(x: Simd<f32, 2>) float32x2_t {
    return unsafe vld1_f32(((&x) as *const Simd<f32, 2>) as *const f32);
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
fn w_f32(r: float32x2_t) Simd<f32, 2> {
    let mut x = unsafe zeroed::<Simd<f32, 2>>();
    unsafe vst1_f32(((&mut x) as *mut Simd<f32, 2>) as *mut f32, r);
    return x;
}

@arch(aarch64)
const COMPRESS_1_8_D: [u64; 256] = [
    0x0F0E0D0C0B0A0908,
    0x0F0E0D0C0B0A0900,
    0x0F0E0D0C0B0A0901,
    0x0F0E0D0C0B0A0100,
    0x0F0E0D0C0B0A0902,
    0x0F0E0D0C0B0A0200,
    0x0F0E0D0C0B0A0201,
    0x0F0E0D0C0B020100,
    0x0F0E0D0C0B0A0903,
    0x0F0E0D0C0B0A0300,
    0x0F0E0D0C0B0A0301,
    0x0F0E0D0C0B030100,
    0x0F0E0D0C0B0A0302,
    0x0F0E0D0C0B030200,
    0x0F0E0D0C0B030201,
    0x0F0E0D0C03020100,
    0x0F0E0D0C0B0A0904,
    0x0F0E0D0C0B0A0400,
    0x0F0E0D0C0B0A0401,
    0x0F0E0D0C0B040100,
    0x0F0E0D0C0B0A0402,
    0x0F0E0D0C0B040200,
    0x0F0E0D0C0B040201,
    0x0F0E0D0C04020100,
    0x0F0E0D0C0B0A0403,
    0x0F0E0D0C0B040300,
    0x0F0E0D0C0B040301,
    0x0F0E0D0C04030100,
    0x0F0E0D0C0B040302,
    0x0F0E0D0C04030200,
    0x0F0E0D0C04030201,
    0x0F0E0D0403020100,
    0x0F0E0D0C0B0A0905,
    0x0F0E0D0C0B0A0500,
    0x0F0E0D0C0B0A0501,
    0x0F0E0D0C0B050100,
    0x0F0E0D0C0B0A0502,
    0x0F0E0D0C0B050200,
    0x0F0E0D0C0B050201,
    0x0F0E0D0C05020100,
    0x0F0E0D0C0B0A0503,
    0x0F0E0D0C0B050300,
    0x0F0E0D0C0B050301,
    0x0F0E0D0C05030100,
    0x0F0E0D0C0B050302,
    0x0F0E0D0C05030200,
    0x0F0E0D0C05030201,
    0x0F0E0D0503020100,
    0x0F0E0D0C0B0A0504,
    0x0F0E0D0C0B050400,
    0x0F0E0D0C0B050401,
    0x0F0E0D0C05040100,
    0x0F0E0D0C0B050402,
    0x0F0E0D0C05040200,
    0x0F0E0D0C05040201,
    0x0F0E0D0504020100,
    0x0F0E0D0C0B050403,
    0x0F0E0D0C05040300,
    0x0F0E0D0C05040301,
    0x0F0E0D0504030100,
    0x0F0E0D0C05040302,
    0x0F0E0D0504030200,
    0x0F0E0D0504030201,
    0x0F0E050403020100,
    0x0F0E0D0C0B0A0906,
    0x0F0E0D0C0B0A0600,
    0x0F0E0D0C0B0A0601,
    0x0F0E0D0C0B060100,
    0x0F0E0D0C0B0A0602,
    0x0F0E0D0C0B060200,
    0x0F0E0D0C0B060201,
    0x0F0E0D0C06020100,
    0x0F0E0D0C0B0A0603,
    0x0F0E0D0C0B060300,
    0x0F0E0D0C0B060301,
    0x0F0E0D0C06030100,
    0x0F0E0D0C0B060302,
    0x0F0E0D0C06030200,
    0x0F0E0D0C06030201,
    0x0F0E0D0603020100,
    0x0F0E0D0C0B0A0604,
    0x0F0E0D0C0B060400,
    0x0F0E0D0C0B060401,
    0x0F0E0D0C06040100,
    0x0F0E0D0C0B060402,
    0x0F0E0D0C06040200,
    0x0F0E0D0C06040201,
    0x0F0E0D0604020100,
    0x0F0E0D0C0B060403,
    0x0F0E0D0C06040300,
    0x0F0E0D0C06040301,
    0x0F0E0D0604030100,
    0x0F0E0D0C06040302,
    0x0F0E0D0604030200,
    0x0F0E0D0604030201,
    0x0F0E060403020100,
    0x0F0E0D0C0B0A0605,
    0x0F0E0D0C0B060500,
    0x0F0E0D0C0B060501,
    0x0F0E0D0C06050100,
    0x0F0E0D0C0B060502,
    0x0F0E0D0C06050200,
    0x0F0E0D0C06050201,
    0x0F0E0D0605020100,
    0x0F0E0D0C0B060503,
    0x0F0E0D0C06050300,
    0x0F0E0D0C06050301,
    0x0F0E0D0605030100,
    0x0F0E0D0C06050302,
    0x0F0E0D0605030200,
    0x0F0E0D0605030201,
    0x0F0E060503020100,
    0x0F0E0D0C0B060504,
    0x0F0E0D0C06050400,
    0x0F0E0D0C06050401,
    0x0F0E0D0605040100,
    0x0F0E0D0C06050402,
    0x0F0E0D0605040200,
    0x0F0E0D0605040201,
    0x0F0E060504020100,
    0x0F0E0D0C06050403,
    0x0F0E0D0605040300,
    0x0F0E0D0605040301,
    0x0F0E060504030100,
    0x0F0E0D0605040302,
    0x0F0E060504030200,
    0x0F0E060504030201,
    0x0F06050403020100,
    0x0F0E0D0C0B0A0907,
    0x0F0E0D0C0B0A0700,
    0x0F0E0D0C0B0A0701,
    0x0F0E0D0C0B070100,
    0x0F0E0D0C0B0A0702,
    0x0F0E0D0C0B070200,
    0x0F0E0D0C0B070201,
    0x0F0E0D0C07020100,
    0x0F0E0D0C0B0A0703,
    0x0F0E0D0C0B070300,
    0x0F0E0D0C0B070301,
    0x0F0E0D0C07030100,
    0x0F0E0D0C0B070302,
    0x0F0E0D0C07030200,
    0x0F0E0D0C07030201,
    0x0F0E0D0703020100,
    0x0F0E0D0C0B0A0704,
    0x0F0E0D0C0B070400,
    0x0F0E0D0C0B070401,
    0x0F0E0D0C07040100,
    0x0F0E0D0C0B070402,
    0x0F0E0D0C07040200,
    0x0F0E0D0C07040201,
    0x0F0E0D0704020100,
    0x0F0E0D0C0B070403,
    0x0F0E0D0C07040300,
    0x0F0E0D0C07040301,
    0x0F0E0D0704030100,
    0x0F0E0D0C07040302,
    0x0F0E0D0704030200,
    0x0F0E0D0704030201,
    0x0F0E070403020100,
    0x0F0E0D0C0B0A0705,
    0x0F0E0D0C0B070500,
    0x0F0E0D0C0B070501,
    0x0F0E0D0C07050100,
    0x0F0E0D0C0B070502,
    0x0F0E0D0C07050200,
    0x0F0E0D0C07050201,
    0x0F0E0D0705020100,
    0x0F0E0D0C0B070503,
    0x0F0E0D0C07050300,
    0x0F0E0D0C07050301,
    0x0F0E0D0705030100,
    0x0F0E0D0C07050302,
    0x0F0E0D0705030200,
    0x0F0E0D0705030201,
    0x0F0E070503020100,
    0x0F0E0D0C0B070504,
    0x0F0E0D0C07050400,
    0x0F0E0D0C07050401,
    0x0F0E0D0705040100,
    0x0F0E0D0C07050402,
    0x0F0E0D0705040200,
    0x0F0E0D0705040201,
    0x0F0E070504020100,
    0x0F0E0D0C07050403,
    0x0F0E0D0705040300,
    0x0F0E0D0705040301,
    0x0F0E070504030100,
    0x0F0E0D0705040302,
    0x0F0E070504030200,
    0x0F0E070504030201,
    0x0F07050403020100,
    0x0F0E0D0C0B0A0706,
    0x0F0E0D0C0B070600,
    0x0F0E0D0C0B070601,
    0x0F0E0D0C07060100,
    0x0F0E0D0C0B070602,
    0x0F0E0D0C07060200,
    0x0F0E0D0C07060201,
    0x0F0E0D0706020100,
    0x0F0E0D0C0B070603,
    0x0F0E0D0C07060300,
    0x0F0E0D0C07060301,
    0x0F0E0D0706030100,
    0x0F0E0D0C07060302,
    0x0F0E0D0706030200,
    0x0F0E0D0706030201,
    0x0F0E070603020100,
    0x0F0E0D0C0B070604,
    0x0F0E0D0C07060400,
    0x0F0E0D0C07060401,
    0x0F0E0D0706040100,
    0x0F0E0D0C07060402,
    0x0F0E0D0706040200,
    0x0F0E0D0706040201,
    0x0F0E070604020100,
    0x0F0E0D0C07060403,
    0x0F0E0D0706040300,
    0x0F0E0D0706040301,
    0x0F0E070604030100,
    0x0F0E0D0706040302,
    0x0F0E070604030200,
    0x0F0E070604030201,
    0x0F07060403020100,
    0x0F0E0D0C0B070605,
    0x0F0E0D0C07060500,
    0x0F0E0D0C07060501,
    0x0F0E0D0706050100,
    0x0F0E0D0C07060502,
    0x0F0E0D0706050200,
    0x0F0E0D0706050201,
    0x0F0E070605020100,
    0x0F0E0D0C07060503,
    0x0F0E0D0706050300,
    0x0F0E0D0706050301,
    0x0F0E070605030100,
    0x0F0E0D0706050302,
    0x0F0E070605030200,
    0x0F0E070605030201,
    0x0F07060503020100,
    0x0F0E0D0C07060504,
    0x0F0E0D0706050400,
    0x0F0E0D0706050401,
    0x0F0E070605040100,
    0x0F0E0D0706050402,
    0x0F0E070605040200,
    0x0F0E070605040201,
    0x0F07060504020100,
    0x0F0E0D0706050403,
    0x0F0E070605040300,
    0x0F0E070605040301,
    0x0F07060504030100,
    0x0F0E070605040302,
    0x0F07060504030200,
    0x0F07060504030201,
    0x0706050403020100,
];

@arch(aarch64)
const EXPAND_1_8_D: [u64; 256] = [
    0x0F0E0D0C0B0A0908,
    0x0F0E0D0C0B0A0900,
    0x0F0E0D0C0B0A0008,
    0x0F0E0D0C0B0A0100,
    0x0F0E0D0C0B000908,
    0x0F0E0D0C0B010900,
    0x0F0E0D0C0B010008,
    0x0F0E0D0C0B020100,
    0x0F0E0D0C000A0908,
    0x0F0E0D0C010A0900,
    0x0F0E0D0C010A0008,
    0x0F0E0D0C020A0100,
    0x0F0E0D0C01000908,
    0x0F0E0D0C02010900,
    0x0F0E0D0C02010008,
    0x0F0E0D0C03020100,
    0x0F0E0D000B0A0908,
    0x0F0E0D010B0A0900,
    0x0F0E0D010B0A0008,
    0x0F0E0D020B0A0100,
    0x0F0E0D010B000908,
    0x0F0E0D020B010900,
    0x0F0E0D020B010008,
    0x0F0E0D030B020100,
    0x0F0E0D01000A0908,
    0x0F0E0D02010A0900,
    0x0F0E0D02010A0008,
    0x0F0E0D03020A0100,
    0x0F0E0D0201000908,
    0x0F0E0D0302010900,
    0x0F0E0D0302010008,
    0x0F0E0D0403020100,
    0x0F0E000C0B0A0908,
    0x0F0E010C0B0A0900,
    0x0F0E010C0B0A0008,
    0x0F0E020C0B0A0100,
    0x0F0E010C0B000908,
    0x0F0E020C0B010900,
    0x0F0E020C0B010008,
    0x0F0E030C0B020100,
    0x0F0E010C000A0908,
    0x0F0E020C010A0900,
    0x0F0E020C010A0008,
    0x0F0E030C020A0100,
    0x0F0E020C01000908,
    0x0F0E030C02010900,
    0x0F0E030C02010008,
    0x0F0E040C03020100,
    0x0F0E01000B0A0908,
    0x0F0E02010B0A0900,
    0x0F0E02010B0A0008,
    0x0F0E03020B0A0100,
    0x0F0E02010B000908,
    0x0F0E03020B010900,
    0x0F0E03020B010008,
    0x0F0E04030B020100,
    0x0F0E0201000A0908,
    0x0F0E0302010A0900,
    0x0F0E0302010A0008,
    0x0F0E0403020A0100,
    0x0F0E030201000908,
    0x0F0E040302010900,
    0x0F0E040302010008,
    0x0F0E050403020100,
    0x0F000D0C0B0A0908,
    0x0F010D0C0B0A0900,
    0x0F010D0C0B0A0008,
    0x0F020D0C0B0A0100,
    0x0F010D0C0B000908,
    0x0F020D0C0B010900,
    0x0F020D0C0B010008,
    0x0F030D0C0B020100,
    0x0F010D0C000A0908,
    0x0F020D0C010A0900,
    0x0F020D0C010A0008,
    0x0F030D0C020A0100,
    0x0F020D0C01000908,
    0x0F030D0C02010900,
    0x0F030D0C02010008,
    0x0F040D0C03020100,
    0x0F010D000B0A0908,
    0x0F020D010B0A0900,
    0x0F020D010B0A0008,
    0x0F030D020B0A0100,
    0x0F020D010B000908,
    0x0F030D020B010900,
    0x0F030D020B010008,
    0x0F040D030B020100,
    0x0F020D01000A0908,
    0x0F030D02010A0900,
    0x0F030D02010A0008,
    0x0F040D03020A0100,
    0x0F030D0201000908,
    0x0F040D0302010900,
    0x0F040D0302010008,
    0x0F050D0403020100,
    0x0F01000C0B0A0908,
    0x0F02010C0B0A0900,
    0x0F02010C0B0A0008,
    0x0F03020C0B0A0100,
    0x0F02010C0B000908,
    0x0F03020C0B010900,
    0x0F03020C0B010008,
    0x0F04030C0B020100,
    0x0F02010C000A0908,
    0x0F03020C010A0900,
    0x0F03020C010A0008,
    0x0F04030C020A0100,
    0x0F03020C01000908,
    0x0F04030C02010900,
    0x0F04030C02010008,
    0x0F05040C03020100,
    0x0F0201000B0A0908,
    0x0F0302010B0A0900,
    0x0F0302010B0A0008,
    0x0F0403020B0A0100,
    0x0F0302010B000908,
    0x0F0403020B010900,
    0x0F0403020B010008,
    0x0F0504030B020100,
    0x0F030201000A0908,
    0x0F040302010A0900,
    0x0F040302010A0008,
    0x0F050403020A0100,
    0x0F04030201000908,
    0x0F05040302010900,
    0x0F05040302010008,
    0x0F06050403020100,
    0x000E0D0C0B0A0908,
    0x010E0D0C0B0A0900,
    0x010E0D0C0B0A0008,
    0x020E0D0C0B0A0100,
    0x010E0D0C0B000908,
    0x020E0D0C0B010900,
    0x020E0D0C0B010008,
    0x030E0D0C0B020100,
    0x010E0D0C000A0908,
    0x020E0D0C010A0900,
    0x020E0D0C010A0008,
    0x030E0D0C020A0100,
    0x020E0D0C01000908,
    0x030E0D0C02010900,
    0x030E0D0C02010008,
    0x040E0D0C03020100,
    0x010E0D000B0A0908,
    0x020E0D010B0A0900,
    0x020E0D010B0A0008,
    0x030E0D020B0A0100,
    0x020E0D010B000908,
    0x030E0D020B010900,
    0x030E0D020B010008,
    0x040E0D030B020100,
    0x020E0D01000A0908,
    0x030E0D02010A0900,
    0x030E0D02010A0008,
    0x040E0D03020A0100,
    0x030E0D0201000908,
    0x040E0D0302010900,
    0x040E0D0302010008,
    0x050E0D0403020100,
    0x010E000C0B0A0908,
    0x020E010C0B0A0900,
    0x020E010C0B0A0008,
    0x030E020C0B0A0100,
    0x020E010C0B000908,
    0x030E020C0B010900,
    0x030E020C0B010008,
    0x040E030C0B020100,
    0x020E010C000A0908,
    0x030E020C010A0900,
    0x030E020C010A0008,
    0x040E030C020A0100,
    0x030E020C01000908,
    0x040E030C02010900,
    0x040E030C02010008,
    0x050E040C03020100,
    0x020E01000B0A0908,
    0x030E02010B0A0900,
    0x030E02010B0A0008,
    0x040E03020B0A0100,
    0x030E02010B000908,
    0x040E03020B010900,
    0x040E03020B010008,
    0x050E04030B020100,
    0x030E0201000A0908,
    0x040E0302010A0900,
    0x040E0302010A0008,
    0x050E0403020A0100,
    0x040E030201000908,
    0x050E040302010900,
    0x050E040302010008,
    0x060E050403020100,
    0x01000D0C0B0A0908,
    0x02010D0C0B0A0900,
    0x02010D0C0B0A0008,
    0x03020D0C0B0A0100,
    0x02010D0C0B000908,
    0x03020D0C0B010900,
    0x03020D0C0B010008,
    0x04030D0C0B020100,
    0x02010D0C000A0908,
    0x03020D0C010A0900,
    0x03020D0C010A0008,
    0x04030D0C020A0100,
    0x03020D0C01000908,
    0x04030D0C02010900,
    0x04030D0C02010008,
    0x05040D0C03020100,
    0x02010D000B0A0908,
    0x03020D010B0A0900,
    0x03020D010B0A0008,
    0x04030D020B0A0100,
    0x03020D010B000908,
    0x04030D020B010900,
    0x04030D020B010008,
    0x05040D030B020100,
    0x03020D01000A0908,
    0x04030D02010A0900,
    0x04030D02010A0008,
    0x05040D03020A0100,
    0x04030D0201000908,
    0x05040D0302010900,
    0x05040D0302010008,
    0x06050D0403020100,
    0x0201000C0B0A0908,
    0x0302010C0B0A0900,
    0x0302010C0B0A0008,
    0x0403020C0B0A0100,
    0x0302010C0B000908,
    0x0403020C0B010900,
    0x0403020C0B010008,
    0x0504030C0B020100,
    0x0302010C000A0908,
    0x0403020C010A0900,
    0x0403020C010A0008,
    0x0504030C020A0100,
    0x0403020C01000908,
    0x0504030C02010900,
    0x0504030C02010008,
    0x0605040C03020100,
    0x030201000B0A0908,
    0x040302010B0A0900,
    0x040302010B0A0008,
    0x050403020B0A0100,
    0x040302010B000908,
    0x050403020B010900,
    0x050403020B010008,
    0x060504030B020100,
    0x04030201000A0908,
    0x05040302010A0900,
    0x05040302010A0008,
    0x06050403020A0100,
    0x0504030201000908,
    0x0605040302010900,
    0x0605040302010008,
    0x0706050403020100,
];

@arch(aarch64)
const COMPRESS_2_4_D: [u64; 16] = [
    0x0F0E0D0C0B0A0908,
    0x0F0E0D0C0B0A0100,
    0x0F0E0D0C0B0A0302,
    0x0F0E0D0C03020100,
    0x0F0E0D0C0B0A0504,
    0x0F0E0D0C05040100,
    0x0F0E0D0C05040302,
    0x0F0E050403020100,
    0x0F0E0D0C0B0A0706,
    0x0F0E0D0C07060100,
    0x0F0E0D0C07060302,
    0x0F0E070603020100,
    0x0F0E0D0C07060504,
    0x0F0E070605040100,
    0x0F0E070605040302,
    0x0706050403020100,
];

@arch(aarch64)
const EXPAND_2_4_D: [u64; 16] = [
    0x0F0E0D0C0B0A0908,
    0x0F0E0D0C0B0A0100,
    0x0F0E0D0C01000908,
    0x0F0E0D0C03020100,
    0x0F0E01000B0A0908,
    0x0F0E03020B0A0100,
    0x0F0E030201000908,
    0x0F0E050403020100,
    0x01000D0C0B0A0908,
    0x03020D0C0B0A0100,
    0x03020D0C01000908,
    0x05040D0C03020100,
    0x030201000B0A0908,
    0x050403020B0A0100,
    0x0504030201000908,
    0x0706050403020100,
];

@arch(aarch64)
const COMPRESS_4_2_D: [u64; 4] = [0x0F0E0D0C0B0A0908, 0x0F0E0D0C03020100, 0x0F0E0D0C07060504, 0x0706050403020100];

@arch(aarch64)
const EXPAND_4_2_D: [u64; 4] = [0x0F0E0D0C0B0A0908, 0x0F0E0D0C03020100, 0x030201000B0A0908, 0x0706050403020100];

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vadd_u8(vreinterpret_u8_s8(d_s8(a)), vreinterpret_u8_s8(d_s8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vsub_u8(vreinterpret_u8_s8(d_s8(a)), vreinterpret_u8_s8(d_s8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vmul_u8(vreinterpret_u8_s8(d_s8(a)), vreinterpret_u8_s8(d_s8(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vadd_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vsub_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vmul_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u16(vadd_u16(vreinterpret_u16_s16(d_s16(a)), vreinterpret_u16_s16(d_s16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u16(vsub_u16(vreinterpret_u16_s16(d_s16(a)), vreinterpret_u16_s16(d_s16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u16(vmul_u16(vreinterpret_u16_s16(d_s16(a)), vreinterpret_u16_s16(d_s16(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vadd_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vsub_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vmul_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u32(vadd_u32(vreinterpret_u32_s32(d_s32(a)), vreinterpret_u32_s32(d_s32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u32(vsub_u32(vreinterpret_u32_s32(d_s32(a)), vreinterpret_u32_s32(d_s32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u32(vmul_u32(vreinterpret_u32_s32(d_s32(a)), vreinterpret_u32_s32(d_s32(b)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAdd, [cpu::Feature::Neon])
fn wrapping_add_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vadd_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingSub, [cpu::Feature::Neon])
fn wrapping_sub_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vsub_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingMul, [cpu::Feature::Neon])
fn wrapping_mul_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vmul_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Add, [cpu::Feature::Neon])
fn add_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vadd_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Sub, [cpu::Feature::Neon])
fn sub_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vsub_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Mul, [cpu::Feature::Neon])
fn mul_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vmul_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Div, [cpu::Feature::Neon])
fn div_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vdiv_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_i8x8(a: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vsub_u8(vreinterpret_u8_s8(vdup_n_s8(0)), vreinterpret_u8_s8(d_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vqadd_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vqsub_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vand_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vorr_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(veor_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_i8x8(a: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vmvn_u8(vreinterpret_u8_s8(d_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vmin_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vmax_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vreinterpret_u8_s8(vabd_s8(d_s8(a), d_s8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_i8x8(a: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vclz_s8(d_s8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Neon])
fn wrapping_abs_i8x8(a: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vabs_s8(d_s8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_i8x8(a: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vcnt_u8(vreinterpret_u8_s8(d_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_i8x8(a: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vrbit_u8(vreinterpret_u8_s8(d_s8(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_i8x8(a: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vclz_s8(vreinterpret_s8_u8(vrbit_u8(vreinterpret_u8_s8(d_s8(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_i8x8(a: Simd<i8, 8>, n: i8) Simd<i8, 8> {
    return w_s8(vshl_s8(d_s8(a), vdup_n_s8(n)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_i8x8(a: Simd<i8, 8>, n: i8) Simd<i8, 8> {
    return w_s8(vshl_s8(d_s8(a), vdup_n_s8(-n)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_i8x8(a: Simd<i8, 8>, n: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vshl_s8(d_s8(a), vand_s8(d_s8(n), vdup_n_s8(7))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_i8x8(a: Simd<i8, 8>, n: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vshl_s8(d_s8(a), vneg_s8(vand_s8(d_s8(n), vdup_n_s8(7)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_i8x8(a: Simd<i8, 8>, n: Simd<i8, 8>) Simd<i8, 8> {
    let k = vand_s8(d_s8(n), vdup_n_s8(7));
    let x = vreinterpret_u8_s8(d_s8(a));
    return w_s8(vreinterpret_s8_u8(vorr_u8(vshl_u8(x, k), vshl_u8(x, vneg_s8(vsub_s8(vdup_n_s8(8), k))))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_i8x8(a: Simd<i8, 8>, n: Simd<i8, 8>) Simd<i8, 8> {
    let k = vand_s8(d_s8(n), vdup_n_s8(7));
    let x = vreinterpret_u8_s8(d_s8(a));
    return w_s8(vreinterpret_s8_u8(vorr_u8(vshl_u8(x, vsub_s8(vdup_n_s8(8), k)), vshl_u8(x, vneg_s8(k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_u8x8(a: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vsub_u8(vdup_n_u8(0), d_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vqadd_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vqsub_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vand_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vorr_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(veor_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_u8x8(a: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vmvn_u8(d_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vmin_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vmax_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vabd_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_u8x8(a: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vclz_u8(d_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_u8x8(a: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vcnt_u8(d_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_u8x8(a: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vrbit_u8(d_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_u8x8(a: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vclz_u8(vrbit_u8(d_u8(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_u8x8(a: Simd<u8, 8>, n: u8) Simd<u8, 8> {
    return w_u8(vshl_u8(d_u8(a), vdup_n_s8(n as i8)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_u8x8(a: Simd<u8, 8>, n: u8) Simd<u8, 8> {
    return w_u8(vshl_u8(d_u8(a), vdup_n_s8(-(n as i8))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_u8x8(a: Simd<u8, 8>, n: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vshl_u8(d_u8(a), vand_s8(vreinterpret_s8_u8(d_u8(n)), vdup_n_s8(7))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_u8x8(a: Simd<u8, 8>, n: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vshl_u8(d_u8(a), vneg_s8(vand_s8(vreinterpret_s8_u8(d_u8(n)), vdup_n_s8(7)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_u8x8(a: Simd<u8, 8>, n: Simd<u8, 8>) Simd<u8, 8> {
    let k = vand_s8(vreinterpret_s8_u8(d_u8(n)), vdup_n_s8(7));
    let x = d_u8(a);
    return w_u8(vorr_u8(vshl_u8(x, k), vshl_u8(x, vneg_s8(vsub_s8(vdup_n_s8(8), k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_u8x8(a: Simd<u8, 8>, n: Simd<u8, 8>) Simd<u8, 8> {
    let k = vand_s8(vreinterpret_s8_u8(d_u8(n)), vdup_n_s8(7));
    let x = d_u8(a);
    return w_u8(vorr_u8(vshl_u8(x, vsub_s8(vdup_n_s8(8), k)), vshl_u8(x, vneg_s8(k))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u16(vsub_u16(vreinterpret_u16_s16(vdup_n_s16(0)), vreinterpret_u16_s16(d_s16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vqadd_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vqsub_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vand_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vorr_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(veor_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u8(vmvn_u8(vreinterpret_u8_s16(d_s16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vmin_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vmax_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_s16(vabd_s16(d_s16(a), d_s16(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vclz_s16(d_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Neon])
fn wrapping_abs_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vabs_s16(d_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u16(vpaddl_u8(vcnt_u8(vreinterpret_u8_s16(d_s16(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u8(vrev16_u8(vrbit_u8(vreinterpret_u8_s16(d_s16(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u8(vrev16_u8(vreinterpret_u8_s16(d_s16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_i16x4(a: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vclz_s16(vreinterpret_s16_u8(vrev16_u8(vrbit_u8(vreinterpret_u8_s16(d_s16(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_i16x4(a: Simd<i16, 4>, n: i16) Simd<i16, 4> {
    return w_s16(vshl_s16(d_s16(a), vdup_n_s16(n)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_i16x4(a: Simd<i16, 4>, n: i16) Simd<i16, 4> {
    return w_s16(vshl_s16(d_s16(a), vdup_n_s16(-n)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_i16x4(a: Simd<i16, 4>, n: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vshl_s16(d_s16(a), vand_s16(d_s16(n), vdup_n_s16(15))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_i16x4(a: Simd<i16, 4>, n: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vshl_s16(d_s16(a), vneg_s16(vand_s16(d_s16(n), vdup_n_s16(15)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_i16x4(a: Simd<i16, 4>, n: Simd<i16, 4>) Simd<i16, 4> {
    let k = vand_s16(d_s16(n), vdup_n_s16(15));
    let x = vreinterpret_u16_s16(d_s16(a));
    return w_s16(vreinterpret_s16_u16(vorr_u16(vshl_u16(x, k), vshl_u16(x, vneg_s16(vsub_s16(vdup_n_s16(16), k))))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_i16x4(a: Simd<i16, 4>, n: Simd<i16, 4>) Simd<i16, 4> {
    let k = vand_s16(d_s16(n), vdup_n_s16(15));
    let x = vreinterpret_u16_s16(d_s16(a));
    return w_s16(vreinterpret_s16_u16(vorr_u16(vshl_u16(x, vsub_s16(vdup_n_s16(16), k)), vshl_u16(x, vneg_s16(k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_u16x4(a: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vsub_u16(vdup_n_u16(0), d_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vqadd_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vqsub_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vand_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vorr_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(veor_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_u16x4(a: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_u8(vmvn_u8(vreinterpret_u8_u16(d_u16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vmin_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vmax_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vabd_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_u16x4(a: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vclz_u16(d_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_u16x4(a: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vpaddl_u8(vcnt_u8(vreinterpret_u8_u16(d_u16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_u16x4(a: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_u8(vrev16_u8(vrbit_u8(vreinterpret_u8_u16(d_u16(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_u16x4(a: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_u8(vrev16_u8(vreinterpret_u8_u16(d_u16(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_u16x4(a: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vclz_u16(vreinterpret_u16_u8(vrev16_u8(vrbit_u8(vreinterpret_u8_u16(d_u16(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_u16x4(a: Simd<u16, 4>, n: u16) Simd<u16, 4> {
    return w_u16(vshl_u16(d_u16(a), vdup_n_s16(n as i16)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_u16x4(a: Simd<u16, 4>, n: u16) Simd<u16, 4> {
    return w_u16(vshl_u16(d_u16(a), vdup_n_s16(-(n as i16))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_u16x4(a: Simd<u16, 4>, n: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vshl_u16(d_u16(a), vand_s16(vreinterpret_s16_u16(d_u16(n)), vdup_n_s16(15))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_u16x4(a: Simd<u16, 4>, n: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vshl_u16(d_u16(a), vneg_s16(vand_s16(vreinterpret_s16_u16(d_u16(n)), vdup_n_s16(15)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_u16x4(a: Simd<u16, 4>, n: Simd<u16, 4>) Simd<u16, 4> {
    let k = vand_s16(vreinterpret_s16_u16(d_u16(n)), vdup_n_s16(15));
    let x = d_u16(a);
    return w_u16(vorr_u16(vshl_u16(x, k), vshl_u16(x, vneg_s16(vsub_s16(vdup_n_s16(16), k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_u16x4(a: Simd<u16, 4>, n: Simd<u16, 4>) Simd<u16, 4> {
    let k = vand_s16(vreinterpret_s16_u16(d_u16(n)), vdup_n_s16(15));
    let x = d_u16(a);
    return w_u16(vorr_u16(vshl_u16(x, vsub_s16(vdup_n_s16(16), k)), vshl_u16(x, vneg_s16(k))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u32(vsub_u32(vreinterpret_u32_s32(vdup_n_s32(0)), vreinterpret_u32_s32(d_s32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vqadd_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vqsub_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vand_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vorr_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(veor_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u8(vmvn_u8(vreinterpret_u8_s32(d_s32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vmin_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vmax_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_s32(vabd_s32(d_s32(a), d_s32(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vclz_s32(d_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingAbs, [cpu::Feature::Neon])
fn wrapping_abs_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vabs_s32(d_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u32(vpaddl_u16(vpaddl_u8(vcnt_u8(vreinterpret_u8_s32(d_s32(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u8(vrev32_u8(vrbit_u8(vreinterpret_u8_s32(d_s32(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u8(vrev32_u8(vreinterpret_u8_s32(d_s32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_i32x2(a: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vclz_s32(vreinterpret_s32_u8(vrev32_u8(vrbit_u8(vreinterpret_u8_s32(d_s32(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_i32x2(a: Simd<i32, 2>, n: i32) Simd<i32, 2> {
    return w_s32(vshl_s32(d_s32(a), vdup_n_s32(n)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_i32x2(a: Simd<i32, 2>, n: i32) Simd<i32, 2> {
    return w_s32(vshl_s32(d_s32(a), vdup_n_s32(-n)));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_i32x2(a: Simd<i32, 2>, n: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vshl_s32(d_s32(a), vand_s32(d_s32(n), vdup_n_s32(31))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_i32x2(a: Simd<i32, 2>, n: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vshl_s32(d_s32(a), vneg_s32(vand_s32(d_s32(n), vdup_n_s32(31)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_i32x2(a: Simd<i32, 2>, n: Simd<i32, 2>) Simd<i32, 2> {
    let k = vand_s32(d_s32(n), vdup_n_s32(31));
    let x = vreinterpret_u32_s32(d_s32(a));
    return w_s32(vreinterpret_s32_u32(vorr_u32(vshl_u32(x, k), vshl_u32(x, vneg_s32(vsub_s32(vdup_n_s32(32), k))))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_i32x2(a: Simd<i32, 2>, n: Simd<i32, 2>) Simd<i32, 2> {
    let k = vand_s32(d_s32(n), vdup_n_s32(31));
    let x = vreinterpret_u32_s32(d_s32(a));
    return w_s32(vreinterpret_s32_u32(vorr_u32(vshl_u32(x, vsub_s32(vdup_n_s32(32), k)), vshl_u32(x, vneg_s32(k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingNeg, [cpu::Feature::Neon])
fn wrapping_neg_u32x2(a: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vsub_u32(vdup_n_u32(0), d_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingAdd, [cpu::Feature::Neon])
fn saturating_add_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vqadd_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::SaturatingSub, [cpu::Feature::Neon])
fn saturating_sub_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vqsub_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::And, [cpu::Feature::Neon])
fn and_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vand_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Or, [cpu::Feature::Neon])
fn or_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vorr_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Xor, [cpu::Feature::Neon])
fn xor_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(veor_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Not, [cpu::Feature::Neon])
fn not_u32x2(a: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(d_u32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vmin_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vmax_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::AbsDiff, [cpu::Feature::Neon])
fn abs_diff_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vabd_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LeadingZeros, [cpu::Feature::Neon])
fn leading_zeros_u32x2(a: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vclz_u32(d_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CountOnes, [cpu::Feature::Neon])
fn count_ones_u32x2(a: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vpaddl_u16(vpaddl_u8(vcnt_u8(vreinterpret_u8_u32(d_u32(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ReverseBits, [cpu::Feature::Neon])
fn reverse_bits_u32x2(a: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_u8(vrev32_u8(vrbit_u8(vreinterpret_u8_u32(d_u32(a))))));
}

@arch(aarch64)
@simd_impl(simd::Op::SwapBytes, [cpu::Feature::Neon])
fn swap_bytes_u32x2(a: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_u8(vrev32_u8(vreinterpret_u8_u32(d_u32(a)))));
}

@arch(aarch64)
@simd_impl(simd::Op::TrailingZeros, [cpu::Feature::Neon])
fn trailing_zeros_u32x2(a: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vclz_u32(vreinterpret_u32_u8(vrev32_u8(vrbit_u8(vreinterpret_u8_u32(d_u32(a)))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ShlScalar, [cpu::Feature::Neon])
fn shl_scalar_u32x2(a: Simd<u32, 2>, n: u32) Simd<u32, 2> {
    return w_u32(vshl_u32(d_u32(a), vdup_n_s32(n as i32)));
}

@arch(aarch64)
@simd_impl(simd::Op::ShrScalar, [cpu::Feature::Neon])
fn shr_scalar_u32x2(a: Simd<u32, 2>, n: u32) Simd<u32, 2> {
    return w_u32(vshl_u32(d_u32(a), vdup_n_s32(-(n as i32))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShl, [cpu::Feature::Neon])
fn wrapping_shl_u32x2(a: Simd<u32, 2>, n: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vshl_u32(d_u32(a), vand_s32(vreinterpret_s32_u32(d_u32(n)), vdup_n_s32(31))));
}

@arch(aarch64)
@simd_impl(simd::Op::WrappingShr, [cpu::Feature::Neon])
fn wrapping_shr_u32x2(a: Simd<u32, 2>, n: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vshl_u32(d_u32(a), vneg_s32(vand_s32(vreinterpret_s32_u32(d_u32(n)), vdup_n_s32(31)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateLeft, [cpu::Feature::Neon])
fn rotate_left_u32x2(a: Simd<u32, 2>, n: Simd<u32, 2>) Simd<u32, 2> {
    let k = vand_s32(vreinterpret_s32_u32(d_u32(n)), vdup_n_s32(31));
    let x = d_u32(a);
    return w_u32(vorr_u32(vshl_u32(x, k), vshl_u32(x, vneg_s32(vsub_s32(vdup_n_s32(32), k)))));
}

@arch(aarch64)
@simd_impl(simd::Op::RotateRight, [cpu::Feature::Neon])
fn rotate_right_u32x2(a: Simd<u32, 2>, n: Simd<u32, 2>) Simd<u32, 2> {
    let k = vand_s32(vreinterpret_s32_u32(d_u32(n)), vdup_n_s32(31));
    let x = d_u32(a);
    return w_u32(vorr_u32(vshl_u32(x, vsub_s32(vdup_n_s32(32), k)), vshl_u32(x, vneg_s32(k))));
}

@arch(aarch64)
@simd_impl(simd::Op::Neg, [cpu::Feature::Neon])
fn neg_f32x2(a: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vneg_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Abs, [cpu::Feature::Neon])
fn abs_f32x2(a: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vabs_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Sqrt, [cpu::Feature::Neon])
fn sqrt_f32x2(a: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vsqrt_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Ceil, [cpu::Feature::Neon])
fn ceil_f32x2(a: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vrndp_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Floor, [cpu::Feature::Neon])
fn floor_f32x2(a: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vrndm_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Trunc, [cpu::Feature::Neon])
fn trunc_f32x2(a: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vrnd_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::RoundEven, [cpu::Feature::Neon])
fn round_even_f32x2(a: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vrndn_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Fma, [cpu::Feature::Neon])
fn fma_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>, c: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vfma_f32(d_f32(c), d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Minimum, [cpu::Feature::Neon])
fn minimum_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vmin_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Maximum, [cpu::Feature::Neon])
fn maximum_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vmax_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::Min, [cpu::Feature::Neon])
fn min_num_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    let x = d_f32(a);
    let y = d_f32(b);
    let qx = vmax_f32(x, x);
    return w_f32(vbsl_f32(vceq_f32(y, y), vminnm_f32(qx, y), qx));
}

@arch(aarch64)
@simd_impl(simd::Op::Max, [cpu::Feature::Neon])
fn max_num_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    let x = d_f32(a);
    let y = d_f32(b);
    let qx = vmax_f32(x, x);
    return w_f32(vbsl_f32(vceq_f32(y, y), vmaxnm_f32(qx, y), qx));
}

@arch(aarch64)
@simd_impl(simd::Op::Copysign, [cpu::Feature::Neon])
fn copysign_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vbsl_f32(vreinterpret_u32_f32(vdup_n_f32(-0.0)), d_f32(b), d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vceq_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vclt_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vcle_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vcgt_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vcge_s8(d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vmvn_u8(vceq_s8(d_s8(a), d_s8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_i8x8(m: Simd<u8, 8>, a: Simd<i8, 8>, b: Simd<i8, 8>) Simd<i8, 8> {
    return w_s8(vbsl_s8(d_u8(m), d_s8(a), d_s8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vceq_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vclt_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vcle_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vcgt_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vcge_u8(d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vmvn_u8(vceq_u8(d_u8(a), d_u8(b))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_u8x8(m: Simd<u8, 8>, a: Simd<u8, 8>, b: Simd<u8, 8>) Simd<u8, 8> {
    return w_u8(vbsl_u8(d_u8(m), d_u8(a), d_u8(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vceq_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vclt_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vcle_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vcgt_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vcge_s16(d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_u8(vmvn_u8(vreinterpret_u8_u16(vceq_s16(d_s16(a), d_s16(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_i16x4(m: Simd<u16, 4>, a: Simd<i16, 4>, b: Simd<i16, 4>) Simd<i16, 4> {
    return w_s16(vbsl_s16(d_u16(m), d_s16(a), d_s16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vceq_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vclt_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vcle_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vcgt_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vcge_u16(d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_u8(vmvn_u8(vreinterpret_u8_u16(vceq_u16(d_u16(a), d_u16(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_u16x4(m: Simd<u16, 4>, a: Simd<u16, 4>, b: Simd<u16, 4>) Simd<u16, 4> {
    return w_u16(vbsl_u16(d_u16(m), d_u16(a), d_u16(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vceq_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vclt_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vcle_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vcgt_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vcge_s32(d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(vceq_s32(d_s32(a), d_s32(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_i32x2(m: Simd<u32, 2>, a: Simd<i32, 2>, b: Simd<i32, 2>) Simd<i32, 2> {
    return w_s32(vbsl_s32(d_u32(m), d_s32(a), d_s32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vceq_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vclt_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vcle_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vcgt_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vcge_u32(d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(vceq_u32(d_u32(a), d_u32(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_u32x2(m: Simd<u32, 2>, a: Simd<u32, 2>, b: Simd<u32, 2>) Simd<u32, 2> {
    return w_u32(vbsl_u32(d_u32(m), d_u32(a), d_u32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpEqLanes, [cpu::Feature::Neon])
fn cmp_eq_lanes_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<u32, 2> {
    return w_u32(vceq_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLtLanes, [cpu::Feature::Neon])
fn cmp_lt_lanes_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<u32, 2> {
    return w_u32(vclt_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpLeLanes, [cpu::Feature::Neon])
fn cmp_le_lanes_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<u32, 2> {
    return w_u32(vcle_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGtLanes, [cpu::Feature::Neon])
fn cmp_gt_lanes_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<u32, 2> {
    return w_u32(vcgt_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpGeLanes, [cpu::Feature::Neon])
fn cmp_ge_lanes_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<u32, 2> {
    return w_u32(vcge_f32(d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::CmpNeLanes, [cpu::Feature::Neon])
fn cmp_ne_lanes_f32x2(a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(vceq_f32(d_f32(a), d_f32(b))))));
}

@arch(aarch64)
@simd_impl(simd::Op::ChooseLanes, [cpu::Feature::Neon])
fn choose_lanes_f32x2(m: Simd<u32, 2>, a: Simd<f32, 2>, b: Simd<f32, 2>) Simd<f32, 2> {
    return w_f32(vbsl_f32(d_u32(m), d_f32(a), d_f32(b)));
}

@arch(aarch64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Neon])
fn lanes_to_mask_u8x8(m: Simd<u8, 8>) mask8 {
    let t = vand_u8(d_u8(m), d_u8([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddv_u8(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Neon])
fn any_lanes_u8x8(m: Simd<u8, 8>) bool {
    return vmaxv_u32(vreinterpret_u32_u8(d_u8(m))) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Neon])
fn all_lanes_u8x8(m: Simd<u8, 8>) bool {
    return vminv_u8(d_u8(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Neon])
fn mask_to_lanes_u8x8(m: mask8) Simd<u8, 8> {
    return w_u8(vtst_u8(vdup_n_u8((m as u64) as u8), d_u8([1, 2, 4, 8, 16, 32, 64, 128])));
}

@arch(aarch64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Neon])
fn lanes_to_mask_u16x4(m: Simd<u16, 4>) mask4 {
    let t = vand_u16(d_u16(m), d_u16([1, 2, 4, 8]));
    return (vaddv_u16(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Neon])
fn any_lanes_u16x4(m: Simd<u16, 4>) bool {
    return vmaxv_u32(vreinterpret_u32_u16(d_u16(m))) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Neon])
fn all_lanes_u16x4(m: Simd<u16, 4>) bool {
    return vminv_u16(d_u16(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Neon])
fn mask_to_lanes_u16x4(m: mask4) Simd<u16, 4> {
    return w_u16(vtst_u16(vdup_n_u16((m as u64) as u16), d_u16([1, 2, 4, 8])));
}

@arch(aarch64)
@simd_impl(simd::Op::LanesToMask, [cpu::Feature::Neon])
fn lanes_to_mask_u32x2(m: Simd<u32, 2>) mask2 {
    let t = vand_u32(d_u32(m), d_u32([1, 2]));
    return (vaddv_u32(t) as u64) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::AnyLanes, [cpu::Feature::Neon])
fn any_lanes_u32x2(m: Simd<u32, 2>) bool {
    return vmaxv_u32(d_u32(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::AllLanes, [cpu::Feature::Neon])
fn all_lanes_u32x2(m: Simd<u32, 2>) bool {
    return vminv_u32(d_u32(m)) != 0;
}

@arch(aarch64)
@simd_impl(simd::Op::MaskToLanes, [cpu::Feature::Neon])
fn mask_to_lanes_u32x2(m: mask2) Simd<u32, 2> {
    return w_u32(vtst_u32(vdup_n_u32((m as u64) as u32), d_u32([1, 2])));
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) mask8 {
    let x = d_s8(a);
    let y = d_s8(b);
    let bad = vmvn_u8(
        vceq_s8(vqadd_s8(x, y), vreinterpret_s8_u8(vadd_u8(vreinterpret_u8_s8(x), vreinterpret_u8_s8(y)))),
    );
    let t = vand_u8(bad, d_u8([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddv_u8(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) mask8 {
    let x = d_s8(a);
    let y = d_s8(b);
    let bad = vmvn_u8(
        vceq_s8(vqsub_s8(x, y), vreinterpret_s8_u8(vsub_u8(vreinterpret_u8_s8(x), vreinterpret_u8_s8(y)))),
    );
    let t = vand_u8(bad, d_u8([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddv_u8(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_i8x8(a: Simd<i8, 8>, b: Simd<i8, 8>) mask8 {
    let x = d_s8(a);
    let y = d_s8(b);
    let p = vmull_s8(x, y);
    let bad = vmvn_u8(vmovn_u16(vceqq_s16(vmovl_s8(vqmovn_s16(p)), p)));
    let t = vand_u8(bad, d_u8([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddv_u8(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) mask8 {
    let x = d_u8(a);
    let y = d_u8(b);
    let bad = vmvn_u8(vceq_u8(vqadd_u8(x, y), vadd_u8(x, y)));
    let t = vand_u8(bad, d_u8([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddv_u8(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) mask8 {
    let x = d_u8(a);
    let y = d_u8(b);
    let bad = vmvn_u8(vceq_u8(vqsub_u8(x, y), vsub_u8(x, y)));
    let t = vand_u8(bad, d_u8([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddv_u8(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_u8x8(a: Simd<u8, 8>, b: Simd<u8, 8>) mask8 {
    let x = d_u8(a);
    let y = d_u8(b);
    let p = vmull_u8(x, y);
    let bad = vmvn_u8(vmovn_u16(vceqq_u16(vmovl_u8(vqmovn_u16(p)), p)));
    let t = vand_u8(bad, d_u8([1, 2, 4, 8, 16, 32, 64, 128]));
    return (vaddv_u8(t) as u64) as mask8;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) mask4 {
    let x = d_s16(a);
    let y = d_s16(b);
    let bad = vreinterpret_u16_u8(
        vmvn_u8(
            vreinterpret_u8_u16(
                vceq_s16(
                    vqadd_s16(x, y),
                    vreinterpret_s16_u16(vadd_u16(vreinterpret_u16_s16(x), vreinterpret_u16_s16(y))),
                ),
            ),
        ),
    );
    let t = vand_u16(bad, d_u16([1, 2, 4, 8]));
    return (vaddv_u16(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) mask4 {
    let x = d_s16(a);
    let y = d_s16(b);
    let bad = vreinterpret_u16_u8(
        vmvn_u8(
            vreinterpret_u8_u16(
                vceq_s16(
                    vqsub_s16(x, y),
                    vreinterpret_s16_u16(vsub_u16(vreinterpret_u16_s16(x), vreinterpret_u16_s16(y))),
                ),
            ),
        ),
    );
    let t = vand_u16(bad, d_u16([1, 2, 4, 8]));
    return (vaddv_u16(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_i16x4(a: Simd<i16, 4>, b: Simd<i16, 4>) mask4 {
    let x = d_s16(a);
    let y = d_s16(b);
    let p = vmull_s16(x, y);
    let bad = vreinterpret_u16_u8(vmvn_u8(vreinterpret_u8_u16(vmovn_u32(vceqq_s32(vmovl_s16(vqmovn_s32(p)), p)))));
    let t = vand_u16(bad, d_u16([1, 2, 4, 8]));
    return (vaddv_u16(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) mask4 {
    let x = d_u16(a);
    let y = d_u16(b);
    let bad = vreinterpret_u16_u8(vmvn_u8(vreinterpret_u8_u16(vceq_u16(vqadd_u16(x, y), vadd_u16(x, y)))));
    let t = vand_u16(bad, d_u16([1, 2, 4, 8]));
    return (vaddv_u16(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) mask4 {
    let x = d_u16(a);
    let y = d_u16(b);
    let bad = vreinterpret_u16_u8(vmvn_u8(vreinterpret_u8_u16(vceq_u16(vqsub_u16(x, y), vsub_u16(x, y)))));
    let t = vand_u16(bad, d_u16([1, 2, 4, 8]));
    return (vaddv_u16(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_u16x4(a: Simd<u16, 4>, b: Simd<u16, 4>) mask4 {
    let x = d_u16(a);
    let y = d_u16(b);
    let p = vmull_u16(x, y);
    let bad = vreinterpret_u16_u8(vmvn_u8(vreinterpret_u8_u16(vmovn_u32(vceqq_u32(vmovl_u16(vqmovn_u32(p)), p)))));
    let t = vand_u16(bad, d_u16([1, 2, 4, 8]));
    return (vaddv_u16(t) as u64) as mask4;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) mask2 {
    let x = d_s32(a);
    let y = d_s32(b);
    let bad = vreinterpret_u32_u8(
        vmvn_u8(
            vreinterpret_u8_u32(
                vceq_s32(
                    vqadd_s32(x, y),
                    vreinterpret_s32_u32(vadd_u32(vreinterpret_u32_s32(x), vreinterpret_u32_s32(y))),
                ),
            ),
        ),
    );
    let t = vand_u32(bad, d_u32([1, 2]));
    return (vaddv_u32(t) as u64) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) mask2 {
    let x = d_s32(a);
    let y = d_s32(b);
    let bad = vreinterpret_u32_u8(
        vmvn_u8(
            vreinterpret_u8_u32(
                vceq_s32(
                    vqsub_s32(x, y),
                    vreinterpret_s32_u32(vsub_u32(vreinterpret_u32_s32(x), vreinterpret_u32_s32(y))),
                ),
            ),
        ),
    );
    let t = vand_u32(bad, d_u32([1, 2]));
    return (vaddv_u32(t) as u64) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_i32x2(a: Simd<i32, 2>, b: Simd<i32, 2>) mask2 {
    let x = d_s32(a);
    let y = d_s32(b);
    let p = vmull_s32(x, y);
    let bad = vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(vmovn_u64(vceqq_s64(vmovl_s32(vqmovn_s64(p)), p)))));
    let t = vand_u32(bad, d_u32([1, 2]));
    return (vaddv_u32(t) as u64) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowAdd, [cpu::Feature::Neon])
fn overflow_add_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) mask2 {
    let x = d_u32(a);
    let y = d_u32(b);
    let bad = vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(vceq_u32(vqadd_u32(x, y), vadd_u32(x, y)))));
    let t = vand_u32(bad, d_u32([1, 2]));
    return (vaddv_u32(t) as u64) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowSub, [cpu::Feature::Neon])
fn overflow_sub_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) mask2 {
    let x = d_u32(a);
    let y = d_u32(b);
    let bad = vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(vceq_u32(vqsub_u32(x, y), vsub_u32(x, y)))));
    let t = vand_u32(bad, d_u32([1, 2]));
    return (vaddv_u32(t) as u64) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::OverflowMul, [cpu::Feature::Neon])
fn overflow_mul_u32x2(a: Simd<u32, 2>, b: Simd<u32, 2>) mask2 {
    let x = d_u32(a);
    let y = d_u32(b);
    let p = vmull_u32(x, y);
    let bad = vreinterpret_u32_u8(vmvn_u8(vreinterpret_u8_u32(vmovn_u64(vceqq_u64(vmovl_u32(vqmovn_u64(p)), p)))));
    let t = vand_u32(bad, d_u32([1, 2]));
    return (vaddv_u32(t) as u64) as mask2;
}

@arch(aarch64)
@simd_impl(simd::Op::Load, [cpu::Feature::Neon])
fn load_i8x8(p: *const i8) Simd<i8, 8> {
    return w_s8(unsafe vld1_s8(p));
}

@arch(aarch64)
@simd_impl(simd::Op::Store, [cpu::Feature::Neon])
fn store_i8x8(p: *mut i8, v: Simd<i8, 8>) {
    unsafe vst1_s8(p, d_s8(v));
}

@arch(aarch64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Neon])
fn load_masked_i8x8(p: *const i8, m: mask8, fb: Simd<i8, 8>) Simd<i8, 8> {
    let bits = m as u64;
    if bits == 255 {
        return w_s8(unsafe vld1_s8(p));
    }
    let mut r = d_s8(fb);
    if (bits >> 0 & 1) != 0 {
        r = unsafe vld1_lane_s8(p, r, 0);
    }
    if (bits >> 1 & 1) != 0 {
        r = unsafe vld1_lane_s8(p + 1, r, 1);
    }
    if (bits >> 2 & 1) != 0 {
        r = unsafe vld1_lane_s8(p + 2, r, 2);
    }
    if (bits >> 3 & 1) != 0 {
        r = unsafe vld1_lane_s8(p + 3, r, 3);
    }
    if (bits >> 4 & 1) != 0 {
        r = unsafe vld1_lane_s8(p + 4, r, 4);
    }
    if (bits >> 5 & 1) != 0 {
        r = unsafe vld1_lane_s8(p + 5, r, 5);
    }
    if (bits >> 6 & 1) != 0 {
        r = unsafe vld1_lane_s8(p + 6, r, 6);
    }
    if (bits >> 7 & 1) != 0 {
        r = unsafe vld1_lane_s8(p + 7, r, 7);
    }
    return w_s8(r);
}

@arch(aarch64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Neon])
fn store_masked_i8x8(p: *mut i8, m: mask8, v: Simd<i8, 8>) {
    let bits = m as u64;
    if bits == 255 {
        unsafe vst1_s8(p, d_s8(v));
        return;
    }
    let x = d_s8(v);
    if (bits >> 0 & 1) != 0 {
        unsafe vst1_lane_s8(p, x, 0);
    }
    if (bits >> 1 & 1) != 0 {
        unsafe vst1_lane_s8(p + 1, x, 1);
    }
    if (bits >> 2 & 1) != 0 {
        unsafe vst1_lane_s8(p + 2, x, 2);
    }
    if (bits >> 3 & 1) != 0 {
        unsafe vst1_lane_s8(p + 3, x, 3);
    }
    if (bits >> 4 & 1) != 0 {
        unsafe vst1_lane_s8(p + 4, x, 4);
    }
    if (bits >> 5 & 1) != 0 {
        unsafe vst1_lane_s8(p + 5, x, 5);
    }
    if (bits >> 6 & 1) != 0 {
        unsafe vst1_lane_s8(p + 6, x, 6);
    }
    if (bits >> 7 & 1) != 0 {
        unsafe vst1_lane_s8(p + 7, x, 7);
    }
}

@arch(aarch64)
@simd_impl(simd::Op::Load, [cpu::Feature::Neon])
fn load_u8x8(p: *const u8) Simd<u8, 8> {
    return w_u8(unsafe vld1_u8(p));
}

@arch(aarch64)
@simd_impl(simd::Op::Store, [cpu::Feature::Neon])
fn store_u8x8(p: *mut u8, v: Simd<u8, 8>) {
    unsafe vst1_u8(p, d_u8(v));
}

@arch(aarch64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Neon])
fn load_masked_u8x8(p: *const u8, m: mask8, fb: Simd<u8, 8>) Simd<u8, 8> {
    let bits = m as u64;
    if bits == 255 {
        return w_u8(unsafe vld1_u8(p));
    }
    let mut r = d_u8(fb);
    if (bits >> 0 & 1) != 0 {
        r = unsafe vld1_lane_u8(p, r, 0);
    }
    if (bits >> 1 & 1) != 0 {
        r = unsafe vld1_lane_u8(p + 1, r, 1);
    }
    if (bits >> 2 & 1) != 0 {
        r = unsafe vld1_lane_u8(p + 2, r, 2);
    }
    if (bits >> 3 & 1) != 0 {
        r = unsafe vld1_lane_u8(p + 3, r, 3);
    }
    if (bits >> 4 & 1) != 0 {
        r = unsafe vld1_lane_u8(p + 4, r, 4);
    }
    if (bits >> 5 & 1) != 0 {
        r = unsafe vld1_lane_u8(p + 5, r, 5);
    }
    if (bits >> 6 & 1) != 0 {
        r = unsafe vld1_lane_u8(p + 6, r, 6);
    }
    if (bits >> 7 & 1) != 0 {
        r = unsafe vld1_lane_u8(p + 7, r, 7);
    }
    return w_u8(r);
}

@arch(aarch64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Neon])
fn store_masked_u8x8(p: *mut u8, m: mask8, v: Simd<u8, 8>) {
    let bits = m as u64;
    if bits == 255 {
        unsafe vst1_u8(p, d_u8(v));
        return;
    }
    let x = d_u8(v);
    if (bits >> 0 & 1) != 0 {
        unsafe vst1_lane_u8(p, x, 0);
    }
    if (bits >> 1 & 1) != 0 {
        unsafe vst1_lane_u8(p + 1, x, 1);
    }
    if (bits >> 2 & 1) != 0 {
        unsafe vst1_lane_u8(p + 2, x, 2);
    }
    if (bits >> 3 & 1) != 0 {
        unsafe vst1_lane_u8(p + 3, x, 3);
    }
    if (bits >> 4 & 1) != 0 {
        unsafe vst1_lane_u8(p + 4, x, 4);
    }
    if (bits >> 5 & 1) != 0 {
        unsafe vst1_lane_u8(p + 5, x, 5);
    }
    if (bits >> 6 & 1) != 0 {
        unsafe vst1_lane_u8(p + 6, x, 6);
    }
    if (bits >> 7 & 1) != 0 {
        unsafe vst1_lane_u8(p + 7, x, 7);
    }
}

@arch(aarch64)
@simd_impl(simd::Op::Load, [cpu::Feature::Neon])
fn load_i16x4(p: *const i16) Simd<i16, 4> {
    return w_s16(unsafe vld1_s16(p));
}

@arch(aarch64)
@simd_impl(simd::Op::Store, [cpu::Feature::Neon])
fn store_i16x4(p: *mut i16, v: Simd<i16, 4>) {
    unsafe vst1_s16(p, d_s16(v));
}

@arch(aarch64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Neon])
fn load_masked_i16x4(p: *const i16, m: mask4, fb: Simd<i16, 4>) Simd<i16, 4> {
    let bits = m as u64;
    if bits == 15 {
        return w_s16(unsafe vld1_s16(p));
    }
    let mut r = d_s16(fb);
    if (bits >> 0 & 1) != 0 {
        r = unsafe vld1_lane_s16(p, r, 0);
    }
    if (bits >> 1 & 1) != 0 {
        r = unsafe vld1_lane_s16(p + 1, r, 1);
    }
    if (bits >> 2 & 1) != 0 {
        r = unsafe vld1_lane_s16(p + 2, r, 2);
    }
    if (bits >> 3 & 1) != 0 {
        r = unsafe vld1_lane_s16(p + 3, r, 3);
    }
    return w_s16(r);
}

@arch(aarch64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Neon])
fn store_masked_i16x4(p: *mut i16, m: mask4, v: Simd<i16, 4>) {
    let bits = m as u64;
    if bits == 15 {
        unsafe vst1_s16(p, d_s16(v));
        return;
    }
    let x = d_s16(v);
    if (bits >> 0 & 1) != 0 {
        unsafe vst1_lane_s16(p, x, 0);
    }
    if (bits >> 1 & 1) != 0 {
        unsafe vst1_lane_s16(p + 1, x, 1);
    }
    if (bits >> 2 & 1) != 0 {
        unsafe vst1_lane_s16(p + 2, x, 2);
    }
    if (bits >> 3 & 1) != 0 {
        unsafe vst1_lane_s16(p + 3, x, 3);
    }
}

@arch(aarch64)
@simd_impl(simd::Op::Load, [cpu::Feature::Neon])
fn load_u16x4(p: *const u16) Simd<u16, 4> {
    return w_u16(unsafe vld1_u16(p));
}

@arch(aarch64)
@simd_impl(simd::Op::Store, [cpu::Feature::Neon])
fn store_u16x4(p: *mut u16, v: Simd<u16, 4>) {
    unsafe vst1_u16(p, d_u16(v));
}

@arch(aarch64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Neon])
fn load_masked_u16x4(p: *const u16, m: mask4, fb: Simd<u16, 4>) Simd<u16, 4> {
    let bits = m as u64;
    if bits == 15 {
        return w_u16(unsafe vld1_u16(p));
    }
    let mut r = d_u16(fb);
    if (bits >> 0 & 1) != 0 {
        r = unsafe vld1_lane_u16(p, r, 0);
    }
    if (bits >> 1 & 1) != 0 {
        r = unsafe vld1_lane_u16(p + 1, r, 1);
    }
    if (bits >> 2 & 1) != 0 {
        r = unsafe vld1_lane_u16(p + 2, r, 2);
    }
    if (bits >> 3 & 1) != 0 {
        r = unsafe vld1_lane_u16(p + 3, r, 3);
    }
    return w_u16(r);
}

@arch(aarch64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Neon])
fn store_masked_u16x4(p: *mut u16, m: mask4, v: Simd<u16, 4>) {
    let bits = m as u64;
    if bits == 15 {
        unsafe vst1_u16(p, d_u16(v));
        return;
    }
    let x = d_u16(v);
    if (bits >> 0 & 1) != 0 {
        unsafe vst1_lane_u16(p, x, 0);
    }
    if (bits >> 1 & 1) != 0 {
        unsafe vst1_lane_u16(p + 1, x, 1);
    }
    if (bits >> 2 & 1) != 0 {
        unsafe vst1_lane_u16(p + 2, x, 2);
    }
    if (bits >> 3 & 1) != 0 {
        unsafe vst1_lane_u16(p + 3, x, 3);
    }
}

@arch(aarch64)
@simd_impl(simd::Op::Load, [cpu::Feature::Neon])
fn load_i32x2(p: *const i32) Simd<i32, 2> {
    return w_s32(unsafe vld1_s32(p));
}

@arch(aarch64)
@simd_impl(simd::Op::Store, [cpu::Feature::Neon])
fn store_i32x2(p: *mut i32, v: Simd<i32, 2>) {
    unsafe vst1_s32(p, d_s32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Neon])
fn load_masked_i32x2(p: *const i32, m: mask2, fb: Simd<i32, 2>) Simd<i32, 2> {
    let bits = m as u64;
    if bits == 3 {
        return w_s32(unsafe vld1_s32(p));
    }
    let mut r = d_s32(fb);
    if (bits >> 0 & 1) != 0 {
        r = unsafe vld1_lane_s32(p, r, 0);
    }
    if (bits >> 1 & 1) != 0 {
        r = unsafe vld1_lane_s32(p + 1, r, 1);
    }
    return w_s32(r);
}

@arch(aarch64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Neon])
fn store_masked_i32x2(p: *mut i32, m: mask2, v: Simd<i32, 2>) {
    let bits = m as u64;
    if bits == 3 {
        unsafe vst1_s32(p, d_s32(v));
        return;
    }
    let x = d_s32(v);
    if (bits >> 0 & 1) != 0 {
        unsafe vst1_lane_s32(p, x, 0);
    }
    if (bits >> 1 & 1) != 0 {
        unsafe vst1_lane_s32(p + 1, x, 1);
    }
}

@arch(aarch64)
@simd_impl(simd::Op::Load, [cpu::Feature::Neon])
fn load_u32x2(p: *const u32) Simd<u32, 2> {
    return w_u32(unsafe vld1_u32(p));
}

@arch(aarch64)
@simd_impl(simd::Op::Store, [cpu::Feature::Neon])
fn store_u32x2(p: *mut u32, v: Simd<u32, 2>) {
    unsafe vst1_u32(p, d_u32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Neon])
fn load_masked_u32x2(p: *const u32, m: mask2, fb: Simd<u32, 2>) Simd<u32, 2> {
    let bits = m as u64;
    if bits == 3 {
        return w_u32(unsafe vld1_u32(p));
    }
    let mut r = d_u32(fb);
    if (bits >> 0 & 1) != 0 {
        r = unsafe vld1_lane_u32(p, r, 0);
    }
    if (bits >> 1 & 1) != 0 {
        r = unsafe vld1_lane_u32(p + 1, r, 1);
    }
    return w_u32(r);
}

@arch(aarch64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Neon])
fn store_masked_u32x2(p: *mut u32, m: mask2, v: Simd<u32, 2>) {
    let bits = m as u64;
    if bits == 3 {
        unsafe vst1_u32(p, d_u32(v));
        return;
    }
    let x = d_u32(v);
    if (bits >> 0 & 1) != 0 {
        unsafe vst1_lane_u32(p, x, 0);
    }
    if (bits >> 1 & 1) != 0 {
        unsafe vst1_lane_u32(p + 1, x, 1);
    }
}

@arch(aarch64)
@simd_impl(simd::Op::Load, [cpu::Feature::Neon])
fn load_f32x2(p: *const f32) Simd<f32, 2> {
    return w_f32(unsafe vld1_f32(p));
}

@arch(aarch64)
@simd_impl(simd::Op::Store, [cpu::Feature::Neon])
fn store_f32x2(p: *mut f32, v: Simd<f32, 2>) {
    unsafe vst1_f32(p, d_f32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::LoadMasked, [cpu::Feature::Neon])
fn load_masked_f32x2(p: *const f32, m: mask2, fb: Simd<f32, 2>) Simd<f32, 2> {
    let bits = m as u64;
    if bits == 3 {
        return w_f32(unsafe vld1_f32(p));
    }
    let mut r = d_f32(fb);
    if (bits >> 0 & 1) != 0 {
        r = unsafe vld1_lane_f32(p, r, 0);
    }
    if (bits >> 1 & 1) != 0 {
        r = unsafe vld1_lane_f32(p + 1, r, 1);
    }
    return w_f32(r);
}

@arch(aarch64)
@simd_impl(simd::Op::StoreMasked, [cpu::Feature::Neon])
fn store_masked_f32x2(p: *mut f32, m: mask2, v: Simd<f32, 2>) {
    let bits = m as u64;
    if bits == 3 {
        unsafe vst1_f32(p, d_f32(v));
        return;
    }
    let x = d_f32(v);
    if (bits >> 0 & 1) != 0 {
        unsafe vst1_lane_f32(p, x, 0);
    }
    if (bits >> 1 & 1) != 0 {
        unsafe vst1_lane_f32(p + 1, x, 1);
    }
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Neon])
fn reduce_add_i8x8(v: Simd<i8, 8>) i8 {
    return vaddv_u8(vreinterpret_u8_s8(d_s8(v))) as i8;
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Neon])
fn reduce_min_i8x8(v: Simd<i8, 8>) i8 {
    return vminv_s8(d_s8(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Neon])
fn reduce_max_i8x8(v: Simd<i8, 8>) i8 {
    return vmaxv_s8(d_s8(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Neon])
fn reduce_add_u8x8(v: Simd<u8, 8>) u8 {
    return vaddv_u8(d_u8(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Neon])
fn reduce_min_u8x8(v: Simd<u8, 8>) u8 {
    return vminv_u8(d_u8(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Neon])
fn reduce_max_u8x8(v: Simd<u8, 8>) u8 {
    return vmaxv_u8(d_u8(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Neon])
fn reduce_add_i16x4(v: Simd<i16, 4>) i16 {
    return vaddv_u16(vreinterpret_u16_s16(d_s16(v))) as i16;
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Neon])
fn reduce_min_i16x4(v: Simd<i16, 4>) i16 {
    return vminv_s16(d_s16(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Neon])
fn reduce_max_i16x4(v: Simd<i16, 4>) i16 {
    return vmaxv_s16(d_s16(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Neon])
fn reduce_add_u16x4(v: Simd<u16, 4>) u16 {
    return vaddv_u16(d_u16(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Neon])
fn reduce_min_u16x4(v: Simd<u16, 4>) u16 {
    return vminv_u16(d_u16(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Neon])
fn reduce_max_u16x4(v: Simd<u16, 4>) u16 {
    return vmaxv_u16(d_u16(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Neon])
fn reduce_add_i32x2(v: Simd<i32, 2>) i32 {
    return vaddv_u32(vreinterpret_u32_s32(d_s32(v))) as i32;
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Neon])
fn reduce_min_i32x2(v: Simd<i32, 2>) i32 {
    return vminv_s32(d_s32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Neon])
fn reduce_max_i32x2(v: Simd<i32, 2>) i32 {
    return vmaxv_s32(d_s32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceAdd, [cpu::Feature::Neon])
fn reduce_add_u32x2(v: Simd<u32, 2>) u32 {
    return vaddv_u32(d_u32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMin, [cpu::Feature::Neon])
fn reduce_min_u32x2(v: Simd<u32, 2>) u32 {
    return vminv_u32(d_u32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMax, [cpu::Feature::Neon])
fn reduce_max_u32x2(v: Simd<u32, 2>) u32 {
    return vmaxv_u32(d_u32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMinNum, [cpu::Feature::Neon])
fn reduce_min_num_f32x2(v: Simd<f32, 2>) f32 {
    let x = d_f32(v);
    return vminnmv_f32(vmax_f32(x, x));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMaxNum, [cpu::Feature::Neon])
fn reduce_max_num_f32x2(v: Simd<f32, 2>) f32 {
    let x = d_f32(v);
    return vmaxnmv_f32(vmax_f32(x, x));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMinimum, [cpu::Feature::Neon])
fn reduce_minimum_f32x2(v: Simd<f32, 2>) f32 {
    return vminv_f32(d_f32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMaximum, [cpu::Feature::Neon])
fn reduce_maximum_f32x2(v: Simd<f32, 2>) f32 {
    return vmaxv_f32(d_f32(v));
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceAddTree, [cpu::Feature::Neon])
fn reduce_add_tree_f32x2(v: Simd<f32, 2>) f32 {
    let x = d_f32(v);
    return unsafe vget_lane_f32(x, 0) + unsafe vget_lane_f32(x, 1);
}

@arch(aarch64)
@simd_impl(simd::Op::ReduceMulTree, [cpu::Feature::Neon])
fn reduce_mul_tree_f32x2(v: Simd<f32, 2>) f32 {
    let x = d_f32(v);
    return unsafe vget_lane_f32(x, 0) * unsafe vget_lane_f32(x, 1);
}

@arch(aarch64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Neon])
fn compress_i8x8(m: mask8, v: Simd<i8, 8>, fill: Simd<i8, 8>) Simd<i8, 8> {
    let t = vcombine_u8(vreinterpret_u8_s8(d_s8(v)), vreinterpret_u8_s8(d_s8(fill)));
    let i = unsafe vld1_u8(((&COMPRESS_1_8_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_s8(vreinterpret_s8_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Neon])
fn expand_i8x8(m: mask8, v: Simd<i8, 8>, fill: Simd<i8, 8>) Simd<i8, 8> {
    let t = vcombine_u8(vreinterpret_u8_s8(d_s8(v)), vreinterpret_u8_s8(d_s8(fill)));
    let i = unsafe vld1_u8(((&EXPAND_1_8_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_s8(vreinterpret_s8_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Neon])
fn compress_u8x8(m: mask8, v: Simd<u8, 8>, fill: Simd<u8, 8>) Simd<u8, 8> {
    let t = vcombine_u8(d_u8(v), d_u8(fill));
    let i = unsafe vld1_u8(((&COMPRESS_1_8_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_u8(vqtbl1_u8(t, i));
}

@arch(aarch64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Neon])
fn expand_u8x8(m: mask8, v: Simd<u8, 8>, fill: Simd<u8, 8>) Simd<u8, 8> {
    let t = vcombine_u8(d_u8(v), d_u8(fill));
    let i = unsafe vld1_u8(((&EXPAND_1_8_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_u8(vqtbl1_u8(t, i));
}

@arch(aarch64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Neon])
fn compress_i16x4(m: mask4, v: Simd<i16, 4>, fill: Simd<i16, 4>) Simd<i16, 4> {
    let t = vcombine_u8(vreinterpret_u8_s16(d_s16(v)), vreinterpret_u8_s16(d_s16(fill)));
    let i = unsafe vld1_u8(((&COMPRESS_2_4_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_s16(vreinterpret_s16_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Neon])
fn expand_i16x4(m: mask4, v: Simd<i16, 4>, fill: Simd<i16, 4>) Simd<i16, 4> {
    let t = vcombine_u8(vreinterpret_u8_s16(d_s16(v)), vreinterpret_u8_s16(d_s16(fill)));
    let i = unsafe vld1_u8(((&EXPAND_2_4_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_s16(vreinterpret_s16_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Neon])
fn compress_u16x4(m: mask4, v: Simd<u16, 4>, fill: Simd<u16, 4>) Simd<u16, 4> {
    let t = vcombine_u8(vreinterpret_u8_u16(d_u16(v)), vreinterpret_u8_u16(d_u16(fill)));
    let i = unsafe vld1_u8(((&COMPRESS_2_4_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_u16(vreinterpret_u16_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Neon])
fn expand_u16x4(m: mask4, v: Simd<u16, 4>, fill: Simd<u16, 4>) Simd<u16, 4> {
    let t = vcombine_u8(vreinterpret_u8_u16(d_u16(v)), vreinterpret_u8_u16(d_u16(fill)));
    let i = unsafe vld1_u8(((&EXPAND_2_4_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_u16(vreinterpret_u16_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Neon])
fn compress_i32x2(m: mask2, v: Simd<i32, 2>, fill: Simd<i32, 2>) Simd<i32, 2> {
    let t = vcombine_u8(vreinterpret_u8_s32(d_s32(v)), vreinterpret_u8_s32(d_s32(fill)));
    let i = unsafe vld1_u8(((&COMPRESS_4_2_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_s32(vreinterpret_s32_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Neon])
fn expand_i32x2(m: mask2, v: Simd<i32, 2>, fill: Simd<i32, 2>) Simd<i32, 2> {
    let t = vcombine_u8(vreinterpret_u8_s32(d_s32(v)), vreinterpret_u8_s32(d_s32(fill)));
    let i = unsafe vld1_u8(((&EXPAND_4_2_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_s32(vreinterpret_s32_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Neon])
fn compress_u32x2(m: mask2, v: Simd<u32, 2>, fill: Simd<u32, 2>) Simd<u32, 2> {
    let t = vcombine_u8(vreinterpret_u8_u32(d_u32(v)), vreinterpret_u8_u32(d_u32(fill)));
    let i = unsafe vld1_u8(((&COMPRESS_4_2_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_u32(vreinterpret_u32_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Neon])
fn expand_u32x2(m: mask2, v: Simd<u32, 2>, fill: Simd<u32, 2>) Simd<u32, 2> {
    let t = vcombine_u8(vreinterpret_u8_u32(d_u32(v)), vreinterpret_u8_u32(d_u32(fill)));
    let i = unsafe vld1_u8(((&EXPAND_4_2_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_u32(vreinterpret_u32_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Compress, [cpu::Feature::Neon])
fn compress_f32x2(m: mask2, v: Simd<f32, 2>, fill: Simd<f32, 2>) Simd<f32, 2> {
    let t = vcombine_u8(vreinterpret_u8_f32(d_f32(v)), vreinterpret_u8_f32(d_f32(fill)));
    let i = unsafe vld1_u8(((&COMPRESS_4_2_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_f32(vreinterpret_f32_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Expand, [cpu::Feature::Neon])
fn expand_f32x2(m: mask2, v: Simd<f32, 2>, fill: Simd<f32, 2>) Simd<f32, 2> {
    let t = vcombine_u8(vreinterpret_u8_f32(d_f32(v)), vreinterpret_u8_f32(d_f32(fill)));
    let i = unsafe vld1_u8(((&EXPAND_4_2_D[(m as u64) as usize]) as *const u64) as *const u8);
    return w_f32(vreinterpret_f32_u8(vqtbl1_u8(t, i)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f32x2_i32x2(a: Simd<f32, 2>) Simd<i32, 2> {
    return w_s32(vcvt_s32_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i32x2_f32x2(a: Simd<i32, 2>) Simd<f32, 2> {
    return w_f32(vcvt_f32_s32(d_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f32x2_u32x2(a: Simd<f32, 2>) Simd<u32, 2> {
    return w_u32(vcvt_u32_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u32x2_f32x2(a: Simd<u32, 2>) Simd<f32, 2> {
    return w_f32(vcvt_f32_u32(d_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i8x8_u8x8(a: Simd<i8, 8>) Simd<u8, 8> {
    return w_u8(vreinterpret_u8_s8(d_s8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u8x8_i8x8(a: Simd<u8, 8>) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(d_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i16x4_u16x4(a: Simd<i16, 4>) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_s16(d_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u16x4_i16x4(a: Simd<u16, 4>) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u16(d_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i32x2_u32x2(a: Simd<i32, 2>) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_s32(d_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u32x2_i32x2(a: Simd<u32, 2>) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u32(d_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i8x8_i16x8(a: Simd<i8, 8>) i16x8 {
    return v_s16(vmovl_s8(d_s8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i8x8_u16x8(a: Simd<i8, 8>) u16x8 {
    return v_u16(vreinterpretq_u16_s16(vmovl_s8(d_s8(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u8x8_u16x8(a: Simd<u8, 8>) u16x8 {
    return v_u16(vmovl_u8(d_u8(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u8x8_i16x8(a: Simd<u8, 8>) i16x8 {
    return v_s16(vreinterpretq_s16_u16(vmovl_u8(d_u8(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i16x4_i32x4(a: Simd<i16, 4>) i32x4 {
    return v_s32(vmovl_s16(d_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i16x4_u32x4(a: Simd<i16, 4>) u32x4 {
    return v_u32(vreinterpretq_u32_s32(vmovl_s16(d_s16(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u16x4_u32x4(a: Simd<u16, 4>) u32x4 {
    return v_u32(vmovl_u16(d_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u16x4_i32x4(a: Simd<u16, 4>) i32x4 {
    return v_s32(vreinterpretq_s32_u32(vmovl_u16(d_u16(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i32x2_i64x2(a: Simd<i32, 2>) i64x2 {
    return v_s64(vmovl_s32(d_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i32x2_u64x2(a: Simd<i32, 2>) u64x2 {
    return v_u64(vreinterpretq_u64_s64(vmovl_s32(d_s32(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u32x2_u64x2(a: Simd<u32, 2>) u64x2 {
    return v_u64(vmovl_u32(d_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u32x2_i64x2(a: Simd<u32, 2>) i64x2 {
    return v_s64(vreinterpretq_s64_u64(vmovl_u32(d_u32(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i16x8_i8x8(a: i16x8) Simd<i8, 8> {
    return w_s8(vmovn_s16(q_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i16x8_u8x8(a: i16x8) Simd<u8, 8> {
    return w_u8(vreinterpret_u8_s8(vmovn_s16(q_s16(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_i16x8_i8x8(a: i16x8) Simd<i8, 8> {
    return w_s8(vqmovn_s16(q_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_i16x8_u8x8(a: i16x8) Simd<u8, 8> {
    return w_u8(vqmovun_s16(q_s16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u16x8_i8x8(a: u16x8) Simd<i8, 8> {
    return w_s8(vreinterpret_s8_u8(vmovn_u16(q_u16(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u16x8_u8x8(a: u16x8) Simd<u8, 8> {
    return w_u8(vmovn_u16(q_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_u16x8_u8x8(a: u16x8) Simd<u8, 8> {
    return w_u8(vqmovn_u16(q_u16(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i32x4_i16x4(a: i32x4) Simd<i16, 4> {
    return w_s16(vmovn_s32(q_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i32x4_u16x4(a: i32x4) Simd<u16, 4> {
    return w_u16(vreinterpret_u16_s16(vmovn_s32(q_s32(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_i32x4_i16x4(a: i32x4) Simd<i16, 4> {
    return w_s16(vqmovn_s32(q_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_i32x4_u16x4(a: i32x4) Simd<u16, 4> {
    return w_u16(vqmovun_s32(q_s32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u32x4_i16x4(a: u32x4) Simd<i16, 4> {
    return w_s16(vreinterpret_s16_u16(vmovn_u32(q_u32(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u32x4_u16x4(a: u32x4) Simd<u16, 4> {
    return w_u16(vmovn_u32(q_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_u32x4_u16x4(a: u32x4) Simd<u16, 4> {
    return w_u16(vqmovn_u32(q_u32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i64x2_i32x2(a: i64x2) Simd<i32, 2> {
    return w_s32(vmovn_s64(q_s64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i64x2_u32x2(a: i64x2) Simd<u32, 2> {
    return w_u32(vreinterpret_u32_s32(vmovn_s64(q_s64(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_i64x2_i32x2(a: i64x2) Simd<i32, 2> {
    return w_s32(vqmovn_s64(q_s64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_i64x2_u32x2(a: i64x2) Simd<u32, 2> {
    return w_u32(vqmovun_s64(q_s64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u64x2_i32x2(a: u64x2) Simd<i32, 2> {
    return w_s32(vreinterpret_s32_u32(vmovn_u64(q_u64(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u64x2_u32x2(a: u64x2) Simd<u32, 2> {
    return w_u32(vmovn_u64(q_u64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::NarrowSaturating, [cpu::Feature::Neon])
fn narrow_saturating_u64x2_u32x2(a: u64x2) Simd<u32, 2> {
    return w_u32(vqmovn_u64(q_u64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f32x2_f64x2(a: Simd<f32, 2>) f64x2 {
    return v_f64(vcvt_f64_f32(d_f32(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f64x2_f32x2(a: f64x2) Simd<f32, 2> {
    return w_f32(vcvt_f32_f64(q_f64(a)));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_i32x2_f64x2(a: Simd<i32, 2>) f64x2 {
    return v_f64(vcvtq_f64_s64(vmovl_s32(d_s32(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f64x2_i32x2(a: f64x2) Simd<i32, 2> {
    return w_s32(vqmovn_s64(vcvtq_s64_f64(q_f64(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f32x2_i64x2(a: Simd<f32, 2>) i64x2 {
    return v_s64(vcvtq_s64_f64(vcvt_f64_f32(d_f32(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_u32x2_f64x2(a: Simd<u32, 2>) f64x2 {
    return v_f64(vcvtq_f64_u64(vmovl_u32(d_u32(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f64x2_u32x2(a: f64x2) Simd<u32, 2> {
    return w_u32(vqmovn_u64(vcvtq_u64_f64(q_f64(a))));
}

@arch(aarch64)
@simd_impl(simd::Op::Cast, [cpu::Feature::Neon])
fn cast_f32x2_u64x2(a: Simd<f32, 2>) u64x2 {
    return v_u64(vcvtq_u64_f64(vcvt_f64_f32(d_f32(a))));
}
