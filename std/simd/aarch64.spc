// AArch64 Advanced SIMD, crypto, and CRC intrinsics over portable `Simd` types.
// Every function requires its declared `@target_feature` (`neon` is baseline on AArch64;
// macOS also enables `dotprod`, `rdm`, `aes`, `sha2`, `sha3`, and `crc`). Calling without
// the required feature is a compile error; none run in compile-time evaluation.
import std::cpu;
import arm_neon as *;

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
fn q_s8(x: i8x16) int8x16_t {
    return unsafe vld1q_s8(((&x) as *const i8x16) as *const i8);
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

/// Accumulate 4-way dot products of signed bytes `a` and `b` into 4 `i32` lanes.
///
/// Note: requires `aarch64` with `dotprod`.
@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
pub fn vdot_i32(a: i8x16, b: i8x16, acc: i32x4) i32x4 {
    return v_s32(vdotq_s32(q_s32(acc), q_s8(a), q_s8(b)));
}

/// Accumulate 4-way dot products of unsigned bytes `a` and `b` into 4 `u32` lanes.
///
/// Note: requires `aarch64` with `dotprod`.
@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
pub fn vdot_u32(a: u8x16, b: u8x16, acc: u32x4) u32x4 {
    return v_u32(vdotq_u32(q_u32(acc), q_u8(a), q_u8(b)));
}

/// Accumulate signed 2x8 by 8x2 byte matrix product `a * b` into 2x2 `i32` tile `acc`.
///
/// Note: requires `aarch64` with `i8mm`.
@arch(aarch64)
@target_feature([cpu::Feature::I8mm])
pub fn vmmla_i32(acc: i32x4, a: i8x16, b: i8x16) i32x4 {
    return v_s32(vmmlaq_s32(q_s32(acc), q_s8(a), q_s8(b)));
}

/// Accumulate unsigned 2x8 by 8x2 byte matrix product `a * b` into 2x2 `u32` tile `acc`.
///
/// Note: requires `aarch64` with `i8mm`.
@arch(aarch64)
@target_feature([cpu::Feature::I8mm])
pub fn vmmla_u32(acc: u32x4, a: u8x16, b: u8x16) u32x4 {
    return v_u32(vmmlaq_u32(q_u32(acc), q_u8(a), q_u8(b)));
}

/// Accumulate mixed unsigned `a` by signed `b` 2x8x2 byte matrix product into 2x2 `i32` tile `acc`.
///
/// Note: requires `aarch64` with `i8mm`.
@arch(aarch64)
@target_feature([cpu::Feature::I8mm])
pub fn vusmmla_i32(acc: i32x4, a: u8x16, b: i8x16) i32x4 {
    return v_s32(vusmmlaq_s32(q_s32(acc), q_u8(a), q_s8(b)));
}

/// Compute saturating rounding doubling multiply-accumulate `a + ((2 * b * c) >> 16)` per `i16` lane.
///
/// Note: requires `aarch64` with `rdm`.
@arch(aarch64)
@target_feature([cpu::Feature::Rdm])
pub fn vqrdmlah_i16(a: i16x8, b: i16x8, c: i16x8) i16x8 {
    return v_s16(vqrdmlahq_s16(q_s16(a), q_s16(b), q_s16(c)));
}

/// Compute saturating rounding doubling multiply-subtract `a - ((2 * b * c) >> 16)` per `i16` lane.
///
/// Note: requires `aarch64` with `rdm`.
@arch(aarch64)
@target_feature([cpu::Feature::Rdm])
pub fn vqrdmlsh_i16(a: i16x8, b: i16x8, c: i16x8) i16x8 {
    return v_s16(vqrdmlshq_s16(q_s16(a), q_s16(b), q_s16(c)));
}

/// Compute saturating rounding doubling multiply-accumulate `a + ((2 * b * c) >> 32)` per `i32` lane.
///
/// Note: requires `aarch64` with `rdm`.
@arch(aarch64)
@target_feature([cpu::Feature::Rdm])
pub fn vqrdmlah_i32(a: i32x4, b: i32x4, c: i32x4) i32x4 {
    return v_s32(vqrdmlahq_s32(q_s32(a), q_s32(b), q_s32(c)));
}

/// Compute saturating rounding doubling multiply-subtract `a - ((2 * b * c) >> 32)` per `i32` lane.
///
/// Note: requires `aarch64` with `rdm`.
@arch(aarch64)
@target_feature([cpu::Feature::Rdm])
pub fn vqrdmlsh_i32(a: i32x4, b: i32x4, c: i32x4) i32x4 {
    return v_s32(vqrdmlshq_s32(q_s32(a), q_s32(b), q_s32(c)));
}

/// Perform AES single-round encryption (`AddRoundKey`, `SubBytes`, `ShiftRows`).
///
/// Note: requires `aarch64` with `aes`.
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aese(data: u8x16, key: u8x16) u8x16 {
    return v_u8(vaeseq_u8(q_u8(data), q_u8(key)));
}

/// Perform AES single-round decryption (`AddRoundKey`, `InvSubBytes`, `InvShiftRows`).
///
/// Note: requires `aarch64` with `aes`.
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aesd(data: u8x16, key: u8x16) u8x16 {
    return v_u8(vaesdq_u8(q_u8(data), q_u8(key)));
}

/// Perform AES `MixColumns` on a 16-byte state block.
///
/// Note: requires `aarch64` with `aes`.
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aesmc(data: u8x16) u8x16 {
    return v_u8(vaesmcq_u8(q_u8(data)));
}

/// Perform AES `InvMixColumns` on a 16-byte state block.
///
/// Note: requires `aarch64` with `aes`.
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aesimc(data: u8x16) u8x16 {
    return v_u8(vaesimcq_u8(q_u8(data)));
}

/// Advance the upper half (`a..d`) of SHA-256 hash state by four rounds using `wk`.
///
/// Note: requires `aarch64` with `sha2`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256h(abcd: u32x4, efgh: u32x4, wk: u32x4) u32x4 {
    return v_u32(vsha256hq_u32(q_u32(abcd), q_u32(efgh), q_u32(wk)));
}

/// Advance the lower half (`e..h`) of SHA-256 hash state by four rounds using `wk`.
///
/// Note: requires `aarch64` with `sha2`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256h2(efgh: u32x4, abcd: u32x4, wk: u32x4) u32x4 {
    return v_u32(vsha256h2q_u32(q_u32(efgh), q_u32(abcd), q_u32(wk)));
}

/// Compute the first step of SHA-256 message schedule update for four 32-bit words.
///
/// Note: requires `aarch64` with `sha2`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256su0(w0_3: u32x4, w4_7: u32x4) u32x4 {
    return v_u32(vsha256su0q_u32(q_u32(w0_3), q_u32(w4_7)));
}

/// Complete the SHA-256 message schedule update from [`sha256su0`] output and subsequent words.
///
/// Note: requires `aarch64` with `sha2`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256su1(tw0_3: u32x4, w8_11: u32x4, w12_15: u32x4) u32x4 {
    return v_u32(vsha256su1q_u32(q_u32(tw0_3), q_u32(w8_11), q_u32(w12_15)));
}

/// Compute 3-way bitwise XOR `a ^ b ^ c` across 16 bytes.
///
/// Note: requires `aarch64` with `sha3`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn eor3(a: u8x16, b: u8x16, c: u8x16) u8x16 {
    return v_u8(veor3q_u8(q_u8(a), q_u8(b), q_u8(c)));
}

/// Rotate each `u64` lane of `b` left by 1 bit and XOR with `a`.
///
/// Note: requires `aarch64` with `sha3`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn rax1(a: u64x2, b: u64x2) u64x2 {
    return v_u64(vrax1q_u64(q_u64(a), q_u64(b)));
}

/// Compute bitwise `a ^ (b & ~c)` across 16 bytes.
///
/// Note: requires `aarch64` with `sha3`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn bcax(a: u8x16, b: u8x16, c: u8x16) u8x16 {
    return v_u8(vbcaxq_u8(q_u8(a), q_u8(b), q_u8(c)));
}

/// Look up 16 bytes in a 16-byte table `t`, returning 0 for any index `>= 16`.
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn table_lookup(t: u8x16, idx: u8x16) u8x16 {
    return v_u8(vqtbl1q_u8(q_u8(t), q_u8(idx)));
}

/// Look up 16 bytes in a 32-byte table `t`, returning 0 for any index `>= 32`.
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn table_lookup_2(t: Simd<u8, 32>, idx: u8x16) u8x16 {
    let r = unsafe vld1q_u8_x2(((&t) as *const Simd<u8, 32>) as *const u8);
    return v_u8(vqtbl2q_u8(r, q_u8(idx)));
}

/// Look up 16 bytes in a 48-byte table `t`, returning 0 for any index `>= 48`.
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn table_lookup_3(t: [u8; 48], idx: u8x16) u8x16 {
    let r = unsafe vld1q_u8_x3(((&t) as *const [u8; 48]) as *const u8);
    return v_u8(vqtbl3q_u8(r, q_u8(idx)));
}

/// Look up 16 bytes in a 64-byte table `t`, returning 0 for any index `>= 64`.
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn table_lookup_4(t: Simd<u8, 64>, idx: u8x16) u8x16 {
    let r = unsafe vld1q_u8_x4(((&t) as *const Simd<u8, 64>) as *const u8);
    return v_u8(vqtbl4q_u8(r, q_u8(idx)));
}

/// Fold 1 byte `data` into IEEE CRC-32 accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32b(crc: u32, data: u8) u32 {
    return __crc32b(crc, data);
}

/// Fold 2 bytes `data` into IEEE CRC-32 accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32h(crc: u32, data: u16) u32 {
    return __crc32h(crc, data);
}

/// Fold 4 bytes `data` into IEEE CRC-32 accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32w(crc: u32, data: u32) u32 {
    return __crc32w(crc, data);
}

/// Fold 8 bytes `data` into IEEE CRC-32 accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32x(crc: u32, data: u64) u32 {
    return __crc32d(crc, data);
}

/// Fold 1 byte `data` into Castagnoli CRC-32C accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32cb(crc: u32, data: u8) u32 {
    return __crc32cb(crc, data);
}

/// Fold 2 bytes `data` into Castagnoli CRC-32C accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32ch(crc: u32, data: u16) u32 {
    return __crc32ch(crc, data);
}

/// Fold 4 bytes `data` into Castagnoli CRC-32C accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32cw(crc: u32, data: u32) u32 {
    return __crc32cw(crc, data);
}

/// Fold 8 bytes `data` into Castagnoli CRC-32C accumulator `crc`.
///
/// Note: requires `aarch64` with `crc`.
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
pub fn crc32cx(crc: u32, data: u64) u32 {
    return __crc32cd(crc, data);
}

/// Compute `(a ^ b)` rotated right by `N` bits per `u64` lane.
///
/// Note: requires `aarch64` with `sha3` and `0 <= N < 64`.
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn xar<const N: i32>(a: u64x2, b: u64x2) u64x2 {
    static_assert(N >= 0 && N < 64, "xar: the rotation is below 64");
    return v_u64(unsafe vxarq_u64(q_u64(a), q_u64(b), N));
}

/// Perform 64x64 -> 128-bit carry-less (polynomial) multiplication over GF(2).
///
/// Note: requires `aarch64` with `pmull`.
@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
pub fn pmull(a: u64, b: u64) u128 {
    return arm_neon::vmull_p64(a, b);
}

/// Pairwise add adjacent unsigned byte pairs across `a` and `b` (`addp v.16b`).
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn pairwise_add_u8(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vpaddq_u8(q_u8(a), q_u8(b)));
}

/// Variable per-lane shift of unsigned bytes by signed shift counts (`ushl v.16b`; negative shifts right).
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn shl_u8(v: u8x16, shift: i8x16) u8x16 {
    return v_u8(vshlq_u8(q_u8(v), q_s8(shift)));
}

/// Unsigned horizontal maximum across all 16 byte lanes (`umaxv`).
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn max_u8(v: u8x16) u8 {
    return vmaxvq_u8(q_u8(v));
}

/// Unsigned horizontal minimum across all 16 byte lanes (`uminv`).
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn min_u8(v: u8x16) u8 {
    return vminvq_u8(q_u8(v));
}

/// Lane-wise unsigned byte minimum (`umin v.16b`).
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn min_u8_vec(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vminq_u8(q_u8(a), q_u8(b)));
}

/// Lane-wise bit test nonzero (`cmtst v.16b`): returns `0xFF` where `(a & b) != 0`, else `0x00`.
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn tst_u8(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vtstq_u8(q_u8(a), q_u8(b)));
}

/// Lane-wise equality mask returning raw `u8x16` (`cmeq v.16b`: `0xFF` where `a == b`, else `0x00`).
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn eq_u8(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vceqq_u8(q_u8(a), q_u8(b)));
}

/// Lane-wise unsigned less-than mask returning raw `u8x16` (`cmhi v.16b`: `0xFF` where `a < b`).
///
/// Note: requires `aarch64` with `neon`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
pub fn lt_u8(a: u8x16, b: u8x16) u8x16 {
    return v_u8(vcltq_u8(q_u8(a), q_u8(b)));
}
