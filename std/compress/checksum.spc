// High-performance pure Super-C checksums and fast non-cryptographic hashes for `std::compress`.
// Exposes IEEE CRC-32 (`crc32`), SIMD-accelerated Adler-32 (`adler32`), 4-lane unrolled XXH32
// (`xxh32`, `Xxh32`), and 4-lane software-pipelined XXH64 (`xxh64`, `Xxh64`), bit-exact on all targets.
import std::cpu;
import std::cpu::detect as detect;
import std::hash::crc as hash_crc;
import std::mem::endian as endian;
import std::mem::ptr;
import std::simd as simd;

@arch(aarch64)
import arm_neon;

@arch(x86_64)
import std::simd::x86 as x86;

/// Compute the incremental IEEE 802.3 CRC-32 checksum of `data` continued from `crc` (start with `0`).
///
/// Complexity: O(n) time, O(1) space, zero allocations.
pub fn crc32(crc: u32, data: []u8) u32 {
    return hash_crc::crc32(crc, data);
}

// ============================================================================
// Adler-32 (RFC 1950): SIMD dotprod (AArch64), SSE2/SSSE3 (x86_64), unrolled scalar fallback.
// ============================================================================

const ADLER_MOD: u32 = 65521;
// Largest count of bytes processed without overflowing `u32` `s2` (5552 bytes -> max s2 < 2^32).
const ADLER_NMAX: usize = 5552;

/// Compute the incremental Adler-32 checksum (RFC 1950) of `data` continued from `adler`.
///
/// Note: pass `1` to start a new checksum; incremental calls satisfy
/// `adler32(adler32(1, a), b) == adler32(1, a ++ b)`.
/// Complexity: O(n) time, O(1) space, zero allocations.
///
/// ```superc
/// # import std::compress::checksum;
/// # fn main() i32 {
/// let data: [u8; 9] = [b'W', b'i', b'k', b'i', b'p', b'e', b'd', b'i', b'a'];
/// assert(checksum::adler32(1, &data[0..9]) == 0x11E60398);
/// let p = checksum::adler32(1, &data[0..4]);
/// assert(checksum::adler32(p, &data[4..9]) == 0x11E60398);
/// # return 0;
/// # }
/// ```
pub fn adler32(adler: u32, data: []u8) u32 {
    if data.len() == 0 {
        return adler;
    }
    return adler32_on(adler, data);
}

const fn adler32_scalar(adler: u32, data: []u8) u32 {
    let mut s1 = adler & 0xFFFF;
    let mut s2 = adler >> 16 & 0xFFFF;
    let n = data.len();
    let mut i: usize = 0;
    while i < n {
        let mut chunk = n - i;
        if chunk > ADLER_NMAX {
            chunk = ADLER_NMAX;
        }
        let end = i + chunk;
        while i + 16 <= end {
            s1 = s1.wrapping_add(data[i]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 1]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 2]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 3]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 4]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 5]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 6]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 7]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 8]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 9]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 10]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 11]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 12]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 13]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 14]);
            s2 = s2.wrapping_add(s1);
            s1 = s1.wrapping_add(data[i + 15]);
            s2 = s2.wrapping_add(s1);
            i = i.wrapping_add(16);
        }
        while i < end {
            s1 = s1.wrapping_add(data[i]);
            s2 = s2.wrapping_add(s1);
            i = i.wrapping_add(1);
        }
        s1 %= ADLER_MOD;
        s2 %= ADLER_MOD;
    }
    return s2 << 16 | s1;
}

@arch(aarch64)
fn adler32_on(adler: u32, data: []u8) u32 {
    if data.len() < 64 {
        return adler32_scalar(adler, data);
    }
    let dot_bit = 1u64 << cpu::Feature::Dotprod as u64;
    if (TARGET_FEATURES[0] & dot_bit) != 0 {
        return unsafe adler32_neon_dotprod(adler, data);
    }
    if detect::has(cpu::Feature::Dotprod) {
        return unsafe adler32_neon_dotprod(adler, data);
    }
    return adler32_scalar(adler, data);
}

// Single-loop leaf 256 B/iter 8-accumulator NEON DotProd chunk kernel (up to 65,536 B):
// 8 independent 32 B lanes break the 4-cycle `udot` latency wall (32 B/cyc ceiling vs 16 B/cyc)
// using 20 permanent V regs (8 s1 + 8 s2 + 1 p_acc + 3 constants) with ZERO stack spills!
@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Neon, cpu::Feature::Dotprod])
fn adler32_chunk_256(mut cur: *const u8, end_p: *const u8) (u64, u64) {
    let ones = arm_neon::vdupq_n_u8(1);
    let w0_a: [u8; 16] = [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17];
    let w1_a: [u8; 16] = [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1];
    let w0 = unsafe arm_neon::vld1q_u8(&w0_a[0]);
    let w1 = unsafe arm_neon::vld1q_u8(&w1_a[0]);

    let mut s1_0 = arm_neon::vdupq_n_u32(0);
    let mut s1_1 = arm_neon::vdupq_n_u32(0);
    let mut s1_2 = arm_neon::vdupq_n_u32(0);
    let mut s1_3 = arm_neon::vdupq_n_u32(0);
    let mut s1_4 = arm_neon::vdupq_n_u32(0);
    let mut s1_5 = arm_neon::vdupq_n_u32(0);
    let mut s1_6 = arm_neon::vdupq_n_u32(0);
    let mut s1_7 = arm_neon::vdupq_n_u32(0);
    let mut p0 = arm_neon::vdupq_n_u32(0);
    let mut p1 = arm_neon::vdupq_n_u32(0);
    let mut s2_0 = arm_neon::vdupq_n_u32(0);
    let mut s2_1 = arm_neon::vdupq_n_u32(0);
    let mut s2_2 = arm_neon::vdupq_n_u32(0);
    let mut s2_3 = arm_neon::vdupq_n_u32(0);
    let mut s2_4 = arm_neon::vdupq_n_u32(0);
    let mut s2_5 = arm_neon::vdupq_n_u32(0);
    let mut s2_6 = arm_neon::vdupq_n_u32(0);
    let mut s2_7 = arm_neon::vdupq_n_u32(0);

    while cur < end_p {
        // 100% sequential 32B `ldp` streaming across 8 independent 32B lanes (`0..255`).
        p0 = arm_neon::vaddq_u32(p0, s1_0);
        let a0 = unsafe arm_neon::vld1q_u8(cur);
        let a1 = unsafe arm_neon::vld1q_u8(cur + 16);
        s1_0 = arm_neon::vdotq_u32(s1_0, a0, ones);
        s2_0 = arm_neon::vdotq_u32(s2_0, a0, w0);
        p1 = arm_neon::vaddq_u32(p1, s1_1);
        let b0 = unsafe arm_neon::vld1q_u8(cur + 32);
        let b1 = unsafe arm_neon::vld1q_u8(cur + 48);
        s1_1 = arm_neon::vdotq_u32(s1_1, b0, ones);
        s2_1 = arm_neon::vdotq_u32(s2_1, b0, w0);
        s1_0 = arm_neon::vdotq_u32(s1_0, a1, ones);
        s2_0 = arm_neon::vdotq_u32(s2_0, a1, w1);
        s1_1 = arm_neon::vdotq_u32(s1_1, b1, ones);
        s2_1 = arm_neon::vdotq_u32(s2_1, b1, w1);

        p0 = arm_neon::vaddq_u32(p0, s1_2);
        let c0 = unsafe arm_neon::vld1q_u8(cur + 64);
        let c1 = unsafe arm_neon::vld1q_u8(cur + 80);
        s1_2 = arm_neon::vdotq_u32(s1_2, c0, ones);
        s2_2 = arm_neon::vdotq_u32(s2_2, c0, w0);
        p1 = arm_neon::vaddq_u32(p1, s1_3);
        let d0 = unsafe arm_neon::vld1q_u8(cur + 96);
        let d1 = unsafe arm_neon::vld1q_u8(cur + 112);
        s1_3 = arm_neon::vdotq_u32(s1_3, d0, ones);
        s2_3 = arm_neon::vdotq_u32(s2_3, d0, w0);
        s1_2 = arm_neon::vdotq_u32(s1_2, c1, ones);
        s2_2 = arm_neon::vdotq_u32(s2_2, c1, w1);
        s1_3 = arm_neon::vdotq_u32(s1_3, d1, ones);
        s2_3 = arm_neon::vdotq_u32(s2_3, d1, w1);

        p0 = arm_neon::vaddq_u32(p0, s1_4);
        let e0 = unsafe arm_neon::vld1q_u8(cur + 128);
        let e1 = unsafe arm_neon::vld1q_u8(cur + 144);
        s1_4 = arm_neon::vdotq_u32(s1_4, e0, ones);
        s2_4 = arm_neon::vdotq_u32(s2_4, e0, w0);
        p1 = arm_neon::vaddq_u32(p1, s1_5);
        let f0 = unsafe arm_neon::vld1q_u8(cur + 160);
        let f1 = unsafe arm_neon::vld1q_u8(cur + 176);
        s1_5 = arm_neon::vdotq_u32(s1_5, f0, ones);
        s2_5 = arm_neon::vdotq_u32(s2_5, f0, w0);
        s1_4 = arm_neon::vdotq_u32(s1_4, e1, ones);
        s2_4 = arm_neon::vdotq_u32(s2_4, e1, w1);
        s1_5 = arm_neon::vdotq_u32(s1_5, f1, ones);
        s2_5 = arm_neon::vdotq_u32(s2_5, f1, w1);

        p0 = arm_neon::vaddq_u32(p0, s1_6);
        let g0 = unsafe arm_neon::vld1q_u8(cur + 192);
        let g1 = unsafe arm_neon::vld1q_u8(cur + 208);
        s1_6 = arm_neon::vdotq_u32(s1_6, g0, ones);
        s2_6 = arm_neon::vdotq_u32(s2_6, g0, w0);
        p1 = arm_neon::vaddq_u32(p1, s1_7);
        let h0 = unsafe arm_neon::vld1q_u8(cur + 224);
        let h1 = unsafe arm_neon::vld1q_u8(cur + 240);
        s1_7 = arm_neon::vdotq_u32(s1_7, h0, ones);
        s2_7 = arm_neon::vdotq_u32(s2_7, h0, w0);
        s1_6 = arm_neon::vdotq_u32(s1_6, g1, ones);
        s2_6 = arm_neon::vdotq_u32(s2_6, g1, w1);
        s1_7 = arm_neon::vdotq_u32(s1_7, h1, ones);
        s2_7 = arm_neon::vdotq_u32(s2_7, h1, w1);

        cur = unsafe {
            cur + 256
        };
    }

    let v0 = arm_neon::vaddvq_u32(s1_0) as u64;
    let v1 = arm_neon::vaddvq_u32(s1_1) as u64;
    let v2 = arm_neon::vaddvq_u32(s1_2) as u64;
    let v3 = arm_neon::vaddvq_u32(s1_3) as u64;
    let v4 = arm_neon::vaddvq_u32(s1_4) as u64;
    let v5 = arm_neon::vaddvq_u32(s1_5) as u64;
    let v6 = arm_neon::vaddvq_u32(s1_6) as u64;
    let v7 = arm_neon::vaddvq_u32(s1_7) as u64;
    let sum_s1 = v0.wrapping_add(v1).wrapping_add(v2).wrapping_add(v3).wrapping_add(v4).wrapping_add(v5).wrapping_add(
        v6,
    ).wrapping_add(v7);
    let sum_p = arm_neon::vaddvq_u32(arm_neon::vaddq_u32(p0, p1)) as u64;
    let s2_a = arm_neon::vaddq_u32(arm_neon::vaddq_u32(s2_0, s2_1), arm_neon::vaddq_u32(s2_2, s2_3));
    let s2_b = arm_neon::vaddq_u32(arm_neon::vaddq_u32(s2_4, s2_5), arm_neon::vaddq_u32(s2_6, s2_7));
    let sum_ramp = arm_neon::vaddvq_u32(arm_neon::vaddq_u32(s2_a, s2_b)) as u64;
    let off_s2 = v0.wrapping_mul(7).wrapping_add(v1.wrapping_mul(6)).wrapping_add(v2.wrapping_mul(5)).wrapping_add(
        v3 << 2,
    ).wrapping_add(v4.wrapping_mul(3)).wrapping_add(v5 << 1).wrapping_add(v6) << 5;
    return sum_s1, (sum_p << 8).wrapping_add(sum_ramp).wrapping_add(off_s2);
}

// 4-accumulator 256 B/iter AArch64 NEON DotProd Adler-32 outer chunk driver.
@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Neon, cpu::Feature::Dotprod])
fn adler32_neon_dotprod_256(adler: u32, base: *const u8, n: usize) u32 {
    let mut s1 = adler & 0xFFFF;
    let mut s2 = adler >> 16 & 0xFFFF;
    let mut i: usize = 0;

    // 65536 = 256 * 256: max `sum_p` across all 4 lanes = 256*255/2 * 256 * 255 = 2.13B < 2^31.
    let limit256 = n - 256;
    while i <= limit256 {
        let rem = n - i;
        let blocks = if rem >= 65536 {
            256usize
        } else {
            rem >> 8
        };
        let bytes = blocks << 8;
        let cur = unsafe {
            base + i
        };
        let (sum_s1, sum_s2_part) = unsafe adler32_chunk_256(cur, cur + bytes);
        i = i.wrapping_add(bytes);
        let s2_64 = (s2 as u64).wrapping_add((s1 as u64).wrapping_mul(bytes as u64)).wrapping_add(sum_s2_part);
        s1 = ((s1 as u64).wrapping_add(sum_s1) % ADLER_MOD as u64) as u32;
        s2 = (s2_64 % ADLER_MOD as u64) as u32;
    }
    return s2 << 16 | s1;
}

// AArch64 NEON DotProd Adler-32: 256 B/iter 4-way kernel for >= 256 B plus 64 B/iter tail.
@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Neon, cpu::Feature::Dotprod])
fn adler32_neon_dotprod(mut adler: u32, data: []u8) u32 {
    let n = data.len();
    let base = data.as_ptr();
    let mut i: usize = 0;

    if n >= 256 {
        let bulk = n & ~255usize;
        adler = adler32_neon_dotprod_256(adler, base, bulk);
        i = bulk;
    }

    let mut s1 = adler & 0xFFFF;
    let mut s2 = adler >> 16 & 0xFFFF;

    if n.wrapping_sub(i) >= 64 {
        let ones = arm_neon::vdupq_n_u8(1);
        let w_ramp_a: [u8; 16] = [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1];
        let w_ramp = unsafe arm_neon::vld1q_u8(&w_ramp_a[0]);
        let blocks = n.wrapping_sub(i) >> 6;
        let bytes = blocks << 6;

        let mut v_s1_0 = arm_neon::vdupq_n_u32(0);
        let mut v_s1_1 = arm_neon::vdupq_n_u32(0);
        let mut v_s1_2 = arm_neon::vdupq_n_u32(0);
        let mut v_s1_3 = arm_neon::vdupq_n_u32(0);
        let mut v_s1_acc = arm_neon::vdupq_n_u32(0);
        let mut v_s2_0 = arm_neon::vdupq_n_u32(0);
        let mut v_s2_1 = arm_neon::vdupq_n_u32(0);
        let mut v_s2_2 = arm_neon::vdupq_n_u32(0);
        let mut v_s2_3 = arm_neon::vdupq_n_u32(0);
        let mut cur = unsafe {
            base + i
        };
        let end_p = unsafe {
            cur + bytes
        };
        while cur < end_p {
            let b0 = unsafe arm_neon::vld1q_u8(cur);
            let b1 = unsafe arm_neon::vld1q_u8(cur + 16);
            let b2 = unsafe arm_neon::vld1q_u8(cur + 32);
            let b3 = unsafe arm_neon::vld1q_u8(cur + 48);

            let s1_pair0 = arm_neon::vaddq_u32(v_s1_0, v_s1_1);
            let s1_pair1 = arm_neon::vaddq_u32(v_s1_2, v_s1_3);
            v_s1_acc = arm_neon::vaddq_u32(v_s1_acc, arm_neon::vaddq_u32(s1_pair0, s1_pair1));

            v_s1_0 = arm_neon::vdotq_u32(v_s1_0, b0, ones);
            v_s1_1 = arm_neon::vdotq_u32(v_s1_1, b1, ones);
            v_s1_2 = arm_neon::vdotq_u32(v_s1_2, b2, ones);
            v_s1_3 = arm_neon::vdotq_u32(v_s1_3, b3, ones);

            v_s2_0 = arm_neon::vdotq_u32(v_s2_0, b0, w_ramp);
            v_s2_1 = arm_neon::vdotq_u32(v_s2_1, b1, w_ramp);
            v_s2_2 = arm_neon::vdotq_u32(v_s2_2, b2, w_ramp);
            v_s2_3 = arm_neon::vdotq_u32(v_s2_3, b3, w_ramp);

            cur = unsafe {
                cur + 64
            };
        }
        i = i.wrapping_add(bytes);

        let s0 = arm_neon::vaddvq_u32(v_s1_0) as u64;
        let s1_1 = arm_neon::vaddvq_u32(v_s1_1) as u64;
        let s1_2 = arm_neon::vaddvq_u32(v_s1_2) as u64;
        let s1_3 = arm_neon::vaddvq_u32(v_s1_3) as u64;
        let sum_s1 = s0.wrapping_add(s1_1).wrapping_add(s1_2).wrapping_add(s1_3);
        let sum_s1_acc = arm_neon::vaddvq_u32(v_s1_acc) as u64;
        let sum_s2_ramp = arm_neon::vaddvq_u32(
            arm_neon::vaddq_u32(arm_neon::vaddq_u32(v_s2_0, v_s2_1), arm_neon::vaddq_u32(v_s2_2, v_s2_3)),
        ) as u64;
        let sum_s2 = sum_s2_ramp.wrapping_add(s0.wrapping_mul(48)).wrapping_add(s1_1 << 5).wrapping_add(s1_2 << 4);
        let s2_64 = (s2 as u64).wrapping_add((s1 as u64).wrapping_mul(bytes as u64)).wrapping_add(sum_s1_acc << 6).wrapping_add(
            sum_s2,
        );
        s1 = ((s1 as u64).wrapping_add(sum_s1) % ADLER_MOD as u64) as u32;
        s2 = (s2_64 % ADLER_MOD as u64) as u32;
    }

    if i < n {
        while i < n {
            s1 = s1.wrapping_add(unsafe *(base + i));
            s2 = s2.wrapping_add(s1);
            i = i.wrapping_add(1);
        }
        s1 %= ADLER_MOD;
        s2 %= ADLER_MOD;
    }
    return s2 << 16 | s1;
}

@arch(x86_64)
fn adler32_on(adler: u32, data: []u8) u32 {
    if data.len() < 32 {
        return adler32_scalar(adler, data);
    }
    let ssse3_bit = 1u64 << cpu::Feature::Ssse3 as u64;
    if (TARGET_FEATURES[0] & ssse3_bit) != 0 {
        return unsafe adler32_ssse3(adler, data);
    }
    if detect::has(cpu::Feature::Ssse3) {
        return unsafe adler32_ssse3(adler, data);
    }
    return adler32_scalar(adler, data);
}

// Pure leaf x86-64 SSSE3 Adler-32 kernel: 32 bytes per iteration via `psadbw` + `pmaddubsw`/`pmaddwd`.
@noinline
@arch(x86_64)
@target_feature([cpu::Feature::Sse2, cpu::Feature::Ssse3])
fn adler32_ssse3(adler: u32, data: []u8) u32 {
    let mut s1 = adler & 0xFFFF;
    let mut s2 = adler >> 16 & 0xFFFF;
    let n = data.len();
    let base = data.as_ptr();
    let mut i: usize = 0;

    let zero_u8: u8x16 = Simd::<u8, 16>::splat(0);
    let ones_i16: i16x8 = Simd::<i16, 8>::splat(1);
    let w0: i8x16 = [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17];
    let w1: i8x16 = [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1];
    let zero_u32: u32x4 = Simd::<u32, 4>::splat(0);
    let zero_i32: i32x4 = Simd::<i32, 4>::splat(0);

    // 5536 = 173 * 32 <= ADLER_NMAX (5552).
    while i + 32 <= n {
        let rem = n - i;
        let blocks = if rem >= 5536 {
            173usize
        } else {
            rem >> 5
        };
        let bytes = blocks << 5;
        s2 = s2.wrapping_add(s1.wrapping_mul(bytes as u32));

        let mut v_s1 = zero_u32;
        let mut v_s1_acc = zero_u32;
        let mut v_s2 = zero_i32;
        let end = i.wrapping_add(bytes);
        while i < end {
            let b0 = unsafe simd::load_unaligned::<u8, 16>(base + i);
            let b1 = unsafe simd::load_unaligned::<u8, 16>(base + i.wrapping_add(16));

            v_s1_acc = v_s1_acc.wrapping_add(v_s1);
            let sad0 = x86::sad_u8(b0, zero_u8).bitcast::<u32, 4>();
            let sad1 = x86::sad_u8(b1, zero_u8).bitcast::<u32, 4>();
            v_s1 = v_s1.wrapping_add(sad0).wrapping_add(sad1);

            let p0 = x86::madd(x86::maddubs(b0, w0), ones_i16);
            let p1 = x86::madd(x86::maddubs(b1, w1), ones_i16);
            v_s2 = v_s2.wrapping_add(p0).wrapping_add(p1);

            i = i.wrapping_add(32);
        }

        let sum_s1 = simd::reduce_add(v_s1);
        let sum_s1_acc = simd::reduce_add(v_s1_acc);
        let sum_s2 = simd::reduce_add(v_s2) as u32;
        s1 = s1.wrapping_add(sum_s1) % ADLER_MOD;
        s2 = s2.wrapping_add(sum_s1_acc.wrapping_mul(32)).wrapping_add(sum_s2) % ADLER_MOD;
    }

    if i < n {
        while i < n {
            s1 = s1.wrapping_add(unsafe *(base + i));
            s2 = s2.wrapping_add(s1);
            i = i.wrapping_add(1);
        }
        s1 %= ADLER_MOD;
        s2 %= ADLER_MOD;
    }
    return s2 << 16 | s1;
}

@arch(wasm32)
fn adler32_on(adler: u32, data: []u8) u32 {
    return adler32_scalar(adler, data);
}

// ============================================================================
// XXH32 (LZ4 Frame v1.6.4 header, block, and content checksums).
// ============================================================================

const XXH32_P1: u32 = 0x9E3779B1;
const XXH32_P2: u32 = 0x85EBCA77;
const XXH32_P3: u32 = 0xC2B2AE3D;
const XXH32_P4: u32 = 0x27D4EB2F;
const XXH32_P5: u32 = 0x165667B1;

@always_inline
const fn xxh32_round(acc: u32, lane: u32) u32 {
    return acc.wrapping_add(lane.wrapping_mul(XXH32_P2)).rotate_left(13).wrapping_mul(XXH32_P1);
}

@always_inline
const fn xxh32_avalanche(mut h: u32) u32 {
    h ^= h >> 15;
    h = h.wrapping_mul(XXH32_P2);
    h ^= h >> 13;
    h = h.wrapping_mul(XXH32_P3);
    h ^= h >> 16;
    return h;
}

@always_inline
const fn read_le_u32_ptr(p: *const u8) u32 {
    let v = unsafe ptr::read_unaligned::<u32>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

// Consume full 16-byte stripes starting from pre-P1 pipelined states `(u1..u4)` over `[cur, end)`
// and return finalized `(v1..v4, next_cur)`.
@noinline
const fn xxh32_stripes_from(mut u1: u32, mut u2: u32, mut u3: u32, mut u4: u32, mut cur: *const u8, end: *const u8) (
    u32,
    u32,
    u32,
    u32,
    *const u8
) {
    if unsafe {
        (end - cur) as usize
    } >= 32 {
        let end32 = unsafe {
            end - 32
        };
        while cur <= end32 {
            let m0 = read_le_u32_ptr(cur).wrapping_mul(XXH32_P2);
            let m1 = read_le_u32_ptr(
                unsafe {
                    cur + 4
                },
            ).wrapping_mul(XXH32_P2);
            let m2 = read_le_u32_ptr(
                unsafe {
                    cur + 8
                },
            ).wrapping_mul(XXH32_P2);
            let m3 = read_le_u32_ptr(
                unsafe {
                    cur + 12
                },
            ).wrapping_mul(XXH32_P2);
            u1 = u1.wrapping_mul(XXH32_P1).wrapping_add(m0).rotate_left(13);
            u2 = u2.wrapping_mul(XXH32_P1).wrapping_add(m1).rotate_left(13);
            u3 = u3.wrapping_mul(XXH32_P1).wrapping_add(m2).rotate_left(13);
            u4 = u4.wrapping_mul(XXH32_P1).wrapping_add(m3).rotate_left(13);
            let m4 = read_le_u32_ptr(
                unsafe {
                    cur + 16
                },
            ).wrapping_mul(XXH32_P2);
            let m5 = read_le_u32_ptr(
                unsafe {
                    cur + 20
                },
            ).wrapping_mul(XXH32_P2);
            let m6 = read_le_u32_ptr(
                unsafe {
                    cur + 24
                },
            ).wrapping_mul(XXH32_P2);
            let m7 = read_le_u32_ptr(
                unsafe {
                    cur + 28
                },
            ).wrapping_mul(XXH32_P2);
            u1 = u1.wrapping_mul(XXH32_P1).wrapping_add(m4).rotate_left(13);
            u2 = u2.wrapping_mul(XXH32_P1).wrapping_add(m5).rotate_left(13);
            u3 = u3.wrapping_mul(XXH32_P1).wrapping_add(m6).rotate_left(13);
            u4 = u4.wrapping_mul(XXH32_P1).wrapping_add(m7).rotate_left(13);
            cur = unsafe {
                cur + 32
            };
        }
    }
    if unsafe {
        (end - cur) as usize
    } >= 16 {
        let end16 = unsafe {
            end - 16
        };
        while cur <= end16 {
            let m0 = read_le_u32_ptr(cur).wrapping_mul(XXH32_P2);
            let m1 = read_le_u32_ptr(
                unsafe {
                    cur + 4
                },
            ).wrapping_mul(XXH32_P2);
            let m2 = read_le_u32_ptr(
                unsafe {
                    cur + 8
                },
            ).wrapping_mul(XXH32_P2);
            let m3 = read_le_u32_ptr(
                unsafe {
                    cur + 12
                },
            ).wrapping_mul(XXH32_P2);
            u1 = u1.wrapping_mul(XXH32_P1).wrapping_add(m0).rotate_left(13);
            u2 = u2.wrapping_mul(XXH32_P1).wrapping_add(m1).rotate_left(13);
            u3 = u3.wrapping_mul(XXH32_P1).wrapping_add(m2).rotate_left(13);
            u4 = u4.wrapping_mul(XXH32_P1).wrapping_add(m3).rotate_left(13);
            cur = unsafe {
                cur + 16
            };
        }
    }
    return (
        u1.wrapping_mul(XXH32_P1),
        u2.wrapping_mul(XXH32_P1),
        u3.wrapping_mul(XXH32_P1),
        u4.wrapping_mul(XXH32_P1),
        cur
    );
}

/// Compute the 32-bit XXH32 digest of `data` with initial `seed` (LZ4 Frame uses `seed = 0`).
///
/// Complexity: O(n) time, O(1) space, zero allocations.
///
/// ```superc
/// # import std::compress::checksum;
/// # fn main() i32 {
/// let empty: [u8; 0] = [];
/// assert(checksum::xxh32(0, &empty[0..0]) == 0x02CC5D05);
/// # return 0;
/// # }
/// ```
pub const fn xxh32(seed: u32, data: []u8) u32 {
    let n = data.len();
    let p = data.as_ptr();
    let mut i: usize = 0;
    let mut h: u32 = 0;

    if n >= 16 {
        // Software-pipeline the `* XXH32_P1` multiply across iterations: carrying `u_k` (pre-P1)
        // lets AArch64 fuse `u_k * P1 + (lane * P2)` into a single `madd`.
        let u1 = seed.wrapping_add(XXH32_P1).wrapping_add(XXH32_P2).wrapping_add(
            read_le_u32_ptr(p).wrapping_mul(XXH32_P2),
        ).rotate_left(13);
        let u2 = seed.wrapping_add(XXH32_P2).wrapping_add(
            read_le_u32_ptr(
                unsafe {
                    p + 4
                },
            ).wrapping_mul(XXH32_P2),
        ).rotate_left(13);
        let u3 = seed.wrapping_add(
            read_le_u32_ptr(
                unsafe {
                    p + 8
                },
            ).wrapping_mul(XXH32_P2),
        ).rotate_left(13);
        let u4 = seed.wrapping_sub(XXH32_P1).wrapping_add(
            read_le_u32_ptr(
                unsafe {
                    p + 12
                },
            ).wrapping_mul(XXH32_P2),
        ).rotate_left(13);
        let (v1, v2, v3, v4, next_cur) = xxh32_stripes_from(
            u1,
            u2,
            u3,
            u4,
            unsafe {
                p + 16
            },
            unsafe {
                p + n
            },
        );
        i = unsafe {
            (next_cur - p) as usize
        };
        h = v1.rotate_left(1).wrapping_add(v2.rotate_left(7)).wrapping_add(v3.rotate_left(12)).wrapping_add(
            v4.rotate_left(18),
        );
    } else {
        h = seed.wrapping_add(XXH32_P5);
    }

    h = h.wrapping_add(n as u32);
    while i + 4 <= n {
        h = h.wrapping_add(
            read_le_u32_ptr(
                unsafe {
                    p + i
                },
            ).wrapping_mul(XXH32_P3),
        ).rotate_left(17).wrapping_mul(XXH32_P4);
        i = i.wrapping_add(4);
    }
    while i < n {
        let b: u32 = unsafe *(p + i);
        h = h.wrapping_add(b.wrapping_mul(XXH32_P5)).rotate_left(11).wrapping_mul(XXH32_P1);
        i = i.wrapping_add(1);
    }
    return xxh32_avalanche(h);
}

/// Streaming 32-bit XXH32 hasher matching [`xxh32`] for any chunking of the input.
@derive(Copy)
pub struct Xxh32 {
    v1: u32,
    v2: u32,
    v3: u32,
    v4: u32,
    total_len: u64,
    buf: [u8; 16],
    buf_len: usize,
}

extend Xxh32 {
    /// Initialize a streaming [`Xxh32`] hasher with `seed`.
    pub const fn new(seed: u32) Xxh32 {
        return Xxh32 {
            v1: seed.wrapping_add(XXH32_P1).wrapping_add(XXH32_P2),
            v2: seed.wrapping_add(XXH32_P2),
            v3: seed,
            v4: seed.wrapping_sub(XXH32_P1),
            total_len: 0,
            buf: [0; 16],
            buf_len: 0,
        };
    }

    /// Feed `data` into the streaming hasher.
    pub const fn update(self: &mut Xxh32, data: []u8) {
        let n = data.len();
        if n == 0 {
            return;
        }
        self.total_len = self.total_len.wrapping_add(n as u64);
        let p = data.as_ptr();
        let mut i: usize = 0;

        if self.buf_len + n < 16 {
            while i < n {
                self.buf[self.buf_len] = unsafe *(p + i);
                self.buf_len = self.buf_len.wrapping_add(1);
                i = i.wrapping_add(1);
            }
            return;
        }

        if self.buf_len != 0 {
            while self.buf_len < 16 {
                self.buf[self.buf_len] = unsafe *(p + i);
                self.buf_len = self.buf_len.wrapping_add(1);
                i = i.wrapping_add(1);
            }
            self.v1 = xxh32_round(self.v1, endian::read_le::<u32>(self.buf, 0));
            self.v2 = xxh32_round(self.v2, endian::read_le::<u32>(self.buf, 4));
            self.v3 = xxh32_round(self.v3, endian::read_le::<u32>(self.buf, 8));
            self.v4 = xxh32_round(self.v4, endian::read_le::<u32>(self.buf, 12));
            self.buf_len = 0;
        }

        if i + 16 <= n {
            let cur0 = unsafe {
                p + i
            };
            let u1 = self.v1.wrapping_add(read_le_u32_ptr(cur0).wrapping_mul(XXH32_P2)).rotate_left(13);
            let u2 = self.v2.wrapping_add(
                read_le_u32_ptr(
                    unsafe {
                        cur0 + 4
                    },
                ).wrapping_mul(XXH32_P2),
            ).rotate_left(13);
            let u3 = self.v3.wrapping_add(
                read_le_u32_ptr(
                    unsafe {
                        cur0 + 8
                    },
                ).wrapping_mul(XXH32_P2),
            ).rotate_left(13);
            let u4 = self.v4.wrapping_add(
                read_le_u32_ptr(
                    unsafe {
                        cur0 + 12
                    },
                ).wrapping_mul(XXH32_P2),
            ).rotate_left(13);
            let (v1, v2, v3, v4, next_cur) = xxh32_stripes_from(
                u1,
                u2,
                u3,
                u4,
                unsafe {
                    cur0 + 16
                },
                unsafe {
                    p + n
                },
            );
            self.v1 = v1;
            self.v2 = v2;
            self.v3 = v3;
            self.v4 = v4;
            i = unsafe {
                (next_cur - p) as usize
            };
        }

        while i < n {
            self.buf[self.buf_len] = unsafe *(p + i);
            self.buf_len = self.buf_len.wrapping_add(1);
            i = i.wrapping_add(1);
        }
    }

    /// Finalize and return the 32-bit digest without consuming `self`.
    pub const fn digest(self: &Xxh32) u32 {
        let mut h = if self.total_len >= 16 {
            self.v1.rotate_left(1).wrapping_add(self.v2.rotate_left(7)).wrapping_add(self.v3.rotate_left(12)).wrapping_add(
                self.v4.rotate_left(18),
            )
        } else {
            self.v3.wrapping_add(XXH32_P5)
        };
        h = h.wrapping_add(self.total_len as u32);
        let mut i: usize = 0;
        while i + 4 <= self.buf_len {
            h = h.wrapping_add(endian::read_le::<u32>(self.buf, i).wrapping_mul(XXH32_P3)).rotate_left(17).wrapping_mul(
                XXH32_P4,
            );
            i = i.wrapping_add(4);
        }
        while i < self.buf_len {
            let b: u32 = self.buf[i];
            h = h.wrapping_add(b.wrapping_mul(XXH32_P5)).rotate_left(11).wrapping_mul(XXH32_P1);
            i = i.wrapping_add(1);
        }
        return xxh32_avalanche(h);
    }
}

// ============================================================================
// XXH64 (RFC 8878 Zstandard content checksum): 4-lane software-pipelined kernel.
// ============================================================================

const XXH64_P1: u64 = 0x9E3779B185EBCA87;
const XXH64_P2: u64 = 0xC2B2AE3D27D4EB4F;
const XXH64_P3: u64 = 0x165667B19E3779F9;
const XXH64_P4: u64 = 0x85EBCA77C2B2AE63;
const XXH64_P5: u64 = 0x27D4EB2F165667C5;

@always_inline
const fn xxh64_round(acc: u64, input: u64) u64 {
    return acc.wrapping_add(input.wrapping_mul(XXH64_P2)).rotate_left(31).wrapping_mul(XXH64_P1);
}

@always_inline
const fn xxh64_merge_round(acc: u64, val: u64) u64 {
    return (acc ^ xxh64_round(0, val)).wrapping_mul(XXH64_P1).wrapping_add(XXH64_P4);
}

@always_inline
const fn xxh64_avalanche(mut h: u64) u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(XXH64_P2);
    h ^= h >> 29;
    h = h.wrapping_mul(XXH64_P3);
    h ^= h >> 32;
    return h;
}

@always_inline
const fn read_le_u64_ptr(p: *const u8) u64 {
    let v = unsafe ptr::read_unaligned::<u64>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

/// Compute the 64-bit XXH64 digest of `data` with initial `seed` (Zstandard uses `seed = 0`).
///
/// Complexity: O(n) time, O(1) space, zero allocations.
///
/// ```superc
/// # import std::compress::checksum;
/// # fn main() i32 {
/// let empty: [u8; 0] = [];
/// assert(checksum::xxh64(0, &empty[0..0]) == 0xEF46DB3751D8E999);
/// # return 0;
/// # }
/// ```
@noinline
pub const fn xxh64(seed: u64, data: []u8) u64 {
    let n = data.len();
    let p = data.as_ptr();
    let mut i: usize = 0;
    let mut h: u64 = 0;

    if n >= 32 {
        // Software-pipeline the `* XXH64_P1` multiply across stripes: carrying pre-P1 `u_k`
        // fuses `u_k * P1 + (lane * P2)` into a single AArch64 `madd`, cutting the loop-carried
        // critical path from 7 cycles to 4 cycles per 32-byte stripe.
        let mut u1 = seed.wrapping_add(XXH64_P1).wrapping_add(XXH64_P2).wrapping_add(
            read_le_u64_ptr(p).wrapping_mul(XXH64_P2),
        ).rotate_left(31);
        let mut u2 = seed.wrapping_add(XXH64_P2).wrapping_add(
            read_le_u64_ptr(
                unsafe {
                    p + 8
                },
            ).wrapping_mul(XXH64_P2),
        ).rotate_left(31);
        let mut u3 = seed.wrapping_add(
            read_le_u64_ptr(
                unsafe {
                    p + 16
                },
            ).wrapping_mul(XXH64_P2),
        ).rotate_left(31);
        let mut u4 = seed.wrapping_sub(XXH64_P1).wrapping_add(
            read_le_u64_ptr(
                unsafe {
                    p + 24
                },
            ).wrapping_mul(XXH64_P2),
        ).rotate_left(31);
        let mut cur = unsafe {
            p + 32
        };
        if n >= 96 {
            let end64 = unsafe {
                p + n.wrapping_sub(64)
            };
            while cur <= end64 {
                let m0 = read_le_u64_ptr(cur).wrapping_mul(XXH64_P2);
                let m1 = read_le_u64_ptr(
                    unsafe {
                        cur + 8
                    },
                ).wrapping_mul(XXH64_P2);
                let m2 = read_le_u64_ptr(
                    unsafe {
                        cur + 16
                    },
                ).wrapping_mul(XXH64_P2);
                let m3 = read_le_u64_ptr(
                    unsafe {
                        cur + 24
                    },
                ).wrapping_mul(XXH64_P2);
                u1 = u1.wrapping_mul(XXH64_P1).wrapping_add(m0).rotate_left(31);
                u2 = u2.wrapping_mul(XXH64_P1).wrapping_add(m1).rotate_left(31);
                u3 = u3.wrapping_mul(XXH64_P1).wrapping_add(m2).rotate_left(31);
                u4 = u4.wrapping_mul(XXH64_P1).wrapping_add(m3).rotate_left(31);
                let m4 = read_le_u64_ptr(
                    unsafe {
                        cur + 32
                    },
                ).wrapping_mul(XXH64_P2);
                let m5 = read_le_u64_ptr(
                    unsafe {
                        cur + 40
                    },
                ).wrapping_mul(XXH64_P2);
                let m6 = read_le_u64_ptr(
                    unsafe {
                        cur + 48
                    },
                ).wrapping_mul(XXH64_P2);
                let m7 = read_le_u64_ptr(
                    unsafe {
                        cur + 56
                    },
                ).wrapping_mul(XXH64_P2);
                u1 = u1.wrapping_mul(XXH64_P1).wrapping_add(m4).rotate_left(31);
                u2 = u2.wrapping_mul(XXH64_P1).wrapping_add(m5).rotate_left(31);
                u3 = u3.wrapping_mul(XXH64_P1).wrapping_add(m6).rotate_left(31);
                u4 = u4.wrapping_mul(XXH64_P1).wrapping_add(m7).rotate_left(31);
                cur = unsafe {
                    cur + 64
                };
            }
        }
        let end32 = unsafe {
            p + n.wrapping_sub(32)
        };
        while cur <= end32 {
            let m0 = read_le_u64_ptr(cur).wrapping_mul(XXH64_P2);
            let m1 = read_le_u64_ptr(
                unsafe {
                    cur + 8
                },
            ).wrapping_mul(XXH64_P2);
            let m2 = read_le_u64_ptr(
                unsafe {
                    cur + 16
                },
            ).wrapping_mul(XXH64_P2);
            let m3 = read_le_u64_ptr(
                unsafe {
                    cur + 24
                },
            ).wrapping_mul(XXH64_P2);
            u1 = u1.wrapping_mul(XXH64_P1).wrapping_add(m0).rotate_left(31);
            u2 = u2.wrapping_mul(XXH64_P1).wrapping_add(m1).rotate_left(31);
            u3 = u3.wrapping_mul(XXH64_P1).wrapping_add(m2).rotate_left(31);
            u4 = u4.wrapping_mul(XXH64_P1).wrapping_add(m3).rotate_left(31);
            cur = unsafe {
                cur + 32
            };
        }
        let v1 = u1.wrapping_mul(XXH64_P1);
        let v2 = u2.wrapping_mul(XXH64_P1);
        let v3 = u3.wrapping_mul(XXH64_P1);
        let v4 = u4.wrapping_mul(XXH64_P1);
        i = unsafe {
            (cur - p) as usize
        };
        h = v1.rotate_left(1).wrapping_add(v2.rotate_left(7)).wrapping_add(v3.rotate_left(12)).wrapping_add(
            v4.rotate_left(18),
        );
        h = xxh64_merge_round(h, v1);
        h = xxh64_merge_round(h, v2);
        h = xxh64_merge_round(h, v3);
        h = xxh64_merge_round(h, v4);
    } else {
        h = seed.wrapping_add(XXH64_P5);
    }

    h = h.wrapping_add(n as u64);
    while i + 8 <= n {
        let k1 = xxh64_round(
            0,
            read_le_u64_ptr(
                unsafe {
                    p + i
                },
            ),
        );
        h = (h ^ k1).rotate_left(27).wrapping_mul(XXH64_P1).wrapping_add(XXH64_P4);
        i = i.wrapping_add(8);
    }
    if i + 4 <= n {
        let k1: u64 = read_le_u32_ptr(
            unsafe {
                p + i
            },
        );
        h = (h ^ k1.wrapping_mul(XXH64_P1)).rotate_left(23).wrapping_mul(XXH64_P2).wrapping_add(XXH64_P3);
        i = i.wrapping_add(4);
    }
    while i < n {
        let b: u64 = unsafe *(p + i);
        h = (h ^ b.wrapping_mul(XXH64_P5)).rotate_left(11).wrapping_mul(XXH64_P1);
        i = i.wrapping_add(1);
    }
    return xxh64_avalanche(h);
}

/// Streaming 64-bit XXH64 hasher matching [`xxh64`] for any chunking of the input.
@derive(Copy)
pub struct Xxh64 {
    v1: u64,
    v2: u64,
    v3: u64,
    v4: u64,
    total_len: u64,
    buf: [u8; 32],
    buf_len: usize,
}

extend Xxh64 {
    /// Initialize a streaming [`Xxh64`] hasher with `seed`.
    pub const fn new(seed: u64) Xxh64 {
        return Xxh64 {
            v1: seed.wrapping_add(XXH64_P1).wrapping_add(XXH64_P2),
            v2: seed.wrapping_add(XXH64_P2),
            v3: seed,
            v4: seed.wrapping_sub(XXH64_P1),
            total_len: 0,
            buf: [0; 32],
            buf_len: 0,
        };
    }

    /// Feed `data` into the streaming hasher.
    pub const fn update(self: &mut Xxh64, data: []u8) {
        let n = data.len();
        if n == 0 {
            return;
        }
        self.total_len = self.total_len.wrapping_add(n as u64);
        let p = data.as_ptr();
        let mut i: usize = 0;

        if self.buf_len + n < 32 {
            while i < n {
                self.buf[self.buf_len] = unsafe *(p + i);
                self.buf_len = self.buf_len.wrapping_add(1);
                i = i.wrapping_add(1);
            }
            return;
        }

        if self.buf_len != 0 {
            while self.buf_len < 32 {
                self.buf[self.buf_len] = unsafe *(p + i);
                self.buf_len = self.buf_len.wrapping_add(1);
                i = i.wrapping_add(1);
            }
            self.v1 = xxh64_round(self.v1, endian::read_le::<u64>(self.buf, 0));
            self.v2 = xxh64_round(self.v2, endian::read_le::<u64>(self.buf, 8));
            self.v3 = xxh64_round(self.v3, endian::read_le::<u64>(self.buf, 16));
            self.v4 = xxh64_round(self.v4, endian::read_le::<u64>(self.buf, 24));
            self.buf_len = 0;
        }

        if i + 32 <= n {
            let mut u1 = self.v1.wrapping_add(
                read_le_u64_ptr(
                    unsafe {
                        p + i
                    },
                ).wrapping_mul(XXH64_P2),
            ).rotate_left(31);
            let mut u2 = self.v2.wrapping_add(
                read_le_u64_ptr(
                    unsafe {
                        p + i.wrapping_add(8)
                    },
                ).wrapping_mul(XXH64_P2),
            ).rotate_left(31);
            let mut u3 = self.v3.wrapping_add(
                read_le_u64_ptr(
                    unsafe {
                        p + i.wrapping_add(16)
                    },
                ).wrapping_mul(XXH64_P2),
            ).rotate_left(31);
            let mut u4 = self.v4.wrapping_add(
                read_le_u64_ptr(
                    unsafe {
                        p + i.wrapping_add(24)
                    },
                ).wrapping_mul(XXH64_P2),
            ).rotate_left(31);
            i = i.wrapping_add(32);
            while i + 32 <= n {
                let m0 = read_le_u64_ptr(
                    unsafe {
                        p + i
                    },
                ).wrapping_mul(XXH64_P2);
                let m1 = read_le_u64_ptr(
                    unsafe {
                        p + i.wrapping_add(8)
                    },
                ).wrapping_mul(XXH64_P2);
                let m2 = read_le_u64_ptr(
                    unsafe {
                        p + i.wrapping_add(16)
                    },
                ).wrapping_mul(XXH64_P2);
                let m3 = read_le_u64_ptr(
                    unsafe {
                        p + i.wrapping_add(24)
                    },
                ).wrapping_mul(XXH64_P2);
                u1 = u1.wrapping_mul(XXH64_P1).wrapping_add(m0).rotate_left(31);
                u2 = u2.wrapping_mul(XXH64_P1).wrapping_add(m1).rotate_left(31);
                u3 = u3.wrapping_mul(XXH64_P1).wrapping_add(m2).rotate_left(31);
                u4 = u4.wrapping_mul(XXH64_P1).wrapping_add(m3).rotate_left(31);
                i = i.wrapping_add(32);
            }
            self.v1 = u1.wrapping_mul(XXH64_P1);
            self.v2 = u2.wrapping_mul(XXH64_P1);
            self.v3 = u3.wrapping_mul(XXH64_P1);
            self.v4 = u4.wrapping_mul(XXH64_P1);
        }

        while i < n {
            self.buf[self.buf_len] = unsafe *(p + i);
            self.buf_len = self.buf_len.wrapping_add(1);
            i = i.wrapping_add(1);
        }
    }

    /// Finalize and return the 64-bit digest without consuming `self`.
    pub const fn digest(self: &Xxh64) u64 {
        let mut h = if self.total_len >= 32 {
            let mut acc = self.v1.rotate_left(1).wrapping_add(self.v2.rotate_left(7)).wrapping_add(
                self.v3.rotate_left(12),
            ).wrapping_add(self.v4.rotate_left(18));
            acc = xxh64_merge_round(acc, self.v1);
            acc = xxh64_merge_round(acc, self.v2);
            acc = xxh64_merge_round(acc, self.v3);
            xxh64_merge_round(acc, self.v4)
        } else {
            self.v3.wrapping_add(XXH64_P5)
        };
        h = h.wrapping_add(self.total_len);
        let mut i: usize = 0;
        while i + 8 <= self.buf_len {
            let k1 = xxh64_round(0, endian::read_le::<u64>(self.buf, i));
            h = (h ^ k1).rotate_left(27).wrapping_mul(XXH64_P1).wrapping_add(XXH64_P4);
            i = i.wrapping_add(8);
        }
        if i + 4 <= self.buf_len {
            let k1: u64 = endian::read_le::<u32>(self.buf, i);
            h = (h ^ k1.wrapping_mul(XXH64_P1)).rotate_left(23).wrapping_mul(XXH64_P2).wrapping_add(XXH64_P3);
            i = i.wrapping_add(4);
        }
        while i < self.buf_len {
            let b: u64 = self.buf[i];
            h = (h ^ b.wrapping_mul(XXH64_P5)).rotate_left(11).wrapping_mul(XXH64_P1);
            i = i.wrapping_add(1);
        }
        return xxh64_avalanche(h);
    }
}
