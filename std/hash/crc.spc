// Hardware-accelerated CRC-32C (Castagnoli, polynomial 0x1EDC6F41) and IEEE CRC-32
// (polynomial 0x04C11DB7, reflected 0xEDB88320), both pre/post-inverted.
// Dispatches at runtime to 3-way parallel SSE4.2+PCLMULQDQ / 4-way PCLMULQDQ (x86_64),
// 3-way FEAT_CRC32+FEAT_PMULL (aarch64), single-stream hardware CRC32, or lookup-table fallback.
// Every path produces identical checksums matching RFC 3720 (CRC-32C) and RFC 1952 (IEEE CRC-32).
import std::cpu;
import std::cpu::detect as detect;
import std::mem::ptr;
import immintrin;
import arm_neon;

@arch(aarch64)
extern "C" {
    fn vmull_p64_v(a: arm_neon::uint64x2_t, b: arm_neon::uint64x2_t) arm_neon::uint64x2_t;
    fn vmull_high_p64_v(a: arm_neon::uint64x2_t, b: arm_neon::uint64x2_t) arm_neon::uint64x2_t;
}

/// Compute the incremental IEEE 802.3 CRC-32 checksum (ISO 3309 / RFC 1952) of `data` continued from `crc`.
///
/// Note: pass `0` to start a new checksum; incremental calls satisfy
/// `crc32(crc32(0, a), b) == crc32(0, a ++ b)`.
/// Complexity: O(n) time, O(1) space, zero allocations.
///
/// ```superc
/// # import std::hash::crc;
/// # fn main() i32 {
/// let data: [u8; 9] = [b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'];
/// assert(crc::crc32(0, &data[0..9]) == 0xCBF43926);
/// let part = crc::crc32(0, &data[0..4]);
/// assert(crc::crc32(part, &data[4..9]) == 0xCBF43926);
/// # return 0;
/// # }
/// ```
pub fn crc32(crc: u32, data: []u8) u32 {
    return ~crc32_on(~crc, data);
}

/// Compute the incremental CRC-32C (Castagnoli) checksum of `data` continued from `crc`.
///
/// Note: pass `0` to start a new checksum; incremental calls satisfy
/// `crc32c(crc32c(0, a), b) == crc32c(0, a ++ b)`.
/// Complexity: O(n) time, O(1) space, zero allocations.
///
/// ```superc
/// # import std::hash::crc;
/// # fn main() i32 {
/// let data: [u8; 9] = [b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'];
/// assert(crc::crc32c(0, &data[0..9]) == 0xE3069283);
/// let part = crc::crc32c(0, &data[0..4]);
/// assert(crc::crc32c(part, &data[4..9]) == 0xE3069283);
/// # return 0;
/// # }
/// ```
pub fn crc32c(crc: u32, data: []u8) u32 {
    return ~crc32c_on(~crc, data);
}

// Reflected Castagnoli polynomial (0x82F63B78) byte-step lookup table.
const TABLE: [u32; 256] = table();

const fn table() [u32; 256] {
    let mut t: [u32; 256] = [0; 256];
    for i in 0..256usize {
        let mut c = i as u32;
        for _ in 0..8 {
            c = if (c & 1) != 0 {
                c >> 1 ^ 0x82F63B78
            } else {
                c >> 1
            };
        }
        t[i] = c;
    }
    return t;
}

// Carry-less fold constant advancing a 32-bit CRC-32C state by `bytes` zero bytes (`bytes >= 5`).
const fn shift_const(bytes: usize) u32 {
    let mut c: u32 = 1u32 << 31;
    let steps = bytes * 8 - 33;
    for _ in 0..steps {
        c = if (c & 1) != 0 {
            c >> 1 ^ 0x82F63B78
        } else {
            c >> 1
        };
    }
    return c;
}

const CHUNK_LG: usize = 1024;
const CHUNK_SM: usize = 128;
const K_LG_1: u64 = shift_const(CHUNK_LG);
const K_LG_2: u64 = shift_const(CHUNK_LG * 2);
const K_SM_1: u64 = shift_const(CHUNK_SM);
const K_SM_2: u64 = shift_const(CHUNK_SM * 2);

const fn crc32c_table(c0: u32, data: []u8) u32 {
    let mut c = c0;
    for i in 0..data.len() {
        c = TABLE[((c ^ data[i] as u32) & 0xFF) as usize] ^ c >> 8;
    }
    return c;
}

@arch(x86_64)
fn crc32c_on(c: u32, data: []u8) u32 {
    let both = 1u64 << cpu::Feature::Sse42 as u64 | 1u64 << cpu::Feature::Pclmulqdq as u64;
    if (TARGET_FEATURES[0] & both) == both {
        return unsafe crc32c_sse42_pclmul(c, data);
    }
    let f = detect::features();
    if f.has(cpu::Feature::Sse42) {
        if f.has(cpu::Feature::Pclmulqdq) {
            return unsafe crc32c_sse42_pclmul(c, data);
        }
        return unsafe crc32c_sse42(c, data);
    }
    return crc32c_table(c, data);
}

@arch(aarch64)
fn crc32c_on(c: u32, data: []u8) u32 {
    let both = 1u64 << cpu::Feature::Crc as u64 | 1u64 << cpu::Feature::Pmull as u64;
    if (TARGET_FEATURES[0] & both) == both {
        return unsafe crc32c_crc_pmull(c, data);
    }
    let f = detect::features();
    if f.has(cpu::Feature::Crc) {
        if f.has(cpu::Feature::Pmull) {
            return unsafe crc32c_crc_pmull(c, data);
        }
        return unsafe crc32c_crc(c, data);
    }
    return crc32c_table(c, data);
}

@arch(wasm32)
fn crc32c_on(c: u32, data: []u8) u32 {
    return crc32c_table(c, data);
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse42])
fn crc32c_sse42(c0: u32, data: []u8) u32 {
    let n = data.len();
    let mut c = c0 as u64;
    let mut i: usize = 0;
    while i + 8 <= n {
        c = immintrin::_mm_crc32_u64(c, unsafe ptr::read_unaligned::<u64>(data.ptr + i));
        i += 8;
    }
    let mut w = c as u32;
    while i < n {
        w = immintrin::_mm_crc32_u8(w, data[i]);
        i += 1;
    }
    return w;
}

@always_inline
@arch(x86_64)
@target_feature([cpu::Feature::Sse42, cpu::Feature::Pclmulqdq])
fn fold3_x64(c0: u64, c1: u64, c2: u64, k2: u64, k1: u64) u64 {
    let v = immintrin::_mm_set_epi64x(c1 as i64, c0 as i64);
    let k = immintrin::_mm_set_epi64x(k1 as i64, k2 as i64);
    let p0 = unsafe immintrin::_mm_clmulepi64_si128(v, k, 0x00);
    let p1 = unsafe immintrin::_mm_clmulepi64_si128(v, k, 0x11);
    let lo = immintrin::_mm_cvtsi128_si64(immintrin::_mm_xor_si128(p0, p1)) as u64;
    return immintrin::_mm_crc32_u64(0, lo) ^ c2;
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse42, cpu::Feature::Pclmulqdq])
fn crc32c_sse42_pclmul(c0: u32, data: []u8) u32 {
    let n = data.len();
    let mut c = c0 as u64;
    let mut i: usize = 0;
    while i + CHUNK_LG * 3 <= n {
        let mut s0 = c;
        let mut s1: u64 = 0;
        let mut s2: u64 = 0;
        let p0 = unsafe {
            data.ptr + i
        };
        let p1 = unsafe {
            p0 + CHUNK_LG
        };
        let p2 = unsafe {
            p1 + CHUNK_LG
        };
        let mut j: usize = 0;
        while j < CHUNK_LG {
            s0 = immintrin::_mm_crc32_u64(s0, unsafe ptr::read_unaligned::<u64>(p0 + j));
            s1 = immintrin::_mm_crc32_u64(s1, unsafe ptr::read_unaligned::<u64>(p1 + j));
            s2 = immintrin::_mm_crc32_u64(s2, unsafe ptr::read_unaligned::<u64>(p2 + j));
            j += 8;
        }
        c = fold3_x64(s0, s1, s2, K_LG_2, K_LG_1);
        i += CHUNK_LG * 3;
    }
    while i + CHUNK_SM * 3 <= n {
        let mut s0 = c;
        let mut s1: u64 = 0;
        let mut s2: u64 = 0;
        let p0 = unsafe {
            data.ptr + i
        };
        let p1 = unsafe {
            p0 + CHUNK_SM
        };
        let p2 = unsafe {
            p1 + CHUNK_SM
        };
        let mut j: usize = 0;
        while j < CHUNK_SM {
            s0 = immintrin::_mm_crc32_u64(s0, unsafe ptr::read_unaligned::<u64>(p0 + j));
            s1 = immintrin::_mm_crc32_u64(s1, unsafe ptr::read_unaligned::<u64>(p1 + j));
            s2 = immintrin::_mm_crc32_u64(s2, unsafe ptr::read_unaligned::<u64>(p2 + j));
            j += 8;
        }
        c = fold3_x64(s0, s1, s2, K_SM_2, K_SM_1);
        i += CHUNK_SM * 3;
    }
    while i + 8 <= n {
        c = immintrin::_mm_crc32_u64(c, unsafe ptr::read_unaligned::<u64>(data.ptr + i));
        i += 8;
    }
    let mut w = c as u32;
    while i < n {
        w = immintrin::_mm_crc32_u8(w, data[i]);
        i += 1;
    }
    return w;
}

@arch(aarch64)
@target_feature([cpu::Feature::Crc])
fn crc32c_crc(c0: u32, data: []u8) u32 {
    let n = data.len();
    let mut c = c0;
    let mut i: usize = 0;
    while i + 8 <= n {
        c = arm_neon::__crc32cd(c, unsafe ptr::read_unaligned::<u64>(data.ptr + i));
        i += 8;
    }
    while i < n {
        c = arm_neon::__crc32cb(c, data[i]);
        i += 1;
    }
    return c;
}

@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull])
fn crc32c_crc_pmull(c0: u32, data: []u8) u32 {
    let n = data.len();
    let mut c = c0;
    let mut i: usize = 0;
    while i + CHUNK_LG * 3 <= n {
        let mut s0 = c;
        let mut s1: u32 = 0;
        let mut s2: u32 = 0;
        let p0 = unsafe {
            data.ptr + i
        };
        let p1 = unsafe {
            p0 + CHUNK_LG
        };
        let p2 = unsafe {
            p1 + CHUNK_LG
        };
        let mut j: usize = 0;
        while j < CHUNK_LG {
            s0 = arm_neon::__crc32cd(s0, unsafe ptr::read_unaligned::<u64>(p0 + j));
            s1 = arm_neon::__crc32cd(s1, unsafe ptr::read_unaligned::<u64>(p1 + j));
            s2 = arm_neon::__crc32cd(s2, unsafe ptr::read_unaligned::<u64>(p2 + j));
            j += 8;
        }
        let p = (arm_neon::vmull_p64(s0, K_LG_2) ^ arm_neon::vmull_p64(s1, K_LG_1)) as u64;
        c = arm_neon::__crc32cd(0, p) ^ s2;
        i += CHUNK_LG * 3;
    }
    while i + CHUNK_SM * 3 <= n {
        let mut s0 = c;
        let mut s1: u32 = 0;
        let mut s2: u32 = 0;
        let p0 = unsafe {
            data.ptr + i
        };
        let p1 = unsafe {
            p0 + CHUNK_SM
        };
        let p2 = unsafe {
            p1 + CHUNK_SM
        };
        let mut j: usize = 0;
        while j < CHUNK_SM {
            s0 = arm_neon::__crc32cd(s0, unsafe ptr::read_unaligned::<u64>(p0 + j));
            s1 = arm_neon::__crc32cd(s1, unsafe ptr::read_unaligned::<u64>(p1 + j));
            s2 = arm_neon::__crc32cd(s2, unsafe ptr::read_unaligned::<u64>(p2 + j));
            j += 8;
        }
        let p = (arm_neon::vmull_p64(s0, K_SM_2) ^ arm_neon::vmull_p64(s1, K_SM_1)) as u64;
        c = arm_neon::__crc32cd(0, p) ^ s2;
        i += CHUNK_SM * 3;
    }
    while i + 8 <= n {
        c = arm_neon::__crc32cd(c, unsafe ptr::read_unaligned::<u64>(data.ptr + i));
        i += 8;
    }
    while i < n {
        c = arm_neon::__crc32cb(c, data[i]);
        i += 1;
    }
    return c;
}

// ============================================================================
// IEEE 802.3 CRC-32 (reflected polynomial 0xEDB88320).
// ============================================================================

const IEEE_TABLE8: [[u32; 256]; 8] = ieee_table8();

const fn ieee_table8() [[u32; 256]; 8] {
    let mut t: [[u32; 256]; 8] = [[0; 256]; 8];
    for i in 0..256usize {
        let mut c = i as u32;
        for _ in 0..8 {
            c = if (c & 1) != 0 {
                c >> 1 ^ 0xEDB88320
            } else {
                c >> 1
            };
        }
        t[0][i] = c;
    }
    for k in 1..8usize {
        for i in 0..256usize {
            let prev = t[k - 1][i];
            t[k][i] = t[0][(prev & 0xFF) as usize] ^ prev >> 8;
        }
    }
    return t;
}

// Slice-by-8 IEEE CRC-32 fallback (portable across little-endian and big-endian targets).
const fn crc32_table8(c0: u32, data: []u8) u32 {
    let n = data.len();
    let p = data.as_ptr();
    let mut c = c0;
    let mut i: usize = 0;
    while i + 8 <= n {
        let mut lo = unsafe ptr::read_unaligned::<u32>(p + i);
        let mut hi = unsafe ptr::read_unaligned::<u32>(p + i + 4);
        if ENDIAN == Endian::Big {
            lo = lo.swap_bytes();
            hi = hi.swap_bytes();
        }
        c ^= lo;
        c = IEEE_TABLE8[7][(c & 0xFF) as usize] ^ IEEE_TABLE8[6][(c >> 8 & 0xFF) as usize] ^ IEEE_TABLE8[5][(c >> 16 & 0xFF) as usize] ^ IEEE_TABLE8[4][(c >> 24) as usize] ^ IEEE_TABLE8[3][(hi & 0xFF) as usize] ^ IEEE_TABLE8[2][(hi >> 8 & 0xFF) as usize] ^ IEEE_TABLE8[1][(hi >> 16 & 0xFF) as usize] ^ IEEE_TABLE8[0][(hi >> 24) as usize];
        i += 8;
    }
    while i < n {
        c = IEEE_TABLE8[0][((c ^ (unsafe *(p + i)) as u32) & 0xFF) as usize] ^ c >> 8;
        i += 1;
    }
    return c;
}

@arch(x86_64)
fn crc32_on(c: u32, data: []u8) u32 {
    if data.len() < 64 {
        return crc32_table8(c, data);
    }
    let need = 1u64 << cpu::Feature::Pclmulqdq as u64 | 1u64 << cpu::Feature::Sse41 as u64;
    if (TARGET_FEATURES[0] & need) == need {
        return unsafe crc32_pclmul_x64(c, data);
    }
    let f = detect::features();
    if f.has(cpu::Feature::Pclmulqdq) && f.has(cpu::Feature::Sse41) {
        return unsafe crc32_pclmul_x64(c, data);
    }
    return crc32_table8(c, data);
}

// Intel 4-way 128-bit PCLMULQDQ folding + Barrett reduction for IEEE CRC-32 (Gopal et al. 2009).
@noinline
@arch(x86_64)
@target_feature([cpu::Feature::Sse41, cpu::Feature::Pclmulqdq])
fn crc32_pclmul_x64(c0: u32, data: []u8) u32 {
    let n = data.len();
    let p = data.as_ptr();
    let k512 = immintrin::_mm_set_epi64x(0x1C6E41596i64, 0x154442BD4i64);
    let k128 = immintrin::_mm_set_epi64x(0x0CCAA009Ei64, 0x1751997D0i64);
    let k64 = immintrin::_mm_set_epi64x(0x163CD6124i64, 0x0CCAA009Ei64);
    let kbar = immintrin::_mm_set_epi64x(0x1DB710641i64, 0x1F7011641i64);

    let mut x0 = immintrin::_mm_xor_si128(
        unsafe immintrin::_mm_loadu_si128(p as *const immintrin::__m128i_u),
        immintrin::_mm_cvtsi32_si128(c0 as i32),
    );
    let mut x1 = unsafe immintrin::_mm_loadu_si128((p + 16) as *const immintrin::__m128i_u);
    let mut x2 = unsafe immintrin::_mm_loadu_si128((p + 32) as *const immintrin::__m128i_u);
    let mut x3 = unsafe immintrin::_mm_loadu_si128((p + 48) as *const immintrin::__m128i_u);
    let mut i: usize = 64;

    while i + 64 <= n {
        let a0 = unsafe immintrin::_mm_clmulepi64_si128(x0, k512, 0x00);
        let b0 = unsafe immintrin::_mm_clmulepi64_si128(x0, k512, 0x11);
        x0 = immintrin::_mm_xor_si128(
            immintrin::_mm_xor_si128(a0, b0),
            unsafe immintrin::_mm_loadu_si128((p + i) as *const immintrin::__m128i_u),
        );
        let a1 = unsafe immintrin::_mm_clmulepi64_si128(x1, k512, 0x00);
        let b1 = unsafe immintrin::_mm_clmulepi64_si128(x1, k512, 0x11);
        x1 = immintrin::_mm_xor_si128(
            immintrin::_mm_xor_si128(a1, b1),
            unsafe immintrin::_mm_loadu_si128((p + i + 16) as *const immintrin::__m128i_u),
        );
        let a2 = unsafe immintrin::_mm_clmulepi64_si128(x2, k512, 0x00);
        let b2 = unsafe immintrin::_mm_clmulepi64_si128(x2, k512, 0x11);
        x2 = immintrin::_mm_xor_si128(
            immintrin::_mm_xor_si128(a2, b2),
            unsafe immintrin::_mm_loadu_si128((p + i + 32) as *const immintrin::__m128i_u),
        );
        let a3 = unsafe immintrin::_mm_clmulepi64_si128(x3, k512, 0x00);
        let b3 = unsafe immintrin::_mm_clmulepi64_si128(x3, k512, 0x11);
        x3 = immintrin::_mm_xor_si128(
            immintrin::_mm_xor_si128(a3, b3),
            unsafe immintrin::_mm_loadu_si128((p + i + 48) as *const immintrin::__m128i_u),
        );
        i += 64;
    }

    // Fold 4 vectors -> 1 vector.
    let mut x = immintrin::_mm_xor_si128(
        immintrin::_mm_xor_si128(
            unsafe immintrin::_mm_clmulepi64_si128(x0, k128, 0x00),
            unsafe immintrin::_mm_clmulepi64_si128(x0, k128, 0x11),
        ),
        x1,
    );
    x = immintrin::_mm_xor_si128(
        immintrin::_mm_xor_si128(
            unsafe immintrin::_mm_clmulepi64_si128(x, k128, 0x00),
            unsafe immintrin::_mm_clmulepi64_si128(x, k128, 0x11),
        ),
        x2,
    );
    x = immintrin::_mm_xor_si128(
        immintrin::_mm_xor_si128(
            unsafe immintrin::_mm_clmulepi64_si128(x, k128, 0x00),
            unsafe immintrin::_mm_clmulepi64_si128(x, k128, 0x11),
        ),
        x3,
    );
    while i + 16 <= n {
        x = immintrin::_mm_xor_si128(
            immintrin::_mm_xor_si128(
                unsafe immintrin::_mm_clmulepi64_si128(x, k128, 0x00),
                unsafe immintrin::_mm_clmulepi64_si128(x, k128, 0x11),
            ),
            unsafe immintrin::_mm_loadu_si128((p + i) as *const immintrin::__m128i_u),
        );
        i += 16;
    }

    // Fold 128 -> 64 -> 32 bits via Barrett reduction.
    let hi64 = immintrin::_mm_unpackhi_epi64(x, immintrin::_mm_setzero_si128());
    let t1 = immintrin::_mm_xor_si128(unsafe immintrin::_mm_clmulepi64_si128(x, k64, 0x00), hi64);
    let mask32 = immintrin::_mm_set_epi32(0, 0, 0, -1);
    let t1_lo32 = immintrin::_mm_and_si128(t1, mask32);
    let t1_hi = immintrin::_mm_and_si128(
        immintrin::_mm_shuffle_epi32(t1, 0x39),
        immintrin::_mm_set_epi32(0, -1, -1, -1),
    );
    let t2 = immintrin::_mm_xor_si128(unsafe immintrin::_mm_clmulepi64_si128(t1_lo32, k64, 0x10), t1_hi);
    let q = immintrin::_mm_and_si128(
        unsafe immintrin::_mm_clmulepi64_si128(immintrin::_mm_and_si128(t2, mask32), kbar, 0x00),
        mask32,
    );
    let r = immintrin::_mm_xor_si128(t2, unsafe immintrin::_mm_clmulepi64_si128(q, kbar, 0x10));
    let mut c = (immintrin::_mm_cvtsi128_si64(r) as u64 >> 32) as u32;
    while i < n {
        c = IEEE_TABLE8[0][((c ^ (unsafe *(p + i)) as u32) & 0xFF) as usize] ^ c >> 8;
        i += 1;
    }
    return c;
}

@arch(aarch64)
fn crc32_on(c: u32, data: []u8) u32 {
    let all3 = 1u64 << cpu::Feature::Crc as u64 | 1u64 << cpu::Feature::Pmull as u64 | 1u64 << cpu::Feature::Sha3 as u64;
    if (TARGET_FEATURES[0] & all3) == all3 {
        return unsafe crc32_pmull_eor3_a64(c, data);
    }
    let both = 1u64 << cpu::Feature::Crc as u64 | 1u64 << cpu::Feature::Pmull as u64;
    if (TARGET_FEATURES[0] & both) == both {
        if detect::has(cpu::Feature::Sha3) {
            return unsafe crc32_pmull_eor3_a64(c, data);
        }
        return unsafe crc32_pmull_a64(c, data);
    }
    let f = detect::features();
    if f.has(cpu::Feature::Crc) {
        if f.has(cpu::Feature::Pmull) {
            if f.has(cpu::Feature::Sha3) {
                return unsafe crc32_pmull_eor3_a64(c, data);
            }
            return unsafe crc32_pmull_a64(c, data);
        }
        return unsafe crc32_crc(c, data);
    }
    return crc32_table8(c, data);
}

@arch(wasm32)
fn crc32_on(c: u32, data: []u8) u32 {
    return crc32_table8(c, data);
}

@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Crc])
fn crc32_crc(c0: u32, data: []u8) u32 {
    let n = data.len();
    let p = data.as_ptr();
    let mut c = c0;
    let mut i: usize = 0;
    while i + 8 <= n {
        c = arm_neon::__crc32d(c, unsafe ptr::read_unaligned::<u64>(p + i));
        i += 8;
    }
    while i < n {
        c = arm_neon::__crc32b(c, unsafe *(p + i));
        i += 1;
    }
    return c;
}

@always_inline
@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
unsafe fn fold_eor2(x: arm_neon::uint64x2_t, k: arm_neon::uint64x2_t, d: arm_neon::uint64x2_t) arm_neon::uint64x2_t {
    return arm_neon::veorq_u64(arm_neon::veorq_u64(vmull_p64_v(x, k), vmull_high_p64_v(x, k)), d);
}

@always_inline
@arch(aarch64)
@target_feature([cpu::Feature::Pmull, cpu::Feature::Sha3])
unsafe fn fold_eor3(x: arm_neon::uint64x2_t, k: arm_neon::uint64x2_t, d: arm_neon::uint64x2_t) arm_neon::uint64x2_t {
    return arm_neon::vreinterpretq_u64_u8(
        arm_neon::veor3q_u8(
            arm_neon::vreinterpretq_u8_u64(vmull_p64_v(x, k)),
            arm_neon::vreinterpretq_u8_u64(vmull_high_p64_v(x, k)),
            arm_neon::vreinterpretq_u8_u64(d),
        ),
    );
}

@arch(aarch64)
const fn gf2_matrix_times_ieee(mat: [u32; 32], mut vec: u32) u32 {
    let mut sum: u32 = 0;
    let mut idx: usize = 0;
    while vec != 0 {
        if (vec & 1) != 0 {
            sum ^= mat[idx];
        }
        vec >>= 1;
        idx += 1;
    }
    return sum;
}

@arch(aarch64)
const fn gf2_matrix_square_ieee(mat: [u32; 32]) [u32; 32] {
    let mut sq: [u32; 32] = [0; 32];
    for n in 0..32usize {
        sq[n] = gf2_matrix_times_ieee(mat, mat[n]);
    }
    return sq;
}

// Carry-less fold constant advancing a 32-bit IEEE CRC-32 state by `bytes` zero bytes (`bytes >= 5`).
@arch(aarch64)
const fn shift_const_ieee(bytes: usize) u32 {
    let mut mat: [u32; 32] = [0; 32];
    mat[0] = 0xEDB88320u32;
    let mut row: u32 = 1;
    for n in 1..32usize {
        mat[n] = row;
        row <<= 1;
    }
    let mut steps: u64 = bytes as u64 * 8 - 33;
    let mut c: u32 = 1u32 << 31;
    while steps != 0 {
        if (steps & 1) != 0 {
            c = gf2_matrix_times_ieee(mat, c);
        }
        steps >>= 1;
        if steps != 0 {
            mat = gf2_matrix_square_ieee(mat);
        }
    }
    return c;
}

// 64-bit IEEE CRC-32 lane fold constant for `bits` zero-bit shift (`k = x^bits mod P(x) << 1`).
@arch(aarch64)
const fn shift_const_ieee_bits_shl1(bits: usize) u64 {
    let mut r: u64 = 1u64 << 31;
    for _ in 0..bits {
        r = if (r & 1) != 0 {
            r >> 1 ^ 0xEDB88320u64
        } else {
            r >> 1
        };
    }
    return r << 1;
}

@always_inline
@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull])
unsafe fn combine2_ieee_v(a: u32, ka: u64, b: u32, kb: u64) u64 {
    let va_arr: [u64; 2] = [a as u64, b as u64];
    let vk_arr: [u64; 2] = [ka, kb];
    let va = arm_neon::vld1q_u64(&va_arr[0]);
    let vk = arm_neon::vld1q_u64(&vk_arr[0]);
    let p = arm_neon::veorq_u64(vmull_p64_v(va, vk), vmull_high_p64_v(va, vk));
    let mut out_arr: [u64; 2] = [0u64, 0u64];
    arm_neon::vst1q_u64(&mut out_arr[0], p);
    return out_arr[0] ^ out_arr[1];
}

// Hybrid 10-way NEON PMULL+EOR3 + 4-way integer crc32x chunk kernel (`pmull_bytes = 160 * M`, `s_bytes = 8 * M`).
// Kept @noinline at chunk call sites so LLVM does not hoist combine constants into the hot loop and spill.
@always_inline
@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull, cpu::Feature::Sha3])
unsafe fn crc32_chunk_10_4x8(
    c: u32,
    base: *const u8,
    pmull_bytes: usize,
    s_bytes: usize,
    kp: u64,
    ks0: u64,
    ks1: u64,
    ks2: u64,
) u32 {
    const K1280_HI: u64 = shift_const_ieee_bits_shl1(1280 + 32);
    const K1280_LO: u64 = shift_const_ieee_bits_shl1(1280 - 32);
    let k1280_arr: [u64; 2] = [K1280_HI, K1280_LO];
    let k1280 = arm_neon::vld1q_u64(&k1280_arr[0]);
    let c_arr: [u64; 2] = [c as u64, 0u64];
    let cvec = arm_neon::vld1q_u64(&c_arr[0]);

    let mut x0 = arm_neon::veorq_u64(arm_neon::vld1q_u64(base as *const u64), cvec);
    let mut x1 = arm_neon::vld1q_u64((base + 16) as *const u64);
    let mut x2 = arm_neon::vld1q_u64((base + 32) as *const u64);
    let mut x3 = arm_neon::vld1q_u64((base + 48) as *const u64);
    let mut x4 = arm_neon::vld1q_u64((base + 64) as *const u64);
    let mut x5 = arm_neon::vld1q_u64((base + 80) as *const u64);
    let mut x6 = arm_neon::vld1q_u64((base + 96) as *const u64);
    let mut x7 = arm_neon::vld1q_u64((base + 112) as *const u64);
    let mut x8 = arm_neon::vld1q_u64((base + 128) as *const u64);
    let mut x9 = arm_neon::vld1q_u64((base + 144) as *const u64);

    let mut pp = base + 160;
    let pp_end = base + pmull_bytes;
    let mut q0 = base + pmull_bytes;
    let mut q1 = q0 + s_bytes;
    let mut q2 = q1 + s_bytes;
    let mut q3 = q2 + s_bytes;
    let mut s0 = arm_neon::__crc32d(0, ptr::read_unaligned::<u64>(q0));
    let mut s1 = arm_neon::__crc32d(0, ptr::read_unaligned::<u64>(q1));
    let mut s2 = arm_neon::__crc32d(0, ptr::read_unaligned::<u64>(q2));
    let mut s3 = arm_neon::__crc32d(0, ptr::read_unaligned::<u64>(q3));
    q0 = q0 + 8;
    q1 = q1 + 8;
    q2 = q2 + 8;
    q3 = q3 + 8;

    while pp < pp_end {
        let d0 = arm_neon::vld1q_u64(pp as *const u64);
        let d1 = arm_neon::vld1q_u64((pp + 16) as *const u64);
        x0 = fold_eor3(x0, k1280, d0);
        x1 = fold_eor3(x1, k1280, d1);
        s0 = arm_neon::__crc32d(s0, ptr::read_unaligned::<u64>(q0));
        let d2 = arm_neon::vld1q_u64((pp + 32) as *const u64);
        let d3 = arm_neon::vld1q_u64((pp + 48) as *const u64);
        x2 = fold_eor3(x2, k1280, d2);
        x3 = fold_eor3(x3, k1280, d3);
        s1 = arm_neon::__crc32d(s1, ptr::read_unaligned::<u64>(q1));
        let d4 = arm_neon::vld1q_u64((pp + 64) as *const u64);
        let d5 = arm_neon::vld1q_u64((pp + 80) as *const u64);
        x4 = fold_eor3(x4, k1280, d4);
        x5 = fold_eor3(x5, k1280, d5);
        s2 = arm_neon::__crc32d(s2, ptr::read_unaligned::<u64>(q2));
        let d6 = arm_neon::vld1q_u64((pp + 96) as *const u64);
        let d7 = arm_neon::vld1q_u64((pp + 112) as *const u64);
        x6 = fold_eor3(x6, k1280, d6);
        x7 = fold_eor3(x7, k1280, d7);
        s3 = arm_neon::__crc32d(s3, ptr::read_unaligned::<u64>(q3));
        let d8 = arm_neon::vld1q_u64((pp + 128) as *const u64);
        let d9 = arm_neon::vld1q_u64((pp + 144) as *const u64);
        x8 = fold_eor3(x8, k1280, d8);
        x9 = fold_eor3(x9, k1280, d9);
        pp = pp + 160;
        q0 = q0 + 8;
        q1 = q1 + 8;
        q2 = q2 + 8;
        q3 = q3 + 8;
    }

    let k1024_arr: [u64; 2] = [0x1E88EF372u64, 0x14A7FE880u64];
    let k512_arr: [u64; 2] = [0x154442BD4u64, 0x1C6E41596u64];
    let k128_arr: [u64; 2] = [0x1751997D0u64, 0x0CCAA009Eu64];
    let k1024 = arm_neon::vld1q_u64(&k1024_arr[0]);
    let k512 = arm_neon::vld1q_u64(&k512_arr[0]);
    let k128 = arm_neon::vld1q_u64(&k128_arr[0]);

    x8 = fold_eor3(x0, k1024, x8);
    x9 = fold_eor3(x1, k1024, x9);
    let y0 = fold_eor3(x2, k512, x6);
    let y1 = fold_eor3(x3, k512, x7);
    let y2 = fold_eor3(x4, k512, x8);
    let y3 = fold_eor3(x5, k512, x9);
    let mut x = fold_eor3(y0, k128, y1);
    x = fold_eor3(x, k128, y2);
    x = fold_eor3(x, k128, y3);

    let mut out_arr: [u64; 2] = [0u64, 0u64];
    arm_neon::vst1q_u64(&mut out_arr[0], x);
    let mut cp = arm_neon::__crc32d(0, out_arr[0]);
    cp = arm_neon::__crc32d(cp, out_arr[1]);
    let comb = combine2_ieee_v(cp, kp, s0, ks0) ^ combine2_ieee_v(s1, ks1, s2, ks2);
    return arm_neon::__crc32d(0, comb) ^ s3;
}

@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull, cpu::Feature::Sha3])
unsafe fn crc32_chunk_120k(c: u32, base: *const u8) u32 {
    const KP: u64 = shift_const_ieee(20480);
    const KS0: u64 = shift_const_ieee(15360);
    const KS1: u64 = shift_const_ieee(10240);
    const KS2: u64 = shift_const_ieee(5120);
    return crc32_chunk_10_4x8(c, base, 102400, 5120, KP, KS0, KS1, KS2);
}

@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull, cpu::Feature::Sha3])
unsafe fn crc32_chunk_24k(c: u32, base: *const u8) u32 {
    const KP: u64 = shift_const_ieee(4096);
    const KS0: u64 = shift_const_ieee(3072);
    const KS1: u64 = shift_const_ieee(2048);
    const KS2: u64 = shift_const_ieee(1024);
    return crc32_chunk_10_4x8(c, base, 20480, 1024, KP, KS0, KS1, KS2);
}

// 8-way 128-bit AArch64 NEON PMULL+EOR3 IEEE CRC-32 for small inputs (< 24 KiB) and hybrid tails.
@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull, cpu::Feature::Sha3])
unsafe fn crc32_pmull8_eor3_a64(c0: u32, p: *const u8, n: usize) u32 {
    let mut c = c0;
    let mut i: usize = 0;

    if n >= 128 {
        let k1024_arr: [u64; 2] = [0x1E88EF372u64, 0x14A7FE880u64];
        let k512_arr: [u64; 2] = [0x154442BD4u64, 0x1C6E41596u64];
        let k128_arr: [u64; 2] = [0x1751997D0u64, 0x0CCAA009Eu64];
        let c_arr: [u64; 2] = [c as u64, 0u64];
        let k1024 = arm_neon::vld1q_u64(&k1024_arr[0]);
        let k512 = arm_neon::vld1q_u64(&k512_arr[0]);
        let k128 = arm_neon::vld1q_u64(&k128_arr[0]);
        let cvec = arm_neon::vld1q_u64(&c_arr[0]);

        let mut x0 = arm_neon::veorq_u64(arm_neon::vld1q_u64(p as *const u64), cvec);
        let mut x1 = arm_neon::vld1q_u64((p + 16) as *const u64);
        let mut x2 = arm_neon::vld1q_u64((p + 32) as *const u64);
        let mut x3 = arm_neon::vld1q_u64((p + 48) as *const u64);
        let mut x4 = arm_neon::vld1q_u64((p + 64) as *const u64);
        let mut x5 = arm_neon::vld1q_u64((p + 80) as *const u64);
        let mut x6 = arm_neon::vld1q_u64((p + 96) as *const u64);
        let mut x7 = arm_neon::vld1q_u64((p + 112) as *const u64);
        i = 128;

        while i.wrapping_add(128) <= n {
            let d0 = arm_neon::vld1q_u64((p + i) as *const u64);
            let d1 = arm_neon::vld1q_u64((p + i.wrapping_add(16)) as *const u64);
            let d2 = arm_neon::vld1q_u64((p + i.wrapping_add(32)) as *const u64);
            let d3 = arm_neon::vld1q_u64((p + i.wrapping_add(48)) as *const u64);
            let d4 = arm_neon::vld1q_u64((p + i.wrapping_add(64)) as *const u64);
            let d5 = arm_neon::vld1q_u64((p + i.wrapping_add(80)) as *const u64);
            let d6 = arm_neon::vld1q_u64((p + i.wrapping_add(96)) as *const u64);
            let d7 = arm_neon::vld1q_u64((p + i.wrapping_add(112)) as *const u64);
            x0 = fold_eor3(x0, k1024, d0);
            x1 = fold_eor3(x1, k1024, d1);
            x2 = fold_eor3(x2, k1024, d2);
            x3 = fold_eor3(x3, k1024, d3);
            x4 = fold_eor3(x4, k1024, d4);
            x5 = fold_eor3(x5, k1024, d5);
            x6 = fold_eor3(x6, k1024, d6);
            x7 = fold_eor3(x7, k1024, d7);
            i = i.wrapping_add(128);
        }

        x0 = fold_eor3(x0, k512, x4);
        x1 = fold_eor3(x1, k512, x5);
        x2 = fold_eor3(x2, k512, x6);
        x3 = fold_eor3(x3, k512, x7);

        let mut x = fold_eor3(x0, k128, x1);
        x = fold_eor3(x, k128, x2);
        x = fold_eor3(x, k128, x3);

        while i.wrapping_add(16) <= n {
            let d = arm_neon::vld1q_u64((p + i) as *const u64);
            x = fold_eor3(x, k128, d);
            i = i.wrapping_add(16);
        }

        let mut out_arr: [u64; 2] = [0u64, 0u64];
        arm_neon::vst1q_u64(&mut out_arr[0], x);
        c = arm_neon::__crc32d(0, out_arr[0]);
        c = arm_neon::__crc32d(c, out_arr[1]);
    }

    while i.wrapping_add(8) <= n {
        c = arm_neon::__crc32d(c, ptr::read_unaligned::<u64>(p + i));
        i = i.wrapping_add(8);
    }
    while i < n {
        c = arm_neon::__crc32b(c, *(p + i));
        i = i.wrapping_add(1);
    }
    return c;
}

// Hybrid 10-way PMULL+EOR3 + 4-way integer crc32x for >= 24 KiB, 8-way PMULL+EOR3 for small buffers and tails.
@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull, cpu::Feature::Sha3])
fn crc32_pmull_eor3_a64(c0: u32, data: []u8) u32 {
    let n = data.len();
    let p = data.as_ptr();
    if n < 24576 {
        return unsafe crc32_pmull8_eor3_a64(c0, p, n);
    }
    let mut c = c0;
    let mut off: usize = 0;

    while off.wrapping_add(122880) <= n {
        c = unsafe crc32_chunk_120k(c, p + off);
        off = off.wrapping_add(122880);
    }
    while off.wrapping_add(24576) <= n {
        c = unsafe crc32_chunk_24k(c, p + off);
        off = off.wrapping_add(24576);
    }

    return unsafe crc32_pmull8_eor3_a64(c, p + off, n.wrapping_sub(off));
}

// 8-way 128-bit AArch64 NEON PMULL IEEE CRC-32 (128 B/iter, zero-move virtual-reg folding).
@noinline
@arch(aarch64)
@target_feature([cpu::Feature::Crc, cpu::Feature::Pmull])
fn crc32_pmull_a64(c0: u32, data: []u8) u32 {
    let n = data.len();
    let p = data.as_ptr();
    let mut c = c0;
    let mut i: usize = 0;

    if n >= 128 {
        let k1024_arr: [u64; 2] = [0x1E88EF372u64, 0x14A7FE880u64];
        let k512_arr: [u64; 2] = [0x154442BD4u64, 0x1C6E41596u64];
        let k128_arr: [u64; 2] = [0x1751997D0u64, 0x0CCAA009Eu64];
        let c_arr: [u64; 2] = [c as u64, 0u64];
        let k1024 = unsafe arm_neon::vld1q_u64(&k1024_arr[0]);
        let k512 = unsafe arm_neon::vld1q_u64(&k512_arr[0]);
        let k128 = unsafe arm_neon::vld1q_u64(&k128_arr[0]);
        let cvec = unsafe arm_neon::vld1q_u64(&c_arr[0]);

        let mut x0 = arm_neon::veorq_u64(unsafe arm_neon::vld1q_u64(p as *const u64), cvec);
        let mut x1 = unsafe arm_neon::vld1q_u64((p + 16) as *const u64);
        let mut x2 = unsafe arm_neon::vld1q_u64((p + 32) as *const u64);
        let mut x3 = unsafe arm_neon::vld1q_u64((p + 48) as *const u64);
        let mut x4 = unsafe arm_neon::vld1q_u64((p + 64) as *const u64);
        let mut x5 = unsafe arm_neon::vld1q_u64((p + 80) as *const u64);
        let mut x6 = unsafe arm_neon::vld1q_u64((p + 96) as *const u64);
        let mut x7 = unsafe arm_neon::vld1q_u64((p + 112) as *const u64);
        i = 128;

        while i.wrapping_add(128) <= n {
            let d0 = unsafe arm_neon::vld1q_u64((p + i) as *const u64);
            let d1 = unsafe arm_neon::vld1q_u64((p + i.wrapping_add(16)) as *const u64);
            let d2 = unsafe arm_neon::vld1q_u64((p + i.wrapping_add(32)) as *const u64);
            let d3 = unsafe arm_neon::vld1q_u64((p + i.wrapping_add(48)) as *const u64);
            let d4 = unsafe arm_neon::vld1q_u64((p + i.wrapping_add(64)) as *const u64);
            let d5 = unsafe arm_neon::vld1q_u64((p + i.wrapping_add(80)) as *const u64);
            let d6 = unsafe arm_neon::vld1q_u64((p + i.wrapping_add(96)) as *const u64);
            let d7 = unsafe arm_neon::vld1q_u64((p + i.wrapping_add(112)) as *const u64);
            x0 = unsafe fold_eor2(x0, k1024, d0);
            x1 = unsafe fold_eor2(x1, k1024, d1);
            x2 = unsafe fold_eor2(x2, k1024, d2);
            x3 = unsafe fold_eor2(x3, k1024, d3);
            x4 = unsafe fold_eor2(x4, k1024, d4);
            x5 = unsafe fold_eor2(x5, k1024, d5);
            x6 = unsafe fold_eor2(x6, k1024, d6);
            x7 = unsafe fold_eor2(x7, k1024, d7);
            i = i.wrapping_add(128);
        }

        x0 = unsafe fold_eor2(x0, k512, x4);
        x1 = unsafe fold_eor2(x1, k512, x5);
        x2 = unsafe fold_eor2(x2, k512, x6);
        x3 = unsafe fold_eor2(x3, k512, x7);

        let mut x = unsafe fold_eor2(x0, k128, x1);
        x = unsafe fold_eor2(x, k128, x2);
        x = unsafe fold_eor2(x, k128, x3);

        while i.wrapping_add(16) <= n {
            let d = unsafe arm_neon::vld1q_u64((p + i) as *const u64);
            x = unsafe fold_eor2(x, k128, d);
            i = i.wrapping_add(16);
        }

        let mut out_arr: [u64; 2] = [0u64, 0u64];
        unsafe arm_neon::vst1q_u64(&mut out_arr[0], x);
        c = arm_neon::__crc32d(0, out_arr[0]);
        c = arm_neon::__crc32d(c, out_arr[1]);
    }

    while i.wrapping_add(8) <= n {
        c = arm_neon::__crc32d(c, unsafe ptr::read_unaligned::<u64>(p + i));
        i = i.wrapping_add(8);
    }
    while i < n {
        c = arm_neon::__crc32b(c, unsafe *(p + i));
        i = i.wrapping_add(1);
    }
    return c;
}
