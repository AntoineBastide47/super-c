// Hardware-accelerated CRC-32C (Castagnoli, polynomial 0x1EDC6F41, reflected, pre/post-inverted).
// Dispatches at runtime to 3-way parallel SSE4.2+PCLMULQDQ (x86_64) or FEAT_CRC32+FEAT_PMULL
// (aarch64), single-stream hardware CRC32, or a 256-entry lookup table fallback. Every path
// produces identical checksums matching RFC 3720 (iSCSI), SCTP, ext4, and Btrfs.
import std::cpu;
import std::cpu::detect as detect;
import std::mem::ptr;
import immintrin;
import arm_neon;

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
