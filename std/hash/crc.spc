// CRC-32C (Castagnoli: polynomial 0x1EDC6F41, bits reflected, the value inverted before and after), the
// checksum of iSCSI (RFC 3720), SCTP, ext4 and Btrfs. Where the processor has both CRC-32C and
// carry-less multiply (x86-64 SSE4.2 + PCLMULQDQ on `x86-64-v2+` and above; arm64 FEAT_CRC32 +
// FEAT_PMULL), three parallel CRC streams hide the instruction latency and recombine with one
// carry-less fold; with CRC-32C alone, 8 bytes per instruction; elsewhere a 256-entry table. Every path
// gives the same value.
import atomic;
import std::cpu;
import std::cpu::detect as detect;
import std::mem::ptr;
import immintrin;
import arm_neon;

/// The CRC-32C of `data` continued from `crc`, the CRC-32C of the bytes before it (0 for none):
/// `crc32c(crc32c(0, a), b) == crc32c(0, a ++ b)`. `crc32c(0, "123456789")` is 0xE3069283.
pub fn crc32c(crc: u32, data: []u8) u32 {
    return ~crc32c_on(~crc, data);
}

// The reflected polynomial's remainder of each byte value, shifted through 8 steps.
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

// The carry-less folding constant for advancing a 32-bit CRC-32C state by `bytes` zero bytes (bytes >= 5):
// `crc32_u64(0, clmul(state, shift_const(bytes))) == shift_zeros(state, bytes)`.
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

// Two 3-way parallel chunk sizes: 3 * 1024 = 3072 bytes for large inputs, 3 * 128 = 384 bytes for medium.
const CHUNK_LG: usize = 1024;
const CHUNK_SM: usize = 128;
const K_LG_1: u64 = shift_const(CHUNK_LG);
const K_LG_2: u64 = shift_const(CHUNK_LG * 2);
const K_SM_1: u64 = shift_const(CHUNK_SM);
const K_SM_2: u64 = shift_const(CHUNK_SM * 2);

// The register's value `c` (inverted) after the bytes of `data`, one table step per byte.
const fn crc32c_table(c0: u32, data: []u8) u32 {
    let mut c = c0;
    for i in 0..data.len() {
        c = TABLE[((c ^ data[i] as u32) & 0xFF) as usize] ^ c >> 8;
    }
    return c;
}

// Cached dispatch choice: 0 uninitialized, 1 table, 2 single-stream CRC, 3 3-way CRC + carry-less fold.
static mut CRC32C_MODE: i32 = 0;

@arch(x86_64)
fn crc32c_mode() i32 {
    let m = unsafe atomic::load_i32(&CRC32C_MODE, 1);
    if m != 0 {
        return m;
    }
    let chosen = if detect::has(cpu::Feature::Sse42) {
        if detect::has(cpu::Feature::Pclmulqdq) {
            3
        } else {
            2
        }
    } else {
        1
    };
    unsafe atomic::store_i32(&mut CRC32C_MODE, chosen, 2);
    return chosen;
}

@arch(x86_64)
fn crc32c_on(c: u32, data: []u8) u32 {
    let m = crc32c_mode();
    if m == 3 {
        return unsafe crc32c_sse42_pclmul(c, data);
    }
    if m == 2 {
        return unsafe crc32c_sse42(c, data);
    }
    return crc32c_table(c, data);
}

@arch(aarch64)
fn crc32c_mode() i32 {
    let m = unsafe atomic::load_i32(&CRC32C_MODE, 1);
    if m != 0 {
        return m;
    }
    let chosen = if detect::has(cpu::Feature::Crc) {
        if detect::has(cpu::Feature::Pmull) {
            3
        } else {
            2
        }
    } else {
        1
    };
    unsafe atomic::store_i32(&mut CRC32C_MODE, chosen, 2);
    return chosen;
}

@arch(aarch64)
fn crc32c_on(c: u32, data: []u8) u32 {
    let m = crc32c_mode();
    if m == 3 {
        return unsafe crc32c_crc_pmull(c, data);
    }
    if m == 2 {
        return unsafe crc32c_crc(c, data);
    }
    return crc32c_table(c, data);
}

@arch(wasm32)
fn crc32c_on(c: u32, data: []u8) u32 {
    return crc32c_table(c, data);
}

// `crc32c_table` by SSE4.2's `crc32`: 8 bytes per step, then 1.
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

// Combine three parallel CRC-32C lanes (`c0` shifted by 2*L, `c1` shifted by L, `c2` unshifted) on x86-64.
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

// Three parallel SSE4.2 `crc32` streams recombined via `pclmulqdq`, falling back to single-stream for the tail.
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

// `crc32c_table` by FEAT_CRC32's `crc32cx` and `crc32cb`: 8 bytes per step, then 1.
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

// Three parallel FEAT_CRC32 streams recombined via FEAT_PMULL, falling back to single-stream for the tail.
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
