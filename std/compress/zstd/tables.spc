// Compile-time RFC 8878 Zstandard constants, code tables, and predefined FSE distributions.
// Precomputes literal-length, match-length, and offset base/extra-bit tables plus O(1) lookup
// maps (`LL_CODE_LUT`, `ML_CODE_LUT`) at compile time for L1d-resident hot-loop access.

/// Standard RFC 8878 Zstandard frame magic number (`0xFD2FB528`, little-endian on wire).
pub const ZSTD_MAGIC: u32 = 0xFD2FB528;

/// Formatted Zstandard dictionary magic number (`0xEC30A437`, little-endian on wire).
pub const ZSTD_DICT_MAGIC: u32 = 0xEC30A437;

/// Lowest magic number in the Zstandard skippable frame range (`0x184D2A50..=0x184D2A5F`).
pub const ZSTD_SKIPPABLE_MAGIC_MIN: u32 = 0x184D2A50;

/// Highest magic number in the Zstandard skippable frame range (`0x184D2A50..=0x184D2A5F`).
pub const ZSTD_SKIPPABLE_MAGIC_MAX: u32 = 0x184D2A5F;

/// Maximum uncompressed size of a single Zstandard block (`128 KiB`).
pub const ZSTD_BLOCK_SIZE_MAX: usize = 128 * 1024;

/// Minimum window logarithm (`1 KiB` window).
pub const ZSTD_WINDOW_LOG_MIN: u32 = 10;

/// Maximum window logarithm supported by RFC 8878 decoding (`30` -> `1 GiB`; encoder caps at `27`).
pub const ZSTD_WINDOW_LOG_MAX: u32 = 30;

/// Maximum Huffman code length allowed by RFC 8878 (`11` bits -> `2048`-entry flat decode table).
pub const MAX_HUFF_LOG: u32 = 11;
pub(module) const MAX_HUFF_SIZE: usize = 1 << 11;

pub(module) const MAX_LL_LOG: u32 = 9;
pub(module) const MAX_ML_LOG: u32 = 9;
pub(module) const MAX_OF_LOG: u32 = 8;
pub(module) const MAX_HUF_WEIGHT_LOG: u32 = 6;

pub(module) const MAX_LL_SYM: usize = 35;
pub(module) const MAX_ML_SYM: usize = 52;
pub(module) const MAX_OF_SYM: usize = 31;

pub(module) const PREDEF_LL_LOG: u32 = 6;
pub(module) const PREDEF_ML_LOG: u32 = 6;
pub(module) const PREDEF_OF_LOG: u32 = 5;

pub(module) const BLOCK_RAW: u8 = 0;
pub(module) const BLOCK_RLE: u8 = 1;
pub(module) const BLOCK_COMPRESSED: u8 = 2;

pub(module) const LIT_RAW: u8 = 0;
pub(module) const LIT_RLE: u8 = 1;
pub(module) const LIT_COMPRESSED: u8 = 2;
pub(module) const LIT_TREELESS: u8 = 3;

pub(module) const MODE_PREDEFINED: u8 = 0;
pub(module) const MODE_RLE: u8 = 1;
pub(module) const MODE_FSE: u8 = 2;
pub(module) const MODE_REPEAT: u8 = 3;

// RFC 8878 §3.1.1.3.2.1.1: Literal Length baseline values for codes `0..=35`.
pub(module) const LL_BASE: [u32; 36] = [
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    16,
    18,
    20,
    22,
    24,
    28,
    32,
    40,
    48,
    64,
    128,
    256,
    512,
    1024,
    2048,
    4096,
    8192,
    16384,
    32768,
    65536,
];

// RFC 8878 §3.1.1.3.2.1.1: Literal Length extra bits for codes `0..=35`.
pub(module) const LL_BITS: [u8; 36] = [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    1,
    1,
    1,
    1,
    2,
    2,
    3,
    3,
    4,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    16,
];

// RFC 8878 §3.1.1.3.2.1.2: Match Length baseline values for codes `0..=52`.
pub(module) const ML_BASE: [u32; 53] = [
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    16,
    17,
    18,
    19,
    20,
    21,
    22,
    23,
    24,
    25,
    26,
    27,
    28,
    29,
    30,
    31,
    32,
    33,
    34,
    35,
    37,
    39,
    41,
    43,
    47,
    51,
    59,
    67,
    83,
    99,
    131,
    259,
    515,
    1027,
    2051,
    4099,
    8195,
    16387,
    32771,
    65539,
];

// RFC 8878 §3.1.1.3.2.1.2: Match Length extra bits for codes `0..=52`.
pub(module) const ML_BITS: [u8; 53] = [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    1,
    1,
    1,
    1,
    2,
    2,
    3,
    3,
    4,
    4,
    5,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    16,
];

// RFC 8878 §3.1.1.3.2.2: Predefined FSE normalized distributions.
pub(module) const PREDEF_LL_DIST: [i16; 36] = [
    4,
    3,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    1,
    1,
    1,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    3,
    2,
    1,
    1,
    1,
    1,
    1,
    -1,
    -1,
    -1,
    -1,
];

pub(module) const PREDEF_ML_DIST: [i16; 53] = [
    1,
    4,
    3,
    2,
    2,
    2,
    2,
    2,
    2,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    -1,
    -1,
    -1,
    -1,
    -1,
    -1,
    -1,
];

pub(module) const PREDEF_OF_DIST: [i16; 29] = [
    1,
    1,
    1,
    1,
    1,
    1,
    2,
    2,
    2,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    -1,
    -1,
    -1,
    -1,
    -1,
];

const fn make_ll_code_lut() [u8; 64] {
    let mut lut: [u8; 64] = [0; 64];
    for v in 0..64u32 {
        let mut c: usize = 0;
        while c + 1 < 36 && LL_BASE[c + 1] <= v {
            c += 1;
        }
        lut[v as usize] = c as u8;
    }
    return lut;
}

const fn make_ml_code_lut() [u8; 128] {
    let mut lut: [u8; 128] = [0; 128];
    for ml_minus3 in 0..128u32 {
        let ml = ml_minus3 + 3;
        let mut c: usize = 0;
        while c + 1 < 53 && ML_BASE[c + 1] <= ml {
            c += 1;
        }
        lut[ml_minus3 as usize] = c as u8;
    }
    return lut;
}

// Fast O(1) lookup tables for common literal lengths (`0..64`) and match lengths (`3..131`).
pub(module) const LL_CODE_LUT: [u8; 64] = make_ll_code_lut();
pub(module) const ML_CODE_LUT: [u8; 128] = make_ml_code_lut();

/// Return the RFC 8878 literal length symbol code (`0..=35`) for literal length `ll`.
@always_inline
pub(module) const fn ll_code(ll: u32) u8 {
    if likely(ll < 64) {
        return LL_CODE_LUT[ll as usize];
    }
    return 31u32.wrapping_sub(ll.leading_zeros() as u32).wrapping_add(19) as u8;
}

/// Return the RFC 8878 match length symbol code (`0..=52`) for `ml_minus3 = match_len - 3`.
@always_inline
pub(module) const fn ml_code(ml_minus3: u32) u8 {
    if likely(ml_minus3 < 128) {
        return ML_CODE_LUT[ml_minus3 as usize];
    }
    return 31u32.wrapping_sub(ml_minus3.leading_zeros() as u32).wrapping_add(36) as u8;
}

/// Return the RFC 8878 offset symbol code (`0..=31`) for `offset_value >= 1`.
@always_inline
pub(module) const fn of_code(offset_value: u32) u8 {
    return 31u32.wrapping_sub(offset_value.leading_zeros() as u32) as u8;
}

// Bit-position of the highest set bit of nonzero `v` (`0..=31`).
@always_inline
pub(module) const fn high_bit32(v: u32) u32 {
    return 31u32.wrapping_sub(v.leading_zeros() as u32);
}

// Packed FSE sequence decode entry layout (single 64-bit load in hot sequence loop):
// - bits `0..=31`: `base` (`LL_BASE[sym]`, `ML_BASE[sym]`, or `1u32 << sym` for OF)
// - bits `32..=39`: `nb_add_bits` (extra bits for LL/ML, or `sym` for OF)
// - bits `40..=47`: `nb_state_bits` (FSE state transition bits `0..=9`)
// - bits `48..=63`: `next_base` (FSE baseline next state `0..512`)
@always_inline
pub(module) const fn pack_fse_seq_entry(base: u32, nb_add: u8, nb_state: u8, next_base: u16) u64 {
    return base as u64 | nb_add as u64 << 32 | nb_state as u64 << 40 | next_base as u64 << 48;
}

const fn build_predef_seq_table(
    dist: []i16,
    log: u32,
    kind: u8, // 0=LL, 1=ML, 2=OF
) [u64; 64] {
    let mut out: [u64; 64] = [0; 64];
    let tsize: usize = 1usize << log as usize;
    let tmask: usize = tsize - 1;
    let mut syms: [u8; 64] = [0; 64];
    let mut next_state: [u16; 64] = [0; 64];
    let mut high_thr: usize = tsize - 1;
    for s in 0..dist.len() {
        let c = dist[s];
        if c == -1 {
            syms[high_thr] = s as u8;
            high_thr = high_thr.wrapping_sub(1);
            next_state[s] = 1;
        } else if c > 0 {
            next_state[s] = c as u16;
        }
    }
    let step: usize = (tsize >> 1) + (tsize >> 3) + 3;
    let mut pos: usize = 0;
    for s in 0..dist.len() {
        let c = dist[s];
        if c > 0 {
            for _ in 0..c as usize {
                syms[pos] = s as u8;
                pos = pos.wrapping_add(step) & tmask;
                while pos > high_thr {
                    pos = pos.wrapping_add(step) & tmask;
                }
            }
        }
    }
    for u in 0..tsize {
        let s = syms[u] as usize;
        let st = next_state[s] as u32;
        next_state[s] = next_state[s].wrapping_add(1);
        let nb_bits = log - high_bit32(st);
        let next_base = ((st << nb_bits) - tsize as u32) as u16;
        let (base, add_bits) = if kind == 0 {
            (LL_BASE[s], LL_BITS[s])
        } else if kind == 1 {
            (ML_BASE[s], ML_BITS[s])
        } else {
            (1u32 << s as u32, s as u8)
        };
        out[u] = pack_fse_seq_entry(base, add_bits, nb_bits as u8, next_base);
    }
    return out;
}

// Compile-time predefined FSE decode tables (zero runtime setup for predefined blocks!).
pub(module) const PREDEF_LL_DEC: [u64; 64] = build_predef_seq_table(&PREDEF_LL_DIST[0..36], PREDEF_LL_LOG, 0);
pub(module) const PREDEF_ML_DEC: [u64; 64] = build_predef_seq_table(&PREDEF_ML_DIST[0..53], PREDEF_ML_LOG, 1);
pub(module) const PREDEF_OF_DEC: [u64; 64] = build_predef_seq_table(&PREDEF_OF_DIST[0..29], PREDEF_OF_LOG, 2);

// Packed single-load encoder extra-bit LUTs:
// - `LL_EXTRA_INFO[c] = LL_BASE[c] | (LL_BITS[c] << 32)`
// - `ML_EXTRA_INFO[c] = (ML_BASE[c] - 3) | (ML_BITS[c] << 32)`
const fn make_ll_extra_info() [u64; 36] {
    let mut t: [u64; 36] = [0; 36];
    for i in 0..36usize {
        t[i] = LL_BASE[i] as u64 | LL_BITS[i] as u64 << 32;
    }
    return t;
}

const fn make_ml_extra_info() [u64; 53] {
    let mut t: [u64; 53] = [0; 53];
    for i in 0..53usize {
        t[i] = ML_BASE[i].wrapping_sub(3) as u64 | ML_BITS[i] as u64 << 32;
    }
    return t;
}

pub(module) const LL_EXTRA_INFO: [u64; 36] = make_ll_extra_info();
pub(module) const ML_EXTRA_INFO: [u64; 53] = make_ml_extra_info();
