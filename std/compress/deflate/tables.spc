// Compile-time RFC 1951 DEFLATE lookup tables and packed Huffman decode entry builders.
// All tables are evaluated at compile time via `const fn` so fixed Huffman decoding,
// O(1) length/distance slot mapping, and canonical bit-reversal require zero runtime setup.

/// Number of literal/length symbols in the fixed Huffman alphabet (`0..=287`; `286..=287` invalid).
pub const NUM_LITLEN_SYMS: usize = 288;

/// Maximum valid literal/length symbol count in a dynamic block (`HLIT <= 286`).
pub const MAX_DYNAMIC_LITLEN_SYMS: usize = 286;

/// Number of distance symbols in the fixed Huffman alphabet (`0..=31`; `30..=31` invalid).
pub const NUM_DIST_SYMS: usize = 32;

/// Maximum valid distance symbol count in a dynamic block (`HDIST <= 30`).
pub const MAX_DYNAMIC_DIST_SYMS: usize = 30;

/// Number of precode (code-length alphabet) symbols (`0..=18`).
pub const NUM_PRECODE_SYMS: usize = 19;

/// Maximum RFC 1951 literal/length and distance Huffman codeword length in bits.
pub const MAX_CODEWORD_LEN: usize = 15;

/// Maximum RFC 1951 precode Huffman codeword length in bits.
pub const MAX_PRECODE_LEN: usize = 7;

/// Root table bit width for literal/length Huffman decoding (`2048` root entries = 8 KiB).
pub const LITLEN_TABLEBITS: usize = 11;

/// Extended root table bit width for large dynamic blocks (`16384` root entries = 64 KiB, fits in L1d).
pub const LITLEN_LARGE_TABLEBITS: usize = 14;

/// Bit mask selecting root literal/length table index (`(1 << LITLEN_TABLEBITS) - 1`).
pub const LITLEN_TABLEMASK: u64 = 2047;

/// Worst-case total `u32` entries (root + all subtables) for literal/length decoding up to 14-bit root.
pub const LITLEN_ENOUGH: usize = 18432;

/// Root table bit width for distance Huffman decoding (`512` root entries = 2 KiB).
pub const DIST_TABLEBITS: usize = 9;

/// Bit mask selecting root distance table index (`(1 << DIST_TABLEBITS) - 1`).
pub const DIST_TABLEMASK: u64 = 511;

/// Worst-case total `u32` entries (root + all subtables) for distance decoding.
pub const DIST_ENOUGH: usize = 768;

/// Root table bit width for precode Huffman decoding (`128` entries; never needs subtables).
pub const PRECODE_TABLEBITS: usize = 7;

/// Bit mask selecting precode table index (`(1 << PRECODE_TABLEBITS) - 1`).
pub const PRECODE_TABLEMASK: u64 = 127;

/// Bit 31 flag in a packed decode entry marking a literal byte (`0..=255`) or literal pair.
pub const HUFFDEC_LITERAL: u32 = 0x80000000;

/// Bit 30 flag (with [`HUFFDEC_LITERAL`]) marking a packed two-literal root decode entry.
pub const HUFFDEC_LITERAL2: u32 = 0x40000000;

/// Bit 15 flag marking an exceptional entry (EOB, subtable pointer, or invalid codeword).
pub const HUFFDEC_EXCEPTIONAL: u32 = 0x00008000;

/// Bit 14 flag (with [`HUFFDEC_EXCEPTIONAL`]) marking a subtable pointer entry.
pub const HUFFDEC_SUBTABLE_PTR: u32 = 0x00004000;

/// Bit 14 flag (with `HUFFDEC_EXCEPTIONAL` == 0 and `HUFFDEC_LITERAL` == 0) marking a packed
/// `(length + distance)` root decode entry (`bits 26..=30` `dist_sym`, `bits 16..=24` exact
/// `length`, `bits 6..=9` `len_total + dist_cw`, `bits 0..=5` `len_total + dist_cw + dist_extra`).
pub const HUFFDEC_LEN_DIST: u32 = 0x00004000;

/// Bit 13 flag (with `HUFFDEC_EXCEPTIONAL` == 0 and `HUFFDEC_LITERAL` == 0) marking a packed
/// `(literal + length)` root decode entry (`bits 23..=30` literal, `bits 16..=22` length base).
pub const HUFFDEC_SUBLITERAL: u32 = 0x00002000;

/// Bit 13 flag (with [`HUFFDEC_EXCEPTIONAL`]) marking an invalid/unused codeword entry.
pub const HUFFDEC_INVALID: u32 = 0x00002000;

/// Bit 29 flag (with [`HUFFDEC_EXCEPTIONAL`]) marking a length entry that still requires reading extra bits.
pub const HUFFDEC_LENGTH_EXTRA: u32 = 0x20000000;

/// RFC 1951 §3.2.7 transmission order for the 19 precode symbol lengths.
pub const PRECODE_ORDER: [u8; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/// Base match lengths for literal/length symbols `257..=285` (indexed by `sym - 257`).
pub const LEN_BASE: [u16; 29] = [
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    13,
    15,
    17,
    19,
    23,
    27,
    31,
    35,
    43,
    51,
    59,
    67,
    83,
    99,
    115,
    131,
    163,
    195,
    227,
    258,
];

/// Extra bit counts for literal/length symbols `257..=285` (indexed by `sym - 257`).
pub const LEN_EXTRA: [u8; 29] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];

/// Base match distances for distance symbols `0..=29`.
pub const DIST_BASE: [u16; 30] = [
    1,
    2,
    3,
    4,
    5,
    7,
    9,
    13,
    17,
    25,
    33,
    49,
    65,
    97,
    129,
    193,
    257,
    385,
    513,
    769,
    1025,
    1537,
    2049,
    3073,
    4097,
    6145,
    8193,
    12289,
    16385,
    24577,
];

/// Extra bit counts for distance symbols `0..=29`.
pub const DIST_EXTRA: [u8; 30] = [
    0,
    0,
    0,
    0,
    1,
    1,
    2,
    2,
    3,
    3,
    4,
    4,
    5,
    5,
    6,
    6,
    7,
    7,
    8,
    8,
    9,
    9,
    10,
    10,
    11,
    11,
    12,
    12,
    13,
    13,
];

const fn make_bitrev_8() [u8; 256] {
    let mut t: [u8; 256] = [0; 256];
    for i in 0..256usize {
        let mut x = i as u32;
        let mut r: u32 = 0;
        for _ in 0..8usize {
            r = r << 1 | x & 1;
            x >>= 1;
        }
        t[i] = r as u8;
    }
    return t;
}

/// 8-bit bit-reversal lookup table for canonical DEFLATE codeword reversal.
pub const BITREV_8: [u8; 256] = make_bitrev_8();

/// Reverse the lowest `len` bits (`1..=15`) of `code` for LSB-first DEFLATE bitstreams.
@always_inline
pub const fn bitrev(code: u32, len: u32) u32 {
    let lo: u32 = BITREV_8[(code & 0xFF) as usize];
    let hi: u32 = BITREV_8[(code >> 8 & 0xFF) as usize];
    let rev16 = lo << 8 | hi;
    return rev16 >> 16u32.wrapping_sub(len);
}

const fn make_len_sym_lut() [u16; 259] {
    let mut t: [u16; 259] = [0; 259];
    for sym in 0..29usize {
        let base = LEN_BASE[sym] as usize;
        let count: usize = if sym == 28 {
            1
        } else {
            1usize << LEN_EXTRA[sym] as usize
        };
        for off in 0..count {
            if base + off <= 258 {
                t[base + off] = (257 + sym) as u16;
            }
        }
    }
    t[258] = 285;
    return t;
}

const fn make_len_extra_bits_lut() [u8; 259] {
    let mut t: [u8; 259] = [0; 259];
    let syms = make_len_sym_lut();
    for l in 3..259usize {
        let idx = syms[l] as usize - 257;
        t[l] = LEN_EXTRA[idx];
    }
    return t;
}

const fn make_len_extra_val_lut() [u8; 259] {
    let mut t: [u8; 259] = [0; 259];
    let syms = make_len_sym_lut();
    for l in 3..259usize {
        let idx = syms[l] as usize - 257;
        let base = LEN_BASE[idx] as usize;
        t[l] = (l - base) as u8;
    }
    return t;
}

/// O(1) match length (`3..=258`) to literal/length symbol (`257..=285`) lookup table.
pub const LEN_SYM_LUT: [u16; 259] = make_len_sym_lut();

/// O(1) match length (`3..=258`) to extra-bit count (`0..=5`) lookup table.
pub const LEN_EXTRA_BITS_LUT: [u8; 259] = make_len_extra_bits_lut();

/// O(1) match length (`3..=258`) to extra-bit value lookup table.
pub const LEN_EXTRA_VAL_LUT: [u8; 259] = make_len_extra_val_lut();

const fn make_dist_sym_small() [u8; 256] {
    let mut t: [u8; 256] = [0; 256];
    for sym in 0..16usize {
        let base = DIST_BASE[sym] as usize;
        let count = 1usize << DIST_EXTRA[sym] as usize;
        for off in 0..count {
            let d = base + off;
            if d <= 256 {
                t[d - 1] = sym as u8;
            }
        }
    }
    return t;
}

const fn make_dist_sym_big() [u8; 256] {
    let mut t: [u8; 256] = [0; 256];
    for sym in 16..30usize {
        let base = DIST_BASE[sym] as usize;
        let count = 1usize << DIST_EXTRA[sym] as usize;
        let lo = base - 1 >> 7;
        let hi = base + count - 2 >> 7;
        let mut idx = lo;
        while idx <= hi {
            t[idx] = sym as u8;
            idx += 1;
        }
    }
    return t;
}

/// O(1) distance slot lookup for `dist` in `1..=256` (indexed by `dist - 1`).
pub const DIST_SYM_SMALL: [u8; 256] = make_dist_sym_small();

/// O(1) distance slot lookup for `dist` in `257..=32768` (indexed by `(dist - 1) >> 7`).
pub const DIST_SYM_BIG: [u8; 256] = make_dist_sym_big();

/// Map a valid DEFLATE match distance (`1..=32768`) to its distance symbol (`0..=29`) in O(1).
@always_inline
pub const fn dist_sym(dist: u32) u32 {
    let dm1 = dist.wrapping_sub(1);
    if dist <= 256 {
        return DIST_SYM_SMALL[dm1 as usize];
    }
    return DIST_SYM_BIG[(dm1 >> 7) as usize];
}

/// Unchecked O(1) distance slot lookup for hot encoder loops.
///
/// Safety: `dist` must be in `1..=32768`.
@always_inline
pub unsafe const fn dist_sym_unchecked(dist: u32) u32 {
    let dm1 = dist.wrapping_sub(1);
    if dist <= 256 {
        let p: *const u8 = &DIST_SYM_SMALL[0];
        return *(p + dm1 as usize);
    }
    let p: *const u8 = &DIST_SYM_BIG[0];
    return *(p + (dm1 >> 7) as usize);
}

/// Pack a literal/length decode entry for symbol `sym` (`0..=287`) with codeword length `cw_len`.
///
/// Bit 5 is always `0` so bits `0..=5` equal `total_bits` (`<= 20`), allowing AArch64 `lsr` and
/// mod-64 `bitsleft` subtraction directly on the raw entry without masking.
/// Layout for literals (`sym < 256`): bit 31 `HUFFDEC_LITERAL`, bits `24..=27` `cw_len`,
/// bits `8..=15` `sym`, bits `6..=7` literal count (`1`), bits `0..=5` total bits (`cw_len`).
/// Layout for lengths/control (`sym >= 256`): bits `16..=24` value/base, bits `13..=15` flags,
/// bits `6..=9` codeword length, bits `0..=5` total bits (`cw_len + extra`).
@always_inline
pub const fn make_litlen_entry(sym: usize, cw_len: u32) u32 {
    if sym < 256 {
        return HUFFDEC_LITERAL | cw_len << 24 | sym as u32 << 8 | 1u32 << 6 | cw_len;
    }
    if sym == 256 {
        return HUFFDEC_EXCEPTIONAL | cw_len << 6 | cw_len;
    }
    if sym <= 285 {
        let idx = sym - 257;
        let base: u32 = LEN_BASE[idx];
        let extra: u32 = LEN_EXTRA[idx];
        let total = cw_len.wrapping_add(extra);
        return base << 16 | cw_len << 6 | total;
    }
    return HUFFDEC_EXCEPTIONAL | HUFFDEC_INVALID | cw_len << 6 | cw_len;
}

/// Pack a two-literal root decode entry (`l1 + l2 <= LITLEN_TABLEBITS`) for branchless decoding.
///
/// Layout: bits `30..=31` `HUFFDEC_LITERAL | HUFFDEC_LITERAL2`, bits `24..=27` `l1`,
/// bits `16..=23` `sym2`, bits `8..=15` `sym1`, bits `6..=7` literal count (`2`),
/// bits `0..=5` total bits (`l1 + l2`, bit 5 always `0`).
@always_inline
pub const fn make_litlen_pair_entry(sym1: usize, l1: u32, sym2: usize, l2: u32) u32 {
    let total = l1.wrapping_add(l2);
    return HUFFDEC_LITERAL | HUFFDEC_LITERAL2 | l1 << 24 | sym2 as u32 << 16 | sym1 as u32 << 8 | 2u32 << 6 | total;
}

/// Pack a `(literal + length)` root decode entry (`l1 + l2 <= table_bits`, `len_base <= 127`).
///
/// Layout: bits `23..=30` `lit_sym`, bits `16..=22` `len_base`, bit `13` [`HUFFDEC_SUBLITERAL`],
/// bits `6..=9` `cw_len`, bits `0..=5` `total` (`cw_len + extra <= 17`, bit 5 always `0`).
@always_inline
pub const fn make_litlen_len_pair_entry(lit_sym: usize, len_base: u32, cw_len: u32, total: u32) u32 {
    return lit_sym as u32 << 23 | len_base << 16 | HUFFDEC_SUBLITERAL | cw_len << 6 | total;
}

/// Pack a 32-bit distance decode entry for symbol `sym` (`0..=31`) with codeword length `cw_len`.
///
/// Layout: bits `0..=4` total bits (`cw + extra <= 28`, bit 5 always `0`), bits `6..=9` codeword
/// length, bit `15` `HUFFDEC_EXCEPTIONAL` (`0`), bits `16..=30` base distance (`1..=24577`).
@always_inline
pub const fn make_dist_entry(sym: usize, cw_len: u32) u32 {
    if sym < 30 {
        let base: u32 = DIST_BASE[sym];
        let extra: u32 = DIST_EXTRA[sym];
        let total = cw_len.wrapping_add(extra);
        return base << 16 | cw_len << 6 | total;
    }
    return HUFFDEC_EXCEPTIONAL | HUFFDEC_INVALID | cw_len << 6 | cw_len;
}

const fn make_fixed_litlen_len() [u8; 288] {
    let mut lens: [u8; 288] = [0; 288];
    for i in 0..144usize {
        lens[i] = 8;
    }
    for i in 144..256usize {
        lens[i] = 9;
    }
    for i in 256..280usize {
        lens[i] = 7;
    }
    for i in 280..288usize {
        lens[i] = 8;
    }
    return lens;
}

const fn make_fixed_dist_len() [u8; 32] {
    return [5; 32];
}

const fn make_fixed_litlen_code() [u16; 288] {
    let lens = make_fixed_litlen_len();
    let mut bl_count: [u32; 16] = [0; 16];
    for i in 0..288usize {
        let l = lens[i] as usize;
        bl_count[l] += 1;
    }
    let mut next_code: [u32; 16] = [0; 16];
    let mut code: u32 = 0;
    for bits in 1..16usize {
        code = code + bl_count[bits - 1] << 1;
        next_code[bits] = code;
    }
    let mut codes: [u16; 288] = [0; 288];
    for i in 0..288usize {
        let l = lens[i] as usize;
        let c = next_code[l];
        next_code[l] = c + 1;
        codes[i] = bitrev(c, l as u32) as u16;
    }
    return codes;
}

const fn make_fixed_dist_code() [u16; 32] {
    let mut codes: [u16; 32] = [0; 32];
    for i in 0..32usize {
        codes[i] = bitrev(i as u32, 5) as u16;
    }
    return codes;
}

const fn make_fixed_litlen_table() [u32; 2048] {
    let lens = make_fixed_litlen_len();
    let codes = make_fixed_litlen_code();
    let mut table: [u32; 2048] = [0; 2048];
    for sym in 0..288usize {
        let l: u32 = lens[sym];
        if sym >= 257 && sym <= 285 {
            let idx0 = sym - 257;
            let extra: u32 = LEN_EXTRA[idx0];
            let base: u32 = LEN_BASE[idx0];
            if l.wrapping_add(extra) <= LITLEN_TABLEBITS as u32 {
                let total = l.wrapping_add(extra);
                let step = 1usize << total as usize;
                let n_ev = 1usize << extra as usize;
                let rev = codes[sym] as usize;
                for ev in 0..n_ev {
                    let entry = base.wrapping_add(ev as u32) << 16 | total << 6 | total;
                    let mut idx = rev | ev << l as usize;
                    while idx < 2048 {
                        table[idx] = entry;
                        idx += step;
                    }
                }
            } else {
                let entry = make_litlen_entry(sym, l);
                let step = 1usize << l as usize;
                let mut idx = codes[sym] as usize;
                while idx < 2048 {
                    table[idx] = entry;
                    idx += step;
                }
            }
        } else {
            let entry = make_litlen_entry(sym, l);
            let step = 1usize << l as usize;
            let mut idx = codes[sym] as usize;
            while idx < 2048 {
                table[idx] = entry;
                idx += step;
            }
        }
    }
    return table;
}

const fn make_fixed_dist_table() [u32; 512] {
    let codes = make_fixed_dist_code();
    let mut table: [u32; 512] = [0; 512];
    for sym in 0..32usize {
        let entry = make_dist_entry(sym, 5);
        let mut idx = codes[sym] as usize;
        while idx < 512 {
            table[idx] = entry;
            idx += 32;
        }
    }
    return table;
}

/// RFC 1951 §3.2.6 fixed Huffman literal/length codeword bit lengths (`0..=287`).
pub const FIXED_LITLEN_LEN: [u8; 288] = make_fixed_litlen_len();

/// RFC 1951 §3.2.6 fixed Huffman literal/length bit-reversed codewords (`0..=287`).
pub const FIXED_LITLEN_CODE: [u16; 288] = make_fixed_litlen_code();

/// RFC 1951 §3.2.6 fixed Huffman distance codeword bit lengths (`0..=31`, all `5`).
pub const FIXED_DIST_LEN: [u8; 32] = make_fixed_dist_len();

/// RFC 1951 §3.2.6 fixed Huffman distance bit-reversed codewords (`0..=31`).
pub const FIXED_DIST_CODE: [u16; 32] = make_fixed_dist_code();

/// Prebuilt packed 32-bit root decode table for RFC 1951 fixed literal/length blocks (no subtables).
pub const FIXED_LITLEN_TABLE: [u32; 2048] = make_fixed_litlen_table();

/// Prebuilt packed 32-bit root decode table for RFC 1951 fixed distance blocks (no subtables).
pub const FIXED_DIST_TABLE: [u32; 512] = make_fixed_dist_table();
