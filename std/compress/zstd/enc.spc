// Multi-level RFC 8878 Zstandard encoder (`levels 1..=19`), streaming `ZstdEncoder`, and parallel frames.
// Dispatches 5 strategies (Fast L1-2, DFast L3-4, Lazy L5-8, Lazy2 L9-12, Optimal DP L13-19) with
// inline 16-byte SWAR match scanning, repeat-offset tracking, 4-stream Huffman, dynamic/repeat FSE,
// automatic Raw/RLE block fallback, and reusable zero-allocation `ZstdCompressor` workspaces.
import std::compress::checksum as ck;
import std::compress::error as cerr;
import std::compress::lz as lz;
import std::compress::zstd::dec as dec;
import std::compress::zstd::fse as fse;
import std::compress::zstd::tables as tbl;
import std::cpu::topology as topo;
import std::mem::endian as endian;
import std::mem::ptr;
import std::parallel::atomics as atomics;
import std::parallel::data as pdata;

@arch(aarch64)
import std::simd::aarch64 as a64;

const HASH_FAST_LOG: u32 = 15;
const HASH_FAST_SIZE: usize = 1usize << HASH_FAST_LOG as usize;
const HASH_DFAST_SHORT_LOG: u32 = 16;
const HASH_DFAST_SHORT_SIZE: usize = 1 << 16;
const HASH_LONG_LOG: u32 = 16;
const HASH_LONG_SIZE: usize = 1 << 16;
const HASH_CHAIN_LOG: u32 = 18;
const HASH_CHAIN_SIZE: usize = 1 << 18;
const OPT_HT_LOG: u32 = 20;
const OPT_HT_SIZE: usize = 1 << 20;
const OPT_BT_SIZE: usize = 1 << 23;
const OPT_BT_MASK: usize = OPT_BT_SIZE - 1;
const OPT_BT_ATTACH_ML: usize = 256;
const OPT_HT3_LOG: u32 = 18;
const OPT_HT3_SIZE: usize = 1 << 18;
const OPT_CH3_SIZE: usize = 1 << 17;
const ROW_LOG: u32 = 15;
const ROW_NUM: usize = 1 << 15;

// 4-bit fractional log2 mantissa LUT (`round(16 * log2(1 + k/16))`) for Q4 optimal-parser bit costs.
const LOG2_MANT_Q4: [u8; 16] = [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15];

@always_inline
const fn log2_q4(x: u32) u32 {
    if x <= 1 {
        return 0;
    }
    let hb = tbl::high_bit32(x);
    let frac: usize = if hb >= 4 {
        (x >> hb.wrapping_sub(4) & 15) as usize
    } else {
        (x << 4u32.wrapping_sub(hb) & 15) as usize
    };
    return (hb << 4).wrapping_add(LOG2_MANT_Q4[frac]);
}

@always_inline
const fn hash3(v32: u32, log: u32) usize {
    return ((v32 & 0xFFFFFFu32).wrapping_mul(HASH_PRIME4) >> 32u32.wrapping_sub(log)) as usize;
}

const ROW_NEON_BIT_MASK: [u8; 16] = [
    0x01,
    0x02,
    0x04,
    0x08,
    0x10,
    0x20,
    0x40,
    0x80,
    0x01,
    0x02,
    0x04,
    0x08,
    0x10,
    0x20,
    0x40,
    0x80,
];

@arch(aarch64)
@always_inline
unsafe fn row_match_mask_16_bm(tag_p: *const u8, tag: u8, bm: u8x16) u32 {
    let v = ptr::read_unaligned::<u8x16>(tag_p);
    let masked = a64::eq_u8(v, Simd::<u8, 16>::splat(tag)) & bm;
    let t0 = a64::pairwise_add_u8(masked, masked);
    let t1 = a64::pairwise_add_u8(t0, t0);
    let t2 = a64::pairwise_add_u8(t1, t1);
    return (ptr::bit_cast::<u64x2, u8x16>(t2)[0] & 0xFFFFu64) as u32;
}

@arch(!aarch64)
@always_inline
unsafe fn row_match_mask_16_bm(tag_p: *const u8, tag: u8, _bm: u8x16) u32 {
    let v = ptr::read_unaligned::<u8x16>(tag_p);
    return v.equal(Simd::<u8, 16>::splat(tag)).to_bits() as u32;
}

@arch(aarch64)
@always_inline
unsafe fn row_match_mask_32_bm(tag_p: *const u8, tag: u8, bm: u8x16) u32 {
    let needle = Simd::<u8, 16>::splat(tag);
    let v0 = ptr::read_unaligned::<u8x16>(tag_p);
    let v1 = ptr::read_unaligned::<u8x16>(tag_p + 16);
    let p0 = a64::eq_u8(v0, needle) & bm;
    let p1 = a64::eq_u8(v1, needle) & bm;
    let t0 = a64::pairwise_add_u8(p0, p1);
    let t1 = a64::pairwise_add_u8(t0, t0);
    let t2 = a64::pairwise_add_u8(t1, t1);
    return (ptr::bit_cast::<u64x2, u8x16>(t2)[0] & 0xFFFFFFFFu64) as u32;
}

@arch(!aarch64)
@always_inline
unsafe fn row_match_mask_32_bm(tag_p: *const u8, tag: u8, _bm: u8x16) u32 {
    let needle = Simd::<u8, 16>::splat(tag);
    let m0 = ptr::read_unaligned::<u8x16>(tag_p).equal(needle).to_bits() as u32;
    let m1 = ptr::read_unaligned::<u8x16>(tag_p + 16).equal(needle).to_bits() as u32;
    return m0 | m1 << 16;
}

// Compact parameter block passed in 1 register (`&RowCtx`) to pure-leaf row matchfinder helpers.
struct RowCtx {
    tags: *mut u8,
    pos: *mut u32,
    head: *mut u8,
    base: *const u8,
    match_limit: *const u8,
    min_pos: usize,
    nice_len: usize,
    ep: u32,
    min_tag: u32,
}

// Compact parameter block passed in 1 register (`&BtCtx`) to the 0-spill pure-leaf binary-tree search.
struct BtCtx {
    ht: *mut u32,
    bt: *mut u32,
    base: *const u8,
    match_limit: *const u8,
    cl_p: *mut usize,
    cd_p: *mut usize,
    ep: u32,
    min_tag: u32,
}

const HASH_PRIME5: u64 = 0x00CF1BBCDCB7A564;
const HASH_PRIME4: u32 = 0x9E3779B1;
const HASH_PRIME7: u64 = 0x582317E9B4B6B71D;

const PARALLEL_MIN_BYTES: usize = 256 * 1024;

// Compact 8-byte sequence record packed into one `u64`:
// bits `0..=17` lit_len, bits `18..=35` match_len - 3, bits `36..=63` offset_raw (`>= 1`).
@always_inline
const fn pack_zseq(lit_len: usize, ml_minus3: usize, off_raw: usize) u64 {
    return lit_len as u64 | ml_minus3 as u64 << 18 | off_raw as u64 << 36;
}

@always_inline
const fn seq_ll(s: u64) u32 {
    return (s & 0x3FFFF) as u32;
}

@always_inline
const fn seq_ml3(s: u64) u32 {
    return (s >> 18 & 0x3FFFF) as u32;
}

@always_inline
const fn seq_of(s: u64) u32 {
    return (s >> 36) as u32;
}

// Uses `HASH_PRIME7` for `hash5`/`hash6`/`hash7` so matchers keep ONE 64-bit prime in a single register!
@always_inline
const fn hash5(v64: u64, log: u32) usize {
    return ((v64 & 0xFFFFFFFFFFu64).wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(log)) as usize;
}

@always_inline
const fn hash4(v32: u32, log: u32) usize {
    return (v32.wrapping_mul(HASH_PRIME4) >> 32u32.wrapping_sub(log)) as usize;
}

@always_inline
const fn hash7(v64: u64, log: u32) usize {
    return ((v64 & 0xFFFFFFFFFFFFFFu64).wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(log)) as usize;
}

@always_inline
const fn hash_fast_mul<const HASH_B: usize>(v64: u64) u64 {
    let masked = if HASH_B == 7 {
        v64 & 0xFFFFFFFFFFFFFFu64
    } else if HASH_B == 6 {
        v64 & 0xFFFFFFFFFFFFu64
    } else {
        v64 & 0xFFFFFFFFFFu64
    };
    return masked.wrapping_mul(HASH_PRIME7);
}

// Pure-leaf 0-spill 4-way `u64`-loaded byte histogram (zero store-forwarding stalls on repeated bytes!).
@noinline
unsafe const fn hist_u8_4x(src: *const u8, len: usize, out_cnt: *mut u32) (usize, u8) {
    let mut c: [u32; 1024] = [0; 1024];
    let c0p: *mut u32 = &mut c[0];
    let c1p: *mut u32 = c0p + 256;
    let c2p: *mut u32 = c0p + 512;
    let c3p: *mut u32 = c0p + 768;
    let mut i: usize = 0;
    while i + 8 <= len {
        let w = fse::read_le_u64(src + i);
        let b0 = (w & 0xFF) as usize;
        let b1 = (w >> 8 & 0xFF) as usize;
        let b2 = (w >> 16 & 0xFF) as usize;
        let b3 = (w >> 24 & 0xFF) as usize;
        let b4 = (w >> 32 & 0xFF) as usize;
        let b5 = (w >> 40 & 0xFF) as usize;
        let b6 = (w >> 48 & 0xFF) as usize;
        let b7 = (w >> 56) as usize;
        *(c0p + b0) = (*(c0p + b0)).wrapping_add(1);
        *(c1p + b1) = (*(c1p + b1)).wrapping_add(1);
        *(c2p + b2) = (*(c2p + b2)).wrapping_add(1);
        *(c3p + b3) = (*(c3p + b3)).wrapping_add(1);
        // Rotate table assignment on bytes 4..7 so 4-byte-aligned data (ARM64/x86/u32) never hits store-forward stalls!
        *(c1p + b4) = (*(c1p + b4)).wrapping_add(1);
        *(c2p + b5) = (*(c2p + b5)).wrapping_add(1);
        *(c3p + b6) = (*(c3p + b6)).wrapping_add(1);
        *(c0p + b7) = (*(c0p + b7)).wrapping_add(1);
        i = i.wrapping_add(8);
    }
    while i < len {
        let b = (*(src + i)) as usize;
        *(c0p + b) = (*(c0p + b)).wrapping_add(1);
        i = i.wrapping_add(1);
    }
    let mut distinct: usize = 0;
    let mut only_byte: u8 = 0;
    let mut s: usize = 0;
    while s < 256 {
        let tot = (*(c0p + s)).wrapping_add(*(c1p + s)).wrapping_add(*(c2p + s)).wrapping_add(*(c3p + s));
        *(out_cnt + s) = tot;
        if tot > 0 {
            distinct = distinct.wrapping_add(1);
            only_byte = s as u8;
        }
        s = s.wrapping_add(1);
    }
    return (distinct, only_byte);
}

// Pure-leaf 0-spill 2x-unrolled sequence code lookup + split-accumulator LL/ML/OF histogram builder
// (eliminates store-to-load forwarding stalls on repeated `ll_code = 0` / `of_code = 0` runs!).
@noinline
unsafe const fn seq_codes_and_hist(
    seq_p: *const u64,
    num_seq: usize,
    seq_cp: *mut u32,
    ll_cnt_p: *mut u32,
    ml_cnt_p: *mut u32,
    of_cnt_p: *mut u32,
) {
    let mut ll1: [u32; 36] = [0; 36];
    let mut ml1: [u32; 53] = [0; 53];
    let mut of1: [u32; 32] = [0; 32];
    let ll1_p: *mut u32 = &mut ll1[0];
    let ml1_p: *mut u32 = &mut ml1[0];
    let of1_p: *mut u32 = &mut of1[0];
    let mut i: usize = 0;
    while i + 2 <= num_seq {
        let s0 = *(seq_p + i);
        let s1 = *(seq_p + i.wrapping_add(1));
        let lc0 = tbl::ll_code(seq_ll(s0)) as usize;
        let mc0 = tbl::ml_code(seq_ml3(s0)) as usize;
        let oc0 = tbl::of_code(seq_of(s0)) as usize;
        let lc1 = tbl::ll_code(seq_ll(s1)) as usize;
        let mc1 = tbl::ml_code(seq_ml3(s1)) as usize;
        let oc1 = tbl::of_code(seq_of(s1)) as usize;
        *(seq_cp + i) = (lc0 | mc0 << 8 | oc0 << 16) as u32;
        *(seq_cp + i.wrapping_add(1)) = (lc1 | mc1 << 8 | oc1 << 16) as u32;
        *(ll_cnt_p + lc0) = (*(ll_cnt_p + lc0)).wrapping_add(1);
        *(ml_cnt_p + mc0) = (*(ml_cnt_p + mc0)).wrapping_add(1);
        *(of_cnt_p + oc0) = (*(of_cnt_p + oc0)).wrapping_add(1);
        *(ll1_p + lc1) = (*(ll1_p + lc1)).wrapping_add(1);
        *(ml1_p + mc1) = (*(ml1_p + mc1)).wrapping_add(1);
        *(of1_p + oc1) = (*(of1_p + oc1)).wrapping_add(1);
        i = i.wrapping_add(2);
    }
    if i < num_seq {
        let s = *(seq_p + i);
        let lc = tbl::ll_code(seq_ll(s)) as usize;
        let mc = tbl::ml_code(seq_ml3(s)) as usize;
        let oc = tbl::of_code(seq_of(s)) as usize;
        *(seq_cp + i) = (lc | mc << 8 | oc << 16) as u32;
        *(ll_cnt_p + lc) = (*(ll_cnt_p + lc)).wrapping_add(1);
        *(ml_cnt_p + mc) = (*(ml_cnt_p + mc)).wrapping_add(1);
        *(of_cnt_p + oc) = (*(of_cnt_p + oc)).wrapping_add(1);
    }
    for s in 0..36usize {
        *(ll_cnt_p + s) = (*(ll_cnt_p + s)).wrapping_add(*(ll1_p + s));
    }
    for s in 0..53usize {
        *(ml_cnt_p + s) = (*(ml_cnt_p + s)).wrapping_add(*(ml1_p + s));
    }
    for s in 0..32usize {
        *(of_cnt_p + s) = (*(of_cnt_p + s)).wrapping_add(*(of1_p + s));
    }
}

// Inline branchless 16-byte SWAR match length scan (zero calls — keeps matchers 100% pure-leaf!).
@always_inline
unsafe const fn zstd_count_match(a: *const u8, b: *const u8, limit: *const u8) usize {
    let mut pa = a;
    let mut pb = b;
    if likely(pa + 16 <= limit) {
        let d0 = fse::read_le_u64(pa) ^ fse::read_le_u64(pb);
        let d1 = fse::read_le_u64(pa + 8) ^ fse::read_le_u64(pb + 8);
        if likely((d0 | d1) != 0) {
            let pick_d = if d0 != 0 {
                d0
            } else {
                d1
            };
            let base: usize = if d0 != 0 {
                0
            } else {
                8
            };
            return base.wrapping_add(pick_d.trailing_zeros() >> 3);
        }
        pa = pa + 16;
        pb = pb + 16;
        while pa + 8 <= limit {
            let d = fse::read_le_u64(pa) ^ fse::read_le_u64(pb);
            if d != 0 {
                return ((pa - a) as usize).wrapping_add(d.trailing_zeros() >> 3);
            }
            pa = pa + 8;
            pb = pb + 8;
        }
    }
    while pa < limit && *pa == *pb {
        pa = pa + 1;
        pb = pb + 1;
    }
    return (pa - a) as usize;
}

/// Configuration options controlling RFC 8878 Zstandard frame encoding.
@derive(Copy, Eq, Format)
pub struct ZstdOptions {
    pub level: u32, /// compression level (`1..=19`, default `3`)
    pub checksum: bool, /// emit a trailing 4-byte XXH64 content checksum (default `false`)
    pub write_content_size: bool, /// store exact uncompressed content size in frame header (default `true`)
    pub window_log: u32, /// explicit window log (`0` selects default for level, else `10..=27`)
}

extend ZstdOptions {
    /// Default Zstandard encoding options (level 3, content size written, no checksum).
    pub const fn default_options() ZstdOptions {
        return ZstdOptions { level: 3, checksum: false, write_content_size: true, window_log: 0 };
    }

    /// Construct [`ZstdOptions`] with compression `level` (`1..=19`).
    pub const fn with_level(level: u32) ZstdOptions {
        return ZstdOptions { level: level, checksum: false, write_content_size: true, window_log: 0 };
    }
}

extend ZstdOptions as Default {
    pub const fn default() ZstdOptions {
        return ZstdOptions::default_options();
    }
}

/// Return the maximum worst-case compressed size in bytes for `src_len` uncompressed bytes.
pub const fn compress_bound(src_len: usize) usize {
    let blocks = src_len.wrapping_add(tbl::ZSTD_BLOCK_SIZE_MAX - 1) / tbl::ZSTD_BLOCK_SIZE_MAX;
    let b = if blocks == 0 {
        1usize
    } else {
        blocks
    };
    return src_len.wrapping_add(b.wrapping_mul(3)).wrapping_add(32);
}

// Reusable FSE symbol-stream state across blocks (supports Repeat_Mode!).
struct EncFseState {
    valid: bool,
    is_rle: bool,
    rle_sym: u8,
    tbl: fse::FseEncTable,
    norm: [i16; 64],
    max_sym: usize,
    log: u32,
}

extend EncFseState {
    const fn empty() EncFseState {
        return EncFseState {
            valid: false,
            is_rle: false,
            rle_sym: 0,
            tbl: fse::FseEncTable::empty(),
            norm: [0; 64],
            max_sym: 0,
            log: 0,
        };
    }

    // Check if this previously-emitted table covers every nonzero symbol in `counts[0..=max_s]`.
    const fn covers(self: &EncFseState, counts: []u32, max_s: usize) bool {
        if !self.valid {
            return false;
        }
        if self.is_rle {
            for s in 0..=max_s {
                if counts[s] > 0 && s != self.rle_sym as usize {
                    return false;
                }
            }
            return true;
        }
        if max_s > self.max_sym {
            return false;
        }
        for s in 0..=max_s {
            if counts[s] > 0 && self.norm[s] == 0 {
                return false;
            }
        }
        return true;
    }

    // Estimate FSE bitstream bit cost using `norm` / `log` for `counts[0..=max_s]`.
    const fn estimate_bits(self: &EncFseState, counts: []u32, max_s: usize) u64 {
        if self.is_rle {
            return 0;
        }
        return estimate_fse_norm_bits(&self.norm[0..64], self.log, counts, max_s);
    }
}

// Estimate total FSE bit cost (scaled by 256 -> returns approximate bits) of `counts` under `norm`.
const fn estimate_fse_norm_bits(norm: []i16, log: u32, counts: []u32, max_s: usize) u64 {
    let mut bits_q4: u64 = 0;
    let log_q4 = log as u64 << 4;
    for s in 0..=max_s {
        let c = counts[s];
        if c == 0 {
            continue;
        }
        let n = norm[s] as i32;
        if n == 0 {
            return 0xFFFFFFFFFFFFFFFFu64;
        }
        let mag = if n < 0 {
            1u32
        } else {
            n as u32
        };
        // Approximate `-log2(mag / 2^log)` in Q4 fixed point (`16 * (log - log2(mag))`).
        let hb = tbl::high_bit32(mag);
        let frac = if hb >= 4 {
            mag >> hb.wrapping_sub(4) & 15
        } else {
            mag << 4u32.wrapping_sub(hb) & 15
        };
        let approx_log2_q4 = (hb as u64 << 4).wrapping_add(frac);
        let sym_cost = if log_q4 > approx_log2_q4 {
            log_q4.wrapping_sub(approx_log2_q4)
        } else {
            1u64
        };
        bits_q4 = bits_q4.wrapping_add((c as u64).wrapping_mul(sym_cost));
    }
    return bits_q4.wrapping_add(15) >> 4;
}

const fn choose_fse_log(total: u32, distinct: usize, max_log: u32) u32 {
    let mut log: u32 = 5;
    if total >= 64 {
        log = 6;
    }
    if total >= 256 {
        log = 7;
    }
    if total >= 1024 {
        log = 8;
    }
    if total >= 4096 {
        log = 9;
    }
    while 1usize << log as usize < distinct && log < max_log {
        log = log.wrapping_add(1);
    }
    if log > max_log {
        log = max_log;
    }
    return log;
}

// Compute Zstd `off_raw` encoding from actual match distance `dist`, updating `(rep1, rep2, rep3)`.
@always_inline
const fn encode_offset(dist: usize, lit_len: usize, rep1: &mut usize, rep2: &mut usize, rep3: &mut usize) usize {
    if lit_len > 0 {
        if dist == *rep1 {
            return 1;
        }
        if dist == *rep2 {
            *rep2 = *rep1;
            *rep1 = dist;
            return 2;
        }
        if dist == *rep3 {
            *rep3 = *rep2;
            *rep2 = *rep1;
            *rep1 = dist;
            return 3;
        }
    } else {
        if dist == *rep2 {
            *rep2 = *rep1;
            *rep1 = dist;
            return 1;
        }
        if dist == *rep3 {
            *rep3 = *rep2;
            *rep2 = *rep1;
            *rep1 = dist;
            return 2;
        }
        if *rep1 > 1 && dist == rep1.wrapping_sub(1) {
            *rep3 = *rep2;
            *rep2 = *rep1;
            *rep1 = dist;
            return 3;
        }
    }
    *rep3 = *rep2;
    *rep2 = *rep1;
    *rep1 = dist;
    return dist.wrapping_add(3);
}

/// Reusable RFC 8878 Zstandard compressor retaining fingerprint-tagged hash/chain tables and block scratch buffers.
pub struct ZstdCompressor {
    // `u64`-tagged fingerprint tables `(ep + pos) | (fp32 << 32)`: ZERO random `base[cand]` miss loads!
    ht_fast: Vector<u32>,
    ht_long: Vector<u64>,
    chain: Vector<u64>,
    // SIMD row-based hash matchfinder (`8K` rows x `16` or `32` slots, allocated lazily for L5-L12).
    // `row_tags` is 128 KiB (L1d-resident!) at L6; nonzero bit-7 tags guarantee 0 false hits on empty slots!
    row_tags: Vector<u8>,
    row_pos: Vector<u32>,
    row_head: Vector<u8>,
    row_w: usize,
    epoch_base: u32,
    fast_ep24: u32,
    seqs: Vector<u64>,
    lits: Vector<u8>,
    seq_codes: Vector<u32>,
    prev_huff: fse::HuffEncTable,
    cur_huff: fse::HuffEncTable,
    prev_ll: EncFseState,
    prev_ml: EncFseState,
    prev_of: EncFseState,
    dyn_ll_tbl: fse::FseEncTable,
    dyn_ml_tbl: fse::FseEncTable,
    dyn_of_tbl: fse::FseEncTable,
    predef_ll: fse::FseEncTable,
    predef_ml: fse::FseEncTable,
    predef_of: fse::FseEncTable,
    // Optimal parser scratch & full-8MiB binary-tree tables (allocated lazily only at levels >= 13).
    opt_ht: Vector<u32>,
    opt_bt: Vector<u32>,
    opt_ht3: Vector<u32>,
    opt_ch3: Vector<u32>,
    opt_ll_cost: [u32; 36],
    opt_ml_cost: [u32; 53],
    opt_of_cost: [u32; 32],
    opt_huff_nb: [u8; 256],
    opt_huff_valid: bool,
    dp_cost: Vector<u32>,
    dp_len: Vector<u16>,
    dp_off: Vector<u32>,
    dp_lit: Vector<u32>,
    dp_r1: Vector<u32>,
    dp_r2: Vector<u32>,
    dp_r3: Vector<u32>,
    path_pos: Vector<u32>,
    path_len: Vector<u16>,
    path_off: Vector<u32>,
}

extend ZstdCompressor {
    /// Allocate a reusable [`ZstdCompressor`] with prebuilt predefined FSE compression tables.
    pub fn new() ZstdCompressor {
        return ZstdCompressor::new_for_level(3);
    }

    // Allocate a `ZstdCompressor` sized lazily for `level` (minimizes page faults in parallel workers).
    fn new_for_level(level: u32) ZstdCompressor {
        let mut predef_ll = fse::FseEncTable::empty();
        let _ = predef_ll.build(&tbl::PREDEF_LL_DIST[0..36], tbl::MAX_LL_SYM, tbl::PREDEF_LL_LOG);
        let mut predef_ml = fse::FseEncTable::empty();
        let _ = predef_ml.build(&tbl::PREDEF_ML_DIST[0..53], tbl::MAX_ML_SYM, tbl::PREDEF_ML_LOG);
        let mut predef_of = fse::FseEncTable::empty();
        let _ = predef_of.build(&tbl::PREDEF_OF_DIST[0..29], 28, tbl::PREDEF_OF_LOG);

        let mut ht_fast = Vector::<u32>::new();
        let mut ht_long = Vector::<u64>::new();
        let mut chain = Vector::<u64>::new();
        let mut opt_ht = Vector::<u32>::new();
        let mut opt_bt = Vector::<u32>::new();
        let mut opt_ht3 = Vector::<u32>::new();
        let mut opt_ch3 = Vector::<u32>::new();
        if level <= 2 {
            ht_fast.resize_default(HASH_FAST_SIZE);
        } else if level <= 4 {
            ht_long.resize_default(HASH_LONG_SIZE);
            chain.resize_default(HASH_DFAST_SHORT_SIZE);
        } else if level >= 13 {
            ht_long.resize_default(HASH_CHAIN_SIZE);
            opt_ht.resize_default(OPT_HT_SIZE);
            opt_bt.resize_default(OPT_BT_SIZE.wrapping_mul(2));
            opt_ht3.resize_default(OPT_HT3_SIZE);
            opt_ch3.resize_default(OPT_CH3_SIZE);
        }
        let mut row_tags = Vector::<u8>::new();
        let mut row_pos = Vector::<u32>::new();
        let mut row_head = Vector::<u8>::new();
        let mut row_w: usize = 0;
        if level >= 5 && level <= 12 {
            row_w = if level <= 8 {
                16usize
            } else {
                32usize
            };
            row_tags.resize_default(ROW_NUM.wrapping_mul(row_w));
            row_pos.resize_default(ROW_NUM.wrapping_mul(row_w));
            row_head.resize_default(ROW_NUM);
        }

        let seqs = Vector::<u64>::with_capacity(8192);
        let lits = Vector::<u8>::with_capacity(tbl::ZSTD_BLOCK_SIZE_MAX.wrapping_add(64));

        return ZstdCompressor {
            ht_fast: ht_fast,
            ht_long: ht_long,
            chain: chain,
            row_tags: row_tags,
            row_pos: row_pos,
            row_head: row_head,
            row_w: row_w,
            epoch_base: 1,
            fast_ep24: 1,
            seqs: seqs,
            lits: lits,
            seq_codes: Vector::<u32>::with_capacity(8192),
            prev_huff: fse::HuffEncTable::empty(),
            cur_huff: fse::HuffEncTable::empty(),
            prev_ll: EncFseState::empty(),
            prev_ml: EncFseState::empty(),
            prev_of: EncFseState::empty(),
            dyn_ll_tbl: fse::FseEncTable::empty(),
            dyn_ml_tbl: fse::FseEncTable::empty(),
            dyn_of_tbl: fse::FseEncTable::empty(),
            predef_ll: predef_ll,
            predef_ml: predef_ml,
            predef_of: predef_of,
            opt_ht: opt_ht,
            opt_bt: opt_bt,
            opt_ht3: opt_ht3,
            opt_ch3: opt_ch3,
            opt_ll_cost: [64; 36],
            opt_ml_cost: [64; 53],
            opt_of_cost: [64; 32],
            opt_huff_nb: [0; 256],
            opt_huff_valid: false,
            dp_cost: Vector::<u32>::new(),
            dp_len: Vector::<u16>::new(),
            dp_off: Vector::<u32>::new(),
            dp_lit: Vector::<u32>::new(),
            dp_r1: Vector::<u32>::new(),
            dp_r2: Vector::<u32>::new(),
            dp_r3: Vector::<u32>::new(),
            path_pos: Vector::<u32>::new(),
            path_len: Vector::<u16>::new(),
            path_off: Vector::<u32>::new(),
        };
    }

    const fn init_opt_costs(self: &mut ZstdCompressor) {
        self.opt_huff_valid = false;
        let ll_tot = tbl::PREDEF_LL_LOG << 4;
        for s in 0..36usize {
            let p = tbl::PREDEF_LL_DIST[s];
            self.opt_ll_cost[s] = if p > 0 {
                ll_tot.wrapping_sub(log2_q4(p as u32))
            } else {
                ll_tot
            };
        }
        // Calibrate block-0 priors for dynamic FSE (`ll_code=0`, short matches, rep offsets are far cheaper
        // in dynamic FSE than in predefined fallback tables).
        self.opt_ll_cost[0] = 24;
        self.opt_ll_cost[1] = 44;
        let ml_tot = tbl::PREDEF_ML_LOG << 4;
        for s in 0..53usize {
            let p = tbl::PREDEF_ML_DIST[s];
            self.opt_ml_cost[s] = if p > 0 {
                ml_tot.wrapping_sub(log2_q4(p as u32))
            } else {
                ml_tot
            };
        }
        self.opt_ml_cost[0] = 48;
        self.opt_ml_cost[1] = 48;
        self.opt_ml_cost[2] = 52;
        self.opt_ml_cost[3] = 56;
        let of_tot = tbl::PREDEF_OF_LOG << 4;
        for s in 0..32usize {
            let p = if s < 29 {
                tbl::PREDEF_OF_DIST[s]
            } else {
                -1i16
            };
            self.opt_of_cost[s] = if p > 0 {
                of_tot.wrapping_sub(log2_q4(p as u32))
            } else {
                of_tot.wrapping_add(16)
            };
        }
        self.opt_of_cost[0] = 32;
        self.opt_of_cost[1] = 44;
    }

    const fn update_opt_costs(self: &mut ZstdCompressor, ll_cnt: []u32, ml_cnt: []u32, of_cnt: []u32, total: u32) {
        if total < 32 {
            return;
        }
        let tot_q4 = log2_q4(total.wrapping_add(16));
        let max_ll_q4: u32 = tbl::MAX_LL_LOG << 4;
        let max_ml_q4: u32 = tbl::MAX_ML_LOG << 4;
        let max_of_q4: u32 = tbl::MAX_OF_LOG << 4;
        for s in 0..36usize {
            let c = ll_cnt[s];
            let mut nc = if c > 0 {
                let d = tot_q4.wrapping_sub(log2_q4(c));
                if d < 4 {
                    4u32
                } else {
                    d
                }
            } else {
                tot_q4
            };
            if nc > max_ll_q4 {
                nc = max_ll_q4;
            }
            self.opt_ll_cost[s] = self.opt_ll_cost[s].wrapping_add(nc.wrapping_mul(3)) >> 2;
        }
        for s in 0..53usize {
            let c = ml_cnt[s];
            let mut nc = if c > 0 {
                let d = tot_q4.wrapping_sub(log2_q4(c));
                if d < 4 {
                    4u32
                } else {
                    d
                }
            } else {
                tot_q4
            };
            if nc > max_ml_q4 {
                nc = max_ml_q4;
            }
            self.opt_ml_cost[s] = self.opt_ml_cost[s].wrapping_add(nc.wrapping_mul(3)) >> 2;
        }
        for s in 0..32usize {
            let c = of_cnt[s];
            let mut nc = if c > 0 {
                let d = tot_q4.wrapping_sub(log2_q4(c));
                if d < 4 {
                    4u32
                } else {
                    d
                }
            } else {
                tot_q4
            };
            if nc > max_of_q4 {
                nc = max_of_q4;
            }
            self.opt_of_cost[s] = self.opt_of_cost[s].wrapping_add(nc.wrapping_mul(3)) >> 2;
        }
    }

    const fn reset_frame_state(self: &mut ZstdCompressor) {
        self.prev_huff.valid = false;
        self.prev_ll.valid = false;
        self.prev_ml.valid = false;
        self.prev_of.valid = false;
    }

    /// Compress `src` into a complete RFC 8878 Zstandard frame appended to `out`.
    pub fn compress_into(
        self: &mut ZstdCompressor,
        src: []u8,
        opts: ZstdOptions,
        dict: Option<&dec::ZstdDict>,
        out: &mut Vector<u8>,
    ) usize {
        let start_out = out.len();
        let n = src.len();
        let level = if opts.level < 1 {
            1u32
        } else if opts.level > 19 {
            19u32
        } else {
            opts.level
        };
        let default_wlog: u32 = if level == 1 {
            19
        } else if level == 2 {
            20
        } else if level <= 8 {
            21
        } else if level <= 15 {
            22
        } else {
            23
        };
        let wlog: u32 = if opts.window_log >= tbl::ZSTD_WINDOW_LOG_MIN && opts.window_log <= 27 {
            opts.window_log
        } else {
            default_wlog
        };
        let max_window: usize = 1usize << wlog as usize;

        self.reset_frame_state();

        // Reserve worst-case output capacity once.
        let need = start_out.wrapping_add(compress_bound(n));
        if out.capacity() < need {
            out.reserve(compress_bound(n));
        }

        // ---- Write RFC 8878 Frame Header ----
        endian::append_le::<u32>(out, tbl::ZSTD_MAGIC);
        let single_segment = opts.write_content_size && n <= max_window && dict.is_none();
        let fcs_flag: u8 = if !opts.write_content_size {
            0
        } else if n < 256 && single_segment {
            0
        } else if n >= 256 && n <= 65791 {
            1
        } else if n <= 0xFFFFFFFF {
            2
        } else {
            3
        };
        let did: u32 = switch dict {
            Some(d) => d.id(),
            None => 0u32,
        };
        let did_flag: u8 = if did == 0 {
            0
        } else if did <= 0xFF {
            1
        } else if did <= 0xFFFF {
            2
        } else {
            3
        };
        let fhd: u8 = fcs_flag << 6 | if single_segment {
            0x20u8
        } else {
            0u8
        } | if opts.checksum {
            0x04u8
        } else {
            0u8
        } | did_flag;
        out.push(fhd);

        if !single_segment {
            let wd: u8 = (wlog.wrapping_sub(10) << 3) as u8;
            out.push(wd);
        }
        if did_flag == 1 {
            out.push(did as u8);
        } else if did_flag == 2 {
            endian::append_le::<u16>(out, did as u16);
        } else if did_flag == 3 {
            endian::append_le::<u32>(out, did);
        }
        if opts.write_content_size {
            if fcs_flag == 0 && single_segment {
                out.push(n as u8);
            } else if fcs_flag == 1 {
                endian::append_le::<u16>(out, (n - 256) as u16);
            } else if fcs_flag == 2 {
                endian::append_le::<u32>(out, n as u32);
            } else if fcs_flag == 3 {
                endian::append_le::<u64>(out, n as u64);
            }
        }

        // Empty input: single empty last Raw_Block.
        if n == 0 {
            out.push(1); // last_block = 1, btype = 0, bsize = 0
            out.push(0);
            out.push(0);
            if opts.checksum {
                let h = (ck::xxh64(0, src) & 0xFFFFFFFF) as u32;
                endian::append_le::<u32>(out, h);
            }
            return out.len().wrapping_sub(start_out);
        }

        // Prepare contiguous buffer with dictionary prefix when a dictionary is supplied.
        let mut dict_prefix_len: usize = 0;
        let mut combined = Vector::<u8>::new();
        let (work_ptr, work_total) = if let Some(d) = dict {
            let dc = d.content();
            if dc.len() > 0 {
                dict_prefix_len = dc.len();
                combined.reserve(dc.len().wrapping_add(n));
                combined.extend_from_slice(dc);
                combined.extend_from_slice(src);
                (combined.as_ptr(), combined.len())
            } else {
                (src.as_ptr(), n)
            }
        } else {
            (src.as_ptr(), n)
        };

        // Epoch-based zero-`memset` table reuse: wraps once per ~3.5 GiB.
        // At L5-L12, zeroing only the 128-256 KiB `row_tags` (`3-6 us`) guarantees 0 stale NEON tag hits!
        let chain_size: usize = if level >= 13 {
            OPT_BT_SIZE
        } else {
            0usize
        };
        let need_span = work_total.wrapping_add(64);
        if unlikely(need_span > 0xC0000000usize || (self.epoch_base as usize).wrapping_add(need_span) > 0xE0000000usize) {
            self.epoch_base = 1;
            if self.ht_fast.len() > 0 {
                unsafe ptr::write_bytes(self.ht_fast.as_mut_ptr() as *mut u8, 0, self.ht_fast.len().wrapping_mul(4));
            }
            if self.ht_long.len() > 0 {
                unsafe ptr::write_bytes(self.ht_long.as_mut_ptr() as *mut u8, 0, self.ht_long.len().wrapping_mul(8));
            }
            if self.chain.len() > 0 {
                unsafe ptr::write_bytes(self.chain.as_mut_ptr() as *mut u8, 0, self.chain.len().wrapping_mul(8));
            }
            if self.row_pos.len() > 0 {
                unsafe ptr::write_bytes(self.row_pos.as_mut_ptr() as *mut u8, 0, self.row_pos.len().wrapping_mul(4));
            }
            if self.opt_ht.len() > 0 {
                unsafe ptr::write_bytes(self.opt_ht.as_mut_ptr() as *mut u8, 0, self.opt_ht.len().wrapping_mul(4));
            }
            if self.opt_bt.len() > 0 {
                unsafe ptr::write_bytes(self.opt_bt.as_mut_ptr() as *mut u8, 0, self.opt_bt.len().wrapping_mul(4));
            }
            if self.opt_ht3.len() > 0 {
                unsafe ptr::write_bytes(self.opt_ht3.as_mut_ptr() as *mut u8, 0, self.opt_ht3.len().wrapping_mul(4));
            }
            if self.opt_ch3.len() > 0 {
                unsafe ptr::write_bytes(self.opt_ch3.as_mut_ptr() as *mut u8, 0, self.opt_ch3.len().wrapping_mul(4));
            }
        }
        if level <= 2 {
            if self.ht_fast.len() < HASH_FAST_SIZE {
                self.ht_fast.resize_default(HASH_FAST_SIZE);
                self.fast_ep24 = 1;
            }
            if work_total < 0xE00000usize {
                if self.fast_ep24 == 0 || (self.fast_ep24 as usize).wrapping_add(work_total).wrapping_add(64) >= 0xFFFFFFusize {
                    unsafe ptr::write_bytes(self.ht_fast.as_mut_ptr() as *mut u8, 0, HASH_FAST_SIZE.wrapping_mul(4));
                    self.fast_ep24 = 1;
                }
            } else {
                // Force clean 32-bit epoch transition if `ht_fast` previously held 24-bit FP entries.
                if self.fast_ep24 != 0 {
                    unsafe ptr::write_bytes(self.ht_fast.as_mut_ptr() as *mut u8, 0, HASH_FAST_SIZE.wrapping_mul(4));
                    self.fast_ep24 = 0;
                }
            }
        } else if level <= 4 {
            if self.ht_long.len() < HASH_LONG_SIZE {
                self.ht_long.resize_default(HASH_LONG_SIZE);
            }
            if self.chain.len() < HASH_DFAST_SHORT_SIZE {
                self.chain.resize_default(HASH_DFAST_SHORT_SIZE);
            }
        } else if level <= 12 {
            let need_w: usize = if level <= 8 {
                16usize
            } else {
                32usize
            };
            let need_entries = ROW_NUM.wrapping_mul(need_w);
            if self.row_tags.len() < need_entries {
                self.row_tags.resize_default(need_entries);
            } else {
                // Zero only active `row_tags` (`128 KiB` for L6, `256 KiB` for L9 -> `3 us`):
                // since all live tags have bit 7 set (`0x80..0xFF`), empty slots NEVER false-trigger NEON!
                unsafe ptr::write_bytes(self.row_tags.as_mut_ptr(), 0, need_entries);
            }
            if self.row_pos.len() < need_entries {
                self.row_pos.resize_default(need_entries);
            }
            if self.row_head.len() < ROW_NUM {
                self.row_head.resize_default(ROW_NUM);
            }
            if self.row_w != need_w {
                unsafe ptr::write_bytes(self.row_head.as_mut_ptr(), 0, ROW_NUM);
                self.row_w = need_w;
            }
        } else {
            if self.ht_long.len() < HASH_CHAIN_SIZE {
                self.ht_long.resize_default(HASH_CHAIN_SIZE);
            }
            if self.opt_ht.len() < OPT_HT_SIZE {
                self.opt_ht.resize_default(OPT_HT_SIZE);
            }
            if self.opt_bt.len() < OPT_BT_SIZE.wrapping_mul(2) {
                self.opt_bt.resize_default(OPT_BT_SIZE.wrapping_mul(2));
            }
            if self.opt_ht3.len() < OPT_HT3_SIZE {
                self.opt_ht3.resize_default(OPT_HT3_SIZE);
            }
            if self.opt_ch3.len() < OPT_CH3_SIZE {
                self.opt_ch3.resize_default(OPT_CH3_SIZE);
            }
            self.init_opt_costs();
        }

        let ep = if level <= 2 && work_total < 0xE00000usize {
            self.fast_ep24
        } else {
            self.epoch_base
        };

        // Seed dictionary content into hash tables when present.
        if dict_prefix_len >= 8 {
            self.seed_dict(work_ptr, dict_prefix_len, level, ep, chain_size, work_total < 0xE00000usize);
        }

        let mut rep1: usize = 1;
        let mut rep2: usize = 4;
        let mut rep3: usize = 8;

        let mut block_start = dict_prefix_len;
        while block_start < work_total {
            let rem = work_total.wrapping_sub(block_start);
            let mut bsize = if rem > tbl::ZSTD_BLOCK_SIZE_MAX {
                tbl::ZSTD_BLOCK_SIZE_MAX
            } else {
                rem
            };
            if level >= 17 && bsize >= 65536 && unsafe Self::should_split_block(work_ptr + block_start, bsize) {
                bsize >>= 1;
            }
            let is_last = block_start.wrapping_add(bsize) == work_total;
            self.encode_block(
                work_ptr,
                block_start,
                bsize,
                ep,
                chain_size,
                max_window,
                level,
                is_last,
                work_total < 0xE00000usize,
                &mut rep1,
                &mut rep2,
                &mut rep3,
                out,
            );
            block_start = block_start.wrapping_add(bsize);
        }

        // Advance epoch strictly past all tags written by this frame (0 `memset` on next frame!).
        if level <= 2 && work_total < 0xE00000usize {
            self.fast_ep24 = ep.wrapping_add(work_total as u32).wrapping_add(64);
        } else {
            self.epoch_base = self.epoch_base.wrapping_add(work_total as u32).wrapping_add(64);
        }

        if opts.checksum {
            let h = (ck::xxh64(0, src) & 0xFFFFFFFF) as u32;
            endian::append_le::<u32>(out, h);
        }
        return out.len().wrapping_sub(start_out);
    }

    // Detect pre-LZ77 entropy-shift block split via exact Q4 Shannon divergence between left and right halves.
    unsafe const fn should_split_block(p: *const u8, bsize: usize) bool {
        let half = bsize >> 1;
        let rlen = bsize.wrapping_sub(half);
        let mut c0: [u32; 256] = [0; 256];
        let mut c1: [u32; 256] = [0; 256];
        let _ = hist_u8_4x(p, half, &mut c0[0]);
        let _ = hist_u8_4x(p + half, rlen, &mut c1[0]);
        let l_tot = log2_q4(bsize as u32) as u64;
        let l_h0 = log2_q4(half as u32) as u64;
        let l_h1 = log2_q4(rlen as u32) as u64;
        let mut h_whole: u64 = 0;
        let mut h_split: u64 = 0;
        for s in 0..256usize {
            let a = c0[s];
            let b = c1[s];
            let tot = a.wrapping_add(b);
            if tot > 0 {
                h_whole = h_whole.wrapping_add((tot as u64).wrapping_mul(l_tot.wrapping_sub(log2_q4(tot))));
                if a > 0 {
                    h_split = h_split.wrapping_add((a as u64).wrapping_mul(l_h0.wrapping_sub(log2_q4(a))));
                }
                if b > 0 {
                    h_split = h_split.wrapping_add((b as u64).wrapping_mul(l_h1.wrapping_sub(log2_q4(b))));
                }
            }
        }
        return h_split.wrapping_add(49152) < h_whole;
    }

    // Estimate combined Q4 Shannon entropy (in Q4 bits) of a post-LZ77 `(seqs[s0..s1], lits[l0..l1])` range.
    unsafe const fn range_entropy_q4(lits_p: *const u8, l0: usize, l1: usize, seq_cp: *const u32, s0: usize, s1: usize) u64 {
        let mut h: u64 = 0;
        let ln = l1.wrapping_sub(l0);
        if ln > 0 {
            let mut lc: [u32; 256] = [0; 256];
            let _ = hist_u8_4x(lits_p + l0, ln, &mut lc[0]);
            let lt = log2_q4(ln as u32) as u64;
            for i in 0..256usize {
                let c = lc[i];
                if c > 0 {
                    h = h.wrapping_add((c as u64).wrapping_mul(lt.wrapping_sub(log2_q4(c))));
                }
            }
        }
        let sn = s1.wrapping_sub(s0);
        if sn > 0 {
            let mut llc: [u32; 36] = [0; 36];
            let mut mlc: [u32; 53] = [0; 53];
            let mut ofc: [u32; 32] = [0; 32];
            let mut i = s0;
            while i < s1 {
                let pk = *(seq_cp + i);
                let a = (pk & 0xFF) as usize;
                let b = (pk >> 8 & 0xFF) as usize;
                let c = (pk >> 16) as usize;
                llc[a] = llc[a].wrapping_add(1);
                mlc[b] = mlc[b].wrapping_add(1);
                ofc[c] = ofc[c].wrapping_add(1);
                i = i.wrapping_add(1);
            }
            let st = log2_q4(sn as u32) as u64;
            for j in 0..36usize {
                let c = llc[j];
                if c > 0 {
                    h = h.wrapping_add((c as u64).wrapping_mul(st.wrapping_sub(log2_q4(c))));
                }
            }
            for j in 0..53usize {
                let c = mlc[j];
                if c > 0 {
                    h = h.wrapping_add((c as u64).wrapping_mul(st.wrapping_sub(log2_q4(c))));
                }
            }
            for j in 0..32usize {
                let c = ofc[j];
                if c > 0 {
                    h = h.wrapping_add((c as u64).wrapping_mul(st.wrapping_sub(log2_q4(c))));
                }
            }
        }
        return h;
    }

    fn seed_dict(
        self: &mut ZstdCompressor,
        base: *const u8,
        dlen: usize,
        level: u32,
        ep: u32,
        chain_size: usize,
        use_fp8: bool,
    ) {
        let lim = dlen.wrapping_sub(8);
        if level <= 2 {
            let ht: *mut u32 = &mut self.ht_fast[0];
            let mut p: usize = 1;
            while p < lim {
                let v = unsafe fse::read_le_u64(base + p);
                let m = if level == 1 {
                    hash_fast_mul::<7>(v)
                } else {
                    hash_fast_mul::<5>(v)
                };
                let h = (m >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                let tag = ep.wrapping_add(p as u32);
                unsafe {
                    *(ht + h) = if use_fp8 {
                        tag | m as u32 & 0xFF000000u32
                    } else {
                        tag
                    };
                }
                p = p.wrapping_add(1);
            }
        } else if level <= 4 {
            let hts: *mut u64 = &mut self.chain[0];
            let htl: *mut u64 = &mut self.ht_long[0];
            let mut p: usize = 1;
            while p < lim {
                let v = unsafe fse::read_le_u64(base + p);
                let v7 = v & 0xFFFFFFFFFFFFFFu64;
                let tag = ep.wrapping_add(p as u32) as u64;
                let fp_l = ((v7 ^ v7 >> 24) & 0xFFFFFFFFu64) << 32;
                let fp_s = (v & 0xFFFFFFFFu64) << 32;
                unsafe {
                    *(hts + hash5(v, HASH_DFAST_SHORT_LOG)) = tag | fp_s;
                    *(htl + hash7(v, HASH_LONG_LOG)) = tag | fp_l;
                }
                p = p.wrapping_add(1);
            }
        } else if level <= 12 {
            let tags: *mut u8 = &mut self.row_tags[0];
            let pos: *mut u32 = &mut self.row_pos[0];
            let head: *mut u8 = &mut self.row_head[0];
            let rw: usize = if level <= 8 {
                16usize
            } else {
                32usize
            };
            let rmask = rw.wrapping_sub(1);
            let mut p: usize = 1;
            while p < lim {
                let v64 = unsafe fse::read_le_u64(base + p);
                let h = (v64 & 0xFFFFFFFFFFu64).wrapping_mul(HASH_PRIME7);
                let row = (h >> 64u32.wrapping_sub(ROW_LOG)) as usize;
                let tag = (h >> 64u32.wrapping_sub(ROW_LOG).wrapping_sub(8)) as u8 | 0x80u8;
                let ep_p = ep.wrapping_add(p as u32);
                unsafe {
                    let hp = head + row;
                    let nh = ((*hp) as usize).wrapping_sub(1) & rmask;
                    *hp = nh as u8;
                    let slot = row.wrapping_mul(rw).wrapping_add(nh);
                    *(tags + slot) = tag;
                    *(pos + slot) = ep_p;
                }
                p = p.wrapping_add(1);
            }
        } else {
            let ht = self.opt_ht.as_mut_ptr();
            let bt = self.opt_bt.as_mut_ptr();
            let ht3: *mut u32 = &mut self.opt_ht3[0];
            let ch3: *mut u32 = &mut self.opt_ch3[0];
            let htl: *mut u64 = &mut self.ht_long[0];
            let cmask = chain_size.wrapping_sub(1);
            let ch3_mask = OPT_CH3_SIZE.wrapping_sub(1);
            let match_limit = unsafe {
                base + dlen
            };
            let min_tag = ep;
            let mut p: usize = 1;
            while p < lim {
                let v64 = unsafe fse::read_le_u64(base + p);
                let v32 = v64 as u32;
                let v7 = v64 & 0xFFFFFFFFFFFFFFu64;
                let hl = (v7.wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(HASH_CHAIN_LOG)) as usize;
                let fp_l = ((v7 ^ v7 >> 24) & 0xFFFFFFFFu64) << 32;
                let tag = ep.wrapping_add(p as u32);
                let h3 = hash3(v32, OPT_HT3_LOG);
                unsafe {
                    *(ch3 + (p & ch3_mask)) = *(ht3 + h3);
                    *(ht3 + h3) = tag;
                    *(htl + hl) = tag as u64 | fp_l;
                    Self::bt_insert_only(ht, bt, base, match_limit, ep, min_tag, cmask, p, 12);
                }
                p = p.wrapping_add(1);
            }
        }
    }

    // Check if `blk[0..bsize]` consists of a single repeated byte (fast 8-byte SWAR scan).
    const fn is_all_same_byte(p: *const u8, bsize: usize) bool {
        if bsize < 4 {
            return false;
        }
        let b0 = unsafe *p;
        let pat: u64 = (b0 as u64).wrapping_mul(0x0101010101010101u64);
        let mut i: usize = 0;
        while i + 8 <= bsize {
            if unsafe fse::read_le_u64(p + i) != pat {
                return false;
            }
            i = i.wrapping_add(8);
        }
        while i < bsize {
            if unsafe *(p + i) != b0 {
                return false;
            }
            i = i.wrapping_add(1);
        }
        return true;
    }

    fn emit_block_header(out: &mut Vector<u8>, is_last: bool, btype: u8, bsize: usize) {
        let bh: u32 = if is_last {
            1u32
        } else {
            0u32
        } | btype as u32 << 1 | bsize as u32 << 3;
        out.push(bh as u8);
        out.push((bh >> 8) as u8);
        out.push((bh >> 16) as u8);
    }

    fn encode_block(
        self: &mut ZstdCompressor,
        base: *const u8,
        block_start: usize,
        bsize: usize,
        ep: u32,
        chain_size: usize,
        max_window: usize,
        level: u32,
        is_last: bool,
        use_fp8: bool,
        rep1: &mut usize,
        rep2: &mut usize,
        rep3: &mut usize,
        out: &mut Vector<u8>,
    ) {
        let blk_ptr = unsafe {
            base + block_start
        };
        if Self::is_all_same_byte(blk_ptr, bsize) {
            Self::emit_block_header(out, is_last, tbl::BLOCK_RLE, bsize);
            out.push(unsafe *blk_ptr);
            return;
        }
        if bsize < 24 {
            Self::emit_block_header(out, is_last, tbl::BLOCK_RAW, bsize);
            out.extend_from_slice(unsafe Slice::<u8> { ptr: blk_ptr, len: bsize });
            return;
        }

        // Save repeat offsets in case compressed block is rejected (Raw_Block does not modify reps!).
        let saved_r1 = *rep1;
        let saved_r2 = *rep2;
        let saved_r3 = *rep3;

        self.seqs.clear();
        self.lits.clear();
        // Pre-reserve worst-case sequence & literal buffers so matchers are 100% allocation-free!
        let max_seqs = bsize / 3 + 16;
        if self.seqs.capacity() < max_seqs {
            self.seqs.reserve(max_seqs);
        }
        if self.lits.capacity() < bsize.wrapping_add(64) {
            self.lits.reserve(bsize.wrapping_add(64));
        }

        // ---- Phase 1: LZ77 Match Finding (specialized by compression level) ----
        if level == 1 {
            if likely(use_fp8) {
                self.match_fast_core::<7, 1, 6, 1>(base, block_start, bsize, ep, max_window, rep1, rep2, rep3);
            } else {
                self.match_fast_core::<7, 1, 6, 0>(base, block_start, bsize, ep, max_window, rep1, rep2, rep3);
            }
        } else if level == 2 {
            if likely(use_fp8) {
                self.match_fast_core::<5, 1, 7, 1>(base, block_start, bsize, ep, max_window, rep1, rep2, rep3);
            } else {
                self.match_fast_core::<5, 1, 7, 0>(base, block_start, bsize, ep, max_window, rep1, rep2, rep3);
            }
        } else if level <= 4 {
            self.match_dfast(base, block_start, bsize, ep, max_window, rep1, rep2, rep3);
        } else if level <= 8 {
            let cap_ins: usize = if level <= 6 {
                4usize
            } else {
                8usize
            };
            let nice_len: usize = if level <= 6 {
                48usize
            } else {
                64usize
            };
            self.match_lazy_row::<16, 0>(base, block_start, bsize, ep, max_window, cap_ins, nice_len, rep1, rep2, rep3);
        } else if level <= 12 {
            let cap_ins: usize = if level == 9 {
                12usize
            } else {
                16usize
            };
            self.match_lazy_row::<32, 1>(base, block_start, bsize, ep, max_window, cap_ins, 64, rep1, rep2, rep3);
        } else {
            let max_probes: usize = switch level {
                13 => 16,
                14 => 24,
                15 => 36,
                16 => 52,
                17 => 72,
                18 => 96,
                _ => 128,
            };
            self.match_opt(base, block_start, bsize, ep, chain_size, max_window, max_probes, rep1, rep2, rep3);
        }

        // ---- Phase 2: Exact-Byte Post-LZ77 Adaptive Block Splitting (L18-L19) + Zero-Copy Entropy Coding ----
        let total_seqs = self.seqs.len();
        let total_lits = self.lits.len();
        if unlikely(level >= 18 && bsize >= 16384 && total_seqs >= 128) {
            self.encode_block_with_split(
                blk_ptr,
                bsize,
                level,
                is_last,
                total_seqs,
                total_lits,
                saved_r1,
                saved_r2,
                saved_r3,
                rep1,
                rep2,
                rep3,
                out,
            );
            return;
        }
        let hdr_off = out.len();
        out.push(0);
        out.push(0);
        out.push(0);
        let payload_start = out.len();
        let ok = self.encode_entropy_range(0, total_seqs, 0, total_lits, bsize, level, out);
        let comp_len = out.len().wrapping_sub(payload_start);
        if !ok || comp_len >= bsize {
            // Incompressible block -> truncate back, restore repeat offsets, emit Raw_Block.
            out.truncate(hdr_off);
            *rep1 = saved_r1;
            *rep2 = saved_r2;
            *rep3 = saved_r3;
            Self::emit_block_header(out, is_last, tbl::BLOCK_RAW, bsize);
            out.extend_from_slice(unsafe Slice::<u8> { ptr: blk_ptr, len: bsize });
            return;
        }
        let bh: u32 = if is_last {
            1u32
        } else {
            0u32
        } | tbl::BLOCK_COMPRESSED as u32 << 1 | comp_len as u32 << 3;
        unsafe {
            let hp = out.as_mut_ptr() + hdr_off;
            *hp = bh as u8;
            *(hp + 1) = (bh >> 8) as u8;
            *(hp + 2) = (bh >> 16) as u8;
        }
        // Save full-block Huffman bit lengths for optimal DP at L13-L17.
        if unlikely(level >= 13) && self.prev_huff.valid && total_lits >= 512 {
            self.opt_huff_nb = self.prev_huff.nb_bits;
            self.opt_huff_valid = true;
        }
    }

    // L18-L19 entropy coding + exact-byte monotonic binary block splitting (kept out-of-line so
    // `encode_block` does not allocate or copy ~14 KiB of saved FSE/Huffman tables at L1-L17).
    @cold
    @noinline
    fn encode_block_with_split(
        self: &mut ZstdCompressor,
        blk_ptr: *const u8,
        bsize: usize,
        level: u32,
        is_last: bool,
        total_seqs: usize,
        total_lits: usize,
        saved_r1: usize,
        saved_r2: usize,
        saved_r3: usize,
        rep1: &mut usize,
        rep2: &mut usize,
        rep3: &mut usize,
        out: &mut Vector<u8>,
    ) {
        let saved_huff_pre = self.prev_huff;
        let saved_ll_pre = self.prev_ll;
        let saved_ml_pre = self.prev_ml;
        let saved_of_pre = self.prev_of;
        let hdr_off = out.len();
        out.push(0);
        out.push(0);
        out.push(0);
        let payload_start = out.len();
        let ok = self.encode_entropy_range(0, total_seqs, 0, total_lits, bsize, level, out);
        let comp_len = out.len().wrapping_sub(payload_start);
        if !ok || comp_len >= bsize {
            out.truncate(hdr_off);
            *rep1 = saved_r1;
            *rep2 = saved_r2;
            *rep3 = saved_r3;
            Self::emit_block_header(out, is_last, tbl::BLOCK_RAW, bsize);
            out.extend_from_slice(unsafe Slice::<u8> { ptr: blk_ptr, len: bsize });
            return;
        }
        let bh: u32 = if is_last {
            1u32
        } else {
            0u32
        } | tbl::BLOCK_COMPRESSED as u32 << 1 | comp_len as u32 << 3;
        unsafe {
            let hp = out.as_mut_ptr() + hdr_off;
            *hp = bh as u8;
            *(hp + 1) = (bh >> 8) as u8;
            *(hp + 2) = (bh >> 16) as u8;
        }
        // Save full-block Huffman bit lengths for optimal DP before sub-block splitting can replace `prev_huff`.
        if self.prev_huff.valid && total_lits >= 512 {
            self.opt_huff_nb = self.prev_huff.nb_bits;
            self.opt_huff_valid = true;
        }
        let unsplit_total = out.len().wrapping_sub(hdr_off);
        let after_unsplit_huff = self.prev_huff;
        let after_unsplit_ll = self.prev_ll;
        let after_unsplit_ml = self.prev_ml;
        let after_unsplit_of = self.prev_of;
        let after_unsplit_ll_cost = self.opt_ll_cost;
        let after_unsplit_ml_cost = self.opt_ml_cost;
        let after_unsplit_of_cost = self.opt_of_cost;
        self.prev_huff = saved_huff_pre;
        self.prev_ll = saved_ll_pre;
        self.prev_ml = saved_ml_pre;
        self.prev_of = saved_of_pre;
        let mut split_buf = Vector::<u8>::with_capacity(unsplit_total.wrapping_add(64));
        if self.try_encode_split_block(bsize, level, is_last, unsplit_total, &mut split_buf) && split_buf.len() < unsplit_total {
            out.truncate(hdr_off);
            out.extend_from_slice(&split_buf);
        } else {
            self.prev_huff = after_unsplit_huff;
            self.prev_ll = after_unsplit_ll;
            self.prev_ml = after_unsplit_ml;
            self.prev_of = after_unsplit_of;
        }
        // Keep full-block FSE price estimates for the next block (not a tiny tail sub-block's counts).
        self.opt_ll_cost = after_unsplit_ll_cost;
        self.opt_ml_cost = after_unsplit_ml_cost;
        self.opt_of_cost = after_unsplit_of_cost;
    }

    // Encode a single sub-block `(s0..s1, l0..l1)` with its 3-byte RFC 8878 block header into `out`.
    @cold
    @noinline
    fn encode_subblock_hdr(
        self: &mut ZstdCompressor,
        s0: usize,
        sn: usize,
        l0: usize,
        ln: usize,
        bs: usize,
        level: u32,
        sub_last: bool,
        out: &mut Vector<u8>,
    ) bool {
        let hdr_off = out.len();
        out.push(0);
        out.push(0);
        out.push(0);
        let payload_start = out.len();
        let ok = self.encode_entropy_range(s0, sn, l0, ln, bs, level, out);
        let comp_len = out.len().wrapping_sub(payload_start);
        if !ok || comp_len >= bs {
            out.truncate(hdr_off);
            return false;
        }
        let bh: u32 = if sub_last {
            1u32
        } else {
            0u32
        } | tbl::BLOCK_COMPRESSED as u32 << 1 | comp_len as u32 << 3;
        unsafe {
            let hp = out.as_mut_ptr() + hdr_off;
            *hp = bh as u8;
            *(hp + 1) = (bh >> 8) as u8;
            *(hp + 2) = (bh >> 16) as u8;
        }
        return true;
    }

    // Exact-byte monotonic post-LZ77 binary block splitter (0 extra LZ77 work, `ZSTD_splitBlock` style):
    // at every split round (1 -> 2 -> 4 -> 8), tests exact encoded bytes of splitting each sub-block
    // independently, keeping ONLY splits that strictly reduce total encoded bytes!
    @cold
    @noinline
    fn try_encode_split_block(
        self: &mut ZstdCompressor,
        bsize: usize,
        level: u32,
        is_last: bool,
        unsplit_total: usize,
        out: &mut Vector<u8>,
    ) bool {
        let num_seq = self.seqs.len();
        let total_lits = self.lits.len();
        if self.seq_codes.capacity() < num_seq {
            self.seq_codes.reserve(num_seq);
        }
        let seq_p = self.seqs.as_ptr();
        let seq_cp = self.seq_codes.as_mut_ptr();
        let mut dummy_ll: [u32; 36] = [0; 36];
        let mut dummy_ml: [u32; 53] = [0; 53];
        let mut dummy_of: [u32; 32] = [0; 32];
        unsafe seq_codes_and_hist(seq_p, num_seq, seq_cp, &mut dummy_ll[0], &mut dummy_ml[0], &mut dummy_of[0]);

        let lits_p = self.lits.as_ptr();
        // Track up to 8 sub-blocks plus exact per-subblock encoded byte size.
        let mut sb_s0: [usize; 8] = [0; 8];
        let mut sb_s1: [usize; 8] = [0; 8];
        let mut sb_l0: [usize; 8] = [0; 8];
        let mut sb_l1: [usize; 8] = [0; 8];
        let mut sb_bs: [usize; 8] = [0; 8];
        let mut sb_enc: [usize; 8] = [0; 8];
        sb_s0[0] = 0;
        sb_s1[0] = num_seq;
        sb_l0[0] = 0;
        sb_l1[0] = total_lits;
        sb_bs[0] = bsize;
        sb_enc[0] = unsplit_total;
        let mut n_sub: usize = 1;

        const SPLIT_MIN_GAIN_Q4: u64 = 2048;
        let init_huff = self.prev_huff;
        let init_ll = self.prev_ll;
        let init_ml = self.prev_ml;
        let init_of = self.prev_of;
        let mut probe_buf = Vector::<u8>::with_capacity(unsplit_total.wrapping_add(64));

        // 3 rounds of exact-byte monotonic binary splitting (1 -> 2 -> 4 -> up to 8 sub-blocks),
        // testing 7 eighth-cuts (1/8..7/8) via fast Q4 entropy and verifying exact encoded bytes!
        for _round in 0..3usize {
            let mut next_s0: [usize; 8] = [0; 8];
            let mut next_s1: [usize; 8] = [0; 8];
            let mut next_l0: [usize; 8] = [0; 8];
            let mut next_l1: [usize; 8] = [0; 8];
            let mut next_bs: [usize; 8] = [0; 8];
            let mut next_enc: [usize; 8] = [0; 8];
            let mut next_n: usize = 0;
            let mut any_split = false;

            self.prev_huff = init_huff;
            self.prev_ll = init_ll;
            self.prev_ml = init_ml;
            self.prev_of = init_of;

            for idx in 0..n_sub {
                let s0 = sb_s0[idx];
                let s1 = sb_s1[idx];
                let l0 = sb_l0[idx];
                let l1 = sb_l1[idx];
                let bs = sb_bs[idx];
                let cur_enc = sb_enc[idx];
                let sn = s1.wrapping_sub(s0);
                let sub_last = is_last && idx.wrapping_add(1) == n_sub;
                let mut did_split = false;

                if next_n.wrapping_add(2) <= 8 && sn >= 128 && bs >= 8192 {
                    let h_whole = unsafe Self::range_entropy_q4(lits_p, l0, l1, seq_cp, s0, s1);
                    let mut best_gain: u64 = SPLIT_MIN_GAIN_Q4;
                    let mut best_ms: usize = 0;
                    let mut best_ml: usize = 0;
                    let mut best_lbs: usize = 0;
                    let mut cur_i = s0;
                    let mut acc_l: usize = 0;
                    let mut acc_bs: usize = 0;
                    for ci in 1..8usize {
                        let mid_s = s0.wrapping_add(sn.wrapping_mul(ci) >> 3);
                        while cur_i < mid_s {
                            let sq = unsafe *(seq_p + cur_i);
                            let ll = seq_ll(sq) as usize;
                            let ml = (seq_ml3(sq) as usize).wrapping_add(3);
                            acc_l = acc_l.wrapping_add(ll);
                            acc_bs = acc_bs.wrapping_add(ll).wrapping_add(ml);
                            cur_i = cur_i.wrapping_add(1);
                        }
                        let right_bs = bs.wrapping_sub(acc_bs);
                        if acc_bs >= 2048 && right_bs >= 2048 {
                            let mid_l = l0.wrapping_add(acc_l);
                            let h_left = unsafe Self::range_entropy_q4(lits_p, l0, mid_l, seq_cp, s0, mid_s);
                            let h_right = unsafe Self::range_entropy_q4(lits_p, mid_l, l1, seq_cp, mid_s, s1);
                            let h_sum = h_left.wrapping_add(h_right);
                            if h_sum < h_whole {
                                let gain = h_whole.wrapping_sub(h_sum);
                                if gain > best_gain {
                                    best_gain = gain;
                                    best_ms = mid_s;
                                    best_ml = mid_l;
                                    best_lbs = acc_bs;
                                }
                            }
                        }
                    }
                    if best_ms > 0 {
                        // Exact-byte verification of THIS split independently!
                        let pre_huff = self.prev_huff;
                        let pre_ll = self.prev_ll;
                        let pre_ml = self.prev_ml;
                        let pre_of = self.prev_of;
                        probe_buf.clear();
                        let ok_l = self.encode_subblock_hdr(
                            s0,
                            best_ms.wrapping_sub(s0),
                            l0,
                            best_ml.wrapping_sub(l0),
                            best_lbs,
                            level,
                            false,
                            &mut probe_buf,
                        );
                        let len_l = probe_buf.len();
                        let ok_r = ok_l && self.encode_subblock_hdr(
                            best_ms,
                            s1.wrapping_sub(best_ms),
                            best_ml,
                            l1.wrapping_sub(best_ml),
                            bs.wrapping_sub(best_lbs),
                            level,
                            sub_last,
                            &mut probe_buf,
                        );
                        // Re-populate `ll_cp`/`ml_cp`/`of_cp` only if needed? No: `encode_entropy_range` overwrote
                        // `ll_cp[0..sn]`, so refresh only on next round if we actually split!
                        if ok_r && probe_buf.len() < cur_enc {
                            next_s0[next_n] = s0;
                            next_s1[next_n] = best_ms;
                            next_l0[next_n] = l0;
                            next_l1[next_n] = best_ml;
                            next_bs[next_n] = best_lbs;
                            next_enc[next_n] = len_l;
                            next_n = next_n.wrapping_add(1);
                            next_s0[next_n] = best_ms;
                            next_s1[next_n] = s1;
                            next_l0[next_n] = best_ml;
                            next_l1[next_n] = l1;
                            next_bs[next_n] = bs.wrapping_sub(best_lbs);
                            next_enc[next_n] = probe_buf.len().wrapping_sub(len_l);
                            next_n = next_n.wrapping_add(1);
                            did_split = true;
                            any_split = true;
                        } else {
                            self.prev_huff = pre_huff;
                            self.prev_ll = pre_ll;
                            self.prev_ml = pre_ml;
                            self.prev_of = pre_of;
                        }
                        // Restore full `seq_cp` after `encode_entropy_range` reused `[0..sub_sn]`.
                        unsafe seq_codes_and_hist(
                            seq_p,
                            num_seq,
                            seq_cp,
                            &mut dummy_ll[0],
                            &mut dummy_ml[0],
                            &mut dummy_of[0],
                        );
                    }
                }
                if !did_split {
                    // Advance entropy repeat state for subsequent sub-blocks in this round if more remain.
                    if idx.wrapping_add(1) < n_sub {
                        probe_buf.clear();
                        let _ = self.encode_subblock_hdr(
                            s0,
                            sn,
                            l0,
                            l1.wrapping_sub(l0),
                            bs,
                            level,
                            sub_last,
                            &mut probe_buf,
                        );
                        unsafe seq_codes_and_hist(
                            seq_p,
                            num_seq,
                            seq_cp,
                            &mut dummy_ll[0],
                            &mut dummy_ml[0],
                            &mut dummy_of[0],
                        );
                    }
                    next_s0[next_n] = s0;
                    next_s1[next_n] = s1;
                    next_l0[next_n] = l0;
                    next_l1[next_n] = l1;
                    next_bs[next_n] = bs;
                    next_enc[next_n] = cur_enc;
                    next_n = next_n.wrapping_add(1);
                }
            }
            if !any_split {
                break;
            }
            for j in 0..next_n {
                sb_s0[j] = next_s0[j];
                sb_s1[j] = next_s1[j];
                sb_l0[j] = next_l0[j];
                sb_l1[j] = next_l1[j];
                sb_bs[j] = next_bs[j];
                sb_enc[j] = next_enc[j];
            }
            n_sub = next_n;
        }

        if n_sub <= 1 {
            self.prev_huff = init_huff;
            self.prev_ll = init_ll;
            self.prev_ml = init_ml;
            self.prev_of = init_of;
            return false;
        }

        // Emit final winning sub-block partition starting cleanly from `init_*` entropy repeat state!
        let saved_out = out.len();
        self.prev_huff = init_huff;
        self.prev_ll = init_ll;
        self.prev_ml = init_ml;
        self.prev_of = init_of;
        for idx in 0..n_sub {
            let s0 = sb_s0[idx];
            let sn = sb_s1[idx].wrapping_sub(s0);
            let l0 = sb_l0[idx];
            let ln = sb_l1[idx].wrapping_sub(l0);
            let bs = sb_bs[idx];
            let sub_last = is_last && idx.wrapping_add(1) == n_sub;
            if !self.encode_subblock_hdr(s0, sn, l0, ln, bs, level, sub_last, out) {
                out.truncate(saved_out);
                self.prev_huff = init_huff;
                self.prev_ll = init_ll;
                self.prev_ml = init_ml;
                self.prev_of = init_of;
                return false;
            }
        }
        return true;
    }

    // ---- Strategy 1: Fast (L1-L2) — pure-leaf 0-spill 2x-parallel `hash5` (`FP5=1` rejects bogus 4B matches!) ----
    // ---- Strategy 1: Pure-Leaf 0-Spill 2x Software-Pipelined Fast Matcher (L1-L2) ----
    @noinline
    const fn match_fast_core<const HASH_B: usize, const BASE_STEP: usize, const ACCEL_SHIFT: usize, const FP5: usize>(
        self: &mut ZstdCompressor,
        base: *const u8,
        block_start: usize,
        bsize: usize,
        ep: u32,
        max_window: usize,
        rep1_io: &mut usize,
        rep2_io: &mut usize,
        rep3_io: &mut usize,
    ) {
        let ht: *mut u32 = &mut self.ht_fast[0];
        let seq_base = self.seqs.as_mut_ptr();
        let mut seq_cur = seq_base;
        let mut rep1 = *rep1_io;
        let mut rep2 = *rep2_io;
        let mut rep3 = *rep3_io;
        let block_end = block_start.wrapping_add(bsize);
        let mflimit = block_end.wrapping_sub(16);
        let match_limit = unsafe {
            base + block_end
        };
        let min_pos = if block_end > max_window {
            block_end.wrapping_sub(max_window)
        } else {
            0usize
        };
        let min_tag = ep.wrapping_add(min_pos as u32);
        let mut anchor = block_start;
        let mut ip = if block_start == 0 {
            1usize
        } else {
            block_start
        };
        let lit_base = self.lits.as_mut_ptr();
        let mut lit_p = lit_base;

        while ip < mflimit {
            // 1-branch SWAR 4-offset `rep1` fast-path: windows `[0..3]..[3..6]` ALL contain byte 3,
            // so `(rdiff & 0xFF000000) != 0` rejects 99.6% of misses in ONE `tst`, while hits skip
            // all hashes, HT probes, and `encode_offset`!
            if likely(ip.wrapping_add(1) >= min_pos.wrapping_add(rep1)) {
                let p1 = ip.wrapping_add(1);
                let rdiff = unsafe {
                    fse::read_le_u64(base + p1) ^ fse::read_le_u64(base + p1.wrapping_sub(rep1))
                };
                if (rdiff & 0xFF000000u64) == 0 {
                    let mut rpos: usize = 0;
                    if rdiff as u32 == 0 {
                        rpos = p1;
                    } else if (rdiff >> 8) as u32 == 0 && ip.wrapping_add(2) < mflimit {
                        rpos = ip.wrapping_add(2);
                    } else if (rdiff >> 16) as u32 == 0 && ip.wrapping_add(3) < mflimit {
                        rpos = ip.wrapping_add(3);
                    } else if (rdiff >> 24) as u32 == 0 && ip.wrapping_add(4) < mflimit {
                        rpos = ip.wrapping_add(4);
                    }
                    if rpos != 0 {
                        let mut rp = rpos.wrapping_sub(rep1);
                        let rep_lim = anchor.wrapping_add(1);
                        while rpos > rep_lim && rp > min_pos && unsafe {
                            *(base + rpos.wrapping_sub(1)) == *(base + rp.wrapping_sub(1))
                        } {
                            rpos = rpos.wrapping_sub(1);
                            rp = rp.wrapping_sub(1);
                        }
                        let mlen = 4usize.wrapping_add(
                            unsafe zstd_count_match(base + rpos + 4, base + rp + 4, match_limit),
                        );
                        let lit_len = rpos.wrapping_sub(anchor);
                        unsafe lz::wild_copy_16(lit_p, base + anchor, lit_len);
                        lit_p = unsafe {
                            lit_p + lit_len
                        };
                        unsafe {
                            *seq_cur = pack_zseq(lit_len, mlen.wrapping_sub(3), 1);
                            seq_cur = seq_cur + 1;
                        }
                        ip = rpos.wrapping_add(mlen);
                        anchor = ip;
                        if ip < mflimit {
                            let p2 = ip.wrapping_sub(2);
                            let v2 = unsafe fse::read_le_u64(base + p2);
                            let m2 = hash_fast_mul::<HASH_B>(v2);
                            let h2 = (m2 >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                            unsafe {
                                *(ht + h2) = if FP5 != 0 {
                                    ep.wrapping_add(p2 as u32) | m2 as u32 & 0xFF000000u32
                                } else {
                                    ep.wrapping_add(p2 as u32)
                                };
                            }
                        }
                        continue;
                    }
                }
            }

            // Two-phase branch-clean probe:
            // - Loop A (near anchor, `ip < anchor + (1 << ACCEL_SHIFT)`): constant `step = 1`, single `u64` load
            //   for `(v0, v1)` AND single `u64` `rep1` XOR (zero `step` math, zero `q` branches!).
            // - Loop B (far from anchor, incompressible spans): zero `rep1` loads, smooth `step = 1 + ((ip - anchor) >> ACCEL_SHIFT)`!
            let mut mpos: usize = 0;
            let mut dist: usize = 0;
            let near_end_raw = anchor.wrapping_add(32usize);
            let near_lim = if likely(ip >= min_pos.wrapping_add(rep1)) {
                if near_end_raw < mflimit {
                    near_end_raw
                } else {
                    mflimit
                }
            } else {
                0usize
            };
            while BASE_STEP == 1 && ip.wrapping_add(1) < near_lim {
                let v0 = unsafe fse::read_le_u64(base + ip);
                let v1 = v0 >> 8;
                let v0_32 = v0 as u32;
                let v1_32 = v1 as u32;
                let m0 = hash_fast_mul::<HASH_B>(v0);
                let m1 = hash_fast_mul::<HASH_B>(v1);
                let h0 = (m0 >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                let h1 = (m1 >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                let m0_32 = m0 as u32;
                let m1_32 = m1 as u32;
                let e0 = unsafe *(ht + h0);
                let e1 = unsafe *(ht + h1);
                unsafe {
                    *(ht + h0) = if FP5 != 0 {
                        ep.wrapping_add(ip as u32) | m0_32 & 0xFF000000u32
                    } else {
                        ep.wrapping_add(ip as u32)
                    };
                }
                if FP5 != 0 {
                    if ((e0 ^ m0_32) & 0xFF000000u32) == 0 {
                        let t0 = e0 & 0x00FFFFFFu32;
                        if t0 >= min_tag {
                            let cand0 = t0.wrapping_sub(ep) as usize;
                            if unsafe fse::read_le_u32(base + cand0) == v0_32 {
                                mpos = cand0;
                                dist = ip.wrapping_sub(cand0);
                                break;
                            }
                        }
                    }
                } else if e0 >= min_tag {
                    let cand0 = e0.wrapping_sub(ep) as usize;
                    if unsafe fse::read_le_u32(base + cand0) == v0_32 {
                        mpos = cand0;
                        dist = ip.wrapping_sub(cand0);
                        break;
                    }
                }
                let rd = v0 ^ unsafe fse::read_le_u64(base + ip.wrapping_sub(rep1));
                if rd as u32 == 0 && ip > anchor {
                    mpos = ip.wrapping_sub(rep1);
                    dist = rep1;
                    break;
                }
                if (rd >> 8) as u32 == 0 {
                    ip = ip.wrapping_add(1);
                    mpos = ip.wrapping_sub(rep1);
                    dist = rep1;
                    break;
                }
                unsafe {
                    *(ht + h1) = if FP5 != 0 {
                        ep.wrapping_add(ip.wrapping_add(1) as u32) | m1_32 & 0xFF000000u32
                    } else {
                        ep.wrapping_add(ip.wrapping_add(1) as u32)
                    };
                }
                if FP5 != 0 {
                    if ((e1 ^ m1_32) & 0xFF000000u32) == 0 {
                        let t1 = e1 & 0x00FFFFFFu32;
                        if t1 >= min_tag {
                            let cand1 = t1.wrapping_sub(ep) as usize;
                            if unsafe fse::read_le_u32(base + cand1) == v1_32 {
                                ip = ip.wrapping_add(1);
                                mpos = cand1;
                                dist = ip.wrapping_sub(cand1);
                                break;
                            }
                        }
                    }
                } else if e1 >= min_tag {
                    let cand1 = e1.wrapping_sub(ep) as usize;
                    if unsafe fse::read_le_u32(base + cand1) == v1_32 {
                        ip = ip.wrapping_add(1);
                        mpos = cand1;
                        dist = ip.wrapping_sub(cand1);
                        break;
                    }
                }
                ip = ip.wrapping_add(2);
            }

            while dist == 0 {
                let step = BASE_STEP.wrapping_add(ip.wrapping_sub(anchor) >> ACCEL_SHIFT);
                let ip_n = ip.wrapping_add(step);
                if unlikely(ip_n >= mflimit) {
                    if ip < mflimit {
                        let v0 = unsafe fse::read_le_u64(base + ip);
                        let v0_32 = v0 as u32;
                        let m0 = hash_fast_mul::<HASH_B>(v0);
                        let h0 = (m0 >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                        let m0_32 = m0 as u32;
                        let e0 = unsafe *(ht + h0);
                        unsafe {
                            *(ht + h0) = if FP5 != 0 {
                                ep.wrapping_add(ip as u32) | m0_32 & 0xFF000000u32
                            } else {
                                ep.wrapping_add(ip as u32)
                            };
                        }
                        if FP5 != 0 {
                            if ((e0 ^ m0_32) & 0xFF000000u32) == 0 {
                                let t0 = e0 & 0x00FFFFFFu32;
                                if t0 >= min_tag {
                                    let cand0 = t0.wrapping_sub(ep) as usize;
                                    if unsafe fse::read_le_u32(base + cand0) == v0_32 {
                                        mpos = cand0;
                                        dist = ip.wrapping_sub(cand0);
                                        break;
                                    }
                                }
                            }
                        } else if e0 >= min_tag {
                            let cand0 = e0.wrapping_sub(ep) as usize;
                            if unsafe fse::read_le_u32(base + cand0) == v0_32 {
                                mpos = cand0;
                                dist = ip.wrapping_sub(cand0);
                                break;
                            }
                        }
                    }
                    break;
                }
                let v0 = unsafe fse::read_le_u64(base + ip);
                let v1 = unsafe fse::read_le_u64(base + ip_n);
                let v0_32 = v0 as u32;
                let v1_32 = v1 as u32;
                let m0 = hash_fast_mul::<HASH_B>(v0);
                let m1 = hash_fast_mul::<HASH_B>(v1);
                let h0 = (m0 >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                let h1 = (m1 >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                let m0_32 = m0 as u32;
                let m1_32 = m1 as u32;
                let e0 = unsafe *(ht + h0);
                let e1 = unsafe *(ht + h1);
                unsafe {
                    *(ht + h0) = if FP5 != 0 {
                        ep.wrapping_add(ip as u32) | m0_32 & 0xFF000000u32
                    } else {
                        ep.wrapping_add(ip as u32)
                    };
                }
                if FP5 != 0 {
                    if ((e0 ^ m0_32) & 0xFF000000u32) == 0 {
                        let t0 = e0 & 0x00FFFFFFu32;
                        if t0 >= min_tag {
                            let cand0 = t0.wrapping_sub(ep) as usize;
                            if unsafe fse::read_le_u32(base + cand0) == v0_32 {
                                mpos = cand0;
                                dist = ip.wrapping_sub(cand0);
                                break;
                            }
                        }
                    }
                } else if e0 >= min_tag {
                    let cand0 = e0.wrapping_sub(ep) as usize;
                    if unsafe fse::read_le_u32(base + cand0) == v0_32 {
                        mpos = cand0;
                        dist = ip.wrapping_sub(cand0);
                        break;
                    }
                }
                unsafe {
                    *(ht + h1) = if FP5 != 0 {
                        ep.wrapping_add(ip_n as u32) | m1_32 & 0xFF000000u32
                    } else {
                        ep.wrapping_add(ip_n as u32)
                    };
                }
                if FP5 != 0 {
                    if ((e1 ^ m1_32) & 0xFF000000u32) == 0 {
                        let t1 = e1 & 0x00FFFFFFu32;
                        if t1 >= min_tag {
                            let cand1 = t1.wrapping_sub(ep) as usize;
                            if unsafe fse::read_le_u32(base + cand1) == v1_32 {
                                ip = ip_n;
                                mpos = cand1;
                                dist = ip_n.wrapping_sub(cand1);
                                break;
                            }
                        }
                    }
                } else if e1 >= min_tag {
                    let cand1 = e1.wrapping_sub(ep) as usize;
                    if unsafe fse::read_le_u32(base + cand1) == v1_32 {
                        ip = ip_n;
                        mpos = cand1;
                        dist = ip_n.wrapping_sub(cand1);
                        break;
                    }
                }
                ip = ip_n.wrapping_add(step);
            }
            if dist == 0 {
                break;
            }

            while ip > anchor && mpos > min_pos && unsafe {
                *(base + ip.wrapping_sub(1)) == *(base + mpos.wrapping_sub(1))
            } {
                ip = ip.wrapping_sub(1);
                mpos = mpos.wrapping_sub(1);
            }

            let mlen = 4usize.wrapping_add(unsafe zstd_count_match(base + ip + 4, base + mpos + 4, match_limit));
            let lit_len = ip.wrapping_sub(anchor);
            unsafe lz::wild_copy_16(lit_p, base + anchor, lit_len);
            lit_p = unsafe {
                lit_p + lit_len
            };
            let off_raw = encode_offset(dist, lit_len, &mut rep1, &mut rep2, &mut rep3);
            unsafe {
                *seq_cur = pack_zseq(lit_len, mlen.wrapping_sub(3), off_raw);
                seq_cur = seq_cur + 1;
            }

            let mstart = ip;
            ip = ip.wrapping_add(mlen);
            anchor = ip;
            if ip < mflimit && mlen >= 8 {
                let pm = mstart.wrapping_add(2);
                let vm = unsafe fse::read_le_u64(base + pm);
                let mm = hash_fast_mul::<HASH_B>(vm);
                let hm = (mm >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                unsafe {
                    *(ht + hm) = if FP5 != 0 {
                        ep.wrapping_add(pm as u32) | mm as u32 & 0xFF000000u32
                    } else {
                        ep.wrapping_add(pm as u32)
                    };
                }
            }
            // Fast `ip - 2` insert + `rep2` chaining.
            while ip < mflimit {
                let p2 = ip.wrapping_sub(2);
                let v2 = unsafe fse::read_le_u64(base + p2);
                let m2 = hash_fast_mul::<HASH_B>(v2);
                let h2 = (m2 >> 64u32.wrapping_sub(HASH_FAST_LOG)) as usize;
                unsafe {
                    *(ht + h2) = if FP5 != 0 {
                        ep.wrapping_add(p2 as u32) | m2 as u32 & 0xFF000000u32
                    } else {
                        ep.wrapping_add(p2 as u32)
                    };
                }
                if likely(ip >= min_pos.wrapping_add(rep2)) {
                    let rp2 = ip.wrapping_sub(rep2);
                    if unsafe {
                        fse::read_le_u32(base + ip) == fse::read_le_u32(base + rp2)
                    } {
                        let rml = 4usize.wrapping_add(
                            unsafe zstd_count_match(base + ip + 4, base + rp2 + 4, match_limit),
                        );
                        let tmp = rep2;
                        rep2 = rep1;
                        rep1 = tmp;
                        unsafe {
                            *seq_cur = pack_zseq(0, rml.wrapping_sub(3), 1);
                            seq_cur = seq_cur + 1;
                        }
                        ip = ip.wrapping_add(rml);
                        anchor = ip;
                        continue;
                    }
                }
                break;
            }
        }

        let tail = block_end.wrapping_sub(anchor);
        if tail > 0 {
            unsafe ptr::copy_nonoverlapping(base + anchor, lit_p, tail);
            lit_p = unsafe {
                lit_p + tail
            };
        }
        unsafe self.seqs.set_len((seq_cur as usize).wrapping_sub(seq_base as usize) >> 3);
        unsafe self.lits.set_len((lit_p - lit_base) as usize);
        *rep1_io = rep1;
        *rep2_io = rep2;
        *rep3_io = rep3;
    }

    // ---- Strategy 2: Double-Fast (L3-L4) — inline 0-spill 2x-short + 1x-long + 2x-rep1 (3 hash ops / 2 B!) ----
    @noinline
    const fn match_dfast(
        self: &mut ZstdCompressor,
        base: *const u8,
        block_start: usize,
        bsize: usize,
        ep: u32,
        max_window: usize,
        rep1_io: &mut usize,
        rep2_io: &mut usize,
        rep3_io: &mut usize,
    ) {
        let hts: *mut u64 = &mut self.chain[0];
        let htl: *mut u64 = &mut self.ht_long[0];
        let seq_base = self.seqs.as_mut_ptr();
        let mut seq_cur = seq_base;
        let mut rep1 = *rep1_io;
        let mut rep2 = *rep2_io;
        let mut rep3 = *rep3_io;
        let block_end = block_start.wrapping_add(bsize);
        let mflimit = block_end.wrapping_sub(16);
        let match_limit = unsafe {
            base + block_end
        };
        let min_pos = if block_end > max_window {
            block_end.wrapping_sub(max_window)
        } else {
            0usize
        };
        let min_tag = ep.wrapping_add(min_pos as u32);
        let mut anchor = block_start;
        let mut ip = if block_start == 0 {
            1usize
        } else {
            block_start
        };
        let lit_base = self.lits.as_mut_ptr();
        let mut lit_p = lit_base;

        while ip < mflimit {
            let mut mpos: usize = 0;
            let mut dist: usize = 0;
            // `match_kind`: 0=none, 1=rep1 (4B+), 2=long (7B+), 3=short (5B+, run lookahead outside loop!).
            let mut match_kind: u32 = 0;

            // SWAR 4-offset `rep1` fast-path right after a match: 2 `u64` loads + 1 XOR checks `ip+1..ip+4`!
            if likely(ip.wrapping_add(1) >= min_pos.wrapping_add(rep1)) {
                let rep_base = unsafe {
                    base + 1 - rep1
                };
                let rdiff = unsafe {
                    fse::read_le_u64(base + ip + 1) ^ fse::read_le_u64(rep_base + ip)
                };
                if rdiff as u32 == 0 {
                    ip = ip.wrapping_add(1);
                    mpos = ip.wrapping_sub(rep1);
                    dist = rep1;
                    match_kind = 1;
                } else if (rdiff >> 8) as u32 == 0 && ip.wrapping_add(2) < mflimit {
                    ip = ip.wrapping_add(2);
                    mpos = ip.wrapping_sub(rep1);
                    dist = rep1;
                    match_kind = 1;
                } else if (rdiff >> 16) as u32 == 0 && ip.wrapping_add(3) < mflimit {
                    ip = ip.wrapping_add(3);
                    mpos = ip.wrapping_sub(rep1);
                    dist = rep1;
                    match_kind = 1;
                } else if (rdiff >> 24) as u32 == 0 && ip.wrapping_add(4) < mflimit {
                    ip = ip.wrapping_add(4);
                    mpos = ip.wrapping_sub(rep1);
                    dist = rep1;
                    match_kind = 1;
                }
            }

            if match_kind == 0 && likely(ip.wrapping_add(1) >= min_pos.wrapping_add(rep1)) {
                let rep_base = unsafe {
                    base + 1 - rep1
                };
                // Inline 0-spill 2x-short + 1x-long: probes `htl` every 2nd step (8B+ matches at `ip_n`
                // are still caught at `ip+2` and back-extended!) and `hts`+`rep1` at BOTH `ip` and `ip_n`!
                while ip < mflimit {
                    let step = 1usize.wrapping_add(ip.wrapping_sub(anchor) >> 5);
                    let ip_n = ip.wrapping_add(step);
                    let v0 = unsafe fse::read_le_u64(base + ip);
                    let v7_0 = v0 & 0xFFFFFFFFFFFFFFu64;
                    let hl0 = (v7_0.wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(HASH_LONG_LOG)) as usize;
                    let hs0 = hash5(v0, HASH_DFAST_SHORT_LOG);
                    let el0 = unsafe *(htl + hl0);
                    let es0 = unsafe *(hts + hs0);
                    let rv0 = unsafe fse::read_le_u32(rep_base + ip);
                    let t0 = ep.wrapping_add(ip as u32) as u64;
                    let fp_l0 = (v7_0 ^ v7_0 >> 24) as u32;
                    unsafe {
                        *(htl + hl0) = t0 | fp_l0 as u64 << 32;
                        *(hts + hs0) = t0 | (v0 & 0xFFFFFFFFu64) << 32;
                    }
                    if unlikely(ip_n >= mflimit) {
                        if rv0 == (v0 >> 8) as u32 {
                            ip = ip.wrapping_add(1);
                            mpos = ip.wrapping_sub(rep1);
                            dist = rep1;
                            match_kind = 1;
                            break;
                        }
                        if (el0 >> 32) as u32 == fp_l0 && el0 as u32 >= min_tag {
                            let cand_l = (el0 as u32).wrapping_sub(ep) as usize;
                            if ((unsafe fse::read_le_u64(base + cand_l) ^ v0) & 0xFFFFFFFFFFFFFFu64) == 0 {
                                mpos = cand_l;
                                dist = ip.wrapping_sub(cand_l);
                                match_kind = 2;
                                break;
                            }
                        }
                        if (es0 >> 32) as u32 == v0 as u32 && es0 as u32 >= min_tag {
                            let cand_s = (es0 as u32).wrapping_sub(ep) as usize;
                            mpos = cand_s;
                            dist = ip.wrapping_sub(cand_s);
                            match_kind = 3;
                            break;
                        }
                        ip = ip_n;
                        break;
                    }
                    let v1 = unsafe fse::read_le_u64(base + ip_n);
                    let hs1 = hash5(v1, HASH_DFAST_SHORT_LOG);
                    let es1 = unsafe *(hts + hs1);
                    let rv1 = unsafe fse::read_le_u32(rep_base + ip_n);
                    if rv0 == (v0 >> 8) as u32 {
                        ip = ip.wrapping_add(1);
                        mpos = ip.wrapping_sub(rep1);
                        dist = rep1;
                        match_kind = 1;
                        break;
                    }
                    if (el0 >> 32) as u32 == fp_l0 && el0 as u32 >= min_tag {
                        let cand_l = (el0 as u32).wrapping_sub(ep) as usize;
                        if ((unsafe fse::read_le_u64(base + cand_l) ^ v0) & 0xFFFFFFFFFFFFFFu64) == 0 {
                            mpos = cand_l;
                            dist = ip.wrapping_sub(cand_l);
                            match_kind = 2;
                            break;
                        }
                    }
                    if (es0 >> 32) as u32 == v0 as u32 && es0 as u32 >= min_tag {
                        let cand_s = (es0 as u32).wrapping_sub(ep) as usize;
                        mpos = cand_s;
                        dist = ip.wrapping_sub(cand_s);
                        match_kind = 3;
                        break;
                    }
                    unsafe {
                        *(hts + hs1) = ep.wrapping_add(ip_n as u32) as u64 | (v1 & 0xFFFFFFFFu64) << 32;
                    }
                    if rv1 == (v1 >> 8) as u32 {
                        ip = ip_n.wrapping_add(1);
                        mpos = ip.wrapping_sub(rep1);
                        dist = rep1;
                        match_kind = 1;
                        break;
                    }
                    if (es1 >> 32) as u32 == v1 as u32 && es1 as u32 >= min_tag {
                        let cand_s = (es1 as u32).wrapping_sub(ep) as usize;
                        ip = ip_n;
                        mpos = cand_s;
                        dist = ip_n.wrapping_sub(cand_s);
                        match_kind = 3;
                        break;
                    }
                    ip = ip_n.wrapping_add(step);
                }
            } else if match_kind == 0 {
                while ip < mflimit {
                    let v = unsafe fse::read_le_u64(base + ip);
                    let v7 = v & 0xFFFFFFFFFFFFFFu64;
                    let hl = (v7.wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(HASH_LONG_LOG)) as usize;
                    let hs = hash5(v, HASH_DFAST_SHORT_LOG);
                    let el = unsafe *(htl + hl);
                    let es = unsafe *(hts + hs);
                    let cur_tag = ep.wrapping_add(ip as u32) as u64;
                    let fp_l = (v7 ^ v7 >> 24) as u32;
                    unsafe {
                        *(htl + hl) = cur_tag | fp_l as u64 << 32;
                        *(hts + hs) = cur_tag | (v & 0xFFFFFFFFu64) << 32;
                    }
                    let ip1 = ip.wrapping_add(1);
                    if ip1 >= min_pos.wrapping_add(rep1) {
                        let rp = ip1.wrapping_sub(rep1);
                        if unsafe fse::read_le_u32(base + rp) == (v >> 8) as u32 {
                            ip = ip1;
                            mpos = rp;
                            dist = rep1;
                            match_kind = 1;
                            break;
                        }
                    }
                    if (el >> 32) as u32 == fp_l && el as u32 >= min_tag {
                        let cand_l = (el as u32).wrapping_sub(ep) as usize;
                        if ((unsafe fse::read_le_u64(base + cand_l) ^ v) & 0xFFFFFFFFFFFFFFu64) == 0 {
                            mpos = cand_l;
                            dist = ip.wrapping_sub(cand_l);
                            match_kind = 2;
                            break;
                        }
                    }
                    if (es >> 32) as u32 == v as u32 && es as u32 >= min_tag {
                        let cand_s = (es as u32).wrapping_sub(ep) as usize;
                        mpos = cand_s;
                        dist = ip.wrapping_sub(cand_s);
                        match_kind = 3;
                        break;
                    }
                    ip = ip.wrapping_add(1usize.wrapping_add(ip.wrapping_sub(anchor) >> 5));
                }
            }
            if match_kind == 0 {
                break;
            }

            // Fast 1-probe long-match (`ip+1`) + `rep1` (`ip+2`) lookahead (halves lookahead L2 misses!).
            if match_kind == 3 {
                let ip1 = ip.wrapping_add(1);
                let v1 = unsafe fse::read_le_u64(base + ip1);
                let v7_1 = v1 & 0xFFFFFFFFFFFFFFu64;
                let hl1 = (v7_1.wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(HASH_LONG_LOG)) as usize;
                let el1 = unsafe *(htl + hl1);
                let fp1 = (v7_1 ^ v7_1 >> 24) as u32;
                unsafe {
                    *(htl + hl1) = ep.wrapping_add(ip1 as u32) as u64 | fp1 as u64 << 32;
                }
                let mut upgraded = false;
                if (el1 >> 32) as u32 == fp1 && el1 as u32 >= min_tag {
                    let cl1 = (el1 as u32).wrapping_sub(ep) as usize;
                    if ((unsafe fse::read_le_u64(base + cl1) ^ v1) & 0xFFFFFFFFFFFFFFu64) == 0 {
                        ip = ip1;
                        mpos = cl1;
                        dist = ip1.wrapping_sub(cl1);
                        match_kind = 2;
                        upgraded = true;
                    }
                }
                if !upgraded {
                    let ip2 = ip.wrapping_add(2);
                    if ip2 >= min_pos.wrapping_add(rep1) {
                        let rp2 = ip2.wrapping_sub(rep1);
                        if unsafe fse::read_le_u32(base + rp2) == (v1 >> 8) as u32 {
                            ip = ip2;
                            mpos = rp2;
                            dist = rep1;
                            match_kind = 1;
                        }
                    }
                }
            }

            if match_kind != 1 {
                while ip > anchor && mpos > min_pos && unsafe {
                    *(base + ip.wrapping_sub(1)) == *(base + mpos.wrapping_sub(1))
                } {
                    ip = ip.wrapping_sub(1);
                    mpos = mpos.wrapping_sub(1);
                }
            }

            let mlen = 4usize.wrapping_add(unsafe zstd_count_match(base + ip + 4, base + mpos + 4, match_limit));
            let lit_len = ip.wrapping_sub(anchor);
            unsafe lz::wild_copy_16(lit_p, base + anchor, lit_len);
            lit_p = unsafe {
                lit_p + lit_len
            };
            let off_raw = encode_offset(dist, lit_len, &mut rep1, &mut rep2, &mut rep3);
            unsafe {
                *seq_cur = pack_zseq(lit_len, mlen.wrapping_sub(3), off_raw);
                seq_cur = seq_cur + 1;
            }

            let mstart = ip;
            ip = ip.wrapping_add(mlen);
            anchor = ip;
            if match_kind != 1 && ip < mflimit && mlen >= 8 {
                let pm = mstart.wrapping_add(2);
                let vm = unsafe fse::read_le_u64(base + pm);
                let vm7 = vm & 0xFFFFFFFFFFFFFFu64;
                let tm = ep.wrapping_add(pm as u32) as u64;
                let fpm = ((vm7 ^ vm7 >> 24) & 0xFFFFFFFFu64) << 32;
                unsafe {
                    *(hts + hash5(vm, HASH_DFAST_SHORT_LOG)) = tm | (vm & 0xFFFFFFFFu64) << 32;
                    *(htl + (vm7.wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(HASH_LONG_LOG)) as usize) = tm | fpm;
                }
            }
            // Fast rep2-offset chaining right after match.
            while ip < mflimit {
                let p2 = ip.wrapping_sub(2);
                let v2 = unsafe fse::read_le_u64(base + p2);
                let v27 = v2 & 0xFFFFFFFFFFFFFFu64;
                let t2 = ep.wrapping_add(p2 as u32) as u64;
                let fp2 = ((v27 ^ v27 >> 24) & 0xFFFFFFFFu64) << 32;
                unsafe {
                    *(hts + hash5(v2, HASH_DFAST_SHORT_LOG)) = t2 | (v2 & 0xFFFFFFFFu64) << 32;
                    *(htl + (v27.wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(HASH_LONG_LOG)) as usize) = t2 | fp2;
                }
                if likely(ip >= min_pos.wrapping_add(rep2)) {
                    let rp2 = ip.wrapping_sub(rep2);
                    if unsafe {
                        fse::read_le_u32(base + ip) == fse::read_le_u32(base + rp2)
                    } {
                        let rml = 4usize.wrapping_add(
                            unsafe zstd_count_match(base + ip + 4, base + rp2 + 4, match_limit),
                        );
                        let tmp = rep2;
                        rep2 = rep1;
                        rep1 = tmp;
                        unsafe {
                            *seq_cur = pack_zseq(0, rml.wrapping_sub(3), 1);
                            seq_cur = seq_cur + 1;
                        }
                        ip = ip.wrapping_add(rml);
                        anchor = ip;
                        continue;
                    }
                }
                break;
            }
        }

        let tail = block_end.wrapping_sub(anchor);
        if tail > 0 {
            unsafe ptr::copy_nonoverlapping(base + anchor, lit_p, tail);
            lit_p = unsafe {
                lit_p + tail
            };
        }
        unsafe self.seqs.set_len((seq_cur as usize).wrapping_sub(seq_base as usize) >> 3);
        unsafe self.lits.set_len((lit_p - lit_base) as usize);
        *rep1_io = rep1;
        *rep2_io = rep2;
        *rep3_io = rep3;
    }

    // Score a match candidate `(mlen, dist)` using 100% wrapping arithmetic (zero overflow panic branches!).
    @always_inline
    const fn match_gain(mlen: usize, dist: usize, rep1: usize, rep2: usize, rep3: usize) i32 {
        let off_bits: i32 = if dist == rep1 || dist == rep2 || dist == rep3 {
            2i32
        } else {
            31u32.wrapping_sub((dist.wrapping_add(3) as u32).leading_zeros() as u32) as i32
        };
        return (mlen as u32 << 2).wrapping_sub(off_bits as u32) as i32;
    }

    // Insert positions `[p .. to)` into the 5-byte-hashed SIMD row table (`ROW_W` = 16 or 32) in increasing order.
    @noinline
    unsafe const fn row_insert_range<const ROW_W: usize>(
        tags: *mut u8,
        pos: *mut u32,
        head: *mut u8,
        ep: u32,
        base: *const u8,
        mut p: usize,
        to: usize,
    ) {
        let row_mask = ROW_W.wrapping_sub(1);
        while p < to {
            let v64 = fse::read_le_u64(base + p);
            let h = (v64 & 0xFFFFFFFFFFu64).wrapping_mul(HASH_PRIME7);
            let row = (h >> 64u32.wrapping_sub(ROW_LOG)) as usize;
            let tag = (h >> 64u32.wrapping_sub(ROW_LOG).wrapping_sub(8)) as u8 | 0x80u8;
            let hp = head + row;
            let nh = ((*hp) as usize).wrapping_sub(1) & row_mask;
            *hp = nh as u8;
            let slot = row.wrapping_mul(ROW_W).wrapping_add(nh);
            *(tags + slot) = tag;
            *(pos + slot) = ep.wrapping_add(p as u32);
            p = p.wrapping_add(1);
        }
    }

    // Pure-leaf 0-spill NEON 5-byte-hashed miss-skipper: ONLY loops on misses (matches `libzstd` `mlen=5`!).
    // Returns `(ip, v32 | (raw_mask << 32), row | (tag << 24) | (hd << 32) | (rep1_hit << 40))` in 3 registers!
    @noinline
    unsafe fn row_skip_misses<const ROW_W: usize, const STEP_SHIFT: usize>(
        ctx: &RowCtx,
        mut ip: usize,
        anchor: usize,
        mflimit: usize,
        rep1: usize,
    ) (usize, u64, u64) {
        let base = ctx.base;
        let tags = ctx.tags;
        let pos = ctx.pos;
        let head = ctx.head;
        let ep = ctx.ep;
        let min_pos = ctx.min_pos;
        let row_mask = ROW_W.wrapping_sub(1);
        let bm = Simd::<u8, 16>::from_array(ROW_NEON_BIT_MASK);

        if likely(rep1 > 0 && ip >= min_pos.wrapping_add(rep1)) {
            let rep_base = base - rep1;
            while ip < mflimit {
                let v64 = fse::read_le_u64(base + ip);
                let v32 = v64 as u32;
                let h = (v64 & 0xFFFFFFFFFFu64).wrapping_mul(HASH_PRIME7);
                let row = (h >> 64u32.wrapping_sub(ROW_LOG)) as usize;
                let tag = (h >> 64u32.wrapping_sub(ROW_LOG).wrapping_sub(8)) as u8 | 0x80u8;
                let row_off = row.wrapping_mul(ROW_W);
                let tag_p = tags + row_off;
                let raw_mask = if ROW_W == 16 {
                    row_match_mask_16_bm(tag_p, tag, bm)
                } else {
                    row_match_mask_32_bm(tag_p, tag, bm)
                };
                let rep1_hit = ((fse::read_le_u32(rep_base + ip) ^ v32) & 0xFFFFFFu32) == 0;
                let head_p = head + row;
                let hd = (*head_p) as usize;
                if likely(raw_mask == 0 && !rep1_hit) {
                    let nh = hd.wrapping_sub(1) & row_mask;
                    *head_p = nh as u8;
                    *(tag_p + nh) = tag;
                    *(pos + row_off + nh) = ep.wrapping_add(ip as u32);
                    ip = ip.wrapping_add(1usize.wrapping_add(ip.wrapping_sub(anchor) >> STEP_SHIFT));
                    continue;
                }
                let v32_mask = v32 as u64 | raw_mask as u64 << 32;
                let meta = row as u64 | tag as u64 << 24 | hd as u64 << 32 | if rep1_hit {
                    1u64
                } else {
                    0u64
                } << 40;
                return (ip, v32_mask, meta);
            }
        } else {
            while ip < mflimit {
                let v64 = fse::read_le_u64(base + ip);
                let v32 = v64 as u32;
                let h = (v64 & 0xFFFFFFFFFFu64).wrapping_mul(HASH_PRIME7);
                let row = (h >> 64u32.wrapping_sub(ROW_LOG)) as usize;
                let tag = (h >> 64u32.wrapping_sub(ROW_LOG).wrapping_sub(8)) as u8 | 0x80u8;
                let row_off = row.wrapping_mul(ROW_W);
                let tag_p = tags + row_off;
                let raw_mask = if ROW_W == 16 {
                    row_match_mask_16_bm(tag_p, tag, bm)
                } else {
                    row_match_mask_32_bm(tag_p, tag, bm)
                };
                let rep1_hit = rep1 > 0 && ip >= min_pos.wrapping_add(rep1) && ((fse::read_le_u32(
                    base + ip.wrapping_sub(rep1),
                ) ^ v32) & 0xFFFFFFu32) == 0;
                let head_p = head + row;
                let hd = (*head_p) as usize;
                if likely(raw_mask == 0 && !rep1_hit) {
                    let nh = hd.wrapping_sub(1) & row_mask;
                    *head_p = nh as u8;
                    *(tag_p + nh) = tag;
                    *(pos + row_off + nh) = ep.wrapping_add(ip as u32);
                    ip = ip.wrapping_add(1usize.wrapping_add(ip.wrapping_sub(anchor) >> STEP_SHIFT));
                    continue;
                }
                let v32_mask = v32 as u64 | raw_mask as u64 << 32;
                let meta = row as u64 | tag as u64 << 24 | hd as u64 << 32 | if rep1_hit {
                    1u64
                } else {
                    0u64
                } << 40;
                return (ip, v32_mask, meta);
            }
        }
        return (ip, 0, 0);
    }

    // Pure-leaf candidate evaluator called ONLY on a NEON tag hit or `rep1` hit (0 `bl` inside!).
    // Updates `(head, tag, pos)` and returns `(best_len, best_dist)` (`(0, 0)` on false-positive tag hit).
    @noinline
    unsafe const fn row_eval_hit<const ROW_W: usize, const CHECK_REP2: usize, const MAX_CHECKS: usize>(
        ctx: &RowCtx,
        ip: usize,
        v32_mask: u64,
        meta: u64,
        rep1: usize,
        rep2: usize,
        rep3: usize,
    ) (usize, usize) {
        let base = ctx.base;
        let ep = ctx.ep;
        let min_pos = ctx.min_pos;
        let min_tag = ctx.min_tag;
        let match_limit = ctx.match_limit;
        let nice_len = ctx.nice_len;
        let row_mask = ROW_W.wrapping_sub(1);
        let v32 = v32_mask as u32;
        let raw_mask = (v32_mask >> 32) as u32;
        let row = (meta & 0xFFFFFFu64) as usize;
        let tag = (meta >> 24 & 0xFFu64) as u8;
        let hd = (meta >> 32 & 0xFFu64) as usize;
        let rep1_hit = meta >> 40 != 0;
        let row_off = row.wrapping_mul(ROW_W);
        let head_p = ctx.head + row;
        let tag_p = ctx.tags + row_off;
        let pos_p = ctx.pos + row_off;
        let cur_tag = ep.wrapping_add(ip as u32);

        let mut best_len: usize = 3;
        let mut best_dist: usize = 0;
        let mut best_gain: i32 = 0;

        if rep1_hit {
            let ml = 3usize.wrapping_add(zstd_count_match(base + ip + 3, base + ip.wrapping_sub(rep1) + 3, match_limit));
            best_len = ml;
            best_dist = rep1;
            best_gain = Self::match_gain(ml, rep1, rep1, rep2, rep3);
        }
        if CHECK_REP2 != 0 && rep2 > 0 && rep2 != rep1 && ip >= min_pos.wrapping_add(rep2) {
            let rp = ip.wrapping_sub(rep2);
            if ((fse::read_le_u32(base + rp) ^ v32) & 0xFFFFFFu32) == 0 {
                let ml = 3usize.wrapping_add(zstd_count_match(base + ip + 3, base + rp + 3, match_limit));
                let g = Self::match_gain(ml, rep2, rep1, rep2, rep3);
                if g > best_gain {
                    best_len = ml;
                    best_dist = rep2;
                    best_gain = g;
                }
            }
        }

        if raw_mask != 0 && (best_dist == 0 || best_len < nice_len) {
            let mut rot: u32 = if ROW_W == 16 {
                (raw_mask | raw_mask << 16).wrapping_shr(hd as u32) & 0xFFFFu32
            } else {
                raw_mask.rotate_right(hd as u32)
            };
            let max_off = (match_limit - (base + ip)) as usize;
            let mut end_off = if best_len.wrapping_add(1) < max_off {
                best_len.wrapping_sub(1)
            } else if max_off >= 2 {
                max_off.wrapping_sub(2)
            } else {
                0usize
            };
            let mut end_u16 = fse::read_le_u16(base + ip + end_off);
            let mut checks: usize = MAX_CHECKS;

            while rot != 0 && checks > 0 {
                checks = checks.wrapping_sub(1);
                let k = rot.trailing_zeros();
                rot &= rot.wrapping_sub(1);
                let slot = hd.wrapping_add(k) & row_mask;
                let ptag = *(pos_p + slot);
                if ptag < min_tag {
                    break;
                }
                if unlikely(ptag >= cur_tag) {
                    continue;
                }
                let cand = ptag.wrapping_sub(ep) as usize;
                if fse::read_le_u16(base + cand + end_off) == end_u16 && fse::read_le_u32(base + cand) == v32 {
                    let ml = 4usize.wrapping_add(zstd_count_match(base + ip + 4, base + cand + 4, match_limit));
                    let dist = ip.wrapping_sub(cand);
                    let g = Self::match_gain(ml, dist, rep1, rep2, rep3);
                    if g > best_gain {
                        best_len = ml;
                        best_dist = dist;
                        best_gain = g;
                        if ml >= nice_len {
                            break;
                        }
                        if ml.wrapping_add(1) < max_off {
                            end_off = ml.wrapping_sub(1);
                            end_u16 = fse::read_le_u16(base + ip + end_off);
                        }
                    }
                }
            }
        }

        let nh = hd.wrapping_sub(1) & row_mask;
        *head_p = nh as u8;
        *(tag_p + nh) = tag;
        *(pos_p + nh) = cur_tag;

        if best_dist == 0 {
            return (0, 0);
        }
        return (best_len, best_dist);
    }

    // Pure-leaf lazy lookahead probe at a single position `ip` with capped `MAX_CHECKS` (0 `bl` inside!).
    @noinline
    unsafe fn row_probe_lazy<const ROW_W: usize, const MAX_CHECKS: usize>(
        ctx: &RowCtx,
        ip: usize,
        init_len: usize,
        rep1: usize,
        rep2: usize,
        rep3: usize,
    ) (usize, usize) {
        let base = ctx.base;
        let ep = ctx.ep;
        let min_pos = ctx.min_pos;
        let min_tag = ctx.min_tag;
        let match_limit = ctx.match_limit;
        let nice_len = ctx.nice_len;
        let row_mask = ROW_W.wrapping_sub(1);
        let cur_tag = ep.wrapping_add(ip as u32);

        let v64 = fse::read_le_u64(base + ip);
        let v32 = v64 as u32;
        let h = (v64 & 0xFFFFFFFFFFu64).wrapping_mul(HASH_PRIME7);
        let row = (h >> 64u32.wrapping_sub(ROW_LOG)) as usize;
        let tag = (h >> 64u32.wrapping_sub(ROW_LOG).wrapping_sub(8)) as u8 | 0x80u8;
        let row_off = row.wrapping_mul(ROW_W);
        let head_p = ctx.head + row;
        let tag_p = ctx.tags + row_off;
        let pos_p = ctx.pos + row_off;
        let hd = (*head_p) as usize;
        let bm = Simd::<u8, 16>::from_array(ROW_NEON_BIT_MASK);
        let raw_mask = if ROW_W == 16 {
            row_match_mask_16_bm(tag_p, tag, bm)
        } else {
            row_match_mask_32_bm(tag_p, tag, bm)
        };
        let rep1_hit = rep1 > 0 && ip >= min_pos.wrapping_add(rep1) && ((fse::read_le_u32(base + ip.wrapping_sub(rep1)) ^ v32) & 0xFFFFFFu32) == 0;

        let mut best_len: usize = init_len;
        let mut best_dist: usize = 0;
        let mut best_gain: i32 = (init_len as u32 << 2).wrapping_sub(24u32) as i32;

        if rep1_hit {
            let ml = 3usize.wrapping_add(zstd_count_match(base + ip + 3, base + ip.wrapping_sub(rep1) + 3, match_limit));
            let g = Self::match_gain(ml, rep1, rep1, rep2, rep3);
            if g > best_gain {
                best_len = ml;
                best_dist = rep1;
                best_gain = g;
            }
        }

        if raw_mask != 0 && (best_dist == 0 || best_len < nice_len) {
            let mut rot: u32 = if ROW_W == 16 {
                (raw_mask | raw_mask << 16).wrapping_shr(hd as u32) & 0xFFFFu32
            } else {
                raw_mask.rotate_right(hd as u32)
            };
            let max_off = (match_limit - (base + ip)) as usize;
            let mut end_off = if best_len.wrapping_add(1) < max_off {
                best_len.wrapping_sub(1)
            } else if max_off >= 2 {
                max_off.wrapping_sub(2)
            } else {
                0usize
            };
            let mut end_u16 = fse::read_le_u16(base + ip + end_off);
            let mut checks: usize = MAX_CHECKS;

            while rot != 0 && checks > 0 {
                checks = checks.wrapping_sub(1);
                let k = rot.trailing_zeros();
                rot &= rot.wrapping_sub(1);
                let slot = hd.wrapping_add(k) & row_mask;
                let ptag = *(pos_p + slot);
                if ptag < min_tag {
                    break;
                }
                if unlikely(ptag >= cur_tag) {
                    continue;
                }
                let cand = ptag.wrapping_sub(ep) as usize;
                if fse::read_le_u16(base + cand + end_off) == end_u16 && fse::read_le_u32(base + cand) == v32 {
                    let ml = 4usize.wrapping_add(zstd_count_match(base + ip + 4, base + cand + 4, match_limit));
                    let dist = ip.wrapping_sub(cand);
                    let g = Self::match_gain(ml, dist, rep1, rep2, rep3);
                    if g > best_gain {
                        best_len = ml;
                        best_dist = dist;
                        best_gain = g;
                        if ml >= nice_len {
                            break;
                        }
                        if ml.wrapping_add(1) < max_off {
                            end_off = ml.wrapping_sub(1);
                            end_u16 = fse::read_le_u16(base + ip + end_off);
                        }
                    }
                }
            }
        }

        let nh = hd.wrapping_sub(1) & row_mask;
        *head_p = nh as u8;
        *(tag_p + nh) = tag;
        *(pos_p + nh) = cur_tag;

        if best_dist == 0 {
            return (0, 0);
        }
        return (best_len, best_dist);
    }

    // ---- Strategy 3 & 4: SIMD Row-Based Lazy (L5-L8, 16-wide) & Lazy2 (L9-L12, 32-wide) ----
    // Uses 0-spill pure-leaf `row_skip_misses` for the miss scan + `row_eval_hit` ONLY on tag/rep1 hits!
    @noinline
    fn match_lazy_row<const ROW_W: usize, const LAZY2: usize>(
        self: &mut ZstdCompressor,
        base: *const u8,
        block_start: usize,
        bsize: usize,
        ep: u32,
        max_window: usize,
        cap_ins: usize,
        nice_len: usize,
        rep1_io: &mut usize,
        rep2_io: &mut usize,
        rep3_io: &mut usize,
    ) {
        let tags = self.row_tags.as_mut_ptr();
        let pos = self.row_pos.as_mut_ptr();
        let head = self.row_head.as_mut_ptr();
        let seq_base = self.seqs.as_mut_ptr();
        let mut seq_cur = seq_base;
        let mut rep1 = *rep1_io;
        let mut rep2 = *rep2_io;
        let mut rep3 = *rep3_io;
        let block_end = block_start.wrapping_add(bsize);
        let mflimit = block_end.wrapping_sub(16);
        let match_limit = unsafe {
            base + block_end
        };
        let min_pos = if block_end > max_window {
            block_end.wrapping_sub(max_window)
        } else {
            0usize
        };
        let min_tag = ep.wrapping_add(min_pos as u32);
        let ctx = RowCtx {
            tags: tags,
            pos: pos,
            head: head,
            base: base,
            match_limit: match_limit,
            min_pos: min_pos,
            nice_len: nice_len,
            ep: ep,
            min_tag: min_tag,
        };
        let mut anchor = block_start;
        let mut ip = if block_start == 0 {
            1usize
        } else {
            block_start
        };
        let lit_base = self.lits.as_mut_ptr();
        let mut lit_p = lit_base;

        while ip < mflimit {
            let mut ml: usize = 0;
            let mut dist: usize = 0;
            let mut found_rep_fast = false;
            let mut inserted_to = ip;

            // SWAR 4-offset `rep1` fast-path right after a match: 2 `u64` loads + 1 XOR checks `ip+1..ip+4`!
            if likely(ip.wrapping_add(1) >= min_pos.wrapping_add(rep1)) {
                let rep_base = unsafe {
                    base + 1 - rep1
                };
                let rdiff = unsafe {
                    fse::read_le_u64(base + ip + 1) ^ fse::read_le_u64(rep_base + ip)
                };
                let mut rdelta: usize = 0;
                if rdiff as u32 == 0 {
                    rdelta = 1;
                } else if (rdiff >> 8) as u32 == 0 && ip.wrapping_add(2) < mflimit {
                    rdelta = 2;
                } else if (rdiff >> 16) as u32 == 0 && ip.wrapping_add(3) < mflimit {
                    rdelta = 3;
                } else if (rdiff >> 24) as u32 == 0 && ip.wrapping_add(4) < mflimit {
                    rdelta = 4;
                }
                if rdelta != 0 {
                    let cip = ip.wrapping_add(rdelta);
                    let rml = 4usize.wrapping_add(
                        unsafe zstd_count_match(base + cip + 4, base + cip.wrapping_sub(rep1) + 4, match_limit),
                    );
                    let accept_rep = if LAZY2 == 0 {
                        rml >= 5 || rdelta == 1
                    } else {
                        rml >= 10
                    };
                    if accept_rep {
                        ip = cip;
                        ml = rml;
                        dist = rep1;
                        found_rep_fast = true;
                        inserted_to = cip;
                    }
                }
            }

            if !found_rep_fast {
                while ip < mflimit {
                    let (hit_ip, v32_mask, meta) = if LAZY2 == 0 {
                        unsafe Self::row_skip_misses::<ROW_W, 5>(&ctx, ip, anchor, mflimit, rep1)
                    } else {
                        unsafe Self::row_skip_misses::<ROW_W, 6>(&ctx, ip, anchor, mflimit, rep1)
                    };
                    ip = hit_ip;
                    if ip >= mflimit {
                        break;
                    }
                    let (eml, edist) = if LAZY2 == 0 {
                        unsafe Self::row_eval_hit::<ROW_W, 0, 8>(&ctx, ip, v32_mask, meta, rep1, rep2, rep3)
                    } else {
                        unsafe Self::row_eval_hit::<ROW_W, 1, 12>(&ctx, ip, v32_mask, meta, rep1, rep2, rep3)
                    };
                    if eml >= 3 {
                        ml = eml;
                        dist = edist;
                        inserted_to = ip.wrapping_add(1);
                        break;
                    }
                    let step_shift: usize = if LAZY2 == 0 {
                        5
                    } else {
                        6
                    };
                    ip = ip.wrapping_add(1usize.wrapping_add(ip.wrapping_sub(anchor) >> step_shift));
                }
            }
            if ml < 3 {
                break;
            }
            let mut g0 = Self::match_gain(ml, dist, rep1, rep2, rep3);
            let skip_lazy_ml: usize = if LAZY2 == 0 {
                8usize
            } else {
                24usize
            };

            // Lazy lookahead (`ip + 1`, and `ip + 2` when `LAZY2`): accept `+1` byte at equal/better offset!
            if !(found_rep_fast && ml >= skip_lazy_ml) {
                while ml < nice_len && ip.wrapping_add(1) < mflimit {
                    let ip1 = ip.wrapping_add(1);
                    let (ml1, d1) = if LAZY2 == 0 {
                        unsafe Self::row_probe_lazy::<ROW_W, 4>(&ctx, ip1, ml, rep1, rep2, rep3)
                    } else {
                        unsafe Self::row_probe_lazy::<ROW_W, 6>(&ctx, ip1, ml, rep1, rep2, rep3)
                    };
                    inserted_to = ip1.wrapping_add(1);
                    let g1 = if ml1 >= 3 {
                        Self::match_gain(ml1, d1, rep1, rep2, rep3)
                    } else {
                        -1000
                    };
                    if g1 > g0 + 2 {
                        ip = ip1;
                        ml = ml1;
                        dist = d1;
                        g0 = g1;
                        continue;
                    }
                    if LAZY2 != 0 && ip.wrapping_add(2) < mflimit {
                        let ip2 = ip.wrapping_add(2);
                        let (ml2, d2) = unsafe Self::row_probe_lazy::<ROW_W, 4>(
                            &ctx,
                            ip2,
                            ml.wrapping_add(1),
                            rep1,
                            rep2,
                            rep3,
                        );
                        inserted_to = ip2.wrapping_add(1);
                        let g2 = if ml2 >= 3 {
                            Self::match_gain(ml2, d2, rep1, rep2, rep3)
                        } else {
                            -1000
                        };
                        if g2 > g0 + 5 {
                            ip = ip2;
                            ml = ml2;
                            dist = d2;
                            g0 = g2;
                            continue;
                        }
                    }
                    break;
                }
            }

            // Back-extend into preceding literals without breaking `rep1`'s `lit_len > 0` invariant!
            let mut mpos = ip.wrapping_sub(dist);
            let back_lim = if dist == rep1 && ip > anchor {
                anchor.wrapping_add(1)
            } else {
                anchor
            };
            while ip > back_lim && mpos > min_pos && unsafe {
                *(base + ip.wrapping_sub(1)) == *(base + mpos.wrapping_sub(1))
            } {
                ip = ip.wrapping_sub(1);
                mpos = mpos.wrapping_sub(1);
                ml = ml.wrapping_add(1);
            }

            let lit_len = ip.wrapping_sub(anchor);
            unsafe lz::wild_copy_16(lit_p, base + anchor, lit_len);
            lit_p = unsafe {
                lit_p + lit_len
            };
            let off_raw = encode_offset(dist, lit_len, &mut rep1, &mut rep2, &mut rep3);
            unsafe {
                *seq_cur = pack_zseq(lit_len, ml.wrapping_sub(3), off_raw);
                seq_cur = seq_cur + 1;
            }

            let next_ip = ip.wrapping_add(ml);
            let ins_end = if next_ip < mflimit {
                next_ip
            } else {
                mflimit
            };
            if ins_end > inserted_to {
                let span = ins_end.wrapping_sub(inserted_to);
                if span <= cap_ins.wrapping_mul(2) {
                    unsafe Self::row_insert_range::<ROW_W>(tags, pos, head, ep, base, inserted_to, ins_end);
                } else {
                    let head_end = inserted_to.wrapping_add(cap_ins);
                    if head_end < ins_end {
                        unsafe Self::row_insert_range::<ROW_W>(tags, pos, head, ep, base, inserted_to, head_end);
                    }
                    let tail_start = ins_end.wrapping_sub(cap_ins);
                    if tail_start > head_end {
                        unsafe Self::row_insert_range::<ROW_W>(tags, pos, head, ep, base, tail_start, ins_end);
                    }
                }
            }
            ip = next_ip;
            anchor = ip;
        }

        let tail = block_end.wrapping_sub(anchor);
        if tail > 0 {
            unsafe ptr::copy_nonoverlapping(base + anchor, lit_p, tail);
            lit_p = unsafe {
                lit_p + tail
            };
        }
        unsafe self.seqs.set_len((seq_cur as usize).wrapping_sub(seq_base as usize) >> 3);
        unsafe self.lits.set_len((lit_p - lit_base) as usize);
        *rep1_io = rep1;
        *rep2_io = rep2;
        *rep3_io = rep3;
    }

    // Insert `ip` into the full-8MiB chronological binary search tree (keyed by 4-byte `hash4`).
    @always_inline
    unsafe const fn bt_insert_only(
        ht: *mut u32,
        bt: *mut u32,
        base: *const u8,
        match_limit: *const u8,
        ep: u32,
        min_tag: u32,
        cmask: usize,
        ip: usize,
        max_probes: usize,
    ) {
        let v32 = fse::read_le_u32(base + ip);
        let h = hash4(v32, OPT_HT_LOG);
        let cur_tag = ep.wrapping_add(ip as u32);
        let mut cand_tag = *(ht + h);
        *(ht + h) = cur_tag;
        let mut smaller_ptr = bt + ((ip & cmask) << 1);
        let mut larger_ptr = smaller_ptr + 1;
        let mut common_smaller: usize = 0;
        let mut common_larger: usize = 0;
        let mut probes = max_probes;
        while cand_tag >= min_tag && cand_tag < cur_tag && probes > 0 {
            probes = probes.wrapping_sub(1);
            let cand = cand_tag.wrapping_sub(ep) as usize;
            let common = if common_smaller < common_larger {
                common_smaller
            } else {
                common_larger
            };
            let ml = common.wrapping_add(zstd_count_match(base + ip + common, base + cand + common, match_limit));
            let cnode = bt + ((cand & cmask) << 1);
            if ml >= OPT_BT_ATTACH_ML {
                *smaller_ptr = *cnode;
                *larger_ptr = *(cnode + 1);
                return;
            }
            if base + ip + ml >= match_limit {
                break;
            }
            if *(base + cand + ml) < *(base + ip + ml) {
                *smaller_ptr = cand_tag;
                smaller_ptr = cnode + 1;
                cand_tag = *smaller_ptr;
                if ml > common_smaller {
                    common_smaller = ml;
                }
            } else {
                *larger_ptr = cand_tag;
                larger_ptr = cnode;
                cand_tag = *larger_ptr;
                if ml > common_larger {
                    common_larger = ml;
                }
            }
        }
        *smaller_ptr = 0;
        *larger_ptr = 0;
    }

    // Pure-leaf 0-spill full-8MiB Binary Search Tree walk + insert (eliminates `[sp, #45xx]` spills inside `match_opt`!).
    @noinline
    unsafe const fn bt_search_and_insert(
        ctx: &BtCtx,
        ip: usize,
        v32: u32,
        cur_tag: u32,
        max_probes: usize,
        nc_io: &mut usize,
        best_ml_io: &mut usize,
    ) {
        let ht = ctx.ht;
        let bt = ctx.bt;
        let base = ctx.base;
        let match_limit = ctx.match_limit;
        let cl_p = ctx.cl_p;
        let cd_p = ctx.cd_p;
        let ep = ctx.ep;
        let min_tag = ctx.min_tag;
        let max_span = cur_tag.wrapping_sub(min_tag);
        let h = hash4(v32, OPT_HT_LOG);
        let mut cand_tag = *(ht + h);
        *(ht + h) = cur_tag;
        let mut smaller_ptr = bt + ((ip & OPT_BT_MASK) << 1);
        let mut larger_ptr = smaller_ptr + 1;
        let mut common_smaller: usize = 0;
        let mut common_larger: usize = 0;
        let mut probes = max_probes;
        let mut nc = *nc_io;
        let mut best_ml = *best_ml_io;
        let ip_ptr = base + ip;
        let match_limit_8 = match_limit - 8;
        while cand_tag.wrapping_sub(min_tag) < max_span && probes > 0 {
            probes = probes.wrapping_sub(1);
            let cand = cand_tag.wrapping_sub(ep) as usize;
            let common = if common_smaller < common_larger {
                common_smaller
            } else {
                common_larger
            };
            let cand_ptr = base + cand;
            let p1 = ip_ptr + common;
            let p2 = cand_ptr + common;
            let ml = if likely(p1 <= match_limit_8) {
                let d0 = fse::read_le_u64(p1) ^ fse::read_le_u64(p2);
                if likely(d0 != 0) {
                    common.wrapping_add(d0.trailing_zeros() >> 3)
                } else {
                    common.wrapping_add(8).wrapping_add(zstd_count_match(p1 + 8, p2 + 8, match_limit))
                }
            } else {
                common.wrapping_add(zstd_count_match(p1, p2, match_limit))
            };
            let cnode = bt + ((cand & OPT_BT_MASK) << 1);
            if ml > best_ml && nc < 32 {
                best_ml = ml;
                *(cl_p + nc) = ml;
                *(cd_p + nc) = ip.wrapping_sub(cand);
                nc = nc.wrapping_add(1);
            }
            if ml >= OPT_BT_ATTACH_ML {
                *smaller_ptr = *cnode;
                *larger_ptr = *(cnode + 1);
                *nc_io = nc;
                *best_ml_io = best_ml;
                return;
            }
            if ip_ptr + ml >= match_limit {
                break;
            }
            if *(cand_ptr + ml) < *(ip_ptr + ml) {
                *smaller_ptr = cand_tag;
                smaller_ptr = cnode + 1;
                cand_tag = *smaller_ptr;
                if ml > common_smaller {
                    common_smaller = ml;
                }
            } else {
                *larger_ptr = cand_tag;
                larger_ptr = cnode;
                cand_tag = *larger_ptr;
                if ml > common_larger {
                    common_larger = ml;
                }
            }
        }
        *smaller_ptr = 0;
        *larger_ptr = 0;
        *nc_io = nc;
        *best_ml_io = best_ml;
    }

    // ---- Strategy 5: Optimal DP Parser (L13-L19) — full-8MiB Binary Tree (`btultra2` style) + Q4 DP ----
    @noinline
    fn match_opt(
        self: &mut ZstdCompressor,
        base: *const u8,
        block_start: usize,
        bsize: usize,
        ep: u32,
        chain_size: usize,
        max_window: usize,
        max_probes: usize,
        rep1_io: &mut usize,
        rep2_io: &mut usize,
        rep3_io: &mut usize,
    ) {
        let ht = self.opt_ht.as_mut_ptr();
        let bt = self.opt_bt.as_mut_ptr();
        let ht3 = self.opt_ht3.as_mut_ptr();
        let ch3 = self.opt_ch3.as_mut_ptr();
        let htl = self.ht_long.as_mut_ptr();
        let cmask = chain_size.wrapping_sub(1);
        let ch3_mask = OPT_CH3_SIZE.wrapping_sub(1);
        let seq_p = self.seqs.as_mut_ptr();
        let mut seq_cnt: usize = 0;
        let mut rep1 = *rep1_io;
        let mut rep2 = *rep2_io;
        let mut rep3 = *rep3_io;
        let block_end = block_start.wrapping_add(bsize);
        let match_limit = unsafe {
            base + block_end
        };
        let min_pos = if block_end > max_window {
            block_end.wrapping_sub(max_window)
        } else {
            0usize
        };
        let lit_base = self.lits.as_mut_ptr();
        let mut lit_len_total: usize = 0;

        // Calibrated Q4 fixed-point literal cost: accounts for matches absorbing common bytes (+1.5 bits
        // over raw block entropy on block 0) and blends actual Huffman `nb_bits` from `prev_huff` thereafter!
        let mut byte_cnt: [u32; 256] = [0; 256];
        let _ = unsafe hist_u8_4x(base + block_start, bsize, &mut byte_cnt[0]);
        let mut lit_cost_q4: [u32; 256] = [144; 256];
        let lc_p: *mut u32 = &mut lit_cost_q4[0];
        let bsize_q4 = log2_q4(bsize as u32);
        let has_prev_huff = self.opt_huff_valid;
        for s in 0..256usize {
            let c = byte_cnt[s];
            let mut cost: u32 = if c > 0 {
                let cl = log2_q4(c);
                let raw = if bsize_q4 > cl {
                    bsize_q4.wrapping_sub(cl)
                } else {
                    16u32
                };
                raw.wrapping_add(32)
            } else {
                168u32
            };
            if has_prev_huff {
                let nb = self.opt_huff_nb[s] as u32;
                if nb > 0 {
                    let hc = nb << 4;
                    cost = hc.wrapping_mul(3).wrapping_add(cost) >> 2;
                }
            }
            if cost < 56 {
                cost = 56;
            } else if cost > 176 {
                cost = 176;
            }
            unsafe {
                *(lc_p + s) = cost;
            }
        }

        let ll_cost_p: *const u32 = &self.opt_ll_cost[0];
        let ml_cost_p: *const u32 = &self.opt_ml_cost[0];
        let of_cost_p: *const u32 = &self.opt_of_cost[0];

        const SEG_MAX: usize = 16384;
        if self.dp_cost.len() < SEG_MAX + 2 {
            self.dp_cost.resize_default(SEG_MAX + 2);
            self.dp_len.resize_default(SEG_MAX + 2);
            self.dp_off.resize_default(SEG_MAX + 2);
            self.dp_lit.resize_default(SEG_MAX + 2);
            self.dp_r1.resize_default(SEG_MAX + 2);
            self.dp_r2.resize_default(SEG_MAX + 2);
            self.dp_r3.resize_default(SEG_MAX + 2);
            self.path_pos.resize_default(SEG_MAX + 2);
            self.path_len.resize_default(SEG_MAX + 2);
            self.path_off.resize_default(SEG_MAX + 2);
        }
        let dp_cost = self.dp_cost.as_mut_ptr();
        let dp_len = self.dp_len.as_mut_ptr();
        let dp_off = self.dp_off.as_mut_ptr();
        let dp_lit = self.dp_lit.as_mut_ptr();
        let dp_r1 = self.dp_r1.as_mut_ptr();
        let dp_r2 = self.dp_r2.as_mut_ptr();
        let dp_r3 = self.dp_r3.as_mut_ptr();
        let path_pos = self.path_pos.as_mut_ptr();
        let path_len = self.path_len.as_mut_ptr();
        let path_off = self.path_off.as_mut_ptr();
        let ll_bits_p: *const u8 = &tbl::LL_BITS[0];
        let ml_bits_p: *const u8 = &tbl::ML_BITS[0];
        let long_min_tag = ep.wrapping_add(min_pos as u32);

        // Mid-block actual literal & sequence statistics for zero-overhead dynamic price refinement!
        let mut blk_lit_cnt: [u32; 256] = [0; 256];
        let mut blk_ll_cnt: [u32; 36] = [0; 36];
        let mut blk_ml_cnt: [u32; 53] = [0; 53];
        let mut blk_of_cnt: [u32; 32] = [0; 32];
        let mut blk_lit_tot: u32 = 0;
        let mut blk_seq_tot: u32 = 0;
        let mut next_refine_off: usize = 16384;

        let mut seg_start = block_start;
        let mut anchor = block_start;
        let mut cand_lens: [usize; 32] = [0; 32];
        let mut cand_dists: [usize; 32] = [0; 32];
        let cl_p: *mut usize = &mut cand_lens[0];
        let cd_p: *mut usize = &mut cand_dists[0];
        let bt_ctx = BtCtx {
            ht: ht,
            bt: bt,
            base: base,
            match_limit: match_limit,
            cl_p: cl_p,
            cd_p: cd_p,
            ep: ep,
            min_tag: long_min_tag,
        };

        while seg_start < block_end {
            let seg_len = if block_end.wrapping_sub(seg_start) > SEG_MAX {
                SEG_MAX
            } else {
                block_end.wrapping_sub(seg_start)
            };
            let seg_end = seg_start.wrapping_add(seg_len);

            // Reset DP costs via raw pointer loop (0 bounds checks).
            let mut rz: usize = 0;
            while rz <= seg_len {
                unsafe {
                    *(dp_cost + rz) = 0x3FFFFFFFu32;
                    *(dp_len + rz) = 0;
                    *(dp_off + rz) = 0;
                    *(dp_lit + rz) = 0;
                }
                rz = rz.wrapping_add(1);
            }
            unsafe {
                *dp_cost = 0;
                *dp_lit = seg_start.wrapping_sub(anchor) as u32;
                *dp_r1 = rep1 as u32;
                *dp_r2 = rep2 as u32;
                *dp_r3 = rep3 as u32;
            }

            let mut k: usize = 0;
            while k < seg_len {
                let ip = seg_start.wrapping_add(k);
                let c0 = unsafe *(dp_cost + k);
                if c0 >= 0x3FFFFFFFu32 {
                    if ip.wrapping_add(8) <= block_end {
                        let v32 = unsafe fse::read_le_u32(base + ip);
                        let h3 = hash3(v32, OPT_HT3_LOG);
                        let tag = ep.wrapping_add(ip as u32);
                        unsafe {
                            *(ch3 + (ip & ch3_mask)) = *(ht3 + h3);
                            *(ht3 + h3) = tag;
                            Self::bt_insert_only(ht, bt, base, match_limit, ep, long_min_tag, cmask, ip, 12);
                        }
                    }
                    k = k.wrapping_add(1);
                    continue;
                }
                let r1 = (unsafe *(dp_r1 + k)) as usize;
                let r2 = (unsafe *(dp_r2 + k)) as usize;
                let r3 = (unsafe *(dp_r3 + k)) as usize;
                let ll_cur = (unsafe *(dp_lit + k)) as usize;

                // Option A: emit 1 literal byte WITH telescoping incremental `ll_cost` delta!
                // Paying `ll_tot(ll_cur + 1) - ll_tot(ll_cur)` on each literal step (and only `ll_tot(0)` at
                // match emission) eliminates deferred literal-length subsidy so 3-4B matches win accurately!
                let b = (unsafe *(base + ip)) as usize;
                let ll_c0 = tbl::ll_code(ll_cur as u32) as usize;
                let ll_c1 = tbl::ll_code(ll_cur.wrapping_add(1) as u32) as usize;
                let ll_tot0 = (unsafe *(ll_cost_p + ll_c0)).wrapping_add((unsafe *(ll_bits_p + ll_c0)) as u32 << 4);
                let ll_tot1 = (unsafe *(ll_cost_p + ll_c1)).wrapping_add((unsafe *(ll_bits_p + ll_c1)) as u32 << 4);
                let mut lit_c = c0.wrapping_add(unsafe *(lc_p + b)).wrapping_add(ll_tot1);
                if lit_c > ll_tot0 {
                    lit_c = lit_c.wrapping_sub(ll_tot0);
                } else {
                    lit_c = c0.wrapping_add(8);
                }
                if lit_c < unsafe *(dp_cost + k + 1) {
                    unsafe {
                        *(dp_cost + k + 1) = lit_c;
                        *(dp_len + k + 1) = 1;
                        *(dp_off + k + 1) = 0;
                        *(dp_lit + k + 1) = ll_cur.wrapping_add(1) as u32;
                        *(dp_r1 + k + 1) = r1 as u32;
                        *(dp_r2 + k + 1) = r2 as u32;
                        *(dp_r3 + k + 1) = r3 as u32;
                    }
                }

                // Option B: collect best increasing-length matches at `ip` and relax DP edges.
                if ip.wrapping_add(8) <= block_end {
                    let v64 = unsafe fse::read_le_u64(base + ip);
                    let v32 = v64 as u32;
                    let v7 = v64 & 0xFFFFFFFFFFFFFFu64;
                    let hl = (v7.wrapping_mul(HASH_PRIME7) >> 64u32.wrapping_sub(HASH_CHAIN_LOG)) as usize;
                    let long_ent = unsafe *(htl + hl);
                    let cur_tag = ep.wrapping_add(ip as u32);
                    let fp_l = (v7 ^ v7 >> 24) as u32;
                    unsafe {
                        *(htl + hl) = cur_tag as u64 | fp_l as u64 << 32;
                    }

                    let mut nc: usize = 0;
                    let mut best_ml: usize = 2;

                    // 1) Active zero-extra-bit repeat offsets first (`(r1,r2,r3)` if `ll>0`, else `(r2,r3,r1-1)`!).
                    let (ra, rb, rc) = if ll_cur > 0 {
                        (r1, r2, r3)
                    } else {
                        (
                            r2,
                            r3,
                            if r1 > 1 {
                                r1.wrapping_sub(1)
                            } else {
                                0usize
                            }
                        )
                    };
                    if ra > 0 && ip >= min_pos.wrapping_add(ra) {
                        let rp = ip.wrapping_sub(ra);
                        if ((unsafe fse::read_le_u32(base + rp) ^ v32) & 0xFFFFFFu32) == 0 {
                            let ml = 3usize.wrapping_add(
                                unsafe zstd_count_match(base + ip + 3, base + rp + 3, match_limit),
                            );
                            if ml > best_ml {
                                best_ml = ml;
                                unsafe {
                                    *(cl_p + nc) = ml;
                                    *(cd_p + nc) = ra;
                                }
                                nc = nc.wrapping_add(1);
                            }
                        }
                    }
                    if rb > 0 && rb != ra && ip >= min_pos.wrapping_add(rb) {
                        let rp = ip.wrapping_sub(rb);
                        if ((unsafe fse::read_le_u32(base + rp) ^ v32) & 0xFFFFFFu32) == 0 {
                            let ml = 3usize.wrapping_add(
                                unsafe zstd_count_match(base + ip + 3, base + rp + 3, match_limit),
                            );
                            if ml > best_ml {
                                best_ml = ml;
                                unsafe {
                                    *(cl_p + nc) = ml;
                                    *(cd_p + nc) = rb;
                                }
                                nc = nc.wrapping_add(1);
                            }
                        }
                    }
                    if rc > 0 && rc != ra && rc != rb && ip >= min_pos.wrapping_add(rc) {
                        let rp = ip.wrapping_sub(rc);
                        if ((unsafe fse::read_le_u32(base + rp) ^ v32) & 0xFFFFFFu32) == 0 {
                            let ml = 3usize.wrapping_add(
                                unsafe zstd_count_match(base + ip + 3, base + rp + 3, match_limit),
                            );
                            if ml > best_ml {
                                best_ml = ml;
                                unsafe {
                                    *(cl_p + nc) = ml;
                                    *(cd_p + nc) = rc;
                                }
                                nc = nc.wrapping_add(1);
                            }
                        }
                    }

                    // 2) Short-distance 3-byte hash-chain walk (`64 KiB` window, up to 12 probes): stops on the
                    // FIRST (closest!) 3-byte match, catching 100% of short 3B matches missed by the `hash4` BT!
                    let h3 = hash3(v32, OPT_HT3_LOG);
                    let mut c3_tag = unsafe *(ht3 + h3);
                    unsafe {
                        *(ch3 + (ip & ch3_mask)) = c3_tag;
                        *(ht3 + h3) = cur_tag;
                    }
                    if best_ml < 4 {
                        let c3_min_pos = if ip > OPT_CH3_SIZE {
                            let m = ip.wrapping_sub(OPT_CH3_SIZE);
                            if m > min_pos {
                                m
                            } else {
                                min_pos
                            }
                        } else {
                            min_pos
                        };
                        let c3_min_tag = ep.wrapping_add(c3_min_pos as u32);
                        let mut p3: usize = 16;
                        while c3_tag >= c3_min_tag && c3_tag < cur_tag && p3 > 0 {
                            p3 = p3.wrapping_sub(1);
                            let c3 = c3_tag.wrapping_sub(ep) as usize;
                            let next3 = unsafe *(ch3 + (c3 & ch3_mask));
                            if ((unsafe fse::read_le_u32(base + c3) ^ v32) & 0xFFFFFFu32) == 0 {
                                let ml = 3usize.wrapping_add(
                                    unsafe zstd_count_match(base + ip + 3, base + c3 + 3, match_limit),
                                );
                                if ml > best_ml && nc < 32 {
                                    best_ml = ml;
                                    unsafe {
                                        *(cl_p + nc) = ml;
                                        *(cd_p + nc) = ip.wrapping_sub(c3);
                                    }
                                    nc = nc.wrapping_add(1);
                                }
                                break;
                            }
                            if next3 >= c3_tag {
                                break;
                            }
                            c3_tag = next3;
                        }
                    }

                    // 3) Full-8MiB chronological Binary Search Tree (`hash4` 1M roots) via pure-leaf 0-spill helper.
                    unsafe Self::bt_search_and_insert(&bt_ctx, ip, v32, cur_tag, max_probes, &mut nc, &mut best_ml);

                    // 3) 7-byte long-hash probe AFTER BT walk: catches distant matches deeper than `max_probes`.
                    let long_tag = long_ent as u32;
                    if best_ml < 256 && (long_ent >> 32) as u32 == fp_l && long_tag >= long_min_tag && long_tag < cur_tag {
                        let lc = long_tag.wrapping_sub(ep) as usize;
                        if ((unsafe fse::read_le_u64(base + lc) ^ v64) & 0xFFFFFFFFFFFFFFu64) == 0 {
                            let ml = 7usize.wrapping_add(
                                unsafe zstd_count_match(base + ip + 7, base + lc + 7, match_limit),
                            );
                            if ml > best_ml && nc < 32 {
                                best_ml = ml;
                                unsafe {
                                    *(cl_p + nc) = ml;
                                    *(cd_p + nc) = ip.wrapping_sub(lc);
                                }
                                nc = nc.wrapping_add(1);
                            }
                        }
                    }

                    // Relax DP states: literal steps already paid `ll_tot(ll_cur) - ll_tot(0)`, so match pays `ll_cost[0]`!
                    let ll_q4 = unsafe *ll_cost_p;
                    let mut ci: usize = 0;
                    while ci < nc {
                        let ml = unsafe *(cl_p + ci);
                        let d = unsafe *(cd_p + ci);
                        let cap_ml = if k.wrapping_add(ml) > seg_len {
                            seg_len.wrapping_sub(k)
                        } else {
                            ml
                        };
                        if cap_ml >= 3 {
                            let mut nr1 = r1;
                            let mut nr2 = r2;
                            let mut nr3 = r3;
                            let off_raw = encode_offset(d, ll_cur, &mut nr1, &mut nr2, &mut nr3);
                            let of_c = tbl::of_code(off_raw as u32) as usize;
                            let base_q4 = ll_q4.wrapping_add(unsafe *(of_cost_p + of_c)).wrapping_add(of_c as u32 << 4);
                            let ml_start = if ci == 0 || d < unsafe *(cd_p + ci.wrapping_sub(1)) {
                                3usize
                            } else {
                                (unsafe *(cl_p + ci.wrapping_sub(1))).wrapping_add(1)
                            };
                            // Relax top 16 lengths (full match down to `cap_ml - 15`) so DP stays fast & preserves rep chains.
                            let mut l = cap_ml;
                            let mut steps: usize = 0;
                            while l >= ml_start && steps < 16 {
                                let ml_c = tbl::ml_code(l.wrapping_sub(3) as u32) as usize;
                                let ml_q4 = (unsafe *(ml_cost_p + ml_c)).wrapping_add(
                                    (unsafe *(ml_bits_p + ml_c)) as u32 << 4,
                                );
                                let cand_cost = c0.wrapping_add(base_q4).wrapping_add(ml_q4);
                                let dst_k = k.wrapping_add(l);
                                if cand_cost < unsafe *(dp_cost + dst_k) {
                                    unsafe {
                                        *(dp_cost + dst_k) = cand_cost;
                                        *(dp_len + dst_k) = l as u16;
                                        *(dp_off + dst_k) = d as u32;
                                        *(dp_lit + dst_k) = 0;
                                        *(dp_r1 + dst_k) = nr1 as u32;
                                        *(dp_r2 + dst_k) = nr2 as u32;
                                        *(dp_r3 + dst_k) = nr3 as u32;
                                    }
                                }
                                if l == ml_start {
                                    break;
                                }
                                l = l.wrapping_sub(1);
                                steps = steps.wrapping_add(1);
                            }
                        }
                        ci = ci.wrapping_add(1);
                    }

                    // Fast bypass for ultra-long matches (>= 512 B):
                    if best_ml >= 512 && k.wrapping_add(best_ml) <= seg_len {
                        let skip_to = k.wrapping_add(best_ml);
                        let mut ins_k = k.wrapping_add(1);
                        let head_lim = if k.wrapping_add(32) < skip_to {
                            k.wrapping_add(32)
                        } else {
                            skip_to
                        };
                        while ins_k < head_lim {
                            let iip = seg_start.wrapping_add(ins_k);
                            if iip.wrapping_add(8) <= block_end {
                                let v32i = unsafe fse::read_le_u32(base + iip);
                                let h3i = hash3(v32i, OPT_HT3_LOG);
                                let tagi = ep.wrapping_add(iip as u32);
                                unsafe {
                                    *(ch3 + (iip & ch3_mask)) = *(ht3 + h3i);
                                    *(ht3 + h3i) = tagi;
                                    Self::bt_insert_only(ht, bt, base, match_limit, ep, long_min_tag, cmask, iip, 12);
                                }
                            }
                            ins_k = ins_k.wrapping_add(1);
                        }
                        let mut tail_k = if skip_to > 32 {
                            skip_to.wrapping_sub(32)
                        } else {
                            head_lim
                        };
                        if tail_k < head_lim {
                            tail_k = head_lim;
                        }
                        while tail_k < skip_to {
                            let iip = seg_start.wrapping_add(tail_k);
                            if iip.wrapping_add(8) <= block_end {
                                let v32i = unsafe fse::read_le_u32(base + iip);
                                let h3i = hash3(v32i, OPT_HT3_LOG);
                                let tagi = ep.wrapping_add(iip as u32);
                                unsafe {
                                    *(ch3 + (iip & ch3_mask)) = *(ht3 + h3i);
                                    *(ht3 + h3i) = tagi;
                                    Self::bt_insert_only(ht, bt, base, match_limit, ep, long_min_tag, cmask, iip, 12);
                                }
                            }
                            tail_k = tail_k.wrapping_add(1);
                        }
                        k = skip_to;
                        continue;
                    }
                }
                k = k.wrapping_add(1);
            }

            // Reconstruct optimal path backwards from `seg_len` down to `0` into pre-allocated scratch (0 allocs!).
            let mut path_cnt: usize = 0;
            let mut cur = seg_len;
            while cur > 0 {
                let l = (unsafe *(dp_len + cur)) as usize;
                let d = (unsafe *(dp_off + cur)) as usize;
                let prev = cur.wrapping_sub(
                    if l == 0 {
                        1usize
                    } else {
                        l
                    },
                );
                if d != 0 && l >= 3 {
                    unsafe {
                        *(path_pos + path_cnt) = seg_start.wrapping_add(prev) as u32;
                        *(path_len + path_cnt) = l as u16;
                        *(path_off + path_cnt) = d as u32;
                    }
                    path_cnt = path_cnt.wrapping_add(1);
                }
                cur = prev;
            }
            let mut pi = path_cnt;
            while pi > 0 {
                pi = pi.wrapping_sub(1);
                let mp = (unsafe *(path_pos + pi)) as usize;
                let ml = (unsafe *(path_len + pi)) as usize;
                let d = (unsafe *(path_off + pi)) as usize;
                let lit_len = mp.wrapping_sub(anchor);
                if lit_len > 0 {
                    unsafe ptr::copy_nonoverlapping(base + anchor, lit_base + lit_len_total, lit_len);
                    let mut li: usize = 0;
                    while li < lit_len {
                        let lb = (unsafe *(base + anchor + li)) as usize;
                        blk_lit_cnt[lb] = blk_lit_cnt[lb].wrapping_add(1);
                        li = li.wrapping_add(1);
                    }
                    blk_lit_tot = blk_lit_tot.wrapping_add(lit_len as u32);
                    lit_len_total = lit_len_total.wrapping_add(lit_len);
                }
                let off_raw = encode_offset(d, lit_len, &mut rep1, &mut rep2, &mut rep3);
                let lc_u = tbl::ll_code(lit_len as u32) as usize;
                let mc_u = tbl::ml_code(ml.wrapping_sub(3) as u32) as usize;
                let oc_u = tbl::of_code(off_raw as u32) as usize;
                blk_ll_cnt[lc_u] = blk_ll_cnt[lc_u].wrapping_add(1);
                blk_ml_cnt[mc_u] = blk_ml_cnt[mc_u].wrapping_add(1);
                blk_of_cnt[oc_u] = blk_of_cnt[oc_u].wrapping_add(1);
                blk_seq_tot = blk_seq_tot.wrapping_add(1);
                unsafe {
                    *(seq_p + seq_cnt) = pack_zseq(lit_len, ml.wrapping_sub(3), off_raw);
                }
                seq_cnt = seq_cnt.wrapping_add(1);
                anchor = mp.wrapping_add(ml);
            }
            // Refine literal & sequence DP costs mid-block at +8K, +16K, +32K, +64K (0 extra BT work!).
            if seg_end.wrapping_sub(block_start) >= next_refine_off && blk_seq_tot >= 64 {
                self.update_opt_costs(&blk_ll_cnt[0..36], &blk_ml_cnt[0..53], &blk_of_cnt[0..32], blk_seq_tot);
                if blk_lit_tot >= 128 {
                    let lt_q4 = log2_q4(blk_lit_tot.wrapping_add(16));
                    for s in 0..256usize {
                        let c = blk_lit_cnt[s];
                        let nc = if c > 0 {
                            let d = lt_q4.wrapping_sub(log2_q4(c));
                            if d < 32 {
                                32u32
                            } else if d > 176 {
                                176u32
                            } else {
                                d
                            }
                        } else {
                            let d = lt_q4.wrapping_add(16);
                            if d > 176 {
                                176u32
                            } else {
                                d
                            }
                        };
                        unsafe {
                            *(lc_p + s) = (*(lc_p + s)).wrapping_add(nc.wrapping_mul(3)) >> 2;
                        }
                    }
                }
                next_refine_off = next_refine_off << 1;
            }
            seg_start = seg_end;
        }

        let tail = block_end.wrapping_sub(anchor);
        if tail > 0 {
            unsafe ptr::copy_nonoverlapping(base + anchor, lit_base + lit_len_total, tail);
            lit_len_total = lit_len_total.wrapping_add(tail);
        }
        unsafe self.seqs.set_len(seq_cnt);
        unsafe self.lits.set_len(lit_len_total);
        *rep1_io = rep1;
        *rep2_io = rep2;
        *rep3_io = rep3;
    }

    // ---- Phase 2: Zero-Copy Literals + Sequences Entropy Encoding Directly Into `out` ----
    @noinline
    fn encode_entropy_range(
        self: &mut ZstdCompressor,
        seq_off: usize,
        num_seq: usize,
        lit_off: usize,
        lit_len: usize,
        bsize: usize,
        level: u32,
        out: &mut Vector<u8>,
    ) bool {
        let start_len = out.len();

        // ---- 2A: Encode Literals Section Directly Into `out` ----
        let new_huff_used = if lit_len == 0 {
            out.push(0); // Raw literals, len = 0
            false
        } else {
            self.encode_literals_range(lit_off, lit_len, level, out)
        };

        // ---- 2B: Encode Sequences Count ----
        if num_seq == 0 {
            out.push(0);
            if out.len().wrapping_sub(start_len) < bsize {
                if new_huff_used {
                    self.prev_huff = self.cur_huff;
                }
                return true;
            }
            return false;
        }
        if num_seq < 128 {
            out.push(num_seq as u8);
        } else if num_seq < 0x7F00 {
            out.push(((num_seq >> 8) + 128) as u8);
            out.push((num_seq & 0xFF) as u8);
        } else {
            out.push(255);
            let adj = (num_seq - 0x7F00) as u16;
            endian::append_le::<u16>(out, adj);
        }

        // ---- 2C: Build Symbol Histograms & Cache Codes (2x unrolled, packed `u32` codes!) ----
        if self.seq_codes.capacity() < num_seq {
            self.seq_codes.reserve(num_seq);
        }
        let mut ll_cnt: [u32; 36] = [0; 36];
        let mut ml_cnt: [u32; 53] = [0; 53];
        let mut of_cnt: [u32; 32] = [0; 32];
        let seq_p = unsafe {
            self.seqs.as_ptr() + seq_off
        };
        let seq_cp = self.seq_codes.as_mut_ptr();
        let ll_cnt_p: *mut u32 = &mut ll_cnt[0];
        let ml_cnt_p: *mut u32 = &mut ml_cnt[0];
        let of_cnt_p: *mut u32 = &mut of_cnt[0];

        unsafe seq_codes_and_hist(seq_p, num_seq, seq_cp, ll_cnt_p, ml_cnt_p, of_cnt_p);
        let mut ll_max: usize = 35;
        while ll_max > 0 && ll_cnt[ll_max] == 0 {
            ll_max = ll_max.wrapping_sub(1);
        }
        let mut ml_max: usize = 52;
        while ml_max > 0 && ml_cnt[ml_max] == 0 {
            ml_max = ml_max.wrapping_sub(1);
        }
        let mut of_max: usize = 31;
        while of_max > 0 && of_cnt[of_max] == 0 {
            of_max = of_max.wrapping_sub(1);
        }

        // Choose optimal encoding mode (RLE / Repeat / Predefined / Dynamic FSE) without copying 1.5 KiB tables!
        let mut ll_norm: [i16; 64] = [0; 64];
        let mut ml_norm: [i16; 64] = [0; 64];
        let mut of_norm: [i16; 64] = [0; 64];
        let mut ll_log: u32 = 0;
        let mut ml_log: u32 = 0;
        let mut of_log: u32 = 0;
        let mut ll_rle: u8 = 0;
        let mut ml_rle: u8 = 0;
        let mut of_rle: u8 = 0;

        let ll_mode = Self::select_seq_mode(
            &ll_cnt[0..36],
            num_seq as u32,
            ll_max,
            tbl::MAX_LL_LOG,
            &tbl::PREDEF_LL_DIST[0..36],
            tbl::PREDEF_LL_LOG,
            &self.prev_ll,
            level,
            &mut self.dyn_ll_tbl,
            &mut ll_norm[0..64],
            &mut ll_log,
            &mut ll_rle,
        );
        let of_mode = Self::select_seq_mode(
            &of_cnt[0..32],
            num_seq as u32,
            of_max,
            tbl::MAX_OF_LOG,
            &tbl::PREDEF_OF_DIST[0..29],
            tbl::PREDEF_OF_LOG,
            &self.prev_of,
            level,
            &mut self.dyn_of_tbl,
            &mut of_norm[0..64],
            &mut of_log,
            &mut of_rle,
        );
        let ml_mode = Self::select_seq_mode(
            &ml_cnt[0..53],
            num_seq as u32,
            ml_max,
            tbl::MAX_ML_LOG,
            &tbl::PREDEF_ML_DIST[0..53],
            tbl::PREDEF_ML_LOG,
            &self.prev_ml,
            level,
            &mut self.dyn_ml_tbl,
            &mut ml_norm[0..64],
            &mut ml_log,
            &mut ml_rle,
        );

        let modes_byte: u8 = ll_mode << 6 | of_mode << 4 | ml_mode << 2;
        out.push(modes_byte);

        // Emit FSE/RLE headers in RFC 8878 order: LL, OF, ML.
        if ll_mode == tbl::MODE_RLE {
            out.push(ll_rle);
        } else if ll_mode == tbl::MODE_FSE {
            fse::write_fse_ncount(&ll_norm[0..64], ll_max, ll_log, out);
        }
        if of_mode == tbl::MODE_RLE {
            out.push(of_rle);
        } else if of_mode == tbl::MODE_FSE {
            fse::write_fse_ncount(&of_norm[0..64], of_max, of_log, out);
        }
        if ml_mode == tbl::MODE_RLE {
            out.push(ml_rle);
        } else if ml_mode == tbl::MODE_FSE {
            fse::write_fse_ncount(&ml_norm[0..64], ml_max, ml_log, out);
        }

        // ---- 2D: Encode Sequence Bitstream Backward Directly Into `out` (0 scratch copy!) ----
        let bs_off = out.len();
        let max_bs_bytes = num_seq.wrapping_mul(12).wrapping_add(64);
        if bs_off.wrapping_add(max_bs_bytes) > out.capacity() {
            out.reserve(max_bs_bytes);
        }
        let bs_ptr = unsafe {
            out.as_mut_ptr() + bs_off
        };
        let ll_tbl_ref = if ll_mode == tbl::MODE_PREDEFINED {
            &self.predef_ll
        } else if ll_mode == tbl::MODE_REPEAT {
            &self.prev_ll.tbl
        } else {
            &self.dyn_ll_tbl
        };
        let ml_tbl_ref = if ml_mode == tbl::MODE_PREDEFINED {
            &self.predef_ml
        } else if ml_mode == tbl::MODE_REPEAT {
            &self.prev_ml.tbl
        } else {
            &self.dyn_ml_tbl
        };
        let of_tbl_ref = if of_mode == tbl::MODE_PREDEFINED {
            &self.predef_of
        } else if of_mode == tbl::MODE_REPEAT {
            &self.prev_of.tbl
        } else {
            &self.dyn_of_tbl
        };
        let bs_len = unsafe Self::emit_seq_bitstream(seq_p, seq_cp, num_seq, ll_tbl_ref, ml_tbl_ref, of_tbl_ref, bs_ptr);
        if bs_len == 0 {
            return false;
        }
        unsafe out.set_len(bs_off.wrapping_add(bs_len));

        // Only update `prev_huff`/`prev_ll`/`prev_ml`/`prev_of` (and optimal DP symbol costs) if emitted!
        if out.len().wrapping_sub(start_len) < bsize {
            if level >= 13 {
                self.update_opt_costs(&ll_cnt[0..36], &ml_cnt[0..53], &of_cnt[0..32], num_seq as u32);
            }
            if new_huff_used {
                self.prev_huff = self.cur_huff;
            }
            Self::update_prev_fse(
                &mut self.prev_ll,
                ll_mode,
                if ll_mode == tbl::MODE_PREDEFINED {
                    &self.predef_ll
                } else {
                    &self.dyn_ll_tbl
                },
                &ll_norm[0..64],
                ll_max,
                ll_log,
                ll_rle,
                &tbl::PREDEF_LL_DIST[0..36],
                tbl::PREDEF_LL_LOG,
            );
            Self::update_prev_fse(
                &mut self.prev_of,
                of_mode,
                if of_mode == tbl::MODE_PREDEFINED {
                    &self.predef_of
                } else {
                    &self.dyn_of_tbl
                },
                &of_norm[0..64],
                of_max,
                of_log,
                of_rle,
                &tbl::PREDEF_OF_DIST[0..29],
                tbl::PREDEF_OF_LOG,
            );
            Self::update_prev_fse(
                &mut self.prev_ml,
                ml_mode,
                if ml_mode == tbl::MODE_PREDEFINED {
                    &self.predef_ml
                } else {
                    &self.dyn_ml_tbl
                },
                &ml_norm[0..64],
                ml_max,
                ml_log,
                ml_rle,
                &tbl::PREDEF_ML_DIST[0..53],
                tbl::PREDEF_ML_LOG,
            );
        }
        return true;
    }

    const fn update_prev_fse(
        dst: &mut EncFseState,
        mode: u8,
        tbl_ref: &fse::FseEncTable,
        norm: []i16,
        max_sym: usize,
        log: u32,
        rle_sym: u8,
        predef_dist: []i16,
        predef_log: u32,
    ) {
        if mode == tbl::MODE_REPEAT {
            return;
        }
        dst.valid = true;
        dst.tbl = *tbl_ref;
        if mode == tbl::MODE_RLE {
            dst.is_rle = true;
            dst.rle_sym = rle_sym;
            dst.log = 0;
        } else if mode == tbl::MODE_PREDEFINED {
            dst.is_rle = false;
            dst.log = predef_log;
            dst.max_sym = predef_dist.len().wrapping_sub(1);
            for i in 0..predef_dist.len() {
                dst.norm[i] = predef_dist[i];
            }
        } else {
            dst.is_rle = false;
            dst.log = log;
            dst.max_sym = max_sym;
            for i in 0..=max_sym {
                dst.norm[i] = norm[i];
            }
        }
    }

    const fn select_seq_mode(
        counts: []u32,
        total: u32,
        max_sym: usize,
        max_log: u32,
        predef_dist: []i16,
        predef_log: u32,
        prev: &EncFseState,
        level: u32,
        out_tbl: &mut fse::FseEncTable,
        out_norm: []mut i16,
        out_log: &mut u32,
        out_rle: &mut u8,
    ) u8 {
        let mut distinct: usize = 0;
        let mut only_sym: u8 = 0;
        for s in 0..=max_sym {
            if counts[s] > 0 {
                distinct = distinct.wrapping_add(1);
                only_sym = s as u8;
            }
        }
        if distinct == 1 {
            out_tbl.build_rle(only_sym);
            *out_rle = only_sym;
            return tbl::MODE_RLE;
        }

        // Compute candidate bit costs: Predefined, Repeat, Dynamic FSE.
        let mut best_mode: u8 = tbl::MODE_PREDEFINED;
        let mut best_cost: u64 = if max_sym < predef_dist.len() {
            estimate_fse_norm_bits(predef_dist, predef_log, counts, max_sym)
        } else {
            0xFFFFFFFFFFFFFFFFu64
        };

        if prev.covers(counts, max_sym) {
            let rep_cost = prev.estimate_bits(counts, max_sym);
            if rep_cost < best_cost {
                best_cost = rep_cost;
                best_mode = tbl::MODE_REPEAT;
            }
        }

        // Try dynamic FSE when `total >= 64` (or mandatory if `max_sym >= predef_dist.len()`).
        let must_dyn = best_cost == 0xFFFFFFFFFFFFFFFFu64;
        if must_dyn || total >= 64 && (level >= 3 || total >= 256) {
            let log = choose_fse_log(total, distinct, max_log);
            if fse::normalize_counts(counts, total, max_sym, log, out_norm) {
                // Account for FSE NCount header overhead (~10-16 bytes).
                let hdr_bits: u64 = if level >= 13 {
                    80u64
                } else {
                    128u64
                };
                let dyn_cost = estimate_fse_norm_bits(out_norm, log, counts, max_sym).wrapping_add(hdr_bits);
                if must_dyn || dyn_cost < best_cost {
                    if out_tbl.build(out_norm, max_sym, log) {
                        *out_log = log;
                        return tbl::MODE_FSE;
                    }
                }
            }
        }

        return best_mode;
    }

    // Dispatch to specialized `ALL_FSE = true` reverse sequence bitstream emitter (0 per-seq mode branches/spills!).
    @always_inline
    unsafe const fn emit_seq_bitstream(
        seqs: *const u64,
        seq_codes: *const u32,
        num_seq: usize,
        ll_tbl: &fse::FseEncTable,
        ml_tbl: &fse::FseEncTable,
        of_tbl: &fse::FseEncTable,
        dst: *mut u8,
    ) usize {
        if likely(ll_tbl.log > 0 && ml_tbl.log > 0 && of_tbl.log > 0) {
            return Self::emit_seq_bitstream_core::<1>(seqs, seq_codes, num_seq, ll_tbl, ml_tbl, of_tbl, dst);
        }
        return Self::emit_seq_bitstream_core::<0>(seqs, seq_codes, num_seq, ll_tbl, ml_tbl, of_tbl, dst);
    }

    // Pure-leaf 0-spill reverse sequence bitstream emitter (RFC 8878 §3.1.1.3.2).
    // Packs `(ll, ml, of)` codes into 1 `u32` + accesses `*_tbl` via 3 base pointers (0 stack spills!).
    @noinline
    unsafe const fn emit_seq_bitstream_core<const ALL_FSE: usize>(
        seqs: *const u64,
        seq_codes: *const u32,
        num_seq: usize,
        ll_tbl: &fse::FseEncTable,
        ml_tbl: &fse::FseEncTable,
        of_tbl: &fse::FseEncTable,
        dst: *mut u8,
    ) usize {
        let ll_info_p: *const u64 = &tbl::LL_EXTRA_INFO[0];
        let ml_info_p: *const u64 = &tbl::ML_EXTRA_INFO[0];

        let mut op = dst;
        let mut bit_buf: u64 = 0;
        let mut nbits: u32 = 0;

        let last = num_seq.wrapping_sub(1);
        let s_last = *(seqs + last);
        let pk_last = *(seq_codes + last);
        let lc_last = (pk_last & 0x3F) as usize;
        let mc_last = (pk_last >> 8 & 0x3F) as usize;
        let oc_last = (pk_last >> 16 & 0x1F) as usize;

        let mut st_ll: u32 = if ALL_FSE == 0 && ll_tbl.log == 0 {
            0u32
        } else {
            let tt = ll_tbl.sym_tt[lc_last];
            let dnb = tt as u32;
            let dfs = (tt >> 32) as i32;
            let nb = dnb.wrapping_add(1u32 << 15) >> 16;
            let tmp = (nb << 16).wrapping_sub(dnb);
            let idx = (tmp.wrapping_shr(nb) as i32).wrapping_add(dfs) as usize;
            ll_tbl.state_table[idx & 511]
        };
        let mut st_ml: u32 = if ALL_FSE == 0 && ml_tbl.log == 0 {
            0u32
        } else {
            let tt = ml_tbl.sym_tt[mc_last];
            let dnb = tt as u32;
            let dfs = (tt >> 32) as i32;
            let nb = dnb.wrapping_add(1u32 << 15) >> 16;
            let tmp = (nb << 16).wrapping_sub(dnb);
            let idx = (tmp.wrapping_shr(nb) as i32).wrapping_add(dfs) as usize;
            ml_tbl.state_table[idx & 511]
        };
        let mut st_of: u32 = if ALL_FSE == 0 && of_tbl.log == 0 {
            0u32
        } else {
            let tt = of_tbl.sym_tt[oc_last];
            let dnb = tt as u32;
            let dfs = (tt >> 32) as i32;
            let nb = dnb.wrapping_add(1u32 << 15) >> 16;
            let tmp = (nb << 16).wrapping_sub(dnb);
            let idx = (tmp.wrapping_shr(nb) as i32).wrapping_add(dfs) as usize;
            of_tbl.state_table[idx & 511]
        };

        // Emit extra bits for the LAST sequence: LL_extra, ML_extra, OF_extra.
        let ll_i0 = *(ll_info_p + lc_last);
        let ml_i0 = *(ml_info_p + mc_last);
        let ll_nb0 = (ll_i0 >> 32) as u32;
        let ml_nb0 = (ml_i0 >> 32) as u32;
        let of_nb0 = oc_last as u32;
        let ll_v0 = seq_ll(s_last).wrapping_sub(ll_i0 as u32) as u64;
        let ml_v0 = seq_ml3(s_last).wrapping_sub(ml_i0 as u32) as u64;
        bit_buf = ll_v0 | ml_v0.wrapping_shl(ll_nb0);
        nbits = ll_nb0.wrapping_add(ml_nb0);
        if unlikely(nbits.wrapping_add(of_nb0) > 56) {
            fse::write_le_u64(op, bit_buf);
            let adv = (nbits >> 3) as usize;
            op = op + adv;
            bit_buf = bit_buf.wrapping_shr(adv as u32 << 3);
            nbits &= 7;
        }
        let of_v0 = (seq_of(s_last) ^ 1u32.wrapping_shl(of_nb0)) as u64;
        bit_buf |= of_v0.wrapping_shl(nbits);
        nbits = nbits.wrapping_add(of_nb0);
        fse::write_le_u64(op, bit_buf);
        let adv0 = (nbits >> 3) as usize;
        op = op + adv0;
        bit_buf = bit_buf.wrapping_shr(adv0 as u32 << 3);
        nbits &= 7;

        // Loop backwards `last - 1` down to `0`: compute FSE bits `(OF, ML, LL)` and extra bits `(LL, ML)`
        // in TWO independent shift chains (halves critical-path latency vs 6-deep serial `bit_buf |=`).
        let mut i = last;
        while i > 0 {
            i = i.wrapping_sub(1);
            let s = *(seqs + i);
            let pk = *(seq_codes + i);
            let lc = (pk & 0x3F) as usize;
            let mc = (pk >> 8 & 0x3F) as usize;
            let oc = (pk >> 16 & 0x1F) as usize;

            if ALL_FSE != 0 {
                // Parallel chain A: FSE transitions (`OF`, `ML`, `LL`, max 8+9+9 = 26 bits).
                let of_tt = of_tbl.sym_tt[oc];
                let ml_tt = ml_tbl.sym_tt[mc];
                let ll_tt = ll_tbl.sym_tt[lc];
                let of_fnb = st_of.wrapping_add(of_tt as u32) >> 16;
                let ml_fnb = st_ml.wrapping_add(ml_tt as u32) >> 16;
                let ll_fnb = st_ll.wrapping_add(ll_tt as u32) >> 16;
                let of_fv = st_of as u64 & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(of_fnb);
                let ml_fv = st_ml as u64 & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(ml_fnb);
                let ll_fv = st_ll as u64 & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(ll_fnb);
                let of_idx = (st_of.wrapping_shr(of_fnb) as i32).wrapping_add((of_tt >> 32) as i32) as usize;
                let ml_idx = (st_ml.wrapping_shr(ml_fnb) as i32).wrapping_add((ml_tt >> 32) as i32) as usize;
                let ll_idx = (st_ll.wrapping_shr(ll_fnb) as i32).wrapping_add((ll_tt >> 32) as i32) as usize;
                st_of = of_tbl.state_table[of_idx & 511];
                st_ml = ml_tbl.state_table[ml_idx & 511];
                st_ll = ll_tbl.state_table[ll_idx & 511];

                // Parallel chain B: extra bits (`LL`, `ML`, max 16+16 = 32 bits).
                let ll_inf = *(ll_info_p + lc);
                let ml_inf = *(ml_info_p + mc);
                let ll_nb = (ll_inf >> 32) as u32;
                let ml_nb = (ml_inf >> 32) as u32;
                let of_nb = oc as u32;
                let ll_v = seq_ll(s).wrapping_sub(ll_inf as u32) as u64;
                let ml_v = seq_ml3(s).wrapping_sub(ml_inf as u32) as u64;
                let of_v = (seq_of(s) ^ 1u32.wrapping_shl(of_nb)) as u64;

                let of_ml_fnb = of_fnb.wrapping_add(ml_fnb);
                let fse_bits = of_fv | ml_fv.wrapping_shl(of_fnb) | ll_fv.wrapping_shl(of_ml_fnb);
                let fse_nb = of_ml_fnb.wrapping_add(ll_fnb);
                let lm_bits = ll_v | ml_v.wrapping_shl(ll_nb);
                let lm_nb = ll_nb.wrapping_add(ml_nb);

                bit_buf |= fse_bits.wrapping_shl(nbits);
                nbits = nbits.wrapping_add(fse_nb);
                if unlikely(nbits.wrapping_add(lm_nb).wrapping_add(of_nb) > 63) {
                    // Safe fallback when `nbits(<=33) + ll(<=16) + ml(<=16) + of(<=27) > 63`.
                    bit_buf |= ll_v.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(ll_nb);
                    fse::write_le_u64(op, bit_buf);
                    let adv_m = (nbits >> 3) as usize;
                    op = op + adv_m;
                    bit_buf = bit_buf.wrapping_shr(adv_m as u32 << 3);
                    nbits &= 7;
                    bit_buf |= ml_v.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(ml_nb);
                    bit_buf |= of_v.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(of_nb);
                } else {
                    bit_buf |= lm_bits.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(lm_nb);
                    bit_buf |= of_v.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(of_nb);
                }
                fse::write_le_u64(op, bit_buf);
                let adv2 = (nbits >> 3) as usize;
                op = op + adv2;
                bit_buf = bit_buf.wrapping_shr(adv2 as u32 << 3);
                nbits &= 7;
            } else {
                if of_tbl.log > 0 {
                    let tt = of_tbl.sym_tt[oc];
                    let nb = st_of.wrapping_add(tt as u32) >> 16;
                    let v = st_of as u64 & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(nb);
                    bit_buf |= v.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(nb);
                    let idx = (st_of.wrapping_shr(nb) as i32).wrapping_add((tt >> 32) as i32) as usize;
                    st_of = of_tbl.state_table[idx & 511];
                }
                if ml_tbl.log > 0 {
                    let tt = ml_tbl.sym_tt[mc];
                    let nb = st_ml.wrapping_add(tt as u32) >> 16;
                    let v = st_ml as u64 & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(nb);
                    bit_buf |= v.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(nb);
                    let idx = (st_ml.wrapping_shr(nb) as i32).wrapping_add((tt >> 32) as i32) as usize;
                    st_ml = ml_tbl.state_table[idx & 511];
                }
                if ll_tbl.log > 0 {
                    let tt = ll_tbl.sym_tt[lc];
                    let nb = st_ll.wrapping_add(tt as u32) >> 16;
                    let v = st_ll as u64 & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(nb);
                    bit_buf |= v.wrapping_shl(nbits);
                    nbits = nbits.wrapping_add(nb);
                    let idx = (st_ll.wrapping_shr(nb) as i32).wrapping_add((tt >> 32) as i32) as usize;
                    st_ll = ll_tbl.state_table[idx & 511];
                }
                let ll_inf = *(ll_info_p + lc);
                let ml_inf = *(ml_info_p + mc);
                let ll_nb = (ll_inf >> 32) as u32;
                let ml_nb = (ml_inf >> 32) as u32;
                let of_nb = oc as u32;
                let ll_v = seq_ll(s).wrapping_sub(ll_inf as u32) as u64;
                bit_buf |= ll_v.wrapping_shl(nbits);
                nbits = nbits.wrapping_add(ll_nb);
                if unlikely(nbits.wrapping_add(ml_nb).wrapping_add(of_nb) > 63) {
                    fse::write_le_u64(op, bit_buf);
                    let adv_m = (nbits >> 3) as usize;
                    op = op + adv_m;
                    bit_buf = bit_buf.wrapping_shr(adv_m as u32 << 3);
                    nbits &= 7;
                }
                let ml_v = seq_ml3(s).wrapping_sub(ml_inf as u32) as u64;
                bit_buf |= ml_v.wrapping_shl(nbits);
                nbits = nbits.wrapping_add(ml_nb);
                let of_v = (seq_of(s) ^ 1u32.wrapping_shl(of_nb)) as u64;
                bit_buf |= of_v.wrapping_shl(nbits);
                nbits = nbits.wrapping_add(of_nb);
                fse::write_le_u64(op, bit_buf);
                let adv2 = (nbits >> 3) as usize;
                op = op + adv2;
                bit_buf = bit_buf.wrapping_shr(adv2 as u32 << 3);
                nbits &= 7;
            }
        }

        // Emit initial states in reverse of decoder order (`ML, OF, LL`, max 9+8+9 = 26 bits).
        let ll_log = ll_tbl.log;
        let ml_log = ml_tbl.log;
        let of_log = of_tbl.log;
        if ALL_FSE != 0 || ml_log > 0 {
            let v = st_ml.wrapping_sub(1u32.wrapping_shl(ml_log)) as u64;
            bit_buf |= v.wrapping_shl(nbits);
            nbits = nbits.wrapping_add(ml_log);
        }
        if ALL_FSE != 0 || of_log > 0 {
            let v = st_of.wrapping_sub(1u32.wrapping_shl(of_log)) as u64;
            bit_buf |= v.wrapping_shl(nbits);
            nbits = nbits.wrapping_add(of_log);
        }
        if ALL_FSE != 0 || ll_log > 0 {
            let v = st_ll.wrapping_sub(1u32.wrapping_shl(ll_log)) as u64;
            bit_buf |= v.wrapping_shl(nbits);
            nbits = nbits.wrapping_add(ll_log);
        }
        // Emit sentinel `1` bit and flush final bytes.
        bit_buf |= 1u64.wrapping_shl(nbits);
        nbits = nbits.wrapping_add(1);
        while nbits > 0 {
            *op = bit_buf as u8;
            op = op + 1;
            bit_buf >>= 8;
            nbits = if nbits >= 8 {
                nbits.wrapping_sub(8)
            } else {
                0
            };
        }
        return (op - dst) as usize;
    }

    // Encode literals section (`Raw`, `RLE`, `Compressed`, or `Treeless` 1x/4x Huffman) directly into `out`.
    // Zero `lit_scratch` copy: header length depends solely on `lit_len` (`<1024` -> 3B, `<16384` -> 4B, else 5B)!
    fn encode_literals_range(
        self: &mut ZstdCompressor,
        lit_off: usize,
        lit_len: usize,
        level: u32,
        out: &mut Vector<u8>,
    ) bool {
        let lp = unsafe {
            self.lits.as_ptr() + lit_off
        };

        // Tiny literal runs: always Raw.
        if lit_len < 32 {
            Self::write_raw_rle_lit_header(out, tbl::LIT_RAW, lit_len);
            out.extend_from_slice(self.lits.as_slice()[lit_off..lit_off.wrapping_add(lit_len)]);
            return false;
        }

        // 0-spill pure-leaf 4-way byte histogram (breaks store-forwarding stalls!).
        let mut c0: [u32; 256] = [0; 256];
        let (distinct, only_byte) = unsafe hist_u8_4x(lp, lit_len, &mut c0[0]);
        if distinct == 1 {
            Self::write_raw_rle_lit_header(out, tbl::LIT_RLE, lit_len);
            out.push(only_byte);
            return false;
        }

        // Compare `Treeless` (reuse `prev_huff`) vs freshly built `cur_huff` vs `Raw`.
        let raw_bits = (lit_len as u64).wrapping_mul(8);
        let repeat_bits = self.prev_huff.estimate_bits(&c0[0..256]);
        let mut use_repeat = false;
        let mut use_new = false;

        let rebuild_thr: usize = if level >= 13 {
            256usize
        } else if level <= 2 {
            4096usize
        } else {
            1024usize
        };
        let mut new_bits: u64 = 0xFFFFFFFFFFFFFFFFu64;
        let skip_huff_rebuild = level <= 2 && repeat_bits != 0xFFFFFFFFFFFFFFFFu64 && repeat_bits.wrapping_mul(100) < raw_bits.wrapping_mul(
            84,
        ) && lit_len < 8192;
        if !skip_huff_rebuild && (repeat_bits == 0xFFFFFFFFFFFFFFFFu64 || lit_len >= rebuild_thr) {
            if self.cur_huff.build(&c0[0..256]) {
                new_bits = self.cur_huff.estimate_bits(&c0[0..256]).wrapping_add(256);
            }
        }
        if repeat_bits < new_bits && repeat_bits.wrapping_add(96) < raw_bits {
            use_repeat = true;
        } else if new_bits.wrapping_add(96) < raw_bits {
            use_new = true;
        }

        if use_repeat || use_new {
            let four_streams = lit_len >= 256;
            let lit_hdr_size: usize = if lit_len < 1024 {
                3
            } else if lit_len < 16384 {
                4
            } else {
                5
            };
            let lit_start = out.len();
            if out.capacity() < lit_start.wrapping_add(lit_len).wrapping_add(32) {
                out.reserve(lit_len.wrapping_add(32));
            }
            for _ in 0..lit_hdr_size {
                out.push(0);
            }
            let payload_start = out.len();
            let mut hdr_ok = true;
            if use_new {
                hdr_ok = self.cur_huff.write_header(out);
            }
            if hdr_ok {
                let tree_len = out.len().wrapping_sub(payload_start);
                let max_payload = lit_len.wrapping_sub(
                    if lit_len > 16 {
                        8usize
                    } else {
                        0usize
                    },
                );
                if tree_len < max_payload {
                    let avail = max_payload.wrapping_sub(tree_len);
                    let dst_off = out.len();
                    let buf_need = lit_len.wrapping_add(lit_len >> 1).wrapping_add(96);
                    if out.capacity() < dst_off.wrapping_add(buf_need) {
                        out.reserve(buf_need);
                    }
                    let buf_cap = out.capacity().wrapping_sub(dst_off);
                    let dst_p = unsafe {
                        out.as_mut_ptr() + dst_off
                    };
                    let tbl_ref = if use_repeat {
                        &self.prev_huff
                    } else {
                        &self.cur_huff
                    };
                    let written = if four_streams {
                        unsafe fse::huff_encode_4x(tbl_ref, lp, lit_len, dst_p, avail, buf_cap)
                    } else {
                        unsafe fse::huff_encode_1x(tbl_ref, lp, lit_len, dst_p, avail)
                    };
                    if written > 0 {
                        let comp_len = tree_len.wrapping_add(written);
                        let ltype = if use_repeat {
                            tbl::LIT_TREELESS
                        } else {
                            tbl::LIT_COMPRESSED
                        };
                        if Self::patch_comp_lit_header(
                            out.as_mut_ptr(),
                            lit_start,
                            lit_hdr_size,
                            ltype,
                            four_streams,
                            lit_len,
                            comp_len,
                        ) {
                            unsafe out.set_len(dst_off.wrapping_add(written));
                            return use_new;
                        }
                    }
                }
            }
            out.truncate(lit_start);
        }

        // Fallback: Raw literals.
        Self::write_raw_rle_lit_header(out, tbl::LIT_RAW, lit_len);
        out.extend_from_slice(self.lits.as_slice()[lit_off..lit_off.wrapping_add(lit_len)]);
        return false;
    }

    fn write_raw_rle_lit_header(out: &mut Vector<u8>, ltype: u8, lit_len: usize) {
        if lit_len < 32 {
            out.push(ltype | lit_len as u8 << 3);
        } else if lit_len < 4096 {
            let h: u16 = ltype as u16 | 1u16 << 2 | lit_len as u16 << 4;
            endian::append_le::<u16>(out, h);
        } else {
            let h: u32 = ltype as u32 | 3u32 << 2 | lit_len as u32 << 4;
            out.push(h as u8);
            out.push((h >> 8) as u8);
            out.push((h >> 16) as u8);
        }
    }

    const fn patch_comp_lit_header(
        out_p: *mut u8,
        off: usize,
        hdr_size: usize,
        ltype: u8,
        four_streams: bool,
        regen: usize,
        comp: usize,
    ) bool {
        let p = unsafe {
            out_p + off
        };
        if hdr_size == 3 && regen < 1024 && comp < 1024 {
            let sflag: u32 = if four_streams {
                1u32 << 2
            } else {
                0u32
            };
            let h: u32 = ltype as u32 | sflag | regen as u32 << 4 | comp as u32 << 14;
            unsafe {
                *p = h as u8;
                *(p + 1) = (h >> 8) as u8;
                *(p + 2) = (h >> 16) as u8;
            }
            return true;
        }
        if hdr_size == 4 && four_streams && regen < 16384 && comp < 16384 {
            let h: u32 = ltype as u32 | 2u32 << 2 | regen as u32 << 4 | comp as u32 << 18;
            unsafe fse::write_le_u32(p, h);
            return true;
        }
        if hdr_size == 5 && four_streams && regen < 262144 && comp < 262144 {
            let h: u64 = ltype as u64 | 3u64 << 2 | regen as u64 << 4 | comp as u64 << 22;
            unsafe {
                fse::write_le_u32(p, h as u32);
                *(p + 4) = (h >> 32) as u8;
            }
            return true;
        }
        return false;
    }
}

/// Compress `src` into an RFC 8878 Zstandard frame using default level 3.
pub fn compress(src: []u8) Vector<u8> {
    return compress_with_options(src, ZstdOptions::default_options());
}

/// Compress `src` into an RFC 8878 Zstandard frame at compression `level` (`1..=19`).
pub fn compress_level(src: []u8, level: u32) Vector<u8> {
    return compress_with_options(src, ZstdOptions::with_level(level));
}

/// Compress `src` into an RFC 8878 Zstandard frame using explicit `opts`.
pub fn compress_with_options(src: []u8, opts: ZstdOptions) Vector<u8> {
    let mut c = ZstdCompressor::new_for_level(opts.level);
    let mut out = Vector::<u8>::with_capacity(compress_bound(src.len()));
    let _ = c.compress_into(src, opts, None, &mut out);
    return out;
}

/// Compress `src` into an RFC 8878 Zstandard frame using preset dictionary `dict` and `opts`.
pub fn compress_with_dict(src: []u8, dict: &dec::ZstdDict, opts: ZstdOptions) Vector<u8> {
    let mut c = ZstdCompressor::new_for_level(opts.level);
    let mut out = Vector::<u8>::with_capacity(compress_bound(src.len()));
    let _ = c.compress_into(src, opts, Some(dict), &mut out);
    return out;
}

/// Compress `src` into fixed output slice `dst` using `opts`, returning compressed byte length.
pub fn compress_into(src: []u8, dst: []mut u8, opts: ZstdOptions) Result<usize, cerr::CompressError> {
    let mut c = ZstdCompressor::new_for_level(opts.level);
    let mut out = Vector::<u8>::with_capacity(compress_bound(src.len()));
    let n = c.compress_into(src, opts, None, &mut out);
    if n > dst.len() {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::BufferTooSmall, n));
    }
    if n > 0 {
        unsafe ptr::copy_nonoverlapping(out.as_ptr(), dst.as_mut_ptr(), n);
    }
    return Ok(n);
}

// ============================================================================
// Multi-Core Parallel Zstandard Frame Encoder (Concatenated RFC 8878 Frames)
// ============================================================================

// Send+Sync wrappers for dynamic work-stealing parallel Zstd frame compression.
@derive(Copy)
struct SharedSrcPtr {
    ptr: *const u8,
}

unsafe extend SharedSrcPtr as Send {}
unsafe extend SharedSrcPtr as Sync {}

@derive(Copy)
struct SharedTaskPtr {
    ptr: *mut ParallelFrameTask,
}

unsafe extend SharedTaskPtr as Send {}
unsafe extend SharedTaskPtr as Sync {}

@derive(Copy)
struct SharedCursorPtr {
    ptr: *mut atomics::Atomic<usize>,
}

unsafe extend SharedCursorPtr as Send {}
unsafe extend SharedCursorPtr as Sync {}

struct ParallelFrameTask {
    lo: usize,
    hi: usize,
    worker_idx: usize,
    buf_off: usize,
    comp_len: usize,
}

struct ParallelZstdWorker {
    worker_idx: usize,
    buf: Vector<u8>,
}

/// Compress `src` across multiple CPU cores into concatenated RFC 8878 Zstandard frames.
///
/// The resulting stream decodes identically with [`dec::decompress`] and the standard `zstd` CLI.
/// Falls back to single-threaded encoding when `src.len() < 256 KiB` or `threads <= 1`.
pub fn compress_parallel(src: []u8, opts: ZstdOptions, threads: usize) Vector<u8> {
    let n = src.len();
    let pc = topo::physical_cores();
    let hw = if pc > 0 {
        pc
    } else {
        4usize
    };
    let nthreads = if threads == 0 {
        hw
    } else if threads > hw {
        hw
    } else {
        threads
    };
    if n < PARALLEL_MIN_BYTES || nthreads <= 1 {
        return compress_with_options(src, opts);
    }

    // Oversubscribe chunks (4x) with dynamic work-stealing so heterogeneous Apple Silicon P/E
    // cores finish together with zero per-chunk hash `memset`!
    let mut num_chunks = nthreads.wrapping_mul(4);
    let min_chunk: usize = 128 * 1024;
    let max_chunks = n / min_chunk;
    if num_chunks > max_chunks {
        num_chunks = max_chunks;
    }
    if num_chunks <= 1 {
        return compress_with_options(src, opts);
    }
    let chunk_len = n.wrapping_add(num_chunks - 1) / num_chunks;
    let mut tasks = Vector::<ParallelFrameTask>::with_capacity(num_chunks);
    let mut lo: usize = 0;
    while lo < n {
        let mut hi = lo.wrapping_add(chunk_len);
        if hi > n {
            hi = n;
        }
        tasks.push(ParallelFrameTask { lo: lo, hi: hi, worker_idx: 0, buf_off: 0, comp_len: 0 });
        lo = hi;
    }
    let actual_chunks = tasks.len();
    let num_workers = if nthreads < actual_chunks {
        nthreads
    } else {
        actual_chunks
    };
    let per_worker_est = (n / num_workers).wrapping_mul(3) / 4 + 4096;
    let mut worker_states = Vector::<ParallelZstdWorker>::with_capacity(num_workers);
    for wi in 0..num_workers {
        worker_states.push(ParallelZstdWorker { worker_idx: wi, buf: Vector::<u8>::new() });
    }

    let shared_src = SharedSrcPtr { ptr: src.as_ptr() };
    let shared_tasks = SharedTaskPtr { ptr: tasks.as_mut_ptr() };
    let mut cursor = atomics::Atomic::<usize>::new(0);
    let shared_cursor = SharedCursorPtr { ptr: &mut cursor };

    let mut run_opts = pdata::Options::physical_cores();
    run_opts.schedule = pdata::Schedule::Static;
    run_opts.grain_size = 1;
    run_opts.max_workers = num_workers;

    pdata::each_mut_with(
        &mut worker_states,
        run_opts,
        |w: &mut ParallelZstdWorker| {
            let mut comp = ZstdCompressor::new_for_level(opts.level);
            w.buf.reserve(per_worker_est);
            loop {
                let idx = unsafe (*shared_cursor.ptr).fetch_add(1, atomics::MemoryOrder::Relaxed);
                if idx >= actual_chunks {
                    break;
                }
                let slice = unsafe {
                    let task = shared_tasks.ptr + idx;
                    Slice::<u8> { ptr: shared_src.ptr + (*task).lo, len: (*task).hi.wrapping_sub((*task).lo) }
                };
                let start_off = w.buf.len();
                let clen = comp.compress_into(slice, opts, None, &mut w.buf);
                unsafe {
                    let task = shared_tasks.ptr + idx;
                    (*task).worker_idx = w.worker_idx;
                    (*task).buf_off = start_off;
                    (*task).comp_len = clen;
                }
            }
        },
    );

    let mut total: usize = 0;
    for ti in 0..actual_chunks {
        total = total.wrapping_add(tasks[ti].comp_len);
    }
    let mut out = Vector::<u8>::with_capacity(total);
    let out_p = out.as_mut_ptr();
    let mut dst_off: usize = 0;
    for ti in 0..actual_chunks {
        let t = tasks[ti];
        if t.comp_len > 0 {
            let src_p = unsafe {
                worker_states[t.worker_idx].buf.as_ptr() + t.buf_off
            };
            unsafe ptr::copy_nonoverlapping(src_p, out_p + dst_off, t.comp_len);
            dst_off = dst_off.wrapping_add(t.comp_len);
        }
    }
    unsafe out.set_len(total);
    return out;
}

// ============================================================================
// Streaming RFC 8878 Zstandard Encoder (`ZstdEncoder<W: Writer>`)
// ============================================================================

/// Streaming RFC 8878 Zstandard encoder implementing [`Writer`].
pub struct ZstdEncoder<W: Writer> {
    inner: Option<W>,
    opts: ZstdOptions,
    buf: Vector<u8>,
    finished: bool,
}

extend<W: Writer> ZstdEncoder<W> {
    /// Wrap `inner` in a streaming [`ZstdEncoder`] with default level 3.
    pub fn new(inner: W) ZstdEncoder<W> {
        return ZstdEncoder::<W>::with_options(inner, ZstdOptions::default_options());
    }

    /// Wrap `inner` in a streaming [`ZstdEncoder`] configured with `opts`.
    pub fn with_options(inner: W, opts: ZstdOptions) ZstdEncoder<W> {
        return ZstdEncoder::<W> { inner: Some(inner), opts: opts, buf: Vector::<u8>::new(), finished: false };
    }

    /// Finalize the RFC 8878 frame, flush all compressed bytes to `inner`, and return `inner`.
    pub fn finish(self: ZstdEncoder<W>) Result<W, IoError> {
        let mut s = self;
        let mut w_inner = s.inner.take().unwrap();
        if !s.finished {
            let encoded = compress_with_options(&s.buf, s.opts);
            let mut off: usize = 0;
            while off < encoded.len() {
                let w = switch w_inner.write(encoded.as_slice()[off..encoded.len()]) {
                    Ok(v) => v,
                    Err(e) => {
                        return Err(e);
                    },
                };
                if w == 0 {
                    return Err(IoError::new(IoErrorKind::Other, IoOp::Write));
                }
                off = off.wrapping_add(w);
            }
            s.finished = true;
        }
        return Ok(w_inner);
    }
}

extend<W: Writer> ZstdEncoder<W> as Writer {
    pub fn write(self: &mut Self, data: []u8) Result<usize, IoError> {
        if self.finished {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Write));
        }
        self.buf.extend_from_slice(data);
        return Ok(data.len());
    }
}
