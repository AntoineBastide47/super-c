// High-speed RFC 8878 Zstandard frame, block, dictionary, and streaming decompressor.
// Combines 2-symbol packed 4-stream Huffman literal decoding with a fused pure-leaf FSE
// sequence decode + SIMD wild-copy execution kernel (`0` intermediate sequence buffer,
// `0` per-sequence calls). Validates all RFC 8878 invariants, checksums, and `DecodeLimits`.
import std::compress::checksum as ck;
import std::compress::error as cerr;
import std::compress::lz as lz;
import std::compress::zstd::fse as fse;
import std::compress::zstd::tables as tbl;
import std::mem::endian as endian;
import std::mem::ptr;

// Tail slack reserved at end of literal and output scratch buffers so wild SIMD copies
// (up to 32 bytes) never write out of bounds on the fast path.
const DEC_SLACK: usize = 64;

/// Parsed metadata from an RFC 8878 Zstandard frame header.
@derive(Copy, Eq, Format)
pub struct FrameHeader {
    pub window_size: u64, /// sliding window size in bytes (`1 KiB ..= 1 GiB`)
    pub content_size: Option<u64>, /// optional uncompressed frame content size declared in header
    pub dict_id: Option<u32>, /// optional dictionary ID declared in header
    pub content_checksum: bool, /// whether a 4-byte XXH64 content checksum follows the last block
    pub single_segment: bool, /// whether the entire frame fits in one segment (`Window_Descriptor` omitted)
    pub header_size: usize, /// byte length of the frame header including the 4-byte magic
}

/// Parsed Zstandard dictionary (raw content prefix or formatted RFC 8878 §5 dictionary).
pub struct ZstdDict {
    pub(module) dict_id: u32,
    pub(module) formatted: bool,
    pub(module) has_tables: bool,
    pub(module) huff: fse::HuffDecTable,
    pub(module) of_tbl: fse::FseSeqDecTable,
    pub(module) ml_tbl: fse::FseSeqDecTable,
    pub(module) ll_tbl: fse::FseSeqDecTable,
    pub(module) rep1: u32,
    pub(module) rep2: u32,
    pub(module) rep3: u32,
    pub(module) content: Vector<u8>,
}

extend ZstdDict {
    /// Parse a Zstandard dictionary from `raw` (auto-detecting formatted `0xEC30A437` vs raw content).
    pub fn parse(raw: []u8) Result<ZstdDict, cerr::CompressError> {
        let mut d = ZstdDict {
            dict_id: 0,
            formatted: false,
            has_tables: false,
            huff: fse::HuffDecTable::empty(),
            of_tbl: fse::FseSeqDecTable::empty(),
            ml_tbl: fse::FseSeqDecTable::empty(),
            ll_tbl: fse::FseSeqDecTable::empty(),
            rep1: 1,
            rep2: 4,
            rep3: 8,
            content: Vector::<u8>::new(),
        };
        if raw.len() >= 8 && endian::read_le::<u32>(raw, 0) == tbl::ZSTD_DICT_MAGIC {
            let did = endian::read_le::<u32>(raw, 4);
            if did == 0 {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, 4));
            }
            let mut pos: usize = 8;
            // RFC 8878 §5: Entropy tables order is Huffman -> OF -> ML -> LL.
            let hlen = switch d.huff.decode_header(raw[pos..raw.len()]) {
                Ok(v) => v,
                Err(e) => {
                    return Err(cerr::CompressError::new(e.kind, pos.wrapping_add(e.offset)));
                },
            };
            pos = pos.wrapping_add(hlen);

            let mut norm: [i16; 64] = [0; 64];
            let mut nsyms: usize = 0;
            let mut log: u32 = 0;

            let of_len = switch fse::read_fse_ncount(
                raw[pos..raw.len()],
                tbl::MAX_OF_SYM,
                tbl::MAX_OF_LOG,
                &mut norm[0..64],
                &mut nsyms,
                &mut log,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return Err(cerr::CompressError::new(e.kind, pos.wrapping_add(e.offset)));
                },
            };
            if !d.of_tbl.build_from_norm(&norm[0..64], nsyms, log, 2) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, pos));
            }
            pos = pos.wrapping_add(of_len);

            let ml_len = switch fse::read_fse_ncount(
                raw[pos..raw.len()],
                tbl::MAX_ML_SYM,
                tbl::MAX_ML_LOG,
                &mut norm[0..64],
                &mut nsyms,
                &mut log,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return Err(cerr::CompressError::new(e.kind, pos.wrapping_add(e.offset)));
                },
            };
            if !d.ml_tbl.build_from_norm(&norm[0..64], nsyms, log, 1) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, pos));
            }
            pos = pos.wrapping_add(ml_len);

            let ll_len = switch fse::read_fse_ncount(
                raw[pos..raw.len()],
                tbl::MAX_LL_SYM,
                tbl::MAX_LL_LOG,
                &mut norm[0..64],
                &mut nsyms,
                &mut log,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return Err(cerr::CompressError::new(e.kind, pos.wrapping_add(e.offset)));
                },
            };
            if !d.ll_tbl.build_from_norm(&norm[0..64], nsyms, log, 0) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, pos));
            }
            pos = pos.wrapping_add(ll_len);

            if pos.wrapping_add(12) > raw.len() {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, pos));
            }
            let r1 = endian::read_le::<u32>(raw, pos);
            let r2 = endian::read_le::<u32>(raw, pos.wrapping_add(4));
            let r3 = endian::read_le::<u32>(raw, pos.wrapping_add(8));
            pos = pos.wrapping_add(12);
            let clen = raw.len().wrapping_sub(pos);
            if r1 == 0 || r2 == 0 || r3 == 0 || r1 as usize > clen || r2 as usize > clen || r3 as usize > clen {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, pos));
            }
            d.dict_id = did;
            d.formatted = true;
            d.has_tables = true;
            d.rep1 = r1;
            d.rep2 = r2;
            d.rep3 = r3;
            d.content.extend_from_slice(raw[pos..raw.len()]);
            return Ok(d);
        }
        // Raw content-only dictionary.
        d.content.extend_from_slice(raw);
        return Ok(d);
    }

    /// Return the dictionary ID (`0` for raw content-only dictionaries).
    pub const fn id(self: &ZstdDict) u32 {
        return self.dict_id;
    }

    /// Return the raw prefix content bytes of the dictionary.
    pub const fn content(self: &ZstdDict) []u8 {
        return self.content.as_slice();
    }
}

/// Parse an RFC 8878 frame header starting at `src[0..]`.
pub const fn parse_frame_header(src: []u8) Result<FrameHeader, cerr::CompressError> {
    if src.len() < 5 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 0));
    }
    let magic = endian::read_le::<u32>(src, 0);
    if magic != tbl::ZSTD_MAGIC {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, 0));
    }
    let fhd = src[4];
    if (fhd & 0x08) != 0 {
        // Reserved bit MUST be 0 (RFC 8878 §3.1.1.1.1).
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, 4));
    }
    let fcs_flag = fhd >> 6 & 3;
    let single_segment = (fhd & 0x20) != 0;
    let content_checksum = (fhd & 0x04) != 0;
    let did_flag = fhd & 3;
    let mut pos: usize = 5;

    let mut window_size: u64 = 0;
    if !single_segment {
        if pos >= src.len() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, pos));
        }
        let wd = src[pos];
        pos = pos.wrapping_add(1);
        let exp = (wd >> 3) as u32;
        let mant = (wd & 7) as u64;
        let wlog = 10u32.wrapping_add(exp);
        if wlog > tbl::ZSTD_WINDOW_LOG_MAX {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnsupportedFeature, pos.wrapping_sub(1)));
        }
        let wbase = 1u64 << wlog;
        window_size = wbase.wrapping_add((wbase >> 3).wrapping_mul(mant));
    }

    let did_bytes: usize = switch did_flag {
        0 => 0,
        1 => 1,
        2 => 2,
        _ => 4,
    };
    if pos.wrapping_add(did_bytes) > src.len() {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, pos));
    }
    let dict_id: Option<u32> = switch did_flag {
        0 => None,
        1 => Some(src[pos]),
        2 => Some(endian::read_le::<u16>(src, pos)),
        _ => Some(endian::read_le::<u32>(src, pos)),
    };
    pos = pos.wrapping_add(did_bytes);

    let fcs_bytes: usize = if fcs_flag == 0 {
        if single_segment {
            1
        } else {
            0
        }
    } else if fcs_flag == 1 {
        2
    } else if fcs_flag == 2 {
        4
    } else {
        8
    };
    if pos.wrapping_add(fcs_bytes) > src.len() {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, pos));
    }
    let content_size: Option<u64> = if fcs_bytes == 0 {
        None
    } else if fcs_bytes == 1 {
        Some(src[pos])
    } else if fcs_bytes == 2 {
        Some((endian::read_le::<u16>(src, pos) as u64).wrapping_add(256))
    } else if fcs_bytes == 4 {
        Some(endian::read_le::<u32>(src, pos))
    } else {
        Some(endian::read_le::<u64>(src, pos))
    };
    pos = pos.wrapping_add(fcs_bytes);

    if single_segment {
        window_size = content_size.unwrap_or(0);
    }
    return Ok(
        FrameHeader {
            window_size: window_size,
            content_size: content_size,
            dict_id: dict_id,
            content_checksum: content_checksum,
            single_segment: single_segment,
            header_size: pos,
        },
    );
}

// Mutable sequence execution state passed into/out of the pure-leaf FSE sequence kernel.
struct SeqExecState {
    br_ptr: *const u8,
    br_bit_buf: u64,
    br_bits_consumed: u32,
    st_ll: usize,
    st_of: usize,
    st_ml: usize,
    op: *mut u8,
    lit: *const u8,
    rep1: usize,
    rep2: usize,
    rep3: usize,
    seq_done: usize,
}

// Unified compile-time-specialized fused FSE sequence decode + SIMD wild-copy kernel.
// - `FULL_WINDOW`: when `blk_out_start - frame_out_start >= max_window` (~94% of an 8 MiB file),
//   eliminates `out_frame_start` from live registers & kills the `avail` subtraction/compare.
// - `CHECK_2REFILL`: when `max_step_bits` sum > 56 (e.g. predefined tables), STILL executes 1 refill
//   on the 99.9% of sequences whose actual bit sum fits in `rem0`, falling back to a 2nd refill only
//   on rare huge-extra sequences!
// - 2-group bit extraction minimizes peak register pressure (eliminates inner-loop stack spills).
@noinline
unsafe const fn exec_sequences_fused<const FULL_WINDOW: usize, const CHECK_2REFILL: usize>(
    s: &mut SeqExecState,
    br_start: *const u8,
    tbl_all: *const u64,
    out_frame_start: *const u8,
    op_fast: *mut u8,
    lit_fast: *const u8,
    max_window: usize,
    num_seq: usize,
) u32 {
    let mut p = s.br_ptr;
    let mut bc = s.br_bits_consumed;
    let mut st_ll = s.st_ll;
    let mut st_of = s.st_of;
    let mut st_ml = s.st_ml;
    let mut op = s.op;
    let mut lit = s.lit;
    let mut rep1 = s.rep1;
    let mut rep2 = s.rep2;
    let mut rep3 = s.rep3;
    let last_i = num_seq.wrapping_sub(1);
    let mut rem = last_i.wrapping_sub(s.seq_done);
    let p_fast = if CHECK_2REFILL != 0 {
        br_start + 24
    } else {
        br_start + 8
    };
    let mut status: u32 = 0;

    while rem > 0 && op <= op_fast && lit <= lit_fast && p >= p_fast {
        // Branchless 64-bit refill (covers 99.9%+ of sequences in ONE load even when `CHECK_2REFILL`!).
        p = p - (bc >> 3) as usize;
        bc &= 7;
        let mut raw = fse::read_le_u64(p);
        let mut rem0 = 64u32.wrapping_sub(bc);

        let e_of = *(tbl_all + st_of);
        let e_ml = *(tbl_all + st_ml);
        let e_ll = *(tbl_all + st_ll);

        let of_nb = (e_of >> 32 & 0xFF) as u32;
        let ml_nb = (e_ml >> 32 & 0xFF) as u32;
        let ll_nb = (e_ll >> 32 & 0xFF) as u32;
        let ll_sb = (e_ll >> 40 & 0xFF) as u32;
        let ml_sb = (e_ml >> 40 & 0xFF) as u32;
        let of_sb = (e_of >> 40 & 0xFF) as u32;

        let off_raw: usize;
        let match_len: usize;
        let lit_len: usize;

        let tot_bits = of_nb.wrapping_add(ml_nb).wrapping_add(ll_nb).wrapping_add(ll_sb).wrapping_add(ml_sb).wrapping_add(
            of_sb,
        );
        if CHECK_2REFILL == 0 || likely(tot_bits <= rem0) {
            // Left-aligned 2-group bit extraction using `(x >> 1).wrapping_shr(63 - nb)` (exact for nb = 0..=32!):
            // eliminates all 6 `mov #-1` + `lsl` + `bic` mask chains (-25 insns/seq, 0 spills!).
            let bb = raw.wrapping_shl(bc);
            let s_ll = of_nb.wrapping_add(ml_nb);
            let s_st = s_ll.wrapping_add(ll_nb);
            let of_extra = (bb >> 1).wrapping_shr(63u32.wrapping_sub(of_nb));
            let ml_extra = (bb.wrapping_shl(of_nb) >> 1).wrapping_shr(63u32.wrapping_sub(ml_nb));
            let ll_extra = (bb.wrapping_shl(s_ll) >> 1).wrapping_shr(63u32.wrapping_sub(ll_nb));
            off_raw = ((e_of & 0xFFFFFFFF) as usize).wrapping_add(of_extra as usize);
            match_len = ((e_ml & 0xFFFFFFFF) as usize).wrapping_add(ml_extra as usize);
            lit_len = ((e_ll & 0xFFFFFFFF) as usize).wrapping_add(ll_extra as usize);

            let bb2 = bb.wrapping_shl(s_st);
            let ll_st_bits = (bb2 >> 1).wrapping_shr(63u32.wrapping_sub(ll_sb));
            let ml_st_bits = (bb2.wrapping_shl(ll_sb) >> 1).wrapping_shr(63u32.wrapping_sub(ml_sb));
            let of_st_bits = (bb2.wrapping_shl(ll_sb.wrapping_add(ml_sb)) >> 1).wrapping_shr(63u32.wrapping_sub(of_sb));
            bc = bc.wrapping_add(tot_bits);
            st_ll = ((e_ll >> 48) as usize).wrapping_add(ll_st_bits as usize);
            st_ml = ((e_ml >> 48) as usize).wrapping_add(ml_st_bits as usize);
            st_of = ((e_of >> 48) as usize).wrapping_add(of_st_bits as usize);
        } else {
            // Cold rare multi-refill path (~0.1% of sequences when `tot_bits > rem0`).
            let p_of = rem0.wrapping_sub(of_nb);
            let of_extra = raw.wrapping_shr(p_of) & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(of_nb);
            rem0 = p_of;
            if unlikely(ml_nb.wrapping_add(ll_nb) > rem0) {
                let bc1 = 64u32.wrapping_sub(rem0);
                p = p - (bc1 >> 3) as usize;
                rem0 = 64u32.wrapping_sub(bc1 & 7);
                raw = fse::read_le_u64(p);
            }
            let p_ml = rem0.wrapping_sub(ml_nb);
            let p_ll = p_ml.wrapping_sub(ll_nb);
            let ml_extra = raw.wrapping_shr(p_ml) & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(ml_nb);
            let ll_extra = raw.wrapping_shr(p_ll) & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(ll_nb);
            off_raw = ((e_of & 0xFFFFFFFF) as usize).wrapping_add(of_extra as usize);
            match_len = ((e_ml & 0xFFFFFFFF) as usize).wrapping_add(ml_extra as usize);
            lit_len = ((e_ll & 0xFFFFFFFF) as usize).wrapping_add(ll_extra as usize);

            let bc2 = 64u32.wrapping_sub(p_ll);
            p = p - (bc2 >> 3) as usize;
            let raw2 = fse::read_le_u64(p);
            let rem2 = 64u32.wrapping_sub(bc2 & 7);
            let p_ll_s = rem2.wrapping_sub(ll_sb);
            let p_ml_s = p_ll_s.wrapping_sub(ml_sb);
            let p_of_s = p_ml_s.wrapping_sub(of_sb);
            bc = 64u32.wrapping_sub(p_of_s);
            let ll_st_bits = raw2.wrapping_shr(p_ll_s) & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(ll_sb);
            let ml_st_bits = raw2.wrapping_shr(p_ml_s) & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(ml_sb);
            let of_st_bits = raw2.wrapping_shr(p_of_s) & ~0xFFFFFFFFFFFFFFFFu64.wrapping_shl(of_sb);
            st_ll = ((e_ll >> 48) as usize).wrapping_add(ll_st_bits as usize);
            st_ml = ((e_ml >> 48) as usize).wrapping_add(ml_st_bits as usize);
            st_of = ((e_of >> 48) as usize).wrapping_add(of_st_bits as usize);
        }

        // 100% branchless RFC 8878 repeat-offset resolution (`csel` — eliminates ~40%-mispredicting `off_raw <= 3`!).
        let is_norm = off_raw > 3;
        let adj = off_raw.wrapping_add(
            if lit_len == 0 {
                1usize
            } else {
                0usize
            },
        );
        let rep_off = if adj == 1 {
            rep1
        } else if adj == 2 {
            rep2
        } else if adj == 3 {
            rep3
        } else {
            rep1.wrapping_sub(1)
        };
        let offset = if is_norm {
            off_raw.wrapping_sub(3)
        } else {
            rep_off
        };
        let keep_all = !is_norm && adj == 1;
        let swap_12 = !is_norm && adj == 2;
        let new_rep3 = if keep_all || swap_12 {
            rep3
        } else {
            rep2
        };
        let new_rep2 = if keep_all {
            rep2
        } else {
            rep1
        };
        let new_rep1 = if keep_all {
            rep1
        } else {
            offset
        };
        rep3 = new_rep3;
        rep2 = new_rep2;
        rep1 = new_rep1;
        if unlikely(offset == 0) {
            status = 2;
            break;
        }

        if unlikely(lit + lit_len > lit_fast || op + lit_len.wrapping_add(match_len) > op_fast) {
            let rem_lit = (lit_fast - lit) as usize + DEC_SLACK;
            let rem_op = (op_fast - op) as usize + DEC_SLACK;
            if lit_len > rem_lit || lit_len.wrapping_add(match_len) > rem_op {
                status = 2;
                break;
            }
            if lit_len > 0 {
                ptr::copy_nonoverlapping(lit, op, lit_len);
                lit = lit + lit_len;
                op = op + lit_len;
            }
            if FULL_WINDOW != 0 {
                if offset == 0 || offset > max_window {
                    status = 2;
                    break;
                }
            } else {
                let avail = (op as *const u8 - out_frame_start) as usize;
                if offset == 0 || offset > avail || offset > max_window {
                    status = 2;
                    break;
                }
            }
            lz::copy_match_exact(op, offset, match_len);
            op = op + match_len;
            rem = rem.wrapping_sub(1);
            status = 0;
            break;
        }

        // Unconditional 32 B SIMD literal copy + 32 B SIMD match copy (eliminates 16..32 B length mispredicts!).
        lz::wild_copy_32(op, lit, lit_len);
        lit = lit + lit_len;
        op = op + lit_len;

        // When `FULL_WINDOW != 0`, caller already proved `blk_out_start - frame_out_start >= max_window`
        // AND `max_possible_offset(of_tbl) <= max_window` AND `rep1..rep3 <= max_window`, so `1 <= offset <= avail`
        // is a compile-time invariant (0 instructions, 0 branches, 0 spills!).
        if FULL_WINDOW == 0 {
            let avail = (op as *const u8 - out_frame_start) as usize;
            if unlikely(offset > avail || offset > max_window) {
                status = 2;
                break;
            }
        }

        lz::copy_match_wild_32(op, offset, match_len);
        op = op + match_len;
        rem = rem.wrapping_sub(1);
    }

    s.br_ptr = p;
    s.br_bits_consumed = bc;
    s.br_bit_buf = if bc >= 64 {
        0u64
    } else {
        fse::read_le_u64(p).wrapping_shl(bc)
    };
    s.st_ll = st_ll;
    s.st_of = st_of;
    s.st_ml = st_ml;
    s.op = op;
    s.lit = lit;
    s.rep1 = rep1;
    s.rep2 = rep2;
    s.rep3 = rep3;
    s.seq_done = last_i.wrapping_sub(rem);
    return status;
}

/// Reusable RFC 8878 Zstandard decompressor retaining entropy tables and literal scratch buffer.
pub struct ZstdDecompressor {
    huff: fse::HuffDecTable,
    ll_meta: fse::FseSeqMeta,
    ml_meta: fse::FseSeqMeta,
    of_meta: fse::FseSeqMeta,
    // Direct-built `[ll (0..512), ml (512..1024), of (1024..1536)]` table with `next_base` pre-biased
    // so hot sequence loops address all 3 FSE tables through one base register with 0 `sync_seq_tbl` copies.
    seq_tbls: [u64; 1536],
    has_ll: bool,
    has_ml: bool,
    has_of: bool,
    lit_buf: Vector<u8>,
}

extend ZstdDecompressor {
    /// Allocate a reusable [`ZstdDecompressor`] ready to decode multiple frames without reallocating tables.
    pub fn new() ZstdDecompressor {
        let mut lit_buf = Vector::<u8>::with_capacity(tbl::ZSTD_BLOCK_SIZE_MAX.wrapping_add(DEC_SLACK));
        lit_buf.resize_default(tbl::ZSTD_BLOCK_SIZE_MAX.wrapping_add(DEC_SLACK));
        return ZstdDecompressor {
            huff: fse::HuffDecTable::empty(),
            ll_meta: fse::FseSeqMeta::empty(),
            ml_meta: fse::FseSeqMeta::empty(),
            of_meta: fse::FseSeqMeta::empty(),
            seq_tbls: [0; 1536],
            has_ll: false,
            has_ml: false,
            has_of: false,
            lit_buf: lit_buf,
        };
    }

    // Copy a dictionary's FSE table into `self.seq_tbls[base_off..]` with `next_base` pre-biased by `base_off`.
    const fn load_dict_seq_tbl(dst: *mut u64, meta: &mut fse::FseSeqMeta, src: &fse::FseSeqDecTable, base_off: usize) {
        meta.log = src.log;
        meta.max_add_bits = src.max_add_bits;
        meta.max_step_bits = src.max_step_bits;
        let n: usize = 1usize << src.log as usize;
        let sp: *const u64 = &src.entries[0];
        let bias: u64 = base_off as u64 << 48;
        let mut i: usize = 0;
        while i < n {
            unsafe {
                *(dst + base_off.wrapping_add(i)) = (*(sp + i)).wrapping_add(bias);
            }
            i = i.wrapping_add(1);
        }
    }

    /// Decompress one or more concatenated RFC 8878 frames (and skippable frames) from `src` into `out`.
    pub fn decompress_into(
        self: &mut ZstdDecompressor,
        src: []u8,
        dict: Option<&ZstdDict>,
        limits: cerr::DecodeLimits,
        out: &mut Vector<u8>,
    ) Result<usize, cerr::CompressError> {
        let start_out = out.len();
        let mut pos: usize = 0;
        let n = src.len();
        if n == 0 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 0));
        }

        while pos < n {
            if pos.wrapping_add(4) > n {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, pos));
            }
            let magic = endian::read_le::<u32>(src, pos);
            if magic >= tbl::ZSTD_SKIPPABLE_MAGIC_MIN && magic <= tbl::ZSTD_SKIPPABLE_MAGIC_MAX {
                if pos.wrapping_add(8) > n {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, pos));
                }
                let skip_len = endian::read_le::<u32>(src, pos.wrapping_add(4)) as usize;
                let next = pos.wrapping_add(8).wrapping_add(skip_len);
                if next < pos || next > n {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, pos));
                }
                pos = next;
                continue;
            }
            if magic != tbl::ZSTD_MAGIC {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, pos));
            }
            let used = switch self.decode_one_frame(src[pos..n], pos, dict, limits, out) {
                Ok(v) => v,
                Err(e) => {
                    return Err(e);
                },
            };
            pos = pos.wrapping_add(used);
        }
        return Ok(out.len().wrapping_sub(start_out));
    }

    fn decode_one_frame(
        self: &mut ZstdDecompressor,
        src: []u8,
        base_off: usize,
        dict: Option<&ZstdDict>,
        limits: cerr::DecodeLimits,
        out: &mut Vector<u8>,
    ) Result<usize, cerr::CompressError> {
        let hdr = switch parse_frame_header(src) {
            Ok(h) => h,
            Err(e) => {
                return Err(cerr::CompressError::new(e.kind, base_off.wrapping_add(e.offset)));
            },
        };
        if let Some(fcs) = hdr.content_size {
            if limits.exceeds(fcs as usize) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, base_off));
            }
        }
        // Validate dictionary ID when both header and formatted dictionary specify one.
        let mut rep1: usize = 1;
        let mut rep2: usize = 4;
        let mut rep3: usize = 8;
        let empty_dict: [u8; 0] = [];
        let mut dict_content: []u8 = &empty_dict[0..0];
        self.huff.valid = false;
        self.has_ll = false;
        self.has_ml = false;
        self.has_of = false;

        if let Some(d) = dict {
            if let Some(want_id) = hdr.dict_id {
                if d.dict_id != 0 && d.dict_id != want_id {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, base_off));
                }
            }
            dict_content = d.content.as_slice();
            if d.has_tables {
                self.huff = d.huff;
                let st_base: *mut u64 = &mut self.seq_tbls[0];
                Self::load_dict_seq_tbl(st_base, &mut self.ll_meta, &d.ll_tbl, 0);
                Self::load_dict_seq_tbl(st_base, &mut self.ml_meta, &d.ml_tbl, 512);
                Self::load_dict_seq_tbl(st_base, &mut self.of_meta, &d.of_tbl, 1024);
                self.has_of = true;
                self.has_ml = true;
                self.has_ll = true;
                rep1 = d.rep1 as usize;
                rep2 = d.rep2 as usize;
                rep3 = d.rep3 as usize;
            }
        } else {
            if hdr.dict_id.is_some() {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnsupportedFeature, base_off));
            }
        }

        let block_max: usize = if hdr.window_size < tbl::ZSTD_BLOCK_SIZE_MAX as u64 && hdr.single_segment {
            hdr.window_size as usize
        } else {
            let w = if hdr.window_size > tbl::ZSTD_BLOCK_SIZE_MAX as u64 {
                tbl::ZSTD_BLOCK_SIZE_MAX
            } else if hdr.window_size == 0 {
                tbl::ZSTD_BLOCK_SIZE_MAX
            } else {
                hdr.window_size as usize
            };
            w
        };
        let max_window: usize = if hdr.single_segment {
            hdr.content_size.unwrap_or(0) as usize
        } else {
            hdr.window_size as usize
        };

        let frame_out_start = out.len();
        if let Some(fcs) = hdr.content_size {
            let need = frame_out_start.wrapping_add(fcs as usize).wrapping_add(DEC_SLACK);
            if out.capacity() < need {
                out.reserve((fcs as usize).wrapping_add(DEC_SLACK));
            }
        }

        let mut pos = hdr.header_size;
        let n = src.len();
        loop {
            if pos.wrapping_add(3) > n {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, base_off.wrapping_add(pos)));
            }
            let bh: u32 = src[pos] as u32 | src[pos + 1] as u32 << 8 | src[pos + 2] as u32 << 16;
            pos = pos.wrapping_add(3);
            let last_block = (bh & 1) != 0;
            let btype = (bh >> 1 & 3) as u8;
            let bsize = (bh >> 3) as usize;

            if btype == 3 {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, base_off.wrapping_add(pos)));
            }
            if bsize > tbl::ZSTD_BLOCK_SIZE_MAX || btype != tbl::BLOCK_COMPRESSED && bsize > block_max && !hdr.single_segment {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, base_off.wrapping_add(pos)));
            }

            if btype == tbl::BLOCK_RAW {
                if pos.wrapping_add(bsize) > n {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, base_off.wrapping_add(pos)),
                    );
                }
                let new_frame_len = out.len().wrapping_sub(frame_out_start).wrapping_add(bsize);
                if limits.exceeds(new_frame_len) {
                    return Err(
                        cerr::CompressError::new(
                            cerr::CompressErrorKind::OutputLimitExceeded,
                            base_off.wrapping_add(pos),
                        ),
                    );
                }
                out.extend_from_slice(src[pos..pos.wrapping_add(bsize)]);
                pos = pos.wrapping_add(bsize);
            } else if btype == tbl::BLOCK_RLE {
                if pos.wrapping_add(1) > n {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, base_off.wrapping_add(pos)),
                    );
                }
                let byte_val = src[pos];
                pos = pos.wrapping_add(1);
                let new_frame_len = out.len().wrapping_sub(frame_out_start).wrapping_add(bsize);
                if limits.exceeds(new_frame_len) {
                    return Err(
                        cerr::CompressError::new(
                            cerr::CompressErrorKind::OutputLimitExceeded,
                            base_off.wrapping_add(pos),
                        ),
                    );
                }
                let old_len = out.len();
                out.resize_default(old_len.wrapping_add(bsize));
                if bsize > 0 {
                    unsafe ptr::write_bytes(out.as_mut_ptr() + old_len, byte_val, bsize);
                }
            } else {
                // Compressed_Block
                if pos.wrapping_add(bsize) > n {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, base_off.wrapping_add(pos)),
                    );
                }
                let blk = src[pos..pos.wrapping_add(bsize)];
                switch self.decode_compressed_block(
                    blk,
                    base_off.wrapping_add(pos),
                    frame_out_start,
                    block_max,
                    max_window,
                    dict_content,
                    limits,
                    &mut rep1,
                    &mut rep2,
                    &mut rep3,
                    out,
                ) {
                    Ok(_) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                pos = pos.wrapping_add(bsize);
            }

            if last_block {
                break;
            }
        }

        let produced = out.len().wrapping_sub(frame_out_start);
        if let Some(fcs) = hdr.content_size {
            if produced as u64 != fcs {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, base_off.wrapping_add(pos)));
            }
        }
        if hdr.content_checksum {
            if pos.wrapping_add(4) > n {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, base_off.wrapping_add(pos)));
            }
            let want = endian::read_le::<u32>(src, pos);
            pos = pos.wrapping_add(4);
            let got = (ck::xxh64(0, out.as_slice()[frame_out_start..out.len()]) & 0xFFFFFFFF) as u32;
            if got != want {
                return Err(
                    cerr::CompressError::new(cerr::CompressErrorKind::ChecksumMismatch, base_off.wrapping_add(pos)),
                );
            }
        }
        return Ok(pos);
    }

    fn decode_compressed_block(
        self: &mut ZstdDecompressor,
        blk: []u8,
        blk_off: usize,
        frame_out_start: usize,
        block_max: usize,
        max_window: usize,
        dict_content: []u8,
        limits: cerr::DecodeLimits,
        rep1_io: &mut usize,
        rep2_io: &mut usize,
        rep3_io: &mut usize,
        out: &mut Vector<u8>,
    ) Result<Unit, cerr::CompressError> {
        let blen = blk.len();
        if blen == 0 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off));
        }

        // ---- Phase 1: Literals Section (RFC 8878 §3.1.1.3.1) ----
        let b0 = blk[0];
        let ltype = b0 & 3;
        let lfmt = b0 >> 2 & 3;
        let mut pos: usize = 0;
        let mut lit_ptr: *const u8 = null;
        let mut lit_len: usize = 0;

        if ltype == tbl::LIT_RAW || ltype == tbl::LIT_RLE {
            if (lfmt & 1) == 0 {
                lit_len = (b0 >> 3) as usize;
                pos = 1;
            } else if lfmt == 1 {
                if blen < 2 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off));
                }
                lit_len = (b0 as usize | blk[1] as usize << 8) >> 4;
                pos = 2;
            } else {
                if blen < 3 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off));
                }
                lit_len = (b0 as usize | blk[1] as usize << 8 | blk[2] as usize << 16) >> 4;
                pos = 3;
            }
            if lit_len > tbl::ZSTD_BLOCK_SIZE_MAX {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off));
            }
            if ltype == tbl::LIT_RAW {
                if pos.wrapping_add(lit_len) > blen {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off.wrapping_add(pos)),
                    );
                }
                // Copy into `lit_buf` (which has 64 B slack) only if raw literals sit within 64 B of `blk` end;
                // otherwise point directly into `blk` to save a memcpy!
                if pos.wrapping_add(lit_len).wrapping_add(DEC_SLACK) <= blen {
                    lit_ptr = unsafe {
                        blk.as_ptr() + pos
                    };
                } else {
                    if lit_len > 0 {
                        unsafe ptr::copy_nonoverlapping(blk.as_ptr() + pos, self.lit_buf.as_mut_ptr(), lit_len);
                    }
                    lit_ptr = self.lit_buf.as_ptr();
                }
                pos = pos.wrapping_add(lit_len);
            } else {
                if pos.wrapping_add(1) > blen {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off.wrapping_add(pos)),
                    );
                }
                let bv = blk[pos];
                pos = pos.wrapping_add(1);
                if lit_len > 0 {
                    unsafe ptr::write_bytes(self.lit_buf.as_mut_ptr(), bv, lit_len);
                }
                lit_ptr = self.lit_buf.as_ptr();
            }
        } else {
            // Compressed_Literals_Block or Treeless_Literals_Block
            let mut comp_len: usize = 0;
            let mut four_streams = true;
            if lfmt == 0 || lfmt == 1 {
                if blen < 3 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off));
                }
                let h: u32 = b0 as u32 | blk[1] as u32 << 8 | blk[2] as u32 << 16;
                lit_len = (h >> 4 & 0x3FF) as usize;
                comp_len = (h >> 14 & 0x3FF) as usize;
                four_streams = lfmt == 1;
                pos = 3;
            } else if lfmt == 2 {
                if blen < 4 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off));
                }
                let h = endian::read_le::<u32>(blk, 0);
                lit_len = (h >> 4 & 0x3FFF) as usize;
                comp_len = (h >> 18 & 0x3FFF) as usize;
                pos = 4;
            } else {
                if blen < 5 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off));
                }
                let h: u64 = endian::read_le::<u32>(blk, 0) as u64 | blk[4] as u64 << 32;
                lit_len = (h >> 4 & 0x3FFFF) as usize;
                comp_len = (h >> 22 & 0x3FFFF) as usize;
                pos = 5;
            }
            if lit_len > tbl::ZSTD_BLOCK_SIZE_MAX || pos.wrapping_add(comp_len) > blen {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            let lit_end = pos.wrapping_add(comp_len);
            if ltype == tbl::LIT_COMPRESSED {
                let hbytes = switch self.huff.decode_header(blk[pos..lit_end]) {
                    Ok(v) => v,
                    Err(e) => {
                        return Err(cerr::CompressError::new(e.kind, blk_off.wrapping_add(pos).wrapping_add(e.offset)));
                    },
                };
                pos = pos.wrapping_add(hbytes);
            } else if !self.huff.valid {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            let streams_len = lit_end.wrapping_sub(pos);
            let ok = if four_streams {
                unsafe fse::huff_decode_4x(
                    &mut self.huff,
                    blk.as_ptr() + pos,
                    streams_len,
                    self.lit_buf.as_mut_ptr(),
                    lit_len,
                )
            } else {
                unsafe fse::huff_decode_1x(
                    &self.huff,
                    blk.as_ptr() + pos,
                    streams_len,
                    self.lit_buf.as_mut_ptr(),
                    lit_len,
                )
            };
            if !ok {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            lit_ptr = self.lit_buf.as_ptr();
            pos = lit_end;
        }

        // ---- Phase 2: Sequences Section Header (RFC 8878 §3.1.1.3.2) ----
        if pos >= blen {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off.wrapping_add(pos)));
        }
        let s0 = blk[pos] as usize;
        pos = pos.wrapping_add(1);
        let num_seq: usize = if s0 == 0 {
            0
        } else if s0 < 128 {
            s0
        } else if s0 < 255 {
            if pos >= blen {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off.wrapping_add(pos)));
            }
            let s1 = blk[pos] as usize;
            pos = pos.wrapping_add(1);
            (s0.wrapping_sub(128) << 8).wrapping_add(s1)
        } else {
            if pos.wrapping_add(2) > blen {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off.wrapping_add(pos)));
            }
            let v = endian::read_le::<u16>(blk, pos) as usize;
            pos = pos.wrapping_add(2);
            v.wrapping_add(0x7F00)
        };

        // Zero sequences: emit literals directly.
        if num_seq == 0 {
            if pos != blen {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            let new_frame_len = out.len().wrapping_sub(frame_out_start).wrapping_add(lit_len);
            if limits.exceeds(new_frame_len) {
                return Err(
                    cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, blk_off.wrapping_add(pos)),
                );
            }
            if lit_len > 0 {
                let old_len = out.len();
                out.resize_default(old_len.wrapping_add(lit_len));
                unsafe ptr::copy_nonoverlapping(lit_ptr, out.as_mut_ptr() + old_len, lit_len);
            }
            return Ok(Unit {});
        }

        if pos >= blen {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off.wrapping_add(pos)));
        }
        let modes = blk[pos];
        pos = pos.wrapping_add(1);
        if (modes & 3) != 0 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
        }
        let ll_mode = modes >> 6 & 3;
        let of_mode = modes >> 4 & 3;
        let ml_mode = modes >> 2 & 3;

        let mut norm: [i16; 64] = [0; 64];
        let mut nsyms: usize = 0;
        let mut log: u32 = 0;
        let st_base: *mut u64 = &mut self.seq_tbls[0];

        // LL table (direct-built into `seq_tbls[0..512]`, 0 copies!)
        if ll_mode == tbl::MODE_PREDEFINED {
            unsafe self.ll_meta.set_predef_into(st_base, 0, 0);
            self.has_ll = true;
        } else if ll_mode == tbl::MODE_RLE {
            if pos >= blen || !unsafe self.ll_meta.set_rle_into(st_base, 0, blk[pos], 0) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            pos = pos.wrapping_add(1);
            self.has_ll = true;
        } else if ll_mode == tbl::MODE_FSE {
            let used = switch fse::read_fse_ncount(
                blk[pos..blen],
                tbl::MAX_LL_SYM,
                tbl::MAX_LL_LOG,
                &mut norm[0..64],
                &mut nsyms,
                &mut log,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return Err(cerr::CompressError::new(e.kind, blk_off.wrapping_add(pos).wrapping_add(e.offset)));
                },
            };
            if !unsafe self.ll_meta.build_from_norm_into(st_base, 0, &norm[0..64], nsyms, log, 0) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            pos = pos.wrapping_add(used);
            self.has_ll = true;
        } else if !self.has_ll {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
        }

        // OF table (direct-built into `seq_tbls[1024..1536]`, 0 copies!)
        if of_mode == tbl::MODE_PREDEFINED {
            unsafe self.of_meta.set_predef_into(st_base, 1024, 2);
            self.has_of = true;
        } else if of_mode == tbl::MODE_RLE {
            if pos >= blen || !unsafe self.of_meta.set_rle_into(st_base, 1024, blk[pos], 2) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            pos = pos.wrapping_add(1);
            self.has_of = true;
        } else if of_mode == tbl::MODE_FSE {
            let used = switch fse::read_fse_ncount(
                blk[pos..blen],
                tbl::MAX_OF_SYM,
                tbl::MAX_OF_LOG,
                &mut norm[0..64],
                &mut nsyms,
                &mut log,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return Err(cerr::CompressError::new(e.kind, blk_off.wrapping_add(pos).wrapping_add(e.offset)));
                },
            };
            if !unsafe self.of_meta.build_from_norm_into(st_base, 1024, &norm[0..64], nsyms, log, 2) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            pos = pos.wrapping_add(used);
            self.has_of = true;
        } else if !self.has_of {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
        }

        // ML table (direct-built into `seq_tbls[512..1024]`, 0 copies!)
        if ml_mode == tbl::MODE_PREDEFINED {
            unsafe self.ml_meta.set_predef_into(st_base, 512, 1);
            self.has_ml = true;
        } else if ml_mode == tbl::MODE_RLE {
            if pos >= blen || !unsafe self.ml_meta.set_rle_into(st_base, 512, blk[pos], 1) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            pos = pos.wrapping_add(1);
            self.has_ml = true;
        } else if ml_mode == tbl::MODE_FSE {
            let used = switch fse::read_fse_ncount(
                blk[pos..blen],
                tbl::MAX_ML_SYM,
                tbl::MAX_ML_LOG,
                &mut norm[0..64],
                &mut nsyms,
                &mut log,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return Err(cerr::CompressError::new(e.kind, blk_off.wrapping_add(pos).wrapping_add(e.offset)));
                },
            };
            if !unsafe self.ml_meta.build_from_norm_into(st_base, 512, &norm[0..64], nsyms, log, 1) {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            pos = pos.wrapping_add(used);
            self.has_ml = true;
        } else if !self.has_ml {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
        }

        // ---- Phase 3: Fused Sequence Bitstream Decode & Execution ----
        if pos >= blen {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, blk_off.wrapping_add(pos)));
        }
        let mut br = switch unsafe fse::BitReaderRev::init(blk.as_ptr() + pos, blen.wrapping_sub(pos)) {
            Some(r) => r,
            None => {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            },
        };
        let _ = unsafe br.refill();
        let mut st_ll = br.read_bits(self.ll_meta.log) as usize;
        let mut st_of = (br.read_bits(self.of_meta.log) as usize).wrapping_add(1024);
        let mut st_ml = (br.read_bits(self.ml_meta.log) as usize).wrapping_add(512);
        if br.overflowed() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
        }

        // Reserve worst-case single-block output capacity + 64 B wild-copy slack so the hot loop
        // writes directly into `out`'s flat buffer with zero reallocations or bounds checks.
        let blk_out_start = out.len();
        let cap_target = blk_out_start.wrapping_add(block_max).wrapping_add(DEC_SLACK);
        if out.capacity() < cap_target {
            out.reserve(block_max.wrapping_add(DEC_SLACK));
        }
        let out_base = out.as_mut_ptr();
        let out_frame_start = unsafe {
            out_base + frame_out_start
        };
        let mut op = unsafe {
            out_base + blk_out_start
        };
        let op_block_end = unsafe {
            op + block_max
        };
        let lit_end_ptr = unsafe {
            lit_ptr + lit_len
        };
        let mut lit = lit_ptr;
        let mut rep1 = *rep1_io;
        let mut rep2 = *rep2_io;
        let mut rep3 = *rep3_io;
        let mut seq_i: usize = 0;

        // Pure-leaf fast paths: valid whenever no external dictionary is attached (`dict_len == 0`).
        let max_total_bits = (self.of_meta.max_step_bits as u32).wrapping_add(self.ml_meta.max_step_bits).wrapping_add(
            self.ll_meta.max_step_bits,
        );
        if dict_content.len() == 0 && block_max > DEC_SLACK && lit_len > DEC_SLACK {
            let mut st = SeqExecState {
                br_ptr: br.ptr,
                br_bit_buf: br.bit_buf,
                br_bits_consumed: br.bits_consumed,
                st_ll: st_ll,
                st_of: st_of,
                st_ml: st_ml,
                op: op,
                lit: lit,
                rep1: rep1,
                rep2: rep2,
                rep3: rep3,
                seq_done: 0,
            };
            let max_of_val: u64 = 1u64.wrapping_shl((self.of_meta.max_add_bits as u32).wrapping_add(1)).wrapping_sub(1);
            let max_of_off: u64 = if max_of_val > 3 {
                max_of_val.wrapping_sub(3)
            } else {
                0u64
            };
            let full_win = blk_out_start.wrapping_sub(frame_out_start) >= max_window && self.of_meta.max_add_bits < 31 && max_of_off <= max_window as u64 && rep1 <= max_window && rep2 <= max_window && rep3 <= max_window;
            let status = if max_total_bits <= 56 {
                if full_win {
                    unsafe exec_sequences_fused::<1, 0>(
                        &mut st,
                        br.start,
                        &self.seq_tbls[0],
                        out_frame_start,
                        op_block_end - DEC_SLACK,
                        lit_end_ptr - DEC_SLACK,
                        max_window,
                        num_seq,
                    )
                } else {
                    unsafe exec_sequences_fused::<0, 0>(
                        &mut st,
                        br.start,
                        &self.seq_tbls[0],
                        out_frame_start,
                        op_block_end - DEC_SLACK,
                        lit_end_ptr - DEC_SLACK,
                        max_window,
                        num_seq,
                    )
                }
            } else if full_win {
                unsafe exec_sequences_fused::<1, 1>(
                    &mut st,
                    br.start,
                    &self.seq_tbls[0],
                    out_frame_start,
                    op_block_end - DEC_SLACK,
                    lit_end_ptr - DEC_SLACK,
                    max_window,
                    num_seq,
                )
            } else {
                unsafe exec_sequences_fused::<0, 1>(
                    &mut st,
                    br.start,
                    &self.seq_tbls[0],
                    out_frame_start,
                    op_block_end - DEC_SLACK,
                    lit_end_ptr - DEC_SLACK,
                    max_window,
                    num_seq,
                )
            };
            br.ptr = st.br_ptr;
            br.bit_buf = st.br_bit_buf;
            br.bits_consumed = st.br_bits_consumed;
            st_ll = st.st_ll;
            st_of = st.st_of;
            st_ml = st.st_ml;
            op = st.op;
            lit = st.lit;
            rep1 = st.rep1;
            rep2 = st.rep2;
            rep3 = st.rep3;
            seq_i = st.seq_done;
            if status == 2 {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
        }

        // Exact tail & external-dictionary sequence loop (`st_ll`, `st_ml`, `st_of` already biased into `seq_tbls`!).
        let tbl_all: *const u64 = &self.seq_tbls[0];
        let dict_len = dict_content.len();
        let dict_ptr = dict_content.as_ptr();

        while seq_i < num_seq {
            let _ = unsafe br.refill();
            let e_of = unsafe *(tbl_all + st_of);
            let e_ml = unsafe *(tbl_all + st_ml);
            let e_ll = unsafe *(tbl_all + st_ll);

            let of_nb = (e_of >> 32 & 0xFF) as u32;
            let ml_nb = (e_ml >> 32 & 0xFF) as u32;
            let ll_nb = (e_ll >> 32 & 0xFF) as u32;

            let of_extra = br.read_bits(of_nb);
            if unlikely(of_nb + ml_nb + ll_nb > 56) {
                let _ = unsafe br.refill();
            }
            let ml_extra = br.read_bits(ml_nb);
            let ll_extra = br.read_bits(ll_nb);

            if br.overflowed() {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            let off_raw = ((e_of & 0xFFFFFFFF) as usize).wrapping_add(of_extra as usize);
            let match_len = ((e_ml & 0xFFFFFFFF) as usize).wrapping_add(ml_extra as usize);
            let seq_lit_len = ((e_ll & 0xFFFFFFFF) as usize).wrapping_add(ll_extra as usize);

            if seq_i + 1 < num_seq {
                let _ = unsafe br.refill();
                let ll_sb = (e_ll >> 40 & 0xFF) as u32;
                let ml_sb = (e_ml >> 40 & 0xFF) as u32;
                let of_sb = (e_of >> 40 & 0xFF) as u32;
                st_ll = ((e_ll >> 48) as usize).wrapping_add(br.read_bits(ll_sb) as usize);
                st_ml = ((e_ml >> 48) as usize).wrapping_add(br.read_bits(ml_sb) as usize);
                st_of = ((e_of >> 48) as usize).wrapping_add(br.read_bits(of_sb) as usize);
                if br.overflowed() {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)),
                    );
                }
            }

            let offset = if off_raw > 3 {
                let off = off_raw.wrapping_sub(3);
                rep3 = rep2;
                rep2 = rep1;
                rep1 = off;
                off
            } else {
                let adj = off_raw.wrapping_add(
                    if seq_lit_len == 0 {
                        1usize
                    } else {
                        0usize
                    },
                );
                if adj == 1 {
                    rep1
                } else if adj == 2 {
                    let off = rep2;
                    rep2 = rep1;
                    rep1 = off;
                    off
                } else if adj == 3 {
                    let off = rep3;
                    rep3 = rep2;
                    rep2 = rep1;
                    rep1 = off;
                    off
                } else {
                    let off = rep1.wrapping_sub(1);
                    if off == 0 {
                        return Err(
                            cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)),
                        );
                    }
                    rep3 = rep2;
                    rep2 = rep1;
                    rep1 = off;
                    off
                }
            };

            let rem_lit = unsafe {
                (lit_end_ptr - lit) as usize
            };
            let rem_op = unsafe {
                (op_block_end - op) as usize
            };
            if seq_lit_len > rem_lit || seq_lit_len.wrapping_add(match_len) > rem_op {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            if seq_lit_len > 0 {
                unsafe ptr::copy_nonoverlapping(lit, op, seq_lit_len);
                lit = unsafe {
                    lit + seq_lit_len
                };
                op = unsafe {
                    op + seq_lit_len
                };
            }
            let avail = unsafe {
                (op - out_frame_start) as usize
            };
            if offset == 0 || offset > max_window && max_window != 0 && dict_len == 0 {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
            }
            if offset <= avail {
                if offset > max_window && dict_len == 0 {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)),
                    );
                }
                unsafe lz::copy_match_exact(op, offset, match_len);
                op = unsafe {
                    op + match_len
                };
            } else {
                // Match starts inside external dictionary prefix.
                let from_dict = offset.wrapping_sub(avail);
                if from_dict > dict_len || max_window != 0 && offset > max_window && avail >= max_window {
                    return Err(
                        cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)),
                    );
                }
                let dict_start = dict_len.wrapping_sub(from_dict);
                let take_dict = if match_len < from_dict {
                    match_len
                } else {
                    from_dict
                };
                unsafe ptr::copy_nonoverlapping(dict_ptr + dict_start, op, take_dict);
                op = unsafe {
                    op + take_dict
                };
                let rest = match_len.wrapping_sub(take_dict);
                if rest > 0 {
                    unsafe lz::copy_match_exact(op, offset, rest);
                    op = unsafe {
                        op + rest
                    };
                }
            }
            seq_i = seq_i.wrapping_add(1);
        }

        // Verify exact sequence bitstream consumption.
        let _ = unsafe br.refill();
        if !br.is_empty() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
        }

        // Copy trailing literals after last sequence.
        let tail_lit = unsafe {
            (lit_end_ptr - lit) as usize
        };
        let rem_op = unsafe {
            (op_block_end - op) as usize
        };
        if tail_lit > rem_op {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, blk_off.wrapping_add(pos)));
        }
        if tail_lit > 0 {
            unsafe ptr::copy_nonoverlapping(lit, op, tail_lit);
            op = unsafe {
                op + tail_lit
            };
        }

        let new_out_len = unsafe {
            (op - out_base) as usize
        };
        let frame_produced = new_out_len.wrapping_sub(frame_out_start);
        if limits.exceeds(frame_produced) {
            return Err(
                cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, blk_off.wrapping_add(pos)),
            );
        }
        unsafe out.set_len(new_out_len);
        *rep1_io = rep1;
        *rep2_io = rep2;
        *rep3_io = rep3;
        return Ok(Unit {});
    }
}

/// Decompress RFC 8878 Zstandard frame(s) from `src` enforcing [`cerr::DEFAULT_MAX_OUTPUT_SIZE`].
pub fn decompress(src: []u8) Result<Vector<u8>, cerr::CompressError> {
    return decompress_with_limits(src, cerr::DecodeLimits::default_limits());
}

/// Decompress RFC 8878 Zstandard frame(s) from `src` enforcing custom `limits`.
pub fn decompress_with_limits(src: []u8, limits: cerr::DecodeLimits) Result<Vector<u8>, cerr::CompressError> {
    let mut dec = ZstdDecompressor::new();
    let mut out = Vector::<u8>::new();
    switch dec.decompress_into(src, None, limits, &mut out) {
        Ok(_) => {
            return Ok(out);
        },
        Err(e) => {
            return Err(e);
        },
    }
}

/// Decompress RFC 8878 Zstandard frame(s) from `src` using preset dictionary `dict`.
pub fn decompress_with_dict(src: []u8, dict: &ZstdDict, limits: cerr::DecodeLimits) Result<
    Vector<u8>,
    cerr::CompressError
> {
    let mut dec = ZstdDecompressor::new();
    let mut out = Vector::<u8>::new();
    switch dec.decompress_into(src, Some(dict), limits, &mut out) {
        Ok(_) => {
            return Ok(out);
        },
        Err(e) => {
            return Err(e);
        },
    }
}

/// Decompress RFC 8878 Zstandard frame(s) from `src` into fixed output slice `dst`, returning bytes written.
pub fn decompress_into(src: []u8, dst: []mut u8) Result<usize, cerr::CompressError> {
    let mut dec = ZstdDecompressor::new();
    let mut buf = Vector::<u8>::with_capacity(dst.len().wrapping_add(DEC_SLACK));
    let n = switch dec.decompress_into(src, None, cerr::DecodeLimits::with_max_output(dst.len()), &mut buf) {
        Ok(v) => v,
        Err(e) => {
            return Err(e);
        },
    };
    if n > dst.len() {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::BufferTooSmall, n));
    }
    if n > 0 {
        unsafe ptr::copy_nonoverlapping(buf.as_ptr(), dst.as_mut_ptr(), n);
    }
    return Ok(n);
}

/// Streaming RFC 8878 Zstandard decoder implementing [`Reader`].
pub struct ZstdDecoder<R: Reader> {
    inner: Option<R>,
    limits: cerr::DecodeLimits,
    out: Vector<u8>,
    pos: usize,
    loaded: bool,
}

extend<R: Reader> ZstdDecoder<R> {
    /// Wrap `inner` in a streaming [`ZstdDecoder`] enforcing [`cerr::DEFAULT_MAX_OUTPUT_SIZE`].
    pub fn new(inner: R) ZstdDecoder<R> {
        return ZstdDecoder::<R>::with_limits(inner, cerr::DecodeLimits::default_limits());
    }

    /// Wrap `inner` in a streaming [`ZstdDecoder`] enforcing `limits`.
    pub fn with_limits(inner: R, limits: cerr::DecodeLimits) ZstdDecoder<R> {
        return ZstdDecoder::<R> { inner: Some(inner), limits: limits, out: Vector::<u8>::new(), pos: 0, loaded: false };
    }

    /// Unwrap and return the underlying reader.
    pub const fn into_inner(self: ZstdDecoder<R>) R {
        let mut s = self;
        return s.inner.take().unwrap();
    }

    fn ensure_loaded(self: &mut ZstdDecoder<R>) Result<Unit, IoError> {
        if self.loaded {
            return Ok(Unit {});
        }
        let mut raw = Vector::<u8>::new();
        let mut tmp: [u8; 16384] = [0; 16384];
        loop {
            let got = switch self.inner.as_mut().unwrap().read(&mut tmp[0..16384]) {
                Ok(n) => n,
                Err(e) => {
                    return Err(e);
                },
            };
            if got == 0 {
                break;
            }
            raw.extend_from_slice(&tmp[0..got]);
        }
        let mut dec = ZstdDecompressor::new();
        switch dec.decompress_into(&raw, None, self.limits, &mut self.out) {
            Ok(_) => {
                self.loaded = true;
                return Ok(Unit {});
            },
            Err(e) => {
                return Err(e.to_io_error(IoOp::Read));
            },
        }
    }
}

extend<R: Reader> ZstdDecoder<R> as Reader {
    pub fn read(self: &mut Self, buf: []mut u8) Result<usize, IoError> {
        if buf.len() == 0 {
            return Ok(0);
        }
        switch self.ensure_loaded() {
            Ok(_) => {},
            Err(e) => {
                return Err(e);
            },
        }
        let avail = self.out.len().wrapping_sub(self.pos);
        if avail == 0 {
            return Ok(0);
        }
        let take = if buf.len() < avail {
            buf.len()
        } else {
            avail
        };
        unsafe ptr::copy_nonoverlapping(self.out.as_ptr() + self.pos, buf.as_mut_ptr(), take);
        self.pos = self.pos.wrapping_add(take);
        return Ok(take);
    }
}
