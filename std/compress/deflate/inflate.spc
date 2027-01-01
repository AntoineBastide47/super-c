// High-speed RFC 1951 DEFLATE decompressor with libdeflate-style packed Huffman tables.
// Uses a 64-bit LSB bit-buffer with branchless single-load refill, a double/triple-literal
// pure-leaf fastloop, and SIMD overlapping match copies (`std::compress::lz::copy_match_wild`).
// Strictly validates all RFC 1951 invariants and enforces `DecodeLimits` with zero steady-state allocs.
import std::compress::deflate::tables as tbl;
import std::compress::error as cerr;
import std::compress::lz as lz;
import std::mem::ptr;
import std::simd as simd;

const FAST_NEED_SLOW: u32 = 0;
const FAST_EOB: u32 = 1;
const FAST_ERR_CORRUPT: u32 = 2;

// Minimum input and output slack required to stay in the branchless fastloop:
// input needs >= 48 B (up to five 7-byte refills + 8-byte unaligned load); output needs >= 336 B
// (up to 6 packed literals + max 258 B match + 48 B wild-copy overshoot + margin).
const FAST_IN_SLACK: usize = 48;
const FAST_OUT_SLACK: usize = 336;

const fn make_overlap_masks() [[u8; 16]; 16] {
    let mut m: [[u8; 16]; 16] = [[0; 16]; 16];
    for off in 1..16usize {
        for j in 0..16usize {
            m[off][j] = (j % off) as u8;
        }
    }
    return m;
}

const fn make_overlap_periods() [u8; 16] {
    let mut p: [u8; 16] = [0; 16];
    for off in 1..16usize {
        let mut step = off;
        while step < 8 {
            step = step.wrapping_add(off);
        }
        p[off] = step as u8;
    }
    return p;
}

const OVERLAP_MASKS: [[u8; 16]; 16] = make_overlap_masks();
const OVERLAP_PERIODS: [u8; 16] = make_overlap_periods();

@always_inline
unsafe const fn read_le_u64(p: *const u8) u64 {
    let v = ptr::read_unaligned::<u64>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
unsafe const fn read_le_u16(p: *const u8) u16 {
    let v = ptr::read_unaligned::<u16>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
unsafe const fn write_le_u32(p: *mut u8, v: u32) {
    let x = if ENDIAN == Endian::Big {
        v.swap_bytes()
    } else {
        v
    };
    ptr::write_unaligned::<u32>(p, x);
}

// Mutable cursor state handed to/from the pure-leaf `inflate_fastloop`.
struct FastState {
    in_ptr: *const u8,
    out_ptr: *mut u8,
    bitbuf: u64,
    bitsleft: u32,
}

// Pure-leaf hot DEFLATE inflate loop kernel with zero function calls inside the loop body.
// Specialized on `USE_LEN_DIST`:
// - `USE_LEN_DIST == true`: single-lookup `HUFFDEC_LEN_DIST` path (`table_bits <= 13`), 6-cycle match chain.
// - `USE_LEN_DIST == false`: zero `HUFFDEC_LEN_DIST` branch (works up to 15-bit root = 0 subtables!).
@always_inline
unsafe const fn inflate_fastloop_core(
    checked: bool,
    use_ld: bool,
    state: &mut FastState,
    in_fast_end: *const u8,
    out_base: *const u8,
    out_fast_end: *mut u8,
    ll_tbl: *const u32,
    ll_mask: u64,
    d_tbl: *const u32,
) u32 {
    let mut in_ptr = state.in_ptr;
    let mut out_ptr = state.out_ptr;
    let mut bitbuf = state.bitbuf;
    let mut bitsleft = state.bitsleft;
    let mut status: u32 = FAST_NEED_SLOW;

    if likely(in_ptr < in_fast_end && out_ptr < out_fast_end) {
        bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
        in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
        bitsleft |= 56;
        let mut entry = *(ll_tbl + (bitbuf & ll_mask) as usize);

        loop {
            let mut saved_l = bitbuf;
            bitbuf >>= entry & 63;
            bitsleft = bitsleft.wrapping_sub(entry);
            if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                // Slot 1 literal (1..3 bytes via LITERAL1/2/3, `<= 14b` consumed -> `>= 42b` remain).
                write_le_u32(out_ptr, entry >> 8 & 0x007FFFFFu32);
                out_ptr = out_ptr + (entry >> 6 & 3) as usize;
                entry = *(ll_tbl + (bitbuf & ll_mask) as usize);
                saved_l = bitbuf;
                bitbuf >>= entry & 63;
                bitsleft = bitsleft.wrapping_sub(entry);

                if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                    // Slot 2 literal (`<= 28b` consumed -> `>= 28b` remain: STILL enough for full
                    // `HUFFDEC_LEN_DIST` `<= 27b` OR `len(<=19b) + d_idx(9b) = 28b` with ZERO refill!).
                    write_le_u32(out_ptr, entry >> 8 & 0x007FFFFFu32);
                    out_ptr = out_ptr + (entry >> 6 & 3) as usize;
                    entry = *(ll_tbl + (bitbuf & ll_mask) as usize);
                    saved_l = bitbuf;
                    bitbuf >>= entry & 63;
                    bitsleft = bitsleft.wrapping_sub(entry);

                    if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                        // Slot 3 literal (`<= 42b` consumed -> `>= 14b >= table_bits` remain).
                        write_le_u32(out_ptr, entry >> 8 & 0x007FFFFFu32);
                        out_ptr = out_ptr + (entry >> 6 & 3) as usize;
                        entry = *(ll_tbl + (bitbuf & ll_mask) as usize);
                        bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                        in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                        bitsleft |= 56;
                        if unlikely(in_ptr >= in_fast_end || out_ptr >= out_fast_end) {
                            break;
                        }
                        continue;
                    }
                }
            }

            if unlikely((entry & tbl::HUFFDEC_EXCEPTIONAL) != 0) {
                if unlikely((entry & tbl::HUFFDEC_SUBTABLE_PTR) == 0) {
                    if unlikely((entry & tbl::HUFFDEC_INVALID) != 0) {
                        status = FAST_ERR_CORRUPT;
                    } else {
                        status = FAST_EOB;
                    }
                    break;
                }
                bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                bitsleft |= 56;
                let sub_bits = entry >> 6 & 0xF;
                let sub_off = (entry >> 16) as usize;
                let sub_mask = (1usize << sub_bits as usize).wrapping_sub(1);
                entry = *(ll_tbl + sub_off.wrapping_add(bitbuf as usize & sub_mask));
                saved_l = bitbuf;
                bitbuf >>= entry & 63;
                bitsleft = bitsleft.wrapping_sub(entry);
                if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                    *out_ptr = (entry >> 8) as u8;
                    out_ptr = out_ptr + 1;
                    entry = *(ll_tbl + (bitbuf & ll_mask) as usize);
                    bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                    in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                    bitsleft |= 56;
                    if unlikely(in_ptr >= in_fast_end || out_ptr >= out_fast_end) {
                        break;
                    }
                    continue;
                }
                if unlikely((entry & tbl::HUFFDEC_EXCEPTIONAL) != 0) {
                    if unlikely((entry & tbl::HUFFDEC_INVALID) != 0) {
                        status = FAST_ERR_CORRUPT;
                    } else {
                        status = FAST_EOB;
                    }
                    break;
                }
            }

            let dist_base_p: *const u16 = &tbl::DIST_BASE[0];
            let length: usize;
            let dist: usize;
            if use_ld && likely((entry & tbl::HUFFDEC_LEN_DIST) != 0) {
                // Single-lookup `HUFFDEC_LEN_DIST`: `saved_l` ALWAYS has `>= 28b >= 27b` even after
                // 2 literals! Only refill before `next_ll` in the `< 1%` case where `bitsleft < 14`.
                if unlikely((bitsleft & 63) < 14) {
                    bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                    in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                    bitsleft |= 56;
                }
                let next_e = *(ll_tbl + (bitbuf & ll_mask) as usize);
                length = (entry >> 16 & 0x1FF) as usize;
                let d_base: u32 = *(dist_base_p + (entry >> 26 & 0x1F) as usize);
                let d_mask = (1u32 << (entry & 31)).wrapping_sub(1);
                let d_cw = entry >> 6 & 0xF;
                dist = d_base.wrapping_add((saved_l as u32 & d_mask) >> d_cw) as usize;
                entry = next_e;
            } else {
                // Even after 2 literals + length (`<= 47b`), `>= 9b == DIST_TABLEBITS` remain for `d_tbl`!
                let mut d_entry: u32 = *(d_tbl + (bitbuf & tbl::DIST_TABLEMASK) as usize);
                if unlikely((bitsleft & 63) < 36) {
                    bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                    in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                    bitsleft |= 56;
                }
                let l_mask = (1u32 << (entry & 31)).wrapping_sub(1);
                let l_cw = entry >> 6 & 0xF;
                length = (entry >> 16).wrapping_add((saved_l as u32 & l_mask) >> l_cw) as usize;

                if unlikely((d_entry & tbl::HUFFDEC_EXCEPTIONAL) != 0) {
                    if unlikely((d_entry & tbl::HUFFDEC_SUBTABLE_PTR) == 0) {
                        status = FAST_ERR_CORRUPT;
                        break;
                    }
                    bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                    in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                    bitsleft |= 56;
                    let sub_bits = (d_entry >> 6 & 0xF) as usize;
                    let sub_off = (d_entry >> 16) as usize;
                    bitbuf >>= d_entry & 63;
                    bitsleft = bitsleft.wrapping_sub(d_entry);
                    let sub_mask = (1usize << sub_bits).wrapping_sub(1);
                    d_entry = *(d_tbl + sub_off.wrapping_add(bitbuf as usize & sub_mask));
                    if unlikely((d_entry & tbl::HUFFDEC_EXCEPTIONAL) != 0) {
                        status = FAST_ERR_CORRUPT;
                        break;
                    }
                }

                let saved_d = bitbuf;
                bitbuf >>= d_entry & 63;
                bitsleft = bitsleft.wrapping_sub(d_entry);
                entry = *(ll_tbl + (bitbuf & ll_mask) as usize);
                let d_mask = (1u32 << (d_entry & 31)).wrapping_sub(1);
                let d_cw = d_entry >> 6 & 0xF;
                dist = (d_entry >> 16).wrapping_add((saved_d as u32 & d_mask) >> d_cw) as usize;
            }

            if checked {
                let cur_out_len = (out_ptr as usize).wrapping_sub(out_base as usize);
                if unlikely(dist > cur_out_len) {
                    status = FAST_ERR_CORRUPT;
                    break;
                }
            }

            // Bottom refill runs in parallel with match copy (`next_entry` already issued above!).
            bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
            in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
            bitsleft |= 56;

            let next_out = out_ptr + length;
            if likely(dist >= 16) {
                let mut src = out_ptr - dist;
                let v0 = simd::load_unaligned::<u8, 16>(src);
                simd::store_unaligned::<u8, 16>(out_ptr, v0);
                let v1 = simd::load_unaligned::<u8, 16>(src + 16);
                simd::store_unaligned::<u8, 16>(out_ptr + 16, v1);
                let v2 = simd::load_unaligned::<u8, 16>(src + 32);
                simd::store_unaligned::<u8, 16>(out_ptr + 32, v2);
                if unlikely(length > 48) {
                    let mut cur = out_ptr + 48;
                    src = src + 48;
                    while cur < next_out {
                        let va = simd::load_unaligned::<u8, 16>(src);
                        simd::store_unaligned::<u8, 16>(cur, va);
                        cur = cur + 16;
                        src = src + 16;
                    }
                }
            } else {
                let pat = simd::load_unaligned::<u8, 16>(out_ptr - dist);
                let mask = Simd::<u8, 16>::from_array(OVERLAP_MASKS[dist]);
                let tiled = simd::swizzle_or_zero(pat, mask);
                let period: usize = OVERLAP_PERIODS[dist] as usize;
                simd::store_unaligned::<u8, 16>(out_ptr, tiled);
                let mut cur = out_ptr + period;
                simd::store_unaligned::<u8, 16>(cur, tiled);
                if unlikely(length > 24) {
                    cur = cur + period;
                    while cur < next_out {
                        simd::store_unaligned::<u8, 16>(cur, tiled);
                        cur = cur + period;
                    }
                }
            }
            out_ptr = next_out;
            if unlikely(in_ptr >= in_fast_end || out_ptr >= out_fast_end) {
                break;
            }
        }
    }

    bitsleft &= 63;
    bitbuf &= (1u64 << bitsleft).wrapping_sub(1);
    state.in_ptr = in_ptr;
    state.out_ptr = out_ptr;
    state.bitbuf = bitbuf;
    state.bitsleft = bitsleft;
    return status;
}

@noinline
unsafe const fn inflate_fastloop_checked(
    state: &mut FastState,
    in_fast_end: *const u8,
    out_base: *const u8,
    out_fast_end: *mut u8,
    ll_tbl: *const u32,
    ll_mask: u64,
    d_tbl: *const u32,
) u32 {
    return inflate_fastloop_core(true, false, state, in_fast_end, out_base, out_fast_end, ll_tbl, ll_mask, d_tbl);
}

@noinline
unsafe const fn inflate_fastloop(
    state: &mut FastState,
    in_fast_end: *const u8,
    out_base: *const u8,
    out_fast_end: *mut u8,
    ll_tbl: *const u32,
    ll_mask: u64,
    d_tbl: *const u32,
) u32 {
    return inflate_fastloop_core(false, false, state, in_fast_end, out_base, out_fast_end, ll_tbl, ll_mask, d_tbl);
}

@noinline
unsafe const fn inflate_fastloop_ld_checked(
    state: &mut FastState,
    in_fast_end: *const u8,
    out_base: *const u8,
    out_fast_end: *mut u8,
    ll_tbl: *const u32,
    ll_mask: u64,
    d_tbl: *const u32,
) u32 {
    return inflate_fastloop_core(true, true, state, in_fast_end, out_base, out_fast_end, ll_tbl, ll_mask, d_tbl);
}

@noinline
unsafe const fn inflate_fastloop_ld(
    state: &mut FastState,
    in_fast_end: *const u8,
    out_base: *const u8,
    out_fast_end: *mut u8,
    ll_tbl: *const u32,
    ll_mask: u64,
    d_tbl: *const u32,
) u32 {
    return inflate_fastloop_core(false, true, state, in_fast_end, out_base, out_fast_end, ll_tbl, ll_mask, d_tbl);
}

// Fast specialized builder for the tiny 19-symbol, 7-bit precode table using bottom-up SIMD doubling.
const fn build_precode_table(lens: []u8, table: []mut u32) bool {
    let mut count: [u32; 8] = [0; 8];
    for i in 0..tbl::NUM_PRECODE_SYMS {
        let l = lens[i] as usize;
        if l > tbl::MAX_PRECODE_LEN {
            return false;
        }
        count[l] = count[l].wrapping_add(1);
    }
    let mut max_len: usize = tbl::MAX_PRECODE_LEN;
    while max_len > 0 && count[max_len] == 0 {
        max_len -= 1;
    }
    if max_len == 0 {
        return false;
    }
    let mut left: i32 = 1;
    for l in 1..tbl::MAX_PRECODE_LEN + 1 {
        left = (left << 1) - count[l] as i32;
        if left < 0 {
            return false;
        }
    }
    if left > 0 {
        return false;
    }
    let mut offsets: [u8; 8] = [0; 8];
    let mut total: usize = 0;
    for l in 1..max_len + 1 {
        offsets[l] = total as u8;
        total += count[l] as usize;
    }
    let mut sorted_syms: [u8; 19] = [0; 19];
    for sym in 0..tbl::NUM_PRECODE_SYMS {
        let l = lens[sym] as usize;
        if l != 0 {
            let pos = offsets[l] as usize;
            offsets[l] = (pos + 1) as u8;
            sorted_syms[pos] = sym as u8;
        }
    }
    let tbl_p = table.as_mut_ptr();
    let mut code: u32 = 0;
    let mut prev_len: usize = 0;
    let mut i: usize = 0;
    unsafe {
        for level in 1..tbl::PRECODE_TABLEBITS + 1 {
            let c = count[level] as usize;
            if c > 0 {
                code <<= (level - prev_len) as u32 & 31;
                prev_len = level;
                let shift = 32u32.wrapping_sub(level as u32) & 31;
                let lvl32 = level as u32;
                for _ in 0..c {
                    let sym = sorted_syms[i] as u32;
                    let rev = (code.reverse_bits() >> shift) as usize;
                    code = code.wrapping_add(1);
                    *(tbl_p + rev) = sym << 16 | lvl32;
                    i += 1;
                }
            }
            if level < tbl::PRECODE_TABLEBITS {
                double_table_level(tbl_p, 1usize << level);
            }
        }
    }
    return true;
}

// Replicate `[0 .. cur_size)` into `[cur_size .. 2 * cur_size)` during bottom-up table build.
@always_inline
unsafe const fn double_table_level(tbl_p: *mut u32, cur_size: usize) {
    if cur_size == 2 {
        let v = ptr::read_unaligned::<u64>(tbl_p as *const u8);
        ptr::write_unaligned::<u64>((tbl_p + 2) as *mut u8, v);
    } else if cur_size == 4 {
        let v = simd::load_unaligned::<u32, 4>(tbl_p);
        simd::store_unaligned::<u32, 4>(tbl_p + 4, v);
    } else {
        let dst = tbl_p + cur_size;
        let mut k: usize = 0;
        while k < cur_size {
            let v0 = simd::load_unaligned::<u32, 4>(tbl_p + k);
            let v1 = simd::load_unaligned::<u32, 4>(tbl_p + k.wrapping_add(4));
            simd::store_unaligned::<u32, 4>(dst + k, v0);
            simd::store_unaligned::<u32, 4>(dst + k.wrapping_add(4), v1);
            k = k.wrapping_add(8);
        }
    }
}

// Populate packed `LITERAL2` (2 arbitrary bytes) and `LITERAL3` (2 arbitrary + 1 ASCII byte)
// entries at root `level`. Fastloop emits 1, 2, or 3 bytes with a single `ubfx #8, #23` + `str w`.
@noinline
unsafe const fn fill_compound_litlen(
    tbl_p: *mut u32,
    scr_p: *const u32,
    short_off: *const u16,
    min_lit_l: usize,
    level: usize,
) {
    let short_entries = scr_p + 144;
    let lvl32 = level as u32;
    if level >= min_lit_l.wrapping_add(min_lit_l) {
        let max_l1 = level - min_lit_l;
        let p_hdr2 = tbl::HUFFDEC_LITERAL | 2u32 << 6 | lvl32;
        for l1 in min_lit_l..max_l1 + 1 {
            let s1_lo = (*(short_off + l1)) as usize;
            let s1_hi = (*(short_off + l1.wrapping_add(1))) as usize;
            if s1_lo < s1_hi {
                let l2 = level - l1;
                let s2_lo = (*(short_off + l2)) as usize;
                let s2_hi = (*(short_off + l2.wrapping_add(1))) as usize;
                if s2_lo < s2_hi {
                    let sh = l1 & 31;
                    for a in s1_lo..s1_hi {
                        let e1 = *(short_entries + a);
                        let r1 = (e1 & 0xFFFF) as usize;
                        let p_a = p_hdr2 | (e1 >> 16 & 0xFF) << 8;
                        for b in s2_lo..s2_hi {
                            let e2 = *(short_entries + b);
                            let r2 = (e2 & 0xFFFF) as usize;
                            *(tbl_p + (r1 | r2 << sh)) = p_a | (e2 >> 16 & 0xFF) << 16;
                        }
                    }
                }
            }
        }
    }

    let min3 = min_lit_l.wrapping_mul(3);
    if level >= min3 {
        let max_l1 = level - min_lit_l.wrapping_mul(2);
        let p_hdr3 = tbl::HUFFDEC_LITERAL | 3u32 << 6 | lvl32;
        for l1 in min_lit_l..max_l1 + 1 {
            let s1_lo = (*(short_off + l1)) as usize;
            let s1_hi = (*(short_off + l1.wrapping_add(1))) as usize;
            if s1_lo >= s1_hi {
                continue;
            }
            let max_l2 = level - l1 - min_lit_l;
            let sh1 = l1 & 31;
            for l2 in min_lit_l..max_l2 + 1 {
                let s2_lo = (*(short_off + l2)) as usize;
                let s2_hi = (*(short_off + l2.wrapping_add(1))) as usize;
                if s2_lo >= s2_hi {
                    continue;
                }
                let l3 = level - l1 - l2;
                let s3_lo = (*(short_off + l3)) as usize;
                let s3_hi = (*(short_off + l3.wrapping_add(1))) as usize;
                if s3_lo >= s3_hi {
                    continue;
                }
                let sh2 = l1.wrapping_add(l2) & 31;
                for a in s1_lo..s1_hi {
                    let e1 = *(short_entries + a);
                    let r1 = (e1 & 0xFFFF) as usize;
                    let p_a = p_hdr3 | (e1 >> 16 & 0xFF) << 8;
                    for b in s2_lo..s2_hi {
                        let e2 = *(short_entries + b);
                        let r12 = r1 | (e2 & 0xFFFF) as usize << sh1;
                        let p_ab = p_a | (e2 >> 16 & 0xFF) << 16;
                        for c in s3_lo..s3_hi {
                            let e3 = *(short_entries + c);
                            let sym3 = e3 >> 16 & 0xFF;
                            if sym3 < 128 {
                                let r3 = (e3 & 0xFFFF) as usize;
                                *(tbl_p + (r12 | r3 << sh2)) = p_ab | sym3 << 24;
                            }
                        }
                    }
                }
            }
        }
    }
}

// Populate packed `HUFFDEC_LEN_DIST` (`length + dist_cw`) entries at root `level`.
@noinline
unsafe const fn fill_len_dist_entries(
    tbl_p: *mut u32,
    blen_p: *const u32,
    blen_off: *const u16,
    sdist_p: *const u32,
    n_sdist: usize,
    min_blen_l: usize,
    level: usize,
) {
    let lvl32 = level as u32;
    let meta_base = tbl::HUFFDEC_LEN_DIST | lvl32 << 6;
    for d in 0..n_sdist {
        let sd = *(sdist_p + d);
        let dl = (sd >> 19 & 0xF) as usize;
        if level >= dl.wrapping_add(min_blen_l) {
            let need_l = level - dl;
            let lo = (*(blen_off + need_l)) as usize;
            let hi = (*(blen_off + need_l.wrapping_add(1))) as usize;
            if lo < hi {
                let d_rev = (sd & 0x3FFF) as usize;
                let d_sym = sd >> 14 & 0x1F;
                let d_extra = sd >> 23 & 0xF;
                // Keep `lvl32 + d_extra <= 26` so `1 lit (<=15b) + LD (<=26b) + next_ll (<=15b) = 56b`
                // stays 100% exact in a 56-bit refill window with zero mid-loop refill!
                if lvl32.wrapping_add(d_extra) > 26 {
                    continue;
                }
                let d_bits = d_sym << 26 | meta_base | lvl32.wrapping_add(d_extra);
                let sh = need_l & 31;
                let d_shifted = d_rev << sh;
                for k in lo..hi {
                    let bl = *(blen_p + k);
                    let l_rev = (bl & 0x7FFF) as usize;
                    let length = bl >> 15 & 0x1FF;
                    *(tbl_p + (l_rev | d_shifted)) = d_bits | length << 16;
                }
            }
        }
    }
}

// Build a canonical literal/length Huffman decode table (`num_syms <= 286`).
// Returns `false` if the code-length distribution violates RFC 1951 (over-subscribed, illegal
// incomplete tree, or missing EOB symbol 256).
const fn build_decode_table(
    lens: []u8,
    num_syms: usize,
    table_bits_in: usize,
    max_bits: usize,
    sdist_p: *const u32,
    n_sdist: usize,
    min_dist_l: usize,
    table: []mut u32,
    scratch: []mut u32,
    out_bits: &mut usize,
    out_use_ld: &mut bool,
) bool {
    // 2-way `u16` histogram (64 bytes total; reduced with two 128-bit SIMD adds).
    let mut c0: [u16; 16] = [0; 16];
    let mut c1: [u16; 16] = [0; 16];
    let c0p = (&mut c0[0]) as *mut u16;
    let c1p = (&mut c1[0]) as *mut u16;
    let lens_p = lens.as_ptr();
    let mut hi: usize = 0;
    unsafe {
        while hi.wrapping_add(2) <= num_syms {
            let l0 = (*(lens_p + hi)) as usize;
            let l1 = (*(lens_p + hi.wrapping_add(1))) as usize;
            if (l0 | l1) > max_bits {
                return false;
            }
            *(c0p + l0) = (*(c0p + l0)).wrapping_add(1);
            *(c1p + l1) = (*(c1p + l1)).wrapping_add(1);
            hi = hi.wrapping_add(2);
        }
        if hi < num_syms {
            let l = (*(lens_p + hi)) as usize;
            if l > max_bits {
                return false;
            }
            *(c0p + l) = (*(c0p + l)).wrapping_add(1);
        }
        let v0 = simd::load_unaligned::<u16, 8>(c0p).wrapping_add(simd::load_unaligned::<u16, 8>(c1p));
        let v1 = simd::load_unaligned::<u16, 8>(c0p + 8).wrapping_add(simd::load_unaligned::<u16, 8>(c1p + 8));
        simd::store_unaligned::<u16, 8>(c0p, v0);
        simd::store_unaligned::<u16, 8>(c0p + 8, v1);
    }

    let mut max_len: usize = max_bits;
    unsafe {
        while max_len > 0 && *(c0p + max_len) == 0 {
            max_len -= 1;
        }
    }

    if max_len == 0 || num_syms <= 256 || lens[256] == 0 {
        return false;
    }

    // Check Kraft inequality + find `min_len` and `active_syms` in one pass.
    let mut left: i32 = 1;
    let mut min_len: usize = 0;
    let mut active_syms: usize = 0;
    unsafe {
        for l in 1..max_bits + 1 {
            let cl = (*(c0p + l)) as usize;
            if min_len == 0 && cl != 0 {
                min_len = l;
            }
            active_syms = active_syms.wrapping_add(cl);
            left = (left << 1) - cl as i32;
            if left < 0 {
                return false;
            }
        }
    }

    let mut table_bits = table_bits_in;
    if table_bits > tbl::LITLEN_LARGE_TABLEBITS {
        table_bits = tbl::LITLEN_LARGE_TABLEBITS;
    }
    let use_ld = n_sdist > 0 && table_bits >= tbl::LITLEN_TABLEBITS;
    *out_use_ld = use_ld;
    let root_size = 1usize << (table_bits & 31);
    if table.len() < root_size || scratch.len() < 768 {
        return false;
    }
    *out_bits = table_bits;
    let tbl_p = table.as_mut_ptr();
    let invalid_entry = tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_INVALID | 1;

    if left > 0 {
        if max_len != 1 || c0[1] != 1 {
            return false;
        }
        let mut only_sym: usize = 0;
        for i in 0..num_syms {
            if lens[i] == 1 {
                only_sym = i;
                break;
            }
        }
        let entry = tbl::make_litlen_entry(only_sym, 1);
        let mut idx: usize = 0;
        unsafe {
            while idx < root_size {
                *(tbl_p + idx) = entry;
                *(tbl_p + idx.wrapping_add(1)) = invalid_entry;
                idx = idx.wrapping_add(2);
            }
        }
        return true;
    }

    // Reuse `c1` as `offsets` for counting sort into caller `scratch` (zero extra stack array!).
    let off_p = c1p;
    let scr_p = scratch.as_mut_ptr();
    let ss_p = scr_p as *mut u16;
    let sent_p = unsafe {
        scr_p + 144
    };
    let ev_p = unsafe {
        (scr_p + 424) as *mut u64
    };
    let blen_p = unsafe {
        scr_p + 472
    };
    unsafe {
        let mut pos_acc: usize = 0;
        for l in 1..max_len + 1 {
            *(off_p + l) = pos_acc as u16;
            pos_acc = pos_acc.wrapping_add((*(c0p + l)) as usize);
        }
        for sym in 0..num_syms {
            let l = (*(lens_p + sym)) as usize;
            if l != 0 {
                let pos = (*(off_p + l)) as usize;
                *(off_p + l) = pos.wrapping_add(1) as u16;
                *(ss_p + pos) = sym as u16;
            }
        }
    }

    let total: usize = active_syms;
    let pair_max_l = if table_bits > min_len {
        table_bits - min_len
    } else {
        0usize
    };

    let ld_max_l = if use_ld && table_bits > min_dist_l {
        table_bits - min_dist_l
    } else {
        0usize
    };

    // Single `short_off[17]` and `blen_off[17]` index packed arrays by exact bit length.
    let mut short_off: [u16; 17] = [0; 17];
    let mut blen_off: [u16; 17] = [0; 17];
    let soff_p = (&mut short_off[0]) as *mut u16;
    let boff_p = (&mut blen_off[0]) as *mut u16;
    let mut n_short: usize = 0;
    let mut n_blen: usize = 0;
    let mut min_lit_l: usize = table_bits + 1;
    let mut min_blen_l: usize = table_bits + 1;
    let mut n_ev_q: usize = 0;
    let mut ev_mask: u32 = 0;

    let len_extra_p = (&tbl::LEN_EXTRA[0]) as *const u8;
    let len_base_p = (&tbl::LEN_BASE[0]) as *const u16;

    let mut code: u32 = 0;
    let mut prev_len: usize = 0;
    let mut i: usize = 0;
    unsafe {
        if min_len <= table_bits {
            let root_max = if max_len < table_bits {
                max_len
            } else {
                table_bits
            };
            *(soff_p + min_len) = 0;
            *(boff_p + min_len) = 0;
            for level in min_len..table_bits + 1 {
                let cnt = if level <= root_max {
                    (*(c0p + level)) as usize
                } else {
                    0usize
                };
                if cnt > 0 {
                    code <<= (level - prev_len) as u32 & 31;
                    prev_len = level;
                    let shift = 32u32.wrapping_sub(level as u32) & 31;
                    let lvl32 = level as u32;
                    for _ in 0..cnt {
                        let sym = (*(ss_p + i)) as usize;
                        let rev = (code.reverse_bits() >> shift) as usize;
                        code = code.wrapping_add(1);
                        if sym >= 257 && sym <= 285 {
                            let idx0 = sym - 257;
                            let extra: u32 = *(len_extra_p + idx0);
                            let base: u32 = *(len_base_p + idx0);
                            if extra > 0 && level.wrapping_add(extra as usize) <= table_bits {
                                let tot_lvl = level.wrapping_add(extra as usize);
                                *(ev_p + n_ev_q) = rev as u64 | base as u64 << 15 | lvl32 as u64 << 24 | tot_lvl as u64 << 28 | extra as u64 << 32;
                                ev_mask |= 1u32 << (tot_lvl as u32 & 31);
                                n_ev_q = n_ev_q.wrapping_add(1);
                            } else {
                                if extra == 0 && level <= ld_max_l && n_blen < 256 {
                                    if n_blen == 0 {
                                        min_blen_l = level;
                                    }
                                    *(blen_p + n_blen) = rev as u32 | base << 15;
                                    n_blen = n_blen.wrapping_add(1);
                                }
                                *(tbl_p + rev) = base << 16 | lvl32 << 6 | lvl32.wrapping_add(extra);
                            }
                        } else {
                            if sym < 256 && level <= pair_max_l {
                                if n_short == 0 {
                                    min_lit_l = level;
                                }
                                *(sent_p + n_short) = sym as u32 << 16 | rev as u32;
                                n_short = n_short.wrapping_add(1);
                            }
                            *(tbl_p + rev) = tbl::make_litlen_entry(sym, lvl32);
                        }
                        i = i.wrapping_add(1);
                    }
                }
                *(soff_p + level.wrapping_add(1)) = n_short as u16;

                if (ev_mask >> (level as u32 & 31) & 1) != 0 {
                    let lvl32 = level as u32;
                    let meta = lvl32 << 6 | lvl32;
                    let rec_blen = level <= ld_max_l;
                    for q in 0..n_ev_q {
                        let evp = *(ev_p + q);
                        if (evp >> 28 & 0xF) as usize == level {
                            let rev = (evp & 0x7FFF) as usize;
                            let base = (evp >> 15 & 0x1FF) as u32;
                            let l = (evp >> 24 & 0xF) as usize;
                            let n_ev = 1usize << (evp >> 32 & 7) as usize;
                            for ev in 0..n_ev {
                                let idx = rev | ev << l;
                                let length = base.wrapping_add(ev as u32);
                                *(tbl_p + idx) = length << 16 | meta;
                                if rec_blen && n_blen < 256 {
                                    if n_blen == 0 {
                                        min_blen_l = level;
                                    }
                                    *(blen_p + n_blen) = idx as u32 | length << 15;
                                    n_blen = n_blen.wrapping_add(1);
                                }
                            }
                        }
                    }
                }
                *(boff_p + level.wrapping_add(1)) = n_blen as u16;

                if n_short > 0 && level >= min_lit_l.wrapping_add(min_lit_l) {
                    fill_compound_litlen(tbl_p, scr_p, soff_p, min_lit_l, level);
                }

                if n_blen > 0 && level >= min_blen_l.wrapping_add(min_dist_l) {
                    fill_len_dist_entries(tbl_p, blen_p, boff_p, sdist_p, n_sdist, min_blen_l, level);
                }

                if level < table_bits {
                    double_table_level(tbl_p, 1usize << (level & 31));
                }
            }
        }

        // Fill subtables for codes longer than `table_bits`, computing canonical codes on the fly.
        if i < total {
            let mut next_sub = root_size;
            let prefix_shift = 32u32.wrapping_sub(table_bits as u32) & 31;
            let mut cur_len = table_bits + 1;
            while cur_len <= max_len && *(c0p + cur_len) == 0 {
                cur_len += 1;
            }
            let mut rem_at_cur = if cur_len <= max_len {
                (*(c0p + cur_len)) as usize
            } else {
                0usize
            };
            while i < total {
                while rem_at_cur == 0 {
                    cur_len += 1;
                    rem_at_cur = (*(c0p + cur_len)) as usize;
                }
                let first_len = cur_len;
                if first_len > prev_len {
                    code <<= (first_len - prev_len) as u32 & 31;
                    prev_len = first_len;
                }
                let prefix = code >> ((first_len - table_bits) as u32 & 31);

                // Count symbols in this subtable group (`[i..j)`).
                let mut j = i + 1;
                let mut jc = code.wrapping_add(1);
                let mut jprev = first_len;
                let mut jlen = cur_len;
                let mut jrem = rem_at_cur - 1;
                while j < total {
                    while jrem == 0 {
                        jlen += 1;
                        jrem = (*(c0p + jlen)) as usize;
                    }
                    if jlen > jprev {
                        jc <<= (jlen - jprev) as u32 & 31;
                        jprev = jlen;
                    }
                    if jc >> ((jlen - table_bits) as u32 & 31) != prefix {
                        break;
                    }
                    jc = jc.wrapping_add(1);
                    j += 1;
                    jrem -= 1;
                }

                let max_sub_len = jprev - table_bits;
                let sub_size = 1usize << (max_sub_len & 31);
                if next_sub + sub_size > table.len() {
                    return false;
                }
                let sub_start = next_sub;
                next_sub += sub_size;

                let rev_prefix = (prefix.reverse_bits() >> prefix_shift) as usize;
                *(tbl_p + rev_prefix) = tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_SUBTABLE_PTR | sub_start as u32 << 16 | max_sub_len as u32 << 6 | table_bits as u32;

                while i < j {
                    while rem_at_cur == 0 {
                        cur_len += 1;
                        rem_at_cur = (*(c0p + cur_len)) as usize;
                    }
                    let sym = (*(ss_p + i)) as usize;
                    if cur_len > prev_len {
                        code <<= (cur_len - prev_len) as u32 & 31;
                        prev_len = cur_len;
                    }
                    let sub_len = (cur_len - table_bits) as u32;
                    let sub_rev = (code.reverse_bits() >> (32u32.wrapping_sub(sub_len) & 31)) as usize;
                    code = code.wrapping_add(1);
                    let entry = tbl::make_litlen_entry(sym, sub_len);
                    let step = 1usize << (sub_len as usize & 31);
                    let mut idx = sub_rev;
                    while idx < sub_size {
                        *(tbl_p + sub_start.wrapping_add(idx)) = entry;
                        idx = idx.wrapping_add(step);
                    }
                    i += 1;
                    rem_at_cur -= 1;
                }
            }
        }
    }

    return true;
}

// Build a 32-bit canonical Huffman distance decode table (0-spill, on-the-fly codes).
// Also emits valid short distance entries (`sym < 30`, `cw_len <= table_bits`) into `out_sdist`
// so `build_decode_table` can pack single-lookup `HUFFDEC_LEN_DIST` entries.
const fn build_dist_table(
    lens: []u8,
    num_syms: usize,
    table_bits: usize,
    max_bits: usize,
    table: []mut u32,
    out_sdist: *mut u32,
    out_n_sdist: &mut usize,
    out_min_dl: &mut usize,
) bool {
    *out_n_sdist = 0;
    *out_min_dl = 16;
    let mut count: [u16; 16] = [0; 16];
    let cnt_p = (&mut count[0]) as *mut u16;
    let lens_p = lens.as_ptr();
    unsafe {
        for i in 0..num_syms {
            let l = (*(lens_p + i)) as usize;
            if l > max_bits {
                return false;
            }
            *(cnt_p + l) = (*(cnt_p + l)).wrapping_add(1);
        }
    }

    let mut max_len: usize = max_bits;
    unsafe {
        while max_len > 0 && *(cnt_p + max_len) == 0 {
            max_len -= 1;
        }
    }

    let root_size = 1usize << (table_bits & 31);
    if table.len() < root_size {
        return false;
    }
    let tbl_p = table.as_mut_ptr();
    let invalid_entry = tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_INVALID | 1;

    if max_len == 0 {
        let v = Simd::<u32, 4>::splat(invalid_entry);
        let mut idx: usize = 0;
        unsafe {
            while idx < root_size {
                simd::store_unaligned::<u32, 4>(tbl_p + idx, v);
                idx = idx.wrapping_add(4);
            }
        }
        return true;
    }

    let mut left: i32 = 1;
    let mut min_len: usize = 0;
    let mut total: usize = 0;
    unsafe {
        for l in 1..max_bits + 1 {
            let cl = (*(cnt_p + l)) as usize;
            if min_len == 0 && cl != 0 {
                min_len = l;
            }
            total = total.wrapping_add(cl);
            left = (left << 1) - cl as i32;
            if left < 0 {
                return false;
            }
        }
    }
    if left > 0 {
        if max_len != 1 || count[1] != 1 {
            return false;
        }
        let mut only_sym: usize = 0;
        for i in 0..num_syms {
            if lens[i] == 1 {
                only_sym = i;
                break;
            }
        }
        let entry = tbl::make_dist_entry(only_sym, 1);
        let mut idx: usize = 0;
        unsafe {
            while idx < root_size {
                *(tbl_p + idx) = entry;
                *(tbl_p + idx.wrapping_add(1)) = invalid_entry;
                idx = idx.wrapping_add(2);
            }
        }
        return true;
    }

    let mut offsets: [u8; 16] = [0; 16];
    let mut sorted_syms: [u8; 32] = [0; 32];
    let off_p = (&mut offsets[0]) as *mut u8;
    let ss_p = (&mut sorted_syms[0]) as *mut u8;
    unsafe {
        let mut acc: usize = 0;
        for l in 1..max_len + 1 {
            *(off_p + l) = acc as u8;
            acc = acc.wrapping_add((*(cnt_p + l)) as usize);
        }
        for sym in 0..num_syms {
            let l = (*(lens_p + sym)) as usize;
            if l != 0 {
                let pos = (*(off_p + l)) as usize;
                *(off_p + l) = pos.wrapping_add(1) as u8;
                *(ss_p + pos) = sym as u8;
            }
        }
    }

    let mut code: u32 = 0;
    let mut prev_len: usize = 0;
    let mut i: usize = 0;
    let mut n_sd: usize = 0;
    let dist_extra_p = (&tbl::DIST_EXTRA[0]) as *const u8;
    unsafe {
        if min_len <= table_bits {
            *out_min_dl = min_len;
            let root_max = if max_len < table_bits {
                max_len
            } else {
                table_bits
            };
            for level in min_len..table_bits + 1 {
                let cnt = if level <= root_max {
                    (*(cnt_p + level)) as usize
                } else {
                    0usize
                };
                if cnt > 0 {
                    code <<= (level - prev_len) as u32 & 31;
                    prev_len = level;
                    let shift = 32u32.wrapping_sub(level as u32) & 31;
                    let lvl32 = level as u32;
                    for _ in 0..cnt {
                        let sym = (*(ss_p + i)) as usize;
                        let rev = (code.reverse_bits() >> shift) as usize;
                        code = code.wrapping_add(1);
                        *(tbl_p + rev) = tbl::make_dist_entry(sym, lvl32);
                        if sym < 30 {
                            let d_ex: u32 = *(dist_extra_p + sym);
                            *(out_sdist + n_sd) = rev as u32 | sym as u32 << 14 | lvl32 << 19 | d_ex << 23;
                            n_sd = n_sd.wrapping_add(1);
                        }
                        i = i.wrapping_add(1);
                    }
                }
                if level < table_bits {
                    double_table_level(tbl_p, 1usize << (level & 31));
                }
            }
        }
        *out_n_sdist = n_sd;

        if i < total {
            let mut next_sub = root_size;
            let prefix_shift = 32u32.wrapping_sub(table_bits as u32) & 31;
            let mut cur_len = table_bits + 1;
            while cur_len <= max_len && *(cnt_p + cur_len) == 0 {
                cur_len += 1;
            }
            let mut rem_at_cur = if cur_len <= max_len {
                (*(cnt_p + cur_len)) as usize
            } else {
                0usize
            };
            while i < total {
                while rem_at_cur == 0 {
                    cur_len += 1;
                    rem_at_cur = (*(cnt_p + cur_len)) as usize;
                }
                let first_len = cur_len;
                if first_len > prev_len {
                    code <<= (first_len - prev_len) as u32 & 31;
                    prev_len = first_len;
                }
                let prefix = code >> ((first_len - table_bits) as u32 & 31);

                let mut j = i + 1;
                let mut jc = code.wrapping_add(1);
                let mut jprev = first_len;
                let mut jlen = cur_len;
                let mut jrem = rem_at_cur - 1;
                while j < total {
                    while jrem == 0 {
                        jlen += 1;
                        jrem = (*(cnt_p + jlen)) as usize;
                    }
                    if jlen > jprev {
                        jc <<= (jlen - jprev) as u32 & 31;
                        jprev = jlen;
                    }
                    if jc >> ((jlen - table_bits) as u32 & 31) != prefix {
                        break;
                    }
                    jc = jc.wrapping_add(1);
                    j += 1;
                    jrem -= 1;
                }

                let max_sub_len = jprev - table_bits;
                let sub_size = 1usize << (max_sub_len & 31);
                if next_sub + sub_size > table.len() {
                    return false;
                }
                let sub_start = next_sub;
                next_sub += sub_size;

                let rev_prefix = (prefix.reverse_bits() >> prefix_shift) as usize;
                *(tbl_p + rev_prefix) = tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_SUBTABLE_PTR | sub_start as u32 << 16 | max_sub_len as u32 << 6 | table_bits as u32;

                while i < j {
                    while rem_at_cur == 0 {
                        cur_len += 1;
                        rem_at_cur = (*(cnt_p + cur_len)) as usize;
                    }
                    let sym = (*(ss_p + i)) as usize;
                    if cur_len > prev_len {
                        code <<= (cur_len - prev_len) as u32 & 31;
                        prev_len = cur_len;
                    }
                    let sub_len = (cur_len - table_bits) as u32;
                    let sub_rev = (code.reverse_bits() >> (32u32.wrapping_sub(sub_len) & 31)) as usize;
                    code = code.wrapping_add(1);
                    let entry = tbl::make_dist_entry(sym, sub_len);
                    let step = 1usize << (sub_len as usize & 31);
                    let mut idx = sub_rev;
                    while idx < sub_size {
                        *(tbl_p + sub_start.wrapping_add(idx)) = entry;
                        idx = idx.wrapping_add(step);
                    }
                    i += 1;
                    rem_at_cur -= 1;
                }
            }
        }
    }

    return true;
}

/// Reusable RFC 1951 DEFLATE decompressor holding pre-allocated Huffman decode tables.
///
/// Reusing one [`InflateDecompressor`] across calls avoids heap allocation for decode tables.
pub struct InflateDecompressor {
    litlen_table: Vector<u32>,
    dist_table: Vector<u32>,
    precode_table: Vector<u32>,
    build_scratch: Vector<u32>,
}

extend InflateDecompressor {
    /// Create a reusable [`InflateDecompressor`] with pre-sized Huffman decode tables.
    pub fn new() InflateDecompressor {
        let mut ll = Vector::<u32>::with_capacity(tbl::LITLEN_ENOUGH);
        ll.resize_default(tbl::LITLEN_ENOUGH);
        let mut dt = Vector::<u32>::with_capacity(tbl::DIST_ENOUGH);
        dt.resize_default(tbl::DIST_ENOUGH);
        let mut pt = Vector::<u32>::with_capacity(128);
        pt.resize_default(128);
        let mut scr = Vector::<u32>::with_capacity(768);
        scr.resize_default(768);
        return InflateDecompressor { litlen_table: ll, dist_table: dt, precode_table: pt, build_scratch: scr };
    }

    /// Decompress a raw RFC 1951 DEFLATE stream at the start of `src`, appending decoded bytes
    /// into `out` and returning `(bytes_consumed, bytes_written)`.
    ///
    /// Errors: returns [`cerr::CompressError`] on malformed bitstreams, invalid Huffman trees,
    /// out-of-window distances, truncation, or output exceeding `limits`.
    pub fn decompress_prefix(
        self: &mut InflateDecompressor,
        src: []u8,
        out: &mut Vector<u8>,
        limits: cerr::DecodeLimits,
    ) Result<(usize, usize), cerr::CompressError> {
        let out_start = out.len();
        let res = self.decompress_prefix_inner(src, out, out_start, limits);
        if res.is_err() {
            unsafe out.set_len(out_start);
        }
        return res;
    }

    /// Decompress raw RFC 1951 DEFLATE bytes `src`, appending into `out` and returning bytes written.
    pub fn decompress_into(self: &mut InflateDecompressor, src: []u8, out: &mut Vector<u8>, limits: cerr::DecodeLimits) Result<
        usize,
        cerr::CompressError
    > {
        let (_, written) = self.decompress_prefix(src, out, limits)?;
        return Ok(written);
    }

    /// Decompress raw RFC 1951 DEFLATE bytes `src` into a newly allocated `Vector<u8>`.
    pub fn decompress_with(self: &mut InflateDecompressor, src: []u8, limits: cerr::DecodeLimits) Result<
        Vector<u8>,
        cerr::CompressError
    > {
        let mut est = src.len().wrapping_mul(3);
        if est < 64 {
            est = 64;
        }
        if limits.max_output_size != 0 && est > limits.max_output_size {
            est = limits.max_output_size;
        }
        let mut out = Vector::<u8>::with_capacity(est);
        let _ = self.decompress_prefix(src, &mut out, limits)?;
        return Ok(out);
    }

    /// Decompress raw RFC 1951 DEFLATE bytes `src` using [`cerr::DecodeLimits::default_limits`].
    pub fn decompress(self: &mut InflateDecompressor, src: []u8) Result<Vector<u8>, cerr::CompressError> {
        return self.decompress_with(src, cerr::DecodeLimits::default_limits());
    }

    fn decompress_prefix_inner(
        self: &mut InflateDecompressor,
        src: []u8,
        out: &mut Vector<u8>,
        out_start: usize,
        limits: cerr::DecodeLimits,
    ) Result<(usize, usize), cerr::CompressError> {
        let in_base = src.as_ptr();
        let in_len = src.len();
        let in_end = unsafe {
            in_base + in_len
        };
        let mut in_ptr = in_base;
        let mut bitbuf: u64 = 0;
        let mut bitsleft: u32 = 0;
        let mut written: usize = 0;

        let mut is_final = false;
        while !is_final {
            // Refill to read 3-bit block header (BFINAL + BTYPE).
            while bitsleft < 3 && in_ptr < in_end {
                bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                in_ptr = unsafe {
                    in_ptr + 1
                };
                bitsleft += 8;
            }
            if bitsleft < 3 {
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
            }
            is_final = (bitbuf & 1) != 0;
            let btype = (bitbuf >> 1 & 3) as u32;
            bitbuf >>= 3;
            bitsleft -= 3;

            if btype == 0 {
                // Stored block: discard padding bits, rewind unread whole bytes from bitbuf.
                let pad = bitsleft & 7;
                bitbuf >>= pad;
                bitsleft -= pad;
                let unread_bytes = (bitsleft >> 3) as usize;
                in_ptr = unsafe {
                    in_ptr - unread_bytes
                };
                bitbuf = 0;
                bitsleft = 0;

                let rem = in_end as usize - in_ptr as usize;
                if rem < 4 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                }
                let blen = (unsafe read_le_u16(in_ptr)) as usize;
                let nlen: u16 = unsafe read_le_u16(in_ptr + 2);
                in_ptr = unsafe {
                    in_ptr + 4
                };
                if blen as u16 != ~nlen {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }
                if in_end as usize - in_ptr as usize < blen {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                }
                if limits.exceeds(written + blen) {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, written + blen));
                }
                if blen > 0 {
                    out.reserve(blen + 32);
                    unsafe {
                        ptr::copy_nonoverlapping(in_ptr, out.as_mut_ptr() + out_start + written, blen);
                        written += blen;
                        out.set_len(out_start + written);
                        in_ptr = in_ptr + blen;
                    }
                }
                continue;
            }

            if btype == 3 {
                let off = in_ptr as usize - in_base as usize;
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
            }

            let mut ll_ptr: *const u32 = &tbl::FIXED_LITLEN_TABLE[0];
            let mut ll_mask: u64 = tbl::LITLEN_TABLEMASK;
            let mut d_ptr: *const u32 = &tbl::FIXED_DIST_TABLE[0];
            let mut use_ld: bool = false;
            let mut code_lens: [u8; 336] = [0; 336];

            if btype == 2 {
                // Dynamic Huffman block header: HLIT (5), HDIST (5), HCLEN (4).
                while bitsleft < 14 && in_ptr < in_end {
                    bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                    in_ptr = unsafe {
                        in_ptr + 1
                    };
                    bitsleft += 8;
                }
                if bitsleft < 14 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                }
                let hlit = (bitbuf & 0x1F) as usize + 257;
                let hdist = (bitbuf >> 5 & 0x1F) as usize + 1;
                let hclen = (bitbuf >> 10 & 0x0F) as usize + 4;
                bitbuf >>= 14;
                bitsleft -= 14;

                if hlit > tbl::MAX_DYNAMIC_LITLEN_SYMS || hdist > tbl::MAX_DYNAMIC_DIST_SYMS {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }

                let mut precode_lens: [u8; 19] = [0; 19];
                if in_end as usize - in_ptr as usize >= 8 {
                    if bitsleft < 54 {
                        bitbuf |= unsafe {
                            read_le_u64(in_ptr)
                        } << (bitsleft & 63);
                        in_ptr = unsafe {
                            in_ptr + (~bitsleft >> 3 & 7) as usize
                        };
                        bitsleft |= 56;
                    }
                    let fast_hclen = if hclen > 18 {
                        18usize
                    } else {
                        hclen
                    };
                    for i in 0..fast_hclen {
                        let slot = tbl::PRECODE_ORDER[i] as usize;
                        precode_lens[slot] = (bitbuf & 7) as u8;
                        bitbuf >>= 3;
                        bitsleft -= 3;
                    }
                    if hclen == 19 {
                        if bitsleft < 3 {
                            bitbuf |= unsafe {
                                read_le_u64(in_ptr)
                            } << (bitsleft & 63);
                            in_ptr = unsafe {
                                in_ptr + (~bitsleft >> 3 & 7) as usize
                            };
                            bitsleft |= 56;
                        }
                        precode_lens[tbl::PRECODE_ORDER[18] as usize] = (bitbuf & 7) as u8;
                        bitbuf >>= 3;
                        bitsleft -= 3;
                    }
                } else {
                    for i in 0..hclen {
                        while bitsleft < 3 && in_ptr < in_end {
                            bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                            in_ptr = unsafe {
                                in_ptr + 1
                            };
                            bitsleft += 8;
                        }
                        if bitsleft < 3 {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                        }
                        let slot = tbl::PRECODE_ORDER[i] as usize;
                        precode_lens[slot] = (bitbuf & 7) as u8;
                        bitbuf >>= 3;
                        bitsleft -= 3;
                    }
                }

                if !build_precode_table(precode_lens, &mut self.precode_table) {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }

                let total_lens = hlit + hdist;
                let cl_p = (&mut code_lens[0]) as *mut u8;
                let pre_tbl = self.precode_table.as_slice();
                if pre_tbl.len() < 128 {
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, in_len));
                }
                let pre_p = pre_tbl.as_ptr();
                let mut idx: usize = 0;

                // Fast 64-bit precode decoding loop while >= 8 input bytes remain.
                unsafe {
                    while idx < total_lens && (in_end as usize).wrapping_sub(in_ptr as usize) >= 8 {
                        if bitsleft < 21 {
                            bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                            in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                            bitsleft |= 56;
                        }

                        let mut entry = *(pre_p + (bitbuf & tbl::PRECODE_TABLEMASK) as usize);
                        let mut cw = entry & 0x1F;
                        bitbuf >>= cw;
                        bitsleft -= cw;
                        let mut sym = entry >> 16;

                        if sym < 16 {
                            *(cl_p + idx) = sym as u8;
                            idx += 1;
                            if idx >= total_lens {
                                break;
                            }
                            entry = *(pre_p + (bitbuf & tbl::PRECODE_TABLEMASK) as usize);
                            cw = entry & 0x1F;
                            bitbuf >>= cw;
                            bitsleft -= cw;
                            sym = entry >> 16;
                            if sym < 16 {
                                *(cl_p + idx) = sym as u8;
                                idx += 1;
                                continue;
                            }
                        }

                        if sym == 16 {
                            if idx == 0 {
                                let off = in_ptr as usize - in_base as usize;
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                            }
                            let rep = (bitbuf & 3) as usize + 3;
                            bitbuf >>= 2;
                            bitsleft -= 2;
                            if idx + rep > total_lens {
                                let off = in_ptr as usize - in_base as usize;
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                            }
                            let prev = *(cl_p + idx - 1);
                            simd::store_unaligned::<u8, 16>(cl_p + idx, Simd::<u8, 16>::splat(prev));
                            idx += rep;
                        } else if sym == 17 {
                            let rep = (bitbuf & 7) as usize + 3;
                            bitbuf >>= 3;
                            bitsleft -= 3;
                            if idx + rep > total_lens {
                                let off = in_ptr as usize - in_base as usize;
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                            }
                            simd::store_unaligned::<u8, 16>(cl_p + idx, Simd::<u8, 16>::splat(0));
                            idx += rep;
                        } else {
                            let rep = (bitbuf & 0x7F) as usize + 11;
                            bitbuf >>= 7;
                            bitsleft -= 7;
                            if idx + rep > total_lens {
                                let off = in_ptr as usize - in_base as usize;
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                            }
                            let z = Simd::<u8, 16>::splat(0);
                            let mut cur = cl_p + idx;
                            let end = cur + rep;
                            while cur < end {
                                simd::store_unaligned::<u8, 16>(cur, z);
                                cur = cur + 16;
                            }
                            idx += rep;
                        }
                    }
                }

                while idx < total_lens {
                    while bitsleft <= 55 && in_ptr < in_end {
                        bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                        in_ptr = unsafe {
                            in_ptr + 1
                        };
                        bitsleft += 8;
                    }
                    if bitsleft == 0 {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                    }
                    let entry = self.precode_table[(bitbuf & tbl::PRECODE_TABLEMASK) as usize];
                    let cw = entry & 0x1F;
                    if bitsleft < cw {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                    }
                    bitbuf >>= cw;
                    bitsleft -= cw;
                    let sym = entry >> 16;

                    if sym < 16 {
                        code_lens[idx] = sym as u8;
                        idx += 1;
                    } else if sym == 16 {
                        if idx == 0 {
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                        while bitsleft < 2 && in_ptr < in_end {
                            bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                            in_ptr = unsafe {
                                in_ptr + 1
                            };
                            bitsleft += 8;
                        }
                        if bitsleft < 2 {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                        }
                        let rep = (bitbuf & 3) as usize + 3;
                        bitbuf >>= 2;
                        bitsleft -= 2;
                        if idx + rep > total_lens {
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                        let prev = code_lens[idx - 1];
                        for _ in 0..rep {
                            code_lens[idx] = prev;
                            idx += 1;
                        }
                    } else if sym == 17 {
                        while bitsleft < 3 && in_ptr < in_end {
                            bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                            in_ptr = unsafe {
                                in_ptr + 1
                            };
                            bitsleft += 8;
                        }
                        if bitsleft < 3 {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                        }
                        let rep = (bitbuf & 7) as usize + 3;
                        bitbuf >>= 3;
                        bitsleft -= 3;
                        if idx + rep > total_lens {
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                        for _ in 0..rep {
                            code_lens[idx] = 0;
                            idx += 1;
                        }
                    } else {
                        while bitsleft < 7 && in_ptr < in_end {
                            bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                            in_ptr = unsafe {
                                in_ptr + 1
                            };
                            bitsleft += 8;
                        }
                        if bitsleft < 7 {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                        }
                        let rep = (bitbuf & 0x7F) as usize + 11;
                        bitbuf >>= 7;
                        bitsleft -= 7;
                        if idx + rep > total_lens {
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                        for _ in 0..rep {
                            code_lens[idx] = 0;
                            idx += 1;
                        }
                    }
                }

                let in_rem_hdr = in_end as usize - in_ptr as usize;
                let max_out_hdr = if limits.max_output_size == 0 {
                    usize::MAX
                } else if limits.max_output_size > written {
                    limits.max_output_size - written
                } else {
                    0
                };
                let max_ll_bits = if in_rem_hdr >= 4096 && max_out_hdr >= 16384 {
                    tbl::LITLEN_LARGE_TABLEBITS
                } else if in_rem_hdr >= 1024 && max_out_hdr >= 8192 {
                    12usize
                } else {
                    tbl::LITLEN_TABLEBITS
                };
                let mut short_dists: [u32; 32] = [0; 32];
                let mut n_sdist: usize = 0;
                let mut min_dist_l: usize = 16;
                if !build_dist_table(
                    code_lens[hlit..total_lens],
                    hdist,
                    tbl::DIST_TABLEBITS,
                    tbl::MAX_CODEWORD_LEN,
                    &mut self.dist_table,
                    &mut short_dists[0],
                    &mut n_sdist,
                    &mut min_dist_l,
                ) {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }
                let mut ll_bits: usize = max_ll_bits;
                if !build_decode_table(
                    code_lens[0..hlit],
                    hlit,
                    max_ll_bits,
                    tbl::MAX_CODEWORD_LEN,
                    &short_dists[0],
                    n_sdist,
                    min_dist_l,
                    &mut self.litlen_table,
                    &mut self.build_scratch,
                    &mut ll_bits,
                    &mut use_ld,
                ) {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }
                ll_mask = (1u64 << (ll_bits as u32 & 31)).wrapping_sub(1);
                ll_ptr = self.litlen_table.as_ptr();
                d_ptr = self.dist_table.as_ptr();
            }

            // Decode Huffman block body: stay in pure-leaf `inflate_fastloop` while slack holds,
            // growing output geometrically, then finish the tail with the exact bounded loop.
            let mut block_done = false;
            while !block_done {
                let in_rem = in_end as usize - in_ptr as usize;
                let max_allowed_left = if limits.max_output_size == 0 {
                    usize::MAX
                } else if limits.max_output_size > written {
                    limits.max_output_size - written
                } else {
                    0
                };

                let avail_cap_init = out.capacity() - (out_start + written);
                if in_rem >= FAST_IN_SLACK && max_allowed_left > FAST_OUT_SLACK && (avail_cap_init > FAST_OUT_SLACK || in_rem >= 128) {
                    if avail_cap_init <= FAST_OUT_SLACK {
                        let mut grow = out.capacity();
                        if grow < 4096 {
                            grow = 4096;
                        }
                        let est_rem = in_rem.saturating_mul(8).saturating_add(FAST_OUT_SLACK + 256);
                        if grow > est_rem {
                            grow = est_rem;
                        }
                        if limits.max_output_size != 0 {
                            let cap_need = max_allowed_left + FAST_OUT_SLACK;
                            if grow > cap_need {
                                grow = cap_need;
                            }
                        }
                        out.reserve(grow);
                    }
                    let out_base = unsafe {
                        out.as_mut_ptr() + out_start
                    };
                    let out_cap_rem = out.capacity() - (out_start + written);
                    let mut safe_room = out_cap_rem - FAST_OUT_SLACK;
                    if limits.max_output_size != 0 {
                        let lim_room = max_allowed_left - FAST_OUT_SLACK;
                        if safe_room > lim_room {
                            safe_room = lim_room;
                        }
                    }
                    let in_fast_end = unsafe {
                        in_end - FAST_IN_SLACK
                    };
                    let out_fast_end = unsafe {
                        out_base + written + safe_room
                    };
                    let mut st = FastState {
                        in_ptr: in_ptr,
                        out_ptr: unsafe {
                            out_base + written
                        },
                        bitbuf: bitbuf,
                        bitsleft: bitsleft,
                    };
                    let status = if written < 32768 {
                        let checked_end = unsafe {
                            let w_end = out_base + 32768;
                            if w_end < out_fast_end {
                                w_end
                            } else {
                                out_fast_end
                            }
                        };
                        if use_ld {
                            unsafe inflate_fastloop_ld_checked(
                                &mut st,
                                in_fast_end,
                                out_base,
                                checked_end,
                                ll_ptr,
                                ll_mask,
                                d_ptr,
                            )
                        } else {
                            unsafe inflate_fastloop_checked(
                                &mut st,
                                in_fast_end,
                                out_base,
                                checked_end,
                                ll_ptr,
                                ll_mask,
                                d_ptr,
                            )
                        }
                    } else if use_ld {
                        unsafe inflate_fastloop_ld(&mut st, in_fast_end, out_base, out_fast_end, ll_ptr, ll_mask, d_ptr)
                    } else {
                        unsafe inflate_fastloop(&mut st, in_fast_end, out_base, out_fast_end, ll_ptr, ll_mask, d_ptr)
                    };
                    in_ptr = st.in_ptr;
                    bitbuf = st.bitbuf;
                    bitsleft = st.bitsleft;
                    written = st.out_ptr as usize - out_base as usize;
                    unsafe out.set_len(out_start + written);

                    if status == FAST_EOB {
                        block_done = true;
                        break;
                    }
                    if status == FAST_ERR_CORRUPT {
                        let off = in_ptr as usize - in_base as usize;
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                    }
                    // If we stopped solely because output capacity ran low or crossed 32K threshold, re-enter fastloop.
                    if in_ptr < in_fast_end && (limits.max_output_size == 0 || limits.max_output_size - written > FAST_OUT_SLACK) && (out.capacity() - (out_start + written) > FAST_OUT_SLACK || in_end as usize - in_ptr as usize >= 128) {
                        continue;
                    }
                }

                // Exact bounded generic loop for input tail or tight output limits.
                while !block_done {
                    while bitsleft <= 55 && in_ptr < in_end {
                        bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                        in_ptr = unsafe {
                            in_ptr + 1
                        };
                        bitsleft += 8;
                    }
                    if bitsleft == 0 {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                    }
                    let mut entry = unsafe *(ll_ptr + (bitbuf & ll_mask) as usize);
                    let mut extra_shift: u32 = 0;

                    if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                        let lit_cnt = (entry >> 6 & 3) as usize;
                        if lit_cnt >= 2 {
                            let cw_all = entry & 0x1F;
                            if bitsleft >= cw_all && !limits.exceeds(written + lit_cnt) {
                                bitbuf >>= cw_all;
                                bitsleft -= cw_all;
                                out.push((entry >> 8) as u8);
                                out.push((entry >> 16) as u8);
                                if lit_cnt == 3 {
                                    out.push((entry >> 24 & 0x7F) as u8);
                                }
                                written += lit_cnt;
                                continue;
                            }
                            let b0 = (entry >> 8 & 0xFF) as usize;
                            let cw1: u32 = if btype == 1 {
                                if b0 < 144 {
                                    8u32
                                } else {
                                    9u32
                                }
                            } else {
                                code_lens[b0]
                            };
                            if bitsleft < cw1 {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 900001));
                            }
                            bitbuf >>= cw1;
                            bitsleft -= cw1;
                            if limits.exceeds(written + 1) {
                                return Err(
                                    cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, written + 1),
                                );
                            }
                            out.push(b0 as u8);
                            written += 1;
                            continue;
                        }
                        let cw = entry & 0x1F;
                        if bitsleft < cw {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 900002));
                        }
                        bitbuf >>= cw;
                        bitsleft -= cw;
                        if limits.exceeds(written + 1) {
                            return Err(
                                cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, written + 1),
                            );
                        }
                        out.push((entry >> 8) as u8);
                        written += 1;
                        continue;
                    }

                    if (entry & tbl::HUFFDEC_EXCEPTIONAL) != 0 {
                        if (entry & tbl::HUFFDEC_SUBTABLE_PTR) != 0 {
                            let sub_shift = entry & 0x1F;
                            if bitsleft <= sub_shift {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 900003));
                            }
                            let sub_bits = entry >> 6 & 0xF;
                            let sub_off = (entry >> 16) as usize;
                            let sub_mask = (1usize << sub_bits as usize).wrapping_sub(1);
                            entry = unsafe *(ll_ptr + sub_off + ((bitbuf >> sub_shift) as usize & sub_mask));
                            extra_shift = sub_shift;

                            if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                                let cw = extra_shift + (entry & 0x1F);
                                if bitsleft < cw {
                                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                                }
                                bitbuf >>= cw;
                                bitsleft -= cw;
                                if limits.exceeds(written + 1) {
                                    return Err(
                                        cerr::CompressError::new(
                                            cerr::CompressErrorKind::OutputLimitExceeded,
                                            written + 1,
                                        ),
                                    );
                                }
                                out.push((entry >> 8) as u8);
                                written += 1;
                                continue;
                            }
                            if (entry & tbl::HUFFDEC_EXCEPTIONAL) != 0 {
                                let cw = extra_shift + (entry & 0x1F);
                                if bitsleft < cw {
                                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                                }
                                if (entry & tbl::HUFFDEC_INVALID) != 0 {
                                    let off = in_ptr as usize - in_base as usize;
                                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                                }
                                bitbuf >>= cw;
                                bitsleft -= cw;
                                block_done = true;
                                break;
                            }
                        } else {
                            let cw = entry & 0x1F;
                            if bitsleft < cw {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                            }
                            if (entry & tbl::HUFFDEC_INVALID) != 0 {
                                let off = in_ptr as usize - in_base as usize;
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                            }
                            bitbuf >>= cw;
                            bitsleft -= cw;
                            block_done = true;
                            break;
                        }
                    }

                    // Length entry (either packed `HUFFDEC_LEN_DIST`, root, subliteral+length, or subtable).
                    let l_total = extra_shift + (entry & 0x1F);
                    if bitsleft < l_total {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 900004));
                    }
                    if extra_shift == 0 && (entry & tbl::HUFFDEC_LEN_DIST) != 0 {
                        let saved_l = bitbuf;
                        bitbuf >>= l_total;
                        bitsleft -= l_total;
                        let length = (entry >> 16 & 0x1FF) as usize;
                        let d_base: u32 = tbl::DIST_BASE[(entry >> 26 & 0x1F) as usize];
                        let d_mask = (1u32 << (entry & 31)).wrapping_sub(1);
                        let d_cw = entry >> 6 & 0xF;
                        let dist = d_base.wrapping_add((saved_l as u32 & d_mask) >> d_cw) as usize;
                        if dist > written {
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                        if limits.exceeds(written + length) {
                            return Err(
                                cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, written + length),
                            );
                        }
                        out.reserve(length);
                        unsafe {
                            lz::copy_match_exact(out.as_mut_ptr() + out_start + written, dist, length);
                            written += length;
                            out.set_len(out_start + written);
                        }
                        continue;
                    }
                    if extra_shift == 0 && (entry & tbl::HUFFDEC_SUBLITERAL) != 0 {
                        if limits.exceeds(written + 1) {
                            return Err(
                                cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, written + 1),
                            );
                        }
                        out.push((entry >> 23) as u8);
                        written += 1;
                    }
                    let saved_l = bitbuf >> extra_shift;
                    bitbuf >>= l_total;
                    bitsleft -= l_total;
                    let l_mask = (1u32 << (entry & 31)).wrapping_sub(1);
                    let l_cw = entry >> 6 & 0xF;
                    let base_mask = if extra_shift == 0 && (entry & tbl::HUFFDEC_SUBLITERAL) != 0 {
                        0x7Fu32
                    } else {
                        0x1FFu32
                    };
                    let length = (entry >> 16 & base_mask).wrapping_add((saved_l as u32 & l_mask) >> l_cw) as usize;

                    // Refill before decoding distance.
                    while bitsleft <= 55 && in_ptr < in_end {
                        bitbuf |= (unsafe *in_ptr) as u64 << bitsleft;
                        in_ptr = unsafe {
                            in_ptr + 1
                        };
                        bitsleft += 8;
                    }
                    if bitsleft == 0 {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                    }
                    let mut d_entry: u32 = unsafe *(d_ptr + (bitbuf & tbl::DIST_TABLEMASK) as usize);
                    let mut d_extra_shift: u32 = 0;
                    if (d_entry & tbl::HUFFDEC_EXCEPTIONAL) != 0 {
                        if (d_entry & tbl::HUFFDEC_SUBTABLE_PTR) == 0 {
                            let cw = d_entry & 0x1F;
                            if bitsleft < cw {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                            }
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                        let sub_shift = d_entry & 0x1F;
                        if bitsleft <= sub_shift {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                        }
                        let sub_bits = (d_entry >> 6 & 0xF) as usize;
                        let sub_off = (d_entry >> 16) as usize;
                        let sub_mask = (1usize << sub_bits).wrapping_sub(1);
                        d_entry = unsafe *(d_ptr + sub_off + ((bitbuf >> sub_shift) as usize & sub_mask));
                        d_extra_shift = sub_shift;
                        if (d_entry & tbl::HUFFDEC_EXCEPTIONAL) != 0 {
                            let cw = d_extra_shift + (d_entry & 0x1F);
                            if bitsleft < cw {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                            }
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                    }

                    let d_total = d_extra_shift + (d_entry & 0x1F);
                    if bitsleft < d_total {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                    }
                    let saved_d = bitbuf >> d_extra_shift;
                    bitbuf >>= d_total;
                    bitsleft -= d_total;
                    let d_mask = (1u32 << (d_entry & 31)).wrapping_sub(1);
                    let d_cw = d_entry >> 6 & 0xF;
                    let dist = (d_entry >> 16).wrapping_add((saved_d as u32 & d_mask) >> d_cw) as usize;

                    if dist > written {
                        let off = in_ptr as usize - in_base as usize;
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                    }
                    if limits.exceeds(written + length) {
                        return Err(
                            cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, written + length),
                        );
                    }
                    out.reserve(length);
                    unsafe {
                        lz::copy_match_exact(out.as_mut_ptr() + out_start + written, dist, length);
                        written += length;
                        out.set_len(out_start + written);
                    }
                }
            }
        }

        // Rewind unread whole bytes remaining in `bitbuf`; final padding bits (< 8) are discarded.
        let unread_bytes = (bitsleft >> 3) as usize;
        let consumed = in_ptr as usize - in_base as usize - unread_bytes;
        return Ok((consumed, written));
    }
}

/// Decompress raw RFC 1951 DEFLATE bytes `src` using [`cerr::DecodeLimits::default_limits`].
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, or over-limit streams.
pub fn decompress(src: []u8) Result<Vector<u8>, cerr::CompressError> {
    let mut dec = InflateDecompressor::new();
    return dec.decompress(src);
}

/// Decompress raw RFC 1951 DEFLATE bytes `src` enforcing `limits`.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, or over-limit streams.
pub fn decompress_with(src: []u8, limits: cerr::DecodeLimits) Result<Vector<u8>, cerr::CompressError> {
    let mut dec = InflateDecompressor::new();
    return dec.decompress_with(src, limits);
}

/// Decompress raw RFC 1951 DEFLATE bytes `src` into `out`, returning bytes written.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, or over-limit streams.
pub fn decompress_into(src: []u8, out: &mut Vector<u8>, limits: cerr::DecodeLimits) Result<usize, cerr::CompressError> {
    let mut dec = InflateDecompressor::new();
    return dec.decompress_into(src, out, limits);
}

/// Decompress a raw RFC 1951 DEFLATE stream prefix from `src` into `out`, returning
/// `(bytes_consumed, bytes_written)` so wrappers (`zlib`, `gzip`) can validate trailers.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, or over-limit streams.
pub fn decompress_prefix(src: []u8, out: &mut Vector<u8>, limits: cerr::DecodeLimits) Result<
    (usize, usize),
    cerr::CompressError
> {
    let mut dec = InflateDecompressor::new();
    return dec.decompress_prefix(src, out, limits);
}
