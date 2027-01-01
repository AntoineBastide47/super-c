// High-speed RFC 1951 DEFLATE decompressor with libdeflate-style packed Huffman tables.
// Uses a 64-bit LSB bit-buffer with branchless single-load refill, a double/triple-literal
// pure-leaf fastloop, and SIMD overlapping match copies (`std::compress::lz::copy_match_wild`).
// Strictly validates all RFC 1951 invariants and enforces `DecodeLimits` with zero steady-state allocs.
import std::compress::deflate::tables as tbl;
import std::compress::error as cerr;
import std::compress::lz as lz;
import std::mem::ptr;

const FAST_NEED_SLOW: u32 = 0;
const FAST_EOB: u32 = 1;
const FAST_ERR_CORRUPT: u32 = 2;

// Minimum input and output slack required to stay in the branchless fastloop:
// input needs >= 32 B (up to four 8-byte unaligned loads); output needs >= 320 B
// (up to 8 packed literals + max 258 B match + 32 B wild-copy overshoot + margin).
const FAST_IN_SLACK: usize = 32;
const FAST_OUT_SLACK: usize = 320;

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
unsafe const fn write_le_u16(p: *mut u8, v: u16) {
    let x = if ENDIAN == Endian::Big {
        v.swap_bytes()
    } else {
        v
    };
    ptr::write_unaligned::<u16>(p, x);
}

@noinline
unsafe const fn copy_match_wild_exit(dst: *mut u8, dist: usize, length: usize) {
    lz::copy_match_wild(dst, dist, length);
}

// Mutable cursor state handed to/from the pure-leaf `inflate_fastloop`.
struct FastState {
    in_ptr: *const u8,
    out_ptr: *mut u8,
    bitbuf: u64,
    bitsleft: u32,
}

// Pure-leaf hot DEFLATE inflate loop with zero function calls inside the loop body.
// Caller guarantees: `in_fast_end <= in_end - 16`, `out_fast_end <= out_cap_end - 304`,
// and `out_base <= state.out_ptr`.
@noinline
unsafe const fn inflate_fastloop(
    state: &mut FastState,
    in_fast_end: *const u8,
    out_base: *const u8,
    out_fast_end: *mut u8,
    ll_tbl: *const u32,
    d_tbl: *const u64,
) u32 {
    let mut in_ptr = state.in_ptr;
    let mut out_ptr = state.out_ptr;
    let mut bitbuf = state.bitbuf;
    let mut bitsleft = state.bitsleft;
    let mut status: u32 = FAST_NEED_SLOW;

    if likely(in_ptr <= in_fast_end && out_ptr <= out_fast_end) {
        // Initial branchless 64-bit LSB refill + prefetch of first root litlen entry.
        // Inside the loop, `bitsleft` is tracked modulo 64 (bits `0..=5` hold exact `bitsleft`),
        // and every decode table entry has bit 5 = 0 so bits `0..=5` hold exact `total_bits`.
        bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
        in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
        bitsleft |= 56;
        let mut entry = *(ll_tbl + (bitbuf & tbl::LITLEN_TABLEMASK) as usize);

        loop {
            // Unrolled 4-slot branchless 1-or-2 literal fast path (decodes up to 8 literals per
            // refill with `LITLEN_TABLEBITS = 11`).
            // Bit budget proof (`bitsleft >= 56` on entry):
            // - 0..2 lit slots (<=22b) + baked len (<=11b) + root dist (<=22b) = 55 <= 56 (ZERO refill!)
            // - 3 lit slots (<=33b) + next is match: refill once right before length decode.
            // - 4 lit slots (<=44b <= 56): emit 4 slots (up to 8 bytes), then refill and continue!
            if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                bitbuf >>= entry & 63;
                bitsleft = bitsleft.wrapping_sub(entry);
                write_le_u16(out_ptr, (entry >> 8) as u16);
                out_ptr = out_ptr + (entry >> 6 & 3) as usize;

                entry = *(ll_tbl + (bitbuf & tbl::LITLEN_TABLEMASK) as usize);
                if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                    bitbuf >>= entry & 63;
                    bitsleft = bitsleft.wrapping_sub(entry);
                    write_le_u16(out_ptr, (entry >> 8) as u16);
                    out_ptr = out_ptr + (entry >> 6 & 3) as usize;

                    // 2 literal slots consumed (<= 22b, >= 34b remain >= LITLEN_TABLEBITS):
                    // issue the next `ll_tbl` load BEFORE refill so `lsl+orr` leaves the critical path!
                    entry = *(ll_tbl + (bitbuf & tbl::LITLEN_TABLEMASK) as usize);
                    if unlikely(in_ptr > in_fast_end || out_ptr > out_fast_end) {
                        break;
                    }
                    bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                    in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                    bitsleft |= 56;
                    continue;
                }
            }

            let mut length: usize = 0;
            if likely((entry & tbl::HUFFDEC_EXCEPTIONAL) == 0) {
                bitbuf >>= entry & 63;
                bitsleft = bitsleft.wrapping_sub(entry);
                length = (entry >> 16) as usize;
            } else {
                bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                bitsleft |= 56;

                if (entry & tbl::HUFFDEC_LENGTH_EXTRA) != 0 {
                    let saved_l = bitbuf;
                    bitbuf >>= entry & 63;
                    bitsleft = bitsleft.wrapping_sub(entry);
                    let l_cw = entry >> 6 & 0xF;
                    let l_extra = entry >> 10 & 0x7;
                    let l_mask = (1u32 << l_extra).wrapping_sub(1);
                    length = (entry >> 16 & 0x1FF).wrapping_add((saved_l >> l_cw) as u32 & l_mask) as usize;
                } else if (entry & tbl::HUFFDEC_SUBTABLE_PTR) != 0 {
                    let sub_bits = entry >> 6 & 0xF;
                    let sub_off = (entry >> 16) as usize;
                    bitbuf >>= entry & 63;
                    bitsleft = bitsleft.wrapping_sub(entry);
                    let sub_mask = (1usize << sub_bits as usize).wrapping_sub(1);
                    entry = *(ll_tbl + sub_off.wrapping_add(bitbuf as usize & sub_mask));
                    if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                        bitbuf >>= entry & 63;
                        bitsleft = bitsleft.wrapping_sub(entry);
                        *out_ptr = (entry >> 8) as u8;
                        out_ptr = out_ptr + 1;
                        if unlikely(in_ptr > in_fast_end || out_ptr > out_fast_end) {
                            break;
                        }
                        bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                        in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                        bitsleft |= 56;
                        entry = *(ll_tbl + (bitbuf & tbl::LITLEN_TABLEMASK) as usize);
                        continue;
                    }
                    if unlikely((entry & tbl::HUFFDEC_EXCEPTIONAL) != 0) {
                        if unlikely((entry & tbl::HUFFDEC_INVALID) != 0) {
                            status = FAST_ERR_CORRUPT;
                            break;
                        }
                        bitbuf >>= entry & 63;
                        bitsleft = bitsleft.wrapping_sub(entry);
                        status = FAST_EOB;
                        break;
                    }
                    let saved_l = bitbuf;
                    bitbuf >>= entry & 63;
                    bitsleft = bitsleft.wrapping_sub(entry);
                    let l_cw = entry >> 6 & 0xF;
                    let l_extra = entry >> 10 & 0x7;
                    let l_mask = (1u32 << l_extra).wrapping_sub(1);
                    length = (entry >> 16 & 0x1FF).wrapping_add((saved_l >> l_cw) as u32 & l_mask) as usize;
                } else {
                    if unlikely((entry & tbl::HUFFDEC_INVALID) != 0) {
                        status = FAST_ERR_CORRUPT;
                        break;
                    }
                    bitbuf >>= entry & 63;
                    bitsleft = bitsleft.wrapping_sub(entry);
                    status = FAST_EOB;
                    break;
                }
            }

            // Decode match distance using 64-bit table with precomputed extra-bit mask in bits 32..47.
            let mut d_entry: u64 = *(d_tbl + (bitbuf & tbl::DIST_TABLEMASK) as usize);
            if unlikely((d_entry & tbl::HUFFDEC_EXCEPTIONAL as u64) != 0) {
                if unlikely((d_entry & tbl::HUFFDEC_SUBTABLE_PTR as u64) == 0) {
                    status = FAST_ERR_CORRUPT;
                    break;
                }
                bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
                in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
                bitsleft |= 56;
                let sub_bits = (d_entry >> 6 & 0xF) as usize;
                let sub_off = (d_entry >> 16 & 0xFFFF) as usize;
                bitbuf >>= d_entry as u32 & 63;
                bitsleft = bitsleft.wrapping_sub(d_entry as u32);
                let sub_mask = (1usize << sub_bits).wrapping_sub(1);
                d_entry = *(d_tbl + sub_off.wrapping_add(bitbuf as usize & sub_mask));
                if unlikely((d_entry & tbl::HUFFDEC_EXCEPTIONAL as u64) != 0) {
                    status = FAST_ERR_CORRUPT;
                    break;
                }
            }

            let saved_d = bitbuf;
            bitbuf >>= d_entry as u32 & 63;
            bitsleft = bitsleft.wrapping_sub(d_entry as u32);
            // Invariant: `bitsleft >= 45` before match -> `>= 12 >= LITLEN_TABLEBITS` remain here.
            // Issue the next litlen table load BEFORE refill so `lsl+orr` leaves the critical path!
            entry = *(ll_tbl + (bitbuf & tbl::LITLEN_TABLEMASK) as usize);
            let d_cw = (d_entry >> 6 & 0xF) as u32;
            let dist = (d_entry >> 16 & 0xFFFF).wrapping_add(saved_d >> d_cw & d_entry >> 32) as usize;

            let cur_out_len = (out_ptr as usize).wrapping_sub(out_base as usize);
            if unlikely(dist > cur_out_len) {
                status = FAST_ERR_CORRUPT;
                break;
            }

            // Refill bitbuf in parallel with the already-issued `ll_tbl` load and match copy.
            let next_out = out_ptr + length;
            if unlikely(in_ptr > in_fast_end || next_out > out_fast_end) {
                copy_match_wild_exit(out_ptr, dist, length);
                out_ptr = next_out;
                break;
            }
            bitbuf |= read_le_u64(in_ptr) << (bitsleft & 63);
            in_ptr = in_ptr + (~bitsleft >> 3 & 7) as usize;
            bitsleft |= 56;
            lz::copy_match_wild_32(out_ptr, dist, length);
            out_ptr = next_out;
        }
    }

    // Restore exact `0..=63` `bitsleft` and clear peek-ahead bits above `bitsleft`.
    bitsleft &= 63;
    bitbuf &= (1u64 << bitsleft).wrapping_sub(1);
    state.in_ptr = in_ptr;
    state.out_ptr = out_ptr;
    state.bitbuf = bitbuf;
    state.bitsleft = bitsleft;
    return status;
}

// Fast specialized builder for the tiny 19-symbol, 7-bit precode table (avoids 2.5 KiB stack init).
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
    let mut offsets: [usize; 8] = [0; 8];
    let mut total: usize = 0;
    for l in 1..max_len + 1 {
        offsets[l] = total;
        total += count[l] as usize;
    }
    let mut sorted_syms: [u8; 19] = [0; 19];
    let mut sorted_lens: [u8; 19] = [0; 19];
    for sym in 0..tbl::NUM_PRECODE_SYMS {
        let l = lens[sym] as usize;
        if l != 0 {
            let pos = offsets[l];
            offsets[l] = pos + 1;
            sorted_syms[pos] = sym as u8;
            sorted_lens[pos] = l as u8;
        }
    }
    let tbl_p = table.as_mut_ptr();
    let root_size = 1usize << tbl::PRECODE_TABLEBITS;
    let mut code: u32 = 0;
    let mut prev_len: usize = 0;
    unsafe {
        for i in 0..total {
            let l = sorted_lens[i] as usize;
            if l > prev_len {
                code <<= (l - prev_len) as u32;
                prev_len = l;
            }
            let rev = tbl::bitrev(code, l as u32) as usize;
            code = code.wrapping_add(1);
            let entry = sorted_syms[i] as u32 << 16 | l as u32;
            let step = 1usize << l;
            let mut idx = rev;
            while idx < root_size {
                *(tbl_p + idx) = entry;
                idx = idx.wrapping_add(step);
            }
        }
    }
    return true;
}

// Build a canonical Huffman decode table (`kind`: 0 = precode, 1 = litlen, 2 = dist).
// Returns `false` if the code-length distribution violates RFC 1951 (over-subscribed, illegal
// incomplete tree, or missing EOB symbol 256 for litlen).
const fn build_decode_table(
    lens: []u8,
    num_syms: usize,
    table_bits: usize,
    max_bits: usize,
    table: []mut u32,
    kind: u32,
) bool {
    let mut count: [u32; 16] = [0; 16];
    for i in 0..num_syms {
        let l = lens[i] as usize;
        if l > max_bits {
            return false;
        }
        count[l] = count[l].wrapping_add(1);
    }

    let mut max_len: usize = max_bits;
    while max_len > 0 && count[max_len] == 0 {
        max_len -= 1;
    }

    let root_size = 1usize << table_bits;
    if table.len() < root_size {
        return false;
    }
    let tbl_p = table.as_mut_ptr();
    let invalid_entry = tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_INVALID | 1;

    if max_len == 0 {
        if kind == 2 {
            // Empty distance tree is valid if the block contains no matches.
            unsafe {
                for i in 0..root_size {
                    *(tbl_p + i) = invalid_entry;
                }
            }
            return true;
        }
        return false;
    }

    if kind == 1 && (num_syms <= 256 || lens[256] == 0) {
        return false;
    }

    // Check Kraft inequality for completeness / over-subscription.
    let mut left: i32 = 1;
    for l in 1..max_bits + 1 {
        left = (left << 1) - count[l] as i32;
        if left < 0 {
            return false;
        }
    }
    if left > 0 {
        // RFC 1951 / zlib allow a 1-symbol tree of length 1 for litlen/dist, never for precode.
        if kind == 0 || max_len != 1 || count[1] != 1 {
            return false;
        }
        let mut only_sym: usize = 0;
        for i in 0..num_syms {
            if lens[i] == 1 {
                only_sym = i;
                break;
            }
        }
        let entry = if only_sym >= 257 && only_sym <= 285 {
            tbl::make_litlen_entry(only_sym, 1) | tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_LENGTH_EXTRA
        } else {
            tbl::make_litlen_entry(only_sym, 1)
        };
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

    // Sort active symbols by `(len, sym)` via counting sort.
    let mut offsets: [usize; 16] = [0; 16];
    let mut total: usize = 0;
    for l in 1..max_len + 1 {
        offsets[l] = total;
        total += count[l] as usize;
    }
    let mut sorted_syms: [u16; 288] = [0; 288];
    let mut sorted_lens: [u8; 288] = [0; 288];
    for sym in 0..num_syms {
        let l = lens[sym] as usize;
        if l != 0 {
            let pos = offsets[l];
            offsets[l] = pos + 1;
            sorted_syms[pos] = sym as u16;
            sorted_lens[pos] = l as u8;
        }
    }

    // Compute canonical MSB-first codes for each sorted symbol.
    let mut sorted_codes: [u16; 288] = [0; 288];
    let mut code: u32 = 0;
    let mut prev_len: usize = 0;
    for i in 0..total {
        let l = sorted_lens[i] as usize;
        if l > prev_len {
            code <<= (l - prev_len) as u32;
            prev_len = l;
        }
        sorted_codes[i] = code as u16;
        code = code.wrapping_add(1);
    }

    let min_len = sorted_lens[0] as usize;
    let pair_max_l = if table_bits > min_len {
        table_bits - min_len
    } else {
        0usize
    };

    // Fill root table entries (`len <= table_bits`), collecting only short literals that can pair.
    let mut short_sym: [u8; 256] = [0; 256];
    let mut short_len: [u8; 256] = [0; 256];
    let mut short_rev: [u16; 256] = [0; 256];
    let mut n_short: usize = 0;

    let mut i: usize = 0;
    unsafe {
        while i < total && sorted_lens[i] as usize <= table_bits {
            let sym = sorted_syms[i] as usize;
            let l: u32 = sorted_lens[i];
            let c: u32 = sorted_codes[i];
            let rev = tbl::bitrev(c, l) as usize;
            if kind == 1 && sym >= 257 && sym <= 285 {
                let idx0 = sym - 257;
                let extra: u32 = tbl::LEN_EXTRA[idx0];
                let base: u32 = tbl::LEN_BASE[idx0];
                if l.wrapping_add(extra) <= table_bits as u32 {
                    let total_b = l.wrapping_add(extra);
                    let step = 1usize << total_b as usize;
                    let n_ev = 1usize << extra as usize;
                    for ev in 0..n_ev {
                        let entry = base.wrapping_add(ev as u32) << 16 | total_b;
                        let mut idx = rev | ev << l as usize;
                        while idx < root_size {
                            *(tbl_p + idx) = entry;
                            idx = idx.wrapping_add(step);
                        }
                    }
                } else {
                    let entry = tbl::make_litlen_entry(sym, l) | tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_LENGTH_EXTRA;
                    let step = 1usize << l as usize;
                    let mut idx = rev;
                    while idx < root_size {
                        *(tbl_p + idx) = entry;
                        idx = idx.wrapping_add(step);
                    }
                }
            } else {
                let entry = if kind == 0 {
                    sym as u32 << 16 | l
                } else {
                    if sym < 256 && l as usize <= pair_max_l {
                        short_sym[n_short] = sym as u8;
                        short_len[n_short] = l as u8;
                        short_rev[n_short] = rev as u16;
                        n_short += 1;
                    }
                    tbl::make_litlen_entry(sym, l)
                };
                let step = 1usize << l as usize;
                let mut idx = rev;
                if step <= root_size >> 2 {
                    let step2 = step << 1;
                    let step3 = step2.wrapping_add(step);
                    let step4 = step << 2;
                    while idx < root_size {
                        *(tbl_p + idx) = entry;
                        *(tbl_p + idx.wrapping_add(step)) = entry;
                        *(tbl_p + idx.wrapping_add(step2)) = entry;
                        *(tbl_p + idx.wrapping_add(step3)) = entry;
                        idx = idx.wrapping_add(step4);
                    }
                } else {
                    while idx < root_size {
                        *(tbl_p + idx) = entry;
                        idx = idx.wrapping_add(step);
                    }
                }
            }
            i += 1;
        }

        // Pack pairs of short literals (`l1 + l2 <= table_bits`) directly into root slots.
        // Total writes across all pairs are bounded by `root_size` via the Kraft inequality.
        if kind == 1 && n_short >= 2 {
            let min_l = short_len[0] as usize;
            for a in 0..n_short {
                let l1 = short_len[a] as usize;
                if l1 + min_l > table_bits {
                    break;
                }
                let s1 = short_sym[a] as usize;
                let r1 = short_rev[a] as usize;
                for b in 0..n_short {
                    let l2 = short_len[b] as usize;
                    let tot = l1 + l2;
                    if tot > table_bits {
                        break;
                    }
                    let s2 = short_sym[b] as usize;
                    let r2 = short_rev[b] as usize;
                    let entry = tbl::make_litlen_pair_entry(s1, l1 as u32, s2, l2 as u32);
                    let idx0 = r1 | r2 << l1;
                    if tot == table_bits {
                        *(tbl_p + idx0) = entry;
                    } else {
                        let step = 1usize << tot;
                        let mut idx = idx0;
                        while idx < root_size {
                            *(tbl_p + idx) = entry;
                            idx = idx.wrapping_add(step);
                        }
                    }
                }
            }
        }

        // Fill subtables for codes longer than `table_bits`.
        let mut next_sub = root_size;
        while i < total {
            let first_len = sorted_lens[i] as usize;
            let first_code: u32 = sorted_codes[i];
            let prefix = first_code >> (first_len - table_bits) as u32;

            // Find end of contiguous prefix group.
            let mut j = i + 1;
            while j < total {
                let jl = sorted_lens[j] as usize;
                let jc: u32 = sorted_codes[j];
                if jc >> (jl - table_bits) as u32 != prefix {
                    break;
                }
                j += 1;
            }

            let max_sub_len: usize = sorted_lens[j - 1] as usize - table_bits;
            let sub_size = 1usize << max_sub_len;
            if next_sub + sub_size > table.len() {
                return false;
            }
            let sub_start = next_sub;
            next_sub += sub_size;

            let rev_prefix = tbl::bitrev(prefix, table_bits as u32) as usize;
            *(tbl_p + rev_prefix) = tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_SUBTABLE_PTR | sub_start as u32 << 16 | max_sub_len as u32 << 6 | table_bits as u32;

            for k in i..j {
                let sym = sorted_syms[k] as usize;
                let sub_len: u32 = (sorted_lens[k] as usize - table_bits) as u32;
                let c: u32 = sorted_codes[k];
                let sub_code = c & (1u32 << sub_len).wrapping_sub(1);
                let sub_rev = tbl::bitrev(sub_code, sub_len) as usize;
                let entry = tbl::make_litlen_entry(sym, sub_len);
                let step = 1usize << sub_len as usize;
                let mut idx = sub_rev;
                while idx < sub_size {
                    *(tbl_p + sub_start.wrapping_add(idx)) = entry;
                    idx = idx.wrapping_add(step);
                }
            }
            i = j;
        }
    }

    return true;
}

// Build a 64-bit canonical Huffman distance decode table with precomputed extra-bit masks.
const fn build_dist_table(lens: []u8, num_syms: usize, table_bits: usize, max_bits: usize, table: []mut u64) bool {
    let mut count: [u32; 16] = [0; 16];
    for i in 0..num_syms {
        let l = lens[i] as usize;
        if l > max_bits {
            return false;
        }
        count[l] = count[l].wrapping_add(1);
    }

    let mut max_len: usize = max_bits;
    while max_len > 0 && count[max_len] == 0 {
        max_len -= 1;
    }

    let root_size = 1usize << table_bits;
    if table.len() < root_size {
        return false;
    }
    let tbl_p = table.as_mut_ptr();
    let invalid_entry = (tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_INVALID | 1) as u64;

    if max_len == 0 {
        unsafe {
            for i in 0..root_size {
                *(tbl_p + i) = invalid_entry;
            }
        }
        return true;
    }

    let mut left: i32 = 1;
    for l in 1..max_bits + 1 {
        left = (left << 1) - count[l] as i32;
        if left < 0 {
            return false;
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

    let mut offsets: [usize; 16] = [0; 16];
    let mut total: usize = 0;
    for l in 1..max_len + 1 {
        offsets[l] = total;
        total += count[l] as usize;
    }
    let mut sorted_syms: [u16; 32] = [0; 32];
    let mut sorted_lens: [u8; 32] = [0; 32];
    for sym in 0..num_syms {
        let l = lens[sym] as usize;
        if l != 0 {
            let pos = offsets[l];
            offsets[l] = pos + 1;
            sorted_syms[pos] = sym as u16;
            sorted_lens[pos] = l as u8;
        }
    }

    let mut sorted_codes: [u16; 32] = [0; 32];
    let mut code: u32 = 0;
    let mut prev_len: usize = 0;
    for i in 0..total {
        let l = sorted_lens[i] as usize;
        if l > prev_len {
            code <<= (l - prev_len) as u32;
            prev_len = l;
        }
        sorted_codes[i] = code as u16;
        code = code.wrapping_add(1);
    }

    let mut i: usize = 0;
    unsafe {
        while i < total && sorted_lens[i] as usize <= table_bits {
            let sym = sorted_syms[i] as usize;
            let l: u32 = sorted_lens[i];
            let c: u32 = sorted_codes[i];
            let rev = tbl::bitrev(c, l) as usize;
            let entry = tbl::make_dist_entry(sym, l);
            let step = 1usize << l as usize;
            let mut idx = rev;
            let step4 = step << 2;
            if step4 <= root_size {
                let s2 = step << 1;
                let s3 = step.wrapping_add(s2);
                let lim = root_size.wrapping_sub(step4);
                while idx <= lim {
                    *(tbl_p + idx) = entry;
                    *(tbl_p + idx.wrapping_add(step)) = entry;
                    *(tbl_p + idx.wrapping_add(s2)) = entry;
                    *(tbl_p + idx.wrapping_add(s3)) = entry;
                    idx = idx.wrapping_add(step4);
                }
            }
            while idx < root_size {
                *(tbl_p + idx) = entry;
                idx = idx.wrapping_add(step);
            }
            i += 1;
        }

        let mut next_sub = root_size;
        while i < total {
            let first_len = sorted_lens[i] as usize;
            let first_code: u32 = sorted_codes[i];
            let prefix = first_code >> (first_len - table_bits) as u32;

            let mut j = i + 1;
            while j < total {
                let jl = sorted_lens[j] as usize;
                let jc: u32 = sorted_codes[j];
                if jc >> (jl - table_bits) as u32 != prefix {
                    break;
                }
                j += 1;
            }

            let max_sub_len: usize = sorted_lens[j - 1] as usize - table_bits;
            let sub_size = 1usize << max_sub_len;
            if next_sub + sub_size > table.len() {
                return false;
            }
            let sub_start = next_sub;
            next_sub += sub_size;

            let rev_prefix = tbl::bitrev(prefix, table_bits as u32) as usize;
            *(tbl_p + rev_prefix) = tbl::HUFFDEC_EXCEPTIONAL | tbl::HUFFDEC_SUBTABLE_PTR | sub_start as u32 << 16 | max_sub_len as u32 << 6 | table_bits as u32;

            for k in i..j {
                let sym = sorted_syms[k] as usize;
                let sub_len: u32 = (sorted_lens[k] as usize - table_bits) as u32;
                let c: u32 = sorted_codes[k];
                let sub_code = c & (1u32 << sub_len).wrapping_sub(1);
                let sub_rev = tbl::bitrev(sub_code, sub_len) as usize;
                let entry = tbl::make_dist_entry(sym, sub_len);
                let step = 1usize << sub_len as usize;
                let mut idx = sub_rev;
                while idx < sub_size {
                    *(tbl_p + sub_start.wrapping_add(idx)) = entry;
                    idx = idx.wrapping_add(step);
                }
            }
            i = j;
        }
    }

    return true;
}

/// Reusable RFC 1951 DEFLATE decompressor holding pre-allocated Huffman decode tables.
///
/// Reusing one [`InflateDecompressor`] across calls avoids heap allocation for decode tables.
pub struct InflateDecompressor {
    litlen_table: Vector<u32>,
    dist_table: Vector<u64>,
    precode_table: Vector<u32>,
}

extend InflateDecompressor {
    /// Create a reusable [`InflateDecompressor`] with pre-sized Huffman decode tables.
    pub fn new() InflateDecompressor {
        let mut ll = Vector::<u32>::with_capacity(tbl::LITLEN_ENOUGH);
        ll.resize_default(tbl::LITLEN_ENOUGH);
        let mut dt = Vector::<u64>::with_capacity(tbl::DIST_ENOUGH);
        dt.resize_default(tbl::DIST_ENOUGH);
        let mut pt = Vector::<u32>::with_capacity(128);
        pt.resize_default(128);
        return InflateDecompressor { litlen_table: ll, dist_table: dt, precode_table: pt };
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
            let mut d_ptr: *const u64 = &tbl::FIXED_DIST_TABLE[0];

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

                if !build_precode_table(precode_lens, &mut self.precode_table) {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }

                let total_lens = hlit + hdist;
                let mut code_lens: [u8; 316] = [0; 316];
                let mut idx: usize = 0;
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

                if !build_decode_table(
                    code_lens[0..hlit],
                    hlit,
                    tbl::LITLEN_TABLEBITS,
                    tbl::MAX_CODEWORD_LEN,
                    &mut self.litlen_table,
                    1,
                ) {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }
                if !build_dist_table(
                    code_lens[hlit..total_lens],
                    hdist,
                    tbl::DIST_TABLEBITS,
                    tbl::MAX_CODEWORD_LEN,
                    &mut self.dist_table,
                ) {
                    let off = in_ptr as usize - in_base as usize;
                    return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                }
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

                if in_rem >= FAST_IN_SLACK && max_allowed_left > FAST_OUT_SLACK {
                    // Ensure generous writable slack so `inflate_fastloop` runs long uninterrupted bursts.
                    let avail_cap = out.capacity() - (out_start + written);
                    if avail_cap < FAST_OUT_SLACK + 1024 {
                        let mut grow = out.capacity();
                        if grow < 4096 {
                            grow = 4096;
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
                    let status = unsafe inflate_fastloop(&mut st, in_fast_end, out_base, out_fast_end, ll_ptr, d_ptr);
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
                    // If we stopped solely because output capacity ran low, grow and re-enter fastloop.
                    if in_ptr <= in_fast_end && (limits.max_output_size == 0 || limits.max_output_size - written > FAST_OUT_SLACK) {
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
                    let mut entry = unsafe *(ll_ptr + (bitbuf & tbl::LITLEN_TABLEMASK) as usize);
                    let mut extra_shift: u32 = 0;

                    if (entry & tbl::HUFFDEC_LITERAL) != 0 {
                        if (entry & tbl::HUFFDEC_LITERAL2) != 0 {
                            let cw_pair = entry & 0x1F;
                            if bitsleft >= cw_pair && !limits.exceeds(written + 2) {
                                bitbuf >>= cw_pair;
                                bitsleft -= cw_pair;
                                out.push((entry >> 8) as u8);
                                out.push((entry >> 16) as u8);
                                written += 2;
                                continue;
                            }
                            let cw1 = entry >> 24 & 0xF;
                            if bitsleft < cw1 {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                            }
                            bitbuf >>= cw1;
                            bitsleft -= cw1;
                            if limits.exceeds(written + 1) {
                                return Err(
                                    cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, written + 1),
                                );
                            }
                            out.push((entry >> 8) as u8);
                            written += 1;
                            continue;
                        }
                        let cw = entry & 0x1F;
                        if bitsleft < cw {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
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

                    if (entry & tbl::HUFFDEC_EXCEPTIONAL) != 0 && (entry & tbl::HUFFDEC_LENGTH_EXTRA) == 0 {
                        if (entry & tbl::HUFFDEC_SUBTABLE_PTR) != 0 {
                            let sub_shift = entry & 0x1F;
                            if bitsleft <= sub_shift {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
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

                    // Length entry (either root or subtable).
                    let l_total = extra_shift + (entry & 0x1F);
                    if bitsleft < l_total {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                    }
                    let saved_l = bitbuf >> extra_shift;
                    bitbuf >>= l_total;
                    bitsleft -= l_total;
                    let l_cw = entry >> 6 & 0xF;
                    let l_extra = entry >> 10 & 0x7;
                    let l_mask = (1u32 << l_extra).wrapping_sub(1);
                    let length = (entry >> 16 & 0x1FF).wrapping_add((saved_l >> l_cw) as u32 & l_mask) as usize;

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
                    let mut d_entry: u64 = unsafe *(d_ptr + (bitbuf & tbl::DIST_TABLEMASK) as usize);
                    let mut d_extra_shift: u32 = 0;
                    if (d_entry & tbl::HUFFDEC_EXCEPTIONAL as u64) != 0 {
                        if (d_entry & tbl::HUFFDEC_SUBTABLE_PTR as u64) == 0 {
                            let cw = (d_entry & 0x1F) as u32;
                            if bitsleft < cw {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                            }
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                        let sub_shift = (d_entry & 0x1F) as u32;
                        if bitsleft <= sub_shift {
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                        }
                        let sub_bits = (d_entry >> 6 & 0xF) as usize;
                        let sub_off = (d_entry >> 16 & 0xFFFF) as usize;
                        let sub_mask = (1usize << sub_bits).wrapping_sub(1);
                        d_entry = unsafe *(d_ptr + sub_off + ((bitbuf >> sub_shift) as usize & sub_mask));
                        d_extra_shift = sub_shift;
                        if (d_entry & tbl::HUFFDEC_EXCEPTIONAL as u64) != 0 {
                            let cw = d_extra_shift + (d_entry & 0x1F) as u32;
                            if bitsleft < cw {
                                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                            }
                            let off = in_ptr as usize - in_base as usize;
                            return Err(cerr::CompressError::new(cerr::CompressErrorKind::CorruptData, off));
                        }
                    }

                    let d_total = d_extra_shift + (d_entry & 0x1F) as u32;
                    if bitsleft < d_total {
                        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, in_len));
                    }
                    let saved_d = bitbuf >> d_extra_shift;
                    bitbuf >>= d_total;
                    bitsleft -= d_total;
                    let d_cw = (d_entry >> 6 & 0xF) as u32;
                    let dist = (d_entry >> 16 & 0xFFFF).wrapping_add(saved_d >> d_cw & d_entry >> 32) as usize;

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
