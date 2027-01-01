// High-speed LZ4 block compression (fast + HC levels 3..=12) and SIMD decompression.
// Implements the raw LZ4 block format with reusable L1-resident hash tables (`Lz4Compressor`),
// zero-bounds-check leaf kernels, and contiguous/external 64 KiB prefix dictionary support.
// Malformed, truncated, or over-limit inputs return `CompressError` without modifying `out`.
import std::compress::error as err;
import std::compress::lz as lz;
import std::mem::ptr;
import std::simd as simd;

const HASH_LOG: u32 = 13;
const HASH_SIZE: usize = 8192;
const HASH_LOG_U16: u32 = 13;
const HASH_SHIFT_U16: u32 = 32 - HASH_LOG_U16;
const HASH_MULT: u32 = 2654435761;
const SKIP_TRIGGER: u32 = 6;
const MIN_MATCH: usize = 4;
const LAST_LITERALS: usize = 5;
const MF_LIMIT: usize = 16;
const MAX_DISTANCE: usize = 65535;
const DICT_WINDOW: usize = 65536;
const TAIL_SLACK: usize = 32;

const HC_HASH_LOG: u32 = 15;
const HC_HASH_SIZE: usize = 32768;
const HC_HASH_SHIFT: u32 = 32 - HC_HASH_LOG;
const HC_CHAIN_SIZE: usize = 65536;
const HC_CHAIN_MASK: usize = 65535;
const OPT_NUM: usize = 4096;
const OPT_INF: u32 = 0x3FFFFFFF;

/// Return the worst-case compressed LZ4 block size in bytes for an input of `src_len` bytes.
pub const fn compress_block_bound(src_len: usize) usize {
    return src_len.wrapping_add(src_len / 255).wrapping_add(16);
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

@always_inline
unsafe const fn read_le_u32(p: *const u8) u32 {
    let v = ptr::read_unaligned::<u32>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

const HASH6_PRIME: u64 = 227718039650203;

@always_inline
unsafe const fn read_le_u64(p: *const u8) u64 {
    let v = ptr::read_unaligned::<u64>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
const fn hash6(v: u64) usize {
    return ((v << 16).wrapping_mul(HASH6_PRIME) >> 64 - HASH_LOG) as usize;
}

@always_inline
const fn hash4_u16(v: u32) usize {
    return (v.wrapping_mul(HASH_MULT) >> HASH_SHIFT_U16) as usize;
}

@always_inline
const fn hc_hash4(v: u32) usize {
    return (v.wrapping_mul(HASH_MULT) >> HC_HASH_SHIFT) as usize;
}

@cold
@noinline
unsafe const fn write_ext_len_long(mut op: *mut u8, mut extra: usize) *mut u8 {
    while extra >= 255 {
        *op = 255;
        op = op + 1;
        extra = extra.wrapping_sub(255);
    }
    *op = extra as u8;
    return op + 1;
}

@always_inline
unsafe const fn write_ext_len(op: *mut u8, extra: usize) *mut u8 {
    if likely(extra < 255) {
        *op = extra as u8;
        return op + 1;
    }
    return write_ext_len_long(op, extra);
}

@cold
@noinline
unsafe const fn lz4_count_tail(mut p_in: *const u8, mut p_match: *const u8, p_in_limit: *const u8) usize {
    let p_start = p_in;
    while p_in + 8 <= p_in_limit {
        let diff = ptr::read_unaligned::<u64>(p_in) ^ ptr::read_unaligned::<u64>(p_match);
        if diff != 0 {
            let bits = if ENDIAN == Endian::Big {
                diff.leading_zeros()
            } else {
                diff.trailing_zeros()
            };
            return ((p_in - p_start) as usize).wrapping_add(bits >> 3);
        }
        p_in = p_in + 8;
        p_match = p_match + 8;
    }
    if p_in + 4 <= p_in_limit {
        let diff = ptr::read_unaligned::<u32>(p_in) ^ ptr::read_unaligned::<u32>(p_match);
        if diff != 0 {
            let bits = if ENDIAN == Endian::Big {
                diff.leading_zeros()
            } else {
                diff.trailing_zeros()
            };
            return ((p_in - p_start) as usize).wrapping_add(bits >> 3);
        }
        p_in = p_in + 4;
        p_match = p_match + 4;
    }
    while p_in < p_in_limit && *p_in == *p_match {
        p_in = p_in + 1;
        p_match = p_match + 1;
    }
    return (p_in - p_start) as usize;
}

@noinline
unsafe const fn wild_copy_32_long(mut dst: *mut u8, mut src: *const u8, end: *mut u8) {
    while dst < end {
        let v0 = simd::load_unaligned::<u8, 16>(src);
        let v1 = simd::load_unaligned::<u8, 16>(src + 16);
        simd::store_unaligned::<u8, 16>(dst, v0);
        simd::store_unaligned::<u8, 16>(dst + 16, v1);
        src = src + 32;
        dst = dst + 32;
    }
}

@noinline
unsafe const fn wild_copy_16_long(mut dst: *mut u8, mut src: *const u8, end: *mut u8) {
    while dst < end {
        let v = simd::load_unaligned::<u8, 16>(src);
        simd::store_unaligned::<u8, 16>(dst, v);
        src = src + 16;
        dst = dst + 16;
    }
}

@noinline
unsafe const fn copy_match_wild_short(dst: *mut u8, off: usize, len: usize) {
    lz::copy_match_wild(dst, off, len);
}

@noinline
unsafe const fn copy_match_overlap_2_7(dst: *mut u8, off: usize, len: usize) {
    lz::copy_match_wild(dst, off, len);
}

@cold
@noinline
unsafe const fn copy_match_exact_cold(dst: *mut u8, off: usize, len: usize) {
    lz::copy_match_exact(dst, off, len);
}

@noinline
unsafe const fn hc_match_len(a: *const u8, b: *const u8, max_len: usize) usize {
    return lz::match_len(a, b, max_len);
}

// Exact bounds-safe copy with no over-read or over-write past `len` bytes.
@cold
@noinline
unsafe const fn copy_exact(mut dst: *mut u8, mut src: *const u8, mut len: usize) {
    while len >= 32 {
        let v0 = simd::load_unaligned::<u8, 16>(src);
        let v1 = simd::load_unaligned::<u8, 16>(src + 16);
        simd::store_unaligned::<u8, 16>(dst, v0);
        simd::store_unaligned::<u8, 16>(dst + 16, v1);
        src = src + 32;
        dst = dst + 32;
        len = len.wrapping_sub(32);
    }
    while len >= 16 {
        let v = simd::load_unaligned::<u8, 16>(src);
        simd::store_unaligned::<u8, 16>(dst, v);
        src = src + 16;
        dst = dst + 16;
        len = len.wrapping_sub(16);
    }
    if len >= 8 {
        ptr::write_unaligned::<u64>(dst, ptr::read_unaligned::<u64>(src));
        src = src + 8;
        dst = dst + 8;
        len = len.wrapping_sub(8);
    }
    if len >= 4 {
        ptr::write_unaligned::<u32>(dst, ptr::read_unaligned::<u32>(src));
        src = src + 4;
        dst = dst + 4;
        len = len.wrapping_sub(4);
    }
    while len != 0 {
        *dst = *src;
        src = src + 1;
        dst = dst + 1;
        len = len.wrapping_sub(1);
    }
}

@cold
@noinline
unsafe const fn emit_last_literals(mut op: *mut u8, src: *const u8, lit: usize) *mut u8 {
    if lit >= 15 {
        *op = 0xF0;
        op = write_ext_len(op + 1, lit.wrapping_sub(15));
    } else {
        *op = lit as u8 << 4;
        op = op + 1;
    }
    if lit != 0 {
        copy_exact(op, src, lit);
        op = op + lit;
    }
    return op;
}

@always_inline
unsafe const fn emit_sequence_wild(mut op: *mut u8, lit_ptr: *const u8, lit: usize, offset: usize, ml_extra: usize) *mut u8 {
    let tok_ptr = op;
    op = op + 1;
    let t_lit: u8 = if unlikely(lit >= 15) {
        op = write_ext_len(op, lit.wrapping_sub(15));
        lz::wild_copy_16(op, lit_ptr, lit);
        op = op + lit;
        15
    } else {
        if lit != 0 {
            let v = simd::load_unaligned::<u8, 16>(lit_ptr);
            simd::store_unaligned::<u8, 16>(op, v);
            op = op + lit;
        }
        lit as u8
    };
    write_le_u16(op, offset as u16);
    op = op + 2;
    let t_ml: u8 = if unlikely(ml_extra >= 15) {
        op = write_ext_len(op, ml_extra.wrapping_sub(15));
        15
    } else {
        ml_extra as u8
    };
    *tok_ptr = t_lit << 4 | t_ml;
    return op;
}

@always_inline
unsafe const fn emit_sequence_exact(mut op: *mut u8, lit_ptr: *const u8, lit: usize, offset: usize, ml_extra: usize) *mut u8 {
    let tok_ptr = op;
    op = op + 1;
    let t_lit: u8 = if lit >= 15 {
        op = write_ext_len(op, lit.wrapping_sub(15));
        15
    } else {
        lit as u8
    };
    if lit != 0 {
        copy_exact(op, lit_ptr, lit);
        op = op + lit;
    }
    write_le_u16(op, offset as u16);
    op = op + 2;
    let t_ml: u8 = if ml_extra >= 15 {
        op = write_ext_len(op, ml_extra.wrapping_sub(15));
        15
    } else {
        ml_extra as u8
    };
    *tok_ptr = t_lit << 4 | t_ml;
    return op;
}

// ============================================================================
// Pure-leaf fast LZ4 block compression kernels (`u16` <= 64 KiB and `u32` general/prefix).
// ============================================================================

// Pure-leaf fast encoder for blocks `<= 65535` bytes using a 16 KiB L1-resident `u16` hash table
// (8192 entries) with software-pipelined hash prefetching.
// Safety: `src[0..n]` is readable, `dst` has `>= compress_block_bound(n) + 32` writable bytes,
// and `ht[0..8192]` is zero-initialized writable memory.
@noinline
unsafe const fn compress_block_fast_u16(src: *const u8, n: usize, dst: *mut u8, ht: *mut u16, accel: u32) usize {
    if n == 0 {
        return 0;
    }
    let mut op = dst;
    if n < MF_LIMIT + 1 {
        op = emit_last_literals(op, src, n);
        return (op - dst) as usize;
    }

    let mflimit = n.wrapping_sub(MF_LIMIT);
    let match_limit = n.wrapping_sub(LAST_LITERALS);
    let skip_base = accel << SKIP_TRIGGER;

    *(ht + hash4_u16(read_le_u32(src))) = 0;

    let mut anchor: usize = 0;
    let mut ip: usize = 1;
    let mut next_h = hash4_u16(read_le_u32(src + 1));

    while ip < mflimit {
        let mut search_nb = skip_base;
        let mut cand: usize = 0;
        let mut next_ip = ip;
        let mut step: usize = 1;
        let mut found = false;

        loop {
            let h = next_h;
            ip = next_ip;
            next_ip = ip.wrapping_add(step);
            step = (search_nb >> SKIP_TRIGGER) as usize;
            search_nb = search_nb.wrapping_add(1);

            if unlikely(next_ip > mflimit) {
                if ip < mflimit {
                    cand = (*(ht + h)) as usize;
                    *(ht + h) = ip as u16;
                    if read_le_u32(src + cand) == read_le_u32(src + ip) {
                        found = true;
                    }
                }
                break;
            }

            cand = (*(ht + h)) as usize;
            next_h = hash4_u16(read_le_u32(src + next_ip));
            *(ht + h) = ip as u16;
            if read_le_u32(src + cand) == read_le_u32(src + ip) {
                found = true;
                break;
            }
        }

        if !found {
            break;
        }

        // Back-extend over bytes skipped by acceleration stride.
        while ip > anchor && cand > 0 && *(src + ip.wrapping_sub(1)) == *(src + cand.wrapping_sub(1)) {
            ip = ip.wrapping_sub(1);
            cand = cand.wrapping_sub(1);
        }

        // Encode literals preceding this match (`ip < n - 16`, so 16-byte wild copy never over-reads `src`).
        let lit = ip.wrapping_sub(anchor);
        let mut tok_ptr = op;
        op = op + 1;
        if lit >= 15 {
            *tok_ptr = 0xF0;
            op = write_ext_len(op, lit.wrapping_sub(15));
            lz::wild_copy_16(op, src + anchor, lit);
            op = op + lit;
        } else {
            *tok_ptr = lit as u8 << 4;
            let v = simd::load_unaligned::<u8, 16>(src + anchor);
            simd::store_unaligned::<u8, 16>(op, v);
            op = op + lit;
        }

        // Tight match-chaining loop handles consecutive matches without reloading literal state.
        loop {
            write_le_u16(op, ip.wrapping_sub(cand) as u16);
            op = op + 2;

            let ml_extra = lz::match_len(
                src + cand.wrapping_add(4),
                src + ip.wrapping_add(4),
                match_limit.wrapping_sub(ip.wrapping_add(4)),
            );
            if ml_extra >= 15 {
                *tok_ptr |= 15;
                op = write_ext_len(op, ml_extra.wrapping_sub(15));
            } else {
                *tok_ptr |= ml_extra as u8;
            }

            ip = ip.wrapping_add(ml_extra.wrapping_add(4));
            anchor = ip;
            if ip >= mflimit {
                break;
            }

            let prev_pos = ip.wrapping_sub(2);
            *(ht + hash4_u16(read_le_u32(src + prev_pos))) = prev_pos as u16;

            let v2 = read_le_u32(src + ip);
            let h2 = hash4_u16(v2);
            let cand2 = (*(ht + h2)) as usize;
            *(ht + h2) = ip as u16;
            if read_le_u32(src + cand2) == v2 {
                cand = cand2;
                tok_ptr = op;
                *tok_ptr = 0;
                op = op + 1;
                continue;
            }
            ip = ip.wrapping_add(1);
            next_h = hash4_u16(read_le_u32(src + ip));
            break;
        }
    }

    op = emit_last_literals(op, src + anchor, n.wrapping_sub(anchor));
    return (op - dst) as usize;
}

// Pure-leaf fast encoder for arbitrary block sizes and linked-block prefixes using an epoch-biased
// 6-byte-hashed `u32` hash table (`ht` requires zero `memset` between calls while `epoch + len < 0xFFFF_0000`).
// Safety: `base[0..end]` is readable, `start <= end`, `min_match_pos <= start`, `dst` has
// `>= compress_block_bound(end - start) + 32` writable bytes, and `ht[0..8192]` is valid.
@noinline
unsafe const fn compress_block_fast_u32<const HAS_PREFIX: u32, const ACCEL_1: u32>(
    base: *const u8,
    start: usize,
    end: usize,
    min_match_pos: usize,
    dst: *mut u8,
    ht: *mut u32,
    accel: u32,
    epoch: u32,
) usize {
    let start_pos = if HAS_PREFIX != 0 {
        start
    } else {
        0usize
    };
    let min_pos = if HAS_PREFIX != 0 {
        min_match_pos
    } else {
        0usize
    };
    let n = end.wrapping_sub(start_pos);
    if n == 0 {
        return 0;
    }
    let mut op = dst;
    let mf_lim = if HAS_PREFIX == 0 {
        24usize
    } else {
        MF_LIMIT
    };
    if n < mf_lim + 1 {
        op = emit_last_literals(op, base + start_pos, n);
        return (op - dst) as usize;
    }

    let mflimit = end.wrapping_sub(mf_lim);
    let match_limit = end.wrapping_sub(LAST_LITERALS);
    let match_limit_ptr = base + match_limit;
    let match_limit_ptr16 = match_limit_ptr - 16;
    let match_limit_ptr8 = match_limit_ptr - 8;
    let skip_base = if ACCEL_1 != 0 {
        1u32 << SKIP_TRIGGER
    } else {
        accel << SKIP_TRIGGER
    };

    let mut anchor = start_pos;
    let mut ip = start_pos;
    if HAS_PREFIX == 0 {
        *(ht + hash6(read_le_u64(base))) = 0;
        ip = 1;
    } else if start_pos == min_pos {
        *(ht + hash6(read_le_u64(base + start_pos))) = epoch.wrapping_add(start_pos as u32);
        ip = start_pos.wrapping_add(1);
    }
    let mut next_v64 = read_le_u64(base + ip);
    let mut next_h = hash6(next_v64);

    while ip < mflimit {
        let mut search_nb = skip_base;
        let mut cand: usize = 0;
        let mut cur_ip = ip;
        let mut cur_val = next_v64 as u32;
        let mut h = next_h;
        let mut found = false;

        if HAS_PREFIX == 0 {
            // 2x-unrolled software-pipelined 6-byte-hashed probe loop (32 KiB L1d-resident `ht`):
            // hides `ldr -> lsl -> mul -> lsr` latency, skips noisy 4-5 byte false matches, and
            // accelerates cleanly over incompressible runs.
            loop {
                let step = (search_nb >> SKIP_TRIGGER) as usize;
                let nxt1 = cur_ip.wrapping_add(step);
                let nxt2 = cur_ip.wrapping_add(step << 1);

                if unlikely(nxt2 > mflimit) {
                    if cur_ip < mflimit {
                        let c1 = (*(ht + h)) as usize;
                        *(ht + h) = cur_ip as u32;
                        if read_le_u32(base + c1) == cur_val && cur_ip.wrapping_sub(c1) <= MAX_DISTANCE {
                            ip = cur_ip;
                            cand = c1;
                            found = true;
                            break;
                        }
                        if nxt1 < mflimit {
                            let w1 = read_le_u64(base + nxt1);
                            let h1 = hash6(w1);
                            let c2 = (*(ht + h1)) as usize;
                            *(ht + h1) = nxt1 as u32;
                            if read_le_u32(base + c2) == w1 as u32 && nxt1.wrapping_sub(c2) <= MAX_DISTANCE {
                                ip = nxt1;
                                cand = c2;
                                found = true;
                                break;
                            }
                        }
                    }
                    break;
                }

                search_nb = search_nb.wrapping_add(4);

                let c1 = (*(ht + h)) as usize;
                let nw1 = read_le_u64(base + nxt1);
                let nh1 = hash6(nw1);
                *(ht + h) = cur_ip as u32;
                if unlikely(read_le_u32(base + c1) == cur_val && cur_ip.wrapping_sub(c1) <= MAX_DISTANCE) {
                    ip = cur_ip;
                    cand = c1;
                    found = true;
                    break;
                }

                let c2 = (*(ht + nh1)) as usize;
                let nw2 = read_le_u64(base + nxt2);
                let nh2 = hash6(nw2);
                *(ht + nh1) = nxt1 as u32;
                if unlikely(read_le_u32(base + c2) == nw1 as u32 && nxt1.wrapping_sub(c2) <= MAX_DISTANCE) {
                    ip = nxt1;
                    cand = c2;
                    found = true;
                    break;
                }

                cur_ip = nxt2;
                cur_val = nw2 as u32;
                h = nh2;
            }
        } else {
            loop {
                let step = (search_nb >> SKIP_TRIGGER) as usize;
                search_nb = search_nb.wrapping_add(1);
                let nxt = cur_ip.wrapping_add(step);

                if unlikely(nxt > mflimit) {
                    if cur_ip < mflimit {
                        let raw_cand = *(ht + h);
                        let cur_tag = epoch.wrapping_add(cur_ip as u32);
                        *(ht + h) = cur_tag;
                        let dist = cur_tag.wrapping_sub(raw_cand) as usize;
                        if dist <= MAX_DISTANCE {
                            let c = cur_ip.wrapping_sub(dist);
                            if read_le_u32(base + c) == cur_val {
                                ip = cur_ip;
                                cand = c;
                                found = true;
                            }
                        }
                    }
                    break;
                }

                let raw_cand = *(ht + h);
                let nw = read_le_u64(base + nxt);
                let nh = hash6(nw);
                let cur_tag = epoch.wrapping_add(cur_ip as u32);
                *(ht + h) = cur_tag;
                let dist = cur_tag.wrapping_sub(raw_cand) as usize;
                if dist <= MAX_DISTANCE {
                    let c = cur_ip.wrapping_sub(dist);
                    if unlikely(read_le_u32(base + c) == cur_val) {
                        ip = cur_ip;
                        cand = c;
                        next_v64 = nw;
                        next_h = nh;
                        found = true;
                        break;
                    }
                }
                cur_ip = nxt;
                cur_val = nw as u32;
                h = nh;
            }
        }

        if !found {
            break;
        }

        // Back-extend over any matching prefix bytes (recovers matches before a 6-byte hash hit or skipped stride).
        if unlikely(ip > anchor && cand > min_pos && *(base + ip.wrapping_sub(1)) == *(base + cand.wrapping_sub(1))) {
            ip = ip.wrapping_sub(1);
            cand = cand.wrapping_sub(1);
            while ip > anchor && cand > min_pos && *(base + ip.wrapping_sub(1)) == *(base + cand.wrapping_sub(1)) {
                ip = ip.wrapping_sub(1);
                cand = cand.wrapping_sub(1);
            }
        }

        let lit = ip.wrapping_sub(anchor);
        let tok_ptr = op;
        let tok_hi: u8;
        op = op + 1;
        if unlikely(lit >= 15) {
            tok_hi = 0xF0;
            op = write_ext_len(op, lit.wrapping_sub(15));
            if HAS_PREFIX == 0 {
                // `ip <= end - 25` and `lit >= 15` guarantee `base + anchor + 32 <= base + end - 8`.
                let v0 = simd::load_unaligned::<u8, 16>(base + anchor);
                let v1 = simd::load_unaligned::<u8, 16>(base + anchor.wrapping_add(16));
                simd::store_unaligned::<u8, 16>(op, v0);
                simd::store_unaligned::<u8, 16>(op + 16, v1);
                if unlikely(lit > 32) {
                    wild_copy_16_long(op + 32, base + anchor.wrapping_add(32), op + lit);
                }
            } else {
                lz::wild_copy_16(op, base + anchor, lit);
            }
            op = op + lit;
        } else {
            tok_hi = lit as u8 << 4;
            let v = simd::load_unaligned::<u8, 16>(base + anchor);
            simd::store_unaligned::<u8, 16>(op, v);
            op = op + lit;
        }

        write_le_u16(op, ip.wrapping_sub(cand) as u16);
        op = op + 2;

        let p_in = base + ip.wrapping_add(4);
        let p_match = base + cand.wrapping_add(4);
        let mut ml_extra: usize = 0;
        if HAS_PREFIX == 0 {
            // `ip <= end - 25` guarantees `p_in + 16 <= match_limit_ptr`, so a single branchless
            // 16-byte XOR resolves ~84% of all matches without the 56/44 8-byte coin-flip branch.
            let d0 = ptr::read_unaligned::<u64>(p_in) ^ ptr::read_unaligned::<u64>(p_match);
            let d1 = ptr::read_unaligned::<u64>(p_in + 8) ^ ptr::read_unaligned::<u64>(p_match + 8);
            let any = d0 | d1;
            if likely(any != 0) {
                let word = if d0 != 0 {
                    d0
                } else {
                    d1
                };
                let base_off: usize = if d0 != 0 {
                    0
                } else {
                    8
                };
                let bits = if ENDIAN == Endian::Big {
                    word.leading_zeros()
                } else {
                    word.trailing_zeros()
                };
                ml_extra = base_off.wrapping_add(bits >> 3);
                if unlikely(ml_extra == 15) {
                    *tok_ptr = tok_hi | 15;
                    *op = 0;
                    op = op + 1;
                } else {
                    *tok_ptr = tok_hi | ml_extra as u8;
                }
            } else {
                let mut qi = p_in + 16;
                let mut qm = p_match + 16;
                loop {
                    if unlikely(qi > match_limit_ptr16) {
                        ml_extra = ((qi - p_in) as usize).wrapping_add(lz4_count_tail(qi, qm, match_limit_ptr));
                        break;
                    }
                    let e0 = ptr::read_unaligned::<u64>(qi) ^ ptr::read_unaligned::<u64>(qm);
                    let e1 = ptr::read_unaligned::<u64>(qi + 8) ^ ptr::read_unaligned::<u64>(qm + 8);
                    if (e0 | e1) != 0 {
                        let word = if e0 != 0 {
                            e0
                        } else {
                            e1
                        };
                        let base_off: usize = if e0 != 0 {
                            0
                        } else {
                            8
                        };
                        let bits = if ENDIAN == Endian::Big {
                            word.leading_zeros()
                        } else {
                            word.trailing_zeros()
                        };
                        ml_extra = ((qi - p_in) as usize).wrapping_add(base_off).wrapping_add(bits >> 3);
                        break;
                    }
                    qi = qi + 16;
                    qm = qm + 16;
                }
                *tok_ptr = tok_hi | 15;
                op = write_ext_len(op, ml_extra.wrapping_sub(15));
            }
        } else {
            let diff0 = ptr::read_unaligned::<u64>(p_in) ^ ptr::read_unaligned::<u64>(p_match);
            if likely(diff0 != 0) {
                let bits = if ENDIAN == Endian::Big {
                    diff0.leading_zeros()
                } else {
                    diff0.trailing_zeros()
                };
                ml_extra = bits >> 3;
                *tok_ptr = tok_hi | ml_extra as u8;
            } else {
                let mut qi = p_in + 8;
                let mut qm = p_match + 8;
                loop {
                    if unlikely(qi > match_limit_ptr8) {
                        ml_extra = ((qi - p_in) as usize).wrapping_add(lz4_count_tail(qi, qm, match_limit_ptr));
                        break;
                    }
                    let d = ptr::read_unaligned::<u64>(qi) ^ ptr::read_unaligned::<u64>(qm);
                    if d != 0 {
                        let bits = if ENDIAN == Endian::Big {
                            d.leading_zeros()
                        } else {
                            d.trailing_zeros()
                        };
                        ml_extra = ((qi - p_in) as usize).wrapping_add(bits >> 3);
                        break;
                    }
                    qi = qi + 8;
                    qm = qm + 8;
                }
                if ml_extra >= 15 {
                    *tok_ptr = tok_hi | 15;
                    op = write_ext_len(op, ml_extra.wrapping_sub(15));
                } else {
                    *tok_ptr = tok_hi | ml_extra as u8;
                }
            }
        }

        ip = ip.wrapping_add(ml_extra.wrapping_add(4));
        anchor = ip;
        if unlikely(ip >= mflimit) {
            break;
        }

        next_v64 = read_le_u64(base + ip);
        next_h = hash6(next_v64);
    }

    op = emit_last_literals(op, base + anchor, end.wrapping_sub(anchor));
    return (op - dst) as usize;
}

// ============================================================================
// LZ4-HC (levels 3..=12): hash chain + double-lazy / optimal DP match selection.
// ============================================================================

// Tight 8-register-arg HC chain walker (zero stack arguments, zero spills).
// Packs `(max_attempts as u64) | ((nice_len as u64) << 32)` in `attempts_nice`.
@noinline
unsafe const fn hc_walk_chain(
    base: *const u8,
    ip: usize,
    first_cand: isize,
    low_limit: isize,
    max_avail: usize,
    mut best_len: usize,
    attempts_nice: u64,
    chain: *const u16,
) (usize, usize) {
    let max_attempts = attempts_nice as u32;
    let nice_len = (attempts_nice >> 32) as usize;
    let target4 = read_le_u32(base + ip);
    let mut end_off = best_len.wrapping_sub(3);
    let mut base_end = base + end_off;
    let mut end4 = read_le_u32(base_end + ip);
    let mut best_ref: usize = 0;
    let mut cand = first_cand;
    let ip_plus4 = base + ip.wrapping_add(4);
    let avail_m4 = max_avail.wrapping_sub(4);

    // Fast path for offset-1 RLE runs: measure the full run once instead of walking 1-step chain links.
    if unlikely(cand as usize == ip.wrapping_sub(1) && read_le_u32(base + cand as usize) == target4) {
        let ucand = cand as usize;
        let ml = MIN_MATCH.wrapping_add(hc_match_len(base + ucand.wrapping_add(4), ip_plus4, avail_m4));
        if ml > best_len {
            best_len = ml;
            best_ref = ucand;
            if best_len >= nice_len || best_len >= max_avail {
                return (best_len, best_ref);
            }
            end_off = best_len.wrapping_sub(3);
            base_end = base + end_off;
            end4 = read_le_u32(base_end + ip);
        }
        let mut skip_budget = max_attempts;
        while cand > low_limit && skip_budget != 0 && *(chain + (cand as usize & HC_CHAIN_MASK)) == 1 {
            cand = cand.wrapping_sub(1);
            skip_budget = skip_budget.wrapping_sub(1);
        }
    }

    let mut attempts = max_attempts;
    while cand >= low_limit && attempts != 0 {
        let ucand = cand as usize;
        let step = (*(chain + (ucand & HC_CHAIN_MASK))) as isize;
        if unlikely(read_le_u32(base_end + ucand) == end4 && read_le_u32(base + ucand) == target4) {
            let p_c4 = base + ucand.wrapping_add(4);
            let ml: usize = if likely(avail_m4 >= 8) {
                let d0 = ptr::read_unaligned::<u64>(p_c4) ^ ptr::read_unaligned::<u64>(ip_plus4);
                if likely(d0 != 0) {
                    let bits = if ENDIAN == Endian::Big {
                        d0.leading_zeros()
                    } else {
                        d0.trailing_zeros()
                    };
                    MIN_MATCH.wrapping_add(bits >> 3)
                } else {
                    12usize.wrapping_add(hc_match_len(p_c4 + 8, ip_plus4 + 8, avail_m4.wrapping_sub(8)))
                }
            } else {
                MIN_MATCH.wrapping_add(hc_match_len(p_c4, ip_plus4, avail_m4))
            };
            if ml > best_len {
                best_len = ml;
                best_ref = ucand;
                if best_len >= nice_len || best_len >= max_avail {
                    break;
                }
                end_off = best_len.wrapping_sub(3);
                base_end = base + end_off;
                end4 = read_le_u32(base_end + ip);
            }
        }
        cand = cand.wrapping_sub(step);
        attempts = attempts.wrapping_sub(1);
        if cand < low_limit || attempts == 0 {
            break;
        }
        let ucand2 = cand as usize;
        let step2 = (*(chain + (ucand2 & HC_CHAIN_MASK))) as isize;
        if unlikely(read_le_u32(base_end + ucand2) == end4 && read_le_u32(base + ucand2) == target4) {
            let p_c4 = base + ucand2.wrapping_add(4);
            let ml: usize = if likely(avail_m4 >= 8) {
                let d0 = ptr::read_unaligned::<u64>(p_c4) ^ ptr::read_unaligned::<u64>(ip_plus4);
                if likely(d0 != 0) {
                    let bits = if ENDIAN == Endian::Big {
                        d0.leading_zeros()
                    } else {
                        d0.trailing_zeros()
                    };
                    MIN_MATCH.wrapping_add(bits >> 3)
                } else {
                    12usize.wrapping_add(hc_match_len(p_c4 + 8, ip_plus4 + 8, avail_m4.wrapping_sub(8)))
                }
            } else {
                MIN_MATCH.wrapping_add(hc_match_len(p_c4, ip_plus4, avail_m4))
            };
            if ml > best_len {
                best_len = ml;
                best_ref = ucand2;
                if best_len >= nice_len || best_len >= max_avail {
                    break;
                }
                end_off = best_len.wrapping_sub(3);
                base_end = base + end_off;
                end4 = read_le_u32(base_end + ip);
            }
        }
        cand = cand.wrapping_sub(step2);
        attempts = attempts.wrapping_sub(1);
    }

    return (best_len, best_ref);
}

// Out-of-line HC hash-chain insertion for skipped match positions.
// On long matches (`ip - upd > 32`), inserting the first 4 and last 16 positions keeps chain
// links sound (uninserted slots are never referenced by `head`/`chain`) while eliminating
// redundant insertions and degenerate RLE chain chains.
@noinline
unsafe const fn hc_insert_range(base: *const u8, mut upd: usize, ip: usize, head: *mut u32, chain: *mut u16, epoch: u32) {
    let span = ip.wrapping_sub(upd);
    if unlikely(span > 48) {
        let head_end = upd.wrapping_add(8);
        while upd < head_end {
            let uh = hc_hash4(read_le_u32(base + upd));
            let utag = epoch.wrapping_add(upd as u32);
            let uprev = *(head + uh);
            *(head + uh) = utag;
            let udiff = utag.wrapping_sub(uprev) as usize;
            *(chain + (upd & HC_CHAIN_MASK)) = if udiff != 0 && udiff <= 65534 {
                udiff as u16
            } else {
                65535u16
            };
            upd = upd.wrapping_add(1);
        }
        upd = ip.wrapping_sub(24);
    }
    while upd < ip {
        let uh = hc_hash4(read_le_u32(base + upd));
        let utag = epoch.wrapping_add(upd as u32);
        let uprev = *(head + uh);
        *(head + uh) = utag;
        let udiff = utag.wrapping_sub(uprev) as usize;
        *(chain + (upd & HC_CHAIN_MASK)) = if udiff != 0 && udiff <= 65534 {
            udiff as u16
        } else {
            65535u16
        };
        upd = upd.wrapping_add(1);
    }
}

// Inline `head[h]` lookup + insertion at `ip`; only calls `@noinline hc_walk_chain` when a
// valid in-window candidate exists and survives the 1-node chain fast reject.
@always_inline
unsafe const fn hc_find_longest<const MAY_NEED_INSERT: u32>(
    base: *const u8,
    ip: usize,
    match_limit: usize,
    min_match_pos: usize,
    best_len: usize,
    max_attempts: u32,
    nice_len: usize,
    head: *mut u32,
    chain: *mut u16,
    epoch: u32,
    next_to_update: &mut usize,
) (usize, usize) {
    let max_avail = match_limit.wrapping_sub(ip);
    if unlikely(max_avail <= best_len || max_avail < MIN_MATCH) {
        return (best_len, 0);
    }

    let mut upd = *next_to_update;
    if MAY_NEED_INSERT != 0 {
        if unlikely(upd < ip) {
            hc_insert_range(base, upd, ip, head, chain, epoch);
            upd = ip;
        }
    }

    let target4 = read_le_u32(base + ip);
    let h = hc_hash4(target4);
    let cur_tag = epoch.wrapping_add(ip as u32);
    let head_tag = *(head + h);
    let first_dist = cur_tag.wrapping_sub(head_tag) as usize;
    if MAY_NEED_INSERT == 0 || likely(upd == ip) {
        *(head + h) = cur_tag;
        *(chain + (ip & HC_CHAIN_MASK)) = if first_dist != 0 && first_dist <= 65534 {
            first_dist as u16
        } else {
            65535u16
        };
        *next_to_update = ip.wrapping_add(1);
    }
    if first_dist == 0 || first_dist > 65534 || ip < first_dist {
        return (best_len, 0);
    }

    let first_cand = ip.wrapping_sub(first_dist);
    let end_off = best_len.wrapping_sub(3);
    let end_val = if end_off == 0 {
        target4
    } else {
        read_le_u32(base + ip.wrapping_add(end_off))
    };
    if *(chain + (first_cand & HC_CHAIN_MASK)) == 65535 && read_le_u32(base + first_cand.wrapping_add(end_off)) != end_val {
        return (best_len, 0);
    }

    let low_limit: isize = if ip > 65534 {
        let l = ip.wrapping_sub(65534);
        if l > min_match_pos {
            l as isize
        } else {
            min_match_pos as isize
        }
    } else {
        min_match_pos as isize
    };
    let attempts_nice = max_attempts as u64 | nice_len as u64 << 32;
    return hc_walk_chain(base, ip, first_cand as isize, low_limit, max_avail, best_len, attempts_nice, chain);
}

const fn hc_attempts_for_level(level: u32) u32 {
    return switch level {
        0 | 1 | 2 | 3 => 4,
        4 => 8,
        5 => 12,
        6 => 16,
        7 => 24,
        8 => 48,
        9 => 64,
        10 => 128,
        11 => 256,
        _ => 512,
    };
}

const fn hc_nice_for_level(level: u32) usize {
    return switch level {
        0 | 1 | 2 | 3 => 48,
        4 | 5 => 96,
        6 | 7 => 128,
        8 | 9 => 128,
        _ => 512,
    };
}

// Double-lazy LZ4-HC hash-chain encoder (levels 3..=9).
@noinline
unsafe fn compress_block_hc_lazy(
    base: *const u8,
    start: usize,
    end: usize,
    min_match_pos: usize,
    dst: *mut u8,
    head: *mut u32,
    chain: *mut u16,
    epoch: u32,
    level: u32,
    next_to_update: &mut usize,
) usize {
    let n = end.wrapping_sub(start);
    if n == 0 {
        return 0;
    }
    let mut op = dst;
    if n < 13 {
        op = emit_last_literals(op, base + start, n);
        return (op - dst) as usize;
    }

    let mflimit = end.wrapping_sub(12);
    let match_limit = end.wrapping_sub(LAST_LITERALS);
    let max_attempts = hc_attempts_for_level(level);
    let nice_len = hc_nice_for_level(level);
    let use_two_step = level >= 6;

    let mut anchor = start;
    let mut ip = start;
    let mut local_upd = *next_to_update;

    while ip < mflimit {
        let (ml1, ref1) = hc_find_longest::<1>(
            base,
            ip,
            match_limit,
            min_match_pos,
            3,
            max_attempts,
            nice_len,
            head,
            chain,
            epoch,
            &mut local_upd,
        );
        if ml1 < MIN_MATCH {
            ip = ip.wrapping_add(1);
            continue;
        }

        let mut cur_ip = ip;
        let mut cur_ml = ml1;
        let mut cur_ref = ref1;

        // Iterative lazy lookahead: check `cur_ip + 1` (and `cur_ip + cur_ml - 2` for truncation).
        loop {
            let next1 = cur_ip.wrapping_add(1);
            if next1 >= mflimit || cur_ml >= nice_len {
                op = emit_sequence_wild(
                    op,
                    base + anchor,
                    cur_ip.wrapping_sub(anchor),
                    cur_ip.wrapping_sub(cur_ref),
                    cur_ml.wrapping_sub(4),
                );
                ip = cur_ip.wrapping_add(cur_ml);
                anchor = ip;
                break;
            }

            let lazy_attempts = if cur_ml >= 24 {
                max_attempts >> 2
            } else if cur_ml >= 12 {
                max_attempts >> 1
            } else {
                max_attempts
            };
            let (ml2, ref2) = hc_find_longest::<0>(
                base,
                next1,
                match_limit,
                min_match_pos,
                cur_ml,
                lazy_attempts,
                nice_len,
                head,
                chain,
                epoch,
                &mut local_upd,
            );
            if ml2 > cur_ml {
                // Check if `next1 + 1` is even longer; either way, replacing `cur` with `ml2` strictly gains.
                cur_ip = next1;
                cur_ml = ml2;
                cur_ref = ref2;
                continue;
            }

            if use_two_step && cur_ml < 8 {
                let next2 = cur_ip.wrapping_add(2);
                if next2 < mflimit {
                    let (ml2b, ref2b) = hc_find_longest::<0>(
                        base,
                        next2,
                        match_limit,
                        min_match_pos,
                        cur_ml.wrapping_add(1),
                        max_attempts >> 2,
                        nice_len,
                        head,
                        chain,
                        epoch,
                        &mut local_upd,
                    );
                    if ml2b > cur_ml.wrapping_add(1) {
                        cur_ip = next2;
                        cur_ml = ml2b;
                        cur_ref = ref2b;
                        continue;
                    }
                }
            }

            // Two-match truncation check: a strictly longer match near the tail of `cur` lets us
            // truncate `cur` (keeping `cur_len >= 4`) and emit both matches back-to-back.
            if use_two_step && cur_ml >= 6 && cur_ml < 64 {
                let back: usize = if cur_ml >= 7 {
                    3
                } else {
                    2
                };
                let probe = cur_ip.wrapping_add(cur_ml).wrapping_sub(back);
                if probe < mflimit {
                    let probe_attempts = if cur_ml >= 24 {
                        max_attempts >> 2
                    } else {
                        max_attempts >> 1
                    };
                    let (ml3, ref3) = hc_find_longest::<1>(
                        base,
                        probe,
                        match_limit,
                        min_match_pos,
                        cur_ml,
                        probe_attempts,
                        nice_len,
                        head,
                        chain,
                        epoch,
                        &mut local_upd,
                    );
                    if ml3 > cur_ml {
                        let trunc = probe.wrapping_sub(cur_ip);
                        op = emit_sequence_wild(
                            op,
                            base + anchor,
                            cur_ip.wrapping_sub(anchor),
                            cur_ip.wrapping_sub(cur_ref),
                            trunc.wrapping_sub(4),
                        );
                        anchor = probe;
                        cur_ip = probe;
                        cur_ml = ml3;
                        cur_ref = ref3;
                        continue;
                    }
                }
            }

            op = emit_sequence_wild(
                op,
                base + anchor,
                cur_ip.wrapping_sub(anchor),
                cur_ip.wrapping_sub(cur_ref),
                cur_ml.wrapping_sub(4),
            );
            ip = cur_ip.wrapping_add(cur_ml);
            anchor = ip;
            break;
        }
    }

    *next_to_update = local_upd;
    op = emit_last_literals(op, base + anchor, end.wrapping_sub(anchor));
    return (op - dst) as usize;
}

@always_inline
const fn lz4_lit_cost(lit: usize) u32 {
    if lit < 15 {
        return lit as u32;
    }
    return lit.wrapping_add(lit.wrapping_sub(15) / 255).wrapping_add(1) as u32;
}

@always_inline
const fn lz4_match_cost(ml: usize) u32 {
    let extra = ml.wrapping_sub(4);
    if extra < 15 {
        return 3; // 1 token + 2 offset
    }
    return (extra.wrapping_sub(15) / 255).wrapping_add(4) as u32;
}

// Optimal DP node for levels 10..=12 (`OPT_NUM = 4096` byte sliding window).
@derive(Copy)
struct OptNode {
    price: u32,
    litlen: u32,
    off: u16,
    mlen: u16,
}

extend OptNode as Default {
    pub const fn default() OptNode {
        return OptNode { price: 0, litlen: 0, off: 0, mlen: 0 };
    }
}

// Optimal DP LZ4-HC encoder (levels 10..=12): finds minimum-byte LZ4 sequence partition over 4 KiB windows.
@noinline
unsafe fn compress_block_hc_opt(
    base: *const u8,
    start: usize,
    end: usize,
    min_match_pos: usize,
    dst: *mut u8,
    head: *mut u32,
    chain: *mut u16,
    epoch: u32,
    level: u32,
    next_to_update: &mut usize,
    opt_buf: *mut OptNode,
) usize {
    let n = end.wrapping_sub(start);
    if n == 0 {
        return 0;
    }
    let mut op = dst;
    if n < 13 {
        op = emit_last_literals(op, base + start, n);
        return (op - dst) as usize;
    }

    let mflimit = end.wrapping_sub(12);
    let match_limit = end.wrapping_sub(LAST_LITERALS);
    let max_attempts = hc_attempts_for_level(level);
    let nice_len = hc_nice_for_level(level);

    let mut anchor = start;
    let mut ip = start;

    while ip < mflimit {
        let (first_ml, first_ref) = hc_find_longest::<1>(
            base,
            ip,
            match_limit,
            min_match_pos,
            3,
            max_attempts,
            nice_len,
            head,
            chain,
            epoch,
            next_to_update,
        );
        if first_ml < MIN_MATCH {
            ip = ip.wrapping_add(1);
            continue;
        }
        if first_ml >= nice_len {
            op = emit_sequence_exact(
                op,
                base + anchor,
                ip.wrapping_sub(anchor),
                ip.wrapping_sub(first_ref),
                first_ml.wrapping_sub(4),
            );
            ip = ip.wrapping_add(first_ml);
            anchor = ip;
            continue;
        }

        // Seed DP over window `[win_start .. win_start + last_pos]`.
        let win_start = ip;
        let max_win = match_limit.wrapping_sub(win_start);
        let win_cap = if max_win < OPT_NUM - 1 {
            max_win
        } else {
            OPT_NUM - 1
        };
        let init_lit = win_start.wrapping_sub(anchor);

        // Initialize node 0 and nodes 1..=first_ml.
        let mut last_pos = first_ml;
        if last_pos > win_cap {
            last_pos = win_cap;
        }
        *(opt_buf + 0) = OptNode { price: 0, litlen: init_lit as u32, off: 0, mlen: 0 };
        let base_lit_cost = lz4_lit_cost(init_lit);
        for k in 1..last_pos.wrapping_add(1) {
            let p = lz4_lit_cost(init_lit.wrapping_add(k)).wrapping_sub(base_lit_cost);
            *(opt_buf + k) = OptNode { price: p, litlen: init_lit.wrapping_add(k) as u32, off: 0, mlen: 1 };
        }
        let first_off = win_start.wrapping_sub(first_ref) as u16;
        for m in MIN_MATCH..last_pos.wrapping_add(1) {
            let c = lz4_match_cost(m);
            if c < (*(opt_buf + m)).price {
                *(opt_buf + m) = OptNode { price: c, litlen: 0, off: first_off, mlen: m as u16 };
            }
        }

        let mut cur: usize = 1;
        while cur < last_pos {
            let pos = win_start.wrapping_add(cur);
            if pos >= mflimit {
                break;
            }
            let cur_node = *(opt_buf + cur);

            // Literal transition: `cur -> cur + 1`.
            let next_lit = (cur_node.litlen as usize).wrapping_add(1);
            let lit_step = lz4_lit_cost(next_lit).wrapping_sub(lz4_lit_cost(cur_node.litlen as usize));
            let next_price = cur_node.price.wrapping_add(lit_step);
            if next_price < (*(opt_buf + cur.wrapping_add(1))).price {
                *(opt_buf + cur.wrapping_add(1)) = OptNode {
                    price: next_price,
                    litlen: next_lit as u32,
                    off: 0,
                    mlen: 1,
                };
            }

            // Match transitions from `pos`.
            let (ml, mref) = hc_find_longest::<1>(
                base,
                pos,
                match_limit,
                min_match_pos,
                3,
                max_attempts,
                nice_len,
                head,
                chain,
                epoch,
                next_to_update,
            );
            if ml >= MIN_MATCH {
                let mut capped_ml = ml;
                if cur.wrapping_add(capped_ml) > win_cap {
                    capped_ml = win_cap.wrapping_sub(cur);
                }
                if capped_ml >= MIN_MATCH {
                    let target_end = cur.wrapping_add(capped_ml);
                    while last_pos < target_end {
                        last_pos = last_pos.wrapping_add(1);
                        *(opt_buf + last_pos) = OptNode { price: OPT_INF, litlen: 0, off: 0, mlen: 1 };
                    }
                    let off = pos.wrapping_sub(mref) as u16;
                    let mut m = MIN_MATCH;
                    while m <= capped_ml {
                        let cand_price = cur_node.price.wrapping_add(lz4_match_cost(m));
                        let dst_idx = cur.wrapping_add(m);
                        if cand_price < (*(opt_buf + dst_idx)).price {
                            *(opt_buf + dst_idx) = OptNode { price: cand_price, litlen: 0, off: off, mlen: m as u16 };
                        }
                        m = m.wrapping_add(1);
                    }
                    if ml >= nice_len || target_end == win_cap {
                        break;
                    }
                }
            }
            cur = cur.wrapping_add(1);
        }

        // Backtrack chosen path in-place by reversing links from `last_pos` down to `0`.
        let mut back = last_pos;
        let mut cur_ml = (*(opt_buf + back)).mlen;
        let mut cur_off = (*(opt_buf + back)).off;
        while back > 0 {
            let step = if cur_ml == 0 {
                1usize
            } else {
                cur_ml as usize
            };
            let prev = back.wrapping_sub(step);
            let next_ml = (*(opt_buf + prev)).mlen;
            let next_off = (*(opt_buf + prev)).off;
            (*(opt_buf + prev)).mlen = cur_ml;
            (*(opt_buf + prev)).off = cur_off;
            cur_ml = next_ml;
            cur_off = next_off;
            back = prev;
        }

        // Forward-emit optimal sequences along `[0 .. last_pos]`.
        let mut fpos: usize = 0;
        while fpos < last_pos {
            let node = *(opt_buf + fpos);
            let mlen = node.mlen as usize;
            if mlen >= MIN_MATCH {
                let seq_ip = win_start.wrapping_add(fpos);
                op = emit_sequence_exact(
                    op,
                    base + anchor,
                    seq_ip.wrapping_sub(anchor),
                    node.off as usize,
                    mlen.wrapping_sub(4),
                );
                fpos = fpos.wrapping_add(mlen);
                anchor = win_start.wrapping_add(fpos);
            } else {
                fpos = fpos.wrapping_add(1);
            }
        }
        ip = win_start.wrapping_add(last_pos);
    }

    op = emit_last_literals(op, base + anchor, end.wrapping_sub(anchor));
    return (op - dst) as usize;
}

// ============================================================================
// Pure-leaf ultra-fast LZ4 block decompression kernels.
// ============================================================================

struct DecompBounds {
    src: *const u8,
    src_end: *const u8,
    src_fast_end: *const u8,
    dst: *mut u8,
    dst_end: *mut u8,
    dst_origin: *mut u8,
}

// Specialized fast decode loop:
// - `FULL_WINDOW == 0`: first 64 KiB of output (checks `off <= op - dst_origin`).
// - `FULL_WINDOW == 1`: once `op - dst_origin >= 65536` (99.2% of an 8 MiB block), every `u16`
//   offset `off >= 16` is mathematically `<= 65535 < 65536 <= avail_back` with zero `dst_origin`
//   subtraction or branch, and `off < 16` only requires `off != 0`.
// Keeps `lit < 15` predicted (93-97% taken, 6-cycle `ip` chain) while decoding match lengths
// `4..=32` branchlessly (`ml == 15` is 18-27% on fast/HC9 streams) with zero `ml < 15` branch.
@noinline
unsafe const fn decompress_block_fast_loop<const FULL_WINDOW: u32>(
    b: &DecompBounds,
    dst_stop: *mut u8,
    ip_io: &mut *const u8,
    op_io: &mut *mut u8,
) Result<bool, err::CompressError> {
    let src = b.src;
    let src_end = b.src_end;
    let src_fast_end = b.src_fast_end;
    let dst = b.dst;
    let dst_end = b.dst_end;
    let dst_origin = b.dst_origin;
    let mut ip = *ip_io;
    let mut op = *op_io;

    while ip < src_fast_end && op < dst_stop {
        let tok = (*ip) as usize;
        let ip1 = ip + 1;
        let ml_nib = tok & 15;

        let op_mid: *mut u8;
        let ip_off: *const u8;
        let ip_next: *const u8;
        // `tok < 240` is identical to `(tok >> 4) < 15` without waiting on a shift.
        // Integer `wrapping_add(x >> 4)` lowers to AArch64 `add xd, xn, xm, lsr #4`, cutting
        // `ip` loop-carried recurrence from 7 cycles to 6 cycles and `ip_off`/`op_mid` by 1 cycle.
        if likely(tok < 240) {
            let lv = simd::load_unaligned::<u8, 16>(ip1);
            simd::store_unaligned::<u8, 16>(op, lv);
            op_mid = ptr::from_addr_mut::<u8>((op as usize).wrapping_add(tok >> 4));
            ip_off = (ip1 as usize).wrapping_add(tok >> 4) as *const u8;
            // For `lit < 15`, `(tok + 1) >> 4 == lit + (ml_nib == 15)` (carry out of low nibble).
            let ip3_u = (ip as usize).wrapping_add(3);
            ip_next = ip3_u.wrapping_add(tok.wrapping_add(1) >> 4) as *const u8;
        } else {
            // Long literal length (`lit == 15`, 3-7% of tokens).
            let lb0 = (*ip1) as usize;
            let mut lit_src = ip1 + 1;
            let mut lit_l = 15usize.wrapping_add(lb0);
            if likely(lb0 < 255) {
                let lv0 = simd::load_unaligned::<u8, 16>(lit_src);
                let lv1 = simd::load_unaligned::<u8, 16>(lit_src + 16);
                simd::store_unaligned::<u8, 16>(op, lv0);
                simd::store_unaligned::<u8, 16>(op + 16, lv1);
                if lit_l > 32 {
                    let lv2 = simd::load_unaligned::<u8, 16>(lit_src + 32);
                    let lv3 = simd::load_unaligned::<u8, 16>(lit_src + 48);
                    simd::store_unaligned::<u8, 16>(op + 32, lv2);
                    simd::store_unaligned::<u8, 16>(op + 48, lv3);
                    if unlikely(lit_l > 64) {
                        wild_copy_32_long(op + 64, lit_src + 64, op + lit_l);
                    }
                }
            } else {
                let rem_out_lit = (dst_end - op) as usize;
                if unlikely(lit_l > rem_out_lit) {
                    return Err(
                        err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize),
                    );
                }
                loop {
                    if unlikely(lit_src >= src_end) {
                        return Err(
                            err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (lit_src - src) as usize),
                        );
                    }
                    let eb = (*lit_src) as usize;
                    lit_src = lit_src + 1;
                    if unlikely(eb > rem_out_lit.wrapping_sub(lit_l)) {
                        return Err(
                            err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize),
                        );
                    }
                    lit_l = lit_l.wrapping_add(eb);
                    if eb != 255 {
                        break;
                    }
                }
                let rem_src_lit = (src_end - lit_src) as usize;
                if unlikely(lit_l > rem_src_lit) {
                    return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (lit_src - src) as usize));
                }
                // Reserve >= 320 B remaining output so any `mb0 < 255` match (`<= 273 + 32`) fits safely.
                if likely(lit_l.wrapping_add(32) <= rem_src_lit && lit_l.wrapping_add(320) <= rem_out_lit) {
                    wild_copy_32_long(op, lit_src, op + lit_l);
                } else {
                    copy_exact(op, lit_src, lit_l);
                    ip = lit_src + lit_l;
                    op = op + lit_l;
                    if ip == src_end {
                        *ip_io = ip;
                        *op_io = op;
                        return Ok(true);
                    }
                    if unlikely((src_end - ip) as usize < 2) {
                        return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
                    }
                    let off_t = read_le_u16(ip) as usize;
                    ip = ip + 2;
                    if FULL_WINDOW == 0 {
                        let avail_back = (op - dst_origin) as usize;
                        if unlikely(off_t.wrapping_sub(1) >= avail_back) {
                            return Err(
                                err::CompressError::new(err::CompressErrorKind::CorruptData, (ip - src) as usize),
                            );
                        }
                    } else if unlikely(off_t == 0) {
                        return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, (ip - src) as usize));
                    }
                    let rem_out_t = (dst_end - op) as usize;
                    let mut mlen_t = ml_nib.wrapping_add(4);
                    if ml_nib == 15 {
                        if unlikely(mlen_t > rem_out_t) {
                            return Err(
                                err::CompressError::new(
                                    err::CompressErrorKind::OutputLimitExceeded,
                                    (op - dst) as usize,
                                ),
                            );
                        }
                        loop {
                            if unlikely(ip >= src_end) {
                                return Err(
                                    err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize),
                                );
                            }
                            let eb = (*ip) as usize;
                            ip = ip + 1;
                            if unlikely(eb > rem_out_t.wrapping_sub(mlen_t)) {
                                return Err(
                                    err::CompressError::new(
                                        err::CompressErrorKind::OutputLimitExceeded,
                                        (op - dst) as usize,
                                    ),
                                );
                            }
                            mlen_t = mlen_t.wrapping_add(eb);
                            if eb != 255 {
                                break;
                            }
                        }
                    } else if unlikely(mlen_t > rem_out_t) {
                        return Err(
                            err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize),
                        );
                    }
                    copy_match_exact_cold(op, off_t, mlen_t);
                    op = op + mlen_t;
                    continue;
                }
            }
            op_mid = op + lit_l;
            ip_off = lit_src + lit_l;
            let is_ml_ext: usize = if ml_nib == 15 {
                1
            } else {
                0
            };
            ip_next = ip_off + 2 + is_ml_ext;
        }

        // Single 32-bit load fetches both `off` (u16) and `mb0` (u8) in 1 load uOp.
        let raw = read_le_u32(ip_off) as usize;
        let off = raw & 0xFFFF;
        let mb0 = raw >> 16 & 0xFF;
        let add_ml: usize = if ml_nib == 15 {
            mb0
        } else {
            0
        };
        ip = ip_next;
        let mut mlen = ml_nib.wrapping_add(4).wrapping_add(add_ml);

        // `off >= 32` (96-97% of tokens): copy 64 B (`ldp/stp` x2) so 97.5-98.4% of matches take zero branch.
        // `off >= 16` (98.8-99.2% of tokens): sequential 16 B x 4 steps handle `16 <= off < 32`
        // without branching while running parallel on OoO when `off >= 32`.
        if likely(off >= 16) {
            if FULL_WINDOW == 0 {
                let avail_back = (op_mid - dst_origin) as usize;
                if unlikely(off > avail_back) {
                    return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, (ip - src) as usize));
                }
            }
            let ms = (op_mid as usize).wrapping_sub(off) as *const u8;
            let mv0 = simd::load_unaligned::<u8, 16>(ms);
            simd::store_unaligned::<u8, 16>(op_mid, mv0);
            let mv1 = simd::load_unaligned::<u8, 16>(ms + 16);
            simd::store_unaligned::<u8, 16>(op_mid + 16, mv1);
            let mv2 = simd::load_unaligned::<u8, 16>(ms + 32);
            simd::store_unaligned::<u8, 16>(op_mid + 32, mv2);
            let mv3 = simd::load_unaligned::<u8, 16>(ms + 48);
            simd::store_unaligned::<u8, 16>(op_mid + 48, mv3);

            if unlikely(mlen > 64) {
                if unlikely(mb0 == 255) {
                    let rem_out = (dst_end - op_mid) as usize;
                    if unlikely(mlen > rem_out) {
                        return Err(
                            err::CompressError::new(
                                err::CompressErrorKind::OutputLimitExceeded,
                                (op_mid - dst) as usize,
                            ),
                        );
                    }
                    loop {
                        if unlikely(ip >= src_end) {
                            return Err(
                                err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize),
                            );
                        }
                        let eb = (*ip) as usize;
                        ip = ip + 1;
                        if unlikely(eb > rem_out.wrapping_sub(mlen)) {
                            return Err(
                                err::CompressError::new(
                                    err::CompressErrorKind::OutputLimitExceeded,
                                    (op_mid - dst) as usize,
                                ),
                            );
                        }
                        mlen = mlen.wrapping_add(eb);
                        if eb != 255 {
                            break;
                        }
                    }
                    if unlikely(mlen.wrapping_add(32) > rem_out) {
                        copy_match_exact_cold(op_mid + 64, off, mlen.wrapping_sub(64));
                        op = op_mid + mlen;
                        continue;
                    }
                }
                // Guaranteed `dst_end - op_mid >= 320 >= 273 + 32` for `mb0 < 255` (`dst_stop <= dst_end - 600`).
                if likely(off >= 32) {
                    wild_copy_32_long(op_mid + 64, ms + 64, op_mid + mlen);
                } else {
                    wild_copy_16_long(op_mid + 64, ms + 64, op_mid + mlen);
                }
            }
            op = op_mid + mlen;
            continue;
        }

        // Short offset (`off < 16`, < 1.2% of tokens).
        if FULL_WINDOW == 0 {
            let avail_back = (op_mid - dst_origin) as usize;
            if unlikely(off.wrapping_sub(1) >= avail_back) {
                return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, (ip - src) as usize));
            }
        } else if unlikely(off == 0) {
            return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, (ip - src) as usize));
        }
        if unlikely(mlen > 32) {
            let rem_out = (dst_end - op_mid) as usize;
            if unlikely(mb0 == 255) {
                if unlikely(mlen > rem_out) {
                    return Err(
                        err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op_mid - dst) as usize),
                    );
                }
                loop {
                    if unlikely(ip >= src_end) {
                        return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
                    }
                    let eb = (*ip) as usize;
                    ip = ip + 1;
                    if unlikely(eb > rem_out.wrapping_sub(mlen)) {
                        return Err(
                            err::CompressError::new(
                                err::CompressErrorKind::OutputLimitExceeded,
                                (op_mid - dst) as usize,
                            ),
                        );
                    }
                    mlen = mlen.wrapping_add(eb);
                    if eb != 255 {
                        break;
                    }
                }
            }
            if likely(mlen.wrapping_add(32) <= rem_out) {
                copy_match_wild_short(op_mid, off, mlen);
            } else {
                if unlikely(mlen > rem_out) {
                    return Err(
                        err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op_mid - dst) as usize),
                    );
                }
                copy_match_exact_cold(op_mid, off, mlen);
            }
            op = op_mid + mlen;
            continue;
        }
        if off >= 8 {
            let msrc = op_mid - off;
            ptr::write_unaligned::<u64>(op_mid, ptr::read_unaligned::<u64>(msrc));
            ptr::write_unaligned::<u64>(op_mid + 8, ptr::read_unaligned::<u64>(msrc + 8));
            ptr::write_unaligned::<u64>(op_mid + 16, ptr::read_unaligned::<u64>(msrc + 16));
            ptr::write_unaligned::<u64>(op_mid + 24, ptr::read_unaligned::<u64>(msrc + 24));
            op = op_mid + mlen;
            continue;
        }
        if off == 1 {
            let v = Simd::<u8, 16>::splat(*(op_mid - 1));
            simd::store_unaligned::<u8, 16>(op_mid, v);
            simd::store_unaligned::<u8, 16>(op_mid + 16, v);
            op = op_mid + mlen;
            continue;
        }
        copy_match_overlap_2_7(op_mid, off, mlen);
        op = op_mid + mlen;
    }

    *ip_io = ip;
    *op_io = op;
    return Ok(false);
}

// Pure-leaf SIMD LZ4 block decoder with contiguous prefix dictionary support (`prefix_len` bytes
// immediately preceding `dst`).
// Safety: `src[0..src_len]` is readable, `(dst - prefix_len)[0..prefix_len]` is readable, and
// `dst[0..max_out + TAIL_SLACK]` is writable.
@noinline
unsafe const fn decompress_block_fast_kernel<const HAS_PREFIX: u32>(
    src: *const u8,
    src_len: usize,
    dst: *mut u8,
    max_out: usize,
    prefix_len: usize,
) Result<usize, err::CompressError> {
    if src_len == 0 {
        return Ok(0);
    }

    let mut ip = src;
    let src_end = src + src_len;
    let mut op = dst;
    let dst_end = dst + max_out;
    let dst_origin = if HAS_PREFIX != 0 {
        dst - prefix_len
    } else {
        dst
    };

    // Fast loop requires >= 320 remaining input bytes and >= 600 remaining output bytes so any
    // single-byte literal (`<= 269`) + single-byte match (`<= 273`) + 32 B wild slack (`574 < 600`)
    // fits in bounds with zero per-token output bounds checks.
    if src_len >= 320 && max_out >= 600 {
        let src_fast_end = src_end - 320;
        let dst_fast_end = dst_end - 600;
        let bounds = DecompBounds {
            src: src,
            src_end: src_end,
            src_fast_end: src_fast_end,
            dst: dst,
            dst_end: dst_end,
            dst_origin: dst_origin,
        };

        // Phase 1: warm up until `(op - dst_origin) >= 65536` (checking `off <= avail_back`).
        let avail0 = (op - dst_origin) as usize;
        if avail0 < 65536 {
            let need_warm = 65536usize.wrapping_sub(avail0);
            let dst_rem = (dst_fast_end - op) as usize;
            let dst_warm_stop = if need_warm < dst_rem {
                op + need_warm
            } else {
                dst_fast_end
            };
            let done = decompress_block_fast_loop::<0>(&bounds, dst_warm_stop, &mut ip, &mut op)?;
            if done {
                return Ok((op - dst) as usize);
            }
        }

        // Phase 2: full 64 KiB window available (`op - dst_origin >= 65536`) — zero `avail_back` checks!
        if ip < src_fast_end && op < dst_fast_end {
            let done = decompress_block_fast_loop::<1>(&bounds, dst_fast_end, &mut ip, &mut op)?;
            if done {
                return Ok((op - dst) as usize);
            }
        }
    }

    // Exact bounds-checked tail loop for the final bytes of the block.
    while ip < src_end {
        let tok = *ip;
        ip = ip + 1;
        let mut lit = (tok >> 4) as usize;
        let rem_out = (dst_end - op) as usize;
        if lit == 15 {
            if lit > rem_out {
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
            }
            loop {
                if ip >= src_end {
                    return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
                }
                let b = (*ip) as usize;
                ip = ip + 1;
                if b > rem_out.wrapping_sub(lit) {
                    return Err(
                        err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize),
                    );
                }
                lit = lit.wrapping_add(b);
                if b != 255 {
                    break;
                }
            }
        }
        if lit > (src_end - ip) as usize {
            return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
        }
        if lit > rem_out {
            return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
        }
        if lit != 0 {
            copy_exact(op, ip, lit);
            ip = ip + lit;
            op = op + lit;
        }
        if ip == src_end {
            break;
        }
        if (src_end - ip) as usize < 2 {
            return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
        }
        let off = read_le_u16(ip) as usize;
        ip = ip + 2;
        let avail_back = (op - dst_origin) as usize;
        if off == 0 || off > avail_back {
            return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, (ip - src) as usize));
        }
        let mut ml = (tok & 15) as usize;
        let rem_out_m = (dst_end - op) as usize;
        if ml == 15 {
            ml = 19;
            if ml > rem_out_m {
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
            }
            loop {
                if ip >= src_end {
                    return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
                }
                let b = (*ip) as usize;
                ip = ip + 1;
                if b > rem_out_m.wrapping_sub(ml) {
                    return Err(
                        err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize),
                    );
                }
                ml = ml.wrapping_add(b);
                if b != 255 {
                    break;
                }
            }
        } else {
            ml = ml.wrapping_add(4);
            if ml > rem_out_m {
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
            }
        }
        lz::copy_match_exact(op, off, ml);
        op = op + ml;
    }

    return Ok((op - dst) as usize);
}

// Bounds-safe LZ4 block decoder with an external (non-contiguous) dictionary slice `dict[0..dict_len]`.
// Safety: `src[0..src_len]` and `dict[0..dict_len]` are readable, `dst[0..max_out + TAIL_SLACK]` is writable.
@noinline
unsafe const fn decompress_block_dict_kernel(
    src: *const u8,
    src_len: usize,
    dict: *const u8,
    dict_len: usize,
    dst: *mut u8,
    max_out: usize,
) Result<usize, err::CompressError> {
    if src_len == 0 {
        return Ok(0);
    }
    let mut ip = src;
    let src_end = src + src_len;
    let mut op = dst;
    let dst_end = dst + max_out;
    let dict_end = dict + dict_len;

    while ip < src_end {
        let tok = *ip;
        ip = ip + 1;
        let mut lit = (tok >> 4) as usize;
        let rem_out = (dst_end - op) as usize;
        if lit == 15 {
            if lit > rem_out {
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
            }
            loop {
                if ip >= src_end {
                    return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
                }
                let b = (*ip) as usize;
                ip = ip + 1;
                if b > rem_out.wrapping_sub(lit) {
                    return Err(
                        err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize),
                    );
                }
                lit = lit.wrapping_add(b);
                if b != 255 {
                    break;
                }
            }
        }
        if lit > (src_end - ip) as usize {
            return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
        }
        if lit > rem_out {
            return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
        }
        if lit != 0 {
            copy_exact(op, ip, lit);
            ip = ip + lit;
            op = op + lit;
        }
        if ip == src_end {
            break;
        }
        if (src_end - ip) as usize < 2 {
            return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
        }
        let off = read_le_u16(ip) as usize;
        ip = ip + 2;
        let written = (op - dst) as usize;
        if off == 0 || off > written.wrapping_add(dict_len) {
            return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, (ip - src) as usize));
        }
        let mut ml = (tok & 15) as usize;
        let rem_out_m = (dst_end - op) as usize;
        if ml == 15 {
            ml = 19;
            if ml > rem_out_m {
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
            }
            loop {
                if ip >= src_end {
                    return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, (ip - src) as usize));
                }
                let b = (*ip) as usize;
                ip = ip + 1;
                if b > rem_out_m.wrapping_sub(ml) {
                    return Err(
                        err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize),
                    );
                }
                ml = ml.wrapping_add(b);
                if b != 255 {
                    break;
                }
            }
        } else {
            ml = ml.wrapping_add(4);
            if ml > rem_out_m {
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, (op - dst) as usize));
            }
        }

        if off <= written {
            lz::copy_match_wild(op, off, ml);
            op = op + ml;
        } else {
            let dict_back = off.wrapping_sub(written);
            let from_dict = if ml < dict_back {
                ml
            } else {
                dict_back
            };
            copy_exact(op, dict_end - dict_back, from_dict);
            op = op + from_dict;
            let rem = ml.wrapping_sub(from_dict);
            if rem != 0 {
                lz::copy_match_exact(op, off, rem);
                op = op + rem;
            }
        }
    }

    return Ok((op - dst) as usize);
}

// ============================================================================
// Reusable `Lz4Compressor` and public one-shot block APIs.
// ============================================================================

/// Reusable LZ4 block compressor holding an L1-resident hash table and optional lazy-allocated
/// LZ4-HC hash/chain/DP tables so repeated compressions perform zero table allocations.
pub struct Lz4Compressor {
    ht: Vector<u32>,
    ht_clean: bool,
    epoch: u32,
    hc_head: Vector<u32>,
    hc_chain: Vector<u16>,
    hc_epoch: u32,
    opt_buf: Vector<OptNode>,
}

extend Lz4Compressor {
    /// Allocate a reusable [`Lz4Compressor`] with its 32 KiB fast hash table ready.
    pub fn new() Lz4Compressor {
        let mut ht = Vector::<u32>::with_capacity(HASH_SIZE);
        ht.resize_default(HASH_SIZE);
        return Lz4Compressor {
            ht: ht,
            ht_clean: true,
            epoch: 65536,
            hc_head: Vector::<u32>::new(),
            hc_chain: Vector::<u16>::new(),
            hc_epoch: 65536,
            opt_buf: Vector::<OptNode>::new(),
        };
    }

    const fn prepare_fast_epoch(self: &mut Lz4Compressor, span: usize) u32 {
        let need = span.wrapping_add(DICT_WINDOW);
        if self.epoch as usize > 0xFFFF_0000usize.wrapping_sub(need) {
            unsafe ptr::write_bytes(self.ht.as_mut_ptr(), 0, HASH_SIZE);
            self.epoch = 65536;
        }
        self.ht_clean = false;
        let ep = self.epoch;
        self.epoch = self.epoch.wrapping_add(need as u32);
        return ep;
    }

    fn prepare_hc(self: &mut Lz4Compressor, span: usize, need_opt: bool) u32 {
        if self.hc_head.len() < HC_HASH_SIZE {
            self.hc_head.resize_default(HC_HASH_SIZE);
            self.hc_chain.resize_default(HC_CHAIN_SIZE);
            unsafe ptr::write_bytes(self.hc_chain.as_mut_ptr(), 0xFF, HC_CHAIN_SIZE);
            self.hc_epoch = 65536;
        }
        if need_opt && self.opt_buf.len() < OPT_NUM {
            self.opt_buf.resize_default(OPT_NUM);
        }
        let need = span.wrapping_add(DICT_WINDOW);
        if self.hc_epoch as usize > 0xFFFF_0000usize.wrapping_sub(need) {
            unsafe ptr::write_bytes(self.hc_head.as_mut_ptr(), 0, HC_HASH_SIZE);
            self.hc_epoch = 65536;
        }
        let ep = self.hc_epoch;
        self.hc_epoch = self.hc_epoch.wrapping_add(need as u32);
        return ep;
    }

    /// Compress `src` into a newly allocated LZ4 block using default fast acceleration (`1`).
    pub fn compress_block(self: &mut Lz4Compressor, src: []u8) Vector<u8> {
        let mut out = Vector::<u8>::new();
        self.compress_block_with_accel(src, 1, &mut out);
        return out;
    }

    /// Append the fast LZ4 block encoding of `src` to `out`.
    pub fn compress_block_into(self: &mut Lz4Compressor, src: []u8, out: &mut Vector<u8>) {
        self.compress_block_with_accel(src, 1, out);
    }

    /// Append the fast LZ4 block encoding of `src` with acceleration `accel` (`>= 1`) to `out`.
    pub fn compress_block_with_accel(self: &mut Lz4Compressor, src: []u8, accel: u32, out: &mut Vector<u8>) {
        let n = src.len();
        if n == 0 {
            return;
        }
        let eff_accel = if accel == 0 {
            1u32
        } else {
            accel
        };
        let base_len = out.len();
        let bound = compress_block_bound(n).wrapping_add(TAIL_SLACK);
        out.reserve(bound);
        let written = if n >= 16384 {
            if !self.ht_clean {
                unsafe ptr::write_bytes(self.ht.as_mut_ptr(), 0, HASH_SIZE);
            }
            self.ht_clean = false;
            let next_ep = n.wrapping_add(DICT_WINDOW);
            self.epoch = if next_ep < 0xFFFF_0000usize {
                next_ep as u32
            } else {
                0xFFFF_0000u32
            };
            if eff_accel == 1 {
                unsafe compress_block_fast_u32::<0, 1>(
                    src.as_ptr(),
                    0,
                    n,
                    0,
                    out.as_mut_ptr() + base_len,
                    self.ht.as_mut_ptr(),
                    1,
                    0,
                )
            } else {
                unsafe compress_block_fast_u32::<0, 0>(
                    src.as_ptr(),
                    0,
                    n,
                    0,
                    out.as_mut_ptr() + base_len,
                    self.ht.as_mut_ptr(),
                    eff_accel,
                    0,
                )
            }
        } else {
            let ep = self.prepare_fast_epoch(n);
            if eff_accel == 1 {
                unsafe compress_block_fast_u32::<1, 1>(
                    src.as_ptr(),
                    0,
                    n,
                    0,
                    out.as_mut_ptr() + base_len,
                    self.ht.as_mut_ptr(),
                    1,
                    ep,
                )
            } else {
                unsafe compress_block_fast_u32::<1, 0>(
                    src.as_ptr(),
                    0,
                    n,
                    0,
                    out.as_mut_ptr() + base_len,
                    self.ht.as_mut_ptr(),
                    eff_accel,
                    ep,
                )
            }
        };
        unsafe out.set_len(base_len.wrapping_add(written));
    }

    /// Compress `src` into a newly allocated LZ4-HC block at compression `level` (`3..=12`).
    pub fn compress_block_hc(self: &mut Lz4Compressor, src: []u8, level: u32) Vector<u8> {
        let mut out = Vector::<u8>::new();
        self.compress_block_hc_into(src, level, &mut out);
        return out;
    }

    /// Append the LZ4-HC block encoding of `src` at compression `level` (`3..=12`) to `out`.
    pub fn compress_block_hc_into(self: &mut Lz4Compressor, src: []u8, level: u32, out: &mut Vector<u8>) {
        let n = src.len();
        if n == 0 {
            return;
        }
        if level < 3 {
            self.compress_block_with_accel(src, 1, out);
            return;
        }
        let use_opt = level >= 10;
        let ep = self.prepare_hc(n, use_opt);
        let base_len = out.len();
        let bound = compress_block_bound(n).wrapping_add(TAIL_SLACK);
        out.reserve(bound);
        let mut next_to_update: usize = 0;
        let written = if use_opt {
            unsafe compress_block_hc_opt(
                src.as_ptr(),
                0,
                n,
                0,
                out.as_mut_ptr() + base_len,
                self.hc_head.as_mut_ptr(),
                self.hc_chain.as_mut_ptr(),
                ep,
                level,
                &mut next_to_update,
                self.opt_buf.as_mut_ptr(),
            )
        } else {
            unsafe compress_block_hc_lazy(
                src.as_ptr(),
                0,
                n,
                0,
                out.as_mut_ptr() + base_len,
                self.hc_head.as_mut_ptr(),
                self.hc_chain.as_mut_ptr(),
                ep,
                level,
                &mut next_to_update,
            )
        };
        unsafe out.set_len(base_len.wrapping_add(written));
    }

    // Internal linked-block compressor over contiguous `buf[start..end]` with prefix `buf[min_pos..start]`.
    // Reuses `ht` / `hc_head` across consecutive blocks in the same buffer without copying history.
    pub(package) fn compress_linked_range(
        self: &mut Lz4Compressor,
        buf: []u8,
        start: usize,
        end: usize,
        min_pos: usize,
        level: u32,
        ep: u32,
        next_to_update: &mut usize,
        out: &mut Vector<u8>,
    ) {
        let n = end.wrapping_sub(start);
        if n == 0 {
            return;
        }
        let base_len = out.len();
        let bound = compress_block_bound(n).wrapping_add(TAIL_SLACK);
        out.reserve(bound);
        let written = if level < 3 {
            unsafe compress_block_fast_u32::<1, 1>(
                buf.as_ptr(),
                start,
                end,
                min_pos,
                out.as_mut_ptr() + base_len,
                self.ht.as_mut_ptr(),
                1,
                ep,
            )
        } else if level >= 10 {
            unsafe compress_block_hc_opt(
                buf.as_ptr(),
                start,
                end,
                min_pos,
                out.as_mut_ptr() + base_len,
                self.hc_head.as_mut_ptr(),
                self.hc_chain.as_mut_ptr(),
                ep,
                level,
                next_to_update,
                self.opt_buf.as_mut_ptr(),
            )
        } else {
            unsafe compress_block_hc_lazy(
                buf.as_ptr(),
                start,
                end,
                min_pos,
                out.as_mut_ptr() + base_len,
                self.hc_head.as_mut_ptr(),
                self.hc_chain.as_mut_ptr(),
                ep,
                level,
                next_to_update,
            )
        };
        unsafe out.set_len(base_len.wrapping_add(written));
    }

    pub(package) fn begin_linked_session(self: &mut Lz4Compressor, total_len: usize, level: u32) u32 {
        if level < 3 {
            return self.prepare_fast_epoch(total_len);
        }
        return self.prepare_hc(total_len, level >= 10);
    }

    // Seed hash table with a contiguous prefix `buf[0..prefix_len]` for streaming linked blocks.
    pub(package) const fn seed_fast_prefix(self: &mut Lz4Compressor, buf: []u8, prefix_len: usize, ep: u32) {
        if prefix_len < 8 {
            return;
        }
        let p = buf.as_ptr();
        let lim = prefix_len.wrapping_sub(7);
        let mut i: usize = 0;
        while i < lim {
            self.ht[hash6(unsafe read_le_u64(p + i))] = ep.wrapping_add(i as u32);
            i = i.wrapping_add(3);
        }
    }
}

/// Compress `src` into a raw LZ4 block using default fast acceleration (`1`).
pub fn compress_block(src: []u8) Vector<u8> {
    let mut out = Vector::<u8>::new();
    compress_block_with_accel(src, 1, &mut out);
    return out;
}

/// Append the fast raw LZ4 block encoding of `src` to `out`.
pub fn compress_block_into(src: []u8, out: &mut Vector<u8>) {
    compress_block_with_accel(src, 1, out);
}

/// Append the fast raw LZ4 block encoding of `src` with acceleration `accel` (`>= 1`) to `out`.
pub fn compress_block_with_accel(src: []u8, accel: u32, out: &mut Vector<u8>) {
    let n = src.len();
    if n == 0 {
        return;
    }
    let eff_accel = if accel == 0 {
        1u32
    } else {
        accel
    };
    let base_len = out.len();
    let bound = compress_block_bound(n).wrapping_add(TAIL_SLACK);
    out.reserve(bound);
    let written = if n <= MAX_DISTANCE {
        let mut ht: [u16; 8192] = [0; 8192];
        unsafe compress_block_fast_u16(src.as_ptr(), n, out.as_mut_ptr() + base_len, &mut ht[0], eff_accel)
    } else {
        let mut ht: [u32; 8192] = [0; 8192];
        if eff_accel == 1 {
            unsafe compress_block_fast_u32::<0, 1>(src.as_ptr(), 0, n, 0, out.as_mut_ptr() + base_len, &mut ht[0], 1, 0)
        } else {
            unsafe compress_block_fast_u32::<0, 0>(
                src.as_ptr(),
                0,
                n,
                0,
                out.as_mut_ptr() + base_len,
                &mut ht[0],
                eff_accel,
                0,
            )
        }
    };
    unsafe out.set_len(base_len.wrapping_add(written));
}

/// Compress `src` into a raw LZ4-HC block at compression `level` (`3..=12`).
pub fn compress_block_hc(src: []u8, level: u32) Vector<u8> {
    let mut out = Vector::<u8>::new();
    compress_block_hc_into(src, level, &mut out);
    return out;
}

/// Append the raw LZ4-HC block encoding of `src` at compression `level` (`3..=12`) to `out`.
pub fn compress_block_hc_into(src: []u8, level: u32, out: &mut Vector<u8>) {
    if src.len() == 0 {
        return;
    }
    if level < 3 {
        compress_block_with_accel(src, 1, out);
        return;
    }
    let mut comp = Lz4Compressor::new();
    comp.compress_block_hc_into(src, level, out);
}

/// Decompress a raw LZ4 block `src` of exact expected uncompressed length `uncompressed_len`.
pub fn decompress_block(src: []u8, uncompressed_len: usize) Result<Vector<u8>, err::CompressError> {
    let mut out = Vector::<u8>::new();
    let _ = decompress_block_into(src, uncompressed_len, &mut out)?;
    return Ok(out);
}

/// Decompress a raw LZ4 block `src` of exact expected length `uncompressed_len`, appending to `out`.
///
/// Rejects truncated streams, invalid back-references, trailing bytes, or any decoded length
/// differing from `uncompressed_len`; on error `out` is restored to its original length.
pub fn decompress_block_into(src: []u8, uncompressed_len: usize, out: &mut Vector<u8>) Result<usize, err::CompressError> {
    let base_len = out.len();
    if uncompressed_len == 0 {
        if src.len() == 0 || src.len() == 1 && src[0] == 0 {
            return Ok(0);
        }
        return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, 0));
    }
    if src.len() == 0 {
        return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, 0));
    }
    out.reserve(uncompressed_len.wrapping_add(TAIL_SLACK));
    let res = unsafe decompress_block_fast_kernel::<0>(
        src.as_ptr(),
        src.len(),
        out.as_mut_ptr() + base_len,
        uncompressed_len,
        0,
    );
    return switch res {
        Ok(written) => {
            if written != uncompressed_len {
                out.truncate(base_len);
                Err(err::CompressError::new(err::CompressErrorKind::CorruptData, src.len()))
            } else {
                unsafe out.set_len(base_len.wrapping_add(written));
                Ok(written)
            }
        },
        Err(e) => {
            out.truncate(base_len);
            Err(e)
        },
    };
}

/// Decompress a raw LZ4 block `src` bounded by `max_out` uncompressed bytes, appending to `out`.
///
/// Returns the exact number of bytes written; on error `out` is restored to its original length.
pub fn decompress_block_with_limits(src: []u8, max_out: usize, out: &mut Vector<u8>) Result<usize, err::CompressError> {
    let base_len = out.len();
    if src.len() == 0 {
        return Ok(0);
    }
    out.reserve(max_out.wrapping_add(TAIL_SLACK));
    let res = unsafe decompress_block_fast_kernel::<0>(src.as_ptr(), src.len(), out.as_mut_ptr() + base_len, max_out, 0);
    return switch res {
        Ok(written) => {
            unsafe out.set_len(base_len.wrapping_add(written));
            Ok(written)
        },
        Err(e) => {
            out.truncate(base_len);
            Err(e)
        },
    };
}

/// Decompress a raw LZ4 block `src` using up to the last 64 KiB of `dict` as a prefix dictionary.
///
/// Appends decoded bytes to `out` up to `max_out` and returns the written byte count; on error
/// `out` is restored to its original length.
pub fn decompress_block_with_dict(src: []u8, dict: []u8, max_out: usize, out: &mut Vector<u8>) Result<
    usize,
    err::CompressError
> {
    if dict.len() == 0 {
        return decompress_block_with_limits(src, max_out, out);
    }
    let base_len = out.len();
    if src.len() == 0 {
        return Ok(0);
    }
    let d_slice = if dict.len() > DICT_WINDOW {
        dict[dict.len().wrapping_sub(DICT_WINDOW)..dict.len()]
    } else {
        dict
    };
    out.reserve(max_out.wrapping_add(TAIL_SLACK));
    let res = unsafe decompress_block_dict_kernel(
        src.as_ptr(),
        src.len(),
        d_slice.as_ptr(),
        d_slice.len(),
        out.as_mut_ptr() + base_len,
        max_out,
    );
    return switch res {
        Ok(written) => {
            unsafe out.set_len(base_len.wrapping_add(written));
            Ok(written)
        },
        Err(e) => {
            out.truncate(base_len);
            Err(e)
        },
    };
}

// Internal zero-copy linked-block decoder where `prefix_len` bytes immediately precede `out[out.len()]`.
pub(package) fn decompress_block_with_prefix(src: []u8, prefix_len: usize, max_out: usize, out: &mut Vector<u8>) Result<
    usize,
    err::CompressError
> {
    let base_len = out.len();
    if src.len() == 0 {
        return Ok(0);
    }
    let eff_prefix = if prefix_len > DICT_WINDOW {
        DICT_WINDOW
    } else {
        prefix_len
    };
    out.reserve(max_out.wrapping_add(TAIL_SLACK));
    let res = unsafe decompress_block_fast_kernel::<1>(
        src.as_ptr(),
        src.len(),
        out.as_mut_ptr() + base_len,
        max_out,
        eff_prefix,
    );
    return switch res {
        Ok(written) => {
            unsafe out.set_len(base_len.wrapping_add(written));
            Ok(written)
        },
        Err(e) => {
            out.truncate(base_len);
            Err(e)
        },
    };
}
