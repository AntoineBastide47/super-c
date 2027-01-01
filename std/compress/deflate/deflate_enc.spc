// Multi-level RFC 1951 DEFLATE compressor (levels 0..=12) targeting libdeflate/zlib-ng speed.
// Specializes hot LZ77 loops via const generics: level 0 stored, level 1 turbo 1-way greedy with
// adaptive skip, levels 2..=4 fast hash-chain, levels 5..=6 lazy 3+4-byte hash-chain, levels 7..=9
// deep lazy2, and levels 10..=12 near-optimal multi-pass DP parsing. Reuses all scratch buffers.
import std::compress::deflate::tables as tbl;
import std::compress::lz as lz;
import std::mem::ptr;
import std::simd as simd;

const WINDOW_SIZE: usize = 32768;
const WINDOW_MASK: usize = 32767;
const MIN_MATCH: usize = 3;
const MAX_MATCH: usize = 258;

const HASH1_BITS: u32 = 13;
const HASH1_SIZE: usize = 8192;
const HASH4_BITS: u32 = 16;
const HASH4_SIZE: usize = 65536;
const HASH3_BITS: u32 = 15;
const HASH3_SIZE: usize = 32768;

const HASH_MULT4: u32 = 0x1E35A7BD;
const HASH_MULT3: u32 = 0x506D32A7;

// Const-generic LZ77 specialization modes (eliminates level branching inside hot loops).
const MODE_TURBO: u32 = 1;
const MODE_FAST: u32 = 2;
const MODE_LAZY: u32 = 3;
const MODE_LAZY2: u32 = 4;

// Compact 8-byte LZ77 sequence record packed into a single `u64`:
// bits `0..=31` preceding literal run length, bits `32..=40` match length (`0` or `3..=258`),
// bits `41..=45` precomputed distance symbol (`0..=29`), bits `48..=63` match distance (`0` or `1..=32768`).
@always_inline
const fn pack_seq(litrunlen: u32, length: usize, dist: u32, dsym: usize) u64 {
    return litrunlen as u64 | length as u64 << 32 | dsym as u64 << 41 | dist as u64 << 48;
}

// Candidate match stored by the near-optimal parser (levels 10..=12), packed into a single `u32`:
// bits `0..=8` match length (`3..=258`), bits `9..=13` precomputed distance symbol (`0..=29`),
// bits `16..=30` match distance (`1..=32767`).
@always_inline
const fn pack_opt_match(len: usize, dsym: u32, dist: u32) u32 {
    return len as u32 | dsym << 9 | dist << 16;
}

// Compile-time pre-packed fixed Huffman tables for zero-setup fixed block emission.
const fn make_fixed_lit_packed() [u32; 257] {
    let mut t: [u32; 257] = [0; 257];
    for i in 0..257usize {
        t[i] = tbl::FIXED_LITLEN_CODE[i] as u32 | tbl::FIXED_LITLEN_LEN[i] as u32 << 16;
    }
    return t;
}

const fn make_fixed_len_packed() [u32; 259] {
    let mut t: [u32; 259] = [0; 259];
    for mlen in 3..259usize {
        let lsym = tbl::LEN_SYM_LUT[mlen] as usize;
        let cw: u32 = tbl::FIXED_LITLEN_CODE[lsym];
        let cl: u32 = tbl::FIXED_LITLEN_LEN[lsym];
        let exv: u32 = tbl::LEN_EXTRA_VAL_LUT[mlen];
        let exb: u32 = tbl::LEN_EXTRA_BITS_LUT[mlen];
        let combined = cw | exv << cl;
        let total = cl.wrapping_add(exb);
        t[mlen] = combined | total << 24;
    }
    return t;
}

const fn make_fixed_dist_packed() [u64; 30] {
    let mut t: [u64; 30] = [0; 30];
    for d in 0..30usize {
        let cw: u64 = tbl::FIXED_DIST_CODE[d];
        let cl: u64 = 5;
        let exb: u64 = tbl::DIST_EXTRA[d];
        let base: u64 = tbl::DIST_BASE[d];
        t[d] = cw | cl << 16 | exb << 24 | base << 32;
    }
    return t;
}

const FIXED_LIT_PACKED: [u32; 257] = make_fixed_lit_packed();
const FIXED_LEN_PACKED: [u32; 259] = make_fixed_len_packed();
const FIXED_DIST_PACKED: [u64; 30] = make_fixed_dist_packed();

// Dynamic Huffman tables built per block.
struct HuffCodes {
    litlen_code: [u16; 288],
    litlen_len: [u8; 288],
    dist_code: [u16; 32],
    dist_len: [u8; 32],
    precode_code: [u16; 19],
    precode_len: [u8; 19],
    hlit: usize,
    hdist: usize,
    hclen: usize,
    rle_syms: [u8; 320],
    rle_extra: [u8; 320],
    rle_count: usize,
    dyn_bits: u64,
    fixed_bits: u64,
}

// 64-bit LSB bit-writer operating over a pre-reserved raw output pointer with >= 32 B slack.
struct BitWriter {
    ptr: *mut u8,
    bitbuf: u64,
    bitcount: u32,
}

@always_inline
const fn to_le_u64(x: u64) u64 {
    if ENDIAN == Endian::Big {
        return x.swap_bytes();
    }
    return x;
}

@always_inline
unsafe const fn read_le_u32(p: *const u8) u32 {
    let v = ptr::read_unaligned::<u32>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
unsafe const fn read_le_u64(p: *const u8) u64 {
    let v = ptr::read_unaligned::<u64>(p);
    if ENDIAN == Endian::Big {
        return v.swap_bytes();
    }
    return v;
}

@always_inline
const fn hash4(v: u32, bits: u32) usize {
    return (v.wrapping_mul(HASH_MULT4) >> 32u32.wrapping_sub(bits)) as usize;
}

@always_inline
const fn hash3(v: u32) usize {
    return ((v & 0xFFFFFF).wrapping_mul(HASH_MULT3) >> 32u32.wrapping_sub(HASH3_BITS)) as usize;
}

@always_inline
unsafe const fn bw_flush_branchless(bw: &mut BitWriter) {
    ptr::write_unaligned::<u64>(bw.ptr, to_le_u64(bw.bitbuf));
    let bytes = bw.bitcount >> 3;
    bw.ptr = bw.ptr + bytes as usize;
    bw.bitbuf >>= bw.bitcount & 56;
    bw.bitcount &= 7;
}

@always_inline
unsafe const fn bw_put(bw: &mut BitWriter, bits: u64, n: u32) {
    bw.bitbuf |= bits << (bw.bitcount & 63);
    bw.bitcount = bw.bitcount.wrapping_add(n);
    if bw.bitcount >= 56 {
        bw_flush_branchless(bw);
    }
}

// Build length-limited canonical Huffman codes (`max_bits <= 15` or `7`) via Moffat-Katajainen
// in-place construction + guaranteed Kraft-exact length repair.
const fn build_huffman_codes(
    freqs: []u32,
    num_syms: usize,
    max_bits: usize,
    force_complete: bool,
    out_codes: []mut u16,
    out_lens: []mut u8,
) {
    for i in 0..num_syms {
        out_lens[i] = 0;
        out_codes[i] = 0;
    }

    // Collect active symbols `(freq, sym)` packed as `(freq << 9) | sym` in `u64` for fast sorting.
    let mut active: [u64; 288] = [0; 288];
    let mut n: usize = 0;
    for sym in 0..num_syms {
        let f = freqs[sym];
        if f != 0 {
            active[n] = f as u64 << 9 | sym as u64;
            n += 1;
        }
    }

    if n == 0 {
        return;
    }

    if n == 1 {
        let s0 = (active[0] & 0x1FF) as usize;
        out_lens[s0] = 1;
        if force_complete && num_syms >= 2 {
            if s0 == 0 {
                out_codes[0] = 0;
                out_lens[1] = 1;
                out_codes[1] = 1;
            } else {
                out_lens[0] = 1;
                out_codes[0] = 0;
                out_codes[s0] = 1;
            }
        } else {
            out_codes[s0] = 0;
        }
        return;
    }

    // Shell sort active symbols by frequency ascending (fast on <= 288 items, zero allocations).
    let mut gap = n >> 1;
    while gap > 0 {
        let mut i = gap;
        while i < n {
            let v = active[i];
            let mut j = i;
            while j >= gap && active[j - gap] > v {
                active[j] = active[j - gap];
                j -= gap;
            }
            active[j] = v;
            i += 1;
        }
        gap >>= 1;
    }

    // Save sorted symbol IDs; extract pure frequencies for in-place Moffat-Katajainen tree build.
    let mut sorted_syms: [u16; 288] = [0; 288];
    let mut a: [u64; 288] = [0; 288];
    for i in 0..n {
        sorted_syms[i] = (active[i] & 0x1FF) as u16;
        a[i] = active[i] >> 9;
    }

    // Phase 1 (Moffat-Katajainen): combine smallest two weights in-place.
    let mut root: usize = 0;
    let mut leaf: usize = 0;
    for next in 0..n - 1 {
        // First minimum.
        if leaf >= n || root < next && a[root] < a[leaf] {
            a[next] = a[root];
            a[root] = next as u64;
            root += 1;
        } else {
            a[next] = a[leaf];
            leaf += 1;
        }
        // Second minimum.
        if leaf >= n || root < next && a[root] < a[leaf] {
            a[next] = a[next].wrapping_add(a[root]);
            a[root] = next as u64;
            root += 1;
        } else {
            a[next] = a[next].wrapping_add(a[leaf]);
            leaf += 1;
        }
    }

    // Phase 2: convert parent pointers into node depths.
    a[n - 2] = 0;
    let mut back = n - 2;
    while back > 0 {
        back -= 1;
        a[back] = a[a[back] as usize] + 1;
    }

    // Phase 3: convert internal node depths into leaf depth counts `bl_count[1..=max_bits]`.
    let mut bl_count: [u32; 16] = [0; 16];
    let mut avail: usize = 1;
    let mut used: usize = 0;
    let mut depth: usize = 0;
    let mut r_idx: isize = n as isize - 2;
    let mut assigned: usize = 0;
    while avail > 0 {
        while r_idx >= 0 && a[r_idx as usize] as usize == depth {
            used += 1;
            r_idx -= 1;
        }
        while avail > used {
            let clamped = if depth > max_bits {
                max_bits
            } else {
                depth
            };
            bl_count[clamped] += 1;
            assigned += 1;
            avail -= 1;
        }
        avail = 2 * used;
        depth += 1;
        used = 0;
    }

    // Phase 4: Kraft-exact length limiting when any leaf exceeded `max_bits`.
    let target_kraft: u32 = 1u32 << max_bits as u32;
    let mut kraft: u32 = 0;
    for l in 1..max_bits + 1 {
        kraft = kraft.wrapping_add(bl_count[l] << (max_bits - l) as u32);
    }
    while kraft > target_kraft {
        let mut l = max_bits - 1;
        while l > 0 && bl_count[l] == 0 {
            l -= 1;
        }
        bl_count[l] -= 1;
        bl_count[l + 1] += 1;
        kraft -= 1u32 << (max_bits - l - 1) as u32;
    }
    while kraft < target_kraft {
        let rem = target_kraft - kraft;
        let mut l = max_bits;
        while l > 1 {
            if bl_count[l] != 0 && 1u32 << (max_bits - l) as u32 <= rem {
                break;
            }
            l -= 1;
        }
        bl_count[l] -= 1;
        bl_count[l - 1] += 1;
        kraft += 1u32 << (max_bits - l) as u32;
    }

    // Assign lengths: highest-frequency symbols (`sorted_syms[n - 1]` down to `0`) get shortest codes.
    let mut sym_pos = n;
    for l in 1..max_bits + 1 {
        let cnt = bl_count[l] as usize;
        for _ in 0..cnt {
            sym_pos -= 1;
            let sym = sorted_syms[sym_pos] as usize;
            out_lens[sym] = l as u8;
        }
    }

    // Assign canonical bit-reversed codewords.
    let mut next_code: [u32; 16] = [0; 16];
    let mut code: u32 = 0;
    for bits in 1..max_bits + 1 {
        code = code + bl_count[bits - 1] << 1;
        next_code[bits] = code;
    }
    for sym in 0..num_syms {
        let l = out_lens[sym] as usize;
        if l != 0 {
            let c = next_code[l];
            next_code[l] = c + 1;
            out_codes[sym] = tbl::bitrev(c, l as u32) as u16;
        }
    }
}

// Build complete dynamic Huffman metadata + exact bit costs for fixed vs dynamic block selection.
const fn build_block_huffman(litlen_freqs: []u32, dist_freqs: []u32, max_ll_bits: usize, hc: &mut HuffCodes) {
    build_huffman_codes(litlen_freqs, 286, max_ll_bits, true, hc.litlen_code, hc.litlen_len);
    build_huffman_codes(dist_freqs, 30, 15, true, hc.dist_code, hc.dist_len);

    // Trim trailing zero lengths (RFC 1951 minimums: HLIT >= 257, HDIST >= 1).
    let mut hlit: usize = 286;
    while hlit > 257 && hc.litlen_len[hlit - 1] == 0 {
        hlit -= 1;
    }
    let mut hdist: usize = 30;
    while hdist > 1 && hc.dist_len[hdist - 1] == 0 {
        hdist -= 1;
    }
    hc.hlit = hlit;
    hc.hdist = hdist;

    // Concatenate litlen + dist lengths and RLE-encode with symbols 16, 17, 18.
    let total = hlit + hdist;
    let mut combined: [u8; 316] = [0; 316];
    for i in 0..hlit {
        combined[i] = hc.litlen_len[i];
    }
    for i in 0..hdist {
        combined[hlit + i] = hc.dist_len[i];
    }

    let mut pre_freqs: [u32; 19] = [0; 19];
    let mut rle_n: usize = 0;
    let mut i: usize = 0;
    while i < total {
        let val = combined[i];
        let mut run: usize = 1;
        while i + run < total && combined[i + run] == val {
            run += 1;
        }
        i += run;

        if val == 0 {
            while run >= 11 {
                let take = if run > 138 {
                    138usize
                } else {
                    run
                };
                hc.rle_syms[rle_n] = 18;
                hc.rle_extra[rle_n] = (take - 11) as u8;
                rle_n += 1;
                pre_freqs[18] += 1;
                run -= take;
            }
            if run >= 3 {
                hc.rle_syms[rle_n] = 17;
                hc.rle_extra[rle_n] = (run - 3) as u8;
                rle_n += 1;
                pre_freqs[17] += 1;
                run = 0;
            }
            while run > 0 {
                hc.rle_syms[rle_n] = 0;
                hc.rle_extra[rle_n] = 0;
                rle_n += 1;
                pre_freqs[0] += 1;
                run -= 1;
            }
        } else {
            hc.rle_syms[rle_n] = val;
            hc.rle_extra[rle_n] = 0;
            rle_n += 1;
            pre_freqs[val as usize] += 1;
            run -= 1;
            while run >= 3 {
                let take = if run > 6 {
                    6usize
                } else {
                    run
                };
                hc.rle_syms[rle_n] = 16;
                hc.rle_extra[rle_n] = (take - 3) as u8;
                rle_n += 1;
                pre_freqs[16] += 1;
                run -= take;
            }
            while run > 0 {
                hc.rle_syms[rle_n] = val;
                hc.rle_extra[rle_n] = 0;
                rle_n += 1;
                pre_freqs[val as usize] += 1;
                run -= 1;
            }
        }
    }
    hc.rle_count = rle_n;

    build_huffman_codes(pre_freqs, 19, 7, true, hc.precode_code, hc.precode_len);

    let mut hclen: usize = 19;
    while hclen > 4 && hc.precode_len[tbl::PRECODE_ORDER[hclen - 1] as usize] == 0 {
        hclen -= 1;
    }
    hc.hclen = hclen;

    // Exact bit cost of dynamic header + body vs fixed header + body.
    let mut dyn_bits: u64 = 3 + 14 + hclen as u64 * 3;
    for s in 0..19usize {
        if pre_freqs[s] != 0 {
            let extra: u64 = if s == 16 {
                2
            } else if s == 17 {
                3
            } else if s == 18 {
                7
            } else {
                0
            };
            dyn_bits += pre_freqs[s] as u64 * (hc.precode_len[s] as u64 + extra);
        }
    }

    let mut fixed_bits: u64 = 3;
    for s in 0..257usize {
        let f = litlen_freqs[s] as u64;
        if f != 0 {
            dyn_bits += f * hc.litlen_len[s] as u64;
            fixed_bits += f * tbl::FIXED_LITLEN_LEN[s] as u64;
        }
    }
    for s in 257..286usize {
        let f = litlen_freqs[s] as u64;
        if f != 0 {
            let ex: u64 = tbl::LEN_EXTRA[s - 257];
            dyn_bits += f * (hc.litlen_len[s] as u64 + ex);
            fixed_bits += f * (tbl::FIXED_LITLEN_LEN[s] as u64 + ex);
        }
    }
    for s in 0..30usize {
        let f = dist_freqs[s] as u64;
        if f != 0 {
            let ex: u64 = tbl::DIST_EXTRA[s];
            dyn_bits += f * (hc.dist_len[s] as u64 + ex);
            fixed_bits += f * (5u64 + ex);
        }
    }
    hc.dyn_bits = dyn_bits;
    hc.fixed_bits = fixed_bits;
}

// Pure-leaf branchless Huffman sequence emitter using packed tables and 64-bit unaligned writes.
// When `SINGLE_FLUSH4` is true (`max_lit_len <= 13`), 4 literals (`<= 7 + 52 = 59 <= 64` bits)
// pack into a single 64-bit store instead of two. All shifts are masked (`& 63` / `& 56`) so
// codegen emits zero shift-range checks in the hot loop.
@noinline
unsafe const fn emit_sequences_fast<const SINGLE_FLUSH4: u32>(
    bw: &mut BitWriter,
    src: *const u8,
    seqs: *const u64,
    num_seqs: usize,
    lit_packed: *const u32,
    len_packed: *const u32,
    dist_packed: *const u64,
) {
    let mut out_ptr = bw.ptr;
    let mut bitbuf = bw.bitbuf;
    let mut bitcount = bw.bitcount;

    // Normalize bitcount to `0..=7` once before entering the hot loop.
    if bitcount >= 8 {
        ptr::write_unaligned::<u64>(out_ptr, to_le_u64(bitbuf));
        out_ptr = out_ptr + (bitcount >> 3) as usize;
        bitbuf >>= bitcount & 56;
        bitcount &= 7;
    }

    let mut lit_ptr = src;
    let mut sp = seqs;
    let sp_end = seqs + num_seqs;

    while sp < sp_end {
        let seq = *sp;
        sp = sp + 1;
        let lits = (seq & 0xFFFF_FFFF) as usize;
        let lit_end = lit_ptr + lits;

        // Emit literals in 4-byte bursts (`1 u32 load`, power-of-2 stride avoids divide-by-3).
        if lits >= 4 {
            let lit_end4 = lit_end - 4;
            while lit_ptr <= lit_end4 {
                let w = read_le_u32(lit_ptr);
                lit_ptr = lit_ptr + 4;
                let p0 = *(lit_packed + (w & 0xFF) as usize);
                let p1 = *(lit_packed + (w >> 8 & 0xFF) as usize);
                let p2 = *(lit_packed + (w >> 16 & 0xFF) as usize);
                let p3 = *(lit_packed + (w >> 24) as usize);

                bitbuf |= (p0 & 0xFFFF) as u64 << (bitcount & 63);
                bitcount = bitcount.wrapping_add(p0 >> 16);
                bitbuf |= (p1 & 0xFFFF) as u64 << (bitcount & 63);
                bitcount = bitcount.wrapping_add(p1 >> 16);

                if SINGLE_FLUSH4 == 0 {
                    ptr::write_unaligned::<u64>(out_ptr, to_le_u64(bitbuf));
                    out_ptr = out_ptr + (bitcount >> 3) as usize;
                    bitbuf >>= bitcount & 56;
                    bitcount &= 7;
                }

                bitbuf |= (p2 & 0xFFFF) as u64 << (bitcount & 63);
                bitcount = bitcount.wrapping_add(p2 >> 16);
                bitbuf |= (p3 & 0xFFFF) as u64 << (bitcount & 63);
                bitcount = bitcount.wrapping_add(p3 >> 16);

                ptr::write_unaligned::<u64>(out_ptr, to_le_u64(bitbuf));
                out_ptr = out_ptr + (bitcount >> 3) as usize;
                bitbuf >>= bitcount & 56;
                bitcount &= 7;
            }
        }
        if lit_ptr < lit_end {
            // Remaining 1..=3 literals (`<= 7 + 45 = 52 < 64` bits) in ONE flush.
            let p0 = *(lit_packed + (*lit_ptr) as usize);
            lit_ptr = lit_ptr + 1;
            bitbuf |= (p0 & 0xFFFF) as u64 << (bitcount & 63);
            bitcount = bitcount.wrapping_add(p0 >> 16);
            if lit_ptr < lit_end {
                let p1 = *(lit_packed + (*lit_ptr) as usize);
                lit_ptr = lit_ptr + 1;
                bitbuf |= (p1 & 0xFFFF) as u64 << (bitcount & 63);
                bitcount = bitcount.wrapping_add(p1 >> 16);
                if lit_ptr < lit_end {
                    let p2 = *(lit_packed + (*lit_ptr) as usize);
                    lit_ptr = lit_ptr + 1;
                    bitbuf |= (p2 & 0xFFFF) as u64 << (bitcount & 63);
                    bitcount = bitcount.wrapping_add(p2 >> 16);
                }
            }
            ptr::write_unaligned::<u64>(out_ptr, to_le_u64(bitbuf));
            out_ptr = out_ptr + (bitcount >> 3) as usize;
            bitbuf >>= bitcount & 56;
            bitcount &= 7;
        }

        // Emit match (`<= 7 + 20 + 15 + 13 = 55 < 64` bits) in ONE branchless flush.
        let mlen = (seq >> 32 & 0x1FF) as usize;
        if likely(mlen != 0) {
            let lp = *(len_packed + mlen);
            bitbuf |= (lp & 0xFF_FFFF) as u64 << (bitcount & 63);
            bitcount = bitcount.wrapping_add(lp >> 24);

            let dsym = (seq >> 41 & 31) as usize;
            let dist = (seq >> 48) as u32;
            let dp = *(dist_packed + dsym);
            let d_code = dp & 0xFFFF;
            let d_len = (dp >> 16 & 0xFF) as u32;
            let d_exb = (dp >> 24 & 0xFF) as u32;
            let d_base = (dp >> 32) as u32;
            let dex_val: u64 = dist.wrapping_sub(d_base);

            bitbuf |= d_code << (bitcount & 63);
            bitcount = bitcount.wrapping_add(d_len);
            bitbuf |= dex_val << (bitcount & 63);
            bitcount = bitcount.wrapping_add(d_exb);

            ptr::write_unaligned::<u64>(out_ptr, to_le_u64(bitbuf));
            out_ptr = out_ptr + (bitcount >> 3) as usize;
            bitbuf >>= bitcount & 56;
            bitcount &= 7;

            lit_ptr = lit_ptr + mlen;
        }
    }

    // Emit EOB symbol (256).
    let peob = *(lit_packed + 256);
    bitbuf |= (peob & 0xFFFF) as u64 << (bitcount & 63);
    bitcount = bitcount.wrapping_add(peob >> 16);
    ptr::write_unaligned::<u64>(out_ptr, to_le_u64(bitbuf));
    out_ptr = out_ptr + (bitcount >> 3) as usize;
    bitbuf >>= bitcount & 56;
    bitcount &= 7;

    bw.ptr = out_ptr;
    bw.bitbuf = bitbuf;
    bw.bitcount = bitcount;
}

// Emit stored block(s) for `block_data` (`<= 65535` bytes per stored block).
fn emit_stored_blocks(block_data: []u8, is_final: bool, bitbuf: &mut u64, bitcount: &mut u32, out: &mut Vector<u8>) {
    let n = block_data.len();
    let mut off: usize = 0;
    loop {
        let rem = n - off;
        let chunk = if rem > 65535 {
            65535usize
        } else {
            rem
        };
        let chunk_final = is_final && off + chunk == n;

        // Reserve space for header + payload + flush margin.
        out.reserve(chunk + 32);
        let start_len = out.len();
        let mut bw = BitWriter {
            ptr: unsafe {
                out.as_mut_ptr() + start_len
            },
            bitbuf: *bitbuf,
            bitcount: *bitcount,
        };
        unsafe {
            // BFINAL (1 bit) + BTYPE=00 (2 bits).
            let hdr: u64 = if chunk_final {
                1
            } else {
                0
            };
            bw_put(&mut bw, hdr, 3);
            // Align to next byte boundary.
            let pad = 8u32.wrapping_sub(bw.bitcount & 7) & 7;
            if pad != 0 {
                bw_put(&mut bw, 0, pad);
            }
            bw_flush_branchless(&mut bw);
            // Write LEN and NLEN (little-endian u16).
            let len16 = chunk as u16;
            let nlen16 = ~len16;
            let hdr32: u32 = len16 as u32 | nlen16 as u32 << 16;
            let le32 = if ENDIAN == Endian::Big {
                hdr32.swap_bytes()
            } else {
                hdr32
            };
            ptr::write_unaligned::<u32>(bw.ptr, le32);
            bw.ptr = bw.ptr + 4;
            if chunk > 0 {
                ptr::copy_nonoverlapping(block_data.as_ptr() + off, bw.ptr, chunk);
                bw.ptr = bw.ptr + chunk;
            }
            let new_len = bw.ptr as usize - out.as_mut_ptr() as usize;
            out.set_len(new_len);
        }
        let next_bb = bw.bitbuf;
        let next_bc = bw.bitcount;
        *bitbuf = next_bb;
        *bitcount = next_bc;

        off += chunk;
        if off >= n {
            break;
        }
    }
}

// Choose minimum-bit encoding (Stored vs Fixed vs Dynamic) for a parsed block and emit it.
fn flush_parsed_block(
    block_src: []u8,
    seqs: []u64,
    litlen_freqs: []u32,
    dist_freqs: []u32,
    max_ll_bits: usize,
    is_final: bool,
    hc: &mut HuffCodes,
    bitbuf: &mut u64,
    bitcount: &mut u32,
    out: &mut Vector<u8>,
) {
    let blen = block_src.len();
    build_block_huffman(litlen_freqs, dist_freqs, max_ll_bits, hc);

    // Exact stored bit cost (including padding to next byte boundary).
    let align_pad: u64 = 8u32.wrapping_sub(*bitcount + 3 & 7) & 7;
    let num_stored_chunks: u64 = if blen == 0 {
        1
    } else {
        ((blen + 65534) / 65535) as u64
    };
    let stored_bits: u64 = 3 + align_pad + num_stored_chunks * 32 + (num_stored_chunks - 1) * 3 + blen as u64 * 8;

    if stored_bits <= hc.fixed_bits && stored_bits <= hc.dyn_bits {
        emit_stored_blocks(block_src, is_final, bitbuf, bitcount, out);
        return;
    }

    let use_dynamic = hc.dyn_bits < hc.fixed_bits;
    let chosen_bits = if use_dynamic {
        hc.dyn_bits
    } else {
        hc.fixed_bits
    };
    let need_bytes = (chosen_bits + (*bitcount) as u64 + 7 >> 3) as usize + 64;
    out.reserve(need_bytes);

    let start_len = out.len();
    let mut bw = BitWriter {
        ptr: unsafe {
            out.as_mut_ptr() + start_len
        },
        bitbuf: *bitbuf,
        bitcount: *bitcount,
    };

    unsafe {
        let bfinal: u64 = if is_final {
            1
        } else {
            0
        };
        if use_dynamic {
            bw_put(&mut bw, bfinal | 2u64 << 1, 3);
            bw_put(&mut bw, (hc.hlit - 257) as u64, 5);
            bw_put(&mut bw, (hc.hdist - 1) as u64, 5);
            bw_put(&mut bw, (hc.hclen - 4) as u64, 4);
            for i in 0..hc.hclen {
                let slot = tbl::PRECODE_ORDER[i] as usize;
                bw_put(&mut bw, hc.precode_len[slot], 3);
            }
            for i in 0..hc.rle_count {
                let sym = hc.rle_syms[i] as usize;
                bw_put(&mut bw, hc.precode_code[sym], hc.precode_len[sym]);
                if sym == 16 {
                    bw_put(&mut bw, hc.rle_extra[i], 2);
                } else if sym == 17 {
                    bw_put(&mut bw, hc.rle_extra[i], 3);
                } else if sym == 18 {
                    bw_put(&mut bw, hc.rle_extra[i], 7);
                }
            }
            let mut lit_packed: [u32; 257] = [0; 257];
            let mut max_lit_len: u8 = 0;
            for i in 0..256usize {
                let ll = hc.litlen_len[i];
                if ll > max_lit_len {
                    max_lit_len = ll;
                }
                lit_packed[i] = hc.litlen_code[i] as u32 | ll as u32 << 16;
            }
            lit_packed[256] = hc.litlen_code[256] as u32 | hc.litlen_len[256] as u32 << 16;
            let mut len_packed: [u32; 259] = [0; 259];
            for mlen in 3..259usize {
                let lsym = tbl::LEN_SYM_LUT[mlen] as usize;
                let cw: u32 = hc.litlen_code[lsym];
                let cl: u32 = hc.litlen_len[lsym];
                let exv: u32 = tbl::LEN_EXTRA_VAL_LUT[mlen];
                let exb: u32 = tbl::LEN_EXTRA_BITS_LUT[mlen];
                len_packed[mlen] = cw | exv << (cl & 31) | cl.wrapping_add(exb) << 24;
            }
            let mut dist_packed: [u64; 30] = [0; 30];
            for d in 0..30usize {
                let cw: u64 = hc.dist_code[d];
                let cl: u64 = hc.dist_len[d];
                let exb: u64 = tbl::DIST_EXTRA[d];
                let base: u64 = tbl::DIST_BASE[d];
                dist_packed[d] = cw | cl << 16 | exb << 24 | base << 32;
            }
            if max_lit_len <= 13 {
                emit_sequences_fast::<1>(
                    &mut bw,
                    block_src.as_ptr(),
                    seqs.as_ptr(),
                    seqs.len(),
                    &lit_packed[0],
                    &len_packed[0],
                    &dist_packed[0],
                );
            } else {
                emit_sequences_fast::<0>(
                    &mut bw,
                    block_src.as_ptr(),
                    seqs.as_ptr(),
                    seqs.len(),
                    &lit_packed[0],
                    &len_packed[0],
                    &dist_packed[0],
                );
            }
        } else {
            bw_put(&mut bw, bfinal | 1u64 << 1, 3);
            emit_sequences_fast::<1>(
                &mut bw,
                block_src.as_ptr(),
                seqs.as_ptr(),
                seqs.len(),
                &FIXED_LIT_PACKED[0],
                &FIXED_LEN_PACKED[0],
                &FIXED_DIST_PACKED[0],
            );
        }
        let new_len = bw.ptr as usize - out.as_mut_ptr() as usize;
        out.set_len(new_len);
    }
    let next_bb = bw.bitbuf;
    let next_bc = bw.bitcount;
    *bitbuf = next_bb;
    *bitcount = next_bc;
}

// ============================================================================
// Level 1 (MODE_TURBO): pure-leaf 1-way greedy hash-table LZ77 with deferred literal histogram.
// ============================================================================

@noinline
unsafe const fn tally_literals_long(mut p: *const u8, end: *const u8, litlen_freqs: *mut u32) {
    let end4 = end - 4;
    while p <= end4 {
        let w = read_le_u32(p);
        p = p + 4;
        let b0 = (w & 0xFF) as usize;
        let b1 = (w >> 8 & 0xFF) as usize;
        let b2 = (w >> 16 & 0xFF) as usize;
        let b3 = (w >> 24) as usize;
        *(litlen_freqs + b0) = (*(litlen_freqs + b0)).wrapping_add(1);
        *(litlen_freqs + b1) = (*(litlen_freqs + b1)).wrapping_add(1);
        *(litlen_freqs + b2) = (*(litlen_freqs + b2)).wrapping_add(1);
        *(litlen_freqs + b3) = (*(litlen_freqs + b3)).wrapping_add(1);
    }
    if p < end {
        let b0 = (*p) as usize;
        *(litlen_freqs + b0) = (*(litlen_freqs + b0)).wrapping_add(1);
        p = p + 1;
        if p < end {
            let b1 = (*p) as usize;
            *(litlen_freqs + b1) = (*(litlen_freqs + b1)).wrapping_add(1);
            p = p + 1;
            if p < end {
                let b2 = (*p) as usize;
                *(litlen_freqs + b2) = (*(litlen_freqs + b2)).wrapping_add(1);
            }
        }
    }
}

@always_inline
unsafe const fn tally_literals(mut p: *const u8, end: *const u8, litlen_freqs: *mut u32) {
    let len = (end as usize).wrapping_sub(p as usize);
    if unlikely(len >= 4) {
        tally_literals_long(p, end, litlen_freqs);
        return;
    }
    let b0 = (*p) as usize;
    *(litlen_freqs + b0) = (*(litlen_freqs + b0)).wrapping_add(1);
    p = p + 1;
    if p < end {
        let b1 = (*p) as usize;
        *(litlen_freqs + b1) = (*(litlen_freqs + b1)).wrapping_add(1);
        p = p + 1;
        if p < end {
            let b2 = (*p) as usize;
            *(litlen_freqs + b2) = (*(litlen_freqs + b2)).wrapping_add(1);
        }
    }
}

@noinline
unsafe const fn lz77_turbo_window_block(
    src_base: *const u8,
    block_start: usize,
    block_end: usize,
    head16: *mut u16,
    seqs_out: *mut u64,
    litlen_freqs: *mut u32,
    dist_freqs: *mut u32,
) usize {
    // Full-window L1 fast path (`block_start >= WINDOW_SIZE`): zero early-window branch or table
    // zeroing, keeping `match_limit` in a register with zero spills inside the 2x-unrolled probe loop.
    let mut pos = block_start;
    let mut anchor = block_start;
    let match_limit = if block_end >= 12 {
        block_end - 12
    } else {
        0usize
    };
    let lsym_p: *const u16 = &tbl::LEN_SYM_LUT[0];
    let dsmall_p: *const u8 = &tbl::DIST_SYM_SMALL[0];
    let dbig_p: *const u8 = &tbl::DIST_SYM_BIG[0];
    let mut num_seqs: usize = 0;

    while pos <= match_limit {
        let mut cur_pos = pos;
        let mut cur_v4 = read_le_u32(src_base + cur_pos);
        let mut cur_h = hash4(cur_v4, HASH1_BITS);
        let mut skip_acc: u32 = 1u32 << 4;
        let mut dist: u32 = 0;
        let mut found = false;

        loop {
            let step = (skip_acc >> 4) as usize;
            let nxt1 = cur_pos.wrapping_add(step);
            let nxt2 = nxt1.wrapping_add(step);

            if unlikely(nxt2 > match_limit) {
                if cur_pos <= match_limit {
                    let p1 = (*(head16 + cur_h)) as u32;
                    *(head16 + cur_h) = cur_pos as u16;
                    let d1 = (cur_pos as u32).wrapping_sub(p1) & WINDOW_MASK as u32;
                    if read_le_u32(src_base + cur_pos.wrapping_sub(d1 as usize)) == cur_v4 && d1 != 0 {
                        pos = cur_pos;
                        dist = d1;
                        found = true;
                        break;
                    }
                    if nxt1 <= match_limit {
                        let v1 = read_le_u32(src_base + nxt1);
                        let h1 = hash4(v1, HASH1_BITS);
                        let p2 = (*(head16 + h1)) as u32;
                        *(head16 + h1) = nxt1 as u16;
                        let d2 = (nxt1 as u32).wrapping_sub(p2) & WINDOW_MASK as u32;
                        if read_le_u32(src_base + nxt1.wrapping_sub(d2 as usize)) == v1 && d2 != 0 {
                            pos = nxt1;
                            dist = d2;
                            found = true;
                            break;
                        }
                    }
                }
                break;
            }

            skip_acc = skip_acc.wrapping_add(3);

            let prev1 = (*(head16 + cur_h)) as u32;
            let nv1 = read_le_u32(src_base + nxt1);
            let nh1 = hash4(nv1, HASH1_BITS);
            *(head16 + cur_h) = cur_pos as u16;
            let d1 = (cur_pos as u32).wrapping_sub(prev1) & WINDOW_MASK as u32;
            if unlikely(read_le_u32(src_base + cur_pos.wrapping_sub(d1 as usize)) == cur_v4 && d1 != 0) {
                pos = cur_pos;
                dist = d1;
                found = true;
                break;
            }

            let prev2 = (*(head16 + nh1)) as u32;
            let nv2 = read_le_u32(src_base + nxt2);
            let nh2 = hash4(nv2, HASH1_BITS);
            *(head16 + nh1) = nxt1 as u16;
            let d2 = (nxt1 as u32).wrapping_sub(prev2) & WINDOW_MASK as u32;
            if unlikely(read_le_u32(src_base + nxt1.wrapping_sub(d2 as usize)) == nv1 && d2 != 0) {
                pos = nxt1;
                dist = d2;
                found = true;
                break;
            }

            cur_pos = nxt2;
            cur_v4 = nv2;
            cur_h = nh2;
        }

        if unlikely(!found) {
            break;
        }

        let cur_ptr = src_base + pos;
        let cand_ptr = cur_ptr - dist as usize;

        let diff = read_le_u64(cur_ptr + 4) ^ read_le_u64(cand_ptr + 4);
        let mlen = if likely(diff != 0) {
            4usize.wrapping_add(diff.trailing_zeros() >> 3)
        } else {
            let rem = block_end.wrapping_sub(pos);
            let max_l = if rem > MAX_MATCH {
                MAX_MATCH
            } else {
                rem
            };
            12usize.wrapping_add(lz::match_len(cur_ptr + 12, cand_ptr + 12, max_l.wrapping_sub(12)))
        };

        let litrunlen = pos.wrapping_sub(anchor) as u32;
        if litrunlen != 0 {
            tally_literals(src_base + anchor, cur_ptr, litlen_freqs);
        }

        let lsym = (*(lsym_p + mlen)) as usize;
        let dm1 = dist.wrapping_sub(1);
        let dsym = if dist <= 256 {
            (*(dsmall_p + dm1 as usize)) as usize
        } else {
            (*(dbig_p + (dm1 >> 7) as usize)) as usize
        };
        *(seqs_out + num_seqs) = pack_seq(litrunlen, mlen, dist, dsym);
        num_seqs = num_seqs.wrapping_add(1);
        *(litlen_freqs + lsym) = (*(litlen_freqs + lsym)).wrapping_add(1);
        *(dist_freqs + dsym) = (*(dist_freqs + dsym)).wrapping_add(1);

        pos = pos.wrapping_add(mlen);
        anchor = pos;
    }

    let tail_lits = block_end.wrapping_sub(anchor) as u32;
    if tail_lits != 0 {
        tally_literals(src_base + anchor, src_base + block_end, litlen_freqs);
        *(seqs_out + num_seqs) = pack_seq(tail_lits, 0, 0, 0);
        num_seqs = num_seqs.wrapping_add(1);
    }
    *(litlen_freqs + 256) = 1;
    return num_seqs;
}

@noinline
unsafe const fn lz77_turbo_block(
    src_base: *const u8,
    block_start: usize,
    block_end: usize,
    head16: *mut u16,
    seqs_out: *mut u64,
    litlen_freqs: *mut u32,
    dist_freqs: *mut u32,
) usize {
    // Sliding-window 16 KiB `u16` hash table: zeroed ONCE at `block_start == 0`, never zeroed
    // across subsequent blocks! Both loops are 100% free of window-range branches:
    // - For `pos >= 32768`: `dist = ((pos - prev_lo - 1) & 0x7FFF) + 1` is ALWAYS in `1..=32768`
    //   and `<= pos`, preserving exact distances within 32 KiB and verifying exact 4B match.
    // - For `1 <= pos < 32768`: every entry in `head16` is `< pos < 32768`, so `dist = pos - cand`
    //   is ALWAYS in `1..=32767` with zero range check.
    if unlikely(block_start == 0) {
        ptr::write_bytes(head16, 0, HASH1_SIZE);
    }
    let mut pos = if block_start == 0 {
        1usize
    } else {
        block_start
    };
    let mut anchor = block_start;
    let match_limit = if block_end >= 12 {
        block_end - 12
    } else {
        0usize
    };
    let lsym_p: *const u16 = &tbl::LEN_SYM_LUT[0];
    let dsmall_p: *const u8 = &tbl::DIST_SYM_SMALL[0];
    let dbig_p: *const u8 = &tbl::DIST_SYM_BIG[0];
    let mut num_seqs: usize = 0;

    while pos <= match_limit {
        let mut dist: u32 = 0;
        let mut found = false;

        if likely(pos >= WINDOW_SIZE) {
            // 2x-unrolled software-pipelined hash probe: hides `ldr -> mul -> ubfx` latency,
            // uses 2-insn `dist = (pos - prev_lo) & 0x7FFF` (checking `dist != 0` only on match),
            // and computes `cur_ptr`/`cand_ptr` only after exiting the miss loop.
            let mut cur_pos = pos;
            let mut cur_v4 = read_le_u32(src_base + cur_pos);
            let mut cur_h = hash4(cur_v4, HASH1_BITS);
            let mut skip_acc: u32 = 1u32 << 4;

            loop {
                let step = (skip_acc >> 4) as usize;
                let nxt1 = cur_pos.wrapping_add(step);
                let nxt2 = nxt1.wrapping_add(step);

                if unlikely(nxt2 > match_limit) {
                    if cur_pos <= match_limit {
                        let p1 = (*(head16 + cur_h)) as u32;
                        *(head16 + cur_h) = cur_pos as u16;
                        let d1 = (cur_pos as u32).wrapping_sub(p1) & WINDOW_MASK as u32;
                        if read_le_u32(src_base + cur_pos.wrapping_sub(d1 as usize)) == cur_v4 && d1 != 0 {
                            pos = cur_pos;
                            dist = d1;
                            found = true;
                            break;
                        }
                        if nxt1 <= match_limit {
                            let v1 = read_le_u32(src_base + nxt1);
                            let h1 = hash4(v1, HASH1_BITS);
                            let p2 = (*(head16 + h1)) as u32;
                            *(head16 + h1) = nxt1 as u16;
                            let d2 = (nxt1 as u32).wrapping_sub(p2) & WINDOW_MASK as u32;
                            if read_le_u32(src_base + nxt1.wrapping_sub(d2 as usize)) == v1 && d2 != 0 {
                                pos = nxt1;
                                dist = d2;
                                found = true;
                                break;
                            }
                        }
                    }
                    break;
                }

                skip_acc = skip_acc.wrapping_add(3);

                let prev1 = (*(head16 + cur_h)) as u32;
                let nv1 = read_le_u32(src_base + nxt1);
                let nh1 = hash4(nv1, HASH1_BITS);
                *(head16 + cur_h) = cur_pos as u16;
                let d1 = (cur_pos as u32).wrapping_sub(prev1) & WINDOW_MASK as u32;
                if unlikely(read_le_u32(src_base + cur_pos.wrapping_sub(d1 as usize)) == cur_v4 && d1 != 0) {
                    pos = cur_pos;
                    dist = d1;
                    found = true;
                    break;
                }

                let prev2 = (*(head16 + nh1)) as u32;
                let nv2 = read_le_u32(src_base + nxt2);
                let nh2 = hash4(nv2, HASH1_BITS);
                *(head16 + nh1) = nxt1 as u16;
                let d2 = (nxt1 as u32).wrapping_sub(prev2) & WINDOW_MASK as u32;
                if unlikely(read_le_u32(src_base + nxt1.wrapping_sub(d2 as usize)) == nv1 && d2 != 0) {
                    pos = nxt1;
                    dist = d2;
                    found = true;
                    break;
                }

                cur_pos = nxt2;
                cur_v4 = nv2;
                cur_h = nh2;
            }
        } else {
            let early_lim = if match_limit < WINDOW_SIZE {
                match_limit
            } else {
                WINDOW_SIZE - 1
            };
            // 2x-unrolled software-pipelined early-window probe (`1 <= pos < 32768`): critical
            // for `gzip-parallel-L1` where every ~150 KiB chunk starts at `pos == 1`.
            let mut cur_pos = pos;
            let mut cur_v4 = read_le_u32(src_base + cur_pos);
            let mut cur_h = hash4(cur_v4, HASH1_BITS);
            let mut skip_acc: u32 = 1u32 << 4;

            loop {
                let step = (skip_acc >> 4) as usize;
                let nxt1 = cur_pos.wrapping_add(step);
                let nxt2 = nxt1.wrapping_add(step);

                if unlikely(nxt2 > early_lim) {
                    if cur_pos <= early_lim {
                        let c1 = (*(head16 + cur_h)) as usize;
                        *(head16 + cur_h) = cur_pos as u16;
                        if read_le_u32(src_base + c1) == cur_v4 {
                            pos = cur_pos;
                            dist = cur_pos.wrapping_sub(c1) as u32;
                            found = true;
                            break;
                        }
                        if nxt1 <= early_lim {
                            let v1 = read_le_u32(src_base + nxt1);
                            let h1 = hash4(v1, HASH1_BITS);
                            let c2 = (*(head16 + h1)) as usize;
                            *(head16 + h1) = nxt1 as u16;
                            if read_le_u32(src_base + c2) == v1 {
                                pos = nxt1;
                                dist = nxt1.wrapping_sub(c2) as u32;
                                found = true;
                                break;
                            }
                        }
                        pos = nxt2;
                    } else {
                        pos = cur_pos;
                    }
                    break;
                }

                skip_acc = skip_acc.wrapping_add(3);

                let c1 = (*(head16 + cur_h)) as usize;
                let nv1 = read_le_u32(src_base + nxt1);
                let nh1 = hash4(nv1, HASH1_BITS);
                *(head16 + cur_h) = cur_pos as u16;
                if unlikely(read_le_u32(src_base + c1) == cur_v4) {
                    pos = cur_pos;
                    dist = cur_pos.wrapping_sub(c1) as u32;
                    found = true;
                    break;
                }

                let c2 = (*(head16 + nh1)) as usize;
                let nv2 = read_le_u32(src_base + nxt2);
                let nh2 = hash4(nv2, HASH1_BITS);
                *(head16 + nh1) = nxt1 as u16;
                if unlikely(read_le_u32(src_base + c2) == nv1) {
                    pos = nxt1;
                    dist = nxt1.wrapping_sub(c2) as u32;
                    found = true;
                    break;
                }

                cur_pos = nxt2;
                cur_v4 = nv2;
                cur_h = nh2;
            }
            if !found && pos <= match_limit {
                continue;
            }
        }
        if unlikely(!found) {
            break;
        }

        let cur_ptr = src_base + pos;
        let cand_ptr = cur_ptr - dist as usize;

        // Fast inline 8-byte SWAR check handles matches of length 4..=11 in 3 instructions.
        let diff = read_le_u64(cur_ptr + 4) ^ read_le_u64(cand_ptr + 4);
        let mlen = if likely(diff != 0) {
            4usize.wrapping_add(diff.trailing_zeros() >> 3)
        } else {
            let rem = block_end.wrapping_sub(pos);
            let max_l = if rem > MAX_MATCH {
                MAX_MATCH
            } else {
                rem
            };
            12usize.wrapping_add(lz::match_len(cur_ptr + 12, cand_ptr + 12, max_l.wrapping_sub(12)))
        };

        let litrunlen = pos.wrapping_sub(anchor) as u32;
        if litrunlen != 0 {
            tally_literals(src_base + anchor, cur_ptr, litlen_freqs);
        }

        let lsym = (*(lsym_p + mlen)) as usize;
        let dm1 = dist.wrapping_sub(1);
        let dsym = if dist <= 256 {
            (*(dsmall_p + dm1 as usize)) as usize
        } else {
            (*(dbig_p + (dm1 >> 7) as usize)) as usize
        };
        *(seqs_out + num_seqs) = pack_seq(litrunlen, mlen, dist, dsym);
        num_seqs = num_seqs.wrapping_add(1);
        *(litlen_freqs + lsym) = (*(litlen_freqs + lsym)).wrapping_add(1);
        *(dist_freqs + dsym) = (*(dist_freqs + dsym)).wrapping_add(1);

        pos = pos.wrapping_add(mlen);
        anchor = pos;
    }

    // Tally remaining trailing literals from `anchor..block_end`.
    let tail_lits = block_end.wrapping_sub(anchor) as u32;
    if tail_lits != 0 {
        tally_literals(src_base + anchor, src_base + block_end, litlen_freqs);
        *(seqs_out + num_seqs) = pack_seq(tail_lits, 0, 0, 0);
        num_seqs = num_seqs.wrapping_add(1);
    }
    *(litlen_freqs + 256) = 1;
    return num_seqs;
}

// ============================================================================
// Levels 2..=9: Const-generic specialized hash-chain greedy / lazy / lazy2 LZ77.
// ============================================================================

// Context struct passed in one register to keep `lz77_chain_block` and `scan_hash_chain` spill-free.
// `prev` stores 16-bit relative deltas (`1..=32767`, or `32768` out-of-window sentinel), cutting
// its footprint to 64 KiB so `prev` + the 32 KiB sliding window stay L1D-resident.
struct ChainCtx {
    src_base: *const u8,
    block_start: usize,
    block_end: usize,
    pos_offset: u32,
    head4: *mut u32,
    head3: *mut u32,
    prev: *mut u16,
    seqs_out: *mut u64,
    litlen_freqs: *mut u32,
    dist_freqs: *mut u32,
    max_insert: usize,
}

@noinline
unsafe const fn chain_extend_from12(cur_ptr: *const u8, cand_ptr: *const u8) usize {
    return 12usize.wrapping_add(bt_extend_match(cur_ptr + 12, cand_ptr + 12, 246));
}

@always_inline
unsafe const fn chain_record_match(
    ctx: &ChainCtx,
    anchor: usize,
    match_pos: usize,
    emit_len: usize,
    emit_dist: u32,
    num_seqs: usize,
) usize {
    let src_base = ctx.src_base;
    let litlen_freqs = ctx.litlen_freqs;
    let litrunlen = match_pos.wrapping_sub(anchor) as u32;
    if litrunlen != 0 {
        tally_literals(src_base + anchor, src_base + match_pos, litlen_freqs);
    }

    let lsym_p: *const u16 = &tbl::LEN_SYM_LUT[0];
    let lsym = (*(lsym_p + emit_len)) as usize;
    let dsym = tbl::dist_sym_unchecked(emit_dist) as usize;
    *(ctx.seqs_out + num_seqs) = pack_seq(litrunlen, emit_len, emit_dist, dsym);
    *(litlen_freqs + lsym) = (*(litlen_freqs + lsym)).wrapping_add(1);
    *(ctx.dist_freqs + dsym) = (*(ctx.dist_freqs + dsym)).wrapping_add(1);
    return num_seqs.wrapping_add(1);
}

@noinline
unsafe const fn chain_insert_span<const INSERT_HASH3: u32, const STRIDED: u32>(
    ctx: &ChainCtx,
    emit_len: usize,
    ins_start: usize,
    next_pos: usize,
) {
    if ins_start >= next_pos || STRIDED == 0 && emit_len > ctx.max_insert {
        return;
    }
    let src_base = ctx.src_base;
    let block_end = ctx.block_end;
    let match_limit = if block_end >= 5 {
        block_end - 5
    } else {
        ctx.block_start
    };
    let limit = if next_pos <= match_limit.wrapping_add(1) {
        next_pos
    } else {
        match_limit.wrapping_add(1)
    };
    let pos_offset = ctx.pos_offset;
    let head4 = ctx.head4;
    let head3 = ctx.head3;
    let prev = ctx.prev;
    let mut p = ins_start;

    if STRIDED == 0 || INSERT_HASH3 == 0 && emit_len <= 12 || INSERT_HASH3 == 1 && emit_len <= 48 || INSERT_HASH3 == 2 && emit_len <= 16 || INSERT_HASH3 == 3 && emit_len <= 8 {
        while p < limit {
            let v4 = read_le_u32(src_base + p);
            let vpos = pos_offset.wrapping_add(p as u32);
            if INSERT_HASH3 == 1 || (INSERT_HASH3 == 2 || INSERT_HASH3 == 3) && (emit_len <= 8 || p == ins_start || p.wrapping_add(
                1,
            ) == limit) {
                *(head3 + hash3(v4)) = vpos;
            }
            let h4 = hash4(v4, HASH4_BITS);
            let prev_vpos = *(head4 + h4);
            let raw_delta = vpos.wrapping_sub(prev_vpos);
            let delta16: u16 = if raw_delta < WINDOW_SIZE as u32 {
                raw_delta as u16
            } else {
                WINDOW_SIZE as u16
            };
            *(prev + (p & WINDOW_MASK)) = delta16;
            *(head4 + h4) = vpos;
            p = p.wrapping_add(1);
        }
    } else {
        // Long match: insert dense head, strided interior (avoids O(emit_len) hash churn
        // without creating blind spots), and final 2 positions for tight overlap chaining.
        let head_cnt: usize = if INSERT_HASH3 == 1 {
            16
        } else if INSERT_HASH3 == 2 {
            8
        } else {
            4
        };
        let head_end = if ins_start.wrapping_add(head_cnt) < limit {
            ins_start.wrapping_add(head_cnt)
        } else {
            limit
        };
        while p < head_end {
            let v4 = read_le_u32(src_base + p);
            let vpos = pos_offset.wrapping_add(p as u32);
            if INSERT_HASH3 == 1 || INSERT_HASH3 == 2 && p == ins_start {
                *(head3 + hash3(v4)) = vpos;
            }
            let h4 = hash4(v4, HASH4_BITS);
            let prev_vpos = *(head4 + h4);
            let raw_delta = vpos.wrapping_sub(prev_vpos);
            let delta16: u16 = if raw_delta < WINDOW_SIZE as u32 {
                raw_delta as u16
            } else {
                WINDOW_SIZE as u16
            };
            *(prev + (p & WINDOW_MASK)) = delta16;
            *(head4 + h4) = vpos;
            p = p.wrapping_add(1);
        }
        let step: usize = if INSERT_HASH3 == 1 {
            2
        } else if emit_len <= 36 {
            2
        } else if emit_len <= 80 {
            3
        } else {
            4
        };
        let tail_start = if limit >= 2 {
            limit - 2
        } else {
            limit
        };
        while p < tail_start {
            let v4 = read_le_u32(src_base + p);
            let vpos = pos_offset.wrapping_add(p as u32);
            if INSERT_HASH3 == 1 {
                *(head3 + hash3(v4)) = vpos;
            }
            let h4 = hash4(v4, HASH4_BITS);
            let prev_vpos = *(head4 + h4);
            let raw_delta = vpos.wrapping_sub(prev_vpos);
            let delta16: u16 = if raw_delta < WINDOW_SIZE as u32 {
                raw_delta as u16
            } else {
                WINDOW_SIZE as u16
            };
            *(prev + (p & WINDOW_MASK)) = delta16;
            *(head4 + h4) = vpos;
            p = p.wrapping_add(step);
        }
        let mut tp = if tail_start > p.wrapping_sub(step) {
            tail_start
        } else {
            p
        };
        while tp < limit {
            let v4 = read_le_u32(src_base + tp);
            let vpos = pos_offset.wrapping_add(tp as u32);
            if INSERT_HASH3 == 1 || INSERT_HASH3 == 2 {
                *(head3 + hash3(v4)) = vpos;
            }
            let h4 = hash4(v4, HASH4_BITS);
            let prev_vpos = *(head4 + h4);
            let raw_delta = vpos.wrapping_sub(prev_vpos);
            let delta16: u16 = if raw_delta < WINDOW_SIZE as u32 {
                raw_delta as u16
            } else {
                WINDOW_SIZE as u16
            };
            *(prev + (tp & WINDOW_MASK)) = delta16;
            *(head4 + h4) = vpos;
            tp = tp.wrapping_add(1);
        }
    }
}

// Pure-leaf hash-chain scanner over 64 KiB `u16` delta chains (`8` register args, zero stack args).
// Tracks `cand_pos: i64` directly (`min_pos <= cand_pos < pos`): each miss step is a 6-cycle
// `and + ldrh + sub` pointer chase with zero `neg` or `pos - dist` subtraction on the critical path.
// Single-function LZ77 matchfinder + lazy state machine.
// Only `chain_insert_span` is called on multi-byte match skips; `MAX_CHAIN`, `NICE_LEN`, and
// `MAX_LAZY` are const generics so zero parameter loads or spills touch the stack.
@noinline
unsafe const fn chain_emit_match<const INSERT_HASH3: u32, const STRIDED: u32>(
    ctx: &ChainCtx,
    anchor: usize,
    match_pos: usize,
    emit_len: usize,
    emit_dist: u32,
    num_seqs: usize,
    ins_start: usize,
    next_pos: usize,
) usize {
    let next_seqs = chain_record_match(ctx, anchor, match_pos, emit_len, emit_dist, num_seqs);
    chain_insert_span::<INSERT_HASH3, STRIDED>(ctx, emit_len, ins_start, next_pos);
    return next_seqs;
}

@noinline
unsafe const fn lz77_chain_tail<
    const MODE: u32,
    const INSERT_HASH3: u32,
    const STRIDED: u32,
    const H3_POLICY: u32,
    const MAX_CHAIN: u32,
    const NICE_LEN: usize,
    const MAX_LAZY: usize,
    const LAZY_MIN: usize
>(ctx: &ChainCtx, mut pos: usize, mut anchor: usize, mut num_seqs: usize, mut prev_state: u64) usize {
    let src_base = ctx.src_base;
    let head4 = ctx.head4;
    let prev = ctx.prev;
    let block_end = ctx.block_end;

    if block_end >= 5 {
        let match_limit = block_end - 5;
        while pos <= match_limit {
            let cur_ptr = src_base + pos;
            let v4 = read_le_u32(cur_ptr);
            let vpos = ctx.pos_offset.wrapping_add(pos as u32);

            let h4 = hash4(v4, HASH4_BITS);
            let cand_vpos = *(head4 + h4);
            let raw_delta = vpos.wrapping_sub(cand_vpos);
            let delta16: u16 = if raw_delta < WINDOW_SIZE as u32 {
                raw_delta as u16
            } else {
                WINDOW_SIZE as u16
            };
            *(prev + (pos & WINDOW_MASK)) = delta16;
            *(head4 + h4) = vpos;

            let prev_len = (prev_state >> 16 & 0xFFFF) as usize;
            let mut mlen: usize = if MODE != MODE_FAST && prev_len >= MIN_MATCH {
                prev_len
            } else {
                2usize
            };
            let mut mdist: u32 = 0;

            let rem = block_end.wrapping_sub(pos);
            let max_l = if rem > MAX_MATCH {
                MAX_MATCH
            } else {
                rem
            };
            let nice = if NICE_LEN < max_l {
                NICE_LEN
            } else {
                max_l
            };

            if mlen < nice {
                let max_dist = if pos < BT_MAX_DIST as usize {
                    pos
                } else {
                    BT_MAX_DIST as usize
                };
                if (raw_delta as usize).wrapping_sub(1) < max_dist {
                    let mut chain = MAX_CHAIN;
                    if MODE != MODE_FAST && prev_len >= 3 {
                        chain = if prev_len >= 8 {
                            let c = MAX_CHAIN >> 2;
                            if c == 0 {
                                1u32
                            } else {
                                c
                            }
                        } else {
                            let c = MAX_CHAIN >> 1;
                            if c == 0 {
                                1u32
                            } else {
                                c
                            }
                        };
                    }
                    let min_pos: i64 = pos.wrapping_sub(max_dist) as i64;
                    let mut cand_pos: i64 = pos.wrapping_sub(raw_delta as usize) as i64;
                    let end_off = if mlen >= 4 {
                        mlen.wrapping_sub(3)
                    } else {
                        0usize
                    };
                    let mut end_base = src_base + end_off;
                    let mut end_u32 = read_le_u32(cur_ptr + end_off);

                    loop {
                        let cp = cand_pos as usize;
                        let step = (*(prev + (cp & WINDOW_MASK))) as i64;
                        if unlikely(read_le_u32(end_base + cp) == end_u32) {
                            let cand_ptr = src_base + cp;
                            if mlen < 4 || read_le_u32(cand_ptr) == v4 {
                                let ml = 4usize.wrapping_add(
                                    bt_extend_match(cur_ptr + 4, cand_ptr + 4, max_l.wrapping_sub(4)),
                                );
                                if ml > mlen {
                                    mlen = ml;
                                    mdist = pos.wrapping_sub(cp) as u32;
                                    if mlen >= nice {
                                        break;
                                    }
                                    let new_off = mlen.wrapping_sub(3);
                                    end_base = src_base + new_off;
                                    end_u32 = read_le_u32(cur_ptr + new_off);
                                }
                            }
                        }
                        cand_pos = cand_pos.wrapping_sub(step);
                        chain = chain.wrapping_sub(1);
                        if chain == 0 || cand_pos < min_pos {
                            break;
                        }
                    }
                }
            }

            if MODE != MODE_FAST && H3_POLICY != 3 && (H3_POLICY == 2 || H3_POLICY == 1 && mlen < 4 || mlen < 3) {
                let head3 = ctx.head3;
                let h3 = hash3(v4);
                let c3 = *(head3 + h3);
                *(head3 + h3) = vpos;
                if mlen < 3 {
                    let d3 = vpos.wrapping_sub(c3);
                    if d3.wrapping_sub(1) < 8192u32 && d3 as usize <= pos {
                        let p3 = cur_ptr - d3 as usize;
                        if ((read_le_u32(p3) ^ v4) & 0xFFFFFF) == 0 {
                            mlen = 3;
                            mdist = d3;
                        }
                    }
                }
            }

            let mut match_pos: usize = pos;
            let mut emit_len: usize = 0;
            let mut emit_dist: u32 = 0;
            let mut next_pos: usize = pos;

            if MODE == MODE_FAST {
                if mlen < MIN_MATCH {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                emit_len = mlen;
                emit_dist = mdist;
                next_pos = pos.wrapping_add(mlen);
            } else if prev_len >= MIN_MATCH {
                let prev_dist = (prev_state & 0xFFFF) as u32;
                let lazy_depth = (prev_state >> 32) as u32;
                let better = if MODE == MODE_LAZY || lazy_depth == 0 {
                    mlen > prev_len && (mlen > prev_len.wrapping_add(1) || mdist < prev_dist << 5)
                } else {
                    mlen >= prev_len.wrapping_add(2)
                };
                if better {
                    if mlen < MAX_LAZY && pos.wrapping_add(1) <= match_limit {
                        prev_state = mdist as u64 | mlen as u64 << 16;
                        pos = pos.wrapping_add(1);
                        continue;
                    }
                    emit_len = mlen;
                    emit_dist = mdist;
                    next_pos = pos.wrapping_add(mlen);
                    prev_state = 0;
                } else if MODE == MODE_LAZY2 && lazy_depth == 0 && prev_len < MAX_LAZY >> 1 && pos.wrapping_add(1) <= match_limit {
                    prev_state = prev_dist as u64 | prev_len as u64 << 16 | 1u64 << 32;
                    pos = pos.wrapping_add(1);
                    continue;
                } else {
                    match_pos = if MODE == MODE_LAZY {
                        pos.wrapping_sub(1)
                    } else {
                        pos.wrapping_sub(1usize.wrapping_add(lazy_depth as usize))
                    };
                    emit_len = prev_len;
                    emit_dist = prev_dist;
                    next_pos = match_pos.wrapping_add(prev_len);
                    prev_state = 0;
                }
            } else {
                if mlen < MIN_MATCH {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                if mlen >= LAZY_MIN && mlen < MAX_LAZY && pos.wrapping_add(1) <= match_limit {
                    prev_state = mdist as u64 | mlen as u64 << 16;
                    pos = pos.wrapping_add(1);
                    continue;
                }
                emit_len = mlen;
                emit_dist = mdist;
                next_pos = pos.wrapping_add(mlen);
            }

            num_seqs = chain_emit_match::<INSERT_HASH3, STRIDED>(
                ctx,
                anchor,
                match_pos,
                emit_len,
                emit_dist,
                num_seqs,
                pos.wrapping_add(1),
                next_pos,
            );
            pos = next_pos;
            anchor = next_pos;
        }
    }

    let tail_prev_len = (prev_state >> 16 & 0xFFFF) as usize;
    if MODE != MODE_FAST && tail_prev_len >= MIN_MATCH {
        let prev_dist = (prev_state & 0xFFFF) as u32;
        let lazy_depth = if MODE == MODE_LAZY {
            0usize
        } else {
            (prev_state >> 32) as usize
        };
        let match_pos = pos.wrapping_sub(1usize.wrapping_add(lazy_depth));
        let next_pos = match_pos.wrapping_add(tail_prev_len);
        num_seqs = chain_emit_match::<INSERT_HASH3, STRIDED>(
            ctx,
            anchor,
            match_pos,
            tail_prev_len,
            prev_dist,
            num_seqs,
            next_pos,
            next_pos,
        );
        anchor = next_pos;
    }

    let litlen_freqs = ctx.litlen_freqs;
    let tail_lits = block_end.wrapping_sub(anchor) as u32;
    if tail_lits != 0 {
        tally_literals(src_base + anchor, src_base + block_end, litlen_freqs);
        *(ctx.seqs_out + num_seqs) = pack_seq(tail_lits, 0, 0, 0);
        num_seqs = num_seqs.wrapping_add(1);
    }
    *(litlen_freqs + 256) = 1;
    return num_seqs;
}

@noinline
unsafe const fn lz77_chain_block<
    const MODE: u32,
    const INSERT_HASH3: u32,
    const STRIDED: u32,
    const H3_POLICY: u32,
    const MAX_CHAIN: u32,
    const NICE_LEN: usize,
    const MAX_LAZY: usize,
    const LAZY_MIN: usize
>(ctx: &ChainCtx) usize {
    let src_base = ctx.src_base;
    let head4 = ctx.head4;
    let head3 = ctx.head3;
    let prev = ctx.prev;
    let block_end = ctx.block_end;

    let mut pos = ctx.block_start;
    // Pack `(anchor | num_seqs << 32)` and `(pos_offset | fast_limit << 32)` to avoid stack spills
    // across `chain_insert_span` and `chain_extend_from12` calls.
    let mut anchor_seqs: u64 = pos as u64;

    // Bits `0..=15`: `prev_dist`; bits `16..=31`: `prev_len`; bit `32`: `lazy_depth`.
    let mut prev_state: u64 = 0;

    // Main loop guarantees `pos + MAX_MATCH <= block_end`, making `max_l == 258` and `nice == NICE_LEN`
    // compile-time constants with zero bounds-related register spills inside the chain search.
    if block_end >= pos.wrapping_add(MAX_MATCH) {
        let fast_limit = block_end - MAX_MATCH;
        let off_lim: u64 = ctx.pos_offset as u64 | fast_limit as u64 << 32;
        while pos <= (off_lim >> 32) as usize {
            let cur_ptr = src_base + pos;
            let v4 = read_le_u32(cur_ptr);
            let vpos = (off_lim as u32).wrapping_add(pos as u32);

            let h4 = hash4(v4, HASH4_BITS);
            let cand_vpos = *(head4 + h4);
            let h3 = if H3_POLICY != 3 {
                hash3(v4)
            } else {
                0usize
            };
            let c3 = if H3_POLICY != 3 {
                *(head3 + h3)
            } else {
                0u32
            };
            if H3_POLICY == 2 {
                *(head3 + h3) = vpos;
            }
            let raw_delta = vpos.wrapping_sub(cand_vpos);
            let delta16: u16 = if raw_delta < WINDOW_SIZE as u32 {
                raw_delta as u16
            } else {
                WINDOW_SIZE as u16
            };
            *(prev + (pos & WINDOW_MASK)) = delta16;
            *(head4 + h4) = vpos;

            let prev_len = (prev_state >> 16 & 0xFFFF) as usize;
            let mut mlen: usize = if MODE != MODE_FAST && prev_len >= MIN_MATCH {
                prev_len
            } else {
                2usize
            };
            let mut mdist: u32 = 0;

            if mlen < NICE_LEN {
                let max_dist = if pos < BT_MAX_DIST as usize {
                    pos
                } else {
                    BT_MAX_DIST as usize
                };
                if (raw_delta as usize).wrapping_sub(1) < max_dist {
                    let mut chain = MAX_CHAIN;
                    if MODE != MODE_FAST && prev_len >= 8 {
                        chain = if prev_len >= 16 {
                            let c = MAX_CHAIN >> 2;
                            if c == 0 {
                                1u32
                            } else {
                                c
                            }
                        } else {
                            let c = MAX_CHAIN >> 1;
                            if c == 0 {
                                1u32
                            } else {
                                c
                            }
                        };
                    }
                    let min_pos: i64 = pos.wrapping_sub(max_dist) as i64;
                    let mut cand_pos: i64 = pos.wrapping_sub(raw_delta as usize) as i64;
                    let end_off = if mlen >= 4 {
                        mlen.wrapping_sub(3)
                    } else {
                        0usize
                    };
                    let mut end_base = src_base + end_off;
                    let mut end_u32 = read_le_u32(cur_ptr + end_off);

                    loop {
                        let cp = cand_pos as usize;
                        let step = (*(prev + (cp & WINDOW_MASK))) as i64;
                        if unlikely(read_le_u32(end_base + cp) == end_u32) {
                            let cand_ptr = src_base + cp;
                            if mlen < 4 || read_le_u32(cand_ptr) == v4 {
                                let diff = read_le_u64(cur_ptr + 4) ^ read_le_u64(cand_ptr + 4);
                                let mut ml: usize = 4;
                                if diff != 0 {
                                    ml = 4usize.wrapping_add(diff.trailing_zeros() >> 3);
                                } else {
                                    ml = chain_extend_from12(cur_ptr, cand_ptr);
                                }
                                if ml > mlen {
                                    mlen = ml;
                                    mdist = pos.wrapping_sub(cp) as u32;
                                    if mlen >= NICE_LEN {
                                        break;
                                    }
                                    let new_off = mlen.wrapping_sub(3);
                                    end_base = src_base + new_off;
                                    end_u32 = read_le_u32(cur_ptr + new_off);
                                }
                            }
                        }
                        cand_pos = cand_pos.wrapping_sub(step);
                        chain = chain.wrapping_sub(1);
                        if chain == 0 || cand_pos < min_pos {
                            break;
                        }
                    }
                }
            }

            // Probe/update `head3` according to H3_POLICY.
            if H3_POLICY != 3 {
                if H3_POLICY != 2 && (H3_POLICY == 1 && mlen < 4 || mlen < 3) {
                    *(head3 + h3) = vpos;
                }
                if mlen < 3 {
                    let d3 = vpos.wrapping_sub(c3);
                    if d3.wrapping_sub(1) < 8192u32 && d3 as usize <= pos {
                        let p3 = cur_ptr - d3 as usize;
                        if ((read_le_u32(p3) ^ v4) & 0xFFFFFF) == 0 {
                            mlen = 3;
                            mdist = d3;
                        }
                    }
                }
            }

            let mut match_pos: usize = pos;
            let mut emit_len: usize = 0;
            let mut emit_dist: u32 = 0;
            let mut next_pos: usize = pos;

            if MODE == MODE_FAST {
                if mlen < MIN_MATCH {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                emit_len = mlen;
                emit_dist = mdist;
                next_pos = pos.wrapping_add(mlen);
            } else if prev_len >= MIN_MATCH {
                let prev_dist = (prev_state & 0xFFFF) as u32;
                let lazy_depth = (prev_state >> 32) as u32;
                let better = if MODE == MODE_LAZY || lazy_depth == 0 {
                    mlen > prev_len && (mlen > prev_len.wrapping_add(1) || mdist < prev_dist << 5)
                } else {
                    mlen >= prev_len.wrapping_add(2)
                };
                if better {
                    if mlen < MAX_LAZY {
                        prev_state = mdist as u64 | mlen as u64 << 16;
                        pos = pos.wrapping_add(1);
                        continue;
                    }
                    emit_len = mlen;
                    emit_dist = mdist;
                    next_pos = pos.wrapping_add(mlen);
                    prev_state = 0;
                } else if MODE == MODE_LAZY2 && lazy_depth == 0 && prev_len < MAX_LAZY >> 1 {
                    prev_state = prev_dist as u64 | prev_len as u64 << 16 | 1u64 << 32;
                    pos = pos.wrapping_add(1);
                    continue;
                } else {
                    match_pos = if MODE == MODE_LAZY {
                        pos.wrapping_sub(1)
                    } else {
                        pos.wrapping_sub(1usize.wrapping_add(lazy_depth as usize))
                    };
                    emit_len = prev_len;
                    emit_dist = prev_dist;
                    next_pos = match_pos.wrapping_add(prev_len);
                    prev_state = 0;
                }
            } else {
                if mlen < MIN_MATCH {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                if mlen >= LAZY_MIN && mlen < MAX_LAZY {
                    prev_state = mdist as u64 | mlen as u64 << 16;
                    pos = pos.wrapping_add(1);
                    continue;
                }
                emit_len = mlen;
                emit_dist = mdist;
                next_pos = pos.wrapping_add(mlen);
            }

            let cur_anchor = (anchor_seqs & 0xFFFF_FFFF) as usize;
            let cur_seqs = (anchor_seqs >> 32) as usize;
            let next_seqs = chain_emit_match::<INSERT_HASH3, STRIDED>(
                ctx,
                cur_anchor,
                match_pos,
                emit_len,
                emit_dist,
                cur_seqs,
                pos.wrapping_add(1),
                next_pos,
            );
            anchor_seqs = next_pos as u64 | next_seqs as u64 << 32;
            pos = next_pos;
        }
    }

    return lz77_chain_tail::<MODE, INSERT_HASH3, STRIDED, H3_POLICY, MAX_CHAIN, NICE_LEN, MAX_LAZY, LAZY_MIN>(
        ctx,
        pos,
        (anchor_seqs & 0xFFFF_FFFF) as usize,
        (anchor_seqs >> 32) as usize,
        prev_state,
    );
}

struct U16Ctx {
    src_base: *const u8,
    block_start: usize,
    block_end: usize,
    slide_base: usize,
    head4: *mut u16,
    head3: *mut u16,
    prev: *mut u16,
    seqs_out: *mut u64,
    litlen_freqs: *mut u32,
    dist_freqs: *mut u32,
}

@noinline
unsafe const fn slide_u16_tables(head4: *mut u16, head3: *mut u16, prev: *mut u16) {
    let v32k = Simd::<u16, 8>::splat(WINDOW_SIZE as u16);
    let mut i: usize = 0;
    while i < HASH4_SIZE {
        let a = simd::load_unaligned::<u16, 8>(head4 + i);
        let b = simd::load_unaligned::<u16, 8>(head4 + i.wrapping_add(8));
        let c = simd::load_unaligned::<u16, 8>(head4 + i.wrapping_add(16));
        let d = simd::load_unaligned::<u16, 8>(head4 + i.wrapping_add(24));
        simd::store_unaligned::<u16, 8>(head4 + i, a.saturating_sub(v32k));
        simd::store_unaligned::<u16, 8>(head4 + i.wrapping_add(8), b.saturating_sub(v32k));
        simd::store_unaligned::<u16, 8>(head4 + i.wrapping_add(16), c.saturating_sub(v32k));
        simd::store_unaligned::<u16, 8>(head4 + i.wrapping_add(24), d.saturating_sub(v32k));
        i = i.wrapping_add(32);
    }
    let mut j: usize = 0;
    while j < HASH3_SIZE {
        let a = simd::load_unaligned::<u16, 8>(head3 + j);
        let b = simd::load_unaligned::<u16, 8>(head3 + j.wrapping_add(8));
        let pa = simd::load_unaligned::<u16, 8>(prev + j);
        let pb = simd::load_unaligned::<u16, 8>(prev + j.wrapping_add(8));
        simd::store_unaligned::<u16, 8>(head3 + j, a.saturating_sub(v32k));
        simd::store_unaligned::<u16, 8>(head3 + j.wrapping_add(8), b.saturating_sub(v32k));
        simd::store_unaligned::<u16, 8>(prev + j, pa.saturating_sub(v32k));
        simd::store_unaligned::<u16, 8>(prev + j.wrapping_add(8), pb.saturating_sub(v32k));
        j = j.wrapping_add(16);
    }
}

@noinline
unsafe const fn u16_emit_match<const INSERT_HASH3: u32, const STRIDED: u32>(
    ctx: &U16Ctx,
    anchor_seqs: u64,
    match_wpos: usize,
    emit_len: usize,
    emit_dist: u32,
    cur_wpos: usize,
    next_wpos: usize,
) u64 {
    let anchor = (anchor_seqs & 0xFFFF_FFFF) as usize;
    let num_seqs = (anchor_seqs >> 32) as usize;
    let src_base = ctx.src_base;
    let slide_base = ctx.slide_base;
    let win_m1 = src_base + slide_base - 1;
    let match_pos = slide_base.wrapping_add(match_wpos.wrapping_sub(1));
    let litlen_freqs = ctx.litlen_freqs;
    let litrunlen = match_pos.wrapping_sub(anchor) as u32;
    if litrunlen != 0 {
        tally_literals(src_base + anchor, win_m1 + match_wpos, litlen_freqs);
    }

    let lsym_p: *const u16 = &tbl::LEN_SYM_LUT[0];
    let lsym = (*(lsym_p + emit_len)) as usize;
    let dsym = tbl::dist_sym_unchecked(emit_dist) as usize;
    *(ctx.seqs_out + num_seqs) = pack_seq(litrunlen, emit_len, emit_dist, dsym);
    *(litlen_freqs + lsym) = (*(litlen_freqs + lsym)).wrapping_add(1);
    *(ctx.dist_freqs + dsym) = (*(ctx.dist_freqs + dsym)).wrapping_add(1);

    let ins_wstart = cur_wpos.wrapping_add(1);
    if ins_wstart < next_wpos {
        let block_end = ctx.block_end;
        let match_limit = if block_end >= 5 {
            block_end - 5
        } else {
            ctx.block_start
        };
        let max_w = match_limit.wrapping_sub(slide_base).wrapping_add(2);
        let limit = if next_wpos <= max_w {
            next_wpos
        } else {
            max_w
        };
        let head4 = ctx.head4;
        let head3 = ctx.head3;
        let prev = ctx.prev;
        let mut w = ins_wstart;

        if STRIDED == 0 || INSERT_HASH3 == 1 && emit_len <= 32 || INSERT_HASH3 == 2 && emit_len <= 16 || INSERT_HASH3 == 0 && emit_len <= 12 {
            let mut ptr = win_m1 + w;
            while w < limit {
                let v4 = read_le_u32(ptr);
                ptr = ptr + 1;
                if INSERT_HASH3 == 1 || INSERT_HASH3 == 2 && (emit_len <= 8 || w == ins_wstart || w.wrapping_add(1) == limit) {
                    *(head3 + hash3(v4)) = w as u16;
                }
                let h4 = hash4(v4, HASH4_BITS);
                *(prev + (w & WINDOW_MASK)) = *(head4 + h4);
                *(head4 + h4) = w as u16;
                w = w.wrapping_add(1);
            }
        } else {
            let head_cnt: usize = if INSERT_HASH3 == 1 {
                12
            } else {
                8
            };
            let head_end = if ins_wstart.wrapping_add(head_cnt) < limit {
                ins_wstart.wrapping_add(head_cnt)
            } else {
                limit
            };
            while w < head_end {
                let v4 = read_le_u32(win_m1 + w);
                if INSERT_HASH3 == 1 || INSERT_HASH3 == 2 && w == ins_wstart {
                    *(head3 + hash3(v4)) = w as u16;
                }
                let h4 = hash4(v4, HASH4_BITS);
                *(prev + (w & WINDOW_MASK)) = *(head4 + h4);
                *(head4 + h4) = w as u16;
                w = w.wrapping_add(1);
            }
            let step: usize = if INSERT_HASH3 == 1 {
                2
            } else if emit_len <= 36 {
                2
            } else if emit_len <= 80 {
                3
            } else {
                4
            };
            let tail_start = if limit >= 2 {
                limit - 2
            } else {
                limit
            };
            while w < tail_start {
                let v4 = read_le_u32(win_m1 + w);
                if INSERT_HASH3 == 1 {
                    *(head3 + hash3(v4)) = w as u16;
                }
                let h4 = hash4(v4, HASH4_BITS);
                *(prev + (w & WINDOW_MASK)) = *(head4 + h4);
                *(head4 + h4) = w as u16;
                w = w.wrapping_add(step);
            }
            let mut tw = if tail_start > w.wrapping_sub(step) {
                tail_start
            } else {
                w
            };
            while tw < limit {
                let v4 = read_le_u32(win_m1 + tw);
                if INSERT_HASH3 == 1 || INSERT_HASH3 == 2 {
                    *(head3 + hash3(v4)) = tw as u16;
                }
                let h4 = hash4(v4, HASH4_BITS);
                *(prev + (tw & WINDOW_MASK)) = *(head4 + h4);
                *(head4 + h4) = tw as u16;
                tw = tw.wrapping_add(1);
            }
        }
    }
    let next_pos = slide_base.wrapping_add(next_wpos.wrapping_sub(1));
    return next_pos as u64 | num_seqs.wrapping_add(1) as u64 << 32;
}

@noinline
unsafe const fn lz77_u16_tail<
    const MODE: u32,
    const INSERT_HASH3: u32,
    const STRIDED: u32,
    const H3_POLICY: u32,
    const MAX_CHAIN: u32,
    const NICE_LEN: usize,
    const MAX_LAZY: usize
>(ctx: &mut U16Ctx, mut pos: usize, mut anchor: usize, mut num_seqs: usize, mut prev_state: u64) usize {
    let src_base = ctx.src_base;
    let head4 = ctx.head4;
    let head3 = ctx.head3;
    let prev = ctx.prev;
    let block_end = ctx.block_end;

    if pos >= ctx.slide_base.wrapping_add(65000) {
        slide_u16_tables(head4, head3, prev);
        ctx.slide_base = ctx.slide_base.wrapping_add(WINDOW_SIZE);
    }

    if block_end >= 5 {
        let match_limit = block_end - 5;
        let slide_base = ctx.slide_base;
        let win_ptr = src_base + slide_base;
        while pos <= match_limit {
            let cur_ptr = src_base + pos;
            let v4 = read_le_u32(cur_ptr);
            let wpos = pos.wrapping_sub(slide_base).wrapping_add(1);
            let h4 = hash4(v4, HASH4_BITS);
            let mut cand = (*(head4 + h4)) as usize;
            let h3 = hash3(v4);
            let c3 = (*(head3 + h3)) as usize;
            if H3_POLICY == 2 {
                *(head3 + h3) = wpos as u16;
            }
            *(prev + (wpos & WINDOW_MASK)) = cand as u16;
            *(head4 + h4) = wpos as u16;

            let prev_len = (prev_state >> 16 & 0xFFFF) as usize;
            let mut mlen: usize = if MODE != MODE_FAST && prev_len >= MIN_MATCH {
                prev_len
            } else {
                2usize
            };
            let mut mdist: u32 = 0;

            let rem = block_end - pos;
            let max_l = if rem < MAX_MATCH {
                rem
            } else {
                MAX_MATCH
            };
            let nice = if NICE_LEN < max_l {
                NICE_LEN
            } else {
                max_l
            };

            let min_wpos = if wpos > BT_MAX_DIST as usize {
                wpos - BT_MAX_DIST as usize
            } else {
                1usize
            };
            if mlen < nice && cand >= min_wpos {
                let mut chain = MAX_CHAIN;
                while chain > 0 && cand >= min_wpos {
                    let cp = cand.wrapping_sub(1);
                    let cand_ptr = win_ptr + cp;
                    let next_cand = (*(prev + (cand & WINDOW_MASK))) as usize;
                    if read_le_u32(cand_ptr) == v4 {
                        let ml = 4usize.wrapping_add(bt_extend_match(cur_ptr + 4, cand_ptr + 4, max_l - 4));
                        if ml > mlen {
                            mlen = ml;
                            mdist = wpos.wrapping_sub(cand) as u32;
                            if mlen >= nice {
                                break;
                            }
                        }
                    }
                    cand = next_cand;
                    chain = chain.wrapping_sub(1);
                }
            }

            if H3_POLICY != 2 && (H3_POLICY == 1 && mlen < 4 || mlen < 3) {
                *(head3 + h3) = wpos as u16;
            }
            if mlen < 3 {
                let d3 = wpos.wrapping_sub(c3);
                if d3 < 8192 && d3 < wpos {
                    let p3 = cur_ptr - d3;
                    if ((read_le_u32(p3) ^ v4) & 0xFFFFFF) == 0 {
                        mlen = 3;
                        mdist = d3 as u32;
                    }
                }
            }

            let mut match_pos: usize = pos;
            let mut emit_len: usize = 0;
            let mut emit_dist: u32 = 0;
            let mut next_pos: usize = pos;

            if MODE == MODE_FAST {
                if mlen < MIN_MATCH {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                emit_len = mlen;
                emit_dist = mdist;
                next_pos = pos.wrapping_add(mlen);
            } else if prev_len >= MIN_MATCH {
                let prev_dist = (prev_state & 0xFFFF) as u32;
                let lazy_depth = (prev_state >> 32) as u32;
                let better = if MODE == MODE_LAZY || lazy_depth == 0 {
                    mlen > prev_len && (mlen > prev_len.wrapping_add(1) || mdist < prev_dist << 5)
                } else {
                    mlen >= prev_len.wrapping_add(2)
                };
                if better {
                    if mlen < MAX_LAZY {
                        prev_state = mdist as u64 | mlen as u64 << 16;
                        pos = pos.wrapping_add(1);
                        continue;
                    }
                    emit_len = mlen;
                    emit_dist = mdist;
                    next_pos = pos.wrapping_add(mlen);
                    prev_state = 0;
                } else {
                    match_pos = pos.wrapping_sub(1);
                    emit_len = prev_len;
                    emit_dist = prev_dist;
                    next_pos = match_pos.wrapping_add(prev_len);
                    prev_state = 0;
                }
            } else {
                if mlen < MIN_MATCH {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                if mlen < MAX_LAZY {
                    prev_state = mdist as u64 | mlen as u64 << 16;
                    pos = pos.wrapping_add(1);
                    continue;
                }
                emit_len = mlen;
                emit_dist = mdist;
                next_pos = pos.wrapping_add(mlen);
            }

            let match_w = match_pos.wrapping_sub(slide_base).wrapping_add(1);
            let cur_w = pos.wrapping_sub(slide_base).wrapping_add(1);
            let next_w = next_pos.wrapping_sub(slide_base).wrapping_add(1);
            let packed = u16_emit_match::<INSERT_HASH3, STRIDED>(
                ctx,
                anchor as u64 | num_seqs as u64 << 32,
                match_w,
                emit_len,
                emit_dist,
                cur_w,
                next_w,
            );
            num_seqs = (packed >> 32) as usize;
            pos = next_pos;
            anchor = next_pos;
        }
    }

    if MODE != MODE_FAST && (prev_state >> 16 & 0xFFFF) >= MIN_MATCH as u64 {
        let prev_len = (prev_state >> 16 & 0xFFFF) as usize;
        let prev_dist = (prev_state & 0xFFFF) as u32;
        let match_pos = pos.wrapping_sub(1);
        let next_pos = match_pos.wrapping_add(prev_len);
        let next_w = next_pos.wrapping_sub(ctx.slide_base).wrapping_add(1);
        let packed = u16_emit_match::<INSERT_HASH3, STRIDED>(
            ctx,
            anchor as u64 | num_seqs as u64 << 32,
            match_pos.wrapping_sub(ctx.slide_base).wrapping_add(1),
            prev_len,
            prev_dist,
            next_w,
            next_w,
        );
        num_seqs = (packed >> 32) as usize;
        anchor = next_pos;
    }

    let tail_lits = block_end.wrapping_sub(anchor);
    if tail_lits != 0 {
        tally_literals(src_base + anchor, src_base + block_end, ctx.litlen_freqs);
        *(ctx.seqs_out + num_seqs) = pack_seq(tail_lits as u32, 0, 0, 0);
        num_seqs = num_seqs.wrapping_add(1);
    }
    *(ctx.litlen_freqs + 256) = 1;
    return num_seqs;
}

@noinline
unsafe const fn lz77_u16_block<
    const MODE: u32,
    const INSERT_HASH3: u32,
    const STRIDED: u32,
    const H3_POLICY: u32,
    const MAX_CHAIN: u32,
    const NICE_LEN: usize,
    const MAX_LAZY: usize
>(ctx: &mut U16Ctx) usize {
    let head4 = ctx.head4;
    let prev = ctx.prev;

    let mut pos = ctx.block_start;
    let mut anchor_seqs: u64 = pos as u64;
    let mut prev_state: u64 = 0;

    if ctx.block_end >= pos.wrapping_add(MAX_MATCH) {
        while pos <= ctx.block_end - MAX_MATCH {
            let fast_limit = ctx.block_end - MAX_MATCH;
            if pos >= ctx.slide_base.wrapping_add(65000) {
                slide_u16_tables(head4, ctx.head3, prev);
                ctx.slide_base = ctx.slide_base.wrapping_add(WINDOW_SIZE);
            }
            let slide_base = ctx.slide_base;
            let win_m1 = ctx.src_base + slide_base - 1;
            let mut sub_limit = slide_base.wrapping_add(65000);
            if sub_limit > fast_limit {
                sub_limit = fast_limit;
            }
            let mut wpos = pos.wrapping_sub(slide_base).wrapping_add(1);
            let w_sub_limit = sub_limit.wrapping_sub(slide_base).wrapping_add(1);
            while wpos <= w_sub_limit {
                let cur_ptr = win_m1 + wpos;
                let v4 = read_le_u32(cur_ptr);

                let h4 = hash4(v4, HASH4_BITS);
                let mut cand = (*(head4 + h4)) as usize;
                let c3 = if H3_POLICY == 2 {
                    let h3p = ctx.head3;
                    let h3 = hash3(v4);
                    let old3 = (*(h3p + h3)) as usize;
                    *(h3p + h3) = wpos as u16;
                    old3
                } else {
                    0usize
                };
                *(prev + (wpos & WINDOW_MASK)) = cand as u16;
                *(head4 + h4) = wpos as u16;

                let prev_len = (prev_state >> 16 & 0xFFFF) as usize;
                let mut mlen: usize = if MODE != MODE_FAST && prev_len >= MIN_MATCH {
                    prev_len
                } else {
                    2usize
                };
                let mut mdist: u32 = 0;

                if mlen < NICE_LEN {
                    let min_wpos = if wpos > BT_MAX_DIST as usize {
                        wpos - BT_MAX_DIST as usize
                    } else {
                        1usize
                    };
                    if cand >= min_wpos {
                        let mut chain = MAX_CHAIN;
                        if MODE != MODE_FAST && prev_len >= 4 {
                            chain = if prev_len >= 12 {
                                let c = MAX_CHAIN >> 2;
                                if c == 0 {
                                    1u32
                                } else {
                                    c
                                }
                            } else {
                                let c = MAX_CHAIN >> 1;
                                if c == 0 {
                                    1u32
                                } else {
                                    c
                                }
                            };
                        }
                        let mut end_base = win_m1;
                        let mut end_u32: u32 = v4;
                        if mlen >= 4 {
                            let end_off = mlen.wrapping_sub(3);
                            end_base = win_m1 + end_off;
                            end_u32 = read_le_u32(cur_ptr + end_off);
                        }

                        loop {
                            let next_cand = (*(prev + (cand & WINDOW_MASK))) as usize;
                            if unlikely(read_le_u32(end_base + cand) == end_u32) {
                                let cand_ptr = win_m1 + cand;
                                if mlen < 4 || read_le_u32(cand_ptr) == v4 {
                                    let diff = read_le_u64(cur_ptr + 4) ^ read_le_u64(cand_ptr + 4);
                                    let mut ml: usize = 4;
                                    if likely(diff != 0) {
                                        ml = 4usize.wrapping_add(diff.trailing_zeros() >> 3);
                                    } else {
                                        ml = 12;
                                        while ml <= 250 {
                                            let d = read_le_u64(cur_ptr + ml) ^ read_le_u64(cand_ptr + ml);
                                            if d != 0 {
                                                ml = ml.wrapping_add(d.trailing_zeros() >> 3);
                                                break;
                                            }
                                            ml = ml.wrapping_add(8);
                                        }
                                        if ml == 252 {
                                            let d = read_le_u64(cur_ptr + 250) ^ read_le_u64(cand_ptr + 250);
                                            if d != 0 {
                                                ml = 250usize.wrapping_add(d.trailing_zeros() >> 3);
                                            } else {
                                                ml = MAX_MATCH;
                                            }
                                        }
                                    }
                                    if ml > mlen {
                                        mlen = ml;
                                        mdist = wpos.wrapping_sub(cand) as u32;
                                        if mlen >= NICE_LEN {
                                            break;
                                        }
                                        let new_off = mlen.wrapping_sub(3);
                                        end_base = win_m1 + new_off;
                                        end_u32 = read_le_u32(cur_ptr + new_off);
                                    }
                                }
                            }
                            cand = next_cand;
                            chain = chain.wrapping_sub(1);
                            if chain == 0 || cand < min_wpos {
                                break;
                            }
                        }
                    }
                }

                if H3_POLICY == 2 {
                    if mlen < 3 {
                        let d3 = wpos.wrapping_sub(c3);
                        if d3 < 8192 && d3 < wpos {
                            let p3 = cur_ptr - d3;
                            if ((read_le_u32(p3) ^ v4) & 0xFFFFFF) == 0 {
                                mlen = 3;
                                mdist = d3 as u32;
                            }
                        }
                    }
                } else if H3_POLICY != 3 {
                    if mlen < 3 {
                        let h3p = ctx.head3;
                        let h3l = hash3(v4);
                        let c3l = (*(h3p + h3l)) as usize;
                        *(h3p + h3l) = wpos as u16;
                        let d3 = wpos.wrapping_sub(c3l);
                        if d3 < 8192 && d3 < wpos {
                            let p3 = cur_ptr - d3;
                            if ((read_le_u32(p3) ^ v4) & 0xFFFFFF) == 0 {
                                mlen = 3;
                                mdist = d3 as u32;
                            }
                        }
                    } else if H3_POLICY == 1 && mlen < 4 {
                        *(ctx.head3 + hash3(v4)) = wpos as u16;
                    }
                }

                let mut match_wpos: usize = wpos;
                let mut emit_len: usize = 0;
                let mut emit_dist: u32 = 0;
                let mut next_wpos: usize = wpos;

                if MODE == MODE_FAST {
                    if mlen < MIN_MATCH {
                        wpos = wpos.wrapping_add(1);
                        continue;
                    }
                    emit_len = mlen;
                    emit_dist = mdist;
                    next_wpos = wpos.wrapping_add(mlen);
                } else if prev_len >= MIN_MATCH {
                    let prev_dist = (prev_state & 0xFFFF) as u32;
                    let lazy_depth = (prev_state >> 32) as u32;
                    let better = if MODE == MODE_LAZY || lazy_depth == 0 {
                        mlen > prev_len && (mlen > prev_len.wrapping_add(1) || mdist < prev_dist << 5)
                    } else {
                        mlen >= prev_len.wrapping_add(2)
                    };
                    if better {
                        if mlen < MAX_LAZY {
                            prev_state = mdist as u64 | mlen as u64 << 16;
                            wpos = wpos.wrapping_add(1);
                            continue;
                        }
                        emit_len = mlen;
                        emit_dist = mdist;
                        next_wpos = wpos.wrapping_add(mlen);
                        prev_state = 0;
                    } else if MODE == MODE_LAZY2 && lazy_depth == 0 && prev_len < MAX_LAZY >> 1 {
                        prev_state = prev_dist as u64 | prev_len as u64 << 16 | 1u64 << 32;
                        wpos = wpos.wrapping_add(1);
                        continue;
                    } else {
                        match_wpos = if MODE == MODE_LAZY {
                            wpos.wrapping_sub(1)
                        } else {
                            wpos.wrapping_sub(1usize.wrapping_add(lazy_depth as usize))
                        };
                        emit_len = prev_len;
                        emit_dist = prev_dist;
                        next_wpos = match_wpos.wrapping_add(prev_len);
                        prev_state = 0;
                    }
                } else {
                    if mlen < MIN_MATCH {
                        wpos = wpos.wrapping_add(1);
                        continue;
                    }
                    if mlen < MAX_LAZY {
                        prev_state = mdist as u64 | mlen as u64 << 16;
                        wpos = wpos.wrapping_add(1);
                        continue;
                    }
                    emit_len = mlen;
                    emit_dist = mdist;
                    next_wpos = wpos.wrapping_add(mlen);
                }

                anchor_seqs = u16_emit_match::<INSERT_HASH3, STRIDED>(
                    ctx,
                    anchor_seqs,
                    match_wpos,
                    emit_len,
                    emit_dist,
                    wpos,
                    next_wpos,
                );
                wpos = next_wpos;
            }
            pos = ctx.slide_base.wrapping_add(wpos.wrapping_sub(1));
        }
    }

    return lz77_u16_tail::<MODE, INSERT_HASH3, STRIDED, H3_POLICY, MAX_CHAIN, NICE_LEN, MAX_LAZY>(
        ctx,
        pos,
        (anchor_seqs & 0xFFFF_FFFF) as usize,
        (anchor_seqs >> 32) as usize,
        prev_state,
    );
}

// ============================================================================
// Levels 10..=12: Binary-tree matchfinder + near-optimal multi-pass DP parser.
// ============================================================================

const OPT_BLOCK_LEN: usize = 32768;
const OPT_INF_COST: u32 = 0x3FFFFFFF;
// Binary tree restricts max distance to `WINDOW_SIZE - 1` so `cand_pos & WINDOW_MASK != pos & WINDOW_MASK`,
// guaranteeing every BST descent is strictly acyclic without slot aliasing.
const BT_MAX_DIST: u32 = 32767;

// Context struct for `opt_dp_pass` so arguments pass in one register with zero frame spills.
// `node_p` packs `(cost: u32) << 32 | (dist: u16) << 16 | (len: u16)` into one `u64` per position.
struct OptDpCtx {
    src_block: *const u8,
    blen: usize,
    node_p: *mut u64,
    m_p: *const u32,
    off_p: *const u32,
    lit_cost_p: *const u32,
    len_cost_p: *const u32,
    dist_cost_p: *const u32,
}

// Unchecked forward DP pass over pre-collected strictly-increasing candidate matches.
// `SUBLEN_CAP == 0` evaluates only full match lengths (fast initial cost-estimation pass);
// `SUBLEN_CAP > 0` evaluates all sub-lengths up to `SUBLEN_CAP` plus `mlen - 1` and `mlen`.
@noinline
unsafe const fn opt_dp_pass<const SUBLEN_CAP: u32>(ctx: &OptDpCtx) {
    let blen = ctx.blen;
    let node_p = ctx.node_p;
    let src_block = ctx.src_block;
    let m_p = ctx.m_p;
    let off_p = ctx.off_p;
    let lit_cost_p = ctx.lit_cost_p;
    let len_cost_p = ctx.len_cost_p;
    let dist_cost_p = ctx.dist_cost_p;

    let inf_node: u64 = OPT_INF_COST as u64 << 32;
    *node_p = 0;
    for i in 1..blen + 1 {
        *(node_p + i) = inf_node;
    }
    for rel_i in 0..blen {
        let c = (*(node_p + rel_i) >> 32) as u32;
        if c >= OPT_INF_COST {
            continue;
        }
        let b = (*(src_block + rel_i)) as usize;
        let lc_node = c.wrapping_add(*(lit_cost_p + b)) as u64 << 32;
        let next_r = rel_i.wrapping_add(1);
        if lc_node < *(node_p + next_r) {
            *(node_p + next_r) = lc_node;
        }
        let m_lo = (*(off_p + rel_i)) as usize;
        let m_hi = (*(off_p + next_r)) as usize;
        let mut prev_l: usize = 2;
        let mut mi = m_lo;
        while mi < m_hi {
            let mp = *(m_p + mi);
            let mlen = (mp & 0x1FF) as usize;
            let dsym = (mp >> 9 & 0x1F) as usize;
            let dist_hi: u64 = mp & 0xFFFF_0000;
            let dc = c.wrapping_add(*(dist_cost_p + dsym));
            if SUBLEN_CAP == 0 {
                let cand = dc.wrapping_add(*(len_cost_p + mlen)) as u64 << 32 | dist_hi | mlen as u64;
                let dp = rel_i.wrapping_add(mlen);
                if cand < *(node_p + dp) {
                    *(node_p + dp) = cand;
                }
            } else {
                let cap_max = SUBLEN_CAP as usize;
                let cap_l = if mlen > cap_max {
                    cap_max
                } else {
                    mlen
                };
                let mut l = prev_l.wrapping_add(1);
                while l <= cap_l {
                    let cand_node = dc.wrapping_add(*(len_cost_p + l)) as u64 << 32 | dist_hi | l as u64;
                    let dst_pos = rel_i.wrapping_add(l);
                    if cand_node < *(node_p + dst_pos) {
                        *(node_p + dst_pos) = cand_node;
                    }
                    l = l.wrapping_add(1);
                }
                if mlen > cap_max {
                    let l1 = mlen.wrapping_sub(1);
                    let cand1 = dc.wrapping_add(*(len_cost_p + l1)) as u64 << 32 | dist_hi | l1 as u64;
                    let dp1 = rel_i.wrapping_add(l1);
                    if cand1 < *(node_p + dp1) {
                        *(node_p + dp1) = cand1;
                    }
                    let cand2 = dc.wrapping_add(*(len_cost_p + mlen)) as u64 << 32 | dist_hi | mlen as u64;
                    let dp2 = rel_i.wrapping_add(mlen);
                    if cand2 < *(node_p + dp2) {
                        *(node_p + dp2) = cand2;
                    }
                }
                prev_l = mlen;
            }
            mi = mi.wrapping_add(1);
        }
    }
}

// Context struct for `bt_collect_matches` so invariant fields stay out of hot loop registers.
struct BtCtx {
    src_base: *const u8,
    block_start: usize,
    block_end: usize,
    pos_offset: u32,
    h4_ptr: *mut u32,
    h3_ptr: *mut u32,
    bt_child: *mut u32,
    off_p: *mut u32,
    max_depth: u32,
    nice_len: usize,
}

@noinline
unsafe const fn bt_extend_match(a: *const u8, b: *const u8, rem: usize) usize {
    return lz::match_len(a, b, rem);
}

@noinline
unsafe fn bt_grow_matches(opt_matches: &mut Vector<u32>, cur_len: usize) (*mut u32, usize) {
    opt_matches.set_len(cur_len);
    opt_matches.reserve(opt_matches.capacity());
    return opt_matches.as_mut_ptr(), opt_matches.capacity();
}

// Pure-leaf BST insertion for one position: inserts `pos` as new root of its `h4` tree and writes
// all strictly-increasing >=4-byte candidate matches into `m_p[m_len..]`. Takes 8 register args
// and keeps the inner BST loop completely spill-free.
@noinline
unsafe const fn bt_insert_pos(
    ctx: &BtCtx,
    pos: usize,
    max_l: usize,
    vpos: u32,
    mut cur_vpos: u32,
    m_p: *mut u32,
    mut m_len: usize,
) (usize, usize) {
    let src_base = ctx.src_base;
    let pos_offset = ctx.pos_offset;
    let bt_child = ctx.bt_child;
    let cur_ptr = src_base + pos;
    let nice = if ctx.nice_len < max_l {
        ctx.nice_len
    } else {
        max_l
    };
    let wmin = vpos.wrapping_sub(BT_MAX_DIST);
    let min_vpos = if wmin > pos_offset {
        wmin
    } else {
        pos_offset
    };

    let cur_slot = (pos & WINDOW_MASK) << 1;
    let mut ptr0 = bt_child + cur_slot;
    let mut ptr1 = ptr0 + 1;
    let mut len0: usize = 0;
    let mut len1: usize = 0;
    let mut best_len: usize = 3;
    let mut depth = ctx.max_depth;
    let mut grafted = false;

    while depth != 0 && cur_vpos >= min_vpos && cur_vpos < vpos {
        let cand_pos = cur_vpos.wrapping_sub(pos_offset) as usize;
        let cand_ptr = src_base + cand_pos;
        let mut l = if len0 < len1 {
            len0
        } else {
            len1
        };
        let rem_l = max_l.wrapping_sub(l);
        if likely(rem_l >= 8) {
            let diff = read_le_u64(cur_ptr + l) ^ read_le_u64(cand_ptr + l);
            if likely(diff != 0) {
                l = l.wrapping_add(diff.trailing_zeros() >> 3);
            } else {
                l = l.wrapping_add(8).wrapping_add(
                    bt_extend_match(cur_ptr + l.wrapping_add(8), cand_ptr + l.wrapping_add(8), rem_l.wrapping_sub(8)),
                );
            }
        } else {
            l = l.wrapping_add(bt_extend_match(cur_ptr + l, cand_ptr + l, rem_l));
        }

        let cslot = (cand_pos & WINDOW_MASK) << 1;
        if l > best_len {
            let d = vpos.wrapping_sub(cur_vpos);
            let dsym = tbl::dist_sym_unchecked(d);
            *(m_p + m_len) = pack_opt_match(l, dsym, d);
            m_len = m_len.wrapping_add(1);
            best_len = l;
            if l >= nice {
                if l >= MAX_MATCH {
                    *ptr0 = *(bt_child + cslot);
                    *ptr1 = *(bt_child + cslot.wrapping_add(1));
                    grafted = true;
                }
                break;
            }
        }
        if unlikely(l >= max_l) {
            break;
        }

        if *(cand_ptr + l) < *(cur_ptr + l) {
            *ptr0 = cur_vpos;
            ptr0 = bt_child + cslot.wrapping_add(1);
            let next_v = *ptr0;
            if next_v >= cur_vpos {
                break;
            }
            cur_vpos = next_v;
            len0 = l;
        } else {
            *ptr1 = cur_vpos;
            ptr1 = bt_child + cslot;
            let next_v = *ptr1;
            if next_v >= cur_vpos {
                break;
            }
            cur_vpos = next_v;
            len1 = l;
        }
        depth = depth.wrapping_sub(1);
    }

    if !grafted {
        *ptr0 = 0;
        *ptr1 = 0;
    }
    return m_len, best_len;
}

// libdeflate-style binary-tree matchfinder: a single O(depth) BST insert at each position
// simultaneously updates the 32 KiB sliding-window tree (`bt_child[2 * WINDOW_SIZE]`) and
// collects all strictly-increasing `(len, dist)` optimal match candidates across the full window.
@noinline
unsafe fn bt_collect_matches(ctx: &BtCtx, opt_matches: &mut Vector<u32>, opt_offsets: &mut Vector<u32>) {
    let src_base = ctx.src_base;
    let block_start = ctx.block_start;
    let block_end = ctx.block_end;
    let pos_offset = ctx.pos_offset;
    let h4_ptr = ctx.h4_ptr;
    let h3_ptr = ctx.h3_ptr;
    let off_p = ctx.off_p;
    let blen = block_end - block_start;
    let match_limit = if block_end >= 5 {
        block_end - 5
    } else {
        block_start
    };
    let mut m_p = opt_matches.as_mut_ptr();
    let mut m_cap = opt_matches.capacity();
    let mut m_len: usize = 0;

    let mut rel: usize = 0;
    while rel < blen {
        *(off_p + rel) = m_len as u32;
        let pos = block_start.wrapping_add(rel);
        if unlikely(pos > match_limit) {
            rel = rel.wrapping_add(1);
            continue;
        }
        if unlikely(m_len.wrapping_add(64) > m_cap) {
            let (np, nc) = bt_grow_matches(opt_matches, m_len);
            m_p = np;
            m_cap = nc;
        }
        let cur_ptr = src_base + pos;
        let rem = block_end.wrapping_sub(pos);
        let max_l = if rem > MAX_MATCH {
            MAX_MATCH
        } else {
            rem
        };
        let vpos = pos_offset.wrapping_add(pos as u32);
        let v4 = read_le_u32(cur_ptr);

        // 3-byte hash probe: record an exact 3-byte match (if 4th byte differs; >=4 is found by BT).
        let h3 = hash3(v4);
        let c3 = *(h3_ptr + h3);
        *(h3_ptr + h3) = vpos;
        let d3 = vpos.wrapping_sub(c3);
        if d3.wrapping_sub(1) < BT_MAX_DIST && c3 >= pos_offset {
            let p3 = cur_ptr - d3 as usize;
            let p3_v4 = read_le_u32(p3);
            if (p3_v4 & 0xFFFFFF) == (v4 & 0xFFFFFF) && p3_v4 != v4 {
                *(m_p + m_len) = pack_opt_match(3, tbl::dist_sym_unchecked(d3), d3);
                m_len = m_len.wrapping_add(1);
            }
        }

        let h4 = hash4(v4, HASH4_BITS);
        let cur_vpos = *(h4_ptr + h4);
        *(h4_ptr + h4) = vpos;

        let wmin = vpos.wrapping_sub(BT_MAX_DIST);
        let min_vpos = if wmin > pos_offset {
            wmin
        } else {
            pos_offset
        };
        let mut best_len: usize = 3;
        if cur_vpos >= min_vpos && cur_vpos < vpos {
            let (new_m_len, bl) = bt_insert_pos(ctx, pos, max_l, vpos, cur_vpos, m_p, m_len);
            m_len = new_m_len;
            best_len = bl;
        } else {
            let cur_slot = (pos & WINDOW_MASK) << 1;
            *(ctx.bt_child + cur_slot) = 0;
            *(ctx.bt_child + cur_slot.wrapping_add(1)) = 0;
        }

        if unlikely(best_len >= ctx.nice_len && best_len >= 64) {
            let skip = best_len.wrapping_sub(1);
            let mut k: usize = 1;
            let cur_m = m_len as u32;
            while k < skip && rel.wrapping_add(k) < blen {
                *(off_p + rel.wrapping_add(k)) = cur_m;
                k = k.wrapping_add(1);
            }
            rel = rel.wrapping_add(k);
        } else {
            rel = rel.wrapping_add(1);
        }
    }
    *(off_p + blen) = m_len as u32;
    opt_offsets.set_len(blen + 1);
    opt_matches.set_len(m_len);
}

fn lz77_optimal_block(
    src_base: *const u8,
    block_start: usize,
    block_end: usize,
    pos_offset: u32,
    head4: &mut Vector<u32>,
    head3: &mut Vector<u32>,
    bt_child: &mut Vector<u32>,
    seqs_out: &mut Vector<u64>,
    litlen_freqs: []mut u32,
    dist_freqs: []mut u32,
    opt_matches: &mut Vector<u32>,
    opt_offsets: &mut Vector<u32>,
    dp_nodes: &mut Vector<u64>,
    max_depth: u32,
    nice_len: usize,
    num_passes: u32,
) {
    let blen = block_end - block_start;
    opt_matches.clear();
    opt_offsets.clear();
    if opt_offsets.capacity() < blen + 1 {
        opt_offsets.reserve(blen + 1);
    }
    if opt_matches.capacity() < blen * 2 + 128 {
        opt_matches.reserve(blen * 2 + 128);
    }

    let bt_ctx = BtCtx {
        src_base: src_base,
        block_start: block_start,
        block_end: block_end,
        pos_offset: pos_offset,
        h4_ptr: head4.as_mut_ptr(),
        h3_ptr: head3.as_mut_ptr(),
        bt_child: bt_child.as_mut_ptr(),
        off_p: opt_offsets.as_mut_ptr(),
        max_depth: max_depth,
        nice_len: nice_len,
    };
    unsafe bt_collect_matches(&bt_ctx, opt_matches, opt_offsets);

    if dp_nodes.len() < blen + 1 {
        dp_nodes.resize_default(blen + 1);
    }

    let mut lit_cost: [u32; 256] = [8; 256];
    let mut len_cost: [u32; 259] = [0; 259];
    let mut dist_cost: [u32; 30] = [0; 30];
    for l in 3..259usize {
        let lsym = tbl::LEN_SYM_LUT[l] as usize;
        let base_bits: u32 = tbl::FIXED_LITLEN_LEN[lsym];
        let ex: u32 = tbl::LEN_EXTRA_BITS_LUT[l];
        len_cost[l] = base_bits + ex;
    }
    for d in 0..30usize {
        let ex: u32 = tbl::DIST_EXTRA[d];
        dist_cost[d] = 5u32 + ex;
    }

    let mut tmp_codes: [u16; 288] = [0; 288];
    let mut tmp_ll_len: [u8; 288] = [0; 288];
    let mut tmp_d_codes: [u16; 32] = [0; 32];
    let mut tmp_d_len: [u8; 32] = [0; 32];

    for pass in 0..num_passes {
        let dp_ctx = OptDpCtx {
            src_block: unsafe {
                src_base + block_start
            },
            blen: blen,
            node_p: dp_nodes.as_mut_ptr(),
            m_p: opt_matches.as_ptr(),
            off_p: opt_offsets.as_ptr(),
            lit_cost_p: &lit_cost[0],
            len_cost_p: &len_cost[0],
            dist_cost_p: &dist_cost[0],
        };
        if pass + 1 < num_passes {
            unsafe opt_dp_pass::<0>(&dp_ctx);
        } else {
            unsafe opt_dp_pass::<10>(&dp_ctx);
        }

        let node_s = dp_nodes.as_mut_slice();

        for i in 0..286usize {
            litlen_freqs[i] = 0;
        }
        for i in 0..30usize {
            dist_freqs[i] = 0;
        }
        litlen_freqs[256] = 1;

        // Backtrack in-place: overwrite the upper 32 bits of `node_s[rev_count]` (`rev_count <= blen - cur`
        // wait: store ops in `opt_offsets`? No, `rev_count` only writes `node_s[0..rev_count]` after
        // reading `cur`, and `cur` decreases from `blen` down while `rev_count` increases from `0`,
        // so use the upper 32 bits of `node_s[rev_count]`? They could cross! Use `node_s`'s upper 32 bits
        // ONLY after copying? Better: write packed op into `node_s[rev_count]`? Wait: `cur` only needs
        // low 32 bits (`len | dist << 16`), so writing op into HIGH 32 bits of `node_s[rev_count]`
        // NEVER touches low 32 bits read by `cur`!).
        let mut rev_count: usize = 0;
        let mut cur = blen;
        while cur > 0 {
            let low = (node_s[cur] & 0xFFFF_FFFF) as u32;
            let l = (low & 0xFFFF) as usize;
            if l == 0 {
                let b = (unsafe *(src_base + block_start + cur - 1)) as usize;
                litlen_freqs[b] += 1;
                node_s[rev_count] = node_s[rev_count] & 0xFFFF_FFFF;
                rev_count += 1;
                cur -= 1;
            } else {
                let d = low >> 16;
                let lsym = tbl::LEN_SYM_LUT[l] as usize;
                let dsym = (unsafe tbl::dist_sym_unchecked(d)) as usize;
                litlen_freqs[lsym] += 1;
                dist_freqs[dsym] += 1;
                node_s[rev_count] = node_s[rev_count] & 0xFFFF_FFFF | low as u64 << 32;
                rev_count += 1;
                cur -= l;
            }
        }

        if pass + 1 < num_passes {
            build_huffman_codes(litlen_freqs, 286, 15, true, tmp_codes, tmp_ll_len);
            build_huffman_codes(dist_freqs, 30, 15, true, tmp_d_codes, tmp_d_len);
            for b in 0..256usize {
                lit_cost[b] = if tmp_ll_len[b] != 0 {
                    tmp_ll_len[b]
                } else {
                    15
                };
            }
            for l in 3..259usize {
                let lsym = tbl::LEN_SYM_LUT[l] as usize;
                let base_b: u32 = if tmp_ll_len[lsym] != 0 {
                    tmp_ll_len[lsym]
                } else {
                    15
                };
                len_cost[l] = base_b + tbl::LEN_EXTRA_BITS_LUT[l] as u32;
            }
            for d in 0..30usize {
                let base_b: u32 = if tmp_d_len[d] != 0 {
                    tmp_d_len[d]
                } else {
                    15
                };
                dist_cost[d] = base_b + tbl::DIST_EXTRA[d] as u32;
            }
        } else {
            seqs_out.clear();
            let mut litrun: u32 = 0;
            let mut idx = rev_count;
            while idx > 0 {
                idx -= 1;
                let op = (node_s[idx] >> 32) as u32;
                if op == 0 {
                    litrun += 1;
                } else {
                    let l = (op & 0xFFFF) as usize;
                    let d = op >> 16;
                    let dsym = (unsafe tbl::dist_sym_unchecked(d)) as usize;
                    seqs_out.push(pack_seq(litrun, l, d, dsym));
                    litrun = 0;
                }
            }
            if litrun != 0 {
                seqs_out.push(pack_seq(litrun, 0, 0, 0));
            }
        }
    }
}

/// Reusable RFC 1951 DEFLATE compressor retaining hash tables, chains, and sequence scratch.
///
/// Reusing one [`DeflateCompressor`] across calls achieves zero steady-state heap allocations.
/// Hash chains (`prev`, `head3`) and binary-tree matchfinder (`bt_child`) are lazily allocated
/// only when compression levels that require them are invoked.
pub struct DeflateCompressor {
    head1: Vector<u16>,
    head4: Vector<u32>,
    head3: Vector<u32>,
    head4_u16: Vector<u16>,
    head3_u16: Vector<u16>,
    prev: Vector<u16>,
    bt_child: Vector<u32>,
    seqs: Vector<u64>,
    opt_matches: Vector<u32>,
    opt_offsets: Vector<u32>,
    dp_nodes: Vector<u64>,
    pos_offset: u32,
}

extend DeflateCompressor {
    /// Create a reusable [`DeflateCompressor`] with minimal upfront allocation (tables lazily grown).
    pub fn new() DeflateCompressor {
        return DeflateCompressor {
            head1: Vector::<u16>::new(),
            head4: Vector::<u32>::new(),
            head3: Vector::<u32>::new(),
            head4_u16: Vector::<u16>::new(),
            head3_u16: Vector::<u16>::new(),
            prev: Vector::<u16>::new(),
            bt_child: Vector::<u32>::new(),
            seqs: Vector::<u64>::new(),
            opt_matches: Vector::<u32>::new(),
            opt_offsets: Vector::<u32>::new(),
            dp_nodes: Vector::<u64>::new(),
            pos_offset: 65536,
        };
    }

    const fn ensure_tables(self: &mut DeflateCompressor, level: u32) {
        if level <= 1 {
            if self.head1.len() < HASH1_SIZE {
                self.head1.resize_default(HASH1_SIZE);
            }
            return;
        }
        if level >= 4 && level <= 7 {
            if self.head4_u16.len() < HASH4_SIZE {
                self.head4_u16.resize_default(HASH4_SIZE);
            }
            if self.head3_u16.len() < HASH3_SIZE {
                self.head3_u16.resize_default(HASH3_SIZE);
            }
            if self.prev.len() < WINDOW_SIZE {
                self.prev.resize_default(WINDOW_SIZE);
            }
            return;
        }
        if self.head4.len() < HASH4_SIZE {
            self.head4.resize_default(HASH4_SIZE);
        }
        if level <= 9 {
            if self.prev.len() < WINDOW_SIZE {
                self.prev.resize_default(WINDOW_SIZE);
            }
            if level >= 2 && self.head3.len() < HASH3_SIZE {
                self.head3.resize_default(HASH3_SIZE);
            }
        } else {
            if self.head3.len() < HASH3_SIZE {
                self.head3.resize_default(HASH3_SIZE);
            }
            let bt_len = WINDOW_SIZE * 2;
            if self.bt_child.len() < bt_len {
                self.bt_child.resize_default(bt_len);
            }
        }
    }

    const fn prepare_epoch(self: &mut DeflateCompressor, src_len: usize) {
        // Avoid O(table_size) memset on every call by advancing `pos_offset` past any previous entries.
        let need = src_len as u64 + 65536;
        if need >= 0x7000_0000 || self.pos_offset as u64 + need >= 0xF000_0000 {
            if self.head4.len() > 0 {
                unsafe ptr::write_bytes(self.head4.as_mut_ptr(), 0, self.head4.len());
            }
            if self.head3.len() > 0 {
                unsafe ptr::write_bytes(self.head3.as_mut_ptr(), 0, self.head3.len());
            }
            if self.bt_child.len() > 0 {
                unsafe ptr::write_bytes(self.bt_child.as_mut_ptr(), 0, self.bt_child.len());
            }
            self.pos_offset = 65536;
        }
    }

    /// Compress `src` as one or more DEFLATE blocks appended to `out`, carrying bit-writer state
    /// `(bitbuf, bitcount)` across streaming chunks. Only the final chunk sets `is_final = true`.
    pub(package) fn compress_blocks_into(
        self: &mut DeflateCompressor,
        src: []u8,
        raw_level: u32,
        is_final: bool,
        bitbuf: &mut u64,
        bitcount: &mut u32,
        out: &mut Vector<u8>,
    ) {
        let level = if raw_level > 12 {
            12u32
        } else {
            raw_level
        };
        let n = src.len();

        if level == 0 || n == 0 {
            if n == 0 {
                // Shortest valid empty DEFLATE block: fixed empty block (10 bits: BFINAL, BTYPE=01, EOB=0000000).
                out.reserve(16);
                let start_len = out.len();
                let mut bw = BitWriter {
                    ptr: unsafe {
                        out.as_mut_ptr() + start_len
                    },
                    bitbuf: *bitbuf,
                    bitcount: *bitcount,
                };
                unsafe {
                    let hdr: u64 = if is_final {
                        1u64 | 1u64 << 1
                    } else {
                        1u64 << 1
                    };
                    bw_put(&mut bw, hdr, 3);
                    bw_put(&mut bw, 0, 7); // Fixed EOB (symbol 256) is 7 zero bits.
                    bw_flush_branchless(&mut bw);
                    let new_len = bw.ptr as usize - out.as_mut_ptr() as usize;
                    out.set_len(new_len);
                }
                let next_bb = bw.bitbuf;
                let next_bc = bw.bitcount;
                *bitbuf = next_bb;
                *bitcount = next_bc;
                return;
            }
            emit_stored_blocks(src, is_final, bitbuf, bitcount, out);
            return;
        }

        self.ensure_tables(level);
        if level >= 4 && level <= 7 {
            unsafe {
                ptr::write_bytes(self.head4_u16.as_mut_ptr(), 0, HASH4_SIZE);
                ptr::write_bytes(self.head3_u16.as_mut_ptr(), 0, HASH3_SIZE);
            }
        } else {
            self.prepare_epoch(n);
        }
        let mut slide_base: usize = 0;
        let pos_offset = self.pos_offset;
        let src_base = src.as_ptr();

        let block_size: usize = if level >= 10 {
            OPT_BLOCK_LEN
        } else if level == 1 {
            // Keep per-chunk `seqs` below macOS's 128 KiB `vm_allocate` threshold for parallel
            // chunks (`< 512 KiB`), while using 128 KiB blocks on large serial streams to halve
            // Huffman tree builds.
            if n < 512 * 1024 {
                61440
            } else {
                131072
            }
        } else {
            262144
        };

        // Ensure sequence buffer can hold worst-case sequences (`eff_block / 4 + 4` for L1 since
        // `lz77_turbo_block` only emits matches of length >= 4; `eff_block / 3 + 4` otherwise).
        self.seqs.clear();
        let eff_block = if n < block_size {
            n
        } else {
            block_size
        };
        let max_seqs = if level == 1 {
            eff_block / 4 + 4
        } else {
            eff_block / 3 + 4
        };
        if self.seqs.capacity() < max_seqs {
            self.seqs.reserve(max_seqs);
        }

        let mut hc = HuffCodes {
            litlen_code: [0; 288],
            litlen_len: [0; 288],
            dist_code: [0; 32],
            dist_len: [0; 32],
            precode_code: [0; 19],
            precode_len: [0; 19],
            hlit: 257,
            hdist: 1,
            hclen: 4,
            rle_syms: [0; 320],
            rle_extra: [0; 320],
            rle_count: 0,
            dyn_bits: 0,
            fixed_bits: 0,
        };

        let mut litlen_freqs: [u32; 286] = [0; 286];
        let mut dist_freqs: [u32; 30] = [0; 30];

        let mut block_start: usize = 0;
        while block_start < n {
            let mut block_end = block_start + block_size;
            if block_end > n {
                block_end = n;
            }
            let block_final = is_final && block_end == n;

            for i in 0..286usize {
                litlen_freqs[i] = 0;
            }
            for i in 0..30usize {
                dist_freqs[i] = 0;
            }

            if level >= 10 {
                let (mdepth, nice, passes) = if level == 10 {
                    (16u32, 64usize, 1u32)
                } else if level == 11 {
                    (24u32, 96usize, 2u32)
                } else {
                    (28u32, 128usize, 2u32)
                };
                lz77_optimal_block(
                    src_base,
                    block_start,
                    block_end,
                    pos_offset,
                    &mut self.head4,
                    &mut self.head3,
                    &mut self.bt_child,
                    &mut self.seqs,
                    litlen_freqs,
                    dist_freqs,
                    &mut self.opt_matches,
                    &mut self.opt_offsets,
                    &mut self.dp_nodes,
                    mdepth,
                    nice,
                    passes,
                );
            } else {
                let num_seqs = unsafe {
                    if level == 1 {
                        if likely(block_start >= WINDOW_SIZE) {
                            lz77_turbo_window_block(
                                src_base,
                                block_start,
                                block_end,
                                self.head1.as_mut_ptr(),
                                self.seqs.as_mut_ptr(),
                                &mut litlen_freqs[0],
                                &mut dist_freqs[0],
                            )
                        } else {
                            lz77_turbo_block(
                                src_base,
                                block_start,
                                block_end,
                                self.head1.as_mut_ptr(),
                                self.seqs.as_mut_ptr(),
                                &mut litlen_freqs[0],
                                &mut dist_freqs[0],
                            )
                        }
                    } else {
                        let cctx = ChainCtx {
                            src_base: src_base,
                            block_start: block_start,
                            block_end: block_end,
                            pos_offset: pos_offset,
                            head4: self.head4.as_mut_ptr(),
                            head3: self.head3.as_mut_ptr(),
                            prev: self.prev.as_mut_ptr(),
                            seqs_out: self.seqs.as_mut_ptr(),
                            litlen_freqs: &mut litlen_freqs[0],
                            dist_freqs: &mut dist_freqs[0],
                            max_insert: 258,
                        };
                        if level == 2 {
                            lz77_chain_block::<MODE_LAZY, 0, 1, 0, 12, 48, 24, 4>(&cctx)
                        } else if level == 3 {
                            lz77_chain_block::<MODE_LAZY, 2, 1, 0, 12, 48, 24, 4>(&cctx)
                        } else if level >= 4 && level <= 7 {
                            let mut uctx = U16Ctx {
                                src_base: src_base,
                                block_start: block_start,
                                block_end: block_end,
                                slide_base: slide_base,
                                head4: self.head4_u16.as_mut_ptr(),
                                head3: self.head3_u16.as_mut_ptr(),
                                prev: self.prev.as_mut_ptr(),
                                seqs_out: self.seqs.as_mut_ptr(),
                                litlen_freqs: &mut litlen_freqs[0],
                                dist_freqs: &mut dist_freqs[0],
                            };
                            let ns = if level == 4 {
                                lz77_u16_block::<MODE_LAZY, 2, 1, 2, 12, 48, 24>(&mut uctx)
                            } else if level == 5 {
                                lz77_u16_block::<MODE_LAZY, 2, 1, 2, 16, 96, 24>(&mut uctx)
                            } else if level == 6 {
                                lz77_u16_block::<MODE_LAZY, 1, 1, 2, 16, 96, 24>(&mut uctx)
                            } else {
                                lz77_u16_block::<MODE_LAZY2, 1, 1, 2, 24, 96, 32>(&mut uctx)
                            };
                            slide_base = uctx.slide_base;
                            ns
                        } else if level == 8 {
                            lz77_chain_block::<MODE_LAZY2, 1, 1, 2, 48, 128, 64, 3>(&cctx)
                        } else {
                            lz77_chain_block::<MODE_LAZY2, 1, 1, 2, 128, 258, 128, 3>(&cctx)
                        }
                    }
                };
                unsafe self.seqs.set_len(num_seqs);
            }

            let max_ll_bits: usize = if level == 1 {
                12
            } else {
                15
            };
            flush_parsed_block(
                src[block_start..block_end],
                &self.seqs,
                litlen_freqs,
                dist_freqs,
                max_ll_bits,
                block_final,
                &mut hc,
                bitbuf,
                bitcount,
                out,
            );
            block_start = block_end;
        }

        // Keep `pos_offset` strictly a multiple of `WINDOW_SIZE` (`32768`) so `(vpos & WINDOW_MASK) == (pos & WINDOW_MASK)`.
        let advance = (n as u32).wrapping_add(65536).wrapping_add(WINDOW_MASK as u32) & ~(WINDOW_MASK as u32);
        self.pos_offset = self.pos_offset.wrapping_add(advance);
    }

    /// Flush any remaining partial byte (`bitcount` in `1..=7`) from the bit-writer into `out`.
    pub(package) fn finish_bits(bitbuf: u64, bitcount: u32, out: &mut Vector<u8>) {
        if bitcount != 0 {
            out.push((bitbuf & 0xFF) as u8);
        }
    }

    /// Compress `src` at compression `level` (`0..=12`, clamped) and append raw DEFLATE bytes to `out`.
    pub fn compress_into(self: &mut DeflateCompressor, src: []u8, level: u32, out: &mut Vector<u8>) {
        let mut bitbuf: u64 = 0;
        let mut bitcount: u32 = 0;
        self.compress_blocks_into(src, level, true, &mut bitbuf, &mut bitcount, out);
        DeflateCompressor::finish_bits(bitbuf, bitcount, out);
    }

    /// Compress `src` at compression `level` (`0..=12`, clamped) into a new `Vector<u8>`.
    pub fn compress_level(self: &mut DeflateCompressor, src: []u8, level: u32) Vector<u8> {
        let mut out = Vector::<u8>::with_capacity(src.len() / 2 + 64);
        self.compress_into(src, level, &mut out);
        return out;
    }

    /// Compress `src` at the default compression level (`6`) into a new `Vector<u8>`.
    pub fn compress(self: &mut DeflateCompressor, src: []u8) Vector<u8> {
        return self.compress_level(src, 6);
    }
}

/// Compress `src` into a raw RFC 1951 DEFLATE stream at the default compression level (`6`).
pub fn compress(src: []u8) Vector<u8> {
    let mut comp = DeflateCompressor::new();
    return comp.compress(src);
}

/// Compress `src` into a raw RFC 1951 DEFLATE stream at `level` (`0..=12`, clamped).
pub fn compress_level(src: []u8, level: u32) Vector<u8> {
    let mut comp = DeflateCompressor::new();
    return comp.compress_level(src, level);
}

/// Compress `src` at `level` (`0..=12`, clamped) and append raw RFC 1951 DEFLATE bytes into `out`.
pub fn compress_into(src: []u8, level: u32, out: &mut Vector<u8>) {
    let mut comp = DeflateCompressor::new();
    comp.compress_into(src, level, out);
}
