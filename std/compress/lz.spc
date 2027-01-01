// High-speed LZ77 match-length scanning and SIMD/SWAR overlapping match-copy kernels.
// Hot fast-path copy helpers require tail slack (`>= 16` or `>= 32` writable bytes past `dst + len`)
// so loops execute unconditional unaligned 16-byte SIMD stores without per-byte bounds checks.
import std::mem::ptr;
import std::simd as simd;

// Precomputed 16-byte byte-shuffle masks for overlapping copies with `offset` in `1..16`.
// For offset `k`, lane `j` maps to `j % k` so `swizzle_or_zero(v, MASK[k])` tiles the first `k`
// bytes across a full 16-byte register in one instruction (`tbl` on AArch64, `pshufb` on x86-64).
const fn make_overlap_masks() [[u8; 16]; 16] {
    let mut m: [[u8; 16]; 16] = [[0; 16]; 16];
    for off in 1..16usize {
        for j in 0..16usize {
            m[off][j] = (j % off) as u8;
        }
    }
    return m;
}

// Effective period (multiple of `offset` in `8..=16`) after tiling an `offset < 16` pattern into 16 B.
// Copying from `dst - period` then emits non-overlapping 16-byte (or 8-byte) chunks at full SIMD speed.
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

/// Count common leading bytes starting at `a` and `b` up to `max_len` using 8-byte SWAR XOR + `ctz`.
///
/// Safety: `a[0..max_len]` and `b[0..max_len]` must be readable.
@always_inline
pub unsafe const fn match_len(a: *const u8, b: *const u8, max_len: usize) usize {
    let mut pa = a;
    let mut pb = b;
    let a_end = a + max_len;
    if max_len >= 8 {
        let a_end8 = a_end - 8;
        while pa <= a_end8 {
            let diff = ptr::read_unaligned::<u64>(pa) ^ ptr::read_unaligned::<u64>(pb);
            if diff != 0 {
                let bits = if ENDIAN == Endian::Big {
                    diff.leading_zeros()
                } else {
                    diff.trailing_zeros()
                };
                return ((pa - a) as usize).wrapping_add(bits >> 3);
            }
            pa = pa + 8;
            pb = pb + 8;
        }
    }
    let mut n = (pa - a) as usize;
    if n.wrapping_add(4) <= max_len {
        let diff = ptr::read_unaligned::<u32>(a + n) ^ ptr::read_unaligned::<u32>(b + n);
        if diff != 0 {
            let bits = if ENDIAN == Endian::Big {
                diff.leading_zeros()
            } else {
                diff.trailing_zeros()
            };
            return n.wrapping_add(bits >> 3);
        }
        n = n.wrapping_add(4);
    }
    if n < max_len && *(a + n) == *(b + n) {
        n = n.wrapping_add(1);
        if n < max_len && *(a + n) == *(b + n) {
            n = n.wrapping_add(1);
            if n < max_len && *(a + n) == *(b + n) {
                n = n.wrapping_add(1);
            }
        }
    }
    return n;
}

/// Unconditionally wild-copy `len` non-overlapping bytes from `src` to `dst` in 32-byte SIMD chunks.
///
/// Safety: `src` and `dst` must not overlap within `32` bytes, and both must have at least
/// `len + 32` accessible bytes.
@always_inline
pub unsafe const fn wild_copy_32(dst: *mut u8, src: *const u8, len: usize) {
    let v0 = simd::load_unaligned::<u8, 16>(src);
    simd::store_unaligned::<u8, 16>(dst, v0);
    let v1 = simd::load_unaligned::<u8, 16>(src + 16);
    simd::store_unaligned::<u8, 16>(dst + 16, v1);
    if unlikely(len > 32) {
        copy_match_wild_long(dst + 32, src + 32, dst + len);
    }
}

/// Unconditionally wild-copy `len` non-overlapping bytes from `src` to `dst` in 16-byte SIMD chunks.
///
/// Safety: `src` and `dst` must not overlap within `16` bytes, and both must have at least
/// `((len + 15) & ~15)` accessible bytes (or `len + 16` slack).
@always_inline
pub unsafe const fn wild_copy_16(dst: *mut u8, src: *const u8, len: usize) {
    let v0 = simd::load_unaligned::<u8, 16>(src);
    simd::store_unaligned::<u8, 16>(dst, v0);
    if likely(len <= 16) {
        return;
    }
    let v1 = simd::load_unaligned::<u8, 16>(src + 16);
    simd::store_unaligned::<u8, 16>(dst + 16, v1);
    if likely(len <= 32) {
        return;
    }
    copy_match_wild_long(dst + 32, src + 32, dst + len);
}

@noinline
unsafe const fn copy_match_wild_long(mut dst: *mut u8, mut src: *const u8, end: *mut u8) {
    // 64 B/iter NEON unroll; store each 16 B vector before the next load so `16 <= offset < 64`
    // stays exact while non-overlapping copies still pipeline via hardware memory disambiguation.
    while dst + 64 <= end {
        let v0 = simd::load_unaligned::<u8, 16>(src);
        simd::store_unaligned::<u8, 16>(dst, v0);
        let v1 = simd::load_unaligned::<u8, 16>(src + 16);
        simd::store_unaligned::<u8, 16>(dst + 16, v1);
        let v2 = simd::load_unaligned::<u8, 16>(src + 32);
        simd::store_unaligned::<u8, 16>(dst + 32, v2);
        let v3 = simd::load_unaligned::<u8, 16>(src + 48);
        simd::store_unaligned::<u8, 16>(dst + 48, v3);
        dst = dst + 64;
        src = src + 64;
    }
    while dst < end {
        let v = simd::load_unaligned::<u8, 16>(src);
        simd::store_unaligned::<u8, 16>(dst, v);
        dst = dst + 16;
        src = src + 16;
    }
}

@noinline
unsafe const fn copy_match_overlap_wild(mut dst: *mut u8, offset: usize, len: usize) {
    let end = dst + len;
    if offset == 1 {
        let fill = Simd::<u8, 16>::splat(*(dst - 1));
        simd::store_unaligned::<u8, 16>(dst, fill);
        dst = dst + 16;
        while dst < end {
            simd::store_unaligned::<u8, 16>(dst, fill);
            dst = dst + 16;
        }
        return;
    }
    // Tile the first `offset` bytes across a 16-byte vector via a single `tbl`/`pshufb` swizzle.
    let pat = simd::load_unaligned::<u8, 16>(dst - offset);
    let mask = Simd::<u8, 16>::from_array(OVERLAP_MASKS[offset]);
    let tiled = simd::swizzle_or_zero(pat, mask);
    simd::store_unaligned::<u8, 16>(dst, tiled);
    let period: usize = OVERLAP_PERIODS[offset] as usize;
    if len <= period {
        return;
    }
    if period == 16 {
        dst = dst + 16;
        while dst < end {
            simd::store_unaligned::<u8, 16>(dst, tiled);
            dst = dst + 16;
        }
        return;
    }
    let mut cur = dst + period;
    simd::store_unaligned::<u8, 16>(cur, tiled);
    cur = cur + period;
    while cur < end {
        simd::store_unaligned::<u8, 16>(cur, tiled);
        cur = cur + period;
    }
}

@noinline
unsafe const fn copy_match_wild_long8(mut dst: *mut u8, mut src: *const u8, end: *mut u8) {
    while dst < end {
        ptr::write_unaligned::<u64>(dst, ptr::read_unaligned::<u64>(src));
        dst = dst + 8;
        src = src + 8;
    }
}

/// Wild-copy an LZ77 match of `len` bytes from `dst - offset` into `dst` with SIMD overlap handling.
///
/// Safety: `offset >= 1`, `dst - offset` is readable, and `dst` has at least `len + 16` writable
/// bytes (slack past `dst + len` may be overwritten).
@always_inline
pub unsafe const fn copy_match_wild(dst: *mut u8, offset: usize, len: usize) {
    if likely(offset >= 16) {
        let src = dst - offset;
        let v0 = simd::load_unaligned::<u8, 16>(src);
        simd::store_unaligned::<u8, 16>(dst, v0);
        if likely(len <= 16) {
            return;
        }
        let v1 = simd::load_unaligned::<u8, 16>(src + 16);
        simd::store_unaligned::<u8, 16>(dst + 16, v1);
        if likely(len <= 32) {
            return;
        }
        copy_match_wild_long(dst + 32, src + 32, dst + len);
        return;
    }
    if offset >= 8 {
        let src = dst - offset;
        ptr::write_unaligned::<u64>(dst, ptr::read_unaligned::<u64>(src));
        ptr::write_unaligned::<u64>(dst + 8, ptr::read_unaligned::<u64>(src + 8));
        if likely(len <= 16) {
            return;
        }
        copy_match_wild_long8(dst + 16, src + 16, dst + len);
        return;
    }
    copy_match_overlap_wild(dst, offset, len);
}

/// Wild-copy an LZ77 match of `len` bytes with unconditional 32-byte SIMD stores for `offset >= 16`.
///
/// Storing the first 16 bytes before loading `src + 16` keeps `16 <= offset < 32` semantically
/// exact inline without a `len <= 16` branch or out-of-line call, while `offset >= 32` runs at
/// full SIMD speed. Requires `>= len + 32` writable tail slack past `dst`.
/// Safety: `offset >= 1`, `dst - offset` is readable, and `dst` has at least `len + 32` writable bytes.
@always_inline
pub unsafe const fn copy_match_wild_32(dst: *mut u8, offset: usize, len: usize) {
    if likely(offset >= 16) {
        let src = dst - offset;
        let v0 = simd::load_unaligned::<u8, 16>(src);
        simd::store_unaligned::<u8, 16>(dst, v0);
        let v1 = simd::load_unaligned::<u8, 16>(src + 16);
        simd::store_unaligned::<u8, 16>(dst + 16, v1);
        if unlikely(len > 32) {
            copy_match_wild_long(dst + 32, src + 32, dst + len);
        }
        return;
    }
    if offset >= 8 {
        let src = dst - offset;
        ptr::write_unaligned::<u64>(dst, ptr::read_unaligned::<u64>(src));
        ptr::write_unaligned::<u64>(dst + 8, ptr::read_unaligned::<u64>(src + 8));
        if unlikely(len > 16) {
            copy_match_wild_long8(dst + 16, src + 16, dst + len);
        }
        return;
    }
    copy_match_overlap_wild(dst, offset, len);
}

/// Exact bounds-safe LZ77 match copy writing strictly `dst[0..len]` with no tail overwrite.
///
/// Safety: `offset >= 1`, `(dst - offset)[0..offset]` is readable, and `dst[0..len]` is writable.
@always_inline
pub unsafe const fn copy_match_exact(mut dst: *mut u8, offset: usize, len: usize) {
    let mut src = dst - offset;
    let mut rem = len;
    if offset >= 8 {
        while rem >= 8 {
            ptr::write_unaligned::<u64>(dst, ptr::read_unaligned::<u64>(src));
            dst = dst + 8;
            src = src + 8;
            rem = rem.wrapping_sub(8);
        }
    }
    while rem != 0 {
        *dst = *src;
        dst = dst + 1;
        src = src + 1;
        rem = rem.wrapping_sub(1);
    }
}
