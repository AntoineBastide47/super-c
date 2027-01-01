// Keiser-Lemire SIMD UTF-8 validator over 16/64-byte chunks with ASCII fast path.
// Rejects overlong encodings, UTF-16 surrogates (U+D800..U+DFFF), codepoints > U+10FFFF,
// unexpected continuation bytes, and truncated multibyte sequences.
import std::mem::ptr;
import std::simd as simd;

@arch(aarch64)
import std::simd::aarch64 as a64;

const UTF8_BYTE1_HI: [u8; 16] = [
    0x02u8,
    0x02u8,
    0x02u8,
    0x02u8,
    0x02u8,
    0x02u8,
    0x02u8,
    0x02u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x21u8,
    0x01u8,
    0x15u8,
    0x49u8,
];

const UTF8_BYTE1_LO: [u8; 16] = [
    0xE7u8,
    0xA3u8,
    0x83u8,
    0x83u8,
    0x8Bu8,
    0xCBu8,
    0xCBu8,
    0xCBu8,
    0xCBu8,
    0xCBu8,
    0xCBu8,
    0xCBu8,
    0xCBu8,
    0xDBu8,
    0xCBu8,
    0xCBu8,
];

const UTF8_BYTE2_HI: [u8; 16] = [
    0x01u8,
    0x01u8,
    0x01u8,
    0x01u8,
    0x01u8,
    0x01u8,
    0x01u8,
    0x01u8,
    0xE6u8,
    0xAEu8,
    0xB2u8,
    0xB2u8,
    0x01u8,
    0x01u8,
    0x01u8,
    0x01u8,
];

const INCOMPLETE_THRESH: [u8; 16] = [
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xFFu8,
    0xEFu8,
    0xDFu8,
    0xBFu8,
];

@arch(aarch64)
@always_inline
fn chunk16_is_ascii_rt(v: u8x16) bool
    panics if false
{
    return a64::max_u8(v) < 0x80u8;
}

@arch(x86_64)
@always_inline
fn chunk16_is_ascii_rt(v: u8x16) bool
    panics if false
{
    return (v & Simd::<u8, 16>::splat(0x80u8)).equal(Simd::<u8, 16>::splat(0u8)).all();
}

@arch(wasm32)
@always_inline
fn chunk16_is_ascii_rt(v: u8x16) bool
    panics if false
{
    return (v & Simd::<u8, 16>::splat(0x80u8)).equal(Simd::<u8, 16>::splat(0u8)).all();
}

/// Streaming SIMD UTF-8 validation state across contiguous 16-byte or 64-byte blocks.
@derive(Copy)
pub struct Utf8Checker {
    prev_input: u8x16,
    prev_incomplete: u8x16,
    error: u8x16,
    has_non_ascii_tail: bool,
}

extend Utf8Checker {
    /// Construct a fresh UTF-8 checker with zero error state.
    @always_inline
    pub const fn new() Utf8Checker {
        let z = Simd::<u8, 16>::splat(0u8);
        return Utf8Checker { prev_input: z, prev_incomplete: z, error: z, has_non_ascii_tail: false };
    }

    /// Validate a single 16-byte chunk `v`, taking an ASCII fast path when all high bits are 0.
    @always_inline
    pub const fn check_chunk16(self: &mut Self, v: u8x16) {
        if (v & Simd::<u8, 16>::splat(0x80u8)).equal(Simd::<u8, 16>::splat(0u8)).all() {
            if unlikely(self.has_non_ascii_tail) {
                self.error = self.error | self.prev_incomplete;
                self.prev_incomplete = Simd::<u8, 16>::splat(0u8);
                self.prev_input = Simd::<u8, 16>::splat(0u8);
                self.has_non_ascii_tail = false;
            }
            return;
        }
        self.check_utf8_chunk16(v);
        self.has_non_ascii_tail = true;
    }

    /// Validate a 64-byte block `(v0, v1, v2, v3)` with a zero-spill ASCII fast path;
    /// non-ASCII blocks dispatch to a cold `@noinline` helper so caller SIMD registers stay unspilled.
    @always_inline
    pub const fn check_chunk64(self: &mut Self, v0: u8x16, v1: u8x16, v2: u8x16, v3: u8x16) {
        let combined = v0 | v1 | (v2 | v3);
        if likely((combined & Simd::<u8, 16>::splat(0x80u8)).equal(Simd::<u8, 16>::splat(0u8)).all()) {
            if unlikely(self.has_non_ascii_tail) {
                self.error = self.error | self.prev_incomplete;
                self.prev_incomplete = Simd::<u8, 16>::splat(0u8);
                self.prev_input = Simd::<u8, 16>::splat(0u8);
                self.has_non_ascii_tail = false;
            }
            return;
        }
        self.check_chunk64_slow(v0, v1, v2, v3);
    }

    @noinline
    const fn check_chunk64_slow(self: &mut Self, v0: u8x16, v1: u8x16, v2: u8x16, v3: u8x16) {
        self.check_chunk16(v0);
        self.check_chunk16(v1);
        self.check_chunk16(v2);
        self.check_chunk16(v3);
    }

    @always_inline
    fn check_chunk16_rt(self: &mut Self, v: u8x16) {
        if chunk16_is_ascii_rt(v) {
            if unlikely(self.has_non_ascii_tail) {
                self.error = self.error | self.prev_incomplete;
                self.prev_incomplete = Simd::<u8, 16>::splat(0u8);
                self.prev_input = Simd::<u8, 16>::splat(0u8);
                self.has_non_ascii_tail = false;
            }
            return;
        }
        self.check_utf8_chunk16(v);
        self.has_non_ascii_tail = true;
    }

    @noinline
    fn check_chunk64_slow_rt(self: &mut Self, v0: u8x16, v1: u8x16, v2: u8x16, v3: u8x16) {
        self.check_chunk16_rt(v0);
        self.check_chunk16_rt(v1);
        self.check_chunk16_rt(v2);
        self.check_chunk16_rt(v3);
    }

    @always_inline
    const fn check_utf8_chunk16(self: &mut Self, v: u8x16) {
        let prev1 = simd::slide::<15>(self.prev_input, v);
        let prev2 = simd::slide::<14>(self.prev_input, v);
        let prev3 = simd::slide::<13>(self.prev_input, v);

        let t1_hi = Simd::<u8, 16>::from_array(UTF8_BYTE1_HI);
        let t1_lo = Simd::<u8, 16>::from_array(UTF8_BYTE1_LO);
        let t2_hi = Simd::<u8, 16>::from_array(UTF8_BYTE2_HI);

        let b1h = simd::swizzle_or_zero(t1_hi, prev1 >> 4u8);
        let b1l = simd::swizzle_or_zero(t1_lo, prev1 & 0x0Fu8);
        let b2h = simd::swizzle_or_zero(t2_hi, v >> 4u8);
        let special = b1h & b1l & b2h;

        let sc2 = prev2.saturating_sub(Simd::<u8, 16>::splat(0xDFu8));
        let sc3 = prev3.saturating_sub(Simd::<u8, 16>::splat(0xEFu8));
        let is_3_4 = (sc2 | sc3).not_equal(Simd::<u8, 16>::splat(0u8)).choose(
            Simd::<u8, 16>::splat(0x80u8),
            Simd::<u8, 16>::splat(0u8),
        );

        self.error = self.error | special ^ is_3_4;
        self.prev_incomplete = v.saturating_sub(Simd::<u8, 16>::from_array(INCOMPLETE_THRESH));
        self.prev_input = v;
    }

    /// Finalize validation after all bytes have been fed; returns `true` iff input is valid UTF-8.
    @always_inline
    pub const fn finish(self: &Self) bool {
        let total = self.error | self.prev_incomplete;
        return total.equal(Simd::<u8, 16>::splat(0u8)).all();
    }
}

@arch(aarch64)
@noinline
unsafe fn is_all_ascii_fast(p: *const u8, n: usize) bool {
    let mut acc0 = Simd::<u8, 16>::splat(0u8);
    let mut acc1 = Simd::<u8, 16>::splat(0u8);
    let mut i: usize = 0;
    while i.wrapping_add(64) <= n {
        let v0 = load_unaligned::<u8, 16>(p + i);
        let v1 = load_unaligned::<u8, 16>(p + i.wrapping_add(16));
        let v2 = load_unaligned::<u8, 16>(p + i.wrapping_add(32));
        let v3 = load_unaligned::<u8, 16>(p + i.wrapping_add(48));
        acc0 = acc0 | (v0 | v1);
        acc1 = acc1 | (v2 | v3);
        i = i.wrapping_add(64);
    }
    let mut acc = acc0 | acc1;
    while i.wrapping_add(16) <= n {
        acc = acc | load_unaligned::<u8, 16>(p + i);
        i = i.wrapping_add(16);
    }
    let mut tail: u8 = 0u8;
    while i < n {
        tail = tail | *(p + i);
        i = i.wrapping_add(1);
    }
    return a64::max_u8(acc) < 0x80u8 && tail < 0x80u8;
}

@arch(x86_64)
@noinline
unsafe fn is_all_ascii_fast(p: *const u8, n: usize) bool {
    let mut acc: u64 = 0u64;
    let mut i: usize = 0;
    while i.wrapping_add(32) <= n {
        let w0 = ptr::read_unaligned::<u64>(p + i);
        let w1 = ptr::read_unaligned::<u64>(p + i.wrapping_add(8));
        let w2 = ptr::read_unaligned::<u64>(p + i.wrapping_add(16));
        let w3 = ptr::read_unaligned::<u64>(p + i.wrapping_add(24));
        acc = acc | (w0 | w1 | (w2 | w3));
        i = i.wrapping_add(32);
    }
    while i.wrapping_add(8) <= n {
        acc = acc | ptr::read_unaligned::<u64>(p + i);
        i = i.wrapping_add(8);
    }
    let mut tail: u8 = 0u8;
    while i < n {
        tail = tail | *(p + i);
        i = i.wrapping_add(1);
    }
    return (acc & 0x8080_8080_8080_8080u64) == 0u64 && tail < 0x80u8;
}

@arch(wasm32)
@noinline
unsafe fn is_all_ascii_fast(p: *const u8, n: usize) bool {
    let mut acc: u64 = 0u64;
    let mut i: usize = 0;
    while i.wrapping_add(8) <= n {
        acc = acc | ptr::read_unaligned::<u64>(p + i);
        i = i.wrapping_add(8);
    }
    let mut tail: u8 = 0u8;
    while i < n {
        tail = tail | *(p + i);
        i = i.wrapping_add(1);
    }
    return (acc & 0x8080_8080_8080_8080u64) == 0u64 && tail < 0x80u8;
}

@noinline
fn validate_utf8_slow(p: *const u8, n: usize) bool {
    let mut chk = Utf8Checker::new();
    let mut i: usize = 0;
    while i + 64 <= n {
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);
        let combined = v0 | v1 | (v2 | v3);
        if likely(chunk16_is_ascii_rt(combined)) {
            if unlikely(chk.has_non_ascii_tail) {
                chk.error = chk.error | chk.prev_incomplete;
                chk.prev_incomplete = Simd::<u8, 16>::splat(0u8);
                chk.prev_input = Simd::<u8, 16>::splat(0u8);
                chk.has_non_ascii_tail = false;
            }
        } else {
            chk.check_chunk64_slow_rt(v0, v1, v2, v3);
        }
        i += 64;
    }
    while i + 16 <= n {
        let v = unsafe load_unaligned::<u8, 16>(p + i);
        chk.check_chunk16_rt(v);
        i += 16;
    }
    if i < n {
        let mut tail: [u8; 16] = [0u8; 16];
        let rem = n - i;
        for k in 0..rem {
            tail[k] = unsafe *(p + i + k);
        }
        chk.check_chunk16_rt(Simd::<u8, 16>::from_array(tail));
    }
    return chk.finish();
}

/// Validate a raw byte slice as RFC 3629 UTF-8 using a zero-spill ASCII fast path + 64-byte SIMD
/// Keiser-Lemire fallback.
pub fn validate_utf8(data: []u8) bool {
    let n = data.len();
    let p = data.ptr;
    if likely(unsafe is_all_ascii_fast(p, n)) {
        return true;
    }
    return validate_utf8_slow(p, n);
}

/// Validate a raw byte slice as RFC 3629 UTF-8 directly via the 64-byte SIMD Keiser-Lemire loop
/// (skipping the initial full-buffer ASCII pre-scan when the caller already observed a non-ASCII byte).
pub fn validate_utf8_non_ascii(data: []u8) bool {
    return validate_utf8_slow(data.ptr, data.len());
}
