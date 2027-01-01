// Single-pass compact zero-copy 64-bit word Tape DOM (`TapeParser`, `TapeRef`, `TapeArray`,
// `TapeObject`, `TapeObjectCursor`).
// - Single-pass L1-resident parser directly over 64-byte-padded input (no Stage 1 offset buffer).
// - Zero-spill register-resident hot loop: `pos`, `tlen`, `tp`, and `tcap` stay in GPRs with
//   zero address-taken `&mut` slots and a reusable container stack on `TapeParser`.
// - Tag-bit word stride: bit 0 = 2-word scalar (`TAG_INT64`/`TAG_UINT64`/`TAG_DOUBLE`),
//   bit 1 = container open (`TAG_ARR_OPEN`/`TAG_OBJ_OPEN`), enabling branchless scalar stepping.
// - Zero-copy raw strings (`TAG_RAW_STR` packs 24-bit len + 32-bit offset into source bytes; 0 bytes
//   copied and 0 bytes allocated in `strings` for unescaped strings).
// - Inline 56-bit signed integers (`TAG_INLINE_INT` stores integers in [-2^55, 2^55-1] in a single
//   8-byte word instead of 16 bytes).
// - Embedded container element count + jump offset in `TAG_ARR_OPEN`/`TAG_OBJ_OPEN` for O(1) `.len()`
//   and O(1) subtree skip.
// - Zero-allocation `TapeObjectCursor` (`try_match_key`) and `TapeObject::get_fast` key dispatch.
import std::collections::small_map as smap;
import std::json::num as jnum;
import std::json::pad as pad;
import std::json::stage1 as s1;
import std::json::utf8 as utf8;
import std::mem::ptr;

/// Maximum nesting depth accepted by [`TapeParser`].
pub const TAPE_MAX_DEPTH: usize = 1024;

// Tape word high-byte tags with embedded stride/container flags:
// - Bit 0 (`TAG_FLAG_WIDE`):      1 => 2-word scalar (`TAG_INT64`, `TAG_UINT64`, `TAG_DOUBLE`)
// - Bit 1 (`TAG_FLAG_CONTAINER`): 1 => container open with close jump (`TAG_ARR_OPEN`, `TAG_OBJ_OPEN`)
// - Bits 0..1 == 0:               1-word scalar/string/structural marker
const TAG_FLAG_WIDE: u8 = 0x01u8;
const TAG_FLAG_CONTAINER: u8 = 0x02u8;

const TAG_NULL: u8 = 0x00u8;
const TAG_INT64: u8 = 0x01u8; // 2 words: next word is i64 bits (TAG_FLAG_WIDE)
const TAG_ARR_OPEN: u8 = 0x02u8; // [tag:8 | count24:24 | close_idx:32] (TAG_FLAG_CONTAINER)
const TAG_TRUE: u8 = 0x04u8;
const TAG_UINT64: u8 = 0x05u8; // 2 words: next word is u64 bits (TAG_FLAG_WIDE)
const TAG_OBJ_OPEN: u8 = 0x06u8; // [tag:8 | count24:24 | close_idx:32] (TAG_FLAG_CONTAINER)
const TAG_FALSE: u8 = 0x08u8;
const TAG_DOUBLE: u8 = 0x09u8; // 2 words: next word is f64 bits (TAG_FLAG_WIDE)
const TAG_INLINE_INT: u8 = 0x0Cu8; // 1 word: [tag:8 | signed56:56]
const TAG_RAW_STR: u8 = 0x10u8; // 1 word: [tag:8 | len:24 | src_off:32] (zero-copy into src_ptr)
const TAG_STRING: u8 = 0x14u8; // 1 word: [tag:8 | strings_off:56] (unescaped copy in self.strings)
const TAG_ROOT: u8 = 0x18u8;
const TAG_ARR_CLOSE: u8 = 0x1Cu8;
const TAG_OBJ_CLOSE: u8 = 0x20u8;

const PAYLOAD_MASK: u64 = 0x00FF_FFFF_FFFF_FFFFu64;
const LOW32_MASK: u64 = 0x0000_0000_FFFF_FFFFu64;
const COUNT_SAT: u64 = 0x00FF_FFFFu64;
const INLINE_INT_MAX_POS: u64 = 0x007F_FFFF_FFFF_FFFFu64; // 2^55 - 1
const INLINE_INT_MAX_NEG: u64 = 0x0080_0000_0000_0000u64; // 2^55

// Stack frame packing: [count:31 | is_obj:1 | open_idx:32]
@always_inline
const fn pack_frame(open_idx: usize, is_obj: bool, count: u32) u64
    ensures |r| open_idx <= 0xFFFF_FFFFusize && count <= 0x7FFF_FFFFu32 ==> (r & LOW32_MASK) == open_idx as u64 && (r >> 32u64 & 1u64) != 0u64 == is_obj && r >> 33u64 == count as u64
{
    let ob: u64 = if is_obj {
        1u64 << 32u64
    } else {
        0u64
    };
    return count as u64 << 33u64 | ob | open_idx as u64 & LOW32_MASK;
}

@always_inline
const fn frame_open(f: u64) usize
    ensures |r| r <= 0xFFFF_FFFFusize
{
    return (f & LOW32_MASK) as usize;
}

@always_inline
const fn frame_is_obj(f: u64) bool {
    return (f & 1u64 << 32u64) != 0u64;
}

@always_inline
const fn frame_count(f: u64) u32
    ensures |r| r <= 0x7FFF_FFFFu32
{
    return (f >> 33u64) as u32;
}

@always_inline
const fn frame_inc_count(f: u64) u64 {
    return f.wrapping_add(1u64 << 33u64);
}

@always_inline
const fn make_word(tag: u8, payload: u64) u64
    ensures |r| r >> 56u64 == tag as u64 && (r & PAYLOAD_MASK) == (payload & PAYLOAD_MASK)
{
    return tag as u64 << 56u64 | payload & PAYLOAD_MASK;
}

@always_inline
const fn make_container_open(tag: u8, close_idx: usize, elem_count: u32) u64
    ensures |r| r >> 56u64 == tag as u64
{
    let c64 = if elem_count as u64 < COUNT_SAT {
        elem_count as u64
    } else {
        COUNT_SAT
    };
    return tag as u64 << 56u64 | c64 << 32u64 | close_idx as u64 & LOW32_MASK;
}

@always_inline
const fn container_close_idx(w: u64) usize
    ensures |r| r <= 0xFFFF_FFFFusize
{
    return (w & LOW32_MASK) as usize;
}

@always_inline
const fn container_count_hint(w: u64) u64
    ensures |r| r <= COUNT_SAT
{
    return w >> 32u64 & COUNT_SAT;
}

@always_inline
const fn word_tag(w: u64) u8 {
    return (w >> 56u64) as u8;
}

@always_inline
const fn word_payload(w: u64) u64
    ensures |r| r <= PAYLOAD_MASK
{
    return w & PAYLOAD_MASK;
}

@always_inline
const fn decode_inline_int(w: u64) i64 {
    return (w << 8u64) as i64 >> 8i64;
}

lemma inline_int_roundtrip(v: i64)
    requires v >= -36028797018963968i64 && v <= 36028797018963967i64
    ensures decode_inline_int(make_word(TAG_INLINE_INT, v as u64)) == v
{}

spec fn tag_is_wide_spec(tag: u8) bool {
    return tag == TAG_INT64 || tag == TAG_UINT64 || tag == TAG_DOUBLE;
}

@prove_exhaustive
const fn tag_is_wide_exhaustive(tag: u8) bool
    requires tag == TAG_NULL || tag == TAG_INT64 || tag == TAG_ARR_OPEN || tag == TAG_TRUE || tag == TAG_UINT64 || tag == TAG_OBJ_OPEN || tag == TAG_FALSE || tag == TAG_DOUBLE || tag == TAG_INLINE_INT || tag == TAG_RAW_STR || tag == TAG_STRING || tag == TAG_ROOT || tag == TAG_ARR_CLOSE || tag == TAG_OBJ_CLOSE
    ensures |r| r == tag_is_wide_spec(tag)
{
    return (tag & TAG_FLAG_WIDE) != 0u8;
}

// Canonical spec and `@refines` proof for SWAR quote-is-first-special detection:
// proves `(mq & -(mq | m_other)) != 0` equals `(mq & ((mq | m_other) & -(mq | m_other))) != 0`.
spec fn swar_quote_is_first_spec(mq: u64, m_other: u64) bool {
    let m_all = mq | m_other;
    let lowest = m_all & 0u64.wrapping_sub(m_all);
    return (mq & lowest) != 0u64;
}

@refines(swar_quote_is_first_spec)
@always_inline
const fn swar_quote_is_first(mq: u64, m_other: u64) bool {
    let m_all = mq | m_other;
    return (mq & 0u64.wrapping_sub(m_all)) != 0u64;
}

// Canonical spec and `@refines` proof for branchless decimal dot-byte removal from a shifted 8-byte word.
spec fn remove_dot_byte_spec(d8: u64, dot_byte: u8) u64
    requires dot_byte < 7u8
{
    let dot_bit = dot_byte as u64 << 3u64;
    let lo_mask = (1u64 << dot_bit).wrapping_sub(1u64);
    let hi_mask = ~(1u64 << dot_bit + 8u64).wrapping_sub(1u64);
    return (d8 & lo_mask) << 8u64 | d8 & hi_mask;
}

@refines(remove_dot_byte_spec)
@always_inline
pub(package) const fn remove_dot_byte(d8: u64, dot_byte: u8) u64
    requires dot_byte < 7u8
{
    let dot_bit = (dot_byte as u64 & 7u64) << 3u64;
    let lo_mask = (1u64 << dot_bit).wrapping_sub(1u64);
    let hi_mask = ~lo_mask << 8u64;
    return (d8 & lo_mask) << 8u64 | d8 & hi_mask;
}

const TAPE_FLAT_INT: u8 = 0u8;
const TAPE_FLAT_FLOAT: u8 = 1u8;
const TAPE_FLAT_BOOL: u8 = 2u8;
const TAPE_FLAT_NULL: u8 = 3u8;

@derive(Copy)
struct TapeFlatFieldMask {
    w0: u64,
    mask0: u64,
    w1: u64,
    mask1: u64,
    raw_len: u8,
    key_len: u8,
    kind: u8,
    _pad: u8,
}

@always_inline
const fn tape_byte_mask_u64(len: usize) u64 {
    if len >= 8usize {
        return 0xFFFF_FFFF_FFFF_FFFFu64;
    }
    return (1u64 << (len << 3) as u64).wrapping_sub(1u64);
}

// Overflow-free capacity calculation for initial tape sizing (`n / 4 + 64`).
@always_inline
const fn calc_tape_need(n: usize) usize
    requires n <= usize::MAX - 256
    ensures |r| r >= 64 && r == n / 4 + 64
{
    return n / 4 + 64;
}

// Overflow-free geometric tape growth calculation.
@always_inline
const fn calc_tape_grow(cur: usize, min_cap: usize) usize
    requires min_cap <= usize::MAX - 256
    ensures |r| r >= min_cap + 256 && r >= cur
{
    let target = min_cap + 256;
    let doubled = if cur <= usize::MAX / 2 {
        cur * 2
    } else {
        cur
    };
    let mut best = if doubled >= target {
        doubled
    } else {
        target
    };
    if best < cur {
        best = cur;
    }
    return best;
}

// Compact per-depth key predictor entry for `"key":` or `"key": ` (<= 16 raw bytes).
@derive(Copy)
struct TapeKeyPredEntry {
    w0: u64,
    mask0: u64,
    w1: u64,
    mask1: u64,
    raw_len: u8,
    key_len: u8,
    _pad: [u8; 6],
}

// Fast inline whitespace skip over a 64-byte zero-padded buffer.
// On compact JSON (next byte > ' '), executes a single byte load + branch with zero calls.
@always_inline
unsafe const fn skip_ws_inline(p: *const u8, pos: usize, n: usize) usize {
    if unlikely(*(p + pos) <= b' ') {
        return s1::skip_ws_fast(p, pos, n);
    }
    return pos;
}

// Unaligned raw-byte equality helper for fast object key matching without `memcmp` call overhead.
// Reads strictly within `[0..len)` so neither pointer requires padding; uses `len - i >= 8`
// (overflow-free even near `usize::MAX`) with formal termination proof.
@always_inline
unsafe const fn bytes_eq_fast(a: *const u8, b: *const u8, len: usize) bool {
    if likely(len <= 8) {
        if len == 0 {
            return true;
        }
        if len == 1 {
            return *a == *b;
        }
        if len == 2 {
            return ptr::read_unaligned::<u16>(a) == ptr::read_unaligned::<u16>(b);
        }
        if len == 3 {
            return ptr::read_unaligned::<u16>(a) == ptr::read_unaligned::<u16>(b) && *(a + 2) == *(b + 2);
        }
        if len == 4 {
            return ptr::read_unaligned::<u32>(a) == ptr::read_unaligned::<u32>(b);
        }
        if len < 8 {
            let tail = len.wrapping_sub(4);
            return ptr::read_unaligned::<u32>(a) == ptr::read_unaligned::<u32>(b) && ptr::read_unaligned::<u32>(
                a + tail,
            ) == ptr::read_unaligned::<u32>(b + tail);
        }
        return ptr::read_unaligned::<u64>(a) == ptr::read_unaligned::<u64>(b);
    }
    let mut i: usize = 0;
    while len - i >= 8
        invariant i <= len
        decreases len - i
    {
        if ptr::read_unaligned::<u64>(a + i) != ptr::read_unaligned::<u64>(b + i) {
            return false;
        }
        i = i + 8;
    }
    let tail = len - 8;
    return ptr::read_unaligned::<u64>(a + tail) == ptr::read_unaligned::<u64>(b + tail);
}

// Return value for cold parse helpers so hot `pos` and `tlen` never become address-taken stack slots.
@derive(Copy)
struct ParsePos {
    pos: usize,
    tlen: usize,
}

// Fast inline scalar return value carrying the already-loaded next byte (`next_b`) so the caller
// checks `,` / `}` / `]` without a redundant L1 load stall.
@derive(Copy)
struct ScalarStep {
    pos: usize,
    tlen: usize,
    next_b: u8,
}

/// JSON value kind reported by [`TapeRef::kind`] and [`Value::kind`].
@derive(Copy, Eq, Format)
pub enum JsonKind {
    Null,
    Bool,
    Int64,
    Uint64,
    Double,
    String,
    Array,
    Object,
}

/// Detailed JSON parsing error with category and 0-based byte offset.
@derive(Copy, Eq, Format)
pub enum JsonErrorKind {
    Empty,
    UnexpectedEof,
    InvalidSyntax,
    UnexpectedToken,
    InvalidNumber,
    InvalidEscape,
    UnclosedString,
    UnescapedControlChar,
    InvalidUtf8,
    TrailingData,
    DepthLimit,
    TypeMismatch,
    MissingField,
    UnknownVariant,
    IntegerOverflow,
}

/// Structured JSON parse error carrying [`JsonErrorKind`] and 0-based byte `offset`.
@derive(Copy, Eq, Format)
pub struct JsonError {
    pub kind: JsonErrorKind,
    pub offset: usize,
}

extend JsonError {
    @always_inline
    pub const fn new(kind: JsonErrorKind, offset: usize) JsonError {
        return JsonError { kind: kind, offset: offset };
    }
}

/// Reusable compact flat-tape JSON parser (zero allocations after warmup; zero string
/// copies for unescaped strings; 8-byte inline integers for 56-bit signed values).
/// Uses a single-pass SWAR + constant-advance flat-object parser over a 64-byte padded buffer,
/// eliminating Stage 1 offset buffers to minimize Peak RSS while keeping O(1) reuse.
pub struct TapeParser {
    pad_buf: pad::PaddedBuf,
    tape: Vector<u64>,
    tape_used: usize,
    strings: Vector<u8>,
    stack: Vector<u64>,
    /// Cached raw pointers valid for the active borrow `'a` of the parsed tape.
    src_ptr: *const u8,
    tape_ptr: *const u64,
    str_ptr: *const u8,
}

extend TapeParser {
    /// Construct a new reusable [`TapeParser`].
    pub fn new() TapeParser {
        return TapeParser {
            pad_buf: pad::PaddedBuf::new(),
            tape: Vector::<u64>::new(),
            tape_used: 0,
            strings: Vector::<u8>::new(),
            stack: Vector::<u64>::new(),
            src_ptr: null,
            tape_ptr: null,
            str_ptr: null,
        };
    }

    /// Construct a [`TapeParser`] pre-sized for documents up to `approx_bytes`.
    /// Note: `pad_buf` and `strings` allocate lazily only if `parse`/`parse_bytes` or escaped strings
    /// are used, keeping `parse_padded` working memory minimal.
    pub fn with_capacity(approx_bytes: usize) TapeParser {
        let mut tape = Vector::<u64>::new();
        let init_cap = if approx_bytes <= usize::MAX - 256 {
            calc_tape_need(approx_bytes)
        } else {
            approx_bytes / 4 + 64
        };
        tape.resize_default(init_cap);
        let mut stack = Vector::<u64>::new();
        stack.resize_default(TAPE_MAX_DEPTH);
        return TapeParser {
            pad_buf: pad::PaddedBuf::new(),
            tape: tape,
            tape_used: 0,
            strings: Vector::<u8>::new(),
            stack: stack,
            src_ptr: null,
            tape_ptr: null,
            str_ptr: null,
        };
    }

    /// Parse UTF-8 `src` into the internal flat tape and return a borrowed [`TapeRef`] to the root.
    pub fn parse<'a>(self: &'a mut Self, src: str) Result<TapeRef<'a>, JsonError> {
        self.pad_buf.set_str(src);
        let p = self.pad_buf.as_ptr();
        let n = self.pad_buf.len();
        return self.parse_padded_raw(p, n, false);
    }

    /// Parse raw bytes `data` (running SIMD UTF-8 validation) into the flat tape.
    pub fn parse_bytes<'a>(self: &'a mut Self, data: []u8) Result<TapeRef<'a>, JsonError> {
        self.pad_buf.set_bytes(data);
        let p = self.pad_buf.as_ptr();
        let n = self.pad_buf.len();
        return self.parse_padded_raw(p, n, true);
    }

    /// Parse an already-padded [`pad::PaddedSlice`] directly with zero input copy.
    pub fn parse_padded<'a>(self: &'a mut Self, input: pad::PaddedSlice<'a>, validate_utf8: bool) Result<
        TapeRef<'a>,
        JsonError
    > {
        return self.parse_padded_raw(input.ptr, input.len, validate_utf8);
    }

    /// Access the most recent tape token/word count (useful for diagnostics/benchmarks).
    @always_inline
    pub const fn last_token_count(self: &Self) usize {
        return self.tape_used;
    }

    /// Access the number of 64-bit words in the compiled tape.
    @always_inline
    pub const fn tape_len(self: &Self) usize {
        return self.tape_used;
    }

    @noinline
    fn grow_tape(self: &mut Self, min_cap: usize) *mut u64 {
        let new_cap = if likely(min_cap <= usize::MAX - 256) {
            calc_tape_grow(self.tape.len(), min_cap)
        } else {
            min_cap
        };
        self.tape.resize_default(new_cap);
        return self.tape.as_mut_ptr();
    }

    // Cold path: classify a string failure (unclosed, control char, or invalid escape) or find the
    // exact closing quote when an escaped string exceeded the current `self.strings` capacity.
    @noinline
    fn parse_string_unescape_retry(
        self: &mut Self,
        p: *const u8,
        start: usize,
        first_hit: usize,
        n: usize,
        check_utf8: bool,
        tp: *mut u64,
        tlen: usize,
    ) Result<ParsePos, JsonError> {
        let mut scan = first_hit;
        let mut close_pos = n;
        while scan < n {
            let b = unsafe *(p + scan);
            if b == b'"' {
                close_pos = scan;
                break;
            }
            if b == b'\\' {
                if scan.wrapping_add(1) >= n {
                    return Err(JsonError::new(JsonErrorKind::UnclosedString, start));
                }
                scan = scan.wrapping_add(2);
                continue;
            }
            if b < 0x20u8 {
                return Err(JsonError::new(JsonErrorKind::UnescapedControlChar, scan));
            }
            scan = s1::find_string_special_padded(p, scan, n);
        }
        if close_pos >= n {
            return Err(JsonError::new(JsonErrorKind::UnclosedString, start));
        }

        let body = start.wrapping_add(1);
        if check_utf8 && unlikely(
            !utf8::validate_utf8(unsafe Slice::<u8> { ptr: p + body, len: close_pos.wrapping_sub(body) }),
        ) {
            return Err(JsonError::new(JsonErrorKind::InvalidUtf8, body));
        }
        let str_off = self.strings.len();
        let need = close_pos.wrapping_sub(body).wrapping_add(16);
        self.strings.reserve(need);
        let dst = unsafe (self.strings.as_mut_ptr() + str_off);
        let res = unsafe s1::unescape_into_raw_at(p, body, first_hit, close_pos.wrapping_add(1), dst + 4);
        let (cpos, slen) = switch res {
            Some(pair) => pair,
            None => {
                return Err(JsonError::new(JsonErrorKind::InvalidEscape, start));
            },
        };
        unsafe {
            ptr::write_unaligned::<u32>(dst, slen as u32);
            self.strings.set_len(str_off.wrapping_add(4).wrapping_add(slen));
            *(tp + tlen) = make_word(TAG_STRING, str_off as u64);
        }
        return Ok(ParsePos { pos: cpos.wrapping_add(1), tlen: tlen.wrapping_add(1) });
    }

    // Cold path for escaped strings, >16MB strings, non-ASCII strings, or control-char/unclosed
    // errors when the first special byte at `hit` is already known.
    // On the first non-ASCII byte when `*need_utf8` is true, validates the entire input once via
    // SIMD `utf8::validate_utf8` and clears `*need_utf8` so subsequent strings skip per-string checks.
    @noinline
    fn parse_string_special_slow(
        self: &mut Self,
        p: *const u8,
        start: usize,
        hit0: usize,
        n: usize,
        need_utf8: &mut bool,
        tp: *mut u64,
        tlen: usize,
    ) Result<ParsePos, JsonError> {
        let body = start.wrapping_add(1);
        let mut hit = hit0;
        if unlikely(hit >= n) {
            return Err(JsonError::new(JsonErrorKind::UnclosedString, start));
        }
        let mut hb = unsafe *(p + hit);
        if hb >= 0x80u8 {
            if *need_utf8 {
                if unlikely(!utf8::validate_utf8_non_ascii(unsafe Slice::<u8> { ptr: p, len: n })) {
                    return Err(JsonError::new(JsonErrorKind::InvalidUtf8, 0));
                }
                *need_utf8 = false;
            }
            hit = s1::find_string_special_padded(p, hit.wrapping_add(1), n);
            if unlikely(hit >= n) {
                return Err(JsonError::new(JsonErrorKind::UnclosedString, start));
            }
            hb = unsafe *(p + hit);
        }
        if hb == b'"' {
            let slen = hit.wrapping_sub(body);
            if likely(body <= 0xFFFF_FFFFusize && slen < 0x0100_0000usize) {
                unsafe *(tp + tlen) = make_word(TAG_RAW_STR, slen as u64 << 32u64 | body as u64);
                return Ok(ParsePos { pos: hit.wrapping_add(1), tlen: tlen.wrapping_add(1) });
            }
        } else if hb < 0x20u8 {
            return Err(JsonError::new(JsonErrorKind::UnescapedControlChar, hit));
        }

        // Fused single-pass unescape directly into `self.strings` using spare capacity.
        let str_off = self.strings.len();
        let mut avail = self.strings.capacity().wrapping_sub(str_off);
        if unlikely(avail < 128) {
            self.strings.reserve(4096);
            avail = self.strings.capacity().wrapping_sub(str_off);
        }
        let max_len = avail.wrapping_sub(16);
        let rem = n.wrapping_sub(body);
        let safe_end = if rem <= max_len {
            n
        } else {
            body.wrapping_add(max_len)
        };
        if likely(hit < safe_end) {
            let dst = unsafe (self.strings.as_mut_ptr() + str_off);
            if !*need_utf8 {
                if let Some((close_pos, slen)) = unsafe s1::unescape_into_raw_at_fast(p, body, hit, safe_end, dst + 4) {
                    unsafe {
                        ptr::write_unaligned::<u32>(dst, slen as u32);
                        self.strings.set_len(str_off.wrapping_add(4).wrapping_add(slen));
                        *(tp + tlen) = make_word(TAG_STRING, str_off as u64);
                    }
                    return Ok(ParsePos { pos: close_pos.wrapping_add(1), tlen: tlen.wrapping_add(1) });
                }
            } else if let Some((close_pos, slen, has_non_ascii)) = unsafe s1::unescape_into_raw_at_checked(
                p,
                body,
                hit,
                safe_end,
                dst + 4,
            ) {
                if unlikely(has_non_ascii) {
                    if unlikely(!utf8::validate_utf8_non_ascii(unsafe Slice::<u8> { ptr: p, len: n })) {
                        return Err(JsonError::new(JsonErrorKind::InvalidUtf8, 0));
                    }
                    *need_utf8 = false;
                }
                unsafe {
                    ptr::write_unaligned::<u32>(dst, slen as u32);
                    self.strings.set_len(str_off.wrapping_add(4).wrapping_add(slen));
                    *(tp + tlen) = make_word(TAG_STRING, str_off as u64);
                }
                return Ok(ParsePos { pos: close_pos.wrapping_add(1), tlen: tlen.wrapping_add(1) });
            }
        }
        return self.parse_string_unescape_retry(p, start, hit, n, *need_utf8, tp, tlen);
    }

    // Out-of-line fast continuation for unescaped strings >= 16 bytes (keeps `parse_string_inline`
    // compact in I-cache for 1..15 byte keys & values while avoiding `validate_utf8` on clean ASCII).
    @noinline
    fn parse_string_long_fast(
        self: &mut Self,
        p: *const u8,
        start: usize,
        n: usize,
        small_doc: bool,
        need_utf8: &mut bool,
        tp: *mut u64,
        tlen: usize,
    ) Result<ParsePos, JsonError> {
        let body = start.wrapping_add(1);
        let na_mask = 0u64.wrapping_sub((*need_utf8) as u64);
        let ones = 0x0101_0101_0101_0101u64;
        let highs = 0x8080_8080_8080_8080u64;
        let w3 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(16));
        let xq3 = w3 ^ 0x2222_2222_2222_2222u64;
        let mq3 = xq3.wrapping_sub(ones) & (~xq3 & highs);
        let mc_na3 = (w3.wrapping_sub(0x2020_2020_2020_2020u64) & ~w3 | w3 & na_mask) & highs;
        let xb3 = w3 ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
        let mb3 = xb3.wrapping_sub(ones) & (~xb3 & highs);
        let m_other3 = mc_na3 | mb3;
        let m_all3 = mq3 | m_other3;
        if likely(swar_quote_is_first(mq3, m_other3) && small_doc) {
            let slen = 16usize.wrapping_add(mq3.trailing_zeros() >> 3);
            unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
            return Ok(ParsePos { pos: body.wrapping_add(slen).wrapping_add(1), tlen: tlen.wrapping_add(1) });
        }
        if m_all3 == 0u64 {
            if *need_utf8 {
                let (hit, has_na) = s1::find_string_special_padded_ascii(p, body.wrapping_add(24), n);
                if likely(hit < n && unsafe *(p + hit) == b'"' && small_doc) {
                    if unlikely(has_na) {
                        if unlikely(!utf8::validate_utf8_non_ascii(unsafe Slice::<u8> { ptr: p, len: n })) {
                            return Err(JsonError::new(JsonErrorKind::InvalidUtf8, 0));
                        }
                        *need_utf8 = false;
                    }
                    let slen = hit.wrapping_sub(body);
                    unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
                    return Ok(ParsePos { pos: hit.wrapping_add(1), tlen: tlen.wrapping_add(1) });
                }
                return self.parse_string_special_slow(p, start, hit, n, need_utf8, tp, tlen);
            }
            let hit = s1::find_string_special_padded(p, body.wrapping_add(24), n);
            if likely(hit < n) {
                let hb = unsafe *(p + hit);
                if likely(hb == b'"' && small_doc) {
                    let slen = hit.wrapping_sub(body);
                    unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
                    return Ok(ParsePos { pos: hit.wrapping_add(1), tlen: tlen.wrapping_add(1) });
                }
                if likely(hb == b'\\') {
                    let str_off = self.strings.len();
                    let mut avail = self.strings.capacity().wrapping_sub(str_off);
                    if unlikely(avail < 128) {
                        self.strings.reserve(4096);
                        avail = self.strings.capacity().wrapping_sub(str_off);
                    }
                    let max_len = avail.wrapping_sub(16);
                    let rem = n.wrapping_sub(body);
                    let safe_end = if rem <= max_len {
                        n
                    } else {
                        body.wrapping_add(max_len)
                    };
                    if likely(hit < safe_end) {
                        let dst = unsafe (self.strings.as_mut_ptr() + str_off);
                        if let Some((close_pos, slen)) = unsafe s1::unescape_into_raw_at_fast(
                            p,
                            body,
                            hit,
                            safe_end,
                            dst + 4,
                        ) {
                            unsafe {
                                ptr::write_unaligned::<u32>(dst, slen as u32);
                                self.strings.set_len(str_off.wrapping_add(4).wrapping_add(slen));
                                *(tp + tlen) = make_word(TAG_STRING, str_off as u64);
                            }
                            return Ok(ParsePos { pos: close_pos.wrapping_add(1), tlen: tlen.wrapping_add(1) });
                        }
                    }
                }
            }
            return self.parse_string_special_slow(p, start, hit, n, need_utf8, tp, tlen);
        }
        let hit3 = body.wrapping_add(16).wrapping_add(m_all3.trailing_zeros() >> 3);
        return self.parse_string_special_slow(p, start, hit3, n, need_utf8, tp, tlen);
    }

    // Inline 3-word (0..23 byte) string parser used for object string values (handles `"Symphony Hall #N"`
    // and typical short text fields without a `@noinline` call while keeping key/array paths compact).
    @always_inline
    fn parse_string_val_inline(
        self: &mut Self,
        p: *const u8,
        start: usize,
        n: usize,
        small_doc: bool,
        need_utf8: &mut bool,
        tp: *mut u64,
        tlen: usize,
    ) Result<ParsePos, JsonError> {
        let body = start.wrapping_add(1);
        let na_mask = 0u64.wrapping_sub((*need_utf8) as u64);
        let ones = 0x0101_0101_0101_0101u64;
        let highs = 0x8080_8080_8080_8080u64;
        let w = unsafe ptr::read_unaligned::<u64>(p + body);
        let xq = w ^ 0x2222_2222_2222_2222u64;
        let mq = xq.wrapping_sub(ones) & (~xq & highs);
        let mc_na = (w.wrapping_sub(0x2020_2020_2020_2020u64) & ~w | w & na_mask) & highs;
        let xb = w ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
        let mb = xb.wrapping_sub(ones) & (~xb & highs);
        let m_other = mc_na | mb;
        let m_all = mq | m_other;
        if likely(swar_quote_is_first(mq, m_other) && small_doc) {
            let slen = mq.trailing_zeros() >> 3;
            unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
            return Ok(ParsePos { pos: body.wrapping_add(slen).wrapping_add(1), tlen: tlen.wrapping_add(1) });
        }
        if m_all == 0u64 {
            let w2 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(8));
            let xq2 = w2 ^ 0x2222_2222_2222_2222u64;
            let mq2 = xq2.wrapping_sub(ones) & (~xq2 & highs);
            let mc_na2 = (w2.wrapping_sub(0x2020_2020_2020_2020u64) & ~w2 | w2 & na_mask) & highs;
            let xb2 = w2 ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
            let mb2 = xb2.wrapping_sub(ones) & (~xb2 & highs);
            let m_other2 = mc_na2 | mb2;
            let m_all2 = mq2 | m_other2;
            if likely(swar_quote_is_first(mq2, m_other2) && small_doc) {
                let slen = 8usize.wrapping_add(mq2.trailing_zeros() >> 3);
                unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
                return Ok(ParsePos { pos: body.wrapping_add(slen).wrapping_add(1), tlen: tlen.wrapping_add(1) });
            }
            if m_all2 == 0u64 {
                let w3 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(16));
                let xq3 = w3 ^ 0x2222_2222_2222_2222u64;
                let mq3 = xq3.wrapping_sub(ones) & (~xq3 & highs);
                let mc_na3 = (w3.wrapping_sub(0x2020_2020_2020_2020u64) & ~w3 | w3 & na_mask) & highs;
                let xb3 = w3 ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
                let mb3 = xb3.wrapping_sub(ones) & (~xb3 & highs);
                let m_other3 = mc_na3 | mb3;
                let m_all3 = mq3 | m_other3;
                if likely(swar_quote_is_first(mq3, m_other3) && small_doc) {
                    let slen = 16usize.wrapping_add(mq3.trailing_zeros() >> 3);
                    unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
                    return Ok(ParsePos { pos: body.wrapping_add(slen).wrapping_add(1), tlen: tlen.wrapping_add(1) });
                }
                if m_all3 == 0u64 {
                    return self.parse_string_long_fast(p, start, n, small_doc, need_utf8, tp, tlen);
                }
                let hit3 = body.wrapping_add(16).wrapping_add(m_all3.trailing_zeros() >> 3);
                return self.parse_string_special_slow(p, start, hit3, n, need_utf8, tp, tlen);
            }
            let hit2 = body.wrapping_add(8).wrapping_add(m_all2.trailing_zeros() >> 3);
            return self.parse_string_special_slow(p, start, hit2, n, need_utf8, tp, tlen);
        }
        let hit = body.wrapping_add(m_all.trailing_zeros() >> 3);
        return self.parse_string_special_slow(p, start, hit, n, need_utf8, tp, tlen);
    }

    // Compact inline string parser: handles unescaped strings <= 15 bytes in 1..2 unaligned u64
    // SWAR reads with branchless `na_mask` (once full-doc UTF-8 is validated, bytes >= 0x80 stay inline).
    @always_inline
    fn parse_string_inline(
        self: &mut Self,
        p: *const u8,
        start: usize,
        n: usize,
        small_doc: bool,
        need_utf8: &mut bool,
        tp: *mut u64,
        tlen: usize,
    ) Result<ParsePos, JsonError> {
        let body = start.wrapping_add(1);
        let na_mask = 0u64.wrapping_sub((*need_utf8) as u64);
        let w = unsafe ptr::read_unaligned::<u64>(p + body);
        let ones = 0x0101_0101_0101_0101u64;
        let highs = 0x8080_8080_8080_8080u64;
        let xq = w ^ 0x2222_2222_2222_2222u64;
        let mq = xq.wrapping_sub(ones) & (~xq & highs);
        let mc_na = (w.wrapping_sub(0x2020_2020_2020_2020u64) & ~w | w & na_mask) & highs;
        let xb = w ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
        let mb = xb.wrapping_sub(ones) & (~xb & highs);
        let m_other = mc_na | mb;
        let m_all = mq | m_other;
        if likely(swar_quote_is_first(mq, m_other) && small_doc) {
            let slen = mq.trailing_zeros() >> 3;
            unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
            return Ok(ParsePos { pos: body.wrapping_add(slen).wrapping_add(1), tlen: tlen.wrapping_add(1) });
        }
        if m_all == 0u64 {
            let w2 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(8));
            let xq2 = w2 ^ 0x2222_2222_2222_2222u64;
            let mq2 = xq2.wrapping_sub(ones) & (~xq2 & highs);
            let mc_na2 = (w2.wrapping_sub(0x2020_2020_2020_2020u64) & ~w2 | w2 & na_mask) & highs;
            let xb2 = w2 ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
            let mb2 = xb2.wrapping_sub(ones) & (~xb2 & highs);
            let m_other2 = mc_na2 | mb2;
            let m_all2 = mq2 | m_other2;
            if likely(swar_quote_is_first(mq2, m_other2) && small_doc) {
                let slen = 8usize.wrapping_add(mq2.trailing_zeros() >> 3);
                unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | slen as u64 << 32u64 | body as u64;
                return Ok(ParsePos { pos: body.wrapping_add(slen).wrapping_add(1), tlen: tlen.wrapping_add(1) });
            }
            if m_all2 == 0u64 {
                return self.parse_string_long_fast(p, start, n, small_doc, need_utf8, tp, tlen);
            }
            let hit2 = body.wrapping_add(8).wrapping_add(m_all2.trailing_zeros() >> 3);
            return self.parse_string_special_slow(p, start, hit2, n, need_utf8, tp, tlen);
        }
        let hit = body.wrapping_add(m_all.trailing_zeros() >> 3);
        return self.parse_string_special_slow(p, start, hit, n, need_utf8, tp, tlen);
    }

    // Cold path for exponents, >=12-digit integers, >4-frac-digit / >2^53 decimals, and malformed
    // number diagnostics. Preserves exact 64-bit integer precision up to i64::MIN..u64::MAX.
    @noinline
    fn parse_number_slow(p: *const u8, start: usize, n: usize, tp: *mut u64, tlen: usize) Result<ParsePos, JsonError> {
        let mut end = start;
        while end < n {
            let b = unsafe *(p + end);
            let is_num = b.wrapping_sub(b'0') <= 9u8 || b == b'.' || b == b'e' || b == b'E' || b == b'+' || b == b'-';
            if !is_num {
                break;
            }
            end = end.wrapping_add(1);
        }
        let len = end.wrapping_sub(start);
        let base = unsafe (p + start);
        if len > 0 && len <= 21 {
            let neg = unsafe *base == b'-';
            let dstart = if neg {
                1usize
            } else {
                0usize
            };
            let dlen = len.wrapping_sub(dstart);
            if dlen >= 1 && dlen <= 20 {
                let first_d = unsafe *(base + dstart);
                if !(dlen > 1 && first_d == b'0') {
                    let mut acc: u64 = 0u64;
                    let mut all_digits = true;
                    let mut overflow = false;
                    let mut k = dstart;
                    while k < len {
                        let d = (unsafe *(base + k)).wrapping_sub(b'0');
                        if d > 9u8 {
                            all_digits = false;
                            break;
                        }
                        let (m10, ov1) = acc.overflowing_mul(10u64);
                        let (sum, ov2) = m10.overflowing_add(d);
                        if ov1 || ov2 {
                            overflow = true;
                        }
                        acc = sum;
                        k = k.wrapping_add(1);
                    }
                    if all_digits && !overflow {
                        if neg {
                            if acc == 0u64 {
                                unsafe {
                                    *(tp + tlen) = make_word(TAG_DOUBLE, 0u64);
                                    *(tp + tlen.wrapping_add(1)) = 0x8000_0000_0000_0000u64;
                                }
                                return Ok(ParsePos { pos: end, tlen: tlen.wrapping_add(2) });
                            }
                            if acc <= INLINE_INT_MAX_NEG {
                                unsafe *(tp + tlen) = make_word(TAG_INLINE_INT, 0u64.wrapping_sub(acc));
                                return Ok(ParsePos { pos: end, tlen: tlen.wrapping_add(1) });
                            }
                            if acc <= 0x8000_0000_0000_0000u64 {
                                unsafe {
                                    *(tp + tlen) = make_word(TAG_INT64, 0u64);
                                    *(tp + tlen.wrapping_add(1)) = 0u64.wrapping_sub(acc);
                                }
                                return Ok(ParsePos { pos: end, tlen: tlen.wrapping_add(2) });
                            }
                        } else {
                            if acc <= INLINE_INT_MAX_POS {
                                unsafe *(tp + tlen) = TAG_INLINE_INT as u64 << 56u64 | acc;
                                return Ok(ParsePos { pos: end, tlen: tlen.wrapping_add(1) });
                            }
                            let tag = if acc <= 0x7FFF_FFFF_FFFF_FFFFu64 {
                                TAG_INT64
                            } else {
                                TAG_UINT64
                            };
                            unsafe {
                                *(tp + tlen) = make_word(tag, 0u64);
                                *(tp + tlen.wrapping_add(1)) = acc;
                            }
                            return Ok(ParsePos { pos: end, tlen: tlen.wrapping_add(2) });
                        }
                    }
                }
            }
        }
        let slice = unsafe str::from_raw(base, len);
        return switch jnum::parse_json_f64(slice) {
            Some(fv) => {
                if !fv.is_finite() {
                    return Err(JsonError::new(JsonErrorKind::InvalidNumber, start));
                }
                unsafe {
                    *(tp + tlen) = make_word(TAG_DOUBLE, 0u64);
                    *(tp + tlen.wrapping_add(1)) = fv.to_bits();
                }
                Ok(ParsePos { pos: end, tlen: tlen.wrapping_add(2) })
            },
            None => Err(JsonError::new(JsonErrorKind::InvalidNumber, start)),
        };
    }

    // Single-load branchless-SWAR inline scalar parser (numbers, `true`, `false`, `null`):
    // - 1..7-digit integers: 1 unaligned u64 load (returns value + delimiter `next_b` together).
    // - 1..7-byte decimals (`52.75`, `-1.25`, `0.5`): 1 unaligned u64 load + `remove_dot_byte` (0 second load).
    // - 8..15-digit integers (`ts` timestamps): 2 unaligned u64 loads + single `mul`/`add`.
    // - `true`/`false`: branchless single u64 load + mask/compare.
    @always_inline
    fn parse_scalar_inline(p: *const u8, start: usize, b0: u8, n: usize, tp: *mut u64, tlen: usize) Result<
        ScalarStep,
        JsonError
    > {
        let base = unsafe (p + start);
        let is_neg = b0 == b'-';
        if likely(b0.wrapping_sub(b'0') <= 9u8 || is_neg) {
            let neg = is_neg as usize;
            let base_d = unsafe (base + neg);
            let w = unsafe ptr::read_unaligned::<u64>(base_d);
            let d = w ^ 0x3030_3030_3030_3030u64;
            let bad = jnum::swar_digit_mask(d);
            let tz = bad.trailing_zeros();
            let nd = tz >> 3;
            if likely(nd >= 1 && nd < 8) {
                let nb = (w >> (nd << 3) as u64 & 0xFFu64) as u8;
                let b_first = (w & 0xFFu64) as u8;
                if nb != b'.' {
                    if likely((nb | 0x20u8) != b'e' && (b_first != b'0' || nd == 1)) {
                        let val = jnum::parse_eight_digits_from_d(d << (8usize.wrapping_sub(nd) << 3) as u64);
                        if unlikely(is_neg) {
                            if likely(val != 0u64) {
                                unsafe *(tp + tlen) = make_word(TAG_INLINE_INT, 0u64.wrapping_sub(val));
                                return Ok(
                                    ScalarStep {
                                        pos: start.wrapping_add(neg).wrapping_add(nd),
                                        tlen: tlen.wrapping_add(1),
                                        next_b: nb,
                                    },
                                );
                            }
                            unsafe {
                                *(tp + tlen) = make_word(TAG_DOUBLE, 0u64);
                                *(tp + tlen.wrapping_add(1)) = 0x8000_0000_0000_0000u64;
                            }
                            return Ok(
                                ScalarStep {
                                    pos: start.wrapping_add(neg).wrapping_add(nd),
                                    tlen: tlen.wrapping_add(2),
                                    next_b: nb,
                                },
                            );
                        }
                        unsafe *(tp + tlen) = TAG_INLINE_INT as u64 << 56u64 | val;
                        return Ok(ScalarStep { pos: start.wrapping_add(nd), tlen: tlen.wrapping_add(1), next_b: nb });
                    }
                    let r = TapeParser::parse_number_slow(p, start, n, tp, tlen)?;
                    return Ok(ScalarStep { pos: r.pos, tlen: r.tlen, next_b: unsafe *(p + r.pos) });
                }
                // Uniform two-load SWAR decimal (`[0-9]{1..7}.[0-9]{1..7}`, exact via Clinger's fast path).
                if likely(b_first != b'0' || nd == 1) {
                    let wf = unsafe ptr::read_unaligned::<u64>(base_d + nd.wrapping_add(1));
                    let df = wf ^ 0x3030_3030_3030_3030u64;
                    let badf = jnum::swar_digit_mask(df);
                    let nf = badf.trailing_zeros() >> 3;
                    if likely(nf >= 1 && nf < 8) {
                        let nb2 = (wf >> (nf << 3) as u64 & 0xFFu64) as u8;
                        if likely((nb2 | 0x20u8) != b'e' && nb2 != b'.') {
                            let hi = jnum::parse_eight_digits_from_d(d << (8usize.wrapping_sub(nd) << 3) as u64);
                            let lo = jnum::parse_eight_digits_from_d(df << (8usize.wrapping_sub(nf) << 3) as u64);
                            let mant = hi.wrapping_mul(jnum::swar_pow10(nf)).wrapping_add(lo);
                            let p10: *const f64 = &jnum::EXACT_POW10_F64[0];
                            let mag = mant as f64 / unsafe *(p10 + nf);
                            let bits = mag.to_bits() | neg as u64 << 63u64;
                            unsafe {
                                *(tp + tlen) = make_word(TAG_DOUBLE, 0u64);
                                *(tp + tlen.wrapping_add(1)) = bits;
                            }
                            return Ok(
                                ScalarStep {
                                    pos: start.wrapping_add(neg).wrapping_add(nd).wrapping_add(1).wrapping_add(nf),
                                    tlen: tlen.wrapping_add(2),
                                    next_b: nb2,
                                },
                            );
                        }
                    }
                }
                let r = TapeParser::parse_number_slow(p, start, n, tp, tlen)?;
                return Ok(ScalarStep { pos: r.pos, tlen: r.tlen, next_b: unsafe *(p + r.pos) });
            }
            if likely(nd == 8 && (w & 0xFFu64) != b'0' as u64) {
                let w2 = unsafe ptr::read_unaligned::<u64>(base_d + 8);
                let d2 = w2 ^ 0x3030_3030_3030_3030u64;
                let bad2 = jnum::swar_digit_mask(d2);
                let nd2 = bad2.trailing_zeros() >> 3;
                if likely(nd2 < 8) {
                    let nb = (w2 >> (nd2 << 3) as u64 & 0xFFu64) as u8;
                    if likely(nb != b'.' && (nb | 0x20u8) != b'e') {
                        let hi = jnum::parse_eight_digits_from_d(d);
                        let lo = if nd2 == 0 {
                            0u64
                        } else {
                            jnum::parse_eight_digits_from_d(d2 << (8usize.wrapping_sub(nd2) << 3) as u64)
                        };
                        let val = hi.wrapping_mul(jnum::swar_pow10(nd2)).wrapping_add(lo);
                        let encoded = if unlikely(is_neg) {
                            make_word(TAG_INLINE_INT, 0u64.wrapping_sub(val))
                        } else {
                            TAG_INLINE_INT as u64 << 56u64 | val
                        };
                        unsafe *(tp + tlen) = encoded;
                        return Ok(
                            ScalarStep {
                                pos: start.wrapping_add(neg).wrapping_add(8).wrapping_add(nd2),
                                tlen: tlen.wrapping_add(1),
                                next_b: nb,
                            },
                        );
                    }
                }
            }
            let r = TapeParser::parse_number_slow(p, start, n, tp, tlen)?;
            return Ok(ScalarStep { pos: r.pos, tlen: r.tlen, next_b: unsafe *(p + r.pos) });
        }
        if b0 == b't' || b0 == b'f' {
            let is_t = b0 == b't';
            let w = unsafe ptr::read_unaligned::<u64>(base);
            let want_len: usize = if is_t {
                4
            } else {
                5
            };
            let mask: u64 = if is_t {
                0x0000_0000_FFFF_FFFFu64
            } else {
                0x0000_00FF_FFFF_FFFFu64
            };
            let want_val: u64 = if is_t {
                0x0000_0000_6575_7274u64
            } else {
                0x0000_0065_736C_6166u64
            };
            if likely((w & mask) == want_val) {
                let tw = if is_t {
                    make_word(TAG_TRUE, 0u64)
                } else {
                    make_word(TAG_FALSE, 0u64)
                };
                let nb = (w >> (want_len << 3) as u64 & 0xFFu64) as u8;
                unsafe *(tp + tlen) = tw;
                return Ok(ScalarStep { pos: start.wrapping_add(want_len), tlen: tlen.wrapping_add(1), next_b: nb });
            }
            return Err(JsonError::new(JsonErrorKind::UnexpectedToken, start));
        }
        if b0 == b'n' {
            let w = unsafe ptr::read_unaligned::<u64>(base);
            if likely((w & 0xFFFF_FFFFu64) == 0x6C6C_756Eu64) {
                let nb = (w >> 32u64 & 0xFFu64) as u8;
                unsafe *(tp + tlen) = make_word(TAG_NULL, 0u64);
                return Ok(ScalarStep { pos: start.wrapping_add(4), tlen: tlen.wrapping_add(1), next_b: nb });
            }
            return Err(JsonError::new(JsonErrorKind::UnexpectedToken, start));
        }
        return Err(JsonError::new(JsonErrorKind::UnexpectedToken, start));
    }

    @noinline
    fn parse_state0_scalar_or_str(
        self: &mut Self,
        p: *const u8,
        pos: usize,
        b: u8,
        n: usize,
        small_doc: bool,
        need_utf8: &mut bool,
        tp: *mut u64,
        tlen: usize,
    ) Result<ParsePos, JsonError> {
        if b == b'"' {
            return self.parse_string_inline(p, pos, n, small_doc, need_utf8, tp, tlen);
        }
        let sr = TapeParser::parse_scalar_inline(p, pos, b, n, tp, tlen)?;
        return Ok(ParsePos { pos: sr.pos, tlen: sr.tlen });
    }

    // Tight zero-dispatch loop for homogeneous arrays of decimal coordinate pairs (`[lon,lat],[lon,lat],...`).
    // Commits each pair only after verifying `]`; breaks cleanly back to the general parser on any deviation.
    @noinline
    fn parse_flat_pair_array_tape(
        self: &mut Self,
        p: *const u8,
        n: usize,
        pos0: usize,
        tlen0: usize,
        parent_slot: *mut u64,
    ) (usize, usize) {
        let mut tp = self.tape.as_mut_ptr();
        let mut tlimit = self.tape.len().wrapping_sub(16);
        let mut cur = unsafe (p + pos0);
        let p_end = unsafe (p + n);
        let mut tlen = tlen0;
        let mut parent_frame = unsafe *parent_slot;

        let p10: *const f64 = &jnum::EXACT_POW10_F64[0];
        loop {
            if unlikely(cur as usize + 2usize > p_end as usize || unsafe ptr::read_unaligned::<u16>(cur) != 0x5B2Cu16) {
                break;
            }
            if unlikely(tlen > tlimit) {
                tp = self.grow_tape(tlen.wrapping_add(16));
                tlimit = self.tape.len().wrapping_sub(16);
            }
            let c1 = unsafe (cur + 2);
            let (ok1, neg1, mant1, nf1, adv1, nb1) = jnum::parse_decimal_mant_unchecked(c1);
            if unlikely(!ok1 || nb1 != b',') {
                break;
            }
            let c2 = unsafe (c1 + adv1.wrapping_add(1));
            let (ok2, neg2, mant2, nf2, adv2, nb2) = jnum::parse_decimal_mant_unchecked(c2);
            if unlikely(!ok2 || nb2 != b']') {
                break;
            }
            let m1 = mant1 as f64 / unsafe *(p10 + nf1);
            let m2 = mant2 as f64 / unsafe *(p10 + nf2);
            let f1 = if neg1 {
                -m1
            } else {
                m1
            };
            let f2 = if neg2 {
                -m2
            } else {
                m2
            };
            let open_idx = tlen;
            let close_idx = open_idx.wrapping_add(5);
            unsafe {
                *(tp + open_idx) = make_container_open(TAG_ARR_OPEN, close_idx, 2u32);
                *(tp + open_idx.wrapping_add(1)) = make_word(TAG_DOUBLE, 0u64);
                *(tp + open_idx.wrapping_add(2)) = f1.to_bits();
                *(tp + open_idx.wrapping_add(3)) = make_word(TAG_DOUBLE, 0u64);
                *(tp + open_idx.wrapping_add(4)) = f2.to_bits();
                *(tp + close_idx) = make_word(TAG_ARR_CLOSE, open_idx as u64);
            }
            tlen = close_idx.wrapping_add(1);
            parent_frame = frame_inc_count(parent_frame);
            cur = unsafe (c2 + adv2.wrapping_add(1));
        }

        unsafe *parent_slot = parent_frame;
        return (cur as usize).wrapping_sub(p as usize), tlen;
    }

    @noinline
    @cold
    fn check_utf8_on_err(p: *const u8, n: usize, e: JsonError) JsonError {
        if !utf8::validate_utf8(unsafe Slice::<u8> { ptr: p, len: n }) {
            return JsonError::new(JsonErrorKind::InvalidUtf8, 0);
        }
        return e;
    }

    // Compact zero-spill constant-advance fast loop for homogeneous arrays of flat scalar
    // objects (`1..=16` fields). Emits flat tape words directly with rollback on any schema,
    // type, or boundary deviation so `parse_padded_inner` resumes cleanly.
    @noinline
    fn parse_flat_object_array_tape(
        self: &mut Self,
        p: *const u8,
        n: usize,
        pos0: usize,
        tlen0: usize,
        masks_ptr: *const TapeFlatFieldMask,
        pred_len: usize,
        parent_slot: *mut u64,
    ) (usize, usize) {
        if n < 24usize || pred_len == 0 || pred_len > 16 {
            return pos0, tlen0;
        }
        let safe24_end = unsafe (p + (n - 24usize));
        let p_end = unsafe (p + n);
        let max_obj_words = 2usize.wrapping_add(pred_len.wrapping_mul(3usize));
        let mut tp = self.tape.as_mut_ptr();
        let mut tcap = self.tape.len();
        let mut committed = unsafe (p + pos0);
        let mut committed_tlen = tlen0;
        let mut parent_frame = unsafe *parent_slot;

        loop {
            if unlikely(committed as usize >= p_end as usize || unsafe *committed != b',') {
                break;
            }
            let obj_start = unsafe (committed + 1);
            if unlikely(obj_start as usize > safe24_end as usize || unsafe *obj_start != b'{') {
                break;
            }
            if unlikely(committed_tlen.wrapping_add(max_obj_words) > tcap) {
                tp = self.grow_tape(committed_tlen.wrapping_add(max_obj_words));
                tcap = self.tape.len();
            }

            let open_idx = committed_tlen;
            let mut tlen = open_idx.wrapping_add(1);
            let mut cur = unsafe (obj_start + 1);
            let mut ok = true;
            let mut i: usize = 0;

            while i < pred_len {
                if unlikely(cur as usize > safe24_end as usize) {
                    ok = false;
                    break;
                }
                let fm = unsafe (masks_ptr + i);
                let in0 = unsafe ptr::read_unaligned::<u64>(cur);
                let in1 = unsafe ptr::read_unaligned::<u64>(cur + 8);
                let diff = in0 & unsafe (*fm).mask0 ^ unsafe (*fm).w0 | in1 & unsafe (*fm).mask1 ^ unsafe (*fm).w1;
                if unlikely(diff != 0u64) {
                    ok = false;
                    break;
                }
                let kbody = (cur as usize).wrapping_sub(p as usize).wrapping_add(1);
                let klen = (unsafe (*fm).key_len) as usize;
                unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | klen as u64 << 32u64 | kbody as u64;
                tlen = tlen.wrapping_add(1);

                cur = unsafe (cur + (*fm).raw_len as usize);
                if unlikely(cur as usize > safe24_end as usize) {
                    ok = false;
                    break;
                }

                let kind = unsafe (*fm).kind;
                let mut next_b: u8 = 0u8;
                if kind == TAPE_FLAT_INT {
                    if likely(unsafe *cur != b'-') {
                        let (nok, nv, adv, eb) = jnum::parse_json_u64_unchecked_15(cur, 0);
                        if unlikely(!nok || nv > INLINE_INT_MAX_POS) {
                            ok = false;
                            break;
                        }
                        unsafe *(tp + tlen) = TAG_INLINE_INT as u64 << 56u64 | nv;
                        tlen = tlen.wrapping_add(1);
                        cur = unsafe (cur + adv);
                        next_b = eb;
                    } else {
                        let (nok, nv, adv, eb) = jnum::parse_json_u64_unchecked_15(unsafe (cur + 1), 0);
                        if unlikely(!nok || nv == 0u64 || nv > INLINE_INT_MAX_NEG) {
                            ok = false;
                            break;
                        }
                        unsafe *(tp + tlen) = make_word(TAG_INLINE_INT, 0u64.wrapping_sub(nv));
                        tlen = tlen.wrapping_add(1);
                        cur = unsafe (cur + adv.wrapping_add(1));
                        next_b = eb;
                    }
                } else if kind == TAPE_FLAT_FLOAT {
                    let (fok, fbits, adv, eb) = jnum::parse_flat_decimal_unchecked(cur);
                    if unlikely(!fok) {
                        ok = false;
                        break;
                    }
                    unsafe {
                        *(tp + tlen) = make_word(TAG_DOUBLE, 0u64);
                        *(tp + tlen.wrapping_add(1)) = fbits;
                    }
                    tlen = tlen.wrapping_add(2);
                    cur = unsafe (cur + adv);
                    next_b = eb;
                } else if kind == TAPE_FLAT_BOOL {
                    let w = unsafe ptr::read_unaligned::<u64>(cur);
                    if w as u32 == 0x6575_7274u32 {
                        unsafe *(tp + tlen) = make_word(TAG_TRUE, 0u64);
                        tlen = tlen.wrapping_add(1);
                        next_b = (w >> 32u64) as u8;
                        cur = unsafe (cur + 4);
                    } else if likely((w & 0x0000_00FF_FFFF_FFFFu64) == 0x0000_0065_736C_6166u64) {
                        unsafe *(tp + tlen) = make_word(TAG_FALSE, 0u64);
                        tlen = tlen.wrapping_add(1);
                        next_b = (w >> 40u64) as u8;
                        cur = unsafe (cur + 5);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    let w = unsafe ptr::read_unaligned::<u64>(cur);
                    if unlikely(w as u32 != 0x6C6C_756Eu32) {
                        ok = false;
                        break;
                    }
                    unsafe *(tp + tlen) = make_word(TAG_NULL, 0u64);
                    tlen = tlen.wrapping_add(1);
                    next_b = (w >> 32u64) as u8;
                    cur = unsafe (cur + 4);
                }

                let want_delim = if i + 1 < pred_len {
                    b','
                } else {
                    b'}'
                };
                if unlikely(next_b != want_delim) {
                    ok = false;
                    break;
                }
                cur = unsafe (cur + 1);
                i = i.wrapping_add(1);
            }

            if unlikely(!ok) {
                break;
            }
            let close_idx = tlen;
            unsafe {
                *(tp + close_idx) = make_word(TAG_OBJ_CLOSE, open_idx as u64);
                *(tp + open_idx) = make_container_open(TAG_OBJ_OPEN, close_idx, pred_len as u32);
            }
            parent_frame = frame_inc_count(parent_frame);
            committed = cur;
            committed_tlen = close_idx.wrapping_add(1);
        }

        unsafe *parent_slot = parent_frame;
        return (committed as usize).wrapping_sub(p as usize), committed_tlen;
    }

    fn parse_padded_raw<'a>(self: &'a mut Self, p: *const u8, n: usize, check_utf8: bool) Result<TapeRef<'a>, JsonError> {
        switch self.parse_padded_inner(p, n, check_utf8) {
            Ok(root) => {
                return Ok(root);
            },
            Err(e) => {
                if check_utf8 && e.kind != JsonErrorKind::InvalidUtf8 && e.kind != JsonErrorKind::Empty {
                    return Err(TapeParser::check_utf8_on_err(p, n, e));
                }
                return Err(e);
            },
        }
    }

    fn parse_padded_inner<'a>(self: &'a mut Self, p: *const u8, n: usize, check_utf8: bool) Result<
        TapeRef<'a>,
        JsonError
    > {
        if unlikely(n == 0) {
            return Err(JsonError::new(JsonErrorKind::Empty, 0));
        }

        let mut pos = unsafe skip_ws_inline(p, 0, n);
        if unlikely(pos >= n) {
            return Err(JsonError::new(JsonErrorKind::Empty, 0));
        }

        self.src_ptr = p;
        self.strings.clear_copy();
        let small_doc = n < 0x0100_0000usize;
        let mut need_utf8 = check_utf8;

        let need_tape = n / 4 + 64;
        if unlikely(self.tape.len() < need_tape) {
            self.tape.resize_default(need_tape);
        }
        if unlikely(self.stack.len() < TAPE_MAX_DEPTH) {
            self.stack.resize_default(TAPE_MAX_DEPTH);
        }
        let mut tp = self.tape.as_mut_ptr();
        let mut tlimit = self.tape.len().wrapping_sub(8);
        let st_p = self.stack.as_mut_ptr();
        unsafe *tp = make_word(TAG_ROOT, 0u64);
        let mut tlen: usize = 1;
        let mut depth: usize = 0;

        // Explicit iterative state machine directly over `p[pos..n]`:
        // state 0: expect value (root, array element, or object value)
        // state 1: after value (expect ',', '}', ']', or EOF at depth == 0)
        // state 2: expect object key or '}' (start of object)
        // state 3: expect object key (after ',' in object)
        let mut state: u8 = 0u8;
        let mut flat_masks: [TapeFlatFieldMask; 16] = [TapeFlatFieldMask {
            w0: 0u64,
            mask0: 0u64,
            w1: 0u64,
            mask1: 0u64,
            raw_len: 0u8,
            key_len: 0u8,
            kind: 0u8,
            _pad: 0u8,
        }; 16];
        let mut key_preds: [[TapeKeyPredEntry; 16]; 4] = [[TapeKeyPredEntry {
            w0: 0u64,
            mask0: 0u64,
            w1: 0u64,
            mask1: 0u64,
            raw_len: 0u8,
            key_len: 0u8,
            _pad: [0u8; 6],
        }; 16]; 4];
        let mut key_pred_len: [u8; 4] = [0u8; 4];

        loop {
            if state == 2u8 || state == 3u8 {
                pos = unsafe skip_ws_inline(p, pos, n);
                if unlikely(pos >= n) {
                    return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                }
                let b = unsafe *(p + pos);
                if state == 2u8 && b == b'}' {
                    depth = depth.wrapping_sub(1);
                    let open_idx = frame_open(unsafe *(st_p + depth));
                    if unlikely(tlen > tlimit) {
                        tp = self.grow_tape(tlen.wrapping_add(8));
                        tlimit = self.tape.len().wrapping_sub(8);
                    }
                    let close_idx = tlen;
                    tlen = close_idx.wrapping_add(1);
                    unsafe {
                        *(tp + close_idx) = make_word(TAG_OBJ_CLOSE, open_idx as u64);
                        *(tp + open_idx) = make_container_open(TAG_OBJ_OPEN, close_idx, 0u32);
                    }
                    pos = pos.wrapping_add(1);
                    state = 1u8;
                    continue;
                }
                // Fast inner loop for flat objects (`"k": v, ... }`) with direct `},{` array-of-objects
                // transition so arrays of flat objects stay inside this loop without outer dispatches.
                if unlikely(b != b'"') {
                    return Err(JsonError::new(JsonErrorKind::UnexpectedToken, pos));
                }
                let mut cur_frame = unsafe *(st_p + depth.wrapping_sub(1));
                let mut parent_is_arr = depth >= 2 && !frame_is_obj(unsafe *(st_p + depth.wrapping_sub(2)));
                let mut train_flat = parent_is_arr && small_doc && state == 2u8 && frame_count(
                    unsafe *(st_p + depth.wrapping_sub(2)),
                ) == 1u32;
                let mut flat_cnt: usize = 0;
                loop {
                    if unlikely(tlen > tlimit) {
                        tp = self.grow_tape(tlen.wrapping_add(8));
                        tlimit = self.tape.len().wrapping_sub(8);
                    }
                    let key_start = pos;
                    let f_idx = frame_count(cur_frame) as usize;
                    let d_slot = depth.wrapping_sub(1);
                    let mut key_word: u64 = 0u64;
                    let mut colon_direct = true;
                    let mut raw_key_len: usize = 0;
                    let mut matched_pred = false;
                    if likely(small_doc && !train_flat && d_slot < 4usize && f_idx < key_pred_len[d_slot] as usize) {
                        let kp = &key_preds[d_slot][f_idx];
                        let rl = kp.raw_len as usize;
                        let in0 = unsafe ptr::read_unaligned::<u64>(p + pos);
                        let ok_pred = if likely(rl <= 8usize) {
                            (in0 & kp.mask0) == kp.w0
                        } else {
                            let in1 = unsafe ptr::read_unaligned::<u64>(p + pos.wrapping_add(8));
                            (in0 & kp.mask0 ^ kp.w0 | in1 & kp.mask1 ^ kp.w1) == 0u64
                        };
                        if likely(ok_pred) {
                            unsafe *(tp + tlen) = TAG_RAW_STR as u64 << 56u64 | kp.key_len as u64 << 32u64 | pos.wrapping_add(
                                1,
                            ) as u64;
                            tlen = tlen.wrapping_add(1);
                            cur_frame = frame_inc_count(cur_frame);
                            pos = pos.wrapping_add(rl);
                            matched_pred = true;
                        }
                    }
                    let mut val_b: u8;
                    if likely(matched_pred) {
                        val_b = unsafe *(p + pos);
                        if unlikely(val_b <= b' ') {
                            pos = unsafe skip_ws_inline(p, pos, n);
                            if unlikely(pos >= n) {
                                return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                            }
                            val_b = unsafe *(p + pos);
                        }
                    } else {
                        let kr = self.parse_string_inline(p, pos, n, small_doc, &mut need_utf8, tp, tlen)?;
                        key_word = unsafe *(tp + tlen);
                        pos = kr.pos;
                        tlen = kr.tlen;
                        cur_frame = frame_inc_count(cur_frame);

                        let mut cb = unsafe *(p + pos);
                        if unlikely(cb != b':') {
                            colon_direct = false;
                            pos = unsafe skip_ws_inline(p, pos, n);
                            if unlikely(pos >= n) {
                                return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                            }
                            cb = unsafe *(p + pos);
                            if unlikely(cb != b':') {
                                return Err(JsonError::new(JsonErrorKind::UnexpectedToken, pos));
                            }
                        }
                        pos = pos.wrapping_add(1);
                        raw_key_len = pos.wrapping_sub(key_start);
                        val_b = unsafe *(p + pos);
                        let mut pred_raw_len = raw_key_len;
                        if unlikely(val_b <= b' ') {
                            train_flat = false;
                            if val_b == b' ' {
                                pos = pos.wrapping_add(1);
                                pred_raw_len = raw_key_len.wrapping_add(1);
                                val_b = unsafe *(p + pos);
                                if unlikely(val_b <= b' ') {
                                    pos = unsafe skip_ws_inline(p, pos, n);
                                    if unlikely(pos >= n) {
                                        return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                                    }
                                    val_b = unsafe *(p + pos);
                                }
                            } else {
                                pos = unsafe skip_ws_inline(p, pos, n);
                                if unlikely(pos >= n) {
                                    return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                                }
                                val_b = unsafe *(p + pos);
                            }
                        }
                        if small_doc && colon_direct && d_slot < 4usize && f_idx < 16usize && (key_word >> 56u64) as u8 == TAG_RAW_STR && pred_raw_len >= 3usize && pred_raw_len <= 16usize {
                            let m0 = tape_byte_mask_u64(pred_raw_len);
                            let w0 = unsafe ptr::read_unaligned::<u64>(p + key_start) & m0;
                            let mut m1: u64 = 0u64;
                            let mut w1: u64 = 0u64;
                            if pred_raw_len > 8usize {
                                m1 = tape_byte_mask_u64(pred_raw_len.wrapping_sub(8));
                                w1 = unsafe ptr::read_unaligned::<u64>(p + key_start.wrapping_add(8)) & m1;
                            }
                            key_preds[d_slot][f_idx] = TapeKeyPredEntry {
                                w0: w0,
                                mask0: m0,
                                w1: w1,
                                mask1: m1,
                                raw_len: pred_raw_len as u8,
                                key_len: raw_key_len.wrapping_sub(3) as u8,
                                _pad: [0u8; 6],
                            };
                            if f_idx >= key_pred_len[d_slot] as usize {
                                key_pred_len[d_slot] = f_idx.wrapping_add(1) as u8;
                            }
                        }
                    }
                    let mut sep_b: u8;
                    if val_b == b'"' {
                        train_flat = false;
                        let vr = self.parse_string_val_inline(p, pos, n, small_doc, &mut need_utf8, tp, tlen)?;
                        pos = vr.pos;
                        tlen = vr.tlen;
                        sep_b = unsafe *(p + pos);
                    } else if val_b == b'{' {
                        unsafe *(st_p + depth.wrapping_sub(1)) = cur_frame;
                        if unlikely(depth >= TAPE_MAX_DEPTH) {
                            return Err(JsonError::new(JsonErrorKind::DepthLimit, pos));
                        }
                        if unlikely(tlen > tlimit) {
                            tp = self.grow_tape(tlen.wrapping_add(8));
                            tlimit = self.tape.len().wrapping_sub(8);
                        }
                        let next_open = tlen;
                        tlen = next_open.wrapping_add(1);
                        let child_frame = pack_frame(next_open, true, 0u32);
                        unsafe *(st_p + depth) = child_frame;
                        depth = depth.wrapping_add(1);
                        pos = unsafe skip_ws_inline(p, pos.wrapping_add(1), n);
                        if likely(pos < n && unsafe *(p + pos) == b'"') {
                            cur_frame = child_frame;
                            parent_is_arr = false;
                            train_flat = false;
                            continue;
                        }
                        state = 2u8;
                        break;
                    } else if val_b == b'[' {
                        let ab0 = unsafe *(p + pos.wrapping_add(1));
                        if likely(ab0.wrapping_sub(b'0') <= 9u8 || ab0 == b'-') && likely(depth < TAPE_MAX_DEPTH) {
                            // Inline fast scalar-array path inside object loop (e.g. `"seats": [100, 101, 102, 103]`).
                            let arr_open = tlen;
                            tlen = arr_open.wrapping_add(1);
                            let mut arr_cnt: u32 = 0u32;
                            let mut ap = pos.wrapping_add(1);
                            let mut aeb = ab0;
                            let mut fell_back = false;
                            loop {
                                if unlikely(tlen > tlimit) {
                                    tp = self.grow_tape(tlen.wrapping_add(8));
                                    tlimit = self.tape.len().wrapping_sub(8);
                                }
                                let ar = TapeParser::parse_scalar_inline(p, ap, aeb, n, tp, tlen)?;
                                ap = ar.pos;
                                tlen = ar.tlen;
                                arr_cnt = arr_cnt.wrapping_add(1u32);
                                let mut asep = ar.next_b;
                                if unlikely(asep <= b' ') {
                                    ap = unsafe skip_ws_inline(p, ap, n);
                                    if unlikely(ap >= n) {
                                        return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                                    }
                                    asep = unsafe *(p + ap);
                                }
                                if asep == b',' {
                                    ap = ap.wrapping_add(1);
                                    aeb = unsafe *(p + ap);
                                    if aeb == b' ' {
                                        ap = ap.wrapping_add(1);
                                        aeb = unsafe *(p + ap);
                                    } else if unlikely(aeb <= b' ') {
                                        ap = unsafe skip_ws_inline(p, ap, n);
                                        if unlikely(ap >= n) {
                                            return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                                        }
                                        aeb = unsafe *(p + ap);
                                    }
                                    if likely(
                                        aeb.wrapping_sub(b'0') <= 9u8 || aeb == b'-' || aeb == b't' || aeb == b'f' || aeb == b'n',
                                    ) {
                                        continue;
                                    }
                                    unsafe {
                                        *(st_p + depth.wrapping_sub(1)) = cur_frame;
                                        *(st_p + depth) = pack_frame(arr_open, false, arr_cnt);
                                    }
                                    depth = depth.wrapping_add(1);
                                    pos = ap;
                                    state = 0u8;
                                    fell_back = true;
                                    break;
                                }
                                if likely(asep == b']') {
                                    if unlikely(tlen > tlimit) {
                                        tp = self.grow_tape(tlen.wrapping_add(8));
                                        tlimit = self.tape.len().wrapping_sub(8);
                                    }
                                    let arr_close = tlen;
                                    tlen = arr_close.wrapping_add(1);
                                    unsafe {
                                        *(tp + arr_close) = make_word(TAG_ARR_CLOSE, arr_open as u64);
                                        *(tp + arr_open) = make_container_open(TAG_ARR_OPEN, arr_close, arr_cnt);
                                    }
                                    pos = ap.wrapping_add(1);
                                    break;
                                }
                                return Err(JsonError::new(JsonErrorKind::UnexpectedToken, ap));
                            }
                            if unlikely(fell_back) {
                                break;
                            }
                            train_flat = false;
                            sep_b = unsafe *(p + pos);
                        } else {
                            unsafe *(st_p + depth.wrapping_sub(1)) = cur_frame;
                            state = 0u8;
                            break;
                        }
                    } else {
                        let val_tidx = tlen;
                        let vr = TapeParser::parse_scalar_inline(p, pos, val_b, n, tp, tlen)?;
                        pos = vr.pos;
                        tlen = vr.tlen;
                        sep_b = vr.next_b;
                        if train_flat {
                            let ktag = (key_word >> 56u64) as u8;
                            let vtag = (unsafe *(tp + val_tidx) >> 56u64) as u8;
                            if colon_direct && ktag == TAG_RAW_STR && raw_key_len >= 3 && raw_key_len <= 16 && flat_cnt < 16 && (vtag == TAG_INLINE_INT || vtag == TAG_DOUBLE || vtag == TAG_TRUE || vtag == TAG_FALSE || vtag == TAG_NULL) {
                                let w0 = unsafe ptr::read_unaligned::<u64>(p + key_start);
                                let m0 = tape_byte_mask_u64(raw_key_len);
                                let mut w1: u64 = 0u64;
                                let mut m1: u64 = 0u64;
                                if raw_key_len > 8 {
                                    m1 = tape_byte_mask_u64(raw_key_len.wrapping_sub(8));
                                    w1 = unsafe ptr::read_unaligned::<u64>(p + key_start.wrapping_add(8)) & m1;
                                }
                                let fkind = if vtag == TAG_INLINE_INT {
                                    TAPE_FLAT_INT
                                } else if vtag == TAG_DOUBLE {
                                    TAPE_FLAT_FLOAT
                                } else if vtag == TAG_TRUE || vtag == TAG_FALSE {
                                    TAPE_FLAT_BOOL
                                } else {
                                    TAPE_FLAT_NULL
                                };
                                flat_masks[flat_cnt] = TapeFlatFieldMask {
                                    w0: w0 & m0,
                                    mask0: m0,
                                    w1: w1,
                                    mask1: m1,
                                    raw_len: raw_key_len as u8,
                                    key_len: raw_key_len.wrapping_sub(3) as u8,
                                    kind: fkind,
                                    _pad: 0u8,
                                };
                                flat_cnt = flat_cnt.wrapping_add(1);
                            } else {
                                train_flat = false;
                            }
                        }
                    }

                    if unlikely(sep_b <= b' ') {
                        train_flat = false;
                        pos = unsafe skip_ws_inline(p, pos, n);
                        if unlikely(pos >= n) {
                            return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                        }
                        sep_b = unsafe *(p + pos);
                    }
                    if sep_b == b',' {
                        pos = pos.wrapping_add(1);
                        let kb = unsafe *(p + pos);
                        if likely(kb == b'"') {
                            continue;
                        }
                        train_flat = false;
                        if likely(kb <= b' ') {
                            pos = unsafe skip_ws_inline(p, pos, n);
                            if unlikely(pos >= n) {
                                return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                            }
                            if likely(unsafe *(p + pos) == b'"') {
                                continue;
                            }
                        }
                        return Err(JsonError::new(JsonErrorKind::UnexpectedToken, pos));
                    }
                    if sep_b == b'}' {
                        let open_idx = frame_open(cur_frame);
                        let obj_cnt = frame_count(cur_frame);
                        let close_idx = tlen;
                        tlen = close_idx.wrapping_add(1);
                        unsafe {
                            *(tp + close_idx) = make_word(TAG_OBJ_CLOSE, open_idx as u64);
                            *(tp + open_idx) = make_container_open(TAG_OBJ_OPEN, close_idx, obj_cnt);
                        }
                        pos = pos.wrapping_add(1);
                        // Fast homogeneous flat-object array loop when the first element trained cleanly.
                        if train_flat && flat_cnt >= 1 && (unsafe ptr::read_unaligned::<u32>(p + pos) & 0x00FF_FFFFu32) == 0x0022_7B2Cu32 {
                            let parent_slot = unsafe (st_p + depth.wrapping_sub(2));
                            let (npos, ntlen) = self.parse_flat_object_array_tape(
                                p,
                                n,
                                pos,
                                tlen,
                                &flat_masks[0],
                                flat_cnt,
                                parent_slot,
                            );
                            pos = npos;
                            tlen = ntlen;
                            tp = self.tape.as_mut_ptr();
                            tlimit = self.tape.len().wrapping_sub(8);
                            depth = depth.wrapping_sub(1);
                            state = 1u8;
                            break;
                        }
                        // Fast array-of-objects transition: `},{"` stays inside this inner loop with one u32 load
                        // and unchanged `depth`!
                        if likely(parent_is_arr) {
                            let next3 = unsafe ptr::read_unaligned::<u32>(p + pos);
                            if likely((next3 & 0x00FF_FFFFu32) == 0x0022_7B2Cu32) {
                                let parent = depth.wrapping_sub(2);
                                let next_open = tlen;
                                tlen = next_open.wrapping_add(1);
                                unsafe {
                                    *(st_p + parent) = frame_inc_count(*(st_p + parent));
                                }
                                cur_frame = pack_frame(next_open, true, 0u32);
                                pos = pos.wrapping_add(2);
                                train_flat = false;
                                continue;
                            }
                            if likely((next3 & 0xFFFFu32) == 0x7B2Cu32) {
                                let parent = depth.wrapping_sub(2);
                                let next_open = tlen;
                                tlen = next_open.wrapping_add(1);
                                unsafe {
                                    *(st_p + parent) = frame_inc_count(*(st_p + parent));
                                }
                                cur_frame = pack_frame(next_open, true, 0u32);
                                pos = pos.wrapping_add(2);
                                unsafe *(st_p + depth.wrapping_sub(1)) = cur_frame;
                                state = 2u8;
                                break;
                            }
                        }
                        // Fast parent-object sibling transition: `}, <ws> "` stays inside this loop
                        // for nested object maps (e.g. pretty-printed key->object catalogs).
                        if !parent_is_arr && depth >= 2 && unsafe *(p + pos) == b',' {
                            let npos = unsafe skip_ws_inline(p, pos.wrapping_add(1), n);
                            if likely(npos < n && unsafe *(p + npos) == b'"') {
                                depth = depth.wrapping_sub(1);
                                cur_frame = unsafe *(st_p + depth.wrapping_sub(1));
                                parent_is_arr = depth >= 2 && !frame_is_obj(unsafe *(st_p + depth.wrapping_sub(2)));
                                train_flat = false;
                                pos = npos;
                                continue;
                            }
                        }
                        depth = depth.wrapping_sub(1);
                        state = 1u8;
                        break;
                    }
                    return Err(JsonError::new(JsonErrorKind::UnexpectedToken, pos));
                }
                continue;
            }

            if state == 0u8 {
                pos = unsafe skip_ws_inline(p, pos, n);
                if unlikely(pos >= n) {
                    return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                }
                if unlikely(tlen > tlimit) {
                    tp = self.grow_tape(tlen.wrapping_add(8));
                    tlimit = self.tape.len().wrapping_sub(8);
                }
                let b = unsafe *(p + pos);
                if depth > 0 {
                    let top = depth.wrapping_sub(1);
                    let pf = unsafe *(st_p + top);
                    if !frame_is_obj(pf) {
                        unsafe *(st_p + top) = frame_inc_count(pf);
                    }
                }
                if b == b'{' {
                    if unlikely(depth >= TAPE_MAX_DEPTH) {
                        return Err(JsonError::new(JsonErrorKind::DepthLimit, pos));
                    }
                    let open_idx = tlen;
                    tlen = open_idx.wrapping_add(1);
                    unsafe *(st_p + depth) = pack_frame(open_idx, true, 0u32);
                    depth = depth.wrapping_add(1);
                    pos = pos.wrapping_add(1);
                    state = 2u8;
                    continue;
                }
                if b == b'[' {
                    if unlikely(depth >= TAPE_MAX_DEPTH) {
                        return Err(JsonError::new(JsonErrorKind::DepthLimit, pos));
                    }
                    let mut open_idx = tlen;
                    tlen = open_idx.wrapping_add(1);
                    pos = unsafe skip_ws_inline(p, pos.wrapping_add(1), n);
                    if unlikely(pos >= n) {
                        return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                    }
                    let mut eb = unsafe *(p + pos);
                    if eb == b']' {
                        let close_idx = tlen;
                        tlen = close_idx.wrapping_add(1);
                        unsafe {
                            *(tp + close_idx) = make_word(TAG_ARR_CLOSE, open_idx as u64);
                            *(tp + open_idx) = make_container_open(TAG_ARR_OPEN, close_idx, 0u32);
                        }
                        pos = pos.wrapping_add(1);
                        state = 1u8;
                        continue;
                    }
                    let mut arr_frame = pack_frame(open_idx, false, 0u32);
                    unsafe *(st_p + depth) = arr_frame;
                    depth = depth.wrapping_add(1);
                    // Fast inner scalar-array loop: handles flat arrays of strings/numbers/bools
                    // (e.g., "tags":["alpha","beta"], "scores":[1,3,7,11]) without outer dispatches.
                    loop {
                        if eb == b'{' || eb == b'[' {
                            unsafe *(st_p + depth.wrapping_sub(1)) = arr_frame;
                            state = 0u8;
                            break;
                        }
                        if unlikely(tlen > tlimit) {
                            tp = self.grow_tape(tlen.wrapping_add(8));
                            tlimit = self.tape.len().wrapping_sub(8);
                        }
                        let mut sep_b: u8;
                        if eb == b'"' {
                            let er = self.parse_string_inline(p, pos, n, small_doc, &mut need_utf8, tp, tlen)?;
                            pos = er.pos;
                            tlen = er.tlen;
                            sep_b = unsafe *(p + pos);
                        } else {
                            let er = TapeParser::parse_scalar_inline(p, pos, eb, n, tp, tlen)?;
                            pos = er.pos;
                            tlen = er.tlen;
                            sep_b = er.next_b;
                        }
                        arr_frame = frame_inc_count(arr_frame);

                        if unlikely(sep_b <= b' ') {
                            pos = unsafe skip_ws_inline(p, pos, n);
                            if unlikely(pos >= n) {
                                return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                            }
                            sep_b = unsafe *(p + pos);
                        }
                        if sep_b == b',' {
                            pos = pos.wrapping_add(1);
                            eb = unsafe *(p + pos);
                            if unlikely(eb <= b' ') {
                                pos = unsafe skip_ws_inline(p, pos, n);
                                if unlikely(pos >= n) {
                                    return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                                }
                                eb = unsafe *(p + pos);
                            }
                            continue;
                        }
                        if sep_b == b']' {
                            let elem_cnt = frame_count(arr_frame);
                            depth = depth.wrapping_sub(1);
                            if unlikely(tlen > tlimit) {
                                tp = self.grow_tape(tlen.wrapping_add(8));
                                tlimit = self.tape.len().wrapping_sub(8);
                            }
                            let close_idx = tlen;
                            tlen = close_idx.wrapping_add(1);
                            unsafe {
                                *(tp + close_idx) = make_word(TAG_ARR_CLOSE, open_idx as u64);
                                *(tp + open_idx) = make_container_open(TAG_ARR_OPEN, close_idx, elem_cnt);
                            }
                            pos = pos.wrapping_add(1);
                            if depth > 0 {
                                let pf = unsafe *(st_p + depth.wrapping_sub(1));
                                let next2 = unsafe ptr::read_unaligned::<u16>(p + pos);
                                if frame_is_obj(pf) {
                                    if (next2 & 0xFFu16) == b',' as u16 {
                                        pos = pos.wrapping_add(1);
                                        state = 3u8;
                                        break;
                                    }
                                } else if next2 == 0x5B2Cu16 {
                                    // Fast nested coordinate-pair / numeric-array sibling transition: `],[`
                                    if elem_cnt == 2u32 {
                                        let nb0 = unsafe *(p + pos.wrapping_add(2));
                                        if nb0 == b'-' || nb0.wrapping_sub(b'0') <= 9u8 {
                                            let parent_slot = unsafe (st_p + depth.wrapping_sub(1));
                                            let (npos, ntlen) = self.parse_flat_pair_array_tape(
                                                p,
                                                n,
                                                pos,
                                                tlen,
                                                parent_slot,
                                            );
                                            pos = npos;
                                            tlen = ntlen;
                                            tp = self.tape.as_mut_ptr();
                                            tlimit = self.tape.len().wrapping_sub(8);
                                            state = 1u8;
                                            break;
                                        }
                                    }
                                    if unlikely(tlen > tlimit) {
                                        tp = self.grow_tape(tlen.wrapping_add(8));
                                        tlimit = self.tape.len().wrapping_sub(8);
                                    }
                                    let parent_slot = unsafe (st_p + depth.wrapping_sub(1));
                                    unsafe *parent_slot = frame_inc_count(pf);
                                    open_idx = tlen;
                                    tlen = open_idx.wrapping_add(1);
                                    arr_frame = pack_frame(open_idx, false, 0u32);
                                    unsafe *(st_p + depth) = arr_frame;
                                    depth = depth.wrapping_add(1);
                                    pos = pos.wrapping_add(2);
                                    eb = unsafe *(p + pos);
                                    if unlikely(eb <= b' ') {
                                        pos = unsafe skip_ws_inline(p, pos, n);
                                        if unlikely(pos >= n) {
                                            return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
                                        }
                                        eb = unsafe *(p + pos);
                                    }
                                    if unlikely(eb == b']') {
                                        let cidx = tlen;
                                        tlen = cidx.wrapping_add(1);
                                        depth = depth.wrapping_sub(1);
                                        unsafe {
                                            *(tp + cidx) = make_word(TAG_ARR_CLOSE, open_idx as u64);
                                            *(tp + open_idx) = make_container_open(TAG_ARR_OPEN, cidx, 0u32);
                                        }
                                        pos = pos.wrapping_add(1);
                                        state = 1u8;
                                        break;
                                    }
                                    continue;
                                }
                            }
                            state = 1u8;
                            break;
                        }
                        return Err(JsonError::new(JsonErrorKind::UnexpectedToken, pos));
                    }
                    continue;
                }
                let sr = self.parse_state0_scalar_or_str(p, pos, b, n, small_doc, &mut need_utf8, tp, tlen)?;
                pos = sr.pos;
                tlen = sr.tlen;
                state = 1u8;
                continue;
            }

            // state == 1u8: after a completed value
            pos = unsafe skip_ws_inline(p, pos, n);
            if depth == 0 {
                if unlikely(pos < n) {
                    return Err(JsonError::new(JsonErrorKind::TrailingData, pos));
                }
                break;
            }
            if unlikely(pos >= n) {
                return Err(JsonError::new(JsonErrorKind::UnexpectedEof, n));
            }
            let b = unsafe *(p + pos);
            let pf = unsafe *(st_p + depth.wrapping_sub(1));
            let in_obj = frame_is_obj(pf);
            if likely(b == b',') {
                pos = pos.wrapping_add(1);
                state = if in_obj {
                    3u8
                } else {
                    0u8
                };
                continue;
            }
            if in_obj && b == b'}' {
                depth = depth.wrapping_sub(1);
                let open_idx = frame_open(pf);
                let cnt = frame_count(pf);
                if unlikely(tlen > tlimit) {
                    tp = self.grow_tape(tlen.wrapping_add(8));
                    tlimit = self.tape.len().wrapping_sub(8);
                }
                let close_idx = tlen;
                tlen = close_idx.wrapping_add(1);
                unsafe {
                    *(tp + close_idx) = make_word(TAG_OBJ_CLOSE, open_idx as u64);
                    *(tp + open_idx) = make_container_open(TAG_OBJ_OPEN, close_idx, cnt);
                }
                pos = pos.wrapping_add(1);
                if depth > 0 && !frame_is_obj(unsafe *(st_p + depth.wrapping_sub(1))) && (unsafe ptr::read_unaligned::<
                    u32
                >(p + pos) & 0x00FF_FFFFu32) == 0x0022_7B2Cu32 {
                    if unlikely(tlen > tlimit) {
                        tp = self.grow_tape(tlen.wrapping_add(8));
                        tlimit = self.tape.len().wrapping_sub(8);
                    }
                    let parent = depth.wrapping_sub(1);
                    let next_open = tlen;
                    tlen = next_open.wrapping_add(1);
                    unsafe {
                        *(st_p + parent) = frame_inc_count(*(st_p + parent));
                        *(st_p + depth) = pack_frame(next_open, true, 0u32);
                    }
                    depth = depth.wrapping_add(1);
                    pos = pos.wrapping_add(2);
                    state = 2u8;
                    continue;
                }
                state = 1u8;
                continue;
            }
            if !in_obj && b == b']' {
                depth = depth.wrapping_sub(1);
                let open_idx = frame_open(pf);
                let cnt = frame_count(pf);
                if unlikely(tlen > tlimit) {
                    tp = self.grow_tape(tlen.wrapping_add(8));
                    tlimit = self.tape.len().wrapping_sub(8);
                }
                let close_idx = tlen;
                tlen = close_idx.wrapping_add(1);
                unsafe {
                    *(tp + close_idx) = make_word(TAG_ARR_CLOSE, open_idx as u64);
                    *(tp + open_idx) = make_container_open(TAG_ARR_OPEN, close_idx, cnt);
                }
                pos = pos.wrapping_add(1);
                if depth > 0 && !frame_is_obj(unsafe *(st_p + depth.wrapping_sub(1))) && (unsafe ptr::read_unaligned::<
                    u32
                >(p + pos) & 0x00FF_FFFFu32) == 0x0022_7B2Cu32 {
                    if unlikely(tlen > tlimit) {
                        tp = self.grow_tape(tlen.wrapping_add(8));
                        tlimit = self.tape.len().wrapping_sub(8);
                    }
                    let parent = depth.wrapping_sub(1);
                    let next_open = tlen;
                    tlen = next_open.wrapping_add(1);
                    unsafe {
                        *(st_p + parent) = frame_inc_count(*(st_p + parent));
                        *(st_p + depth) = pack_frame(next_open, true, 0u32);
                    }
                    depth = depth.wrapping_add(1);
                    pos = pos.wrapping_add(2);
                    state = 2u8;
                    continue;
                }
                state = 1u8;
                continue;
            }
            return Err(JsonError::new(JsonErrorKind::UnexpectedToken, pos));
        }

        if unlikely(tlen > tlimit) {
            tp = self.grow_tape(tlen.wrapping_add(8));
        }
        let end_idx = tlen;
        unsafe {
            *(tp + end_idx) = make_word(TAG_ROOT, 0u64);
            *tp = make_word(TAG_ROOT, end_idx as u64);
        }
        self.tape_used = end_idx.wrapping_add(1);
        self.tape_ptr = tp;
        self.str_ptr = self.strings.as_ptr();
        return Ok(TapeRef::<'a> { parser: self, idx: 1 });
    }
}

extend TapeParser as Default {
    pub fn default() TapeParser {
        return TapeParser::new();
    }
}

// Compute the tape index immediately after the element starting at `idx` in O(1).
// Uses tag-bit stride: bit 1 jumps over containers; bit 0 adds 1 extra word branchlessly for
// 2-word scalars (`TAG_INT64`, `TAG_UINT64`, `TAG_DOUBLE`).
@always_inline
const fn next_tape_idx(tp: *const u64, idx: usize) usize {
    let w = unsafe *(tp + idx);
    let tag = word_tag(w);
    if unlikely((tag & TAG_FLAG_CONTAINER) != 0u8) {
        return container_close_idx(w).wrapping_add(1);
    }
    return idx.wrapping_add(1).wrapping_add((tag & TAG_FLAG_WIDE) as usize);
}

@always_inline
const fn read_tape_str<'a>(parser: &'a TapeParser, w: u64) str<'a> {
    if likely(word_tag(w) == TAG_RAW_STR) {
        let off = (w & LOW32_MASK) as usize;
        let slen = (w >> 32u64 & COUNT_SAT) as usize;
        return unsafe str::from_raw(parser.src_ptr + off, slen);
    }
    let off = word_payload(w) as usize;
    let p = parser.str_ptr;
    let slen = (unsafe ptr::read_unaligned::<u32>(p + off)) as usize;
    return unsafe str::from_raw(p + off + 4, slen);
}

// Fast key equality directly against a tape string word with pre-hoisted `src` pointer.
@always_inline
const fn tape_key_eq_src(parser: &TapeParser, src: *const u8, w: u64, expected: str) bool {
    let elen = expected.len();
    let want_hi = TAG_RAW_STR as u64 << 24u64 | elen as u64;
    if likely(w >> 32u64 == want_hi) {
        let off = (w & LOW32_MASK) as usize;
        return unsafe bytes_eq_fast(src + off, expected.ptr(), elen);
    }
    if unlikely(word_tag(w) == TAG_STRING) {
        let off = word_payload(w) as usize;
        let p = parser.str_ptr;
        let slen = (unsafe ptr::read_unaligned::<u32>(p + off)) as usize;
        if slen != elen {
            return false;
        }
        return unsafe bytes_eq_fast(p + off + 4, expected.ptr(), elen);
    }
    return false;
}

// Fast key equality directly against a tape string word: checks tag+length in one upper-32-bit
// compare (skipping source-buffer loads on mismatch), then compares raw bytes via unaligned reads.
@always_inline
const fn tape_key_eq(parser: &TapeParser, w: u64, expected: str) bool {
    return tape_key_eq_src(parser, parser.src_ptr, w, expected);
}

/// Zero-copy handle to a JSON value inside a [`TapeParser`]'s flat 64-bit word tape.
@derive(Copy)
pub struct TapeRef<'a> {
    parser: &'a TapeParser,
    idx: usize,
}

extend<'a> TapeRef<'a> {
    @always_inline
    const fn word(self: Self) u64 {
        return unsafe *(self.parser.tape_ptr + self.idx);
    }

    @always_inline
    const fn word_next(self: Self) u64 {
        return unsafe *(self.parser.tape_ptr + self.idx.wrapping_add(1));
    }

    /// Return the [`JsonKind`] of this tape node.
    @always_inline
    pub const fn kind(self: Self) JsonKind {
        return switch word_tag(self.word()) {
            0x00u8 => Null, // TAG_NULL
            0x04u8 => Bool, // TAG_TRUE
            0x08u8 => Bool, // TAG_FALSE
            0x0Cu8 => Int64, // TAG_INLINE_INT
            0x01u8 => Int64, // TAG_INT64
            0x05u8 => Uint64, // TAG_UINT64
            0x09u8 => Double, // TAG_DOUBLE
            0x10u8 => String, // TAG_RAW_STR
            0x14u8 => String, // TAG_STRING
            0x02u8 => Array, // TAG_ARR_OPEN
            0x06u8 => Object, // TAG_OBJ_OPEN
            _ => Null,
        };
    }

    @always_inline
    pub const fn is_null(self: Self) bool {
        return word_tag(self.word()) == TAG_NULL;
    }

    @always_inline
    pub const fn as_bool(self: Self) Option<bool> {
        let tag = word_tag(self.word());
        if tag == TAG_TRUE {
            return Some(true);
        }
        if tag == TAG_FALSE {
            return Some(false);
        }
        return None;
    }

    @always_inline
    pub const fn as_i64(self: Self) Option<i64> {
        let w = self.word();
        let tag = word_tag(w);
        if likely(tag == TAG_INLINE_INT) {
            return Some(decode_inline_int(w));
        }
        if tag == TAG_INT64 {
            return Some(self.word_next() as i64);
        }
        return None;
    }

    @always_inline
    pub const fn as_u64(self: Self) Option<u64> {
        let w = self.word();
        let tag = word_tag(w);
        if likely(tag == TAG_INLINE_INT) {
            if likely((w & INLINE_INT_MAX_NEG) == 0u64) {
                return Some(w & PAYLOAD_MASK);
            }
            return None;
        }
        if tag == TAG_UINT64 {
            return Some(self.word_next());
        }
        if tag == TAG_INT64 {
            let v = self.word_next() as i64;
            if v >= 0 {
                return Some(v as u64);
            }
        }
        return None;
    }

    @always_inline
    pub const fn as_f64(self: Self) Option<f64> {
        let w = self.word();
        let tag = word_tag(w);
        if likely(tag == TAG_DOUBLE) {
            return Some(f64::from_bits(self.word_next()));
        }
        if tag == TAG_INLINE_INT {
            return Some(decode_inline_int(w) as f64);
        }
        if tag == TAG_INT64 {
            return Some((self.word_next() as i64) as f64);
        }
        if tag == TAG_UINT64 {
            return Some(self.word_next() as f64);
        }
        return None;
    }

    @always_inline
    pub const fn as_str(self: Self) Option<str<'a>> {
        let w = self.word();
        let tag = word_tag(w);
        if tag == TAG_RAW_STR || tag == TAG_STRING {
            return Some(read_tape_str(self.parser, w));
        }
        return None;
    }

    @always_inline
    pub const fn as_array(self: Self) Option<TapeArray<'a>> {
        let w = self.word();
        if word_tag(w) == TAG_ARR_OPEN {
            return Some(
                TapeArray::<'a> {
                    parser: self.parser,
                    open_idx: self.idx,
                    start: self.idx.wrapping_add(1),
                    end: container_close_idx(w),
                },
            );
        }
        return None;
    }

    @always_inline
    pub const fn as_object(self: Self) Option<TapeObject<'a>> {
        let w = self.word();
        if word_tag(w) == TAG_OBJ_OPEN {
            return Some(
                TapeObject::<'a> {
                    parser: self.parser,
                    open_idx: self.idx,
                    start: self.idx.wrapping_add(1),
                    end: container_close_idx(w),
                },
            );
        }
        return None;
    }

    /// Shorthand lookup on an object node by key; returns `None` if not an object or key absent.
    pub const fn get(self: Self, key: str) Option<TapeRef<'a>> {
        if let Some(obj) = self.as_object() {
            return obj.get(key);
        }
        return None;
    }

    /// Shorthand index on an array node; returns `None` if not an array or out of bounds.
    pub const fn at(self: Self, index: usize) Option<TapeRef<'a>> {
        if let Some(arr) = self.as_array() {
            return arr.at(index);
        }
        return None;
    }

    /// Return the unescaped raw source slice for a `TAG_RAW_STR` tape node without copying,
    /// or `None` if this node is an escaped string or non-string value.
    @always_inline
    pub const fn raw_str(self: Self) Option<str<'a>> {
        let w = unsafe *(self.parser.tape_ptr + self.idx);
        if word_tag(w) == TAG_RAW_STR {
            return Some(read_tape_str(self.parser, w));
        }
        return None;
    }

    fn dump_into_buf(self: Self, b: &mut DomBuf) {
        let tp = self.parser.tape_ptr;
        let w = unsafe *(tp + self.idx);
        let tag = word_tag(w);
        switch tag {
            0x00u8 => b.write_null(),
            0x04u8 => b.write_bool(true),
            0x08u8 => b.write_bool(false),
            0x0Cu8 => b.write_i64(decode_inline_int(w)),
            0x01u8 => b.write_i64((unsafe *(tp + self.idx + 1)) as i64),
            0x05u8 => b.write_u64(unsafe *(tp + self.idx + 1)),
            0x09u8 => b.write_f64(f64::from_bits(unsafe *(tp + self.idx + 1))),
            0x10u8 => b.write_clean_quoted(read_tape_str(self.parser, w)),
            0x14u8 => b.write_escaped_str(read_tape_str(self.parser, w)),
            0x02u8 => {
                b.write_byte(b'[');
                let end = container_close_idx(w);
                let mut cur = self.idx + 1;
                let mut first = true;
                while cur < end {
                    if !first {
                        b.write_byte(b',');
                    }
                    first = false;
                    let elem = TapeRef::<'a> { parser: self.parser, idx: cur };
                    elem.dump_into_buf(b);
                    cur = next_tape_idx(tp, cur);
                }
                b.write_byte(b']');
            },
            0x06u8 => {
                b.write_byte(b'{');
                let end = container_close_idx(w);
                let mut cur = self.idx + 1;
                let mut first = true;
                while cur < end {
                    if !first {
                        b.write_byte(b',');
                    }
                    first = false;
                    let kw = unsafe *(tp + cur);
                    if likely(word_tag(kw) == TAG_RAW_STR) {
                        b.write_clean_key_colon(read_tape_str(self.parser, kw));
                    } else {
                        b.write_escaped_str(read_tape_str(self.parser, kw));
                        b.write_byte(b':');
                    }
                    let val_idx = cur + 1;
                    let val = TapeRef::<'a> { parser: self.parser, idx: val_idx };
                    val.dump_into_buf(b);
                    cur = next_tape_idx(tp, val_idx);
                }
                b.write_byte(b'}');
            },
            _ => {},
        }
    }

    /// Serialize this tape subtree back into compact RFC 8259 JSON using direct-pointer writes.
    pub fn dump_into(self: Self, out: &mut String) {
        let mut b = DomBuf::from_string(replace(out, String::new()));
        self.dump_into_buf(&mut b);
        *out = b.into_string();
    }

    /// Serialize this tape subtree as indented pretty-printed JSON into `out`.
    pub fn dump_pretty_into(self: Self, out: &mut String, indent: usize, level: usize) {
        let tp = self.parser.tape_ptr;
        let w = unsafe *(tp + self.idx);
        let tag = word_tag(w);
        switch tag {
            0x00u8 => out.push_str("null"),
            0x04u8 => out.push_str("true"),
            0x08u8 => out.push_str("false"),
            0x0Cu8 => jnum::format_i64_into(decode_inline_int(w), out),
            0x01u8 => jnum::format_i64_into((unsafe *(tp + self.idx + 1)) as i64, out),
            0x05u8 => jnum::format_u64_into(unsafe *(tp + self.idx + 1), out),
            0x09u8 => jnum::format_f64_into(f64::from_bits(unsafe *(tp + self.idx + 1)), out),
            0x10u8 => s1::write_escaped_str(read_tape_str(self.parser, w), out),
            0x14u8 => s1::write_escaped_str(read_tape_str(self.parser, w), out),
            0x02u8 => {
                let end = container_close_idx(w);
                if self.idx + 1 >= end {
                    out.push_str("[]");
                    return;
                }
                out.push_str("[\n");
                let mut cur = self.idx + 1;
                let mut first = true;
                while cur < end {
                    if !first {
                        out.push_str(",\n");
                    }
                    first = false;
                    tape_push_spaces(out, (level + 1) * indent);
                    let elem = TapeRef::<'a> { parser: self.parser, idx: cur };
                    elem.dump_pretty_into(out, indent, level + 1);
                    cur = next_tape_idx(tp, cur);
                }
                out.push_byte(b'\n');
                tape_push_spaces(out, level * indent);
                out.push_byte(b']');
            },
            0x06u8 => {
                let end = container_close_idx(w);
                if self.idx + 1 >= end {
                    out.push_str("{}");
                    return;
                }
                out.push_str("{\n");
                let mut cur = self.idx + 1;
                let mut first = true;
                while cur < end {
                    if !first {
                        out.push_str(",\n");
                    }
                    first = false;
                    tape_push_spaces(out, (level + 1) * indent);
                    let kw = unsafe *(tp + cur);
                    s1::write_escaped_str(read_tape_str(self.parser, kw), out);
                    out.push_str(": ");
                    let val_idx = cur + 1;
                    let val = TapeRef::<'a> { parser: self.parser, idx: val_idx };
                    val.dump_pretty_into(out, indent, level + 1);
                    cur = next_tape_idx(tp, val_idx);
                }
                out.push_byte(b'\n');
                tape_push_spaces(out, level * indent);
                out.push_byte(b'}');
            },
            _ => {},
        }
    }

    pub fn to_string(self: Self) String {
        let mut out = String::with_capacity(64);
        self.dump_into(&mut out);
        return out;
    }

    pub fn to_string_pretty(self: Self, indent: usize) String {
        let mut out = String::with_capacity(128);
        self.dump_pretty_into(&mut out, indent, 0);
        return out;
    }
}

fn tape_push_spaces(out: &mut String, count: usize) {
    for _ in 0..count {
        out.push_byte(b' ');
    }
}

/// Direct-pointer compact JSON serializer shared by `TapeRef`, `Value`, and `ArenaDoc`.
pub(package) struct DomBuf {
    buf: String,
    out_ptr: *mut u8,
    out_len: usize,
    out_cap: usize,
}

extend DomBuf {
    pub(package) const fn from_string(buf: String) DomBuf {
        return DomBuf { buf: buf, out_ptr: null, out_len: 0, out_cap: 0 };
    }

    @always_inline
    const fn sync_len(self: &mut Self) {
        let cur_len = self.buf.len();
        let cap = self.buf.capacity();
        if self.out_len > cur_len && self.out_len <= cap {
            self.buf.advance_len(self.out_len - cur_len);
        }
    }

    @noinline
    const fn flush(self: &mut Self) {
        if self.out_cap > 0 {
            self.sync_len();
            self.out_ptr = null;
            self.out_len = 0;
            self.out_cap = 0;
        }
    }

    @noinline
    fn grow_slow(self: &mut Self, need: usize) {
        if self.out_cap > 0 {
            self.sync_len();
        }
        let min_add = if self.buf.capacity() < 64 && need < 256 {
            256
        } else {
            need
        };
        self.buf.reserve(min_add);
        self.out_ptr = self.buf.as_mut_ptr();
        self.out_len = self.buf.len();
        self.out_cap = self.buf.capacity();
    }

    @always_inline
    pub(package) fn ensure_room(self: &mut Self, need: usize) {
        if unlikely(self.out_len.wrapping_add(need) > self.out_cap) {
            self.grow_slow(need);
        }
    }

    pub(package) fn into_string(self: Self) String {
        let mut s = self;
        s.flush();
        return replace(&mut s.buf, String::new());
    }

    @always_inline
    pub(package) fn write_byte(self: &mut Self, b: u8) {
        self.ensure_room(1);
        let pos = self.out_len;
        unsafe *(self.out_ptr + pos) = b;
        self.out_len = pos.wrapping_add(1);
    }

    @always_inline
    pub(package) fn write_null(self: &mut Self) {
        self.ensure_room(4);
        let pos = self.out_len;
        unsafe ptr::write_unaligned::<u32>(self.out_ptr + pos, 0x6C6C_756Eu32);
        self.out_len = pos.wrapping_add(4);
    }

    @always_inline
    pub(package) fn write_bool(self: &mut Self, v: bool) {
        self.ensure_room(5);
        let pos = self.out_len;
        let p = self.out_ptr;
        if v {
            unsafe ptr::write_unaligned::<u32>(p + pos, 0x6575_7274u32);
            self.out_len = pos.wrapping_add(4);
        } else {
            unsafe {
                ptr::write_unaligned::<u32>(p + pos, 0x736C_6166u32);
                *(p + pos.wrapping_add(4)) = b'e';
            }
            self.out_len = pos.wrapping_add(5);
        }
    }

    @always_inline
    pub(package) fn write_i64(self: &mut Self, v: i64) {
        self.ensure_room(24);
        let pos = self.out_len;
        let w = unsafe jnum::format_i64_to_ptr(v, self.out_ptr + pos);
        self.out_len = pos.wrapping_add(w);
    }

    @always_inline
    pub(package) fn write_u64(self: &mut Self, v: u64) {
        self.ensure_room(24);
        let pos = self.out_len;
        let w = unsafe jnum::format_u64_to_ptr(v, self.out_ptr + pos);
        self.out_len = pos.wrapping_add(w);
    }

    @always_inline
    pub(package) fn write_f64(self: &mut Self, v: f64) {
        self.ensure_room(32);
        let pos = self.out_len;
        let w = unsafe jnum::format_f64_to_ptr(v, self.out_ptr + pos);
        self.out_len = pos.wrapping_add(w);
    }

    @always_inline
    pub(package) fn write_clean_quoted(self: &mut Self, s: str) {
        let n = s.len();
        self.ensure_room(n.wrapping_add(2));
        let pos = self.out_len;
        let p = self.out_ptr;
        unsafe {
            *(p + pos) = b'"';
            if n > 0 {
                ptr::copy_nonoverlapping(s.ptr(), p + pos.wrapping_add(1), n);
            }
            *(p + pos.wrapping_add(1).wrapping_add(n)) = b'"';
        }
        self.out_len = pos.wrapping_add(n).wrapping_add(2);
    }

    @always_inline
    pub(package) fn write_clean_key_colon(self: &mut Self, k: str) {
        let n = k.len();
        self.ensure_room(n.wrapping_add(3));
        let pos = self.out_len;
        let p = self.out_ptr;
        unsafe {
            *(p + pos) = b'"';
            if n > 0 {
                ptr::copy_nonoverlapping(k.ptr(), p + pos.wrapping_add(1), n);
            }
            ptr::write_unaligned::<u16>(p + pos.wrapping_add(1).wrapping_add(n), 0x3A22u16);
        }
        self.out_len = pos.wrapping_add(n).wrapping_add(3);
    }

    @always_inline
    pub(package) fn write_escaped_str(self: &mut Self, s: str) {
        let n = s.len();
        let sp = s.ptr();
        if likely(s1::find_string_special(sp, 0, n) == n) {
            self.write_clean_quoted(s);
            return;
        }
        self.flush();
        s1::write_escaped_str(s, &mut self.buf);
    }
}

/// Borrowed array view over a flat tape range with O(1) `.len()` and O(1) element skipping.
@derive(Copy)
pub struct TapeArray<'a> {
    parser: &'a TapeParser,
    open_idx: usize,
    start: usize,
    end: usize,
}

extend<'a> TapeArray<'a> {
    @always_inline
    pub const fn is_empty(self: Self) bool {
        return self.start >= self.end;
    }

    @always_inline
    pub const fn len(self: Self) usize {
        let tp = self.parser.tape_ptr;
        let hint = container_count_hint(unsafe *(tp + self.open_idx));
        if likely(hint < COUNT_SAT) {
            return hint as usize;
        }
        let mut cur = self.start;
        let mut n: usize = 0;
        while cur < self.end {
            cur = next_tape_idx(tp, cur);
            n = n.wrapping_add(1);
        }
        return n;
    }

    pub const fn at(self: Self, index: usize) Option<TapeRef<'a>> {
        let tp = self.parser.tape_ptr;
        let mut cur = self.start;
        let mut i: usize = 0;
        while cur < self.end {
            if i == index {
                return Some(TapeRef::<'a> { parser: self.parser, idx: cur });
            }
            cur = next_tape_idx(tp, cur);
            i = i.wrapping_add(1);
        }
        return None;
    }

    @always_inline
    pub const fn iter(self: Self) TapeArrayIter<'a> {
        return TapeArrayIter::<'a> { parser: self.parser, tp: self.parser.tape_ptr, cur: self.start, end: self.end };
    }
}

pub struct TapeArrayIter<'a> {
    parser: &'a TapeParser,
    tp: *const u64,
    cur: usize,
    end: usize,
}

extend<'a> TapeArrayIter<'a> as Iterator<TapeRef<'a>> {
    @always_inline
    pub fn next(self: &mut Self) Option<TapeRef<'a>> {
        if self.cur >= self.end {
            return None;
        }
        let idx = self.cur;
        self.cur = next_tape_idx(self.tp, idx);
        return Some(TapeRef::<'a> { parser: self.parser, idx: idx });
    }
}

/// Borrowed object view over a flat tape range with O(1) `.len()`, O(1) value skipping,
/// zero-allocation fast cursor dispatch, and optional `SmallMap` indexing.
@derive(Copy)
pub struct TapeObject<'a> {
    parser: &'a TapeParser,
    open_idx: usize,
    start: usize,
    end: usize,
}

extend<'a> TapeObject<'a> {
    @always_inline
    pub const fn is_empty(self: Self) bool {
        return self.start >= self.end;
    }

    @always_inline
    pub const fn len(self: Self) usize {
        let tp = self.parser.tape_ptr;
        let hint = container_count_hint(unsafe *(tp + self.open_idx));
        if likely(hint < COUNT_SAT) {
            return hint as usize;
        }
        let mut cur = self.start;
        let mut n: usize = 0;
        while cur < self.end {
            cur = next_tape_idx(tp, cur.wrapping_add(1));
            n = n.wrapping_add(1);
        }
        return n;
    }

    /// Look up `key` by scanning object entries with fast length + unaligned raw-byte comparison
    /// (preserving last-wins semantics for duplicate keys and skipping non-matching subtrees in O(1)).
    pub const fn get(self: Self, key: str) Option<TapeRef<'a>> {
        let tp = self.parser.tape_ptr;
        let mut cur = self.start;
        let mut found: Option<TapeRef<'a>> = None;
        while cur < self.end {
            let kw = unsafe *(tp + cur);
            let val_idx = cur.wrapping_add(1);
            if tape_key_eq(self.parser, kw, key) {
                found = Some(TapeRef::<'a> { parser: self.parser, idx: val_idx });
            }
            cur = next_tape_idx(tp, val_idx);
        }
        return found;
    }

    /// Fast first-match lookup for `key` using length + unaligned raw-byte comparison.
    /// Returns immediately on the first matching key without scanning trailing fields.
    @always_inline
    pub const fn get_fast(self: Self, key: str) Option<TapeRef<'a>> {
        let tp = self.parser.tape_ptr;
        let mut cur = self.start;
        while cur < self.end {
            let kw = unsafe *(tp + cur);
            let val_idx = cur.wrapping_add(1);
            if tape_key_eq(self.parser, kw, key) {
                return Some(TapeRef::<'a> { parser: self.parser, idx: val_idx });
            }
            cur = next_tape_idx(tp, val_idx);
        }
        return None;
    }

    /// Construct a zero-allocation cursor for ordered fast-path field matching with general fallback.
    @always_inline
    pub const fn cursor(self: Self) TapeObjectCursor<'a> {
        return TapeObjectCursor::<'a> {
            parser: self.parser,
            tp: self.parser.tape_ptr,
            src: self.parser.src_ptr,
            start: self.start,
            cur: self.start,
            end: self.end,
        };
    }

    /// Build a zero-copy [`SmallMap`] mapping borrowed `str` keys to tape value handles.
    /// Objects with <= 8 keys stay completely on the stack (zero heap allocation); larger objects
    /// spill automatically into a 16-byte SIMD-probed Swiss-table slab for O(1) repeated lookups.
    pub fn to_small_map(self: Self) smap::SmallMap<str<'a>, TapeRef<'a>, 8> {
        let tp = self.parser.tape_ptr;
        let mut m = smap::SmallMap::<str<'a>, TapeRef<'a>, 8>::new();
        let mut cur = self.start;
        while cur < self.end {
            let k = read_tape_str(self.parser, unsafe *(tp + cur));
            let val_idx = cur.wrapping_add(1);
            m.insert(k, TapeRef::<'a> { parser: self.parser, idx: val_idx });
            cur = next_tape_idx(tp, val_idx);
        }
        return m;
    }

    @always_inline
    pub const fn iter(self: Self) TapeObjectIter<'a> {
        return TapeObjectIter::<'a> { parser: self.parser, cur: self.start, end: self.end };
    }
}

/// Zero-allocation cursor over a [`TapeObject`] for fast schema-ordered field dispatch
/// (`try_match_key`) with seamless fallback to general `(str, TapeRef)` iteration.
pub struct TapeObjectCursor<'a> {
    parser: &'a TapeParser,
    tp: *const u64,
    src: *const u8,
    start: usize,
    cur: usize,
    end: usize,
}

extend<'a> TapeObjectCursor<'a> {
    /// If the current entry's key equals `expected`, advance the cursor past its value and return
    /// `Some(value)`. Otherwise leave the cursor unchanged and return `None`.
    @always_inline
    pub const fn try_match_key(self: &mut Self, expected: str) Option<TapeRef<'a>> {
        if unlikely(self.cur >= self.end) {
            return None;
        }
        let tp = self.tp;
        let kw = unsafe *(tp + self.cur);
        if likely(tape_key_eq_src(self.parser, self.src, kw, expected)) {
            let val_idx = self.cur.wrapping_add(1);
            self.cur = next_tape_idx(tp, val_idx);
            return Some(TapeRef::<'a> { parser: self.parser, idx: val_idx });
        }
        return None;
    }

    /// Fused key match + unsigned 64-bit integer decode: loads the value tape word once to decode
    /// and advance `self.cur` together without an intermediate `TapeRef`.
    @always_inline
    pub const fn try_match_key_u64(self: &mut Self, expected: str) Option<u64> {
        if unlikely(self.cur >= self.end) {
            return None;
        }
        let tp = self.tp;
        let kw = unsafe *(tp + self.cur);
        if likely(tape_key_eq_src(self.parser, self.src, kw, expected)) {
            let val_idx = self.cur.wrapping_add(1);
            let vw = unsafe *(tp + val_idx);
            let tag = word_tag(vw);
            if likely(tag == TAG_INLINE_INT) {
                if likely((vw & INLINE_INT_MAX_NEG) == 0u64) {
                    self.cur = val_idx.wrapping_add(1);
                    return Some(vw & PAYLOAD_MASK);
                }
                return None;
            }
            if tag == TAG_UINT64 {
                self.cur = val_idx.wrapping_add(2);
                return Some(unsafe *(tp + val_idx.wrapping_add(1)));
            }
            if tag == TAG_INT64 {
                let iv = (unsafe *(tp + val_idx.wrapping_add(1))) as i64;
                if iv >= 0 {
                    self.cur = val_idx.wrapping_add(2);
                    return Some(iv as u64);
                }
            }
        }
        return None;
    }

    /// Fused key match + signed 64-bit integer decode.
    @always_inline
    pub const fn try_match_key_i64(self: &mut Self, expected: str) Option<i64> {
        if unlikely(self.cur >= self.end) {
            return None;
        }
        let tp = self.tp;
        let kw = unsafe *(tp + self.cur);
        if likely(tape_key_eq_src(self.parser, self.src, kw, expected)) {
            let val_idx = self.cur.wrapping_add(1);
            let vw = unsafe *(tp + val_idx);
            let tag = word_tag(vw);
            if likely(tag == TAG_INLINE_INT) {
                self.cur = val_idx.wrapping_add(1);
                return Some(decode_inline_int(vw));
            }
            if tag == TAG_INT64 {
                self.cur = val_idx.wrapping_add(2);
                return Some((unsafe *(tp + val_idx.wrapping_add(1))) as i64);
            }
        }
        return None;
    }

    /// Fused key match + `f64` decode (accepts doubles and exact JSON integers).
    @always_inline
    pub const fn try_match_key_f64(self: &mut Self, expected: str) Option<f64> {
        if unlikely(self.cur >= self.end) {
            return None;
        }
        let tp = self.tp;
        let kw = unsafe *(tp + self.cur);
        if likely(tape_key_eq_src(self.parser, self.src, kw, expected)) {
            let val_idx = self.cur.wrapping_add(1);
            let vw = unsafe *(tp + val_idx);
            let tag = word_tag(vw);
            if likely(tag == TAG_DOUBLE) {
                self.cur = val_idx.wrapping_add(2);
                return Some(f64::from_bits(unsafe *(tp + val_idx.wrapping_add(1))));
            }
            if tag == TAG_INLINE_INT {
                self.cur = val_idx.wrapping_add(1);
                return Some(decode_inline_int(vw) as f64);
            }
            if tag == TAG_INT64 {
                self.cur = val_idx.wrapping_add(2);
                return Some(((unsafe *(tp + val_idx.wrapping_add(1))) as i64) as f64);
            }
            if tag == TAG_UINT64 {
                self.cur = val_idx.wrapping_add(2);
                return Some((unsafe *(tp + val_idx.wrapping_add(1))) as f64);
            }
        }
        return None;
    }

    /// Fused key match + boolean decode.
    @always_inline
    pub const fn try_match_key_bool(self: &mut Self, expected: str) Option<bool> {
        if unlikely(self.cur >= self.end) {
            return None;
        }
        let tp = self.tp;
        let kw = unsafe *(tp + self.cur);
        if likely(tape_key_eq_src(self.parser, self.src, kw, expected)) {
            let val_idx = self.cur.wrapping_add(1);
            let vw = unsafe *(tp + val_idx);
            let tag = word_tag(vw);
            if likely((tag.wrapping_sub(TAG_TRUE) & ~4u8) == 0u8) {
                self.cur = val_idx.wrapping_add(1);
                return Some(tag == TAG_TRUE);
            }
        }
        return None;
    }

    /// Peek the key of the current object entry without advancing.
    @always_inline
    pub const fn peek_key(self: &Self) Option<str<'a>> {
        if self.cur >= self.end {
            return None;
        }
        let tp = self.parser.tape_ptr;
        return Some(read_tape_str(self.parser, unsafe *(tp + self.cur)));
    }

    /// Return `true` when all fields in this object have been consumed.
    @always_inline
    pub const fn is_done(self: &Self) bool {
        return self.cur >= self.end;
    }

    /// Rewind the cursor back to the first field of the object.
    @always_inline
    pub const fn reset(self: &mut Self) {
        self.cur = self.start;
    }
}

extend<'a> TapeObjectCursor<'a> as Iterator<(str<'a>, TapeRef<'a>)> {
    @always_inline
    pub fn next(self: &mut Self) Option<(str<'a>, TapeRef<'a>)> {
        if self.cur >= self.end {
            return None;
        }
        let tp = self.parser.tape_ptr;
        let k = read_tape_str(self.parser, unsafe *(tp + self.cur));
        let val_idx = self.cur.wrapping_add(1);
        self.cur = next_tape_idx(tp, val_idx);
        return Some((k, TapeRef::<'a> { parser: self.parser, idx: val_idx }));
    }
}

pub struct TapeObjectIter<'a> {
    parser: &'a TapeParser,
    cur: usize,
    end: usize,
}

extend<'a> TapeObjectIter<'a> as Iterator<(str<'a>, TapeRef<'a>)> {
    @always_inline
    pub fn next(self: &mut Self) Option<(str<'a>, TapeRef<'a>)> {
        if self.cur >= self.end {
            return None;
        }
        let tp = self.parser.tape_ptr;
        let k = read_tape_str(self.parser, unsafe *(tp + self.cur));
        let val_idx = self.cur.wrapping_add(1);
        self.cur = next_tape_idx(tp, val_idx);
        return Some((k, TapeRef::<'a> { parser: self.parser, idx: val_idx }));
    }
}
