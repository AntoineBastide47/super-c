// Single-pass zero-copy On-Demand JSON parser (`OnDemandParser`, `OnDemandCursor`, `JsonStr`).
// Streams directly over a 64-byte-padded input buffer in a single L1-resident pass (zero Stage 1
// token-index allocation and zero second pass over memory). Never allocates or parses values unless
// accessed; unescaped strings borrow directly from the input buffer, and `read_str_ref()` unescapes
// into a lazily-allocated parser bump buffer with zero per-string allocations and zero drop glue.
import std::json::num as jnum;
import std::json::pad as pad;
import std::json::stage1 as s1;
import std::json::tape as tape;
import std::json::utf8 as utf8;
import std::mem::ptr;

/// Zero-copy JSON string: borrows directly from input when unescaped, or owns an unescaped `String`.
pub enum JsonStr<'a> {
    Borrowed(str<'a>),
    Owned(String),
}

extend<'a> JsonStr<'a> {
    @always_inline
    pub const fn as_str(self: &Self) str {
        return switch self {
            Borrowed(s) => *s,
            Owned(s) => s.as_str(),
        };
    }

    @always_inline
    pub const fn len(self: &Self) usize {
        return self.as_str().len();
    }

    @always_inline
    pub const fn is_borrowed(self: &Self) bool {
        return switch self {
            Borrowed(_) => true,
            Owned(_) => false,
        };
    }

    pub fn into_string(self: Self) String {
        return switch self {
            Borrowed(s) => String::from_str(s),
            Owned(s) => s,
        };
    }
}

extend<'a> JsonStr<'a> as Eq {
    spec fn equiv(self: &Self, other: &Self) bool {
        let a = self.as_str();
        let b = other.as_str();
        return str::equiv(&a, &b);
    }

    pub fn eq(self: &Self, other: &Self) bool {
        return self.as_str() == other.as_str();
    }

    lemma equiv_refl(a: &Self) {}

    lemma equiv_sym(a: &Self, b: &Self) {}

    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {}
}

/// Reusable single-pass On-Demand JSON parser holding only a lazy padded buffer and a lazy
/// unescape bump buffer (0 bytes allocated for `iterate_padded` on unescaped JSON).
pub struct OnDemandParser {
    pad_buf: pad::PaddedBuf,
    unescape_buf: Vector<u8>,
}

extend OnDemandParser {
    pub fn new() OnDemandParser {
        return OnDemandParser { pad_buf: pad::PaddedBuf::new(), unescape_buf: Vector::<u8>::new() };
    }

    /// Construct an [`OnDemandParser`] (buffers allocate lazily on demand; `iterate_padded` on
    /// unescaped input uses zero heap memory).
    pub fn with_capacity(_approx_bytes: usize) OnDemandParser {
        return OnDemandParser::new();
    }

    /// Start single-pass On-Demand iteration over UTF-8 `src`.
    pub fn iterate<'a>(self: &'a mut Self, src: str) Result<OnDemandCursor<'a>, tape::JsonError> {
        self.pad_buf.set_str(src);
        let p = self.pad_buf.as_ptr();
        let n = self.pad_buf.len();
        return self.iterate_padded_raw(p, n);
    }

    /// Start single-pass On-Demand iteration (with SIMD UTF-8 validation) over raw bytes `data`.
    pub fn iterate_bytes<'a>(self: &'a mut Self, data: []u8) Result<OnDemandCursor<'a>, tape::JsonError> {
        self.pad_buf.set_bytes(data);
        let p = self.pad_buf.as_ptr();
        let n = self.pad_buf.len();
        if n > 0 && !utf8::validate_utf8(unsafe Slice::<u8> { ptr: p, len: n }) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidUtf8, 0));
        }
        return self.iterate_padded_raw(p, n);
    }

    /// Start single-pass On-Demand iteration directly on a pre-padded slice with zero input copy
    /// and zero heap allocation (unless `read_str_ref()` encounters an escaped string).
    pub fn iterate_padded<'a>(self: &'a mut Self, input: pad::PaddedSlice<'a>, check_utf8: bool) Result<
        OnDemandCursor<'a>,
        tape::JsonError
    > {
        if check_utf8 && input.len > 0 && !utf8::validate_utf8(input.as_bytes()) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidUtf8, 0));
        }
        return self.iterate_padded_raw(input.ptr, input.len);
    }

    const fn iterate_padded_raw<'a>(self: &'a mut Self, p: *const u8, n: usize) Result<
        OnDemandCursor<'a>,
        tape::JsonError
    >
        requires p != null && n as int <= isize::MAX as int - pad::JSON_PADDING as int
    {
        if unlikely(n == 0) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::Empty, 0));
        }
        let pos = s1::skip_ws_fast(p, 0, n);
        if unlikely(pos >= n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::Empty, 0));
        }
        let ubuf: *mut u8 = if self.unescape_buf.len() >= n.wrapping_add(16) {
            self.unescape_buf.as_mut_ptr()
        } else {
            null
        };
        return Ok(OnDemandCursor::<'a> { p: p, n: n, pos: pos, ubuf: ubuf, upos: 0, parser: self });
    }
}

extend OnDemandParser as Default {
    pub fn default() OnDemandParser {
        return OnDemandParser::new();
    }
}

@always_inline
const fn is_ws_byte(b: u8) bool {
    return b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
}

@always_inline
const fn is_compact_delim(b: u8) bool {
    return b == b',' || b == b'}' || b == b']';
}

spec fn is_delim_or_ws_spec(b: u8) bool {
    return b == b',' || b == b'}' || b == b']' || b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
}

/// Branchless single-block check for JSON value terminators: `,`, `}`, `]`, `' '`, `\t`, `\n`, `\r`.
/// Zero-sentinel (`0u8` at EOF) returns `false` and is handled once per document by `*_slow`.
/// Exhaustively verified across all 256 byte values.
@always_inline
@prove_exhaustive
@refines(is_delim_or_ws_spec)
const fn is_delim_or_ws(b: u8) bool
    ensures |r| r == is_delim_or_ws_spec(b)
{
    let lo = (b < 64u8) as u64 & (0x0000_1001_0000_2600u64 >> (b & 63u8) as u64 & 1u64);
    return (lo | (b == b'}') as u64 | (b == b']') as u64) != 0u64;
}

@always_inline
unsafe const fn match_raw_bytes(a: *const u8, b: *const u8, len: usize) bool {
    if len == 2 {
        return ptr::read_unaligned::<u16>(a) == ptr::read_unaligned::<u16>(b);
    }
    if len == 3 {
        return ptr::read_unaligned::<u16>(a) == ptr::read_unaligned::<u16>(b) && *(a + 2) == *(b + 2);
    }
    if len == 4 {
        return ptr::read_unaligned::<u32>(a) == ptr::read_unaligned::<u32>(b);
    }
    if len == 5 {
        return ptr::read_unaligned::<u32>(a) == ptr::read_unaligned::<u32>(b) && *(a + 4) == *(b + 4);
    }
    if len == 6 {
        return ptr::read_unaligned::<u32>(a) == ptr::read_unaligned::<u32>(b) && ptr::read_unaligned::<u16>(a + 4) == ptr::read_unaligned::<
            u16
        >(b + 4);
    }
    if len == 7 {
        return ptr::read_unaligned::<u32>(a) == ptr::read_unaligned::<u32>(b) && ptr::read_unaligned::<u32>(a + 3) == ptr::read_unaligned::<
            u32
        >(b + 3);
    }
    if len == 8 {
        return ptr::read_unaligned::<u64>(a) == ptr::read_unaligned::<u64>(b);
    }
    let mut i: usize = 0;
    while i < len
        invariant i <= len
        decreases len - i
    {
        if *(a + i) != *(b + i) {
            return false;
        }
        i = i.wrapping_add(1);
    }
    return true;
}

/// Forward-only single-pass zero-copy cursor over a 64-byte-padded JSON document.
pub struct OnDemandCursor<'a>
    invariant self.p != null
    invariant self.n as int <= isize::MAX as int - pad::JSON_PADDING as int
{
    p: *const u8,
    n: usize,
    pos: usize,
    ubuf: *mut u8,
    upos: usize,
    parser: &'a mut OnDemandParser,
}

extend<'a> OnDemandCursor<'a> {
    @always_inline
    const fn skip_ws(self: &mut Self) {
        let pos = self.pos;
        if unlikely(unsafe *(self.p + pos) <= b' ') {
            if pos < self.n {
                self.pos = s1::skip_ws_fast(self.p, pos, self.n);
            }
        }
    }

    @always_inline
    pub const fn is_eof(self: &Self) bool {
        let pos = self.pos;
        if unsafe *(self.p + pos) > b' ' {
            return false;
        }
        if pos >= self.n {
            return true;
        }
        return s1::skip_ws_fast(self.p, pos, self.n) >= self.n;
    }

    @always_inline
    pub const fn peek_byte(self: &Self) Option<u8> {
        let mut pos = self.pos;
        let b = unsafe *(self.p + pos);
        if unlikely(b <= b' ') {
            if pos >= self.n {
                return None;
            }
            pos = s1::skip_ws_fast(self.p, pos, self.n);
            if pos >= self.n {
                return None;
            }
            return Some(unsafe *(self.p + pos));
        }
        return Some(b);
    }

    @noinline
    @cold
    const fn read_null_slow(self: &mut Self) Result<Unit, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut pos = self.pos;
        if pos >= n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        pos = s1::skip_ws_fast(p, pos, n);
        if pos >= n {
            self.pos = pos;
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        if unsafe ptr::read_unaligned::<u32>(p + pos) == 0x6C6C756Eu32 {
            let end_pos = pos.wrapping_add(4);
            let stop = unsafe *(p + end_pos);
            if is_compact_delim(stop) || is_ws_byte(stop) || end_pos >= n {
                self.pos = end_pos;
                return Ok(Unit {});
            }
        }
        return Err(tape::JsonError::new(tape::JsonErrorKind::TypeMismatch, pos));
    }

    /// Consume and validate a `null` literal.
    @always_inline
    pub const fn read_null(self: &mut Self) Result<Unit, tape::JsonError> {
        let p = self.p;
        let pos = self.pos;
        if likely(unsafe ptr::read_unaligned::<u32>(p + pos) == 0x6C6C756Eu32) {
            let end_pos = pos.wrapping_add(4);
            if likely(is_delim_or_ws(unsafe *(p + end_pos))) {
                self.pos = end_pos;
                return Ok(Unit {});
            }
        }
        return self.read_null_slow();
    }

    @noinline
    @cold
    const fn read_bool_slow(self: &mut Self) Result<bool, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut pos = self.pos;
        if pos >= n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        pos = s1::skip_ws_fast(p, pos, n);
        if pos >= n {
            self.pos = pos;
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        let w = unsafe ptr::read_unaligned::<u64>(p + pos);
        let is_true = w as u32 == 0x65757274u32;
        let is_false = (w & 0x0000_00FF_FFFF_FFFFu64) == 0x0000_0065_736C_6166u64;
        if is_true || is_false {
            let adv = 5usize.wrapping_sub(is_true as usize);
            let stop = if is_true {
                (w >> 32u64) as u8
            } else {
                (w >> 40u64) as u8
            };
            let end_pos = pos.wrapping_add(adv);
            if is_compact_delim(stop) || is_ws_byte(stop) || end_pos >= n {
                self.pos = end_pos;
                return Ok(is_true);
            }
        }
        return Err(tape::JsonError::new(tape::JsonErrorKind::TypeMismatch, pos));
    }

    /// Consume and parse a JSON boolean (`true` or `false`) with constant-advance branches.
    @always_inline
    pub const fn read_bool(self: &mut Self) Result<bool, tape::JsonError> {
        let p = self.p;
        let pos = self.pos;
        let w = unsafe ptr::read_unaligned::<u64>(p + pos);
        if w as u32 == 0x65757274u32 {
            let stop = (w >> 32u64) as u8;
            if likely(is_delim_or_ws(stop)) {
                self.pos = pos.wrapping_add(4);
                return Ok(true);
            }
        } else if likely((w & 0x0000_00FF_FFFF_FFFFu64) == 0x0000_0065_736C_6166u64) {
            let stop = (w >> 40u64) as u8;
            if likely(is_delim_or_ws(stop)) {
                self.pos = pos.wrapping_add(5);
                return Ok(false);
            }
        }
        return self.read_bool_slow();
    }

    @noinline
    @cold
    const fn read_u64_slow(self: &mut Self, start0: usize) Result<u64, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut start = start0;
        if start >= n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        if unsafe *(p + start) <= b' ' {
            start = s1::skip_ws_fast(p, start, n);
            if start >= n {
                self.pos = start;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
        }
        let mut end = start;
        while end < n
            invariant start <= end && end <= n
            decreases n - end
        {
            let b = unsafe *(p + end);
            if is_compact_delim(b) || is_ws_byte(b) {
                break;
            }
            end = end.wrapping_add(1);
        }
        let tok = unsafe str::from_raw(p + start, end.wrapping_sub(start));
        return switch jnum::parse_json_u64(tok) {
            Some(v) => {
                self.pos = end;
                Ok(v)
            },
            None => Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, start)),
        };
    }

    /// Consume and parse a strict RFC 8259 unsigned 64-bit integer directly from the padded buffer.
    /// Compact single-load SWAR + predictable constant-advance branches (1..10 digits inline, single
    /// cold slow-path tail) keeps caller loops under LIR register-promotion budgets.
    @always_inline
    pub const fn read_u64(self: &mut Self) Result<u64, tape::JsonError> {
        let p = self.p;
        let start = self.pos;
        let w = unsafe ptr::read_unaligned::<u64>(p + start);
        let d = w ^ 0x3030_3030_3030_3030u64;
        let bad = jnum::swar_digit_mask(d);
        let mut v: u64 = 0;
        let mut end: usize = start;
        let mut stop: u8 = 0;
        if bad == 0u64 {
            if likely((d & 0xFFu64) != 0u64) {
                let v0 = jnum::parse_eight_digits_from_d(d);
                let w2 = unsafe ptr::read_unaligned::<u64>(p + start.wrapping_add(8));
                let d2 = w2 ^ 0x3030_3030_3030_3030u64;
                let c0 = d2 as u8;
                if c0 > 9u8 {
                    v = v0;
                    end = start.wrapping_add(8);
                    stop = w2 as u8;
                } else {
                    let c1 = (d2 >> 8u64) as u8;
                    if c1 > 9u8 {
                        v = v0.wrapping_mul(10u64).wrapping_add(c0);
                        end = start.wrapping_add(9);
                        stop = (w2 >> 8u64) as u8;
                    } else if likely((d2 >> 16u64) as u8 > 9u8) {
                        v = v0.wrapping_mul(100u64).wrapping_add((c0 as u64).wrapping_mul(10u64).wrapping_add(c1));
                        end = start.wrapping_add(10);
                        stop = (w2 >> 16u64) as u8;
                    }
                }
            }
        } else if (bad & 0xFFFF_FFFFu64) == 0u64 {
            if likely((d & 0xFFu64) != 0u64) {
                let v4 = jnum::parse_four_digits_from_d(d as u32);
                let c4 = (d >> 32u64) as u8;
                if c4 > 9u8 {
                    v = v4;
                    end = start.wrapping_add(4);
                    stop = (w >> 32u64) as u8;
                } else {
                    let c5 = (d >> 40u64) as u8;
                    if c5 > 9u8 {
                        v = v4.wrapping_mul(10u64).wrapping_add(c4);
                        end = start.wrapping_add(5);
                        stop = (w >> 40u64) as u8;
                    } else {
                        let c6 = (d >> 48u64) as u8;
                        if c6 > 9u8 {
                            v = v4.wrapping_mul(100u64).wrapping_add((c4 as u64).wrapping_mul(10u64).wrapping_add(c5));
                            end = start.wrapping_add(6);
                            stop = (w >> 48u64) as u8;
                        } else {
                            v = v4.wrapping_mul(1000u64).wrapping_add(
                                (c4 as u64).wrapping_mul(100u64).wrapping_add((c5 as u64).wrapping_mul(10u64)).wrapping_add(
                                    c6,
                                ),
                            );
                            end = start.wrapping_add(7);
                            stop = (w >> 56u64) as u8;
                        }
                    }
                }
            }
        } else {
            let c0 = d as u8;
            if likely(c0 <= 9u8) {
                let c1 = (d >> 8u64) as u8;
                if c1 > 9u8 {
                    v = c0;
                    end = start.wrapping_add(1);
                    stop = (w >> 8u64) as u8;
                } else if likely(c0 != 0u8) {
                    let c2 = (d >> 16u64) as u8;
                    if c2 > 9u8 {
                        v = (c0 as u64).wrapping_mul(10u64).wrapping_add(c1);
                        end = start.wrapping_add(2);
                        stop = (w >> 16u64) as u8;
                    } else {
                        v = (c0 as u64).wrapping_mul(100u64).wrapping_add((c1 as u64).wrapping_mul(10u64)).wrapping_add(
                            c2,
                        );
                        end = start.wrapping_add(3);
                        stop = (w >> 24u64) as u8;
                    }
                }
            }
        }
        if likely(is_delim_or_ws(stop)) {
            self.pos = end;
            return Ok(v);
        }
        return self.read_u64_slow(start);
    }

    @noinline
    @cold
    const fn read_i64_slow(self: &mut Self, start0: usize) Result<i64, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut start = start0;
        if start >= n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        if unsafe *(p + start) <= b' ' {
            start = s1::skip_ws_fast(p, start, n);
            if start >= n {
                self.pos = start;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
        }
        let mut end = start;
        while end < n
            invariant start <= end && end <= n
            decreases n - end
        {
            let b = unsafe *(p + end);
            if is_compact_delim(b) || is_ws_byte(b) {
                break;
            }
            end = end.wrapping_add(1);
        }
        let tok = unsafe str::from_raw(p + start, end.wrapping_sub(start));
        return switch jnum::parse_json_i64(tok) {
            Some(v) => {
                self.pos = end;
                Ok(v)
            },
            None => Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, start)),
        };
    }

    /// Consume and parse a strict RFC 8259 signed 64-bit integer directly from the padded buffer.
    @always_inline
    pub const fn read_i64(self: &mut Self) Result<i64, tape::JsonError> {
        let p = self.p;
        let off = self.pos;
        let mut w = unsafe ptr::read_unaligned::<u64>(p + off);
        let mut dstart = off;
        let mut neg = false;
        if w as u8 == b'-' {
            neg = true;
            dstart = off.wrapping_add(1);
            w = unsafe ptr::read_unaligned::<u64>(p + dstart);
        }
        let d = w ^ 0x3030_3030_3030_3030u64;
        let bad = jnum::swar_digit_mask(d);
        let mut v: u64 = 0;
        let mut end: usize = dstart;
        let mut stop: u8 = 0;
        if bad == 0u64 {
            if likely((d & 0xFFu64) != 0u64) {
                let v0 = jnum::parse_eight_digits_from_d(d);
                let w2 = unsafe ptr::read_unaligned::<u64>(p + dstart.wrapping_add(8));
                let d2 = w2 ^ 0x3030_3030_3030_3030u64;
                let c0 = d2 as u8;
                if c0 > 9u8 {
                    v = v0;
                    end = dstart.wrapping_add(8);
                    stop = w2 as u8;
                } else {
                    let c1 = (d2 >> 8u64) as u8;
                    if c1 > 9u8 {
                        v = v0.wrapping_mul(10u64).wrapping_add(c0);
                        end = dstart.wrapping_add(9);
                        stop = (w2 >> 8u64) as u8;
                    } else if likely((d2 >> 16u64) as u8 > 9u8) {
                        v = v0.wrapping_mul(100u64).wrapping_add((c0 as u64).wrapping_mul(10u64).wrapping_add(c1));
                        end = dstart.wrapping_add(10);
                        stop = (w2 >> 16u64) as u8;
                    }
                }
            }
        } else if (bad & 0xFFFF_FFFFu64) == 0u64 {
            if likely((d & 0xFFu64) != 0u64) {
                let v4 = jnum::parse_four_digits_from_d(d as u32);
                let c4 = (d >> 32u64) as u8;
                if c4 > 9u8 {
                    v = v4;
                    end = dstart.wrapping_add(4);
                    stop = (w >> 32u64) as u8;
                } else {
                    let c5 = (d >> 40u64) as u8;
                    if c5 > 9u8 {
                        v = v4.wrapping_mul(10u64).wrapping_add(c4);
                        end = dstart.wrapping_add(5);
                        stop = (w >> 40u64) as u8;
                    } else {
                        let c6 = (d >> 48u64) as u8;
                        if c6 > 9u8 {
                            v = v4.wrapping_mul(100u64).wrapping_add((c4 as u64).wrapping_mul(10u64).wrapping_add(c5));
                            end = dstart.wrapping_add(6);
                            stop = (w >> 48u64) as u8;
                        } else {
                            v = v4.wrapping_mul(1000u64).wrapping_add(
                                (c4 as u64).wrapping_mul(100u64).wrapping_add((c5 as u64).wrapping_mul(10u64)).wrapping_add(
                                    c6,
                                ),
                            );
                            end = dstart.wrapping_add(7);
                            stop = (w >> 56u64) as u8;
                        }
                    }
                }
            }
        } else {
            let c0 = d as u8;
            if likely(c0 <= 9u8) {
                let c1 = (d >> 8u64) as u8;
                if c1 > 9u8 {
                    v = c0;
                    end = dstart.wrapping_add(1);
                    stop = (w >> 8u64) as u8;
                } else if likely(c0 != 0u8) {
                    let c2 = (d >> 16u64) as u8;
                    if c2 > 9u8 {
                        v = (c0 as u64).wrapping_mul(10u64).wrapping_add(c1);
                        end = dstart.wrapping_add(2);
                        stop = (w >> 16u64) as u8;
                    } else {
                        v = (c0 as u64).wrapping_mul(100u64).wrapping_add((c1 as u64).wrapping_mul(10u64)).wrapping_add(
                            c2,
                        );
                        end = dstart.wrapping_add(3);
                        stop = (w >> 24u64) as u8;
                    }
                }
            }
        }
        if likely(is_delim_or_ws(stop)) {
            self.pos = end;
            return Ok(
                if neg {
                    0i64.wrapping_sub(v as i64)
                } else {
                    v as i64
                },
            );
        }
        return self.read_i64_slow(off);
    }

    @noinline
    @cold
    fn read_f64_slow(self: &mut Self, off0: usize) Result<f64, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut off = off0;
        if off >= n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        let mut b0 = unsafe *(p + off);
        if b0 <= b' ' {
            off = s1::skip_ws_fast(p, off, n);
            if off >= n {
                self.pos = off;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            b0 = unsafe *(p + off);
        }
        let (ok, v, end_pos, stop) = jnum::parse_json_f64_fast_finite(p, off, n, b0);
        if ok && (is_delim_or_ws(stop) || end_pos >= n) {
            self.pos = end_pos;
            return Ok(v);
        }
        return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, off));
    }

    /// Consume and parse a strict RFC 8259 `f64` using single-load register extraction with
    /// predictable constant-advance branches and compile-time exact `10.0`/`100.0`/`1000.0`
    /// divisors, routing all rare/long/exponent cases through a single cold tail.
    @always_inline
    pub fn read_f64(self: &mut Self) Result<f64, tape::JsonError> {
        let p = self.p;
        let off = self.pos;
        let mut w = unsafe ptr::read_unaligned::<u64>(p + off);
        let mut int_start = off;
        let mut neg = false;
        if w as u8 == b'-' {
            neg = true;
            int_start = off.wrapping_add(1);
            w = unsafe ptr::read_unaligned::<u64>(p + int_start);
        }
        let d0 = (w as u8).wrapping_sub(b'0');
        let mut v: f64 = 0.0;
        let mut end_pos: usize = off;
        let mut stop_b: u8 = 0;
        if likely(d0 <= 9u8) {
            let mut mant: u64 = d0;
            let mut i: usize = int_start.wrapping_add(1);
            let mut rem: u64 = w >> 8u64;
            let mut int_ok = true;
            let d1 = (rem as u8).wrapping_sub(b'0');
            if d1 <= 9u8 {
                if unlikely(d0 == 0u8) {
                    int_ok = false;
                } else {
                    mant = mant.wrapping_mul(10u64).wrapping_add(d1);
                    i = int_start.wrapping_add(2);
                    rem = w >> 16u64;
                    let d2 = (rem as u8).wrapping_sub(b'0');
                    if d2 <= 9u8 {
                        mant = mant.wrapping_mul(10u64).wrapping_add(d2);
                        i = int_start.wrapping_add(3);
                        rem = w >> 24u64;
                        if unlikely((rem as u8).wrapping_sub(b'0') <= 9u8) {
                            int_ok = false;
                        }
                    }
                }
            }
            if likely(int_ok) {
                if likely(rem as u8 == b'.') {
                    let fd0 = ((rem >> 8u64) as u8).wrapping_sub(b'0');
                    if likely(fd0 <= 9u8) {
                        let fd1 = ((rem >> 16u64) as u8).wrapping_sub(b'0');
                        if fd1 > 9u8 {
                            v = mant.wrapping_mul(10u64).wrapping_add(fd0) as f64 / 10.0;
                            end_pos = i.wrapping_add(2);
                            stop_b = (rem >> 16u64) as u8;
                        } else {
                            let fd2 = ((rem >> 24u64) as u8).wrapping_sub(b'0');
                            if fd2 > 9u8 {
                                v = mant.wrapping_mul(100u64).wrapping_add((fd0 as u64).wrapping_mul(10u64)).wrapping_add(
                                    fd1,
                                ) as f64 / 100.0;
                                end_pos = i.wrapping_add(3);
                                stop_b = (rem >> 24u64) as u8;
                            } else if likely(((rem >> 32u64) as u8).wrapping_sub(b'0') > 9u8) {
                                v = mant.wrapping_mul(1000u64).wrapping_add((fd0 as u64).wrapping_mul(100u64)).wrapping_add(
                                    (fd1 as u64).wrapping_mul(10u64),
                                ).wrapping_add(fd2) as f64 / 1000.0;
                                end_pos = i.wrapping_add(4);
                                stop_b = (rem >> 32u64) as u8;
                            }
                        }
                    }
                } else {
                    v = mant as f64;
                    end_pos = i;
                    stop_b = rem as u8;
                }
            }
        }
        if likely(is_delim_or_ws(stop_b)) {
            self.pos = end_pos;
            return Ok(
                if neg {
                    -v
                } else {
                    v
                },
            );
        }
        return self.read_f64_slow(off);
    }

    @noinline
    fn ensure_unescape_buf(self: &mut Self) *mut u8 {
        if self.ubuf == null {
            let need = self.n.wrapping_add(16);
            if self.parser.unescape_buf.len() < need {
                self.parser.unescape_buf.resize_default(need);
            }
            self.ubuf = self.parser.unescape_buf.as_mut_ptr();
        }
        return self.ubuf;
    }

    @noinline
    fn read_str_ref_unescape(self: &mut Self, off: usize, first_hit: usize) Result<str<'a>, tape::JsonError> {
        let body_start = off.wrapping_add(1);
        if unlikely(first_hit >= self.n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, off));
        }
        if unlikely(unsafe *(self.p + first_hit) < 0x20u8) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnescapedControlChar, first_hit));
        }
        let ubuf = if likely(self.ubuf != null) {
            self.ubuf
        } else {
            self.ensure_unescape_buf()
        };
        let start_upos = self.upos;
        let res = unsafe s1::unescape_into_raw_at(self.p, body_start, first_hit, self.n, ubuf + start_upos);
        let (close_pos, written) = switch res {
            Some(pair) => pair,
            None => {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidEscape, off));
            },
        };
        self.upos = start_upos.wrapping_add(written);
        self.pos = close_pos.wrapping_add(1);
        return Ok(unsafe str::from_raw(ubuf + start_upos, written));
    }

    @noinline
    @cold
    fn read_str_ref_slow(self: &mut Self, off0: usize) Result<str<'a>, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut off = off0;
        if off >= n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
        }
        if unsafe *(p + off) <= b' ' {
            off = s1::skip_ws_fast(p, off, n);
            if off >= n {
                self.pos = off;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
        }
        if unsafe *(p + off) != b'"' {
            return Err(tape::JsonError::new(tape::JsonErrorKind::TypeMismatch, off));
        }
        let body_start = off.wrapping_add(1);
        let hit = s1::find_string_special_padded(p, body_start, n);
        if likely(unsafe *(p + hit) == b'"') {
            self.pos = hit.wrapping_add(1);
            return Ok(unsafe str::from_raw(p + body_start, hit.wrapping_sub(body_start)));
        }
        return self.read_str_ref_unescape(off, hit);
    }

    /// Consume a JSON string and return a zero-allocation borrowed `str<'a>`.
    /// Unescaped strings slice the input directly; escaped strings unescape into the parser's
    /// lazily-allocated bump buffer (zero per-string allocations and zero drop glue).
    @always_inline
    pub fn read_str_ref(self: &mut Self) Result<str<'a>, tape::JsonError> {
        let p = self.p;
        let off = self.pos;
        if unlikely(unsafe *(p + off) != b'"') {
            return self.read_str_ref_slow(off);
        }
        let n = self.n;
        let body_start = off.wrapping_add(1);
        let hit = s1::find_string_special_padded(p, body_start, n);
        // Zero-sentinel guarantees `*(p + n) == 0x00 != b'"'`, so `*(p + hit) == b'"'` implies `hit < n`.
        if likely(unsafe *(p + hit) == b'"') {
            self.pos = hit.wrapping_add(1);
            return Ok(unsafe str::from_raw(p + body_start, hit.wrapping_sub(body_start)));
        }
        return self.read_str_ref_unescape(off, hit);
    }

    @noinline
    fn read_str_owned_escape(self: &mut Self, off: usize, first_hit: usize) Result<JsonStr<'a>, tape::JsonError> {
        let body_start = off.wrapping_add(1);
        if first_hit >= self.n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, off));
        }
        if unsafe *(self.p + first_hit) < 0x20u8 {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnescapedControlChar, first_hit));
        }
        let mut owned = String::with_capacity(32);
        let close_pos = switch s1::unescape_into_string(self.p, body_start, self.n, &mut owned) {
            Some(pos) => pos,
            None => {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidEscape, off));
            },
        };
        self.pos = close_pos.wrapping_add(1);
        return Ok(Owned(owned));
    }

    /// Consume a JSON string without allocating when unescaped (`JsonStr::Borrowed`), or unescaping
    /// into `JsonStr::Owned` only when backslashes are present.
    @always_inline
    pub fn read_str(self: &mut Self) Result<JsonStr<'a>, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut off = self.pos;
        let mut b0 = unsafe *(p + off);
        if unlikely(b0 <= b' ') {
            if unlikely(off >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            off = s1::skip_ws_fast(p, off, n);
            if unlikely(off >= n) {
                self.pos = off;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            b0 = unsafe *(p + off);
        }
        if unlikely(b0 != b'"') {
            return Err(tape::JsonError::new(tape::JsonErrorKind::TypeMismatch, off));
        }
        let body_start = off.wrapping_add(1);
        let hit = s1::find_string_special_padded(p, body_start, n);
        if likely(unsafe *(p + hit) == b'"') {
            self.pos = hit.wrapping_add(1);
            return Ok(Borrowed(unsafe str::from_raw(p + body_start, hit.wrapping_sub(body_start))));
        }
        return self.read_str_owned_escape(off, hit);
    }

    @noinline
    const fn skip_string_after_hit(self: &mut Self, off: usize, first_hit: usize) Result<Unit, tape::JsonError>
        requires first_hit <= self.n
        ensures self.p == old(self.p) && self.n == old(self.n)
    {
        let p = self.p;
        let n = self.n;
        let mut hit = first_hit;
        loop
            invariant hit <= n
            decreases n - hit
        {
            if hit >= n {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, off));
            }
            let b = unsafe *(p + hit);
            if b == b'"' {
                self.pos = hit.wrapping_add(1);
                return Ok(Unit {});
            }
            if b < 0x20u8 {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnescapedControlChar, hit));
            }
            // b == '\\': skip escaped byte
            let next = hit.wrapping_add(2);
            if next > n {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidEscape, hit));
            }
            hit = s1::find_string_special_padded(p, next, n);
        }
    }

    @noinline
    const fn skip_container_from(self: &mut Self, start_pos: usize) Result<usize, tape::JsonError>
        requires start_pos < self.n
        ensures self.p == old(self.p) && self.n == old(self.n)
    {
        let p = self.p;
        let n = self.n;
        let mut pos = start_pos.wrapping_add(1);
        let mut depth: usize = 1;
        while depth > 0
            invariant pos <= n
            decreases n - pos
        {
            if unlikely(pos >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            let b = unsafe *(p + pos);
            if b == b'"' {
                let start = pos;
                let mut hit = s1::find_string_special_padded(p, pos.wrapping_add(1), n);
                loop
                    invariant pos < hit && hit <= n
                    decreases n - hit
                {
                    if hit >= n {
                        return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, start));
                    }
                    let sb = unsafe *(p + hit);
                    if likely(sb == b'"') {
                        pos = hit.wrapping_add(1);
                        break;
                    }
                    if sb < 0x20u8 {
                        return Err(tape::JsonError::new(tape::JsonErrorKind::UnescapedControlChar, hit));
                    }
                    let next = hit.wrapping_add(2);
                    if next > n {
                        return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidEscape, hit));
                    }
                    hit = s1::find_string_special_padded(p, next, n);
                }
                continue;
            }
            if b == b'{' || b == b'[' {
                depth = depth.wrapping_add(1);
            } else if b == b'}' || b == b']' {
                depth = depth.wrapping_sub(1);
            }
            pos = pos.wrapping_add(1);
        }
        return Ok(pos);
    }

    /// Skip the current JSON value without parsing numbers or allocating strings.
    @always_inline
    pub const fn skip_value(self: &mut Self) Result<Unit, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut off = self.pos;
        let mut b0 = unsafe *(p + off);
        if unlikely(b0 <= b' ') {
            if unlikely(off >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            off = s1::skip_ws_fast(p, off, n);
            if unlikely(off >= n) {
                self.pos = off;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            b0 = unsafe *(p + off);
        }
        if b0 == b'"' {
            let hit = s1::find_string_special_padded(p, off.wrapping_add(1), n);
            if likely(unsafe *(p + hit) == b'"') {
                self.pos = hit.wrapping_add(1);
                return Ok(Unit {});
            }
            return self.skip_string_after_hit(off, hit);
        }
        if b0 == b'{' || b0 == b'[' {
            if unlikely(off >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            let end_pos = self.skip_container_from(off)?;
            self.pos = end_pos;
            return Ok(Unit {});
        }
        let mut pos = off.wrapping_add(1);
        loop {
            let b = unsafe *(p + pos);
            if is_compact_delim(b) || b <= b' ' {
                if b == 0u8 && pos < n {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                break;
            }
            pos = pos.wrapping_add(1);
        }
        self.pos = pos;
        return Ok(Unit {});
    }

    @noinline
    const fn expect_structural_slow(self: &mut Self, want: u8) Result<Unit, tape::JsonError> {
        self.skip_ws();
        let pos = self.pos;
        if pos >= self.n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.n));
        }
        if unsafe *(self.p + pos) != want {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
        }
        self.pos = pos.wrapping_add(1);
        return Ok(Unit {});
    }

    /// Expect and consume exact structural byte (`{`, `}`, `[`, `]`, `:`, `,`).
    @always_inline
    pub const fn expect_structural(self: &mut Self, want: u8) Result<Unit, tape::JsonError> {
        let pos = self.pos;
        // Zero-sentinel guarantees `*(p + n) == 0x00 != want` for any structural byte.
        if likely(unsafe *(self.p + pos) == want) {
            self.pos = pos.wrapping_add(1);
            return Ok(Unit {});
        }
        return self.expect_structural_slow(want);
    }

    @noinline
    @cold
    const fn try_consume_structural_slow(self: &mut Self, want: u8) bool {
        let pos = self.pos;
        if pos < self.n {
            let np = s1::skip_ws_fast(self.p, pos, self.n);
            if np < self.n && unsafe *(self.p + np) == want {
                self.pos = np.wrapping_add(1);
                return true;
            }
        }
        return false;
    }

    /// If the next token is structural byte `want`, consume it and return `true`; otherwise leave
    /// cursor unchanged and return `false`.
    @always_inline
    pub const fn try_consume_structural(self: &mut Self, want: u8) bool {
        let pos = self.pos;
        let b = unsafe *(self.p + pos);
        if b == want {
            self.pos = pos.wrapping_add(1);
            return true;
        }
        if unlikely(b <= b' ') {
            return self.try_consume_structural_slow(want);
        }
        return false;
    }

    /// Speculatively match an unescaped object key `"expected":` in place (consuming both the key
    /// and `:`). Returns `false` without advancing if the key differs, is escaped, or has
    /// intervening whitespace so callers can fall back to general key iteration.
    @always_inline
    pub const fn try_match_key(self: &mut Self, expected: str) bool {
        let klen = expected.len();
        let pos = self.pos;
        let p = self.p;
        let kp = expected.ptr();
        // Zero-sentinel guarantees `p[n..n+64] == 0x00`; since the trailing `':'` is non-zero,
        // any match with `klen <= 56` cannot read or match past `n`.
        let matched = if klen == 2 {
            let want = 0x22u64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 8u64 | 0x3A22u64 << 24u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) & 0x0000_00FF_FFFF_FFFFu64) == want
        } else if klen == 3 {
            let want = 0x22u64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 8u64 | (unsafe *(kp + 2)) as u64 << 24u64 | 0x3A22u64 << 32u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) & 0x0000_FFFF_FFFF_FFFFu64) == want
        } else if klen == 4 {
            let want = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | 0x3A22u64 << 40u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) & 0x00FF_FFFF_FFFF_FFFFu64) == want
        } else if klen == 5 {
            let want = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe *(kp + 4)) as u64 << 40u64 | 0x3A22u64 << 48u64;
            unsafe ptr::read_unaligned::<u64>(p + pos) == want
        } else if klen == 1 {
            let want = 0x22u32 | (unsafe *kp) as u32 << 8u32 | 0x3A22u32 << 16u32;
            unsafe ptr::read_unaligned::<u32>(p + pos) == want
        } else if klen == 6 {
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 40u64 | 0x22u64 << 56u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe *(p + pos.wrapping_add(8)) ^ b':') as u64) == 0u64
        } else if klen == 7 {
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe ptr::read_unaligned::<u16>(
                p + pos.wrapping_add(8),
            ) ^ 0x3A22u16) as u64) == 0u64
        } else if klen == 8 {
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
            let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 6)) as u32 | 0x3A22u32 << 16u32;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe ptr::read_unaligned::<u32>(
                p + pos.wrapping_add(7),
            ) ^ w1) as u64) == 0u64
        } else if klen == 9 {
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
            let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 7)) as u32 | 0x3A22u32 << 16u32;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe ptr::read_unaligned::<u32>(
                p + pos.wrapping_add(8),
            ) ^ w1) as u64) == 0u64
        } else if klen >= 10 && klen <= 13 {
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
            let k_off = klen.wrapping_sub(6);
            let w1 = (unsafe ptr::read_unaligned::<u32>(kp + k_off)) as u64 | (unsafe ptr::read_unaligned::<u16>(
                kp + k_off.wrapping_add(4),
            )) as u64 << 32u64 | 0x3A22u64 << 48u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | unsafe ptr::read_unaligned::<u64>(
                p + pos.wrapping_add(klen.wrapping_sub(5)),
            ) ^ w1) == 0u64
        } else if klen == 0 {
            unsafe ptr::read_unaligned::<u16>(p + pos) == 0x2222u16 && unsafe *(p + pos.wrapping_add(2)) == b':'
        } else if klen <= 56 {
            unsafe {
                *(p + pos) == b'"' && ptr::read_unaligned::<u16>(p + pos.wrapping_add(klen).wrapping_add(1)) == 0x3A22u16 && match_raw_bytes(
                    p + pos.wrapping_add(1),
                    kp,
                    klen,
                )
            }
        } else {
            false
        };
        if likely(matched) {
            self.pos = pos.wrapping_add(klen).wrapping_add(3);
            return true;
        }
        return false;
    }

    /// Speculatively match `,"expected":` in place (consuming `,`, key, and `:`).
    @always_inline
    pub const fn try_match_comma_key(self: &mut Self, expected: str) bool {
        let klen = expected.len();
        let pos = self.pos;
        let p = self.p;
        let kp = expected.ptr();
        // Zero-sentinel guarantees `p[n..n+64] == 0x00`; trailing `':'` is non-zero so `klen <= 56`
        // cannot read or match past `n`.
        let matched = if klen == 2 {
            let want = 0x222Cu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | 0x3A22u64 << 32u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) & 0x0000_FFFF_FFFF_FFFFu64) == want
        } else if klen == 3 {
            let want = 0x222Cu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | (unsafe *(kp + 2)) as u64 << 32u64 | 0x3A22u64 << 40u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) & 0x00FF_FFFF_FFFF_FFFFu64) == want
        } else if klen == 4 {
            let want = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | 0x3A22u64 << 48u64;
            unsafe ptr::read_unaligned::<u64>(p + pos) == want
        } else if klen == 5 {
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe *(kp + 4)) as u64 << 48u64 | 0x22u64 << 56u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe *(p + pos.wrapping_add(8)) ^ b':') as u64) == 0u64
        } else if klen == 6 {
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe ptr::read_unaligned::<u16>(
                p + pos.wrapping_add(8),
            ) ^ 0x3A22u16) as u64) == 0u64
        } else if klen == 7 {
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 5)) as u32 | 0x3A22u32 << 16u32;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe ptr::read_unaligned::<u32>(
                p + pos.wrapping_add(7),
            ) ^ w1) as u64) == 0u64
        } else if klen == 8 {
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 6)) as u32 | 0x3A22u32 << 16u32;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | (unsafe ptr::read_unaligned::<u32>(
                p + pos.wrapping_add(8),
            ) ^ w1) as u64) == 0u64
        } else if klen == 1 {
            let want = 0x222Cu64 | (unsafe *kp) as u64 << 16u64 | 0x3A22u64 << 24u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) & 0x0000_00FF_FFFF_FFFFu64) == want
        } else if klen >= 9 && klen <= 12 {
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            let k_off = klen.wrapping_sub(6);
            let w1 = (unsafe ptr::read_unaligned::<u32>(kp + k_off)) as u64 | (unsafe ptr::read_unaligned::<u16>(
                kp + k_off.wrapping_add(4),
            )) as u64 << 32u64 | 0x3A22u64 << 48u64;
            (unsafe ptr::read_unaligned::<u64>(p + pos) ^ w0 | unsafe ptr::read_unaligned::<u64>(
                p + pos.wrapping_add(klen.wrapping_sub(4)),
            ) ^ w1) == 0u64
        } else if klen == 0 {
            unsafe ptr::read_unaligned::<u32>(p + pos) == 0x3A22_222Cu32
        } else if klen <= 56 {
            unsafe {
                ptr::read_unaligned::<u16>(p + pos) == 0x222Cu16 && ptr::read_unaligned::<u16>(
                    p + pos.wrapping_add(klen).wrapping_add(2),
                ) == 0x3A22u16 && match_raw_bytes(p + pos.wrapping_add(2), kp, klen)
            }
        } else {
            false
        };
        if likely(matched) {
            self.pos = pos.wrapping_add(klen).wrapping_add(4);
            return true;
        }
        return false;
    }

    @noinline
    @cold
    const fn count_array_elements_slow(self: &mut Self) Result<usize, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut pos = self.pos;
        if unlikely(unsafe *(p + pos) != b'[') {
            if unlikely(pos >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            pos = s1::skip_ws_fast(p, pos, n);
            if pos >= n || unsafe *(p + pos) != b'[' {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
            }
        }
        pos = pos.wrapping_add(1);
        let mut b0 = unsafe *(p + pos);
        if unlikely(b0 <= b' ') {
            if unlikely(pos >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            pos = s1::skip_ws_fast(p, pos, n);
            if unlikely(pos >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            b0 = unsafe *(p + pos);
        }
        if b0 == b']' {
            self.pos = pos.wrapping_add(1);
            return Ok(0);
        }
        let mut count: usize = 0;
        loop
            invariant self.p == p && self.n == n
        {
            if unlikely(pos >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
            }
            if likely(b0 == b'"') {
                let hit = s1::find_string_special_padded(p, pos.wrapping_add(1), n);
                if likely(unsafe *(p + hit) == b'"') {
                    pos = hit.wrapping_add(1);
                } else {
                    self.pos = pos;
                    self.skip_string_after_hit(pos, hit)?;
                    pos = self.pos;
                }
            } else {
                if unlikely(b0 <= b' ') {
                    pos = s1::skip_ws_fast(p, pos, n);
                    if unlikely(pos >= n) {
                        return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
                    }
                    b0 = unsafe *(p + pos);
                    if b0 == b'"' {
                        continue;
                    }
                }
                if b0 == b'{' || b0 == b'[' {
                    pos = self.skip_container_from(pos)?;
                } else {
                    pos = pos.wrapping_add(1);
                    loop
                        invariant pos <= n
                        decreases n - pos
                    {
                        if pos >= n {
                            break;
                        }
                        let b = unsafe *(p + pos);
                        if is_compact_delim(b) || b <= b' ' {
                            if b == 0u8 && pos < n {
                                pos = pos.wrapping_add(1);
                                continue;
                            }
                            break;
                        }
                        pos = pos.wrapping_add(1);
                    }
                }
            }
            count = count.wrapping_add(1);
            let mut sep = unsafe *(p + pos);
            if sep == b',' {
                pos = pos.wrapping_add(1);
                b0 = unsafe *(p + pos);
                continue;
            }
            if likely(sep == b']') {
                self.pos = pos.wrapping_add(1);
                return Ok(count);
            }
            if unlikely(sep <= b' ') {
                if unlikely(pos >= n) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
                }
                pos = s1::skip_ws_fast(p, pos, n);
                if unlikely(pos >= n) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, n));
                }
                sep = unsafe *(p + pos);
                if sep == b',' {
                    pos = pos.wrapping_add(1);
                    b0 = unsafe *(p + pos);
                    continue;
                }
                if sep == b']' {
                    self.pos = pos.wrapping_add(1);
                    return Ok(count);
                }
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
        }
    }

    /// Consume a JSON array `[...]` and return its element count without parsing element values
    /// or allocating memory (equivalent to `simdjson::ondemand::array::count_elements()`).
    @always_inline
    pub const fn count_array_elements(self: &mut Self) Result<usize, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut pos = self.pos;
        if likely(unsafe *(p + pos) == b'[') {
            pos = pos.wrapping_add(1);
            let b0 = unsafe *(p + pos);
            if b0 == b']' {
                self.pos = pos.wrapping_add(1);
                return Ok(0);
            }
            if likely(b0 == b'"') {
                let mut count: usize = 0;
                loop {
                    let hit = s1::find_string_special_padded(p, pos.wrapping_add(1), n);
                    if unlikely(unsafe *(p + hit) != b'"') {
                        break;
                    }
                    count = count.wrapping_add(1);
                    pos = hit.wrapping_add(1);
                    let sep = unsafe *(p + pos);
                    if sep == b',' {
                        pos = pos.wrapping_add(1);
                        if likely(unsafe *(p + pos) == b'"') {
                            continue;
                        }
                        break;
                    }
                    if likely(sep == b']') {
                        self.pos = pos.wrapping_add(1);
                        return Ok(count);
                    }
                    break;
                }
            }
        }
        return self.count_array_elements_slow();
    }

    /// Find field `target_key` inside the current object (cursor positioned at `{`), leaving the
    /// cursor positioned at the field's value if found. Skips non-matching fields with zero allocation.
    pub fn find_field(self: &mut Self, target_key: str) Result<bool, tape::JsonError> {
        self.expect_structural(b'{')?;
        if self.try_consume_structural(b'}') {
            return Ok(false);
        }
        loop {
            if self.try_match_key(target_key) {
                return Ok(true);
            }
            let k = self.read_str_ref()?;
            self.expect_structural(b':')?;
            if k == target_key {
                return Ok(true);
            }
            self.skip_value()?;
            if self.try_consume_structural(b',') {
                continue;
            }
            if self.try_consume_structural(b'}') {
                return Ok(false);
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, self.pos));
        }
    }

    /// Consume and validate a strict RFC 8259 JSON number without converting to `f64`/`i64`,
    /// returning the exact zero-copy source slice (preserving arbitrary precision and trailing zeros).
    pub const fn read_raw_number(self: &mut Self) Result<str<'a>, tape::JsonError> {
        self.skip_ws();
        let start = self.pos;
        if start >= self.n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.n));
        }
        let end = switch scan_json_number_end(self.p, start, self.n) {
            Some(e) => e,
            None => {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, start));
            },
        };
        if end < self.n {
            let stop = unsafe *(self.p + end);
            if !is_delim_or_ws(stop) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, start));
            }
        }
        self.pos = end;
        return Ok(unsafe str::from_raw(self.p + start, end - start));
    }

    /// Consume the next JSON value (scalar, string, array, or object) and return its exact
    /// zero-copy raw JSON slice without parsing inner structure.
    pub const fn read_raw_json(self: &mut Self) Result<str<'a>, tape::JsonError> {
        self.skip_ws();
        let start = self.pos;
        if start >= self.n {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.n));
        }
        let b0 = unsafe *(self.p + start);
        if b0 == b'-' || b0 >= b'0' && b0 <= b'9' {
            return self.read_raw_number();
        }
        if b0 == b't' {
            let q = unsafe (self.p + start);
            if start + 4 <= self.n && unsafe *(q + 1) == b'r' && unsafe *(q + 2) == b'u' && unsafe *(q + 3) == b'e' {
                if start + 4 < self.n && !is_delim_or_ws(unsafe *(q + 4)) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
                }
                self.pos = start + 4;
                return Ok(unsafe str::from_raw(q, 4));
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
        }
        if b0 == b'f' {
            let q = unsafe (self.p + start);
            if start + 5 <= self.n && unsafe *(q + 1) == b'a' && unsafe *(q + 2) == b'l' && unsafe *(q + 3) == b's' && unsafe *(q + 4) == b'e' {
                if start + 5 < self.n && !is_delim_or_ws(unsafe *(q + 5)) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
                }
                self.pos = start + 5;
                return Ok(unsafe str::from_raw(q, 5));
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
        }
        if b0 == b'n' {
            let q = unsafe (self.p + start);
            if start + 4 <= self.n && unsafe *(q + 1) == b'u' && unsafe *(q + 2) == b'l' && unsafe *(q + 3) == b'l' {
                if start + 4 < self.n && !is_delim_or_ws(unsafe *(q + 4)) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
                }
                self.pos = start + 4;
                return Ok(unsafe str::from_raw(q, 4));
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
        }
        if b0 == b'"' || b0 == b'{' || b0 == b'[' {
            self.skip_value()?;
            let end = self.pos;
            return Ok(unsafe str::from_raw(self.p + start, end - start));
        }
        return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
    }

    /// Navigate this cursor forward along an RFC 6901 JSON Pointer (e.g. `"/users/2/name"`),
    /// skipping unmatched keys and array elements with zero DOM allocation.
    /// Returns `Ok(true)` positioned at the target value, or `Ok(false)` if the pointer does not match.
    pub fn at_pointer(self: &mut Self, ptr: str) Result<bool, tape::JsonError> {
        let pn = ptr.len();
        if pn == 0 {
            self.skip_ws();
            return Ok(self.pos < self.n);
        }
        let pp = ptr.ptr();
        if unsafe *pp != b'/' {
            return Ok(false);
        }
        let mut i: usize = 1;
        loop {
            let start = i;
            let mut has_tilde = false;
            while i < pn && unsafe *(pp + i) != b'/' {
                if unsafe *(pp + i) == b'~' {
                    has_tilde = true;
                }
                i += 1;
            }
            let raw = unsafe str::from_raw(pp + start, i - start);
            let mut unescaped = String::new();
            let tok: str = if has_tilde {
                let mut k = start;
                while k < i {
                    let c = unsafe *(pp + k);
                    if c == b'~' {
                        if k + 1 >= i {
                            return Ok(false);
                        }
                        let nxt = unsafe *(pp + k + 1);
                        if nxt == b'0' {
                            unescaped.push_byte(b'~');
                        } else if nxt == b'1' {
                            unescaped.push_byte(b'/');
                        } else {
                            return Ok(false);
                        }
                        k += 2;
                    } else {
                        unescaped.push_byte(c);
                        k += 1;
                    }
                }
                unescaped.as_str()
            } else {
                raw
            };
            self.skip_ws();
            if self.pos >= self.n {
                return Ok(false);
            }
            let b = unsafe *(self.p + self.pos);
            if b == b'{' {
                if !self.find_field(tok)? {
                    return Ok(false);
                }
            } else if b == b'[' {
                let idx = switch parse_ptr_array_idx(tok) {
                    Some(v) => v,
                    None => {
                        return Ok(false);
                    },
                };
                self.expect_structural(b'[')?;
                if self.try_consume_structural(b']') {
                    return Ok(false);
                }
                let mut cur_idx: usize = 0;
                while cur_idx < idx {
                    self.skip_value()?;
                    if !self.try_consume_structural(b',') {
                        return Ok(false);
                    }
                    cur_idx += 1;
                }
            } else {
                return Ok(false);
            }
            if i >= pn {
                break;
            }
            i += 1;
        }
        return Ok(true);
    }
}

/// Validate a strict RFC 8259 JSON number starting at `p[start..n]` and return its exclusive end offset.
pub(package) const fn scan_json_number_end(p: *const u8, start: usize, n: usize) Option<usize> {
    let mut i = start;
    if i >= n {
        return None;
    }
    if unsafe *(p + i) == b'-' {
        i += 1;
        if i >= n {
            return None;
        }
    }
    let d0 = unsafe *(p + i);
    if d0 == b'0' {
        i += 1;
    } else if d0 >= b'1' && d0 <= b'9' {
        i += 1;
        while i < n {
            let c = unsafe *(p + i);
            if c < b'0' || c > b'9' {
                break;
            }
            i += 1;
        }
    } else {
        return None;
    }
    if i < n && unsafe *(p + i) == b'.' {
        i += 1;
        if i >= n {
            return None;
        }
        let fd = unsafe *(p + i);
        if fd < b'0' || fd > b'9' {
            return None;
        }
        i += 1;
        while i < n {
            let c = unsafe *(p + i);
            if c < b'0' || c > b'9' {
                break;
            }
            i += 1;
        }
    }
    if i < n {
        let e = unsafe *(p + i);
        if e == b'e' || e == b'E' {
            i += 1;
            if i < n {
                let sgn = unsafe *(p + i);
                if sgn == b'+' || sgn == b'-' {
                    i += 1;
                }
            }
            if i >= n {
                return None;
            }
            let ed = unsafe *(p + i);
            if ed < b'0' || ed > b'9' {
                return None;
            }
            i += 1;
            while i < n {
                let c = unsafe *(p + i);
                if c < b'0' || c > b'9' {
                    break;
                }
                i += 1;
            }
        }
    }
    return Some(i);
}

const fn parse_ptr_array_idx(tok: str) Option<usize> {
    let p = tok.ptr();
    let n = tok.len();
    if n == 0 {
        return None;
    }
    let first = unsafe *p;
    if first == b'0' {
        if n == 1 {
            return Some(0usize);
        }
        return None;
    }
    if first < b'1' || first > b'9' {
        return None;
    }
    let mut acc: usize = (first - b'0') as usize;
    let mut i: usize = 1;
    while i < n {
        let b = unsafe *(p + i);
        if b < b'0' || b > b'9' {
            return None;
        }
        let d = (b - b'0') as usize;
        if acc > (usize::MAX - d) / 10 {
            return None;
        }
        acc = acc * 10 + d;
        i += 1;
    }
    return Some(acc);
}
