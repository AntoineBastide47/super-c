// Reflection-derived serialization for RFC 8259 JSON and a compact little-endian binary format.
// Structs, tuples, and enums derive `Encode` via `@derive(Encode)` or `extend T as Encode {}`;
// structs, tuples, and unit enums derive `Decode` (payload enums implement `Decode` manually).
// Supports `@reflect(rename = "...")`, `@reflect(skip)`, and `@reflect(default)`. Compile-time
// rejects `Secret<T>`, raw pointers, function pointers, and unions anywhere in the type graph.
import std::mem::endian;
import std::mem::ptr;

/// Maximum container nesting depth accepted by [`JsonReader`] and [`BinReader`] before [`WireErrorKind::DepthLimit`].
pub const MAX_DEPTH: u32 = 64;

const MAX_STRUCT_FIELDS: usize = 256;

/// Category of a JSON or binary wire decoding failure.
@derive(Copy, Eq, Format)
pub enum WireErrorKind {
    UnexpectedEof, /// input ended before completing the expected value
    InvalidSyntax, /// malformed byte or control character in input
    UnexpectedToken, /// delimiter or literal did not match expected grammar
    InvalidNumber, /// malformed or out-of-range numeric literal
    InvalidEscape, /// invalid backslash escape or unpaired `\u` surrogate
    InvalidUtf8, /// binary string payload was not valid UTF-8
    MissingField, /// required struct field was absent from JSON object
    UnknownVariant, /// enum name or discriminant index did not match any variant
    TrailingData, /// unread non-whitespace bytes remained after top-level value
    TypeMismatch, /// wire token kind did not match target type
    DepthLimit, /// nesting exceeded [`MAX_DEPTH`]
    IntegerOverflow, /// decoded integer fell outside target integer type range
}

/// Wire decoding error carrying the failure category and 0-based byte offset.
@derive(Copy, Eq, Format)
pub struct WireError {
    pub kind: WireErrorKind, /// category of decoding failure
    pub offset: usize, /// byte offset in the input where the error was detected
}

extend WireError {
    /// Construct a [`WireError`] with `kind` at byte `offset`.
    pub const fn new(kind: WireErrorKind, offset: usize) WireError {
        return WireError { kind: kind, offset: offset };
    }
}

const fn check_wire_safe<T>() {
    static_assert(Reflect::type_info::<T>().kind != TypeTag::Pointer, "raw pointers cannot be encoded or decoded via std::wire");
    static_assert(Reflect::type_info::<T>().kind != TypeTag::Function, "function pointers cannot be encoded or decoded via std::wire");
    static_assert(Reflect::type_info::<T>().kind != TypeTag::Union, "unions cannot derive std::wire codecs; implement Encode/Decode manually");
    static_assert(Reflect::type_info::<T>().name != "Secret", "Secret<T> cannot be encoded or decoded via std::wire; declassify explicitly");
}

const fn enum_has_payload<T>() bool {
    let ti = Reflect::type_info::<T>();
    for i in 0..ti.variants.len {
        if ti.variants.get(i).payload > 0 {
            return true;
        }
    }
    return false;
}

const fn hex_digit(v: u8) u8 {
    return if v < 10 {
        b'0' + v
    } else {
        b'a' + (v - 10)
    };
}

const fn parse_hex_nibble(b: u8) i32 {
    if b >= b'0' && b <= b'9' {
        return b - b'0';
    }
    if b >= b'a' && b <= b'f' {
        return (b - b'a') as i32 + 10;
    }
    if b >= b'A' && b <= b'F' {
        return (b - b'A') as i32 + 10;
    }
    return -1;
}

const fn is_json_ws(b: u8) bool {
    return b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
}

fn push_utf8_codepoint(out: &mut String, cp: u32) {
    if cp <= 0x7Fu32 {
        out.push_byte(cp as u8);
    } else if cp <= 0x7FFu32 {
        out.push_byte((0xC0u32 | cp >> 6) as u8);
        out.push_byte((0x80u32 | cp & 0x3Fu32) as u8);
    } else if cp <= 0xFFFFu32 {
        out.push_byte((0xE0u32 | cp >> 12) as u8);
        out.push_byte((0x80u32 | cp >> 6 & 0x3Fu32) as u8);
        out.push_byte((0x80u32 | cp & 0x3Fu32) as u8);
    } else {
        out.push_byte((0xF0u32 | cp >> 18) as u8);
        out.push_byte((0x80u32 | cp >> 12 & 0x3Fu32) as u8);
        out.push_byte((0x80u32 | cp >> 6 & 0x3Fu32) as u8);
        out.push_byte((0x80u32 | cp & 0x3Fu32) as u8);
    }
}

/// Incremental UTF-8 JSON encoder appending into an owned `String`.
pub struct JsonWriter {
    pub buf: String, /// accumulated UTF-8 JSON output buffer
}

extend JsonWriter {
    /// Create an empty [`JsonWriter`].
    pub fn new() JsonWriter {
        return JsonWriter { buf: String::new() };
    }

    /// Wrap an existing `String` buffer in a [`JsonWriter`].
    pub const fn from_string(buf: String) JsonWriter {
        return JsonWriter { buf: buf };
    }

    /// Consume `self` and return the accumulated JSON `String`.
    pub fn into_string(self: Self) String {
        let mut s = self;
        return replace(&mut s.buf, String::new());
    }

    /// Write JSON literal `null`.
    pub fn write_null(self: &mut Self) {
        self.buf.push_str("null");
    }

    /// Write JSON boolean literal `true` or `false`.
    pub fn write_bool(self: &mut Self, v: bool) {
        if v {
            self.buf.push_str("true");
        } else {
            self.buf.push_str("false");
        }
    }

    /// Write signed 64-bit integer `v` as a JSON number.
    pub fn write_i64(self: &mut Self, v: i64) {
        self.buf.push_i64(v);
    }

    /// Write unsigned 64-bit integer `v` as a JSON number.
    pub fn write_u64(self: &mut Self, v: u64) {
        self.buf.push_u64(v);
    }

    /// Write finite `v` as a JSON number, or `null` for NaN and ±Infinity per RFC 8259.
    pub fn write_f64(self: &mut Self, v: f64) {
        if v != v || v == 1.0 / 0.0 || v == -1.0 / 0.0 {
            self.write_null();
            return;
        }
        self.buf.push_f64(v);
    }

    /// Write `s` as a quoted and RFC 8259-escaped JSON string.
    pub fn write_str(self: &mut Self, s: str) {
        self.buf.push_byte(b'"');
        let n = s.len();
        for i in 0..n {
            let b = s.byte_at(i);
            switch b {
                b'"' => self.buf.push_str("\\\""),
                b'\\' => self.buf.push_str("\\\\"),
                0x08u8 => self.buf.push_str("\\b"),
                0x0Cu8 => self.buf.push_str("\\f"),
                b'\n' => self.buf.push_str("\\n"),
                b'\r' => self.buf.push_str("\\r"),
                b'\t' => self.buf.push_str("\\t"),
                _ => {
                    if b < 0x20u8 {
                        self.buf.push_str("\\u00");
                        self.buf.push_byte(hex_digit(b >> 4));
                        self.buf.push_byte(hex_digit(b & 0x0Fu8));
                    } else {
                        self.buf.push_byte(b);
                    }
                },
            }
        }
        self.buf.push_byte(b'"');
    }

    /// Write a single structural JSON byte (`{`, `}`, `[`, `]`, `,`, `:`).
    pub fn write_byte(self: &mut Self, b: u8) {
        self.buf.push_byte(b);
    }

    /// Write `k` as a quoted JSON object key followed by `:`.
    pub fn write_key(self: &mut Self, k: str) {
        self.write_str(k);
        self.buf.push_byte(b':');
    }
}

/// Zero-copy streaming RFC 8259 JSON parser over a borrowed UTF-8 `str`.
pub struct JsonReader<'a> {
    src: str<'a>,
    pos: usize,
    depth: u32,
}

extend<'a> JsonReader<'a> {
    /// Construct a [`JsonReader`] positioned at byte `0` of `src`.
    pub const fn new(src: str<'a>) JsonReader<'a> {
        return JsonReader { src: src, pos: 0, depth: 0 };
    }

    /// Return the current byte offset into the input slice.
    pub const fn offset(self: &Self) usize {
        return self.pos;
    }

    /// Advance past any ASCII JSON whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`).
    pub const fn skip_ws(self: &mut Self) {
        let n = self.src.len();
        while self.pos < n && is_json_ws(self.src.byte_at(self.pos)) {
            self.pos += 1;
        }
    }

    /// Skip whitespace and return the next byte without consuming it, or `None` at EOF.
    pub const fn peek(self: &mut Self) Option<u8> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return None;
        }
        return Some(self.src.byte_at(self.pos));
    }

    /// Skip whitespace and consume exact byte `want`.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::UnexpectedToken`].
    pub const fn expect_byte(self: &mut Self, want: u8) Result<Unit, WireError> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        if self.src.byte_at(self.pos) != want {
            return Err(WireError::new(WireErrorKind::UnexpectedToken, self.pos));
        }
        self.pos += 1;
        return Ok(Unit {});
    }

    /// Verify that only whitespace remains before the end of input.
    ///
    /// Errors: returns [`WireErrorKind::TrailingData`] if non-whitespace bytes remain.
    pub const fn expect_eof(self: &mut Self) Result<Unit, WireError> {
        self.skip_ws();
        if self.pos != self.src.len() {
            return Err(WireError::new(WireErrorKind::TrailingData, self.pos));
        }
        return Ok(Unit {});
    }

    const fn enter(self: &mut Self) Result<Unit, WireError> {
        if self.depth >= MAX_DEPTH {
            return Err(WireError::new(WireErrorKind::DepthLimit, self.pos));
        }
        self.depth += 1;
        return Ok(Unit {});
    }

    const fn leave(self: &mut Self) {
        if self.depth > 0 {
            self.depth -= 1;
        }
    }

    const fn expect_lit(self: &mut Self, lit: str) Result<Unit, WireError> {
        self.skip_ws();
        let start = self.pos;
        let n = lit.len();
        if self.pos + n > self.src.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        for i in 0..n {
            if self.src.byte_at(self.pos + i) != lit.byte_at(i) {
                return Err(WireError::new(WireErrorKind::UnexpectedToken, start));
            }
        }
        self.pos += n;
        return Ok(Unit {});
    }

    /// Consume JSON `null` if next after whitespace and return `true`; otherwise leave position unchanged.
    pub const fn try_read_null(self: &mut Self) bool {
        self.skip_ws();
        if self.pos + 4 <= self.src.len() && self.src.slice(self.pos, self.pos + 4) == "null" {
            self.pos += 4;
            return true;
        }
        return false;
    }

    /// Parse a JSON boolean (`true` or `false`).
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`], [`WireErrorKind::UnexpectedToken`], or [`WireErrorKind::TypeMismatch`].
    pub const fn read_bool(self: &mut Self) Result<bool, WireError> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        let b = self.src.byte_at(self.pos);
        if b == b't' {
            self.expect_lit("true")?;
            return Ok(true);
        }
        if b == b'f' {
            self.expect_lit("false")?;
            return Ok(false);
        }
        return Err(WireError::new(WireErrorKind::TypeMismatch, self.pos));
    }

    const fn scan_number_slice(self: &mut Self) Result<(usize, usize), WireError> {
        self.skip_ws();
        let start = self.pos;
        let n = self.src.len();
        if start >= n {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        if self.src.byte_at(self.pos) == b'-' {
            self.pos += 1;
        }
        if self.pos >= n {
            return Err(WireError::new(WireErrorKind::InvalidNumber, start));
        }
        let d0 = self.src.byte_at(self.pos);
        if d0 == b'0' {
            self.pos += 1;
        } else if d0 >= b'1' && d0 <= b'9' {
            self.pos += 1;
            while self.pos < n && self.src.byte_at(self.pos) >= b'0' && self.src.byte_at(self.pos) <= b'9' {
                self.pos += 1;
            }
        } else {
            return Err(WireError::new(WireErrorKind::InvalidNumber, start));
        }
        if self.pos < n && self.src.byte_at(self.pos) == b'.' {
            self.pos += 1;
            let fstart = self.pos;
            while self.pos < n && self.src.byte_at(self.pos) >= b'0' && self.src.byte_at(self.pos) <= b'9' {
                self.pos += 1;
            }
            if self.pos == fstart {
                return Err(WireError::new(WireErrorKind::InvalidNumber, start));
            }
        }
        if self.pos < n && (self.src.byte_at(self.pos) == b'e' || self.src.byte_at(self.pos) == b'E') {
            self.pos += 1;
            if self.pos < n && (self.src.byte_at(self.pos) == b'+' || self.src.byte_at(self.pos) == b'-') {
                self.pos += 1;
            }
            let estart = self.pos;
            while self.pos < n && self.src.byte_at(self.pos) >= b'0' && self.src.byte_at(self.pos) <= b'9' {
                self.pos += 1;
            }
            if self.pos == estart {
                return Err(WireError::new(WireErrorKind::InvalidNumber, start));
            }
        }
        return Ok((start, self.pos));
    }

    /// Parse a signed 64-bit JSON integer.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    pub const fn read_i64(self: &mut Self) Result<i64, WireError> {
        let (s, e) = self.scan_number_slice()?;
        let tok = self.src.slice(s, e);
        return switch tok.parse_i64() {
            Some(v) => Ok(v),
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    /// Parse an unsigned 64-bit JSON integer.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    pub const fn read_u64(self: &mut Self) Result<u64, WireError> {
        let (s, e) = self.scan_number_slice()?;
        let tok = self.src.slice(s, e);
        return switch tok.parse_u64() {
            Some(v) => Ok(v),
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    /// Parse a 64-bit JSON floating-point number.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    pub fn read_f64(self: &mut Self) Result<f64, WireError> {
        let (s, e) = self.scan_number_slice()?;
        let tok = self.src.slice(s, e);
        return switch tok.parse_f64() {
            Some(v) => Ok(v),
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    /// Parse a 32-bit JSON floating-point number.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    pub fn read_f32(self: &mut Self) Result<f32, WireError> {
        let (s, e) = self.scan_number_slice()?;
        let tok = self.src.slice(s, e);
        return switch tok.parse_f32() {
            Some(v) => Ok(v),
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    const fn read_hex4(self: &mut Self) Result<u32, WireError> {
        let start = self.pos;
        if self.pos + 4 > self.src.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        let mut val: u32 = 0;
        for i in 0usize..4usize {
            let d = parse_hex_nibble(self.src.byte_at(self.pos + i));
            if d < 0 {
                return Err(WireError::new(WireErrorKind::InvalidEscape, start + i));
            }
            val = val << 4 | d as u32;
        }
        self.pos += 4;
        return Ok(val);
    }

    /// Parse and unescape a JSON string (including `\uHHHH` surrogate pairs).
    ///
    /// Errors: returns [`WireError`] on EOF, type mismatch, unescaped control bytes, or invalid escapes.
    pub fn read_string(self: &mut Self) Result<String, WireError> {
        self.skip_ws();
        let n = self.src.len();
        if self.pos >= n {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        if self.src.byte_at(self.pos) != b'"' {
            return Err(WireError::new(WireErrorKind::TypeMismatch, self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < n {
            let b = self.src.byte_at(self.pos);
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20u8 {
                return Err(WireError::new(WireErrorKind::InvalidSyntax, self.pos));
            }
            if b != b'\\' {
                out.push_byte(b);
                self.pos += 1;
                continue;
            }
            self.pos += 1;
            if self.pos >= n {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            }
            let esc = self.src.byte_at(self.pos);
            self.pos += 1;
            switch esc {
                b'"' => out.push_byte(b'"'),
                b'\\' => out.push_byte(b'\\'),
                b'/' => out.push_byte(b'/'),
                b'b' => out.push_byte(0x08u8),
                b'f' => out.push_byte(0x0Cu8),
                b'n' => out.push_byte(b'\n'),
                b'r' => out.push_byte(b'\r'),
                b't' => out.push_byte(b'\t'),
                b'u' => {
                    let u1 = self.read_hex4()?;
                    if u1 >= 0xD800u32 && u1 <= 0xDBFFu32 {
                        if self.pos + 2 > n || self.src.byte_at(self.pos) != b'\\' || self.src.byte_at(self.pos + 1) != b'u' {
                            return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
                        }
                        self.pos += 2;
                        let u2 = self.read_hex4()?;
                        if u2 < 0xDC00u32 || u2 > 0xDFFFu32 {
                            return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
                        }
                        let cp = 0x10000u32 + (u1 - 0xD800u32 << 10) + (u2 - 0xDC00u32);
                        push_utf8_codepoint(&mut out, cp);
                    } else if u1 >= 0xDC00u32 && u1 <= 0xDFFFu32 {
                        return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
                    } else {
                        push_utf8_codepoint(&mut out, u1);
                    }
                },
                _ => {
                    return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos - 1));
                },
            }
        }
        return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
    }

    /// Discard one well-formed JSON value while enforcing [`MAX_DEPTH`].
    ///
    /// Errors: returns [`WireError`] on syntax errors, unexpected EOF, or nesting past [`MAX_DEPTH`].
    pub fn skip_value(self: &mut Self) Result<Unit, WireError> {
        let b = switch self.peek() {
            Some(c) => c,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        if b == b'"' {
            let _ = self.read_string()?;
            return Ok(Unit {});
        }
        if b == b't' {
            self.expect_lit("true")?;
            return Ok(Unit {});
        }
        if b == b'f' {
            self.expect_lit("false")?;
            return Ok(Unit {});
        }
        if b == b'n' {
            self.expect_lit("null")?;
            return Ok(Unit {});
        }
        if b == b'[' {
            self.enter()?;
            self.pos += 1;
            if self.peek() == Some(b']') {
                self.pos += 1;
                self.leave();
                return Ok(Unit {});
            }
            loop {
                if let Err(e) = self.skip_value() {
                    self.leave();
                    return Err(e);
                }
                let next = self.peek();
                if next == Some(b',') {
                    self.pos += 1;
                    continue;
                }
                if next == Some(b']') {
                    self.pos += 1;
                    self.leave();
                    return Ok(Unit {});
                }
                self.leave();
                return Err(WireError::new(WireErrorKind::UnexpectedToken, self.pos));
            }
        }
        if b == b'{' {
            self.enter()?;
            self.pos += 1;
            if self.peek() == Some(b'}') {
                self.pos += 1;
                self.leave();
                return Ok(Unit {});
            }
            loop {
                if let Err(e) = self.read_string() {
                    self.leave();
                    return Err(e);
                }
                if let Err(e) = self.expect_byte(b':') {
                    self.leave();
                    return Err(e);
                }
                if let Err(e) = self.skip_value() {
                    self.leave();
                    return Err(e);
                }
                let next = self.peek();
                if next == Some(b',') {
                    self.pos += 1;
                    continue;
                }
                if next == Some(b'}') {
                    self.pos += 1;
                    self.leave();
                    return Ok(Unit {});
                }
                self.leave();
                return Err(WireError::new(WireErrorKind::UnexpectedToken, self.pos));
            }
        }
        let _ = self.scan_number_slice()?;
        return Ok(Unit {});
    }
}

/// Compact little-endian binary wire encoder writing into an owned `Vector<u8>`.
pub struct BinWriter {
    pub buf: Vector<u8>, /// accumulated encoded byte buffer
}

extend BinWriter {
    /// Create an empty [`BinWriter`].
    pub fn new() BinWriter {
        return BinWriter { buf: Vector::<u8>::new() };
    }

    /// Wrap an existing `Vector<u8>` buffer in a [`BinWriter`].
    pub const fn from_vec(buf: Vector<u8>) BinWriter {
        return BinWriter { buf: buf };
    }

    /// Consume `self` and return the accumulated encoded bytes.
    pub fn into_bytes(self: Self) Vector<u8> {
        let mut s = self;
        return replace(&mut s.buf, Vector::<u8>::new());
    }

    /// Append one unsigned byte `v`.
    pub fn write_u8(self: &mut Self, v: u8) {
        self.buf.push(v);
    }

    /// Append boolean `v` encoded as `1u8` (`true`) or `0u8` (`false`).
    pub fn write_bool(self: &mut Self, v: bool) {
        self.buf.push(
            if v {
                1u8
            } else {
                0u8
            },
        );
    }

    /// Append `v` in little-endian byte order.
    pub fn write_u16(self: &mut Self, v: u16) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_u32(self: &mut Self, v: u32) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_u64(self: &mut Self, v: u64) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append signed byte `v`.
    pub fn write_i8(self: &mut Self, v: i8) {
        self.buf.push(v as u8);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_i16(self: &mut Self, v: i16) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_i32(self: &mut Self, v: i32) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_i64(self: &mut Self, v: i64) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append IEEE-754 `f32` `v` in little-endian byte order.
    pub fn write_f32(self: &mut Self, v: f32) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append IEEE-754 `f64` `v` in little-endian byte order.
    pub fn write_f64(self: &mut Self, v: f64) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append a little-endian `u64` byte length followed by the raw UTF-8 bytes of `s`.
    pub fn write_str(self: &mut Self, s: str) {
        self.write_u64(s.len() as u64);
        if s.len() > 0 {
            self.buf.extend_from_slice(unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() });
        }
    }
}

/// Bounds-checked streaming binary wire decoder over a borrowed byte slice.
pub struct BinReader<'a> {
    data: Slice<'a, u8>,
    pos: usize,
    depth: u32,
}

extend<'a> BinReader<'a> {
    /// Construct a [`BinReader`] positioned at byte `0` of `data`.
    pub const fn new(data: Slice<'a, u8>) BinReader<'a> {
        return BinReader { data: data, pos: 0, depth: 0 };
    }

    /// Return the current byte offset into `data`.
    pub const fn offset(self: &Self) usize {
        return self.pos;
    }

    /// Return the number of unread bytes remaining.
    pub const fn remaining(self: &Self) usize {
        return self.data.len() - self.pos;
    }

    /// Verify all input bytes were consumed.
    ///
    /// Errors: returns [`WireErrorKind::TrailingData`] if unread bytes remain.
    pub const fn expect_eof(self: &Self) Result<Unit, WireError> {
        if self.pos != self.data.len() {
            return Err(WireError::new(WireErrorKind::TrailingData, self.pos));
        }
        return Ok(Unit {});
    }

    const fn enter(self: &mut Self) Result<Unit, WireError> {
        if self.depth >= MAX_DEPTH {
            return Err(WireError::new(WireErrorKind::DepthLimit, self.pos));
        }
        self.depth += 1;
        return Ok(Unit {});
    }

    const fn leave(self: &mut Self) {
        if self.depth > 0 {
            self.depth -= 1;
        }
    }

    /// Read one unsigned byte.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] at end of input.
    pub const fn read_u8(self: &mut Self) Result<u8, WireError> {
        if self.pos >= self.data.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        let v = self.data[self.pos];
        self.pos += 1;
        return Ok(v);
    }

    /// Read a boolean byte (`0` -> `false`, `1` -> `true`).
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidSyntax`] for bytes `> 1`.
    pub const fn read_bool(self: &mut Self) Result<bool, WireError> {
        let start = self.pos;
        let b = self.read_u8()?;
        if b == 0 {
            return Ok(false);
        }
        if b == 1 {
            return Ok(true);
        }
        return Err(WireError::new(WireErrorKind::InvalidSyntax, start));
    }

    /// Read a little-endian `u16` (`UnexpectedEof` if fewer than 2 bytes remain).
    pub const fn read_u16(self: &mut Self) Result<u16, WireError> {
        let v = switch endian::try_read_le::<u16>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 2;
        return Ok(v);
    }

    /// Read a little-endian `u32` (`UnexpectedEof` if fewer than 4 bytes remain).
    pub const fn read_u32(self: &mut Self) Result<u32, WireError> {
        let v = switch endian::try_read_le::<u32>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 4;
        return Ok(v);
    }

    /// Read a little-endian `u64` (`UnexpectedEof` if fewer than 8 bytes remain).
    pub const fn read_u64(self: &mut Self) Result<u64, WireError> {
        let v = switch endian::try_read_le::<u64>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 8;
        return Ok(v);
    }

    /// Read a signed byte (`UnexpectedEof` if no bytes remain).
    pub const fn read_i8(self: &mut Self) Result<i8, WireError> {
        let v = self.read_u8()?;
        return Ok(v as i8);
    }

    /// Read a little-endian `i16` (`UnexpectedEof` if fewer than 2 bytes remain).
    pub const fn read_i16(self: &mut Self) Result<i16, WireError> {
        let v = switch endian::try_read_le::<i16>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 2;
        return Ok(v);
    }

    /// Read a little-endian `i32` (`UnexpectedEof` if fewer than 4 bytes remain).
    pub const fn read_i32(self: &mut Self) Result<i32, WireError> {
        let v = switch endian::try_read_le::<i32>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 4;
        return Ok(v);
    }

    /// Read a little-endian `i64` (`UnexpectedEof` if fewer than 8 bytes remain).
    pub const fn read_i64(self: &mut Self) Result<i64, WireError> {
        let v = switch endian::try_read_le::<i64>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 8;
        return Ok(v);
    }

    /// Read a little-endian `f32` (`UnexpectedEof` if fewer than 4 bytes remain).
    pub const fn read_f32(self: &mut Self) Result<f32, WireError> {
        let v = switch endian::try_read_le::<f32>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 4;
        return Ok(v);
    }

    /// Read a little-endian `f64` (`UnexpectedEof` if fewer than 8 bytes remain).
    pub const fn read_f64(self: &mut Self) Result<f64, WireError> {
        let v = switch endian::try_read_le::<f64>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 8;
        return Ok(v);
    }

    /// Read a `u64`-length-prefixed UTF-8 string.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] on truncation or [`WireErrorKind::InvalidUtf8`] on invalid bytes.
    pub fn read_string(self: &mut Self) Result<String, WireError> {
        let start = self.pos;
        let len_u64 = self.read_u64()?;
        if len_u64 > self.remaining() as u64 {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        let n = len_u64 as usize;
        let bytes = self.data[self.pos..self.pos + n];
        let s = unsafe str::from_raw(bytes.as_ptr(), n);
        if !s.is_valid_utf8() {
            return Err(WireError::new(WireErrorKind::InvalidUtf8, self.pos));
        }
        self.pos += n;
        return Ok(String::from_str(s));
    }
}

/// Structural serializer for JSON and compact little-endian binary wire formats.
///
/// Note: default methods derive encoding for structs, tuples, and enums via compile-time
/// reflection (`@derive(Encode)` or `extend T as Encode {}`), rejecting `Secret<T>`, pointers,
/// and unions at compile time.
pub interface Encode {
    /// Encode `self` as JSON into `w`.
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        reflect_encode_json(self, w);
    }

    /// Encode `self` in little-endian binary format into `w`.
    fn encode_bin(self: &Self, w: &mut BinWriter) {
        reflect_encode_bin(self, w);
    }
}

/// Structural deserializer for JSON and compact little-endian binary wire formats.
///
/// Note: default methods derive decoding for structs (up to 256 fields), tuples, and unit enums
/// (`@derive(Decode)` or `extend T as Decode {}`); payload enums implement `Decode` manually.
pub interface Decode {
    /// Decode `Self` from JSON reader `r`.
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return reflect_decode_json::<Self>(r);
    }

    /// Decode `Self` from binary reader `r`.
    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return reflect_decode_bin::<Self>(r);
    }
}

fn encode_json_field<V: Encode>(v: &V, w: &mut JsonWriter) {
    v.encode_json(w);
}

fn encode_bin_field<V: Encode>(v: &V, w: &mut BinWriter) {
    v.encode_bin(w);
}

fn decode_json_into<'a, V: Decode>(dst: &mut V, r: &mut JsonReader<'a>) Result<Unit, WireError> {
    let val = V::decode_json(r)?;
    unsafe ptr::write_unaligned::<V>((dst as *mut V) as *mut u8, val);
    return Ok(Unit {});
}

fn decode_bin_into<'a, V: Decode>(dst: &mut V, r: &mut BinReader<'a>) Result<Unit, WireError> {
    let val = V::decode_bin(r)?;
    unsafe ptr::write_unaligned::<V>((dst as *mut V) as *mut u8, val);
    return Ok(Unit {});
}

fn default_into<V: Default>(dst: &mut V) {
    let val = V::default();
    unsafe ptr::write_unaligned::<V>((dst as *mut V) as *mut u8, val);
}

const fn drop_in_place<V>(dst: &mut V) {
    let _ = unsafe ptr::read_unaligned::<V>((dst as *const V) as *const u8);
}

// 256-bit initialization mask tracking which reflected struct fields have been decoded (1 bit per field).
// Guarantees partial-failure cleanup drops only initialized slots without double-dropping duplicates.
struct FieldBits {
    w: [u64; 4], // little-endian word array supporting up to `MAX_STRUCT_FIELDS` (256) fields
}

extend FieldBits {
    const fn new() FieldBits {
        return FieldBits { w: [0u64, 0u64, 0u64, 0u64] };
    }

    const fn get(self: &Self, idx: usize) bool {
        return (self.w[idx >> 6] & 1u64 << (idx & 63) as u64) != 0;
    }

    const fn set(self: &mut Self, idx: usize) {
        self.w[idx >> 6] |= 1u64 << (idx & 63) as u64;
    }

    const fn clear(self: &mut Self, idx: usize) {
        self.w[idx >> 6] &= ~(1u64 << (idx & 63) as u64);
    }
}

fn drop_marked_fields<T>(u: &mut Uninit<T>, bits: &FieldBits) {
    inline for f in Reflect::fields(&mut unsafe u.value) {
        if bits.get(f.index) {
            drop_in_place(&mut f.value);
        }
    }
}

fn drop_prefix_fields<T>(u: &mut Uninit<T>, count: usize) {
    inline for f in Reflect::fields(&mut unsafe u.value) {
        if f.index < count {
            drop_in_place(&mut f.value);
        }
    }
}

/// Encode any reflectable struct, tuple, or enum `v` into `w` as JSON.
pub fn reflect_encode_json<T>(v: &T, w: &mut JsonWriter) {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        inline for var in Reflect::variants(v) {
            if var.is_active {
                let vname = if var.has_meta("rename") {
                    var.meta_str("rename")
                } else {
                    var.name
                };
                if var.payload == 0 {
                    w.write_str(vname);
                } else if var.payload == 1 {
                    w.write_byte(b'{');
                    w.write_key(vname);
                    inline for p in Reflect::payloads(var) {
                        encode_json_field(&p.value, w);
                    }
                    w.write_byte(b'}');
                } else {
                    w.write_byte(b'{');
                    w.write_key(vname);
                    w.write_byte(b'[');
                    inline for p in Reflect::payloads(var) {
                        if p.index > 0 {
                            w.write_byte(b',');
                        }
                        encode_json_field(&p.value, w);
                    }
                    w.write_byte(b']');
                    w.write_byte(b'}');
                }
            }
        }
        return;
    }
    if ti.kind == TypeTag::Tuple {
        w.write_byte(b'[');
        inline for f in Reflect::fields(v) {
            if f.index > 0 {
                w.write_byte(b',');
            }
            encode_json_field(&f.value, w);
        }
        w.write_byte(b']');
        return;
    }
    w.write_byte(b'{');
    let mut first = true;
    inline for f in Reflect::fields(v) {
        if !f.has_meta("skip") {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            w.write_key(fname);
            encode_json_field(&f.value, w);
        }
    }
    w.write_byte(b'}');
}

/// Encode any reflectable struct, tuple, or enum `v` into `w` in binary wire format.
pub fn reflect_encode_bin<T>(v: &T, w: &mut BinWriter) {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        inline for var in Reflect::variants(v) {
            if var.is_active {
                w.write_u32(var.index as u32);
                inline for p in Reflect::payloads(var) {
                    encode_bin_field(&p.value, w);
                }
            }
        }
        return;
    }
    inline for f in Reflect::fields(v) {
        if !f.has_meta("skip") {
            encode_bin_field(&f.value, w);
        }
    }
}

fn write_unit_enum_tag<T>(u: &mut Uninit<T>, tag: i32) {
    let sz = Reflect::type_info::<T>().size;
    let p = ((&mut unsafe u.value) as *mut T) as *mut u8;
    if sz == 1 {
        unsafe ptr::write_unaligned::<u8>(p, tag as u8);
    } else if sz == 2 {
        unsafe ptr::write_unaligned::<i16>(p, tag as i16);
    } else if sz == 4 {
        unsafe ptr::write_unaligned::<i32>(p, tag);
    } else {
        unsafe ptr::write_unaligned::<i64>(p, tag);
    }
}

/// Decode any reflectable struct (up to 256 fields), tuple, or unit enum from JSON reader `r`.
///
/// Errors: returns [`WireError`] and drops all partially initialized fields on failure.
pub fn reflect_decode_json<'a, T>(r: &mut JsonReader<'a>) Result<T, WireError> {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        // Unit enum: decode variant name string and write the matching discriminant tag.
        static_assert(!enum_has_payload::<T>(), "derived Decode covers structs, tuples, and unit enums; implement Decode manually for payload enums");
        let start = r.offset();
        let name = r.read_string()?;
        let mut out = Uninit::<T> { none: 0 };
        let mut matched = false;
        inline for var in Reflect::variants(&unsafe out.value) {
            let vname = if var.has_meta("rename") {
                var.meta_str("rename")
            } else {
                var.name
            };
            if !matched && name.as_str() == vname {
                write_unit_enum_tag(&mut out, var.tag);
                matched = true;
            }
        }
        if !matched {
            return Err(WireError::new(WireErrorKind::UnknownVariant, start));
        }
        return Ok(unsafe out.value);
    }
    if ti.kind == TypeTag::Tuple {
        // Tuple: decode positional JSON array elements, dropping the initialized prefix on error.
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        let mut out = Uninit::<T> { none: 0 };
        let mut init: usize = 0;
        let mut failed: Option<WireError> = None;
        inline for f in Reflect::fields(&mut unsafe out.value) {
            if failed.is_none() {
                if f.index > 0 {
                    if let Err(e) = r.expect_byte(b',') {
                        failed = Some(e);
                    }
                }
                if failed.is_none() {
                    switch decode_json_into(&mut f.value, r) {
                        Ok(_) => init += 1,
                        Err(e) => failed = Some(e),
                    }
                }
            }
        }
        if let Some(e) = failed {
            drop_prefix_fields(&mut out, init);
            r.leave();
            return Err(e);
        }
        if let Err(e) = r.expect_byte(b']') {
            drop_prefix_fields(&mut out, init);
            r.leave();
            return Err(e);
        }
        r.leave();
        return Ok(unsafe out.value);
    }
    // Struct: parse key-value pairs into `Uninit<T>`, tracking initialized slots in `bits` so
    // duplicate keys drop prior values and any error/missing field rolls back cleanly.
    static_assert(Reflect::type_info::<T>().fields.len <= MAX_STRUCT_FIELDS, "derived Decode supports structs with at most 256 fields");
    r.enter()?;
    if let Err(e) = r.expect_byte(b'{') {
        r.leave();
        return Err(e);
    }
    let mut out = Uninit::<T> { none: 0 };
    let mut bits = FieldBits::new();
    let mut failed: Option<WireError> = None;
    if r.peek() == Some(b'}') {
        let _ = r.expect_byte(b'}');
    } else {
        loop {
            let key = switch r.read_string() {
                Ok(k) => k,
                Err(e) => {
                    failed = Some(e);
                    break;
                },
            };
            if let Err(e) = r.expect_byte(b':') {
                failed = Some(e);
                break;
            }
            let mut matched = false;
            inline for f in Reflect::fields(&mut unsafe out.value) {
                if !f.has_meta("skip") {
                    let fname = if f.has_meta("rename") {
                        f.meta_str("rename")
                    } else {
                        f.name
                    };
                    if !matched && key.as_str() == fname {
                        matched = true;
                        if bits.get(f.index) {
                            drop_in_place(&mut f.value);
                            bits.clear(f.index);
                        }
                        switch decode_json_into(&mut f.value, r) {
                            Ok(_) => bits.set(f.index),
                            Err(e) => failed = Some(e),
                        }
                    }
                }
            }
            if failed.is_some() {
                break;
            }
            if !matched {
                if let Err(e) = r.skip_value() {
                    failed = Some(e);
                    break;
                }
            }
            let next = r.peek();
            if next == Some(b',') {
                let _ = r.expect_byte(b',');
                continue;
            }
            if next == Some(b'}') {
                let _ = r.expect_byte(b'}');
                break;
            }
            failed = Some(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
            break;
        }
    }
    if let Some(e) = failed {
        drop_marked_fields(&mut out, &bits);
        r.leave();
        return Err(e);
    }
    // Populate `@skip`/`@default` omitted fields; fail if any required field was absent.
    let mut missing = false;
    inline for f in Reflect::fields(&mut unsafe out.value) {
        if f.has_meta("skip") {
            if !missing && !bits.get(f.index) {
                default_into(&mut f.value);
                bits.set(f.index);
            }
        } else if f.has_meta("default") {
            if !missing && !bits.get(f.index) {
                default_into(&mut f.value);
                bits.set(f.index);
            }
        } else {
            if !missing && !bits.get(f.index) {
                missing = true;
            }
        }
    }
    if missing {
        drop_marked_fields(&mut out, &bits);
        r.leave();
        return Err(WireError::new(WireErrorKind::MissingField, r.offset()));
    }
    r.leave();
    return Ok(unsafe out.value);
}

/// Decode any reflectable struct (up to 256 fields), tuple, or unit enum from binary reader `r`.
///
/// Errors: returns [`WireError`] and drops all partially initialized fields on failure.
pub fn reflect_decode_bin<'a, T>(r: &mut BinReader<'a>) Result<T, WireError> {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        // Unit enum: read the u32 variant index and store its matching discriminant tag.
        static_assert(!enum_has_payload::<T>(), "derived Decode covers structs, tuples, and unit enums; implement Decode manually for payload enums");
        let start = r.offset();
        let idx = r.read_u32()?;
        let mut out = Uninit::<T> { none: 0 };
        let mut matched = false;
        inline for var in Reflect::variants(&unsafe out.value) {
            if !matched && var.index as u32 == idx {
                write_unit_enum_tag(&mut out, var.tag);
                matched = true;
            }
        }
        if !matched {
            return Err(WireError::new(WireErrorKind::UnknownVariant, start));
        }
        return Ok(unsafe out.value);
    }
    r.enter()?;
    let mut out = Uninit::<T> { none: 0 };
    let mut bits = FieldBits::new();
    let mut failed: Option<WireError> = None;
    // Struct/tuple: decode fields sequentially in declaration order, dropping initialized slots on error.
    static_assert(Reflect::type_info::<T>().fields.len <= MAX_STRUCT_FIELDS, "derived Decode supports structs with at most 256 fields");
    inline for f in Reflect::fields(&mut unsafe out.value) {
        if failed.is_none() {
            if f.has_meta("skip") {
                default_into(&mut f.value);
                bits.set(f.index);
            } else {
                switch decode_bin_into(&mut f.value, r) {
                    Ok(_) => bits.set(f.index),
                    Err(e) => failed = Some(e),
                }
            }
        }
    }
    if let Some(e) = failed {
        drop_marked_fields(&mut out, &bits);
        r.leave();
        return Err(e);
    }
    r.leave();
    return Ok(unsafe out.value);
}

extend bool as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_bool(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_bool(*self);
    }
}

extend bool as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_bool();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_bool();
    }
}

extend i8 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i8(*self);
    }
}

extend i8 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < i8::MIN as i64 || v > i8::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as i8);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i8();
    }
}

extend i16 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i16(*self);
    }
}

extend i16 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < i16::MIN as i64 || v > i16::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as i16);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i16();
    }
}

extend i32 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i32(*self);
    }
}

extend i32 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < i32::MIN as i64 || v > i32::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as i32);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i32();
    }
}

extend i64 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i64(*self);
    }
}

extend i64 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_i64();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i64();
    }
}

extend isize as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64((*self) as i64);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i64((*self) as i64);
    }
}

extend isize as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < isize::MIN as i64 || v > isize::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as isize);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < isize::MIN as i64 || v > isize::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as isize);
    }
}

extend u8 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u8(*self);
    }
}

extend u8 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > u8::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as u8);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u8();
    }
}

extend u16 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u16(*self);
    }
}

extend u16 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > u16::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as u16);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u16();
    }
}

extend u32 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u32(*self);
    }
}

extend u32 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > u32::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as u32);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u32();
    }
}

extend u64 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(*self);
    }
}

extend u64 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_u64();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u64();
    }
}

extend usize as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64((*self) as u64);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64((*self) as u64);
    }
}

extend usize as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > usize::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as usize);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > usize::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as usize);
    }
}

extend f32 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_f64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_f32(*self);
    }
}

extend f32 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_f32();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_f32();
    }
}

extend f64 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_f64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_f64(*self);
    }
}

extend f64 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_f64();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_f64();
    }
}

extend str as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_str(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_str(*self);
    }
}

extend String as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_str(self.as_str());
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_str(self.as_str());
    }
}

extend String as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_string();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_string();
    }
}

extend<T: Encode> Option<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        switch self {
            Some(v) => v.encode_json(w),
            None => w.write_null(),
        }
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        switch self {
            Some(v) => {
                w.write_u8(1);
                v.encode_bin(w);
            },
            None => w.write_u8(0),
        }
    }
}

extend<T: Decode> Option<T> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        if r.try_read_null() {
            return Ok(Option::<T>::None);
        }
        let v = T::decode_json(r)?;
        return Ok(Some(v));
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let tag = r.read_u8()?;
        if tag == 0 {
            return Ok(Option::<T>::None);
        }
        if tag == 1 {
            let v = T::decode_bin(r)?;
            return Ok(Some(v));
        }
        return Err(WireError::new(WireErrorKind::UnknownVariant, start));
    }
}

extend<T: Encode, E: Encode> Result<T, E> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        switch self {
            Ok(v) => {
                w.write_key("Ok");
                v.encode_json(w);
            },
            Err(e) => {
                w.write_key("Err");
                e.encode_json(w);
            },
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        switch self {
            Ok(v) => {
                w.write_u8(0);
                v.encode_bin(w);
            },
            Err(e) => {
                w.write_u8(1);
                e.encode_bin(w);
            },
        }
    }
}

extend<T: Decode, E: Decode> Result<T, E> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'{') {
            r.leave();
            return Err(e);
        }
        let kstart = r.offset();
        let key = switch r.read_string() {
            Ok(k) => k,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if let Err(e) = r.expect_byte(b':') {
            r.leave();
            return Err(e);
        }
        if key.as_str() == "Ok" {
            let v = switch T::decode_json(r) {
                Ok(x) => x,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if let Err(e) = r.expect_byte(b'}') {
                r.leave();
                return Err(e);
            }
            r.leave();
            return Ok(Result::<T, E>::Ok(v));
        }
        if key.as_str() == "Err" {
            let ev = switch E::decode_json(r) {
                Ok(x) => x,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if let Err(e) = r.expect_byte(b'}') {
                r.leave();
                return Err(e);
            }
            r.leave();
            return Ok(Result::<T, E>::Err(ev));
        }
        r.leave();
        return Err(WireError::new(WireErrorKind::UnknownVariant, kstart));
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let tag = r.read_u8()?;
        if tag == 0 {
            let v = T::decode_bin(r)?;
            return Ok(Result::<T, E>::Ok(v));
        }
        if tag == 1 {
            let ev = E::decode_bin(r)?;
            return Ok(Result::<T, E>::Err(ev));
        }
        return Err(WireError::new(WireErrorKind::UnknownVariant, start));
    }
}

extend<T: Encode> Box<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        (**self).encode_json(w);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        (**self).encode_bin(w);
    }
}

extend<T: Decode> Box<T> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let v = T::decode_json(r)?;
        return Ok(Box::new(v));
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let v = T::decode_bin(r)?;
        return Ok(Box::new(v));
    }
}

extend<T: Encode> Slice<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'[');
        for i in 0..self.len() {
            if i > 0 {
                w.write_byte(b',');
            }
            self[i].encode_json(w);
        }
        w.write_byte(b']');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        for i in 0..self.len() {
            self[i].encode_bin(w);
        }
    }
}

extend<T: Encode> Vector<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        self.as_slice().encode_json(w);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        self.as_slice().encode_bin(w);
    }
}

extend<T: Decode> Vector<T> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        let mut out = Vector::<T>::new();
        if r.peek() == Some(b']') {
            let _ = r.expect_byte(b']');
            r.leave();
            return Ok(out);
        }
        loop {
            let elem = switch T::decode_json(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.push(elem);
            let next = r.peek();
            if next == Some(b',') {
                let _ = r.expect_byte(b',');
                continue;
            }
            if next == Some(b']') {
                let _ = r.expect_byte(b']');
                r.leave();
                return Ok(out);
            }
            r.leave();
            return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
        }
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let start = r.offset();
        let count_u64 = switch r.read_u64() {
            Ok(n) => n,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if count_u64 > usize::MAX as u64 {
            r.leave();
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        let n = count_u64 as usize;
        let mut out = Vector::<T>::new();
        for _ in 0..n {
            let elem = switch T::decode_bin(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.push(elem);
        }
        r.leave();
        return Ok(out);
    }
}

extend<T: Encode, const N: usize> Array<T, N> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'[');
        for i in 0..N {
            if i > 0 {
                w.write_byte(b',');
            }
            self[i].encode_json(w);
        }
        w.write_byte(b']');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        for i in 0..N {
            self[i].encode_bin(w);
        }
    }
}

extend<T: Decode, const N: usize> Array<T, N> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        let mut raw = Uninit::<Array<T, N>> { none: 0 };
        let base = ((&mut unsafe raw.value) as *mut Array<T, N>) as *mut T;
        let mut init: usize = 0;
        let mut failed: Option<WireError> = None;
        for i in 0..N {
            if i > 0 {
                if let Err(e) = r.expect_byte(b',') {
                    failed = Some(e);
                    break;
                }
            }
            switch T::decode_json(r) {
                Ok(v) => {
                    unsafe ptr::write_unaligned::<T>((base + i) as *mut u8, v);
                    init += 1;
                },
                Err(e) => {
                    failed = Some(e);
                    break;
                },
            }
        }
        if let Some(e) = failed {
            for k in 0..init {
                let _ = unsafe ptr::read_unaligned::<T>((base + k) as *const u8);
            }
            r.leave();
            return Err(e);
        }
        if let Err(e) = r.expect_byte(b']') {
            for k in 0..init {
                let _ = unsafe ptr::read_unaligned::<T>((base + k) as *const u8);
            }
            r.leave();
            return Err(e);
        }
        r.leave();
        return Ok(unsafe raw.value);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let mut raw = Uninit::<Array<T, N>> { none: 0 };
        let base = ((&mut unsafe raw.value) as *mut Array<T, N>) as *mut T;
        let mut init: usize = 0;
        let mut failed: Option<WireError> = None;
        for i in 0..N {
            switch T::decode_bin(r) {
                Ok(v) => {
                    unsafe ptr::write_unaligned::<T>((base + i) as *mut u8, v);
                    init += 1;
                },
                Err(e) => {
                    failed = Some(e);
                    break;
                },
            }
        }
        if let Some(e) = failed {
            for k in 0..init {
                let _ = unsafe ptr::read_unaligned::<T>((base + k) as *const u8);
            }
            r.leave();
            return Err(e);
        }
        r.leave();
        return Ok(unsafe raw.value);
    }
}

/// Serialize `v` into a compact UTF-8 JSON `String`.
///
/// ```superc
/// # import std::wire as *;
/// # @derive(Eq, Encode, Decode)
/// # struct Point { x: i32, y: i32 }
/// # fn main() i32 {
/// let p = Point { x: 3, y: -4 };
/// let json = to_json(&p);
/// assert(json.as_str() == "{\"x\":3,\"y\":-4}");
/// let back = from_json::<Point>(json.as_str()).unwrap();
/// assert(back == p);
/// # return 0;
/// # }
/// ```
pub fn to_json<T: Encode>(v: &T) String {
    let mut w = JsonWriter::new();
    v.encode_json(&mut w);
    return w.into_string();
}

/// Append the compact UTF-8 JSON encoding of `v` into `out`.
pub fn encode_json_into<T: Encode>(v: &T, out: &mut String) {
    let mut w = JsonWriter::from_string(replace(out, String::new()));
    v.encode_json(&mut w);
    *out = w.into_string();
}

/// Deserialize a `T` from JSON `s`, rejecting trailing non-whitespace tokens.
///
/// Errors: returns [`WireError`] with the failure category and byte offset.
pub fn from_json<T: Decode>(s: str) Result<T, WireError> {
    let mut r = JsonReader::new(s);
    let val = T::decode_json(&mut r)?;
    r.expect_eof()?;
    return Ok(val);
}

/// Serialize `v` into the compact little-endian binary wire format.
///
/// ```superc
/// # import std::wire as *;
/// # @derive(Eq, Encode, Decode)
/// # struct Pair { a: u16, b: bool }
/// # fn main() i32 {
/// let v = Pair { a: 513, b: true };
/// let bytes = to_bytes(&v);
/// let back = from_bytes::<Pair>(&bytes).unwrap();
/// assert(back == v);
/// # return 0;
/// # }
/// ```
pub fn to_bytes<T: Encode>(v: &T) Vector<u8> {
    let mut w = BinWriter::new();
    v.encode_bin(&mut w);
    return w.into_bytes();
}

/// Append the compact little-endian binary wire encoding of `v` into `out`.
pub fn encode_bytes_into<T: Encode>(v: &T, out: &mut Vector<u8>) {
    let mut w = BinWriter::from_vec(replace(out, Vector::<u8>::new()));
    v.encode_bin(&mut w);
    *out = w.into_bytes();
}

/// Deserialize a `T` from binary wire bytes `data`, rejecting trailing unread bytes.
///
/// Errors: returns [`WireError`] with the failure category and byte offset.
pub fn from_bytes<T: Decode>(data: []u8) Result<T, WireError> {
    let mut r = BinReader::new(data);
    let val = T::decode_bin(&mut r)?;
    r.expect_eof()?;
    return Ok(val);
}
