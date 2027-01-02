// Binary wire encoder/decoder (`BinWriter`, `BinReader`), JSON pretty-printer, and top-level helpers.
import std::json::stage1 as s1;
import std::mem::endian;
import std::wire as *;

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

    pub(module) const fn enter(self: &mut Self) Result<Unit, WireError> {
        if self.depth >= MAX_DEPTH {
            return Err(WireError::new(WireErrorKind::DepthLimit, self.pos));
        }
        self.depth += 1;
        return Ok(Unit {});
    }

    pub(module) const fn leave(self: &mut Self) {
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

fn push_indent_spaces(out: &mut String, count: usize) {
    for _ in 0..count {
        out.push_byte(b' ');
    }
}

/// Format compact RFC 8259 JSON `compact` with `indent` spaces per nesting level into `out`.
pub fn format_json_pretty(compact: str, indent: usize, out: &mut String) {
    let p = compact.ptr();
    let n = compact.len();
    out.reserve(n + (n >> 2));
    let mut i: usize = 0;
    let mut depth: usize = 0;
    while i < n {
        let b = unsafe *(p + i);
        if b == b'"' {
            let start = i;
            i += 1;
            while i < n {
                let hit = s1::find_string_special(p, i, n);
                if hit >= n {
                    i = n;
                    break;
                }
                let hb = unsafe *(p + hit);
                if hb == b'"' {
                    i = hit + 1;
                    break;
                }
                if hb == b'\\' {
                    i = if hit + 2 <= n {
                        hit + 2
                    } else {
                        n
                    };
                } else {
                    i = hit + 1;
                }
            }
            out.push_str(unsafe str::from_raw(p + start, i - start));
        } else if b == b'{' || b == b'[' {
            out.push_byte(b);
            i += 1;
            let close = if b == b'{' {
                b'}'
            } else {
                b']'
            };
            if i < n && unsafe *(p + i) == close {
                out.push_byte(close);
                i += 1;
            } else {
                depth += 1;
                out.push_byte(b'\n');
                push_indent_spaces(out, depth * indent);
            }
        } else if b == b'}' || b == b']' {
            if depth > 0 {
                depth -= 1;
            }
            out.push_byte(b'\n');
            push_indent_spaces(out, depth * indent);
            out.push_byte(b);
            i += 1;
        } else if b == b',' {
            out.push_byte(b',');
            out.push_byte(b'\n');
            push_indent_spaces(out, depth * indent);
            i += 1;
        } else if b == b':' {
            out.push_str(": ");
            i += 1;
        } else {
            out.push_byte(b);
            i += 1;
        }
    }
}

/// Serialize `v` into a pretty-printed UTF-8 JSON `String` indented by `indent` spaces per level
/// in a single pass directly through [`JsonWriter`].
pub fn to_json_pretty<T: Encode>(v: &T, indent: usize) String {
    let mut w = JsonWriter::new_pretty(indent);
    v.encode_json(&mut w);
    return w.into_string();
}

/// Append the pretty-printed UTF-8 JSON encoding of `v` indented by `indent` spaces per level
/// directly into `out` in a single pass.
pub fn encode_json_pretty_into<T: Encode>(v: &T, indent: usize, out: &mut String) {
    let mut w = JsonWriter::from_string_pretty(replace(out, String::new()), indent);
    v.encode_json(&mut w);
    *out = w.into_string();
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
