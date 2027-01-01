// First-class JSONL (newline-delimited JSON) and streaming `Reader`/`Writer` I/O for `std::json`.
import std::collections::soa as soa;
import std::json::parallel as par;
import std::json::soa as jsoa;
import std::json::stage1 as s1;
import std::json::tape as tape;
import std::json::utf8 as utf8;
import std::json::value as jval;
import std::mem::ptr as ptr;
import std::wire as wire;

const DEFAULT_STREAM_BUF_CAP: usize = 65536;

/// Error returned by streaming JSON and JSONL I/O operations.
@derive(Eq, Format)
pub enum JsonStreamError {
    Io(IoError),
    Wire(wire::WireError),
    Parse(tape::JsonError),
}

// SWAR 8-byte scan for `b'\n'` in `p[start..end)`. Returns offset of `b'\n'` or `end`.
@always_inline
unsafe const fn find_nl_swar(p: *const u8, start: usize, end: usize) usize {
    let mut i = start;
    while i + 8 <= end {
        let w = ptr::read_unaligned::<u64>(p + i);
        let x = w ^ 0x0A0A_0A0A_0A0A_0A0Au64;
        let m = x.wrapping_sub(0x0101_0101_0101_0101u64) & ~x & 0x8080_8080_8080_8080u64;
        if m != 0u64 {
            return i + (m.trailing_zeros() >> 3);
        }
        i += 8;
    }
    while i < end {
        if *(p + i) == b'\n' {
            return i;
        }
        i += 1;
    }
    return end;
}

// Write every byte of `bytes` to `w`, retrying partial writes and failing on `Ok(0)`.
fn write_all<W: Writer>(w: &mut W, bytes: []u8) Result<Unit, IoError> {
    let mut written: usize = 0;
    let total = bytes.len();
    let p = bytes.as_ptr();
    while written < total {
        let rem = unsafe Slice::<u8> { ptr: p + written, len: total - written };
        switch w.write(rem) {
            Ok(n) => {
                if n == 0 {
                    return Err(IoError::new(UnexpectedEnd, Write));
                }
                written += n;
            },
            Err(e) => {
                return Err(e);
            },
        }
    }
    return Ok(Unit {});
}

// Read all remaining bytes from `r` into `out` in 64 KiB chunks.
fn read_to_end<R: Reader>(r: &mut R, out: &mut Vector<u8>) Result<usize, IoError> {
    let mut total: usize = 0;
    let mut chunk: [u8; 65536] = [0u8; 65536];
    let mut done = false;
    while !done {
        let dst = unsafe SliceMut::<u8> { ptr: &mut chunk[0], len: 65536 };
        switch r.read(dst) {
            Ok(n) => {
                if n == 0 {
                    done = true;
                } else {
                    let old_len = out.len();
                    out.resize_default(old_len + n);
                    unsafe ptr::copy_nonoverlapping(&chunk[0], out.as_mut_ptr() + old_len, n);
                    total += n;
                }
            },
            Err(e) => {
                return Err(e);
            },
        }
    }
    return Ok(total);
}

/// Zero-copy iterator over non-blank lines of a JSONL (`.jsonl` / `.ndjson`) string.
pub struct JsonlIter<'a> {
    src: str<'a>,
    pos: usize,
}

extend<'a> JsonlIter<'a> {
    /// Create a new JSONL line iterator over `src`.
    pub const fn new(src: str<'a>) JsonlIter<'a> {
        return JsonlIter { src: src, pos: 0 };
    }

    /// Return the current byte offset into the source string.
    pub const fn offset(self: &Self) usize {
        return self.pos;
    }

    /// Yield the next non-blank trimmed line along with its starting byte offset in `src`.
    pub const fn next_with_offset(self: &mut Self) Option<(usize, str<'a>)> {
        let p = self.src.ptr();
        let n = self.src.len();
        while self.pos < n {
            let line_start = self.pos;
            let nl = unsafe find_nl_swar(p, line_start, n);
            let mut line_end = nl;
            self.pos = if nl < n {
                nl + 1
            } else {
                n
            };
            if line_end > line_start && unsafe *(p + line_end - 1) == b'\r' {
                line_end -= 1;
            }
            let first = s1::skip_ws_fast(p, line_start, line_end);
            if first >= line_end {
                continue;
            }
            let mut last = line_end;
            while last > first {
                let c = unsafe *(p + last - 1);
                if c == b' ' || c == b'\t' || c == b'\r' {
                    last -= 1;
                } else {
                    break;
                }
            }
            let line = unsafe str::from_raw(p + first, last - first);
            return Some((first, line));
        }
        return None;
    }
}

extend<'a> JsonlIter<'a> as Iterator<str<'a>> {
    pub fn next(self: &mut Self) Option<str<'a>> {
        return switch self.next_with_offset() {
            Some((_, line)) => Some(line),
            None => None,
        };
    }
}

/// Iterate over non-blank lines of a JSONL string without allocating.
pub const fn jsonl_lines<'a>(src: str<'a>) JsonlIter<'a> {
    return JsonlIter::new(src);
}

/// Parse every non-blank line of a JSONL string `src` into a `Vector<T>` on a single thread.
///
/// Errors: returns `WireError` with the global byte offset in `src` on any malformed line.
pub fn parse_jsonl<T: wire::Decode>(src: str) Result<Vector<T>, wire::WireError> {
    let est = src.len() / 64 + 8;
    let mut out = Vector::<T>::with_capacity(est);
    let mut it = JsonlIter::new(src);
    loop {
        switch it.next_with_offset() {
            Some((off, line)) => {
                switch wire::from_json::<T>(line) {
                    Ok(v) => out.push(v),
                    Err(e) => {
                        return Err(wire::WireError::new(e.kind, off + e.offset));
                    },
                }
            },
            None => {
                break;
            },
        }
    }
    return Ok(out);
}

/// Parse a JSONL string `src` in parallel across CPU cores into a `Vector<T>`.
pub fn parse_jsonl_parallel<T: wire::Decode + Send>(src: str) Result<Vector<T>, wire::WireError> {
    return par::parse_ndjson_parallel::<T>(src);
}

/// Parse a JSONL string `src` directly into a columnar `SoA<T>` container on a single thread.
pub fn parse_jsonl_soa<T: wire::Decode>(src: str) Result<soa::SoA<T>, wire::WireError> {
    return jsoa::from_ndjson_soa::<T>(src);
}

/// Parse a JSONL string `src` in parallel directly into a columnar `SoA<T>` container.
pub fn parse_jsonl_soa_parallel<T: wire::Decode + Send>(src: str) Result<soa::SoA<T>, wire::WireError> {
    return par::parse_ndjson_soa_parallel::<T>(src);
}

/// Append `items` as newline-terminated JSONL lines into `out`.
pub fn to_jsonl_into<T: wire::Encode>(items: []T, out: &mut String) {
    let mut w = wire::JsonWriter::new();
    w.reserve(items.len() * (sizeof(T) * 2 + 16));
    let n = items.len();
    for i in 0..n {
        items[i].encode_json(&mut w);
        w.write_byte(b'\n');
    }
    let tmp = w.into_string();
    out.push_str(&tmp);
}

/// Serialize `items` into a newline-terminated JSONL `String`.
pub fn to_jsonl<T: wire::Encode>(items: []T) String {
    let mut w = wire::JsonWriter::new();
    w.reserve(items.len() * (sizeof(T) * 2 + 16));
    let n = items.len();
    for i in 0..n {
        items[i].encode_json(&mut w);
        w.write_byte(b'\n');
    }
    return w.into_string();
}

/// Serialize a `SoA<T>` column container into a newline-terminated JSONL `String`.
pub fn to_jsonl_soa<T: wire::Encode + Copy>(s: &soa::SoA<T>) String {
    let mut w = wire::JsonWriter::new();
    w.reserve(s.len() * (sizeof(T) * 2 + 16));
    for i in 0..s.len() {
        let row = s.get(i);
        row.encode_json(&mut w);
        w.write_byte(b'\n');
    }
    return w.into_string();
}

/// Buffered streaming JSONL reader over any `Reader` (files, sockets, pipes, or in-memory cursors).
///
/// Reuses an internal 64 KiB read buffer and line buffer across records, handling arbitrary line
/// lengths, `\n` and `\r\n` line endings, and skipping blank lines.
pub struct JsonlReader<R: Reader> {
    reader: R,
    buf: Vector<u8>,
    pos: usize,
    filled: usize,
    eof: bool,
    line_buf: Vector<u8>,
}

extend<R: Reader> JsonlReader<R> {
    /// Wrap `reader` with the default 64 KiB read buffer.
    pub fn new(reader: R) JsonlReader<R> {
        return JsonlReader::<R>::with_capacity(reader, DEFAULT_STREAM_BUF_CAP);
    }

    /// Wrap `reader` with a custom read buffer size (minimum 256 bytes).
    pub fn with_capacity(reader: R, buf_cap: usize) JsonlReader<R> {
        let cap = if buf_cap < 256 {
            256usize
        } else {
            buf_cap
        };
        let mut buf = Vector::<u8>::with_capacity(cap);
        buf.resize_default(cap);
        return JsonlReader {
            reader: reader,
            buf: buf,
            pos: 0,
            filled: 0,
            eof: false,
            line_buf: Vector::<u8>::with_capacity(256),
        };
    }

    /// Borrow the underlying `Reader`.
    pub const fn get_ref(self: &Self) &R {
        return &self.reader;
    }

    /// Mutably borrow the underlying `Reader`.
    pub const fn get_mut(self: &mut Self) &mut R {
        return &mut self.reader;
    }

    // Refill the internal byte buffer when `self.pos == self.filled`.
    fn fill_buf(self: &mut Self) Result<usize, IoError> {
        if self.pos < self.filled {
            return Ok(self.filled - self.pos);
        }
        if self.eof {
            return Ok(0);
        }
        let dst = unsafe SliceMut::<u8> { ptr: self.buf.as_mut_ptr(), len: self.buf.len() };
        switch self.reader.read(dst) {
            Ok(n) => {
                self.pos = 0;
                self.filled = n;
                if n == 0 {
                    self.eof = true;
                }
                return Ok(n);
            },
            Err(e) => {
                return Err(e);
            },
        }
    }

    /// Read the next non-blank trimmed UTF-8 JSONL line, borrowing from the internal line buffer.
    /// Returns `Ok(None)` at EOF.
    pub fn next_line<'a>(self: &'a mut Self) Result<Option<str<'a>>, JsonStreamError> {
        loop {
            self.line_buf.clear();
            let mut got_any = false;
            loop {
                if self.pos >= self.filled {
                    switch self.fill_buf() {
                        Ok(n) => {
                            if n == 0 {
                                break;
                            }
                        },
                        Err(e) => {
                            return Err(Io(e));
                        },
                    }
                }
                let bp = self.buf.as_ptr();
                let nl = unsafe find_nl_swar(bp, self.pos, self.filled);
                let chunk_len = nl - self.pos;
                if chunk_len > 0 {
                    let old_len = self.line_buf.len();
                    self.line_buf.resize_default(old_len + chunk_len);
                    unsafe ptr::copy_nonoverlapping(bp + self.pos, self.line_buf.as_mut_ptr() + old_len, chunk_len);
                    got_any = true;
                }
                if nl < self.filled {
                    self.pos = nl + 1;
                    got_any = true;
                    break;
                }
                self.pos = self.filled;
            }
            if !got_any && self.eof {
                return Ok(None);
            }
            // Strip trailing `\r` and surrounding JSON whitespace.
            let mut end = self.line_buf.len();
            if end > 0 && unsafe *(self.line_buf.as_ptr() + end - 1) == b'\r' {
                end -= 1;
            }
            let lp = self.line_buf.as_ptr();
            let start = s1::skip_ws_fast(lp, 0, end);
            if start >= end {
                if self.eof {
                    return Ok(None);
                }
                continue;
            }
            while end > start {
                let c = unsafe *(lp + end - 1);
                if c == b' ' || c == b'\t' || c == b'\r' {
                    end -= 1;
                } else {
                    break;
                }
            }
            let slice = unsafe Slice::<u8> { ptr: lp + start, len: end - start };
            if !utf8::validate_utf8(slice) {
                return Err(Parse(tape::JsonError::new(InvalidUtf8, 0)));
            }
            return Ok(Some(unsafe str::from_raw(lp + start, end - start)));
        }
    }

    /// Decode the next non-blank JSONL record as `T: wire::Decode`. Returns `Ok(None)` at EOF.
    pub fn next_decoded<T: wire::Decode>(self: &mut Self) Result<Option<T>, JsonStreamError> {
        switch self.next_line() {
            Ok(Some(line)) => {
                return switch wire::from_json::<T>(line) {
                    Ok(v) => Ok(Some(v)),
                    Err(e) => Err(Wire(e)),
                };
            },
            Ok(None) => {
                return Ok(Option::<T>::None);
            },
            Err(e) => {
                return Err(e);
            },
        }
    }

    /// Parse the next non-blank JSONL record into an owned [`jval::Value`].
    pub fn next_value(self: &mut Self) Result<Option<jval::Value>, JsonStreamError> {
        switch self.next_line() {
            Ok(Some(line)) => {
                return switch jval::parse_value(line) {
                    Ok(v) => Ok(Some(v)),
                    Err(e) => Err(Parse(e)),
                };
            },
            Ok(None) => {
                return Ok(Option::<jval::Value>::None);
            },
            Err(e) => {
                return Err(e);
            },
        }
    }

    /// Parse the next non-blank JSONL record into a mutable arena-backed [`jval::ArenaDoc`].
    pub fn next_arena(self: &mut Self) Result<Option<jval::ArenaDoc>, JsonStreamError> {
        switch self.next_line() {
            Ok(Some(line)) => {
                return switch jval::parse_value_arena(line) {
                    Ok(doc) => Ok(Some(doc)),
                    Err(e) => Err(Parse(e)),
                };
            },
            Ok(None) => {
                return Ok(Option::<jval::ArenaDoc>::None);
            },
            Err(e) => {
                return Err(e);
            },
        }
    }

    /// Parse the next non-blank JSONL record into a reusable [`tape::TapeParser`].
    pub fn next_tape<'a>(self: &mut Self, tp: &'a mut tape::TapeParser) Result<
        Option<tape::TapeRef<'a>>,
        JsonStreamError
    > {
        switch self.next_line() {
            Ok(Some(line)) => {
                return switch tp.parse(line) {
                    Ok(r) => Ok(Some(r)),
                    Err(e) => Err(Parse(e)),
                };
            },
            Ok(None) => {
                return Ok(Option::<tape::TapeRef<'a>>::None);
            },
            Err(e) => {
                return Err(e);
            },
        }
    }

    /// Decode all remaining JSONL records into a `Vector<T>`.
    pub fn collect_decoded<T: wire::Decode>(self: &mut Self) Result<Vector<T>, JsonStreamError> {
        let mut out = Vector::<T>::new();
        loop {
            switch self.next_decoded::<T>() {
                Ok(Some(v)) => out.push(v),
                Ok(None) => {
                    break;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        }
        return Ok(out);
    }
}

/// Buffered streaming JSONL writer over any `Writer`.
///
/// Batches serialized lines in a 64 KiB buffer before issuing `write` syscalls. Call [`flush`]
/// or [`finish`] to flush any buffered bytes to the underlying writer.
pub struct JsonlWriter<W: Writer> {
    writer: W,
    buf: String,
    flush_at: usize,
}

extend<W: Writer> JsonlWriter<W> {
    /// Wrap `writer` with the default 64 KiB staging buffer.
    pub fn new(writer: W) JsonlWriter<W> {
        return JsonlWriter::<W>::with_capacity(writer, DEFAULT_STREAM_BUF_CAP);
    }

    /// Wrap `writer` with a custom staging buffer threshold (minimum 256 bytes).
    pub fn with_capacity(writer: W, cap: usize) JsonlWriter<W> {
        let c = if cap < 256 {
            256usize
        } else {
            cap
        };
        return JsonlWriter { writer: writer, buf: String::with_capacity(c), flush_at: c };
    }

    /// Flush all buffered bytes to the underlying writer.
    pub fn flush(self: &mut Self) Result<Unit, IoError> {
        if self.buf.len() == 0 {
            return Ok(Unit {});
        }
        let s = self.buf.as_str();
        let bytes = unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() };
        let res = write_all(&mut self.writer, bytes);
        if res.is_ok() {
            self.buf.clear();
        }
        return res;
    }

    fn maybe_flush(self: &mut Self) Result<Unit, IoError> {
        if self.buf.len() >= self.flush_at {
            return self.flush();
        }
        return Ok(Unit {});
    }

    /// Encode `v` as one compact JSON line (`\n`-terminated).
    pub fn write_record<T: wire::Encode>(self: &mut Self, v: &T) Result<Unit, IoError> {
        wire::encode_json_into(v, &mut self.buf);
        self.buf.push_byte(b'\n');
        return self.maybe_flush();
    }

    /// Serialize an owned [`jval::Value`] as one compact JSON line (`\n`-terminated).
    pub fn write_value(self: &mut Self, v: &jval::Value) Result<Unit, IoError> {
        v.dump_into(&mut self.buf);
        self.buf.push_byte(b'\n');
        return self.maybe_flush();
    }

    /// Serialize an [`jval::ArenaDoc`] as one compact JSON line (`\n`-terminated).
    pub fn write_arena(self: &mut Self, doc: &jval::ArenaDoc) Result<Unit, IoError> {
        doc.dump_into(&mut self.buf);
        self.buf.push_byte(b'\n');
        return self.maybe_flush();
    }

    /// Serialize a [`tape::TapeRef`] as one compact JSON line (`\n`-terminated).
    pub fn write_tape(self: &mut Self, r: tape::TapeRef) Result<Unit, IoError> {
        r.dump_into(&mut self.buf);
        self.buf.push_byte(b'\n');
        return self.maybe_flush();
    }

    /// Write an already-serialized single-line JSON value followed by `'\n'`.
    pub fn write_raw_line(self: &mut Self, raw_json: str) Result<Unit, IoError> {
        self.buf.push_str(raw_json);
        self.buf.push_byte(b'\n');
        return self.maybe_flush();
    }

    /// Borrow the underlying `Writer`.
    pub const fn get_ref(self: &Self) &W {
        return &self.writer;
    }

    /// Mutably borrow the underlying `Writer`.
    pub const fn get_mut(self: &mut Self) &mut W {
        return &mut self.writer;
    }

    /// Flush all buffered bytes to the underlying `Writer` and consume `self`.
    pub fn finish(self: Self) Result<Unit, IoError> {
        let mut s = self;
        return s.flush();
    }
}

/// Read an entire UTF-8 JSON document from `r` and deserialize it into `T: wire::Decode`.
pub fn from_reader<T: wire::Decode, R: Reader>(r: &mut R) Result<T, JsonStreamError> {
    let mut raw = Vector::<u8>::with_capacity(4096);
    switch read_to_end(r, &mut raw) {
        Ok(_) => {},
        Err(e) => {
            return Err(Io(e));
        },
    }
    let slice = unsafe Slice::<u8> { ptr: raw.as_ptr(), len: raw.len() };
    if !utf8::validate_utf8(slice) {
        return Err(Parse(tape::JsonError::new(InvalidUtf8, 0)));
    }
    let s = unsafe str::from_raw(raw.as_ptr(), raw.len());
    return switch wire::from_json::<T>(s) {
        Ok(v) => Ok(v),
        Err(e) => Err(Wire(e)),
    };
}

/// Read an entire UTF-8 JSON document from `r` and parse it into an owned [`jval::Value`].
pub fn parse_value_reader<R: Reader>(r: &mut R) Result<jval::Value, JsonStreamError> {
    let mut raw = Vector::<u8>::with_capacity(4096);
    switch read_to_end(r, &mut raw) {
        Ok(_) => {},
        Err(e) => {
            return Err(Io(e));
        },
    }
    let slice = unsafe Slice::<u8> { ptr: raw.as_ptr(), len: raw.len() };
    return switch jval::parse_value_bytes(slice) {
        Ok(v) => Ok(v),
        Err(e) => Err(Parse(e)),
    };
}

/// Read an entire UTF-8 JSON document from `r` and parse it into an [`jval::ArenaDoc`].
pub fn parse_arena_reader<R: Reader>(r: &mut R) Result<jval::ArenaDoc, JsonStreamError> {
    let mut raw = Vector::<u8>::with_capacity(4096);
    switch read_to_end(r, &mut raw) {
        Ok(_) => {},
        Err(e) => {
            return Err(Io(e));
        },
    }
    let slice = unsafe Slice::<u8> { ptr: raw.as_ptr(), len: raw.len() };
    return switch jval::parse_value_arena_bytes(slice) {
        Ok(doc) => Ok(doc),
        Err(e) => Err(Parse(e)),
    };
}

/// Serialize `v` as compact UTF-8 JSON and write it to `w`.
pub fn to_writer<T: wire::Encode, W: Writer>(w: &mut W, v: &T) Result<Unit, IoError> {
    let s = wire::to_json(v);
    let view = s.as_str();
    let bytes = unsafe Slice::<u8> { ptr: view.ptr(), len: view.len() };
    return write_all(w, bytes);
}

/// Serialize `v` as pretty-printed UTF-8 JSON (indented by `indent` spaces) and write it to `w`.
pub fn to_writer_pretty<T: wire::Encode, W: Writer>(w: &mut W, v: &T, indent: usize) Result<Unit, IoError> {
    let s = wire::to_json_pretty(v, indent);
    let view = s.as_str();
    let bytes = unsafe Slice::<u8> { ptr: view.ptr(), len: view.len() };
    return write_all(w, bytes);
}

/// Serialize an owned [`jval::Value`] as compact UTF-8 JSON and write it to `w`.
pub fn write_value<W: Writer>(w: &mut W, v: &jval::Value) Result<Unit, IoError> {
    let s = v.to_string();
    let view = s.as_str();
    let bytes = unsafe Slice::<u8> { ptr: view.ptr(), len: view.len() };
    return write_all(w, bytes);
}

/// Serialize an [`jval::ArenaDoc`] as compact UTF-8 JSON and write it to `w`.
pub fn write_arena<W: Writer>(w: &mut W, doc: &jval::ArenaDoc) Result<Unit, IoError> {
    let s = doc.to_string();
    let view = s.as_str();
    let bytes = unsafe Slice::<u8> { ptr: view.ptr(), len: view.len() };
    return write_all(w, bytes);
}
