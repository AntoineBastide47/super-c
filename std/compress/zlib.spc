// RFC 1950 zlib framing over `std::compress::deflate` with SIMD Adler-32 checksums.
// Provides one-shot helpers, reusable `ZlibCompressor` / `ZlibDecompressor`, and streaming
// `ZlibEncoder<W: Writer>` and `ZlibDecoder<R: Reader>` adapters.
import std::compress::checksum as checksum;
import std::compress::deflate as deflate;
import std::compress::error as cerr;
import std::mem::endian as endian;
import std::mem::ptr;

const STREAM_CHUNK_SIZE: usize = 65536;

// Encode RFC 1950 2-byte header (`CMF=0x78` 32K deflate, `FLG` with FLEVEL and mod-31 FCHECK).
const fn make_zlib_header(level: u32) (u8, u8) {
    let cmf: u32 = 0x78;
    let flevel: u32 = if level <= 1 {
        0
    } else if level <= 5 {
        1
    } else if level == 6 {
        2
    } else {
        3
    };
    let flg_base = flevel << 6;
    let rem = (cmf << 8 | flg_base) % 31;
    let fcheck = if rem == 0 {
        0u32
    } else {
        31u32 - rem
    };
    return (cmf as u8, (flg_base | fcheck) as u8);
}

const fn validate_zlib_header(src: []u8) Result<Unit, cerr::CompressError> {
    if src.len() < 2 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
    }
    let cmf: u32 = src[0];
    let flg: u32 = src[1];
    if (cmf << 8 | flg) % 31 != 0 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, 0));
    }
    if (cmf & 0x0F) != 8 || cmf >> 4 > 7 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, 0));
    }
    if (flg & 0x20) != 0 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnsupportedFeature, 1));
    }
    return Ok(Unit {});
}

fn write_all_to<W: Writer>(w: &mut W, data: []u8) Result<Unit, IoError> {
    let mut off: usize = 0;
    while off < data.len() {
        let n = w.write(data[off..data.len()])?;
        if n == 0 {
            return Err(IoError::new(IoErrorKind::UnexpectedEnd, IoOp::Write));
        }
        off += n;
    }
    return Ok(Unit {});
}

/// Reusable RFC 1950 zlib compressor wrapping `deflate::DeflateCompressor`.
pub struct ZlibCompressor {
    inner: deflate::DeflateCompressor,
}

extend ZlibCompressor {
    /// Create a reusable [`ZlibCompressor`].
    pub fn new() ZlibCompressor {
        return ZlibCompressor { inner: deflate::DeflateCompressor::new() };
    }

    /// Compress `src` at `level` (`0..=12`, clamped) and append a complete zlib stream to `out`.
    pub fn compress_into(self: &mut ZlibCompressor, src: []u8, level: u32, out: &mut Vector<u8>) {
        let (cmf, flg) = make_zlib_header(level);
        out.reserve(src.len() / 2 + 32);
        out.push(cmf);
        out.push(flg);
        self.inner.compress_into(src, level, out);
        let adler = checksum::adler32(1, src);
        endian::append_be::<u32>(out, adler);
    }

    /// Compress `src` at `level` (`0..=12`, clamped) into a new `Vector<u8>`.
    pub fn compress_level(self: &mut ZlibCompressor, src: []u8, level: u32) Vector<u8> {
        let mut out = Vector::<u8>::with_capacity(src.len() / 2 + 64);
        self.compress_into(src, level, &mut out);
        return out;
    }

    /// Compress `src` at the default compression level (`6`) into a new `Vector<u8>`.
    pub fn compress(self: &mut ZlibCompressor, src: []u8) Vector<u8> {
        return self.compress_level(src, 6);
    }
}

/// Reusable RFC 1950 zlib decompressor wrapping `deflate::InflateDecompressor`.
pub struct ZlibDecompressor {
    inner: deflate::InflateDecompressor,
}

extend ZlibDecompressor {
    /// Create a reusable [`ZlibDecompressor`].
    pub fn new() ZlibDecompressor {
        return ZlibDecompressor { inner: deflate::InflateDecompressor::new() };
    }

    /// Decompress an RFC 1950 zlib stream `src`, appending into `out` and returning bytes written.
    ///
    /// Errors: returns [`cerr::CompressError`] on invalid header, FDICT preset dictionary,
    /// corrupt DEFLATE stream, truncation, output limit exceeded, or Adler-32 mismatch.
    pub fn decompress_into(self: &mut ZlibDecompressor, src: []u8, out: &mut Vector<u8>, limits: cerr::DecodeLimits) Result<
        usize,
        cerr::CompressError
    > {
        validate_zlib_header(src)?;
        let out_start = out.len();
        let (consumed, written) = switch self.inner.decompress_prefix(src[2..src.len()], out, limits) {
            Ok(pair) => pair,
            Err(e) => {
                let off = if e.kind == cerr::CompressErrorKind::OutputLimitExceeded {
                    e.offset
                } else {
                    e.offset + 2
                };
                return Err(cerr::CompressError::new(e.kind, off));
            },
        };
        let trailer_off = 2 + consumed;
        if src.len() < trailer_off + 4 {
            unsafe out.set_len(out_start);
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
        }
        let want_adler = endian::read_be::<u32>(src, trailer_off);
        let got_adler = checksum::adler32(1, out.as_slice()[out_start..out_start + written]);
        if got_adler != want_adler {
            unsafe out.set_len(out_start);
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::ChecksumMismatch, trailer_off));
        }
        return Ok(written);
    }

    /// Decompress an RFC 1950 zlib stream `src` enforcing `limits`.
    pub fn decompress_with(self: &mut ZlibDecompressor, src: []u8, limits: cerr::DecodeLimits) Result<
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
        let _ = self.decompress_into(src, &mut out, limits)?;
        return Ok(out);
    }

    /// Decompress an RFC 1950 zlib stream `src` using [`cerr::DecodeLimits::default_limits`].
    pub fn decompress(self: &mut ZlibDecompressor, src: []u8) Result<Vector<u8>, cerr::CompressError> {
        return self.decompress_with(src, cerr::DecodeLimits::default_limits());
    }
}

/// Compress `src` into an RFC 1950 zlib stream at the default compression level (`6`).
pub fn compress(src: []u8) Vector<u8> {
    let mut c = ZlibCompressor::new();
    return c.compress(src);
}

/// Compress `src` into an RFC 1950 zlib stream at `level` (`0..=12`, clamped).
pub fn compress_level(src: []u8, level: u32) Vector<u8> {
    let mut c = ZlibCompressor::new();
    return c.compress_level(src, level);
}

/// Compress `src` at `level` (`0..=12`, clamped) and append an RFC 1950 zlib stream to `out`.
pub fn compress_into(src: []u8, level: u32, out: &mut Vector<u8>) {
    let mut c = ZlibCompressor::new();
    c.compress_into(src, level, out);
}

/// Decompress an RFC 1950 zlib stream `src` using [`cerr::DecodeLimits::default_limits`].
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, over-limit, or mismatched input.
pub fn decompress(src: []u8) Result<Vector<u8>, cerr::CompressError> {
    let mut d = ZlibDecompressor::new();
    return d.decompress(src);
}

/// Decompress an RFC 1950 zlib stream `src` enforcing `limits`.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, over-limit, or mismatched input.
pub fn decompress_with(src: []u8, limits: cerr::DecodeLimits) Result<Vector<u8>, cerr::CompressError> {
    let mut d = ZlibDecompressor::new();
    return d.decompress_with(src, limits);
}

/// Decompress an RFC 1950 zlib stream `src` into `out`, returning bytes written.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, over-limit, or mismatched input.
pub fn decompress_into(src: []u8, out: &mut Vector<u8>, limits: cerr::DecodeLimits) Result<usize, cerr::CompressError> {
    let mut d = ZlibDecompressor::new();
    return d.decompress_into(src, out, limits);
}

/// Streaming RFC 1950 zlib encoder wrapping any [`Writer`].
///
/// Call [`ZlibEncoder::finish`] after writing all input to flush the final DEFLATE block and
/// trailing big-endian Adler-32 checksum.
pub struct ZlibEncoder<W: Writer> {
    inner: Option<W>,
    comp: deflate::DeflateCompressor,
    in_buf: Vector<u8>,
    out_buf: Vector<u8>,
    level: u32,
    adler: u32,
    bitbuf: u64,
    bitcount: u32,
    header_written: bool,
}

extend<W: Writer> ZlibEncoder<W> {
    /// Create a streaming [`ZlibEncoder`] at the default compression level (`6`).
    pub fn new(inner: W) ZlibEncoder<W> {
        return ZlibEncoder::<W>::with_level(inner, 6);
    }

    /// Create a streaming [`ZlibEncoder`] at compression `level` (`0..=12`, clamped).
    pub fn with_level(inner: W, level: u32) ZlibEncoder<W> {
        return ZlibEncoder::<W> {
            inner: Some(inner),
            comp: deflate::DeflateCompressor::new(),
            in_buf: Vector::<u8>::with_capacity(STREAM_CHUNK_SIZE),
            out_buf: Vector::<u8>::with_capacity(STREAM_CHUNK_SIZE / 2 + 64),
            level: level,
            adler: 1,
            bitbuf: 0,
            bitcount: 0,
            header_written: false,
        };
    }

    fn flush_chunk(self: &mut ZlibEncoder<W>, is_final: bool) Result<Unit, IoError> {
        self.out_buf.clear();
        if !self.header_written {
            let (cmf, flg) = make_zlib_header(self.level);
            self.out_buf.push(cmf);
            self.out_buf.push(flg);
            self.header_written = true;
        }
        self.comp.compress_blocks_into(
            &self.in_buf,
            self.level,
            is_final,
            &mut self.bitbuf,
            &mut self.bitcount,
            &mut self.out_buf,
        );
        self.in_buf.clear();
        if is_final {
            deflate::DeflateCompressor::finish_bits(self.bitbuf, self.bitcount, &mut self.out_buf);
            self.bitbuf = 0;
            self.bitcount = 0;
            endian::append_be::<u32>(&mut self.out_buf, self.adler);
        }
        if self.out_buf.len() > 0 {
            if let Some(w) = self.inner.as_mut() {
                write_all_to(w, &self.out_buf)?;
            }
            self.out_buf.clear();
        }
        return Ok(Unit {});
    }

    /// Finish the zlib stream, flushing all buffered bytes and the Adler-32 trailer, and return the inner [`Writer`].
    ///
    /// Errors: returns any [`IoError`] raised by the underlying writer.
    pub fn finish(self: ZlibEncoder<W>) Result<W, IoError> {
        let mut s = self;
        s.flush_chunk(true)?;
        return Ok(s.inner.take().unwrap());
    }
}

extend<W: Writer> ZlibEncoder<W> as Writer {
    pub fn write(self: &mut ZlibEncoder<W>, bytes: []u8) Result<usize, IoError> {
        if bytes.len() == 0 {
            return Ok(0);
        }
        self.adler = checksum::adler32(self.adler, bytes);
        let mut off: usize = 0;
        while off < bytes.len() {
            let space = STREAM_CHUNK_SIZE - self.in_buf.len();
            let rem = bytes.len() - off;
            let take = if rem < space {
                rem
            } else {
                space
            };
            self.in_buf.extend_from_slice(bytes[off..off + take]);
            off += take;
            if self.in_buf.len() >= STREAM_CHUNK_SIZE {
                self.flush_chunk(false)?;
            }
        }
        return Ok(bytes.len());
    }
}

/// Streaming RFC 1950 zlib decoder wrapping any [`Reader`].
pub struct ZlibDecoder<R: Reader> {
    inner: Option<R>,
    limits: cerr::DecodeLimits,
    out_buf: Vector<u8>,
    out_pos: usize,
    decoded: bool,
}

extend<R: Reader> ZlibDecoder<R> {
    /// Create a streaming [`ZlibDecoder`] with [`cerr::DecodeLimits::default_limits`].
    pub fn new(inner: R) ZlibDecoder<R> {
        return ZlibDecoder::<R>::with_limits(inner, cerr::DecodeLimits::default_limits());
    }

    /// Create a streaming [`ZlibDecoder`] enforcing `limits`.
    pub fn with_limits(inner: R, limits: cerr::DecodeLimits) ZlibDecoder<R> {
        return ZlibDecoder::<R> {
            inner: Some(inner),
            limits: limits,
            out_buf: Vector::<u8>::new(),
            out_pos: 0,
            decoded: false,
        };
    }

    /// Consume the decoder and return the underlying [`Reader`].
    pub const fn into_inner(self: ZlibDecoder<R>) R {
        let mut s = self;
        return s.inner.take().unwrap();
    }
}

extend<R: Reader> ZlibDecoder<R> as Reader {
    pub fn read(self: &mut ZlibDecoder<R>, buf: []mut u8) Result<usize, IoError> {
        if buf.len() == 0 {
            return Ok(0);
        }
        if !self.decoded {
            let mut compressed = Vector::<u8>::with_capacity(4096);
            let mut tmp: [u8; 4096] = [0; 4096];
            if let Some(r) = self.inner.as_mut() {
                loop {
                    let n = r.read(tmp)?;
                    if n == 0 {
                        break;
                    }
                    compressed.extend_from_slice(tmp[0..n]);
                }
            }
            let mut dec = ZlibDecompressor::new();
            switch dec.decompress_into(&compressed, &mut self.out_buf, self.limits) {
                Ok(_) => {
                    self.decoded = true;
                },
                Err(e) => {
                    return Err(e.to_io_error(IoOp::Read));
                },
            }
        }
        if self.out_pos >= self.out_buf.len() {
            return Ok(0);
        }
        let avail = self.out_buf.len() - self.out_pos;
        let take = if buf.len() < avail {
            buf.len()
        } else {
            avail
        };
        unsafe ptr::copy_nonoverlapping(self.out_buf.as_ptr() + self.out_pos, buf.as_mut_ptr(), take);
        self.out_pos += take;
        return Ok(take);
    }
}
