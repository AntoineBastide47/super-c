// RFC 1952 gzip framing over `std::compress::deflate` with hardware IEEE CRC-32 checksums.
// Supports full header metadata (`FEXTRA`, `FNAME`, `FCOMMENT`, `FHCRC`, `FTEXT`), concatenated
// multi-member decoding, streaming `GzipEncoder`/`GzipDecoder`, and multi-core `compress_parallel`.
import std::compress::checksum as checksum;
import std::compress::deflate as deflate;
import std::compress::error as cerr;
import std::cpu::topology as topo;
import std::mem::endian as endian;
import std::mem::ptr;
import std::parallel::atomics as atomics;
import std::parallel::data as pdata;

const GZIP_ID1: u8 = 0x1F;
const GZIP_ID2: u8 = 0x8B;
const GZIP_CM_DEFLATE: u8 = 0x08;

const FLG_FTEXT: u8 = 0x01;
const FLG_FHCRC: u8 = 0x02;
const FLG_FEXTRA: u8 = 0x04;
const FLG_FNAME: u8 = 0x08;
const FLG_FCOMMENT: u8 = 0x10;
const FLG_RESERVED: u8 = 0xE0;

const STREAM_CHUNK_SIZE: usize = 65536;
const PARALLEL_MIN_BYTES: usize = 256 * 1024;
const PARALLEL_MIN_CHUNK: usize = 128 * 1024;

/// RFC 1952 gzip member header metadata.
pub struct GzipHeader {
    pub mtime: u32, /// modification time as Unix timestamp (`0` if unspecified)
    pub os: u8, /// operating system identifier (`255` for unknown)
    pub xfl: u8, /// extra flags (`2` for maximum compression, `4` for fastest, `0` for auto)
    pub name: Option<String>, /// optional original filename (NUL-free)
    pub comment: Option<String>, /// optional file comment (NUL-free)
    pub extra: Vector<u8>, /// optional `FEXTRA` subfield bytes (`<= 65535` bytes)
}

extend GzipHeader {
    /// Construct a default minimal [`GzipHeader`] (`mtime = 0`, `os = 255`, `xfl = 0`, no optional fields).
    pub fn new() GzipHeader {
        return GzipHeader { mtime: 0, os: 255, xfl: 0, name: None, comment: None, extra: Vector::<u8>::new() };
    }
}

fn write_gzip_header(hdr: &GzipHeader, level: u32, out: &mut Vector<u8>) {
    let mut flg: u8 = 0;
    if hdr.extra.len() > 0 {
        flg |= FLG_FEXTRA;
    }
    if hdr.name.is_some() {
        flg |= FLG_FNAME;
    }
    if hdr.comment.is_some() {
        flg |= FLG_FCOMMENT;
    }
    let xfl: u8 = if hdr.xfl != 0 {
        hdr.xfl
    } else if level >= 9 {
        2
    } else if level <= 1 {
        4
    } else {
        0
    };

    out.push(GZIP_ID1);
    out.push(GZIP_ID2);
    out.push(GZIP_CM_DEFLATE);
    out.push(flg);
    endian::append_le::<u32>(out, hdr.mtime);
    out.push(xfl);
    out.push(hdr.os);

    if hdr.extra.len() > 0 {
        let xlen = if hdr.extra.len() > 65535 {
            65535usize
        } else {
            hdr.extra.len()
        };
        endian::append_le::<u16>(out, xlen as u16);
        out.extend_from_slice(hdr.extra.as_slice()[0..xlen]);
    }
    if let Some(name) = &hdr.name {
        let s = name.as_str();
        for i in 0..s.len() {
            let b = s.byte_at(i);
            if b == 0 {
                break;
            }
            out.push(b);
        }
        out.push(0);
    }
    if let Some(comment) = &hdr.comment {
        let s = comment.as_str();
        for i in 0..s.len() {
            let b = s.byte_at(i);
            if b == 0 {
                break;
            }
            out.push(b);
        }
        out.push(0);
    }
}

/// Parse an RFC 1952 gzip header at the start of `src`, returning `(header, header_byte_len)`.
///
/// Validates magic bytes (`0x1F 0x8B`), compression method (`8`), reserved flag bits (`0`),
/// optional `FEXTRA`/`FNAME`/`FCOMMENT`, and optional `FHCRC` CRC-16 header checksum.
/// Errors: returns [`cerr::CompressError`] on truncated or invalid headers.
pub fn parse_header(src: []u8) Result<(GzipHeader, usize), cerr::CompressError> {
    if src.len() < 10 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
    }
    if src[0] != GZIP_ID1 || src[1] != GZIP_ID2 || src[2] != GZIP_CM_DEFLATE {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, 0));
    }
    let flg = src[3];
    if (flg & FLG_RESERVED) != 0 {
        return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, 3));
    }
    let mtime = endian::read_le::<u32>(src, 4);
    let xfl = src[8];
    let os = src[9];
    let mut pos: usize = 10;

    let mut extra = Vector::<u8>::new();
    if (flg & FLG_FEXTRA) != 0 {
        if pos + 2 > src.len() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
        }
        let xlen = endian::read_le::<u16>(src, pos) as usize;
        pos += 2;
        if pos + xlen > src.len() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
        }
        extra.extend_from_slice(src[pos..pos + xlen]);
        pos += xlen;
    }

    let mut name = Option::<String>::None;
    if (flg & FLG_FNAME) != 0 {
        let start = pos;
        while pos < src.len() && src[pos] != 0 {
            pos += 1;
        }
        if pos >= src.len() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
        }
        let mut s = String::with_capacity(pos - start);
        s.push_bytes(src[start..pos]);
        name = Some(s);
        pos += 1;
    }

    let mut comment = Option::<String>::None;
    if (flg & FLG_FCOMMENT) != 0 {
        let start = pos;
        while pos < src.len() && src[pos] != 0 {
            pos += 1;
        }
        if pos >= src.len() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
        }
        let mut s = String::with_capacity(pos - start);
        s.push_bytes(src[start..pos]);
        comment = Some(s);
        pos += 1;
    }

    if (flg & FLG_FHCRC) != 0 {
        if pos + 2 > src.len() {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
        }
        let want_hcrc = endian::read_le::<u16>(src, pos);
        let got_hcrc = (checksum::crc32(0, src[0..pos]) & 0xFFFF) as u16;
        if got_hcrc != want_hcrc {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::InvalidHeader, pos));
        }
        pos += 2;
    }

    let _ftext = flg & FLG_FTEXT;
    let hdr = GzipHeader { mtime: mtime, os: os, xfl: xfl, name: name, comment: comment, extra: extra };
    return Ok((hdr, pos));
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

/// Reusable RFC 1952 gzip compressor wrapping `deflate::DeflateCompressor`.
pub struct GzipCompressor {
    inner: deflate::DeflateCompressor,
}

extend GzipCompressor {
    /// Create a reusable [`GzipCompressor`].
    pub fn new() GzipCompressor {
        return GzipCompressor { inner: deflate::DeflateCompressor::new() };
    }

    /// Compress `src` at `level` (`0..=12`, clamped) with explicit `header` and append to `out`.
    pub fn compress_with_header_into(
        self: &mut GzipCompressor,
        src: []u8,
        level: u32,
        header: &GzipHeader,
        out: &mut Vector<u8>,
    ) {
        out.reserve(src.len() / 2 + 48);
        write_gzip_header(header, level, out);
        self.inner.compress_into(src, level, out);
        let crc = checksum::crc32(0, src);
        endian::append_le::<u32>(out, crc);
        endian::append_le::<u32>(out, src.len() as u32);
    }

    /// Compress `src` at `level` (`0..=12`, clamped) with a minimal header and append to `out`.
    pub fn compress_into(self: &mut GzipCompressor, src: []u8, level: u32, out: &mut Vector<u8>) {
        let hdr = GzipHeader::new();
        self.compress_with_header_into(src, level, &hdr, out);
    }

    /// Compress `src` at `level` (`0..=12`, clamped) with explicit `header` into a new `Vector<u8>`.
    pub fn compress_with_header(self: &mut GzipCompressor, src: []u8, level: u32, header: &GzipHeader) Vector<u8> {
        let mut out = Vector::<u8>::with_capacity(src.len() / 2 + 64);
        self.compress_with_header_into(src, level, header, &mut out);
        return out;
    }

    /// Compress `src` at `level` (`0..=12`, clamped) into a new `Vector<u8>`.
    pub fn compress_level(self: &mut GzipCompressor, src: []u8, level: u32) Vector<u8> {
        let mut out = Vector::<u8>::with_capacity(src.len() / 2 + 64);
        self.compress_into(src, level, &mut out);
        return out;
    }

    /// Compress `src` at the default compression level (`6`) into a new `Vector<u8>`.
    pub fn compress(self: &mut GzipCompressor, src: []u8) Vector<u8> {
        return self.compress_level(src, 6);
    }
}

/// Reusable RFC 1952 gzip decompressor supporting concatenated multi-member streams.
pub struct GzipDecompressor {
    inner: deflate::InflateDecompressor,
}

extend GzipDecompressor {
    /// Create a reusable [`GzipDecompressor`].
    pub fn new() GzipDecompressor {
        return GzipDecompressor { inner: deflate::InflateDecompressor::new() };
    }

    /// Decompress a single- or multi-member RFC 1952 gzip stream `src`, appending into `out` and
    /// returning total bytes written.
    ///
    /// Errors: returns [`cerr::CompressError`] on invalid header, corrupt DEFLATE data, truncation,
    /// output limit exceeded, CRC-32 mismatch, or ISIZE mismatch.
    pub fn decompress_into(self: &mut GzipDecompressor, src: []u8, out: &mut Vector<u8>, limits: cerr::DecodeLimits) Result<
        usize,
        cerr::CompressError
    > {
        if src.len() == 0 {
            return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 0));
        }
        let out_start = out.len();
        let mut pos: usize = 0;
        let mut total_written: usize = 0;

        while pos < src.len() {
            let member = src[pos..src.len()];
            let (_, hdr_len) = switch parse_header(member) {
                Ok(pair) => pair,
                Err(e) => {
                    unsafe out.set_len(out_start);
                    return Err(cerr::CompressError::new(e.kind, pos + e.offset));
                },
            };

            let member_limits = if limits.max_output_size == 0 {
                cerr::DecodeLimits::unlimited()
            } else if limits.max_output_size >= total_written {
                cerr::DecodeLimits::with_max_output(limits.max_output_size - total_written)
            } else {
                unsafe out.set_len(out_start);
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, total_written));
            };

            let member_out_start = out_start + total_written;
            let (consumed, written) = switch self.inner.decompress_prefix(
                member[hdr_len..member.len()],
                out,
                member_limits,
            ) {
                Ok(pair) => pair,
                Err(e) => {
                    unsafe out.set_len(out_start);
                    let off = if e.kind == cerr::CompressErrorKind::OutputLimitExceeded {
                        total_written + e.offset
                    } else {
                        pos + hdr_len + e.offset
                    };
                    return Err(cerr::CompressError::new(e.kind, off));
                },
            };

            // Enforce exact total limit when `member_limits` was 0 (exact remaining budget = 0).
            if limits.exceeds(total_written + written) {
                unsafe out.set_len(out_start);
                return Err(
                    cerr::CompressError::new(cerr::CompressErrorKind::OutputLimitExceeded, total_written + written),
                );
            }

            let trailer_off = pos + hdr_len + consumed;
            if trailer_off + 8 > src.len() {
                unsafe out.set_len(out_start);
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, src.len()));
            }
            let want_crc = endian::read_le::<u32>(src, trailer_off);
            let want_isize = endian::read_le::<u32>(src, trailer_off + 4);
            let got_crc = checksum::crc32(0, out.as_slice()[member_out_start..member_out_start + written]);
            if got_crc != want_crc || written as u32 != want_isize {
                unsafe out.set_len(out_start);
                return Err(cerr::CompressError::new(cerr::CompressErrorKind::ChecksumMismatch, trailer_off));
            }

            total_written += written;
            pos = trailer_off + 8;
        }

        return Ok(total_written);
    }

    /// Decompress a single- or multi-member RFC 1952 gzip stream `src` enforcing `limits`.
    pub fn decompress_with(self: &mut GzipDecompressor, src: []u8, limits: cerr::DecodeLimits) Result<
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

    /// Decompress a single- or multi-member RFC 1952 gzip stream `src` using default limits.
    pub fn decompress(self: &mut GzipDecompressor, src: []u8) Result<Vector<u8>, cerr::CompressError> {
        return self.decompress_with(src, cerr::DecodeLimits::default_limits());
    }
}

/// Compress `src` into an RFC 1952 gzip stream at the default compression level (`6`).
pub fn compress(src: []u8) Vector<u8> {
    let mut c = GzipCompressor::new();
    return c.compress(src);
}

/// Compress `src` into an RFC 1952 gzip stream at `level` (`0..=12`, clamped).
pub fn compress_level(src: []u8, level: u32) Vector<u8> {
    let mut c = GzipCompressor::new();
    return c.compress_level(src, level);
}

/// Compress `src` into an RFC 1952 gzip stream at `level` with explicit `header` metadata.
pub fn compress_with_header(src: []u8, level: u32, header: &GzipHeader) Vector<u8> {
    let mut c = GzipCompressor::new();
    return c.compress_with_header(src, level, header);
}

/// Compress `src` at `level` (`0..=12`, clamped) and append an RFC 1952 gzip stream to `out`.
pub fn compress_into(src: []u8, level: u32, out: &mut Vector<u8>) {
    let mut c = GzipCompressor::new();
    c.compress_into(src, level, out);
}

/// Decompress a single- or multi-member RFC 1952 gzip stream `src` using default limits.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, over-limit, or mismatched input.
pub fn decompress(src: []u8) Result<Vector<u8>, cerr::CompressError> {
    let mut d = GzipDecompressor::new();
    return d.decompress(src);
}

/// Decompress a single- or multi-member RFC 1952 gzip stream `src` enforcing `limits`.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, over-limit, or mismatched input.
pub fn decompress_with(src: []u8, limits: cerr::DecodeLimits) Result<Vector<u8>, cerr::CompressError> {
    let mut d = GzipDecompressor::new();
    return d.decompress_with(src, limits);
}

/// Decompress a single- or multi-member RFC 1952 gzip stream `src` into `out`, returning bytes written.
///
/// Errors: returns [`cerr::CompressError`] on malformed, truncated, over-limit, or mismatched input.
pub fn decompress_into(src: []u8, out: &mut Vector<u8>, limits: cerr::DecodeLimits) Result<usize, cerr::CompressError> {
    let mut d = GzipDecompressor::new();
    return d.decompress_into(src, out, limits);
}

// ============================================================================
// Multi-core parallel gzip compression (valid concatenated RFC 1952 members).
// ============================================================================

// Send+Sync wrapper around a read-only input slice pointer for synchronous `pdata::each_mut_with`.
@derive(Copy)
struct SharedSrcPtr {
    ptr: *const u8,
}

unsafe extend SharedSrcPtr as Send {}
unsafe extend SharedSrcPtr as Sync {}

// Send+Sync wrapper around a mutable output pointer into disjoint member ranges.
@derive(Copy)
struct SharedDstPtr {
    ptr: *mut u8,
}

unsafe extend SharedDstPtr as Send {}
unsafe extend SharedDstPtr as Sync {}

// Send+Sync wrapper around a mutable task array pointer where each chunk is claimed exclusively via atomic index.
@derive(Copy)
struct SharedTaskPtr {
    ptr: *mut ParallelMemberTask,
}

unsafe extend SharedTaskPtr as Send {}
unsafe extend SharedTaskPtr as Sync {}

// Send+Sync wrapper around a shared atomic chunk-stealing counter.
@derive(Copy)
struct SharedCursorPtr {
    ptr: *mut atomics::Atomic<usize>,
}

unsafe extend SharedCursorPtr as Send {}
unsafe extend SharedCursorPtr as Sync {}

struct ParallelMemberTask {
    lo: usize,
    hi: usize,
    out_start: usize,
    worker_idx: usize,
    buf_off: usize,
    comp_len: usize,
}

struct ParallelGzipWorker {
    worker_idx: usize,
    buf: Vector<u8>,
}

@derive(Copy)
struct SharedWorkerBufsPtr {
    ptr: *const SharedSrcPtr,
}

unsafe extend SharedWorkerBufsPtr as Send {}
unsafe extend SharedWorkerBufsPtr as Sync {}

/// Compress `src` across physical CPU cores into a standard concatenated multi-member RFC 1952
/// gzip stream readable by `gunzip`, `zlib`, and [`decompress`].
///
/// Small inputs (`< 256 KiB`) compress directly on the calling thread with zero synchronization.
pub fn compress_parallel(src: []u8, level: u32) Vector<u8> {
    return compress_parallel_with(src, level, pdata::Options::physical_cores(), PARALLEL_MIN_BYTES);
}

/// Compress `src` in parallel with explicit [`pdata::Options`] and minimum parallel threshold.
pub fn compress_parallel_with(src: []u8, level: u32, opts: pdata::Options, min_parallel_bytes: usize) Vector<u8> {
    let n = src.len();
    if n < min_parallel_bytes || n < 2 {
        return compress_level(src, level);
    }
    let workers = if opts.max_workers > 0 {
        opts.max_workers
    } else {
        let pc = topo::physical_cores();
        if pc > 0 {
            pc
        } else {
            4
        }
    };
    if workers <= 1 {
        return compress_level(src, level);
    }

    // Oversubscribe chunks (4x) with dynamic work-stealing so heterogeneous P/E cores balance work
    // with minimal tail straggling while each worker reuses ONE `GzipCompressor` and ONE scratch
    // output arena (zero per-chunk heap allocations).
    let factor: usize = 4;
    let mut num_chunks = workers * factor;
    let min_chunk = if min_parallel_bytes < PARALLEL_MIN_CHUNK {
        let c = min_parallel_bytes / 2;
        if c > 0 {
            c
        } else {
            1
        }
    } else {
        PARALLEL_MIN_CHUNK
    };
    let max_chunks = n / min_chunk;
    if num_chunks > max_chunks {
        num_chunks = max_chunks;
    }
    if num_chunks <= 1 {
        return compress_level(src, level);
    }

    let chunk_len = (n + num_chunks - 1) / num_chunks;
    let mut tasks = Vector::<ParallelMemberTask>::with_capacity(num_chunks);
    let mut lo: usize = 0;
    while lo < n {
        let mut hi = lo + chunk_len;
        if hi > n {
            hi = n;
        }
        tasks.push(ParallelMemberTask { lo: lo, hi: hi, out_start: 0, worker_idx: 0, buf_off: 0, comp_len: 0 });
        lo = hi;
    }
    let actual_chunks = tasks.len();
    let num_workers = if workers < actual_chunks {
        workers
    } else {
        actual_chunks
    };

    let per_worker_est = n / num_workers * 3 / 4 + 4096;
    let mut worker_states = Vector::<ParallelGzipWorker>::with_capacity(num_workers);
    for wi in 0..num_workers {
        worker_states.push(ParallelGzipWorker { worker_idx: wi, buf: Vector::<u8>::new() });
    }

    let shared_src = SharedSrcPtr { ptr: src.as_ptr() };
    let shared_tasks = SharedTaskPtr { ptr: tasks.as_mut_ptr() };
    let mut cursor = atomics::Atomic::<usize>::new(0);
    let shared_cursor = SharedCursorPtr { ptr: &mut cursor };

    let mut run_opts = opts;
    run_opts.schedule = pdata::Schedule::Static;
    run_opts.grain_size = 1;
    run_opts.max_workers = num_workers;

    pdata::each_mut_with(
        &mut worker_states,
        run_opts,
        |w: &mut ParallelGzipWorker| {
            let mut comp = GzipCompressor::new();
            w.buf.reserve(per_worker_est);
            loop {
                let idx = unsafe (*shared_cursor.ptr).fetch_add(1, atomics::MemoryOrder::Relaxed);
                if idx >= actual_chunks {
                    break;
                }
                let slice = unsafe {
                    let task = shared_tasks.ptr + idx;
                    Slice::<u8> { ptr: shared_src.ptr + (*task).lo, len: (*task).hi - (*task).lo }
                };
                let start_off = w.buf.len();
                comp.compress_into(slice, level, &mut w.buf);
                let clen = w.buf.len().wrapping_sub(start_off);
                unsafe {
                    let task = shared_tasks.ptr + idx;
                    (*task).worker_idx = w.worker_idx;
                    (*task).buf_off = start_off;
                    (*task).comp_len = clen;
                }
            }
        },
    );

    let mut total: usize = 0;
    for i in 0..actual_chunks {
        tasks[i].out_start = total;
        total += tasks[i].comp_len;
    }

    let mut worker_ptrs = Vector::<SharedSrcPtr>::with_capacity(num_workers);
    for wi in 0..num_workers {
        worker_ptrs.push(SharedSrcPtr { ptr: worker_states[wi].buf.as_ptr() });
    }
    let shared_wbufs = SharedWorkerBufsPtr { ptr: worker_ptrs.as_ptr() };

    let mut out = Vector::<u8>::with_capacity(total);
    let out_ptr = out.as_mut_ptr();
    if total < 256 * 1024 {
        for i in 0..actual_chunks {
            let mlen = tasks[i].comp_len;
            if mlen > 0 {
                let src_base = worker_states[tasks[i].worker_idx].buf.as_ptr();
                unsafe ptr::copy_nonoverlapping(src_base + tasks[i].buf_off, out_ptr + tasks[i].out_start, mlen);
            }
        }
    } else {
        let shared_dst = SharedDstPtr { ptr: out_ptr };
        pdata::each_mut_with(
            &mut tasks,
            run_opts,
            |t: &mut ParallelMemberTask| {
                let mlen = t.comp_len;
                if mlen > 0 {
                    let src_base = unsafe (*(shared_wbufs.ptr + t.worker_idx)).ptr;
                    unsafe ptr::copy_nonoverlapping(src_base + t.buf_off, shared_dst.ptr + t.out_start, mlen);
                }
            },
        );
    }
    unsafe out.set_len(total);
    return out;
}

// ============================================================================
// Streaming RFC 1952 GzipEncoder<W: Writer> and GzipDecoder<R: Reader>.
// ============================================================================

/// Streaming RFC 1952 gzip encoder wrapping any [`Writer`].
///
/// Call [`GzipEncoder::finish`] after writing all input to flush the final DEFLATE block and
/// trailing little-endian CRC-32 + ISIZE trailer.
pub struct GzipEncoder<W: Writer> {
    inner: Option<W>,
    comp: deflate::DeflateCompressor,
    header: GzipHeader,
    in_buf: Vector<u8>,
    out_buf: Vector<u8>,
    level: u32,
    crc: u32,
    total_in: u32,
    bitbuf: u64,
    bitcount: u32,
    header_written: bool,
}

extend<W: Writer> GzipEncoder<W> {
    /// Create a streaming [`GzipEncoder`] at the default compression level (`6`).
    pub fn new(inner: W) GzipEncoder<W> {
        return GzipEncoder::<W>::with_level(inner, 6);
    }

    /// Create a streaming [`GzipEncoder`] at compression `level` (`0..=12`, clamped).
    pub fn with_level(inner: W, level: u32) GzipEncoder<W> {
        return GzipEncoder::<W>::with_header(inner, level, GzipHeader::new());
    }

    /// Create a streaming [`GzipEncoder`] at compression `level` with explicit [`GzipHeader`] metadata.
    pub fn with_header(inner: W, level: u32, header: GzipHeader) GzipEncoder<W> {
        return GzipEncoder::<W> {
            inner: Some(inner),
            comp: deflate::DeflateCompressor::new(),
            header: header,
            in_buf: Vector::<u8>::with_capacity(STREAM_CHUNK_SIZE),
            out_buf: Vector::<u8>::with_capacity(STREAM_CHUNK_SIZE / 2 + 64),
            level: level,
            crc: 0,
            total_in: 0,
            bitbuf: 0,
            bitcount: 0,
            header_written: false,
        };
    }

    fn flush_chunk(self: &mut GzipEncoder<W>, is_final: bool) Result<Unit, IoError> {
        self.out_buf.clear();
        if !self.header_written {
            write_gzip_header(&self.header, self.level, &mut self.out_buf);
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
            endian::append_le::<u32>(&mut self.out_buf, self.crc);
            endian::append_le::<u32>(&mut self.out_buf, self.total_in);
        }
        if self.out_buf.len() > 0 {
            if let Some(w) = self.inner.as_mut() {
                write_all_to(w, &self.out_buf)?;
            }
            self.out_buf.clear();
        }
        return Ok(Unit {});
    }

    /// Finish the gzip stream, flushing all buffered bytes and the CRC-32 + ISIZE trailer, and return `W`.
    ///
    /// Errors: returns any [`IoError`] raised by the underlying writer.
    pub fn finish(self: GzipEncoder<W>) Result<W, IoError> {
        let mut s = self;
        s.flush_chunk(true)?;
        return Ok(s.inner.take().unwrap());
    }
}

extend<W: Writer> GzipEncoder<W> as Writer {
    pub fn write(self: &mut GzipEncoder<W>, bytes: []u8) Result<usize, IoError> {
        if bytes.len() == 0 {
            return Ok(0);
        }
        self.crc = checksum::crc32(self.crc, bytes);
        self.total_in = self.total_in.wrapping_add(bytes.len() as u32);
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

/// Streaming RFC 1952 gzip decoder supporting concatenated multi-member streams over any [`Reader`].
pub struct GzipDecoder<R: Reader> {
    inner: Option<R>,
    limits: cerr::DecodeLimits,
    out_buf: Vector<u8>,
    out_pos: usize,
    decoded: bool,
}

extend<R: Reader> GzipDecoder<R> {
    /// Create a streaming [`GzipDecoder`] with [`cerr::DecodeLimits::default_limits`].
    pub fn new(inner: R) GzipDecoder<R> {
        return GzipDecoder::<R>::with_limits(inner, cerr::DecodeLimits::default_limits());
    }

    /// Create a streaming [`GzipDecoder`] enforcing `limits`.
    pub fn with_limits(inner: R, limits: cerr::DecodeLimits) GzipDecoder<R> {
        return GzipDecoder::<R> {
            inner: Some(inner),
            limits: limits,
            out_buf: Vector::<u8>::new(),
            out_pos: 0,
            decoded: false,
        };
    }

    /// Consume the decoder and return the underlying [`Reader`].
    pub const fn into_inner(self: GzipDecoder<R>) R {
        let mut s = self;
        return s.inner.take().unwrap();
    }
}

extend<R: Reader> GzipDecoder<R> as Reader {
    pub fn read(self: &mut GzipDecoder<R>, buf: []mut u8) Result<usize, IoError> {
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
            let mut dec = GzipDecompressor::new();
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
