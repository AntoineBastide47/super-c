// LZ4 Frame Format v1.6.4 encoder, decoder, multi-core parallel encoder, and streaming I/O.
// Supports independent and linked (64 KiB rolling dictionary) blocks, optional block/content
// XXH32 checksums, optional 64-bit content size and 32-bit dictionary ID, skippable frames,
// concatenated frames, and bounded decompression (`DecodeLimits`).
import std::compress::checksum as ck;
import std::compress::error as err;
import std::compress::lz4::block as blk;
import std::mem::endian as endian;
import std::mem::ptr;
import std::parallel::atomics as atomics;
import std::parallel::data as pdata;

/// Standard LZ4 Frame v1.6.4 magic number (`0x184D2204`, little-endian on wire).
pub const LZ4F_MAGIC: u32 = 0x184D2204;

/// Lowest magic number in the LZ4 skippable frame range (`0x184D2A50..=0x184D2A5F`).
pub const LZ4F_SKIPPABLE_MAGIC_MIN: u32 = 0x184D2A50;

/// Highest magic number in the LZ4 skippable frame range (`0x184D2A50..=0x184D2A5F`).
pub const LZ4F_SKIPPABLE_MAGIC_MAX: u32 = 0x184D2A5F;

const FLG_VERSION_BITS: u8 = 0x40;
const FLG_VERSION_MASK: u8 = 0xC0;
const FLG_B_INDEP: u8 = 0x20;
const FLG_B_CHECKSUM: u8 = 0x10;
const FLG_C_SIZE: u8 = 0x08;
const FLG_C_CHECKSUM: u8 = 0x04;
const FLG_RESERVED: u8 = 0x02;
const FLG_DICT_ID: u8 = 0x01;
const BD_RESERVED_MASK: u8 = 0x8F;
const BLOCK_UNCOMPRESSED_BIT: u32 = 0x80000000;
const BLOCK_SIZE_MASK: u32 = 0x7FFFFFFF;
const LINKED_DICT_LEN: usize = 65536;

/// Maximum uncompressed block payload size permitted in an LZ4 frame.
@derive(Copy, Eq, Format)
pub enum BlockMaxSize {
    Kb64, /// 64 KiB maximum block size (`BD` code 4)
    Kb256, /// 256 KiB maximum block size (`BD` code 5)
    Mb1, /// 1 MiB maximum block size (`BD` code 6)
    Mb4, /// 4 MiB maximum block size (`BD` code 7, LZ4 CLI default)
}

extend BlockMaxSize {
    /// Return the block size limit in bytes.
    pub const fn bytes(self: BlockMaxSize) usize {
        return switch self {
            BlockMaxSize::Kb64 => 64 * 1024,
            BlockMaxSize::Kb256 => 256 * 1024,
            BlockMaxSize::Mb1 => 1024 * 1024,
            BlockMaxSize::Mb4 => 4 * 1024 * 1024,
        };
    }

    /// Return the 3-bit `BD` field code (`4..=7`) representing `self`.
    pub const fn bd_code(self: BlockMaxSize) u8 {
        return switch self {
            BlockMaxSize::Kb64 => 4,
            BlockMaxSize::Kb256 => 5,
            BlockMaxSize::Mb1 => 6,
            BlockMaxSize::Mb4 => 7,
        };
    }

    /// Decode a 3-bit `BD` field code (`4..=7`) into a [`BlockMaxSize`].
    pub const fn from_bd_code(code: u8) Option<BlockMaxSize> {
        return switch code {
            4 => Some(Kb64),
            5 => Some(Kb256),
            6 => Some(Mb1),
            7 => Some(Mb4),
            _ => None,
        };
    }
}

/// Configuration options controlling LZ4 Frame v1.6.4 encoding.
@derive(Copy, Eq, Format)
pub struct FrameOptions {
    pub block_max_size: BlockMaxSize, /// maximum uncompressed bytes per block (default `Mb4`)
    pub block_independent: bool, /// `true` for independent blocks; `false` for 64 KiB linked blocks
    pub block_checksum: bool, /// emit a 4-byte XXH32 checksum after each data block payload
    pub content_checksum: bool, /// emit a 4-byte XXH32 checksum of all uncompressed data after EndMark
    pub content_size: Option<u64>, /// optional 8-byte uncompressed content length stored in header
    pub dict_id: Option<u32>, /// optional 4-byte preset dictionary identifier stored in header
    pub level: u32, /// compression level (`0`/`1` fast LZ4, `3..=12` LZ4-HC)
}

extend FrameOptions {
    /// Default LZ4 Frame options matching the standard `lz4` CLI (`Mb4`, independent, content checksum, level 1).
    pub const fn default_options() FrameOptions {
        return FrameOptions {
            block_max_size: Mb4,
            block_independent: true,
            block_checksum: false,
            content_checksum: true,
            content_size: None,
            dict_id: None,
            level: 1,
        };
    }
}

extend FrameOptions as Default {
    pub const fn default() FrameOptions {
        return FrameOptions::default_options();
    }
}

/// Parsed metadata from an LZ4 Frame v1.6.4 header descriptor.
@derive(Copy, Eq, Format)
pub struct FrameHeader {
    pub block_max_size: BlockMaxSize, /// maximum uncompressed bytes per block
    pub block_independent: bool, /// whether blocks decode independently or share a 64 KiB rolling prefix
    pub block_checksum: bool, /// whether each data block is followed by a 4-byte XXH32 checksum
    pub content_checksum: bool, /// whether the EndMark is followed by a 4-byte content XXH32 checksum
    pub content_size: Option<u64>, /// optional uncompressed content size declared in the header
    pub dict_id: Option<u32>, /// optional preset dictionary ID declared in the header
}

/// Encode an LZ4 Frame v1.6.4 magic number, descriptor, and header checksum into `out`.
pub fn encode_frame_header(opts: &FrameOptions, out: &mut Vector<u8>) {
    endian::append_le::<u32>(out, LZ4F_MAGIC);
    let desc_start = out.len();

    let mut flg = FLG_VERSION_BITS;
    if opts.block_independent {
        flg |= FLG_B_INDEP;
    }
    if opts.block_checksum {
        flg |= FLG_B_CHECKSUM;
    }
    if opts.content_size.is_some() {
        flg |= FLG_C_SIZE;
    }
    if opts.content_checksum {
        flg |= FLG_C_CHECKSUM;
    }
    if opts.dict_id.is_some() {
        flg |= FLG_DICT_ID;
    }
    let bd = opts.block_max_size.bd_code() << 4;
    out.push(flg);
    out.push(bd);
    if let Some(csz) = opts.content_size {
        endian::append_le::<u64>(out, csz);
    }
    if let Some(did) = opts.dict_id {
        endian::append_le::<u32>(out, did);
    }
    let desc = out.as_slice()[desc_start..out.len()];
    let hc = (ck::xxh32(0, desc) >> 8 & 0xFF) as u8;
    out.push(hc);
}

/// Parse and validate an LZ4 Frame v1.6.4 header starting at `src[0]`.
///
/// Returns `(header, header_len)` on success, or [`err::CompressError`] on magic, flag, or checksum error.
pub const fn decode_frame_header(src: []u8) Result<(FrameHeader, usize), err::CompressError> {
    if src.len() < 7 {
        return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, src.len()));
    }
    let magic = endian::read_le::<u32>(src, 0);
    if magic != LZ4F_MAGIC {
        return Err(err::CompressError::new(err::CompressErrorKind::InvalidHeader, 0));
    }
    let flg = src[4];
    let bd = src[5];
    if (flg & FLG_VERSION_MASK) != FLG_VERSION_BITS {
        return Err(err::CompressError::new(err::CompressErrorKind::InvalidHeader, 4));
    }
    if (flg & FLG_RESERVED) != 0 {
        return Err(err::CompressError::new(err::CompressErrorKind::InvalidHeader, 4));
    }
    if (bd & BD_RESERVED_MASK) != 0 {
        return Err(err::CompressError::new(err::CompressErrorKind::InvalidHeader, 5));
    }
    let bms = switch BlockMaxSize::from_bd_code(bd >> 4 & 0x7) {
        Some(v) => v,
        None => {
            return Err(err::CompressError::new(err::CompressErrorKind::InvalidHeader, 5));
        },
    };

    let has_csize = (flg & FLG_C_SIZE) != 0;
    let has_dict_id = (flg & FLG_DICT_ID) != 0;
    let mut pos: usize = 6;
    let need_extra = if has_csize {
        8usize
    } else {
        0usize
    } + if has_dict_id {
        4usize
    } else {
        0usize
    } + 1usize;
    if src.len() < pos + need_extra {
        return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, src.len()));
    }

    let content_size: Option<u64> = if has_csize {
        let v = endian::read_le::<u64>(src, pos);
        pos = pos.wrapping_add(8);
        Some(v)
    } else {
        None
    };
    let dict_id: Option<u32> = if has_dict_id {
        let v = endian::read_le::<u32>(src, pos);
        pos = pos.wrapping_add(4);
        Some(v)
    } else {
        None
    };

    let expected_hc = (ck::xxh32(0, src[4..pos]) >> 8 & 0xFF) as u8;
    if src[pos] != expected_hc {
        return Err(err::CompressError::new(err::CompressErrorKind::InvalidHeader, pos));
    }
    pos = pos.wrapping_add(1);

    let hdr = FrameHeader {
        block_max_size: bms,
        block_independent: (flg & FLG_B_INDEP) != 0,
        block_checksum: (flg & FLG_B_CHECKSUM) != 0,
        content_checksum: (flg & FLG_C_CHECKSUM) != 0,
        content_size: content_size,
        dict_id: dict_id,
    };
    return Ok((hdr, pos));
}

fn emit_block_from_compressed(raw: []u8, comp: []u8, block_checksum: bool, out: &mut Vector<u8>) {
    let raw_len = raw.len();
    if comp.len() < raw_len {
        endian::append_le::<u32>(out, comp.len() as u32);
        out.extend_from_slice(comp);
        if block_checksum {
            endian::append_le::<u32>(out, ck::xxh32(0, comp));
        }
    } else {
        endian::append_le::<u32>(out, raw_len as u32 | BLOCK_UNCOMPRESSED_BIT);
        out.extend_from_slice(raw);
        if block_checksum {
            endian::append_le::<u32>(out, ck::xxh32(0, raw));
        }
    }
}

/// Compress `src` into an LZ4 Frame v1.6.4 byte vector using default options.
pub fn compress_frame(src: []u8) Vector<u8> {
    let opts = FrameOptions::default_options();
    return compress_frame_with(src, &opts);
}

/// Compress `src` into an LZ4 Frame v1.6.4 byte vector using explicit `opts`.
pub fn compress_frame_with(src: []u8, opts: &FrameOptions) Vector<u8> {
    let mut out = Vector::<u8>::new();
    compress_frame_into(src, opts, &mut out);
    return out;
}

/// Append the LZ4 Frame v1.6.4 encoding of `src` with `opts` into `out`.
pub fn compress_frame_into(src: []u8, opts: &FrameOptions, out: &mut Vector<u8>) {
    encode_frame_header(opts, out);
    let n = src.len();
    let want_cck = opts.content_checksum;
    let mut content_xxh = ck::Xxh32::new(0);
    if n != 0 {
        let bmax = opts.block_max_size.bytes();
        let mut comp = blk::Lz4Compressor::new();

        if opts.block_independent {
            let mut pos: usize = 0;
            while pos < n {
                let mut end = pos.wrapping_add(bmax);
                if end > n {
                    end = n;
                }
                let raw = src[pos..end];
                let raw_len = raw.len();
                let hdr_pos = out.len();
                out.reserve(blk::compress_block_bound(raw_len).wrapping_add(44));
                endian::append_le::<u32>(out, 0u32);
                let pay_pos = out.len();
                if opts.level >= 3 {
                    comp.compress_block_hc_into(raw, opts.level, out);
                } else {
                    comp.compress_block_into(raw, out);
                }
                if want_cck {
                    content_xxh.update(raw);
                }
                let comp_len = out.len().wrapping_sub(pay_pos);
                if comp_len < raw_len {
                    let hdr_le = if ENDIAN == Endian::Big {
                        (comp_len as u32).swap_bytes()
                    } else {
                        comp_len as u32
                    };
                    unsafe ptr::write_unaligned::<u32>(out.as_mut_ptr() + hdr_pos, hdr_le);
                    if opts.block_checksum {
                        let cslice = unsafe Slice::<u8> { ptr: out.as_ptr() + pay_pos, len: comp_len };
                        endian::append_le::<u32>(out, ck::xxh32(0, cslice));
                    }
                } else {
                    unsafe out.set_len(pay_pos);
                    let hdr_word = raw_len as u32 | BLOCK_UNCOMPRESSED_BIT;
                    let hdr_le = if ENDIAN == Endian::Big {
                        hdr_word.swap_bytes()
                    } else {
                        hdr_word
                    };
                    unsafe ptr::write_unaligned::<u32>(out.as_mut_ptr() + hdr_pos, hdr_le);
                    out.extend_from_slice(raw);
                    if opts.block_checksum {
                        endian::append_le::<u32>(out, ck::xxh32(0, raw));
                    }
                }
                pos = end;
            }
        } else {
            // Linked blocks: reuse `comp` across contiguous slices of `src` with zero history copies.
            let ep = comp.begin_linked_session(n, opts.level);
            let mut next_to_update: usize = 0;
            let mut pos: usize = 0;
            while pos < n {
                let mut end = pos.wrapping_add(bmax);
                if end > n {
                    end = n;
                }
                let raw = src[pos..end];
                let raw_len = raw.len();
                let hdr_pos = out.len();
                out.reserve(blk::compress_block_bound(raw_len).wrapping_add(44));
                endian::append_le::<u32>(out, 0u32);
                let pay_pos = out.len();
                comp.compress_linked_range(src, pos, end, 0, opts.level, ep, &mut next_to_update, out);
                if want_cck {
                    content_xxh.update(raw);
                }
                let comp_len = out.len().wrapping_sub(pay_pos);
                if comp_len < raw_len {
                    let hdr_le = if ENDIAN == Endian::Big {
                        (comp_len as u32).swap_bytes()
                    } else {
                        comp_len as u32
                    };
                    unsafe ptr::write_unaligned::<u32>(out.as_mut_ptr() + hdr_pos, hdr_le);
                    if opts.block_checksum {
                        let cslice = unsafe Slice::<u8> { ptr: out.as_ptr() + pay_pos, len: comp_len };
                        endian::append_le::<u32>(out, ck::xxh32(0, cslice));
                    }
                } else {
                    unsafe out.set_len(pay_pos);
                    let hdr_word = raw_len as u32 | BLOCK_UNCOMPRESSED_BIT;
                    let hdr_le = if ENDIAN == Endian::Big {
                        hdr_word.swap_bytes()
                    } else {
                        hdr_word
                    };
                    unsafe ptr::write_unaligned::<u32>(out.as_mut_ptr() + hdr_pos, hdr_le);
                    out.extend_from_slice(raw);
                    if opts.block_checksum {
                        endian::append_le::<u32>(out, ck::xxh32(0, raw));
                    }
                }
                pos = end;
            }
        }
    }

    // EndMark (`0x00000000`) and optional content XXH32 checksum.
    endian::append_le::<u32>(out, 0u32);
    if want_cck {
        endian::append_le::<u32>(out, content_xxh.digest());
    }
}

// ============================================================================
// Multi-core parallel LZ4 Frame encoder (bit-exact with `compress_frame_with`).
// ============================================================================

// Safety: read-only pointer into caller-owned `src` for the synchronous duration of `pdata::each_mut_with`.
@derive(Copy)
struct SharedInPtr {
    ptr: *const u8,
}

unsafe extend SharedInPtr as Send {}
unsafe extend SharedInPtr as Sync {}

// Safety: each worker writes strictly to its disjoint byte range `[out_offset, out_offset + total_len)`.
@derive(Copy)
struct SharedOutPtr {
    ptr: *mut u8,
}

unsafe extend SharedOutPtr as Send {}
unsafe extend SharedOutPtr as Sync {}

// Safety: each worker claims a unique block index via atomic fetch_add and writes only to that slot.
@derive(Copy)
struct SharedMetaPtr {
    ptr: *mut FrameBlockMeta,
}

unsafe extend SharedMetaPtr as Send {}
unsafe extend SharedMetaPtr as Sync {}

// Safety: points to the synchronous stack-owned atomic work cursor for the duration of Phase 1.
@derive(Copy)
struct SharedCursorPtr {
    ptr: *const atomics::Atomic<usize>,
}

unsafe extend SharedCursorPtr as Send {}
unsafe extend SharedCursorPtr as Sync {}

// Safety: read-only table of per-worker compressed buffer base pointers for Phase 3 scatter.
@derive(Copy)
struct SharedWorkerBufsPtr {
    ptr: *const SharedInPtr,
}

unsafe extend SharedWorkerBufsPtr as Send {}
unsafe extend SharedWorkerBufsPtr as Sync {}

struct FrameBlockMeta {
    lo: usize,
    hi: usize,
    worker_idx: usize,
    buf_off: usize,
    comp_len: usize,
    stored_uncompressed: bool,
    block_ck: u32,
    out_offset: usize,
}

struct WorkerArena {
    worker_idx: usize,
    buf: Vector<u8>,
    content_ck: u32,
}

/// Compress `src` into an LZ4 Frame v1.6.4 byte vector in parallel across physical cores.
///
/// Produces bit-for-bit identical output to [`compress_frame_with`]. Parallelizes independent blocks
/// whenever `opts.block_independent` is `true` and `src.len() >= 2 * opts.block_max_size.bytes()`;
/// otherwise delegates directly to [`compress_frame_with`].
pub fn compress_frame_parallel(src: []u8, opts: &FrameOptions) Vector<u8> {
    let bmax = opts.block_max_size.bytes();
    let n = src.len();
    if !opts.block_independent || n < bmax.wrapping_mul(2) {
        return compress_frame_with(src, opts);
    }

    let num_blocks = n.wrapping_add(bmax.wrapping_sub(1)) / bmax;
    let mut blocks = Vector::<FrameBlockMeta>::with_capacity(num_blocks);
    let mut lo: usize = 0;
    while lo < n {
        let mut hi = lo.wrapping_add(bmax);
        if hi > n {
            hi = n;
        }
        blocks.push(
            FrameBlockMeta {
                lo: lo,
                hi: hi,
                worker_idx: 0,
                buf_off: 0,
                comp_len: 0,
                stored_uncompressed: false,
                block_ck: 0,
                out_offset: 0,
            },
        );
        lo = hi;
    }

    let mut run_opts = pdata::Options::physical_cores();
    run_opts.grain_size = 1;
    let phys = if run_opts.max_workers > 0 {
        run_opts.max_workers
    } else {
        1usize
    };
    let want_cck = opts.content_checksum;
    let want_bck = opts.block_checksum;
    let level = opts.level;
    let max_useful = num_blocks.wrapping_add(
        if want_cck {
            1usize
        } else {
            0usize
        },
    );
    let nw = if phys < max_useful {
        phys
    } else {
        max_useful
    };

    let mut workers = Vector::<WorkerArena>::with_capacity(nw);
    for wi in 0..nw {
        workers.push(WorkerArena { worker_idx: wi, buf: Vector::<u8>::new(), content_ck: 0 });
    }

    let next_block = atomics::Atomic::<usize>::new(0);
    let shared_in = SharedInPtr { ptr: src.as_ptr() };
    let shared_blocks = SharedMetaPtr { ptr: blocks.as_mut_ptr() };
    let shared_cursor = SharedCursorPtr { ptr: &next_block };

    // Phase 1: Overlap full-input XXH32 content checksum on worker 0 concurrently with dynamic
    // block compression across all remaining workers; each worker reuses one Lz4Compressor and
    // one magazine-friendly output arena to eliminate per-block hash resets and malloc/free churn.
    pdata::each_mut_with(
        &mut workers,
        run_opts,
        |w: &mut WorkerArena| {
            if want_cck && w.worker_idx == 0 {
                let full = unsafe Slice::<u8> { ptr: shared_in.ptr, len: n };
                w.content_ck = ck::xxh32(0, full);
            }
            let first = unsafe (*shared_cursor.ptr).fetch_add(1, atomics::MemoryOrder::Relaxed);
            if first >= num_blocks {
                return;
            }
            let mut comp = blk::Lz4Compressor::new();
            let est_blocks = num_blocks / nw + 1;
            let init_cap = blk::compress_block_bound(bmax).wrapping_add(64);
            let want_cap = if est_blocks > 1 {
                init_cap.wrapping_add(bmax >> 1)
            } else {
                init_cap
            };
            w.buf.reserve(want_cap);

            let mut idx = first;
            while idx < num_blocks {
                let m = unsafe {
                    shared_blocks.ptr + idx
                };
                let blo = unsafe (*m).lo;
                let bhi = unsafe (*m).hi;
                let raw_len = bhi.wrapping_sub(blo);
                let raw = unsafe Slice::<u8> { ptr: shared_in.ptr + blo, len: raw_len };
                let start_off = w.buf.len();
                if level >= 3 {
                    comp.compress_block_hc_into(raw, level, &mut w.buf);
                } else {
                    comp.compress_block_into(raw, &mut w.buf);
                }
                let clen = w.buf.len().wrapping_sub(start_off);
                if clen < raw_len {
                    unsafe {
                        (*m).worker_idx = w.worker_idx;
                        (*m).buf_off = start_off;
                        (*m).comp_len = clen;
                        (*m).stored_uncompressed = false;
                    }
                    if want_bck {
                        let cslice = unsafe Slice::<u8> { ptr: w.buf.as_ptr() + start_off, len: clen };
                        unsafe {
                            (*m).block_ck = ck::xxh32(0, cslice);
                        }
                    }
                } else {
                    w.buf.truncate(start_off);
                    unsafe {
                        (*m).stored_uncompressed = true;
                    }
                    if want_bck {
                        unsafe {
                            (*m).block_ck = ck::xxh32(0, raw);
                        }
                    }
                }
                idx = unsafe (*shared_cursor.ptr).fetch_add(1, atomics::MemoryOrder::Relaxed);
            }
        },
    );

    // Phase 2: Serial frame header + exact output offset prefix sum.
    let mut header_buf = Vector::<u8>::with_capacity(16);
    encode_frame_header(opts, &mut header_buf);
    let mut total_size = header_buf.len();
    let bck_bytes: usize = if want_bck {
        4
    } else {
        0
    };
    for i in 0..blocks.len() {
        blocks[i].out_offset = total_size;
        let pay_len = if blocks[i].stored_uncompressed {
            blocks[i].hi.wrapping_sub(blocks[i].lo)
        } else {
            blocks[i].comp_len
        };
        total_size = total_size.wrapping_add(4).wrapping_add(pay_len).wrapping_add(bck_bytes);
    }
    let endmark_offset = total_size;
    total_size = total_size.wrapping_add(4);
    if want_cck {
        total_size = total_size.wrapping_add(4);
    }

    let mut out = Vector::<u8>::with_capacity(total_size);
    let out_ptr = out.as_mut_ptr();
    unsafe ptr::copy_nonoverlapping(header_buf.as_ptr(), out_ptr, header_buf.len());

    let mut worker_ptrs = Vector::<SharedInPtr>::with_capacity(nw);
    for wi in 0..nw {
        worker_ptrs.push(SharedInPtr { ptr: workers[wi].buf.as_ptr() });
    }
    let shared_wbufs = SharedWorkerBufsPtr { ptr: worker_ptrs.as_ptr() };
    let shared_out = SharedOutPtr { ptr: out_ptr };

    // Phase 3: Parallel scatter of each block header + payload + optional block checksum.
    pdata::each_mut_with(
        &mut blocks,
        run_opts,
        |b: &mut FrameBlockMeta| {
            let mut dst = unsafe {
                shared_out.ptr + b.out_offset
            };
            let raw_len = b.hi.wrapping_sub(b.lo);
            let hdr_word: u32 = if b.stored_uncompressed {
                raw_len as u32 | BLOCK_UNCOMPRESSED_BIT
            } else {
                b.comp_len as u32
            };
            let hdr_le = if ENDIAN == Endian::Big {
                hdr_word.swap_bytes()
            } else {
                hdr_word
            };
            unsafe ptr::write_unaligned::<u32>(dst, hdr_le);
            dst = unsafe {
                dst + 4
            };
            if b.stored_uncompressed {
                unsafe ptr::copy_nonoverlapping(shared_in.ptr + b.lo, dst, raw_len);
                dst = unsafe {
                    dst + raw_len
                };
            } else {
                let src_base = unsafe (*(shared_wbufs.ptr + b.worker_idx)).ptr;
                unsafe ptr::copy_nonoverlapping(src_base + b.buf_off, dst, b.comp_len);
                dst = unsafe {
                    dst + b.comp_len
                };
            }
            if want_bck {
                let ck_le = if ENDIAN == Endian::Big {
                    b.block_ck.swap_bytes()
                } else {
                    b.block_ck
                };
                unsafe ptr::write_unaligned::<u32>(dst, ck_le);
            }
        },
    );

    // EndMark (`0x00000000`) and already-computed content XXH32 checksum.
    unsafe ptr::write_unaligned::<u32>(out_ptr + endmark_offset, 0u32);
    if want_cck {
        let cck = workers[0].content_ck;
        let cck_le = if ENDIAN == Endian::Big {
            cck.swap_bytes()
        } else {
            cck
        };
        unsafe ptr::write_unaligned::<u32>(out_ptr + endmark_offset.wrapping_add(4), cck_le);
    }
    unsafe out.set_len(total_size);
    return out;
}

// ============================================================================
// One-shot LZ4 Frame decoder (skippable frames, concatenated frames, linked/indep).
// ============================================================================

/// Decompress one or more concatenated LZ4 v1.6.4 frames using [`err::DecodeLimits::default_limits`].
pub fn decompress_frame(src: []u8) Result<Vector<u8>, err::CompressError> {
    return decompress_frame_with(src, err::DecodeLimits::default_limits());
}

/// Decompress one or more concatenated LZ4 v1.6.4 frames enforcing `limits`.
pub fn decompress_frame_with(src: []u8, limits: err::DecodeLimits) Result<Vector<u8>, err::CompressError> {
    let mut out = Vector::<u8>::new();
    let _ = decompress_frame_into(src, limits, &mut out)?;
    return Ok(out);
}

/// Decompress one or more concatenated LZ4 v1.6.4 frames (including skippable frames) into `out`.
///
/// Returns the total uncompressed byte count appended; on error `out` is restored to its prior length.
pub fn decompress_frame_into(src: []u8, limits: err::DecodeLimits, out: &mut Vector<u8>) Result<
    usize,
    err::CompressError
> {
    let base_len = out.len();
    let sn = src.len();
    if sn == 0 {
        return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, 0));
    }

    let mut pos: usize = 0;
    let mut total_written: usize = 0;

    while pos < sn {
        if sn.wrapping_sub(pos) < 4 {
            out.truncate(base_len);
            return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, pos));
        }
        let magic = endian::read_le::<u32>(src, pos);

        // Skippable frame (`0x184D2A50..=0x184D2A5F`).
        if magic >= LZ4F_SKIPPABLE_MAGIC_MIN && magic <= LZ4F_SKIPPABLE_MAGIC_MAX {
            if sn.wrapping_sub(pos) < 8 {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, pos));
            }
            let skip_len = endian::read_le::<u32>(src, pos.wrapping_add(4)) as usize;
            pos = pos.wrapping_add(8);
            if skip_len > sn.wrapping_sub(pos) {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, pos));
            }
            pos = pos.wrapping_add(skip_len);
            continue;
        }

        let (hdr, hlen) = switch decode_frame_header(src[pos..sn]) {
            Ok(v) => v,
            Err(e) => {
                out.truncate(base_len);
                return Err(err::CompressError::new(e.kind, pos.wrapping_add(e.offset)));
            },
        };
        pos = pos.wrapping_add(hlen);

        let bmax = hdr.block_max_size.bytes();
        let want_cck = hdr.content_checksum;
        let mut content_xxh = ck::Xxh32::new(0);

        // Pre-validate declared content size against `limits` before reserving output memory.
        if let Some(csz) = hdr.content_size {
            let max_u64 = usize::MAX as u64;
            if csz > max_u64 {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, pos));
            }
            let csz_u = csz as usize;
            if csz_u > usize::MAX.wrapping_sub(total_written) || limits.exceeds(total_written.wrapping_add(csz_u)) {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, pos));
            }
            // Cap initial pre-reservation to avoid OOM on crafted headers claiming huge sizes.
            let cap_hint = if csz_u > 16 * 1024 * 1024 {
                16 * 1024 * 1024
            } else {
                csz_u
            };
            out.reserve(cap_hint);
        }

        let mut frame_written: usize = 0;

        loop {
            if sn.wrapping_sub(pos) < 4 {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, pos));
            }
            let block_hdr = endian::read_le::<u32>(src, pos);
            pos = pos.wrapping_add(4);
            if block_hdr == 0 {
                break;
            }

            let is_uncompressed = (block_hdr & BLOCK_UNCOMPRESSED_BIT) != 0;
            let bsize = (block_hdr & BLOCK_SIZE_MASK) as usize;
            if bsize > bmax {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, pos));
            }
            if bsize > sn.wrapping_sub(pos) {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, pos));
            }
            let payload = src[pos..pos.wrapping_add(bsize)];
            pos = pos.wrapping_add(bsize);

            if hdr.block_checksum {
                if sn.wrapping_sub(pos) < 4 {
                    out.truncate(base_len);
                    return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, pos));
                }
                let expected_bck = endian::read_le::<u32>(src, pos);
                pos = pos.wrapping_add(4);
                if ck::xxh32(0, payload) != expected_bck {
                    out.truncate(base_len);
                    return Err(err::CompressError::new(err::CompressErrorKind::ChecksumMismatch, pos.wrapping_sub(4)));
                }
            }

            let mut max_block_out = bmax;
            if limits.max_output_size != 0 {
                let rem_limit = limits.max_output_size.wrapping_sub(total_written);
                if rem_limit < max_block_out {
                    max_block_out = rem_limit;
                }
            }

            let blk_out_start = out.len();
            if is_uncompressed {
                if bsize > max_block_out {
                    out.truncate(base_len);
                    return Err(err::CompressError::new(err::CompressErrorKind::OutputLimitExceeded, total_written));
                }
                out.extend_from_slice(payload);
                frame_written = frame_written.wrapping_add(bsize);
                total_written = total_written.wrapping_add(bsize);
            } else {
                let prefix_len = if hdr.block_independent {
                    0usize
                } else if frame_written > LINKED_DICT_LEN {
                    LINKED_DICT_LEN
                } else {
                    frame_written
                };
                let dec_res = blk::decompress_block_with_prefix(payload, prefix_len, max_block_out, out);
                switch dec_res {
                    Ok(dec_n) => {
                        frame_written = frame_written.wrapping_add(dec_n);
                        total_written = total_written.wrapping_add(dec_n);
                    },
                    Err(e) => {
                        out.truncate(base_len);
                        return Err(err::CompressError::new(e.kind, pos.wrapping_sub(bsize).wrapping_add(e.offset)));
                    },
                }
            }
            if want_cck {
                content_xxh.update(out.as_slice()[blk_out_start..out.len()]);
            }
        }

        if want_cck {
            if sn.wrapping_sub(pos) < 4 {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::UnexpectedEof, pos));
            }
            let expected_cck = endian::read_le::<u32>(src, pos);
            pos = pos.wrapping_add(4);
            if content_xxh.digest() != expected_cck {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::ChecksumMismatch, pos.wrapping_sub(4)));
            }
        }

        if let Some(csz) = hdr.content_size {
            if frame_written as u64 != csz {
                out.truncate(base_len);
                return Err(err::CompressError::new(err::CompressErrorKind::CorruptData, pos));
            }
        }
    }

    return Ok(total_written);
}

// ============================================================================
// Streaming `Lz4Encoder<W: Writer>` and `Lz4Decoder<R: Reader>`.
// ============================================================================

fn write_all_bytes<W: Writer>(w: &mut W, data: []u8) Result<Unit, IoError> {
    let mut off: usize = 0;
    while off < data.len() {
        let n = w.write(data[off..data.len()])?;
        if n == 0 {
            return Err(IoError::new(IoErrorKind::Other, IoOp::Write));
        }
        off = off.wrapping_add(n);
    }
    return Ok(Unit {});
}

// Read exactly `buf.len()` bytes from `r`, returning `Ok(false)` on clean EOF at byte 0,
// `Ok(true)` when filled, or `Err(UnexpectedEnd)` on partial EOF.
fn read_exact_or_eof<R: Reader>(r: &mut R, buf: []mut u8) Result<bool, IoError> {
    let mut off: usize = 0;
    while off < buf.len() {
        let n = r.read(buf[off..buf.len()])?;
        if n == 0 {
            if off == 0 {
                return Ok(false);
            }
            return Err(IoError::new(IoErrorKind::UnexpectedEnd, IoOp::Read));
        }
        off = off.wrapping_add(n);
    }
    return Ok(true);
}

fn read_exact_bytes<R: Reader>(r: &mut R, buf: []mut u8) Result<Unit, IoError> {
    let ok = read_exact_or_eof(r, buf)?;
    if !ok {
        return Err(IoError::new(IoErrorKind::UnexpectedEnd, IoOp::Read));
    }
    return Ok(Unit {});
}

/// Streaming LZ4 Frame v1.6.4 encoder implementing [`Writer`].
///
/// Buffers incoming bytes up to `opts.block_max_size`, emits compressed (or uncompressed fallback)
/// blocks, and writes the EndMark and optional content XXH32 checksum on [`Lz4Encoder::finish`].
pub struct Lz4Encoder<W: Writer> {
    writer: Option<W>,
    opts: FrameOptions,
    header_written: bool,
    comp: blk::Lz4Compressor,
    buf: Vector<u8>,
    prefix_len: usize,
    out_block: Vector<u8>,
    content_xxh: ck::Xxh32,
}

extend<W: Writer> Lz4Encoder<W> {
    /// Create a streaming [`Lz4Encoder`] wrapping `writer` with default [`FrameOptions`].
    pub fn new(writer: W) Lz4Encoder<W> {
        return Lz4Encoder::<W>::with_options(writer, FrameOptions::default_options());
    }

    /// Create a streaming [`Lz4Encoder`] wrapping `writer` with explicit [`FrameOptions`].
    pub fn with_options(writer: W, opts: FrameOptions) Lz4Encoder<W> {
        return Lz4Encoder::<W> {
            writer: Some(writer),
            opts: opts,
            header_written: false,
            comp: blk::Lz4Compressor::new(),
            buf: Vector::<u8>::new(),
            prefix_len: 0,
            out_block: Vector::<u8>::new(),
            content_xxh: ck::Xxh32::new(0),
        };
    }

    fn ensure_header(self: &mut Lz4Encoder<W>) Result<Unit, IoError> {
        if !self.header_written {
            self.out_block.clear();
            encode_frame_header(&self.opts, &mut self.out_block);
            if let Some(w) = &mut self.writer {
                write_all_bytes(w, &self.out_block)?;
            } else {
                return Err(IoError::new(IoErrorKind::Closed, IoOp::Write));
            }
            self.header_written = true;
        }
        return Ok(Unit {});
    }

    fn flush_current_block(self: &mut Lz4Encoder<W>) Result<Unit, IoError> {
        let block_len = self.buf.len().wrapping_sub(self.prefix_len);
        if block_len == 0 {
            return Ok(Unit {});
        }
        self.ensure_header()?;
        let start = self.prefix_len;
        let end = self.buf.len();

        if self.opts.content_checksum {
            self.content_xxh.update(self.buf.as_slice()[start..end]);
        }

        let mut scratch = Vector::<u8>::new();
        if self.opts.block_independent || start == 0 {
            let raw = self.buf.as_slice()[start..end];
            if self.opts.level >= 3 {
                self.comp.compress_block_hc_into(raw, self.opts.level, &mut scratch);
            } else {
                self.comp.compress_block_into(raw, &mut scratch);
            }
        } else {
            let ep = self.comp.begin_linked_session(end, self.opts.level);
            let mut next_to_update: usize = 0;
            if self.opts.level < 3 {
                self.comp.seed_fast_prefix(&self.buf, start, ep);
            }
            self.comp.compress_linked_range(
                &self.buf,
                start,
                end,
                0,
                self.opts.level,
                ep,
                &mut next_to_update,
                &mut scratch,
            );
        }

        self.out_block.clear();
        emit_block_from_compressed(
            self.buf.as_slice()[start..end],
            &scratch,
            self.opts.block_checksum,
            &mut self.out_block,
        );
        if let Some(w) = &mut self.writer {
            write_all_bytes(w, &self.out_block)?;
        } else {
            return Err(IoError::new(IoErrorKind::Closed, IoOp::Write));
        }

        if self.opts.block_independent {
            self.buf.clear();
            self.prefix_len = 0;
        } else {
            let total = self.buf.len();
            let keep = if total > LINKED_DICT_LEN {
                LINKED_DICT_LEN
            } else {
                total
            };
            if keep != 0 && total > keep {
                let src_off = total.wrapping_sub(keep);
                unsafe ptr::copy(self.buf.as_ptr() + src_off, self.buf.as_mut_ptr(), keep);
            }
            self.buf.truncate(keep);
            self.prefix_len = keep;
        }
        return Ok(Unit {});
    }

    /// Flush any buffered uncompressed data as a completed LZ4 block to the underlying writer.
    pub fn flush(self: &mut Lz4Encoder<W>) Result<Unit, IoError> {
        return self.flush_current_block();
    }

    /// Finish the LZ4 frame (flushing pending bytes, EndMark, and optional content checksum) and
    /// return the underlying writer `W`.
    pub fn finish(self: Lz4Encoder<W>) Result<W, IoError> {
        let mut s = self;
        s.ensure_header()?;
        s.flush_current_block()?;
        s.out_block.clear();
        endian::append_le::<u32>(&mut s.out_block, 0u32);
        if s.opts.content_checksum {
            endian::append_le::<u32>(&mut s.out_block, s.content_xxh.digest());
        }
        if let Some(w) = &mut s.writer {
            write_all_bytes(w, &s.out_block)?;
        } else {
            return Err(IoError::new(IoErrorKind::Closed, IoOp::Write));
        }
        return Ok(replace(&mut s.writer, Option::<W>::None).unwrap());
    }
}

extend<W: Writer> Lz4Encoder<W> as Writer {
    pub fn write(self: &mut Lz4Encoder<W>, bytes: []u8) Result<usize, IoError> {
        if bytes.len() == 0 {
            return Ok(0);
        }
        let bmax = self.opts.block_max_size.bytes();
        let mut off: usize = 0;
        while off < bytes.len() {
            let buffered = self.buf.len().wrapping_sub(self.prefix_len);
            let space = bmax.wrapping_sub(buffered);
            let rem = bytes.len().wrapping_sub(off);
            let take = if rem < space {
                rem
            } else {
                space
            };
            self.buf.extend_from_slice(bytes[off..off.wrapping_add(take)]);
            off = off.wrapping_add(take);
            if self.buf.len().wrapping_sub(self.prefix_len) >= bmax {
                self.flush_current_block()?;
            }
        }
        return Ok(bytes.len());
    }
}

const DEC_NEED_FRAME: u8 = 0;
const DEC_IN_BLOCKS: u8 = 1;
const DEC_DONE: u8 = 2;

fn update_linked_dict(dict: &mut Vector<u8>, block: []u8) {
    let blen = block.len();
    if blen == 0 {
        return;
    }
    if blen >= LINKED_DICT_LEN {
        dict.clear();
        dict.extend_from_slice(block[blen.wrapping_sub(LINKED_DICT_LEN)..blen]);
        return;
    }
    let dlen = dict.len();
    if dlen.wrapping_add(blen) <= LINKED_DICT_LEN {
        dict.extend_from_slice(block);
        return;
    }
    let drop_n = dlen.wrapping_add(blen).wrapping_sub(LINKED_DICT_LEN);
    let keep_n = dlen.wrapping_sub(drop_n);
    if keep_n != 0 {
        unsafe ptr::copy(dict.as_ptr() + drop_n, dict.as_mut_ptr(), keep_n);
    }
    dict.truncate(keep_n);
    dict.extend_from_slice(block);
}

/// Streaming LZ4 Frame v1.6.4 decoder implementing [`Reader`].
///
/// Decodes arbitrary chunked streams including linked blocks, skippable frames, concatenated frames,
/// and block/content XXH32 verification while enforcing [`err::DecodeLimits`].
pub struct Lz4Decoder<R: Reader> {
    reader: Option<R>,
    limits: err::DecodeLimits,
    state: u8,
    hdr: FrameHeader,
    in_buf: Vector<u8>,
    out_buf: Vector<u8>,
    out_pos: usize,
    dict: Vector<u8>,
    content_xxh: ck::Xxh32,
    frame_written: usize,
    total_written: usize,
}

extend<R: Reader> Lz4Decoder<R> {
    /// Create a streaming [`Lz4Decoder`] wrapping `reader` with [`err::DecodeLimits::default_limits`].
    pub fn new(reader: R) Lz4Decoder<R> {
        return Lz4Decoder::<R>::with_limits(reader, err::DecodeLimits::default_limits());
    }

    /// Create a streaming [`Lz4Decoder`] wrapping `reader` with explicit `limits`.
    pub fn with_limits(reader: R, limits: err::DecodeLimits) Lz4Decoder<R> {
        return Lz4Decoder::<R> {
            reader: Some(reader),
            limits: limits,
            state: DEC_NEED_FRAME,
            hdr: FrameHeader {
                block_max_size: Mb4,
                block_independent: true,
                block_checksum: false,
                content_checksum: false,
                content_size: None,
                dict_id: None,
            },
            in_buf: Vector::<u8>::new(),
            out_buf: Vector::<u8>::new(),
            out_pos: 0,
            dict: Vector::<u8>::new(),
            content_xxh: ck::Xxh32::new(0),
            frame_written: 0,
            total_written: 0,
        };
    }

    /// Consume the decoder and return the underlying reader `R`.
    pub const fn into_inner(self: Lz4Decoder<R>) R {
        let mut s = self;
        return replace(&mut s.reader, Option::<R>::None).unwrap();
    }

    fn read_exact_or_eof_inner(self: &mut Lz4Decoder<R>, buf: []mut u8) Result<bool, IoError> {
        if let Some(r) = &mut self.reader {
            return read_exact_or_eof(r, buf);
        }
        return Err(IoError::new(IoErrorKind::Closed, IoOp::Read));
    }

    fn read_exact_inner(self: &mut Lz4Decoder<R>, buf: []mut u8) Result<Unit, IoError> {
        if let Some(r) = &mut self.reader {
            return read_exact_bytes(r, buf);
        }
        return Err(IoError::new(IoErrorKind::Closed, IoOp::Read));
    }

    fn read_next_frame_header(self: &mut Lz4Decoder<R>) Result<bool, IoError> {
        loop {
            let mut magic_bytes: [u8; 4] = [0; 4];
            let got = self.read_exact_or_eof_inner(magic_bytes)?;
            if !got {
                self.state = DEC_DONE;
                return Ok(false);
            }
            let magic = endian::read_le::<u32>(magic_bytes, 0);
            if magic >= LZ4F_SKIPPABLE_MAGIC_MIN && magic <= LZ4F_SKIPPABLE_MAGIC_MAX {
                let mut sz_bytes: [u8; 4] = [0; 4];
                self.read_exact_inner(sz_bytes)?;
                let mut skip_rem = endian::read_le::<u32>(sz_bytes, 0) as usize;
                let mut drain: [u8; 256] = [0; 256];
                while skip_rem > 0 {
                    let want = if skip_rem > 256 {
                        256
                    } else {
                        skip_rem
                    };
                    self.read_exact_inner(drain[0..want])?;
                    skip_rem = skip_rem.wrapping_sub(want);
                }
                continue;
            }
            if magic != LZ4F_MAGIC {
                return Err(IoError::new(IoErrorKind::InvalidData, IoOp::Read));
            }
            let mut hdr_buf: [u8; 19] = [0; 19];
            for k in 0..4usize {
                hdr_buf[k] = magic_bytes[k];
            }
            self.read_exact_inner(hdr_buf[4..6])?;
            let flg = hdr_buf[4];
            let mut hlen: usize = 6;
            if (flg & FLG_C_SIZE) != 0 {
                self.read_exact_inner(hdr_buf[hlen..hlen + 8])?;
                hlen = hlen.wrapping_add(8);
            }
            if (flg & FLG_DICT_ID) != 0 {
                self.read_exact_inner(hdr_buf[hlen..hlen + 4])?;
                hlen = hlen.wrapping_add(4);
            }
            self.read_exact_inner(hdr_buf[hlen..hlen + 1])?;
            hlen = hlen.wrapping_add(1);

            let (hdr, _) = switch decode_frame_header(hdr_buf[0..hlen]) {
                Ok(v) => v,
                Err(e) => {
                    return Err(e.to_io_error(IoOp::Read));
                },
            };
            if let Some(csz) = hdr.content_size {
                if csz > usize::MAX as u64 || self.limits.exceeds(self.total_written.wrapping_add(csz as usize)) {
                    return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::Read));
                }
            }
            self.hdr = hdr;
            self.content_xxh = ck::Xxh32::new(0);
            self.frame_written = 0;
            self.dict.clear();
            self.state = DEC_IN_BLOCKS;
            return Ok(true);
        }
    }

    fn fill_next_block(self: &mut Lz4Decoder<R>) Result<bool, IoError> {
        loop {
            if self.state == DEC_DONE {
                return Ok(false);
            }
            if self.state == DEC_NEED_FRAME {
                if !self.read_next_frame_header()? {
                    return Ok(false);
                }
            }

            let mut bh_bytes: [u8; 4] = [0; 4];
            self.read_exact_inner(bh_bytes)?;
            let block_hdr = endian::read_le::<u32>(bh_bytes, 0);
            if block_hdr == 0 {
                if self.hdr.content_checksum {
                    let mut cck_bytes: [u8; 4] = [0; 4];
                    self.read_exact_inner(cck_bytes)?;
                    let want = endian::read_le::<u32>(cck_bytes, 0);
                    if self.content_xxh.digest() != want {
                        return Err(IoError::new(IoErrorKind::InvalidData, IoOp::Read));
                    }
                }
                if let Some(csz) = self.hdr.content_size {
                    if self.frame_written as u64 != csz {
                        return Err(IoError::new(IoErrorKind::InvalidData, IoOp::Read));
                    }
                }
                self.state = DEC_NEED_FRAME;
                continue;
            }

            let is_uncompressed = (block_hdr & BLOCK_UNCOMPRESSED_BIT) != 0;
            let bsize = (block_hdr & BLOCK_SIZE_MASK) as usize;
            let bmax = self.hdr.block_max_size.bytes();
            if bsize > bmax {
                return Err(IoError::new(IoErrorKind::InvalidData, IoOp::Read));
            }

            self.in_buf.clear();
            self.in_buf.resize_default(bsize);
            if let Some(r) = &mut self.reader {
                read_exact_bytes(r, &mut self.in_buf)?;
            } else {
                return Err(IoError::new(IoErrorKind::Closed, IoOp::Read));
            }

            if self.hdr.block_checksum {
                let mut bck_bytes: [u8; 4] = [0; 4];
                self.read_exact_inner(bck_bytes)?;
                let want = endian::read_le::<u32>(bck_bytes, 0);
                if ck::xxh32(0, &self.in_buf) != want {
                    return Err(IoError::new(IoErrorKind::InvalidData, IoOp::Read));
                }
            }

            let mut max_out = bmax;
            if self.limits.max_output_size != 0 {
                let rem = self.limits.max_output_size.wrapping_sub(self.total_written);
                if rem < max_out {
                    max_out = rem;
                }
            }

            self.out_buf.clear();
            self.out_pos = 0;
            if is_uncompressed {
                if bsize > max_out {
                    return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::Read));
                }
                self.out_buf.extend_from_slice(&self.in_buf);
            } else {
                let res = if self.hdr.block_independent {
                    blk::decompress_block_with_limits(&self.in_buf, max_out, &mut self.out_buf)
                } else {
                    blk::decompress_block_with_dict(&self.in_buf, &self.dict, max_out, &mut self.out_buf)
                };
                if let Err(e) = res {
                    return Err(e.to_io_error(IoOp::Read));
                }
            }

            let dec_len = self.out_buf.len();
            if self.hdr.content_checksum {
                self.content_xxh.update(&self.out_buf);
            }
            if !self.hdr.block_independent {
                update_linked_dict(&mut self.dict, &self.out_buf);
            }
            self.frame_written = self.frame_written.wrapping_add(dec_len);
            self.total_written = self.total_written.wrapping_add(dec_len);
            if dec_len != 0 {
                return Ok(true);
            }
        }
    }
}

extend<R: Reader> Lz4Decoder<R> as Reader {
    pub fn read(self: &mut Lz4Decoder<R>, buf: []mut u8) Result<usize, IoError> {
        if buf.len() == 0 {
            return Ok(0);
        }
        if self.out_pos >= self.out_buf.len() {
            if !self.fill_next_block()? {
                return Ok(0);
            }
        }
        let avail = self.out_buf.len().wrapping_sub(self.out_pos);
        let take = if buf.len() < avail {
            buf.len()
        } else {
            avail
        };
        unsafe ptr::copy_nonoverlapping(self.out_buf.as_ptr() + self.out_pos, buf.as_mut_ptr(), take);
        self.out_pos = self.out_pos.wrapping_add(take);
        return Ok(take);
    }
}
