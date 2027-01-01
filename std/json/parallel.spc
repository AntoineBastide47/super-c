// Multi-core JSON engines built on `std::parallel::data` with P-core-sized parallelism:
// 1. `parse_ndjson_parallel<T>` / `parse_ndjson_parallel_into<T>` / `parse_ndjson_parallel_with_scratch<T>`:
//    partitions NDJSON along `\n` boundaries, counts per-chunk line bounds with SIMD, and decodes
//    records directly into disjoint slices of `out` in parallel (zero temporary `Vector<T>` slabs,
//    zero scatter copy), plus zero-merge `reduce_ndjson_parallel` / `for_each_ndjson_parallel_chunks`.
// 2. `parse_json_array_parallel*` / `parse_json_array_soa_parallel*` / `reduce_json_array_parallel`:
//    splits top-level JSON arrays of objects (`[{...},{...},...]`) using a speculative 2-state SIMD
//    scan and decodes chunks directly into `out` (for flat object arrays) or via reusable slabs.
// 3. `index_parallel`: speculative 2-state parallel Stage 1 SIMD structural indexer for large
//    single JSON documents using a single flat mask buffer and NEON LUT Pass 2 scatter
//    (bit-for-bit identical offsets to single-threaded `stage1::index_padded`).
import std::collections::soa as soa;
import std::cpu;
import std::cpu::detect as detect;
import std::cpu::topology as topo;
import std::json::pad as pad;
import std::json::soa as jsoa;
import std::json::stage1 as s1;
import std::json::tape as tape;
import std::json::value as jval;
import std::mem::ptr;
import std::parallel::data as pdata;
import std::simd as simd;
import std::wire as wire;

@arch(aarch64)
import std::simd::aarch64 as a64;

const NDJSON_PARALLEL_MIN_BYTES: usize = 64 * 1024;
const ARRAY_PARALLEL_MIN_BYTES: usize = 64 * 1024;
const STAGE1_PARALLEL_MIN_BYTES: usize = 256 * 1024;
const ARRAY_SAFE_MAX_DEPTH: i64 = 60;
const ARRAY_SERIAL_COMMA_BUDGET: usize = 4096;

// Send+Sync wrapper around a borrowed padded slice pointer for parallel workers.
// Safety: read-only access for the synchronous duration of `pdata::each_mut_with`; caller holds input live.
@derive(Copy)
struct SharedPaddedPtr {
    ptr: *const u8,
    total_len: usize,
}

unsafe extend SharedPaddedPtr as Send {}
unsafe extend SharedPaddedPtr as Sync {}

// Send+Sync wrapper around a mutable output pointer into disjoint slices of `Stage1Index.offsets`.
// Safety: each worker writes strictly to its disjoint range `[out_start, out_end)`.
@derive(Copy)
struct SharedU32Out {
    ptr: *mut u32,
}

unsafe extend SharedU32Out as Send {}
unsafe extend SharedU32Out as Sync {}

// Send+Sync wrapper around a mutable u64 mask buffer shared by disjoint Stage 1 workers.
// Safety: each worker owns its disjoint block range `[block_lo, block_hi)`.
@derive(Copy)
struct SharedU64Out {
    ptr: *mut u64,
}

unsafe extend SharedU64Out as Send {}
unsafe extend SharedU64Out as Sync {}

// Send+Sync wrapper around a mutable output pointer into disjoint slices of `Vector<T>`.
// Safety: each worker writes strictly into its disjoint range `[out_start, out_start + count)`.
@derive(Copy)
struct SharedOutPtr<T> {
    ptr: *mut T,
}

unsafe extend<T: Send> SharedOutPtr<T> as Send {}
unsafe extend<T: Send> SharedOutPtr<T> as Sync {}

struct NdjsonChunk<T> {
    lo: usize,
    hi: usize,
    out_start: usize,
    result: Result<Vector<T>, wire::WireError>,
}

@derive(Copy)
struct NdjsonDirectTask {
    lo: usize,
    hi: usize,
    max_recs: usize,
    out_start: usize,
    written: usize,
    has_err: bool,
    err: wire::WireError,
}

struct NdjsonReduceTask<R> {
    lo: usize,
    hi: usize,
    result: Option<Result<R, wire::WireError>>,
}

/// Reusable scratch state for zero-allocation parallel NDJSON decoding via
/// [`parse_ndjson_parallel_with_scratch`].
pub struct NdjsonParallelScratch<T> {
    tasks: Vector<NdjsonDirectTask>,
    slabs: Vector<Vector<T>>,
}

extend<T> NdjsonParallelScratch<T> {
    /// Construct an empty reusable scratch state.
    pub fn new() NdjsonParallelScratch<T> {
        return NdjsonParallelScratch::<T> {
            tasks: Vector::<NdjsonDirectTask>::new(),
            slabs: Vector::<Vector<T>>::new(),
        };
    }

    /// Clear transient task metadata while retaining backing capacity for reuse.
    pub const fn clear(self: &mut Self) {
        self.tasks.clear_copy();
        for i in 0..self.slabs.len() {
            self.slabs[i].clear();
        }
    }
}

extend<T> NdjsonParallelScratch<T> as Default {
    pub fn default() NdjsonParallelScratch<T> {
        return NdjsonParallelScratch::<T>::new();
    }
}

fn pcore_target() usize {
    let pc = topo::performance_cores();
    if pc > 0 {
        return pc;
    }
    let lc = topo::logical_cores();
    return if lc > 0 {
        lc
    } else {
        4
    };
}

fn active_workers(opts: pdata::Options) usize {
    return if opts.max_workers > 0 {
        opts.max_workers
    } else {
        pcore_target()
    };
}

// Guided work-stealing capped to performance cores: avoids waking slower efficiency cores on hybrid
// CPUs (cutting barrier latency) while large-to-small chunk claims absorb OS preemption jitter.
fn default_parallel_options() pdata::Options {
    return pdata::Options { schedule: pdata::Schedule::Guided, grain_size: 1, max_workers: pcore_target() };
}

// Choose chunk count balanced for L1/L2 locality, low slab overhead, and straggler elimination:
// 1x workers for Static; 2x workers up to 8 MiB, 4x up to 32 MiB, 8x above 32 MiB for Guided/Dynamic.
const fn tune_chunk_count(bytes: usize, workers: usize, min_chunk_bytes: usize, is_static: bool) usize {
    let mult: usize = if is_static {
        1usize
    } else if bytes <= 8 * 1024 * 1024 {
        2usize
    } else if bytes <= 32 * 1024 * 1024 {
        4usize
    } else {
        8usize
    };
    let mut num_chunks = workers * mult;
    let max_chunks = bytes / min_chunk_bytes;
    if num_chunks > max_chunks {
        num_chunks = max_chunks;
    }
    return num_chunks;
}

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
@noinline
unsafe fn count_byte_aarch64(p: *const u8, lo: usize, hi: usize, target: u8) usize {
    let tgt_v = Simd::<u8, 16>::splat(target);
    let mut total: usize = 0;
    let mut pos = lo;
    while pos.wrapping_add(128) <= hi {
        let mut acc0 = Simd::<u8, 16>::splat(0u8);
        let mut acc1 = Simd::<u8, 16>::splat(0u8);
        let mut iters: usize = 0;
        while iters < 60 && pos.wrapping_add(128) <= hi {
            let cur = p + pos;
            let v0 = load_unaligned::<u8, 16>(cur);
            let v1 = load_unaligned::<u8, 16>(cur + 16);
            let v2 = load_unaligned::<u8, 16>(cur + 32);
            let v3 = load_unaligned::<u8, 16>(cur + 48);
            let v4 = load_unaligned::<u8, 16>(cur + 64);
            let v5 = load_unaligned::<u8, 16>(cur + 80);
            let v6 = load_unaligned::<u8, 16>(cur + 96);
            let v7 = load_unaligned::<u8, 16>(cur + 112);
            acc0 = acc0.wrapping_sub(a64::eq_u8(v0, tgt_v));
            acc1 = acc1.wrapping_sub(a64::eq_u8(v1, tgt_v));
            acc0 = acc0.wrapping_sub(a64::eq_u8(v2, tgt_v));
            acc1 = acc1.wrapping_sub(a64::eq_u8(v3, tgt_v));
            acc0 = acc0.wrapping_sub(a64::eq_u8(v4, tgt_v));
            acc1 = acc1.wrapping_sub(a64::eq_u8(v5, tgt_v));
            acc0 = acc0.wrapping_sub(a64::eq_u8(v6, tgt_v));
            acc1 = acc1.wrapping_sub(a64::eq_u8(v7, tgt_v));
            pos = pos.wrapping_add(128);
            iters = iters.wrapping_add(1);
        }
        let l0 = acc0.to_array();
        let l1 = acc1.to_array();
        let mut s: usize = 0;
        for k in 0..16 {
            s = s.wrapping_add(l0[k] as usize).wrapping_add(l1[k] as usize);
        }
        total = total.wrapping_add(s);
    }
    while pos.wrapping_add(16) <= hi {
        let m = a64::eq_u8(load_unaligned::<u8, 16>(p + pos), tgt_v);
        let lanes = m.to_array();
        for k in 0..16 {
            if lanes[k] != 0u8 {
                total = total.wrapping_add(1);
            }
        }
        pos = pos.wrapping_add(16);
    }
    while pos < hi {
        if *(p + pos) == target {
            total = total.wrapping_add(1);
        }
        pos = pos.wrapping_add(1);
    }
    return total;
}

@arch(aarch64)
@always_inline
unsafe fn count_byte_range(p: *const u8, lo: usize, hi: usize, target: u8) usize {
    return count_byte_aarch64(p, lo, hi, target);
}

@arch(x86_64)
@target_feature(cpu::X86_64_V3_PLUS)
@noinline
unsafe fn count_byte_x86_avx2(p: *const u8, lo: usize, hi: usize, target: u8) usize {
    let tgt_v = Simd::<u8, 32>::splat(target);
    let mut total: usize = 0;
    let mut pos = lo;
    while pos + 64 <= hi {
        let v0 = load_unaligned::<u8, 32>(p + pos);
        let v1 = load_unaligned::<u8, 32>(p + pos + 32);
        let m = v0.equal(tgt_v).to_bits() | v1.equal(tgt_v).to_bits() << 32u64;
        total += m.count_ones();
        pos += 64;
    }
    while pos < hi {
        if *(p + pos) == target {
            total += 1;
        }
        pos += 1;
    }
    return total;
}

@arch(x86_64)
unsafe fn count_byte_range(p: *const u8, lo: usize, hi: usize, target: u8) usize {
    if detect::has_level(cpu::Level::V3Plus) {
        return count_byte_x86_avx2(p, lo, hi, target);
    }
    let tgt_v = Simd::<u8, 16>::splat(target);
    let mut total: usize = 0;
    let mut pos = lo;
    while pos + 64 <= hi {
        let v0 = load_unaligned::<u8, 16>(p + pos);
        let v1 = load_unaligned::<u8, 16>(p + pos + 16);
        let v2 = load_unaligned::<u8, 16>(p + pos + 32);
        let v3 = load_unaligned::<u8, 16>(p + pos + 48);
        let m = v0.equal(tgt_v).to_bits() | v1.equal(tgt_v).to_bits() << 16u64 | v2.equal(tgt_v).to_bits() << 32u64 | v3.equal(
            tgt_v,
        ).to_bits() << 48u64;
        total += m.count_ones();
        pos += 64;
    }
    while pos < hi {
        if *(p + pos) == target {
            total += 1;
        }
        pos += 1;
    }
    return total;
}

@arch(wasm32)
unsafe fn count_byte_range(p: *const u8, lo: usize, hi: usize, target: u8) usize {
    let tgt_v = Simd::<u8, 16>::splat(target);
    let mut total: usize = 0;
    let mut pos = lo;
    while pos + 64 <= hi {
        let v0 = load_unaligned::<u8, 16>(p + pos);
        let v1 = load_unaligned::<u8, 16>(p + pos + 16);
        let v2 = load_unaligned::<u8, 16>(p + pos + 32);
        let v3 = load_unaligned::<u8, 16>(p + pos + 48);
        let m = v0.equal(tgt_v).to_bits() | v1.equal(tgt_v).to_bits() << 16u64 | v2.equal(tgt_v).to_bits() << 32u64 | v3.equal(
            tgt_v,
        ).to_bits() << 48u64;
        total += m.count_ones();
        pos += 64;
    }
    while pos < hi {
        if *(p + pos) == target {
            total += 1;
        }
        pos += 1;
    }
    return total;
}

@always_inline
unsafe fn count_newlines_range(p: *const u8, lo: usize, hi: usize) usize {
    return count_byte_range(p, lo, hi, b'\n');
}

fn parse_ndjson_chunk_into<T: wire::Decode>(src: str, lo: usize, hi: usize, out: &mut Vector<T>) Result<
    Unit,
    wire::WireError
> {
    let chunk = unsafe str::from_raw(src.ptr() + lo, hi - lo);
    let mut r = wire::JsonReader::new(chunk);
    while !r.is_eof_after_ws() {
        switch T::decode_json(&mut r) {
            Ok(val) => {
                out.push(val);
            },
            Err(e) => {
                return Err(wire::WireError::new(e.kind, lo + e.offset));
            },
        }
        if let Err(e) = r.consume_ndjson_eol() {
            return Err(wire::WireError::new(e.kind, lo + e.offset));
        }
    }
    return Ok(Unit {});
}

// Decode NDJSON records in `src[lo..hi)` directly into uninitialized slots `dst[0..max_recs)`.
// Because `consume_ndjson_eol` requires `\n` or EOF after every record, `written <= max_recs` always.
fn parse_ndjson_chunk_direct<T: wire::Decode>(
    src: str,
    lo: usize,
    hi: usize,
    dst: *mut T,
    max_recs: usize,
    written_out: &mut usize,
) Result<Unit, wire::WireError> {
    let chunk = unsafe str::from_raw(src.ptr() + lo, hi - lo);
    let mut r = wire::JsonReader::new(chunk);
    let mut w: usize = 0;
    while !r.is_eof_after_ws() {
        if unlikely(w >= max_recs) {
            *written_out = w;
            return Err(wire::WireError::new(wire::WireErrorKind::TrailingData, lo + r.offset()));
        }
        switch T::decode_json(&mut r) {
            Ok(val) => {
                if sizeof(T) > 0 {
                    unsafe *(dst + w) = val;
                } else {
                    forget(val);
                }
                w = w.wrapping_add(1);
            },
            Err(e) => {
                *written_out = w;
                return Err(wire::WireError::new(e.kind, lo + e.offset));
            },
        }
        if let Err(e) = r.consume_ndjson_eol() {
            *written_out = w;
            return Err(wire::WireError::new(e.kind, lo + e.offset));
        }
    }
    *written_out = w;
    return Ok(Unit {});
}

fn fill_ndjson_tasks(src: str, target_chunks: usize, tasks: &mut Vector<NdjsonDirectTask>) {
    tasks.clear_copy();
    let p = src.ptr();
    let n = src.len();
    let zero_err = wire::WireError::new(wire::WireErrorKind::UnexpectedEof, 0);
    if n == 0 || target_chunks <= 1 {
        if n > 0 {
            tasks.push(
                NdjsonDirectTask { lo: 0, hi: n, max_recs: 0, out_start: 0, written: 0, has_err: false, err: zero_err },
            );
        }
        return;
    }
    let step = n / target_chunks;
    let mut lo: usize = 0;
    for c in 0..target_chunks {
        if lo >= n {
            break;
        }
        let mut hi = if c + 1 == target_chunks {
            n
        } else {
            let mut probe = lo + step;
            if probe >= n {
                n
            } else {
                while probe < n && unsafe *(p + probe) != b'\n' {
                    probe += 1;
                }
                if probe < n {
                    probe + 1
                } else {
                    n
                }
            }
        };
        if hi > n {
            hi = n;
        }
        if hi > lo {
            tasks.push(
                NdjsonDirectTask {
                    lo: lo,
                    hi: hi,
                    max_recs: 0,
                    out_start: 0,
                    written: 0,
                    has_err: false,
                    err: zero_err,
                },
            );
        }
        lo = hi;
    }
}

fn build_ndjson_ranges(src: str, target_chunks: usize) Vector<(usize, usize)> {
    let p = src.ptr();
    let n = src.len();
    let mut ranges = Vector::<(usize, usize)>::new();
    if n == 0 || target_chunks <= 1 {
        if n > 0 {
            ranges.push((0usize, n));
        }
        return ranges;
    }
    let step = n / target_chunks;
    let mut lo: usize = 0;
    for c in 0..target_chunks {
        if lo >= n {
            break;
        }
        let mut hi = if c + 1 == target_chunks {
            n
        } else {
            let mut probe = lo + step;
            if probe >= n {
                n
            } else {
                while probe < n && unsafe *(p + probe) != b'\n' {
                    probe += 1;
                }
                if probe < n {
                    probe + 1
                } else {
                    n
                }
            }
        };
        if hi > n {
            hi = n;
        }
        if hi > lo {
            ranges.push((lo, hi));
        }
        lo = hi;
    }
    return ranges;
}

// Scatter already-decoded chunk vectors into `out[0..total]` in parallel across workers.
// Precondition: `out.len() == 0` and all `tasks[i].result` are `Ok`.
fn scatter_chunks_into<T: Send>(
    tasks: &mut Vector<NdjsonChunk<T>>,
    run_opts: pdata::Options,
    out: &mut Vector<T>,
    total: usize,
) {
    if total == 0 {
        return;
    }
    if out.capacity() < total {
        out.reserve(total);
    }
    if sizeof(T) == 0 {
        for i in 0..tasks.len() {
            if let Ok(v) = &mut tasks[i].result {
                unsafe v.set_len(0);
            }
        }
        unsafe out.set_len(total);
        return;
    }

    let shared_out = SharedOutPtr::<T> { ptr: out.as_mut_ptr() };
    pdata::each_mut_with(
        tasks.as_mut_slice(),
        run_opts,
        |t: &mut NdjsonChunk<T>| {
            if let Ok(v) = &mut t.result {
                let cnt = v.len();
                if cnt > 0 {
                    unsafe {
                        ptr::copy_nonoverlapping(v.as_ptr(), shared_out.ptr + t.out_start, cnt);
                        v.set_len(0);
                    }
                }
            }
        },
    );
    unsafe out.set_len(total);
}

fn append_chunks_to_soa<T: Send>(tasks: &mut Vector<NdjsonChunk<T>>, total: usize) soa::SoA<T> {
    let mut out = soa::SoA::<T>::with_capacity(total);
    for i in 0..tasks.len() {
        if let Ok(v) = &mut tasks[i].result {
            v.reverse();
            while let Some(elem) = v.pop() {
                out.push(elem);
            }
        }
    }
    return out;
}

// Decode NDJSON directly into an empty (`out.len() == 0`) `Vector<T>` using SIMD line upper-bounds
// and zero-copy direct parallel placement (zero temporary `Vector<T>` slabs, zero scatter memcpy).
fn parse_ndjson_parallel_direct<T: wire::Decode + Send>(
    src: str,
    opts: pdata::Options,
    out: &mut Vector<T>,
    tasks: &mut Vector<NdjsonDirectTask>,
) Result<Unit, wire::WireError> {
    let n = src.len();
    let workers = active_workers(opts);
    if n < NDJSON_PARALLEL_MIN_BYTES || workers < 2 {
        return parse_ndjson_chunk_into::<T>(src, 0, n, out);
    }
    let is_static = switch opts.schedule {
        pdata::Schedule::Static => true,
        _ => false,
    };
    let num_chunks = tune_chunk_count(n, workers, 32 * 1024, is_static);
    if num_chunks <= 1 {
        return parse_ndjson_chunk_into::<T>(src, 0, n, out);
    }

    fill_ndjson_tasks(src, num_chunks, tasks);
    if tasks.len() <= 1 {
        return parse_ndjson_chunk_into::<T>(src, 0, n, out);
    }

    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }

    let shared_in = SharedPaddedPtr { ptr: src.ptr(), total_len: n };

    // Pass 1: Parallel SIMD newline count gives exact upper bound on records per chunk.
    pdata::each_mut_with(
        tasks.as_mut_slice(),
        run_opts,
        |t: &mut NdjsonDirectTask| {
            let nl = unsafe count_newlines_range(shared_in.ptr, t.lo, t.hi);
            let trailing = if unsafe *(shared_in.ptr + t.hi - 1) == b'\n' {
                0usize
            } else {
                1usize
            };
            t.max_recs = nl + trailing;
        },
    );

    let mut total_max: usize = 0;
    for i in 0..tasks.len() {
        tasks[i].out_start = total_max;
        total_max += tasks[i].max_recs;
    }
    if total_max == 0 {
        return Ok(Unit {});
    }
    if out.capacity() < total_max {
        out.reserve(total_max);
    }

    // Pass 2: Parallel decode directly into disjoint slices of `out` (zero scratch slabs, zero scatter).
    let shared_out = SharedOutPtr::<T> { ptr: out.as_mut_ptr() };
    pdata::each_mut_with(
        tasks.as_mut_slice(),
        run_opts,
        |t: &mut NdjsonDirectTask| {
            if t.max_recs == 0 {
                return;
            }
            let dst = if sizeof(T) == 0 {
                shared_out.ptr
            } else {
                unsafe (shared_out.ptr + t.out_start)
            };
            switch parse_ndjson_chunk_direct::<T>(src, t.lo, t.hi, dst, t.max_recs, &mut t.written) {
                Ok(_) => {},
                Err(e) => {
                    t.has_err = true;
                    t.err = e;
                },
            }
        },
    );

    let mut first_err: Option<wire::WireError> = None;
    let mut exact = true;
    let mut actual_total: usize = 0;
    for i in 0..tasks.len() {
        let t = tasks[i];
        if t.has_err && first_err.is_none() {
            first_err = Some(t.err);
        }
        if t.written != t.max_recs {
            exact = false;
        }
        actual_total += t.written;
    }

    if let Some(err) = first_err {
        if sizeof(T) > 0 {
            let base = shared_out.ptr;
            for i in 0..tasks.len() {
                let t = tasks[i];
                let mut k: usize = 0;
                while k < t.written {
                    let vp = (&mut unsafe *(base + t.out_start + k)) as *mut T;
                    vp.free();
                    k += 1;
                }
            }
        }
        return Err(err);
    }

    if unlikely(!exact) && sizeof(T) > 0 {
        let base = shared_out.ptr;
        let mut dst_i: usize = 0;
        for i in 0..tasks.len() {
            let t = tasks[i];
            if t.written > 0 {
                if dst_i != t.out_start {
                    unsafe ptr::copy(base + t.out_start, base + dst_i, t.written);
                }
                dst_i += t.written;
            }
        }
    }
    unsafe out.set_len(actual_total);
    return Ok(Unit {});
}

/// Parse newline-delimited JSON (NDJSON) records into `Vector<T>` in parallel across performance cores.
///
/// Small inputs (< 64 KB) parse directly on the calling thread with zero synchronization overhead.
/// Output order matches input order exactly, and errors report the first failing record's global byte offset.
pub fn parse_ndjson_parallel<T: wire::Decode + Send>(src: str) Result<Vector<T>, wire::WireError> {
    return parse_ndjson_parallel_with::<T>(src, default_parallel_options());
}

/// Parse NDJSON records into `Vector<T>` in parallel using explicit `std::parallel::data::Options`.
pub fn parse_ndjson_parallel_with<T: wire::Decode + Send>(src: str, opts: pdata::Options) Result<
    Vector<T>,
    wire::WireError
> {
    let mut out = Vector::<T>::new();
    let mut tasks = Vector::<NdjsonDirectTask>::new();
    parse_ndjson_parallel_direct::<T>(src, opts, &mut out, &mut tasks)?;
    return Ok(out);
}

/// Parse NDJSON records into an existing reusable `Vector<T>` in parallel across performance cores.
///
/// Clears `out` (`out.clear()`) and reuses its capacity when large enough, avoiding fresh heap
/// allocations and kernel zero-page fault storms across repeated calls.
///
/// Errors: returns `WireError` with the first failing record's global byte offset (`out` is left empty).
pub fn parse_ndjson_parallel_into<T: wire::Decode + Send>(src: str, out: &mut Vector<T>) Result<Unit, wire::WireError> {
    out.clear();
    let mut tasks = Vector::<NdjsonDirectTask>::new();
    return parse_ndjson_parallel_direct::<T>(src, default_parallel_options(), out, &mut tasks);
}

/// Parse NDJSON records into an existing reusable `Vector<T>` using reusable [`NdjsonParallelScratch`]
/// metadata (zero heap allocations per call after warmup).
pub fn parse_ndjson_parallel_with_scratch<T: wire::Decode + Send>(
    src: str,
    out: &mut Vector<T>,
    scratch: &mut NdjsonParallelScratch<T>,
) Result<Unit, wire::WireError> {
    out.clear();
    return parse_ndjson_parallel_direct::<T>(src, default_parallel_options(), out, &mut scratch.tasks);
}

/// Parse NDJSON records into `out` using reusable [`NdjsonParallelScratch`] and explicit options.
pub fn parse_ndjson_parallel_with_scratch_opts<T: wire::Decode + Send>(
    src: str,
    opts: pdata::Options,
    out: &mut Vector<T>,
    scratch: &mut NdjsonParallelScratch<T>,
) Result<Unit, wire::WireError> {
    out.clear();
    return parse_ndjson_parallel_direct::<T>(src, opts, out, &mut scratch.tasks);
}

/// Parse NDJSON chunks in parallel in a single barrier, folding each stack-decoded `T` directly
/// into a per-chunk accumulator `R` created by `make()` without materializing `Vector<T>`.
///
/// Returns per-chunk accumulators in exact input order, or the first failing record's global `WireError`.
pub fn for_each_ndjson_parallel_chunks_with<
    T: wire::Decode,
    R: Send,
    MK: fn() R + Send + Sync,
    FOLD: fn(&T, &mut R) + Send + Sync
>(src: str, opts: pdata::Options, make: MK, fold: FOLD) Result<Vector<R>, wire::WireError> {
    let n = src.len();
    let workers = active_workers(opts);
    let is_static = switch opts.schedule {
        pdata::Schedule::Static => true,
        _ => false,
    };
    let num_chunks = if n < NDJSON_PARALLEL_MIN_BYTES || workers < 2 {
        1usize
    } else {
        tune_chunk_count(n, workers, 32 * 1024, is_static)
    };

    if num_chunks <= 1 {
        let mut acc = make();
        let mut r = wire::JsonReader::new(src);
        while !r.is_eof_after_ws() {
            let val = T::decode_json(&mut r)?;
            fold(&val, &mut acc);
            r.consume_ndjson_eol()?;
        }
        let mut out = Vector::<R>::with_capacity(1);
        out.push(acc);
        return Ok(out);
    }

    let ranges = build_ndjson_ranges(src, num_chunks);
    if ranges.len() <= 1 {
        let mut acc = make();
        let mut r = wire::JsonReader::new(src);
        while !r.is_eof_after_ws() {
            let val = T::decode_json(&mut r)?;
            fold(&val, &mut acc);
            r.consume_ndjson_eol()?;
        }
        let mut out = Vector::<R>::with_capacity(1);
        out.push(acc);
        return Ok(out);
    }

    let mut tasks = Vector::<NdjsonReduceTask<R>>::with_capacity(ranges.len());
    for i in 0..ranges.len() {
        let (lo, hi) = ranges[i];
        tasks.push(NdjsonReduceTask::<R> { lo: lo, hi: hi, result: None });
    }

    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }

    // Single parallel barrier: decode on stack and fold into thread-local accumulator `acc`.
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut NdjsonReduceTask<R>| {
            let mut acc = make();
            let chunk = unsafe str::from_raw(src.ptr() + t.lo, t.hi - t.lo);
            let mut r = wire::JsonReader::new(chunk);
            let mut err_opt: Option<wire::WireError> = None;
            while !r.is_eof_after_ws() {
                switch T::decode_json(&mut r) {
                    Ok(val) => {
                        fold(&val, &mut acc);
                    },
                    Err(e) => {
                        err_opt = Some(wire::WireError::new(e.kind, t.lo + e.offset));
                        break;
                    },
                }
                if let Err(e) = r.consume_ndjson_eol() {
                    err_opt = Some(wire::WireError::new(e.kind, t.lo + e.offset));
                    break;
                }
            }
            switch err_opt {
                Some(e) => {
                    t.result = Some(Result::<R, wire::WireError>::Err(e));
                },
                None => {
                    t.result = Some(Result::<R, wire::WireError>::Ok(acc));
                },
            }
        },
    );

    let mut out = Vector::<R>::with_capacity(tasks.len());
    for i in 0..tasks.len() {
        switch tasks[i].result.take() {
            Some(Ok(acc)) => {
                out.push(acc);
            },
            Some(Err(e)) => {
                return Err(e);
            },
            None => {},
        }
    }
    return Ok(out);
}

/// Parse NDJSON chunks in parallel across performance cores in a single barrier, returning
/// ordered per-chunk accumulators `Vector<R>` with zero `Vector<T>` materialization or scatter.
pub fn for_each_ndjson_parallel_chunks<
    T: wire::Decode,
    R: Send,
    MK: fn() R + Send + Sync,
    FOLD: fn(&T, &mut R) + Send + Sync
>(src: str, make: MK, fold: FOLD) Result<Vector<R>, wire::WireError> {
    return for_each_ndjson_parallel_chunks_with::<T, R, MK, FOLD>(src, default_parallel_options(), make, fold);
}

/// Zero-merge parallel NDJSON reduction with explicit options: single parallel barrier, zero
/// `Vector<T>` allocation, zero scatter copy. Merges chunk accumulators in exact input order.
pub fn reduce_ndjson_parallel_with<
    T: wire::Decode,
    R: Send,
    MK: fn() R + Send + Sync,
    FOLD: fn(&T, &mut R) + Send + Sync,
    COMB: fn(R, R) R
>(src: str, opts: pdata::Options, make: MK, fold: FOLD, combine: COMB) Result<R, wire::WireError> {
    let mut parts = for_each_ndjson_parallel_chunks_with::<T, R, MK, FOLD>(src, opts, make, fold)?;
    if parts.is_empty() {
        return Ok(make());
    }
    parts.reverse();
    let mut acc = parts.pop().unwrap();
    while let Some(next) = parts.pop() {
        acc = combine(acc, next);
    }
    return Ok(acc);
}

/// Zero-merge parallel NDJSON reduction across performance cores: 1 parallel barrier, 0 scatter copy,
/// 0 `Vector<T>` materialization. Each worker decodes records onto its stack and folds into `R`.
pub fn reduce_ndjson_parallel<
    T: wire::Decode,
    R: Send,
    MK: fn() R + Send + Sync,
    FOLD: fn(&T, &mut R) + Send + Sync,
    COMB: fn(R, R) R
>(src: str, make: MK, fold: FOLD, combine: COMB) Result<R, wire::WireError> {
    return reduce_ndjson_parallel_with::<T, R, MK, FOLD, COMB>(src, default_parallel_options(), make, fold, combine);
}

/// Parse NDJSON records in parallel across performance cores directly into a 64-byte-aligned `SoA<T>`.
pub fn parse_ndjson_soa_parallel<T: wire::Decode + Send>(src: str) Result<soa::SoA<T>, wire::WireError> {
    let n = src.len();
    let opts = default_parallel_options();
    let workers = active_workers(opts);
    if n < NDJSON_PARALLEL_MIN_BYTES || workers < 2 {
        return jsoa::from_ndjson_soa::<T>(src);
    }
    let num_chunks = tune_chunk_count(n, workers, 32 * 1024, false);
    if num_chunks <= 1 {
        return jsoa::from_ndjson_soa::<T>(src);
    }
    let ranges = build_ndjson_ranges(src, num_chunks);
    if ranges.len() <= 1 {
        return jsoa::from_ndjson_soa::<T>(src);
    }

    let mut tasks = Vector::<NdjsonChunk<T>>::new();
    tasks.reserve(ranges.len());
    for i in 0..ranges.len() {
        let (lo, hi) = ranges[i];
        tasks.push(NdjsonChunk::<T> { lo: lo, hi: hi, out_start: 0, result: Ok(Vector::<T>::new()) });
    }

    pdata::each_mut_with(
        &mut tasks,
        opts,
        |t: &mut NdjsonChunk<T>| {
            let est = (t.hi - t.lo) / 64 + 16;
            let mut local = Vector::<T>::with_capacity(est);
            switch parse_ndjson_chunk_into::<T>(src, t.lo, t.hi, &mut local) {
                Ok(_) => {
                    t.result = Ok(local);
                },
                Err(e) => {
                    t.result = Err(e);
                },
            }
        },
    );

    let mut total: usize = 0;
    for i in 0..tasks.len() {
        switch &tasks[i].result {
            Ok(v) => {
                total += v.len();
            },
            Err(e) => {
                return Err(*e);
            },
        }
    }
    return Ok(append_chunks_to_soa::<T>(&mut tasks, total));
}

// ============================================================================
// Parallel Top-Level JSON Array Engine
// ============================================================================

@derive(Copy)
struct ArrayScanChunk {
    lo: usize,
    hi: usize,
    is_first: bool,
    flip: u64,
    delta0: i64,
    min_depth0: i64,
    max_depth0: i64,
    opens0: usize,
    delta1: i64,
    min_depth1: i64,
    max_depth1: i64,
    opens1: usize,
    entry_in_str: u64,
    entry_depth: i64,
    prefix_opens: usize,
    split_pos: usize,
    split_opens: usize,
    split_done: bool,
}

@derive(Copy)
struct ArrayRangeInfo {
    lo: usize,
    hi: usize,
    exact_count: usize,
    out_start: usize,
    written: usize,
    ok: bool,
}

/// Reusable scratch state for zero-allocation parallel JSON array decoding via
/// [`parse_json_array_parallel_with_scratch`].
pub struct ArrayParallelScratch<T> {
    chunks: Vector<ArrayScanChunk>,
    ranges: Vector<ArrayRangeInfo>,
    slabs: Vector<Vector<T>>,
}

extend<T> ArrayParallelScratch<T> {
    /// Construct an empty reusable scratch state for parallel JSON array decoding.
    pub fn new() ArrayParallelScratch<T> {
        return ArrayParallelScratch::<T> {
            chunks: Vector::<ArrayScanChunk>::new(),
            ranges: Vector::<ArrayRangeInfo>::new(),
            slabs: Vector::<Vector<T>>::new(),
        };
    }

    /// Clear transient scan state while retaining backing capacity for reuse.
    pub const fn clear(self: &mut Self) {
        self.chunks.clear_copy();
        self.ranges.clear_copy();
        for i in 0..self.slabs.len() {
            self.slabs[i].clear();
        }
    }
}

extend<T> ArrayParallelScratch<T> as Default {
    pub fn default() ArrayParallelScratch<T> {
        return ArrayParallelScratch::<T>::new();
    }
}

@always_inline
const fn prefix_xor_64(x0: u64) u64 {
    let mut x = x0;
    x ^= x << 1u64;
    x ^= x << 2u64;
    x ^= x << 4u64;
    x ^= x << 8u64;
    x ^= x << 16u64;
    x ^= x << 32u64;
    return x;
}

@always_inline
const fn step_depth_masks(opens: u64, closes: u64, d: &mut i64, min_d: &mut i64, max_d: &mut i64) {
    if (opens | closes) == 0u64 {
        return;
    }
    if closes == 0u64 {
        let nd = *d + opens.count_ones() as i64;
        *d = nd;
        if nd > *max_d {
            *max_d = nd;
        }
        return;
    }
    if opens == 0u64 {
        let nd = *d - closes.count_ones() as i64;
        *d = nd;
        if nd < *min_d {
            *min_d = nd;
        }
        return;
    }
    if likely((opens & opens.wrapping_sub(1u64)) == 0u64 && (closes & closes.wrapping_sub(1u64)) == 0u64) {
        if opens < closes {
            let hi = *d + 1;
            if hi > *max_d {
                *max_d = hi;
            }
        } else {
            let lo = *d - 1;
            if lo < *min_d {
                *min_d = lo;
            }
        }
        return;
    }
    let mut ev = opens | closes;
    let mut cur = *d;
    let mut lo = *min_d;
    let mut hi = *max_d;
    while ev != 0u64 {
        let tz = ev.trailing_zeros() as u64;
        let bit = 1u64 << tz;
        if (opens & bit) != 0u64 {
            cur += 1;
            if cur > hi {
                hi = cur;
            }
        } else {
            cur -= 1;
            if cur < lo {
                lo = cur;
            }
        }
        ev &= ev.wrapping_sub(1u64);
    }
    *d = cur;
    *min_d = lo;
    *max_d = hi;
}

@arch(aarch64)
const ARR_NEON_BIT_MASK: [u8; 16] = [
    0x01u8,
    0x02u8,
    0x04u8,
    0x08u8,
    0x10u8,
    0x20u8,
    0x40u8,
    0x80u8,
    0x01u8,
    0x02u8,
    0x04u8,
    0x08u8,
    0x10u8,
    0x20u8,
    0x40u8,
    0x80u8,
];

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
@always_inline
fn arr_neon_movemask(p0: u8x16, p1: u8x16, p2: u8x16, p3: u8x16) u64 {
    let t0 = a64::pairwise_add_u8(p0, p1);
    let t1 = a64::pairwise_add_u8(p2, p3);
    let t2 = a64::pairwise_add_u8(t0, t1);
    let t3 = a64::pairwise_add_u8(t2, t2);
    return ptr::bit_cast::<u64x2, u8x16>(t3)[0];
}

// Pure-leaf NEON speculative 2-state array scanner.
// Uses `(v & 0xDF) == 0x5B` to match `{` and `[` in one instruction and `(v & 0xDF) == 0x5D`
// for `}` and `]`, reducing per-64B movemask work from 16 portable `.to_bits()` calls to 3 NEON
// movemasks while also counting `opens0` / `opens1` for exact zero-copy flat array placement.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
@noinline
unsafe fn scan_array_spec_aarch64(p: *const u8, lo: usize, hi: usize, inner_start: usize, out: &mut ArrayScanChunk) {
    let bit_mask = Simd::<u8, 16>::from_array(ARR_NEON_BIT_MASK);
    let q_v = Simd::<u8, 16>::splat(b'"');
    let bs_v = Simd::<u8, 16>::splat(b'\\');
    let case_mask = Simd::<u8, 16>::splat(0xDFu8);
    let open_v = Simd::<u8, 16>::splat(0x5Bu8);
    let close_v = Simd::<u8, 16>::splat(0x5Du8);

    let mut prev_esc: u64 = 0u64;
    if lo > inner_start {
        let mut k = lo;
        let mut bs_cnt: usize = 0;
        while k > inner_start && *(p + k - 1) == b'\\' {
            bs_cnt += 1;
            k -= 1;
        }
        prev_esc = (bs_cnt & 1) as u64;
    }

    let mut prev_in_str0: u64 = 0u64;
    let mut d0: i64 = 0;
    let mut min_d0: i64 = 0;
    let mut max_d0: i64 = 0;
    let mut opens0: usize = 0;
    let mut d1: i64 = 0;
    let mut min_d1: i64 = 0;
    let mut max_d1: i64 = 0;
    let mut opens1: usize = 0;

    let mut pos = lo;
    while pos.wrapping_add(64) <= hi {
        let cur = p + pos;
        let v0 = load_unaligned::<u8, 16>(cur);
        let v1 = load_unaligned::<u8, 16>(cur + 16);
        let v2 = load_unaligned::<u8, 16>(cur + 32);
        let v3 = load_unaligned::<u8, 16>(cur + 48);

        let quotes = arr_neon_movemask(
            a64::eq_u8(v0, q_v) & bit_mask,
            a64::eq_u8(v1, q_v) & bit_mask,
            a64::eq_u8(v2, q_v) & bit_mask,
            a64::eq_u8(v3, q_v) & bit_mask,
        );

        let m0 = v0 & case_mask;
        let m1 = v1 & case_mask;
        let m2 = v2 & case_mask;
        let m3 = v3 & case_mask;

        let opens = arr_neon_movemask(
            a64::eq_u8(m0, open_v) & bit_mask,
            a64::eq_u8(m1, open_v) & bit_mask,
            a64::eq_u8(m2, open_v) & bit_mask,
            a64::eq_u8(m3, open_v) & bit_mask,
        );
        let closes = arr_neon_movemask(
            a64::eq_u8(m0, close_v) & bit_mask,
            a64::eq_u8(m1, close_v) & bit_mask,
            a64::eq_u8(m2, close_v) & bit_mask,
            a64::eq_u8(m3, close_v) & bit_mask,
        );

        let b0 = a64::eq_u8(v0, bs_v);
        let b1 = a64::eq_u8(v1, bs_v);
        let b2 = a64::eq_u8(v2, bs_v);
        let b3 = a64::eq_u8(v3, bs_v);
        let unesc_q = if likely(a64::max_u8(b0 | b1 | (b2 | b3)) == 0u8 && prev_esc == 0u64) {
            quotes
        } else {
            let bs = arr_neon_movemask(b0 & bit_mask, b1 & bit_mask, b2 & bit_mask, b3 & bit_mask);
            let escaped = s1::compute_escaped(bs, &mut prev_esc);
            quotes & ~escaped
        };

        let in_str0 = prefix_xor_64(unesc_q) ^ prev_in_str0;
        prev_in_str0 = (in_str0 as i64 >> 63) as u64;

        let op0 = opens & ~in_str0;
        let cl0 = closes & ~in_str0;
        let op1 = opens & in_str0;
        let cl1 = closes & in_str0;

        opens0 = opens0.wrapping_add(op0.count_ones());
        opens1 = opens1.wrapping_add(op1.count_ones());
        step_depth_masks(op0, cl0, &mut d0, &mut min_d0, &mut max_d0);
        step_depth_masks(op1, cl1, &mut d1, &mut min_d1, &mut max_d1);

        pos = pos.wrapping_add(64);
    }

    let mut in_s0 = prev_in_str0 != 0u64;
    let mut esc = prev_esc != 0u64;
    while pos < hi {
        let b = *(p + pos);
        if esc {
            esc = false;
        } else if b == b'\\' {
            esc = true;
        } else if b == b'"' {
            in_s0 = !in_s0;
        } else if b == b'{' || b == b'[' {
            if !in_s0 {
                opens0 = opens0.wrapping_add(1);
                d0 += 1;
                if d0 > max_d0 {
                    max_d0 = d0;
                }
            } else {
                opens1 = opens1.wrapping_add(1);
                d1 += 1;
                if d1 > max_d1 {
                    max_d1 = d1;
                }
            }
        } else if b == b'}' || b == b']' {
            if !in_s0 {
                d0 -= 1;
                if d0 < min_d0 {
                    min_d0 = d0;
                }
            } else {
                d1 -= 1;
                if d1 < min_d1 {
                    min_d1 = d1;
                }
            }
        }
        pos = pos.wrapping_add(1);
    }

    out.flip = if in_s0 {
        0xFFFF_FFFF_FFFF_FFFFu64
    } else {
        0u64
    };
    out.delta0 = d0;
    out.min_depth0 = min_d0;
    out.max_depth0 = max_d0;
    out.opens0 = opens0;
    out.delta1 = d1;
    out.min_depth1 = min_d1;
    out.max_depth1 = max_d1;
    out.opens1 = opens1;
}

const fn scan_array_spec_portable(p: *const u8, lo: usize, hi: usize, inner_start: usize, out: &mut ArrayScanChunk) {
    let q_v = Simd::<u8, 16>::splat(b'"');
    let bs_v = Simd::<u8, 16>::splat(b'\\');
    let case_mask = Simd::<u8, 16>::splat(0xDFu8);
    let open_v = Simd::<u8, 16>::splat(0x5Bu8);
    let close_v = Simd::<u8, 16>::splat(0x5Du8);

    let mut prev_esc: u64 = 0u64;
    if lo > inner_start {
        let mut k = lo;
        let mut bs_cnt: usize = 0;
        while k > inner_start && unsafe *(p + k - 1) == b'\\' {
            bs_cnt += 1;
            k -= 1;
        }
        prev_esc = (bs_cnt & 1) as u64;
    }

    let mut prev_in_str0: u64 = 0u64;
    let mut d0: i64 = 0;
    let mut min_d0: i64 = 0;
    let mut max_d0: i64 = 0;
    let mut opens0: usize = 0;
    let mut d1: i64 = 0;
    let mut min_d1: i64 = 0;
    let mut max_d1: i64 = 0;
    let mut opens1: usize = 0;

    let mut pos = lo;
    while pos + 64 <= hi {
        let v0 = unsafe simd::load_unaligned::<u8, 16>(p + pos);
        let v1 = unsafe simd::load_unaligned::<u8, 16>(p + pos + 16);
        let v2 = unsafe simd::load_unaligned::<u8, 16>(p + pos + 32);
        let v3 = unsafe simd::load_unaligned::<u8, 16>(p + pos + 48);

        let bs = v0.equal(bs_v).to_bits() | v1.equal(bs_v).to_bits() << 16u64 | v2.equal(bs_v).to_bits() << 32u64 | v3.equal(
            bs_v,
        ).to_bits() << 48u64;
        let quotes = v0.equal(q_v).to_bits() | v1.equal(q_v).to_bits() << 16u64 | v2.equal(q_v).to_bits() << 32u64 | v3.equal(
            q_v,
        ).to_bits() << 48u64;
        let m0 = v0 & case_mask;
        let m1 = v1 & case_mask;
        let m2 = v2 & case_mask;
        let m3 = v3 & case_mask;
        let opens = m0.equal(open_v).to_bits() | m1.equal(open_v).to_bits() << 16u64 | m2.equal(open_v).to_bits() << 32u64 | m3.equal(
            open_v,
        ).to_bits() << 48u64;
        let closes = m0.equal(close_v).to_bits() | m1.equal(close_v).to_bits() << 16u64 | m2.equal(close_v).to_bits() << 32u64 | m3.equal(
            close_v,
        ).to_bits() << 48u64;

        let escaped = if likely(bs == 0u64 && prev_esc == 0u64) {
            0u64
        } else {
            s1::compute_escaped(bs, &mut prev_esc)
        };
        let unesc_q = quotes & ~escaped;
        let in_str0 = prefix_xor_64(unesc_q) ^ prev_in_str0;
        prev_in_str0 = (in_str0 as i64 >> 63) as u64;

        let op0 = opens & ~in_str0;
        let cl0 = closes & ~in_str0;
        let op1 = opens & in_str0;
        let cl1 = closes & in_str0;

        opens0 += op0.count_ones();
        opens1 += op1.count_ones();
        step_depth_masks(op0, cl0, &mut d0, &mut min_d0, &mut max_d0);
        step_depth_masks(op1, cl1, &mut d1, &mut min_d1, &mut max_d1);

        pos += 64;
    }

    let mut in_s0 = prev_in_str0 != 0u64;
    let mut esc = prev_esc != 0u64;
    while pos < hi {
        let b = unsafe *(p + pos);
        if esc {
            esc = false;
        } else if b == b'\\' {
            esc = true;
        } else if b == b'"' {
            in_s0 = !in_s0;
        } else if b == b'{' || b == b'[' {
            if !in_s0 {
                opens0 += 1;
                d0 += 1;
                if d0 > max_d0 {
                    max_d0 = d0;
                }
            } else {
                opens1 += 1;
                d1 += 1;
                if d1 > max_d1 {
                    max_d1 = d1;
                }
            }
        } else if b == b'}' || b == b']' {
            if !in_s0 {
                d0 -= 1;
                if d0 < min_d0 {
                    min_d0 = d0;
                }
            } else {
                d1 -= 1;
                if d1 < min_d1 {
                    min_d1 = d1;
                }
            }
        }
        pos += 1;
    }

    out.flip = if in_s0 {
        0xFFFF_FFFF_FFFF_FFFFu64
    } else {
        0u64
    };
    out.delta0 = d0;
    out.min_depth0 = min_d0;
    out.max_depth0 = max_d0;
    out.opens0 = opens0;
    out.delta1 = d1;
    out.min_depth1 = min_d1;
    out.max_depth1 = max_d1;
    out.opens1 = opens1;
}

@arch(aarch64)
@always_inline
fn scan_array_spec(p: *const u8, lo: usize, hi: usize, inner_start: usize, out: &mut ArrayScanChunk) {
    if unlikely(hi - lo < 64) {
        scan_array_spec_portable(p, lo, hi, inner_start, out);
        return;
    }
    unsafe scan_array_spec_aarch64(p, lo, hi, inner_start, out);
}

@arch(x86_64)
@target_feature(cpu::X86_64_V3_PLUS)
@noinline
unsafe fn scan_array_spec_x86_avx2(p: *const u8, lo: usize, hi: usize, inner_start: usize, out: &mut ArrayScanChunk) {
    let q_v = Simd::<u8, 32>::splat(b'"');
    let bs_v = Simd::<u8, 32>::splat(b'\\');
    let case_mask = Simd::<u8, 32>::splat(0xDFu8);
    let open_v = Simd::<u8, 32>::splat(0x5Bu8);
    let close_v = Simd::<u8, 32>::splat(0x5Du8);

    let mut prev_esc: u64 = 0u64;
    if lo > inner_start {
        let mut k = lo;
        let mut bs_cnt: usize = 0;
        while k > inner_start && *(p + k - 1) == b'\\' {
            bs_cnt += 1;
            k -= 1;
        }
        prev_esc = (bs_cnt & 1) as u64;
    }

    let mut prev_in_str0: u64 = 0u64;
    let mut d0: i64 = 0;
    let mut min_d0: i64 = 0;
    let mut max_d0: i64 = 0;
    let mut opens0: usize = 0;
    let mut d1: i64 = 0;
    let mut min_d1: i64 = 0;
    let mut max_d1: i64 = 0;
    let mut opens1: usize = 0;

    let mut pos = lo;
    while pos.wrapping_add(64) <= hi {
        let v0 = load_unaligned::<u8, 32>(p + pos);
        let v1 = load_unaligned::<u8, 32>(p + pos + 32);

        let bs = v0.equal(bs_v).to_bits() | v1.equal(bs_v).to_bits() << 32u64;
        let quotes = v0.equal(q_v).to_bits() | v1.equal(q_v).to_bits() << 32u64;
        let m0 = v0 & case_mask;
        let m1 = v1 & case_mask;
        let opens = m0.equal(open_v).to_bits() | m1.equal(open_v).to_bits() << 32u64;
        let closes = m0.equal(close_v).to_bits() | m1.equal(close_v).to_bits() << 32u64;

        let unesc_q = if likely(bs == 0u64 && prev_esc == 0u64) {
            quotes
        } else {
            let escaped = s1::compute_escaped(bs, &mut prev_esc);
            quotes & ~escaped
        };

        let in_str0 = s1::prefix_xor_pclmul(unesc_q) ^ prev_in_str0;
        prev_in_str0 = (in_str0 as i64 >> 63) as u64;

        let op0 = opens & ~in_str0;
        let cl0 = closes & ~in_str0;
        let op1 = opens & in_str0;
        let cl1 = closes & in_str0;

        opens0 = opens0.wrapping_add(op0.count_ones());
        opens1 = opens1.wrapping_add(op1.count_ones());
        step_depth_masks(op0, cl0, &mut d0, &mut min_d0, &mut max_d0);
        step_depth_masks(op1, cl1, &mut d1, &mut min_d1, &mut max_d1);

        pos = pos.wrapping_add(64);
    }

    let mut in_s0 = prev_in_str0 != 0u64;
    let mut esc = prev_esc != 0u64;
    while pos < hi {
        let b = *(p + pos);
        if esc {
            esc = false;
        } else if b == b'\\' {
            esc = true;
        } else if b == b'"' {
            in_s0 = !in_s0;
        } else if b == b'{' || b == b'[' {
            if !in_s0 {
                opens0 = opens0.wrapping_add(1);
                d0 += 1;
                if d0 > max_d0 {
                    max_d0 = d0;
                }
            } else {
                opens1 = opens1.wrapping_add(1);
                d1 += 1;
                if d1 > max_d1 {
                    max_d1 = d1;
                }
            }
        } else if b == b'}' || b == b']' {
            if !in_s0 {
                d0 -= 1;
                if d0 < min_d0 {
                    min_d0 = d0;
                }
            } else {
                d1 -= 1;
                if d1 < min_d1 {
                    min_d1 = d1;
                }
            }
        }
        pos = pos.wrapping_add(1);
    }

    out.flip = if in_s0 {
        0xFFFF_FFFF_FFFF_FFFFu64
    } else {
        0u64
    };
    out.delta0 = d0;
    out.min_depth0 = min_d0;
    out.max_depth0 = max_d0;
    out.opens0 = opens0;
    out.delta1 = d1;
    out.min_depth1 = min_d1;
    out.max_depth1 = max_d1;
    out.opens1 = opens1;
}

@arch(x86_64)
@always_inline
fn scan_array_spec(p: *const u8, lo: usize, hi: usize, inner_start: usize, out: &mut ArrayScanChunk) {
    if detect::has_level(cpu::Level::V3Plus) && hi - lo >= 64 {
        unsafe scan_array_spec_x86_avx2(p, lo, hi, inner_start, out);
        return;
    }
    scan_array_spec_portable(p, lo, hi, inner_start, out);
}

@arch(wasm32)
@always_inline
const fn scan_array_spec(p: *const u8, lo: usize, hi: usize, inner_start: usize, out: &mut ArrayScanChunk) {
    scan_array_spec_portable(p, lo, hi, inner_start, out);
}

// Find the first top-level `,` at depth 0 starting at `start_pos`, also counting `{`/`[` opened
// outside strings in `[start_pos, split_pos)`. Stops at `limit` (pass `inner_end` for unbounded).
// Returns `(split_pos, skipped_opens, finished)`.
const fn find_top_level_comma_with_opens(
    p: *const u8,
    start_pos: usize,
    limit: usize,
    inner_end: usize,
    inner_start: usize,
    entry_in_str: bool,
    entry_depth: i64,
) (usize, usize, bool) {
    let stop = if limit < inner_end {
        limit
    } else {
        inner_end
    };
    let mut pos = start_pos;
    let mut in_str = entry_in_str;
    let mut depth = entry_depth;
    let mut opens: usize = 0;
    if in_str && pos > inner_start {
        let mut k = pos;
        let mut bs_cnt: usize = 0;
        while k > inner_start && unsafe *(p + k - 1) == b'\\' {
            bs_cnt += 1;
            k -= 1;
        }
        if (bs_cnt & 1) != 0 && pos < stop {
            pos += 1;
        }
    }
    while pos < stop {
        if in_str {
            let hit = s1::find_string_special(p, pos, stop);
            if hit >= stop {
                return stop, opens, stop == inner_end;
            }
            let b = unsafe *(p + hit);
            if b == b'\\' {
                pos = hit + 2;
                if pos > stop {
                    return stop, opens, stop == inner_end;
                }
            } else if b == b'"' {
                in_str = false;
                pos = hit + 1;
            } else {
                pos = hit + 1;
            }
        } else {
            let b = unsafe *(p + pos);
            if b == b',' && depth == 0 {
                return pos, opens, true;
            }
            if b == b'"' {
                in_str = true;
            } else if b == b'{' || b == b'[' {
                opens += 1;
                depth += 1;
            } else if b == b'}' || b == b']' {
                depth -= 1;
            }
            pos += 1;
        }
    }
    return stop, opens, stop == inner_end;
}

// Plan top-level array chunk ranges into `ranges_out` (reusing `chunks` and `ranges_out` capacity).
// Returns `Some((is_flat_exact, total_exact_opens))` when parallel split succeeded, or `None` to fall back.
fn build_json_array_ranges_into(
    src: str,
    opts: pdata::Options,
    min_parallel_bytes: usize,
    chunks: &mut Vector<ArrayScanChunk>,
    ranges_out: &mut Vector<ArrayRangeInfo>,
) Option<(bool, usize)> {
    chunks.clear_copy();
    ranges_out.clear_copy();
    let n = src.len();
    let workers = active_workers(opts);
    if n < min_parallel_bytes || workers < 2 {
        return None;
    }

    let p = src.ptr();
    let start = s1::skip_ws_fast(p, 0, n);
    if start >= n || unsafe *(p + start) != b'[' {
        return None;
    }
    let mut end = n;
    while end > start + 1 {
        let b = unsafe *(p + end - 1);
        if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' {
            end -= 1;
        } else {
            break;
        }
    }
    if end <= start + 1 || unsafe *(p + end - 1) != b']' {
        return None;
    }
    let inner_end = end - 1;
    let inner_start = s1::skip_ws_fast(p, start + 1, inner_end);
    if inner_start >= inner_end || unsafe *(p + inner_start) != b'{' {
        return None;
    }

    let inner_len = inner_end - inner_start;
    let min_chunk_bytes = if min_parallel_bytes >= 64 * 1024 {
        32 * 1024usize
    } else {
        128usize
    };
    let is_static = switch opts.schedule {
        pdata::Schedule::Static => true,
        _ => false,
    };
    let num_chunks = tune_chunk_count(inner_len, workers, min_chunk_bytes, is_static);
    if num_chunks <= 1 {
        return None;
    }

    let step = inner_len / num_chunks;
    if chunks.capacity() < num_chunks {
        chunks.reserve(num_chunks);
    }
    for c in 0..num_chunks {
        let lo = inner_start + c * step;
        let hi = if c + 1 == num_chunks {
            inner_end
        } else {
            inner_start + (c + 1) * step
        };
        chunks.push(
            ArrayScanChunk {
                lo: lo,
                hi: hi,
                is_first: c == 0,
                flip: 0u64,
                delta0: 0,
                min_depth0: 0,
                max_depth0: 0,
                opens0: 0,
                delta1: 0,
                min_depth1: 0,
                max_depth1: 0,
                opens1: 0,
                entry_in_str: 0u64,
                entry_depth: 0,
                prefix_opens: 0,
                split_pos: inner_end,
                split_opens: 0,
                split_done: c == 0,
            },
        );
    }

    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }
    let shared_in = SharedPaddedPtr { ptr: p, total_len: n };

    // Phase 1: Parallel SIMD 2-state scan for string parity, depth deltas, and open counts.
    pdata::each_mut_with(
        chunks.as_mut_slice(),
        run_opts,
        |c: &mut ArrayScanChunk| {
            scan_array_spec(shared_in.ptr, c.lo, c.hi, inner_start, c);
        },
    );

    // Phase 2: Serial O(chunks) resolution and invariant check (balanced quotes/braces, no premature `]`).
    let mut cur_in_str: u64 = 0u64;
    let mut cur_depth: i64 = 0;
    let mut cur_opens: usize = 0;
    let mut min_global_depth: i64 = 0;
    let mut max_global_depth: i64 = 0;
    for i in 0..chunks.len() {
        chunks[i].entry_in_str = cur_in_str;
        chunks[i].entry_depth = cur_depth;
        chunks[i].prefix_opens = cur_opens;
        if cur_in_str == 0u64 {
            let lo_d = cur_depth + chunks[i].min_depth0;
            let hi_d = cur_depth + chunks[i].max_depth0;
            if lo_d < min_global_depth {
                min_global_depth = lo_d;
            }
            if hi_d > max_global_depth {
                max_global_depth = hi_d;
            }
            cur_depth += chunks[i].delta0;
            cur_opens += chunks[i].opens0;
        } else {
            let lo_d = cur_depth + chunks[i].min_depth1;
            let hi_d = cur_depth + chunks[i].max_depth1;
            if lo_d < min_global_depth {
                min_global_depth = lo_d;
            }
            if hi_d > max_global_depth {
                max_global_depth = hi_d;
            }
            cur_depth += chunks[i].delta1;
            cur_opens += chunks[i].opens1;
        }
        cur_in_str ^= chunks[i].flip;
    }

    if cur_in_str != 0u64 || cur_depth != 0 || min_global_depth < 0 || max_global_depth >= ARRAY_SAFE_MAX_DEPTH {
        return None;
    }

    // Phase 2b: Find exact top-level `,` boundary serially within a tiny 4 KiB budget per cut point
    // (eliminates an entire parallel barrier on typical JSON arrays; falls back to parallel only for
    // huge >4 KiB individual elements).
    let mut any_unfinished = false;
    for i in 1..chunks.len() {
        let lim = chunks[i].lo.saturating_add(ARRAY_SERIAL_COMMA_BUDGET);
        let (sp, so, done) = find_top_level_comma_with_opens(
            p,
            chunks[i].lo,
            lim,
            inner_end,
            inner_start,
            chunks[i].entry_in_str != 0u64,
            chunks[i].entry_depth,
        );
        chunks[i].split_pos = sp;
        chunks[i].split_opens = so;
        chunks[i].split_done = done;
        if !done {
            any_unfinished = true;
        }
    }

    if unlikely(any_unfinished) {
        pdata::each_mut_with(
            chunks.as_mut_slice(),
            run_opts,
            |c: &mut ArrayScanChunk| {
                if !c.split_done {
                    let (sp, so, _) = find_top_level_comma_with_opens(
                        shared_in.ptr,
                        c.lo,
                        inner_end,
                        inner_end,
                        inner_start,
                        c.entry_in_str != 0u64,
                        c.entry_depth,
                    );
                    c.split_pos = sp;
                    c.split_opens = so;
                    c.split_done = true;
                }
            },
        );
    }

    let is_flat_exact = max_global_depth == 1 && cur_opens > 0;
    let mut prev_lo = inner_start;
    let mut prev_opens: usize = 0;
    let mut out_off: usize = 0;
    for i in 1..chunks.len() {
        let sp = chunks[i].split_pos;
        if sp < inner_end && sp >= prev_lo {
            if sp == prev_lo || sp + 1 >= inner_end {
                return None;
            }
            let end_opens = chunks[i].prefix_opens + chunks[i].split_opens;
            let cnt = if is_flat_exact && end_opens >= prev_opens {
                end_opens - prev_opens
            } else {
                0usize
            };
            ranges_out.push(
                ArrayRangeInfo { lo: prev_lo, hi: sp, exact_count: cnt, out_start: out_off, written: 0, ok: false },
            );
            out_off += cnt;
            prev_lo = sp + 1;
            prev_opens = end_opens;
        }
    }
    if prev_lo < inner_end {
        let cnt = if is_flat_exact && cur_opens >= prev_opens {
            cur_opens - prev_opens
        } else {
            0usize
        };
        ranges_out.push(
            ArrayRangeInfo { lo: prev_lo, hi: inner_end, exact_count: cnt, out_start: out_off, written: 0, ok: false },
        );
        out_off += cnt;
    }
    if ranges_out.len() <= 1 {
        return None;
    }
    let exact_ok = is_flat_exact && out_off == cur_opens;
    return Some((exact_ok, cur_opens));
}

fn parse_array_chunk_into<T: wire::Decode>(src: str, lo: usize, hi: usize, out: &mut Vector<T>) Result<
    Unit,
    wire::WireError
> {
    let chunk = unsafe str::from_raw(src.ptr() + lo, hi - lo);
    let mut r = wire::JsonReader::new(chunk);
    if r.is_eof_after_ws() {
        return Err(wire::WireError::new(wire::WireErrorKind::UnexpectedToken, lo + r.offset()));
    }
    loop {
        switch T::decode_json(&mut r) {
            Ok(val) => {
                out.push(val);
            },
            Err(e) => {
                return Err(wire::WireError::new(e.kind, lo + e.offset));
            },
        }
        if r.is_eof_after_ws() {
            break;
        }
        if let Err(e) = r.expect_byte(b',') {
            return Err(wire::WireError::new(e.kind, lo + e.offset));
        }
        if r.is_eof_after_ws() {
            return Err(wire::WireError::new(wire::WireErrorKind::UnexpectedToken, lo + r.offset()));
        }
    }
    return Ok(Unit {});
}

// Decode an array chunk directly into uninitialized slots `dst[0..max_recs)`.
// Never writes past `max_recs`; returns `true` iff decoding succeeded and (`!require_exact || written == max_recs`).
fn parse_array_chunk_direct<T: wire::Decode>(
    src: str,
    lo: usize,
    hi: usize,
    dst: *mut T,
    max_recs: usize,
    require_exact: bool,
    written_out: &mut usize,
) bool {
    let chunk = unsafe str::from_raw(src.ptr() + lo, hi - lo);
    let mut r = wire::JsonReader::new(chunk);
    if r.is_eof_after_ws() {
        *written_out = 0;
        return false;
    }
    let mut w: usize = 0;
    loop {
        if unlikely(w >= max_recs) {
            *written_out = w;
            return false;
        }
        switch T::decode_json(&mut r) {
            Ok(val) => {
                if sizeof(T) > 0 {
                    unsafe *(dst + w) = val;
                } else {
                    forget(val);
                }
                w = w.wrapping_add(1);
            },
            Err(_) => {
                *written_out = w;
                return false;
            },
        }
        if r.is_eof_after_ws() {
            break;
        }
        if let Err(_) = r.expect_byte(b',') {
            *written_out = w;
            return false;
        }
        if r.is_eof_after_ws() {
            *written_out = w;
            return false;
        }
    }
    *written_out = w;
    return if require_exact {
        w == max_recs
    } else {
        w > 0
    };
}

// Speculative O(chunks) array splitter: finds candidate `}, {` boundaries near uniform cut points
// in < 1 us (reading only ~100 bytes per cut instead of scanning the entire document).
// Soundness proof by induction from chunk 0: `lo_0 = inner_start` is guaranteed to be outside any
// string at depth 0. Every chunk `i` runs strict RFC 8259 `T::decode_json` + `,` separation across
// `[lo_i, hi_i)` with `src[hi_i] == ','` and `r.is_eof_after_ws()` at `hi_i`. Because `T::decode_json`
// is deterministic and prefix-free, chunk `i` succeeding implies `hi_i` is genuinely outside any
// string at depth 0, making `lo_{i+1} = hi_i + 1` a valid top-level element start. If ANY candidate
// cut landed inside a string or nested object, that chunk fails `T::decode_json` cleanly and the
// caller falls back to the exact 2-state SIMD scanner (`build_json_array_ranges_into`).
fn find_speculative_array_splits(
    src: str,
    opts: pdata::Options,
    min_parallel_bytes: usize,
    ranges_out: &mut Vector<ArrayRangeInfo>,
) bool {
    ranges_out.clear_copy();
    let n = src.len();
    let workers = active_workers(opts);
    if n < min_parallel_bytes || workers < 2 {
        return false;
    }
    let p = src.ptr();
    let start = s1::skip_ws_fast(p, 0, n);
    if start >= n || unsafe *(p + start) != b'[' {
        return false;
    }
    let mut end = n;
    while end > start + 1 {
        let b = unsafe *(p + end - 1);
        if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' {
            end -= 1;
        } else {
            break;
        }
    }
    if end <= start + 1 || unsafe *(p + end - 1) != b']' {
        return false;
    }
    let inner_end = end - 1;
    let inner_start = s1::skip_ws_fast(p, start + 1, inner_end);
    if inner_start >= inner_end || unsafe *(p + inner_start) != b'{' {
        return false;
    }

    let inner_len = inner_end - inner_start;
    let min_chunk_bytes = if min_parallel_bytes >= 64 * 1024 {
        32 * 1024usize
    } else {
        128usize
    };
    let is_static = switch opts.schedule {
        pdata::Schedule::Static => true,
        _ => false,
    };
    let num_chunks = tune_chunk_count(inner_len, workers, min_chunk_bytes, is_static);
    if num_chunks <= 1 {
        return false;
    }

    let step = inner_len / num_chunks;
    if ranges_out.capacity() < num_chunks {
        ranges_out.reserve(num_chunks);
    }
    let mut prev = inner_start;
    for c in 1..num_chunks {
        let mut pos = inner_start + c * step;
        if pos <= prev {
            pos = prev + 1;
        }
        let lim = if pos + step < inner_end {
            pos + step
        } else {
            inner_end
        };
        let mut found = inner_end;
        while pos < lim {
            if unsafe *(p + pos) == b'}' {
                let q = s1::skip_ws_fast(p, pos + 1, inner_end);
                if q < inner_end && unsafe *(p + q) == b',' {
                    let q2 = s1::skip_ws_fast(p, q + 1, inner_end);
                    if q2 < inner_end && unsafe *(p + q2) == b'{' {
                        found = q;
                        break;
                    }
                }
            }
            pos += 1;
        }
        if found < inner_end && found > prev {
            ranges_out.push(ArrayRangeInfo { lo: prev, hi: found, exact_count: 0, out_start: 0, written: 0, ok: false });
            prev = found + 1;
        }
    }
    if prev < inner_end {
        ranges_out.push(ArrayRangeInfo { lo: prev, hi: inner_end, exact_count: 0, out_start: 0, written: 0, ok: false });
    }
    return ranges_out.len() > 1;
}

// Decode `scratch.ranges` in parallel into reusable `scratch.slabs`, scatter into empty `out`,
// and return slab capacities to `scratch.slabs`. Returns `true` iff all chunks decoded cleanly.
fn decode_ranges_via_slabs<T: wire::Decode + Send>(
    src: str,
    run_opts: pdata::Options,
    out: &mut Vector<T>,
    scratch: &mut ArrayParallelScratch<T>,
) bool {
    let n_ranges = scratch.ranges.len();
    while scratch.slabs.len() < n_ranges {
        scratch.slabs.push(Vector::<T>::new());
    }
    for i in 0..n_ranges {
        scratch.slabs[i].clear();
    }

    let mut tasks = Vector::<NdjsonChunk<T>>::with_capacity(n_ranges);
    for i in 0..n_ranges {
        let rg = scratch.ranges[i];
        let mut slab = Vector::<T>::new();
        unsafe ptr::swap(&mut scratch.slabs[i], &mut slab);
        let est = (rg.hi - rg.lo) / 64 + 16;
        if slab.capacity() < est {
            slab.reserve(est);
        }
        tasks.push(NdjsonChunk::<T> { lo: rg.lo, hi: rg.hi, out_start: 0, result: Ok(slab) });
    }

    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut NdjsonChunk<T>| {
            if let Ok(local) = &mut t.result {
                if let Err(e) = parse_array_chunk_into::<T>(src, t.lo, t.hi, local) {
                    t.result = Err(e);
                }
            }
        },
    );

    let mut total: usize = 0;
    let mut ok = true;
    for i in 0..tasks.len() {
        tasks[i].out_start = total;
        switch &tasks[i].result {
            Ok(v) => {
                total += v.len();
            },
            Err(_) => {
                ok = false;
            },
        }
    }

    if ok {
        scatter_chunks_into::<T>(&mut tasks, run_opts, out, total);
    }

    // Return slab capacities back to `scratch.slabs` for zero-alloc reuse across calls.
    for i in 0..tasks.len() {
        if let Ok(v) = &mut tasks[i].result {
            v.clear();
            unsafe ptr::swap(&mut scratch.slabs[i], v);
        }
    }
    return ok;
}

// Zero-slab direct parallel decode for speculative array splits:
// Pass 1 counts `{` bytes per chunk with 128B/iter SIMD (sound upper bound for JSON object arrays;
// exact for flat object arrays like `metrics.json`), reserves `out` ONCE (zero temporary slabs,
// zero scatter memcpy), and Pass 2 decodes directly into disjoint slices of `out`.
fn decode_ranges_direct_speculative<T: wire::Decode + Send>(
    src: str,
    run_opts: pdata::Options,
    out: &mut Vector<T>,
    ranges: &mut Vector<ArrayRangeInfo>,
) bool {
    let shared_in = SharedPaddedPtr { ptr: src.ptr(), total_len: src.len() };
    pdata::each_mut_with(
        ranges.as_mut_slice(),
        run_opts,
        |rg: &mut ArrayRangeInfo| {
            rg.exact_count = unsafe count_byte_range(shared_in.ptr, rg.lo, rg.hi, b'{');
        },
    );

    let mut total_max: usize = 0;
    for i in 0..ranges.len() {
        ranges[i].out_start = total_max;
        ranges[i].written = 0;
        ranges[i].ok = false;
        total_max += ranges[i].exact_count;
    }
    if total_max == 0 {
        return false;
    }
    if out.capacity() < total_max {
        out.reserve(total_max);
    }

    let shared_out = SharedOutPtr::<T> { ptr: out.as_mut_ptr() };
    pdata::each_mut_with(
        ranges.as_mut_slice(),
        run_opts,
        |rg: &mut ArrayRangeInfo| {
            if rg.exact_count == 0 {
                rg.ok = false;
                return;
            }
            let dst = if sizeof(T) == 0 {
                shared_out.ptr
            } else {
                unsafe (shared_out.ptr + rg.out_start)
            };
            rg.ok = parse_array_chunk_direct::<T>(src, rg.lo, rg.hi, dst, rg.exact_count, false, &mut rg.written);
        },
    );

    let mut all_ok = true;
    let mut exact = true;
    let mut actual_total: usize = 0;
    for i in 0..ranges.len() {
        let rg = ranges[i];
        if !rg.ok {
            all_ok = false;
            break;
        }
        if rg.written != rg.exact_count {
            exact = false;
        }
        actual_total += rg.written;
    }

    if likely(all_ok) {
        if unlikely(!exact) && sizeof(T) > 0 {
            let base = shared_out.ptr;
            let mut dst_i: usize = 0;
            for i in 0..ranges.len() {
                let rg = ranges[i];
                if rg.written > 0 {
                    if dst_i != rg.out_start {
                        unsafe ptr::copy(base + rg.out_start, base + dst_i, rg.written);
                    }
                    dst_i += rg.written;
                }
            }
        }
        unsafe out.set_len(actual_total);
        return true;
    }

    if sizeof(T) > 0 {
        let base = shared_out.ptr;
        for i in 0..ranges.len() {
            let rg = ranges[i];
            let mut k: usize = 0;
            while k < rg.written {
                let vp = (&mut unsafe *(base + rg.out_start + k)) as *mut T;
                vp.free();
                k += 1;
            }
        }
    }
    return false;
}

// Parallel decode into an empty `Vector<T>` reusing `scratch`.
// Returns `true` if parallel decode populated `out`, or `false` if caller should fall back to `wire::from_json`.
fn try_parse_json_array_parallel_into_empty<T: wire::Decode + Send>(
    src: str,
    opts: pdata::Options,
    min_parallel_bytes: usize,
    out: &mut Vector<T>,
    scratch: &mut ArrayParallelScratch<T>,
) bool {
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }

    // Fast path: O(chunks) speculative `},{` split (< 1 us) + 128B/iter SIMD `{` bound +
    // zero-slab direct parallel decode into `out` (zero temporary slabs, zero scatter memcpy).
    // Inductively proven sound whenever all chunks decode cleanly; falls back to exact 2-state
    // SIMD boundary resolution if any speculative split hit a string or nested object.
    if find_speculative_array_splits(src, opts, min_parallel_bytes, &mut scratch.ranges) {
        if decode_ranges_direct_speculative::<T>(src, run_opts, out, &mut scratch.ranges) {
            return true;
        }
        out.clear();
    }

    // Exact 2-state SIMD fallback (handles adversarial `},{` inside strings & nested arrays of objects).
    let (exact_ok, total_exact) = switch build_json_array_ranges_into(
        src,
        opts,
        min_parallel_bytes,
        &mut scratch.chunks,
        &mut scratch.ranges,
    ) {
        Some(pair) => pair,
        None => {
            return false;
        },
    };

    if exact_ok && total_exact > 0 {
        if out.capacity() < total_exact {
            out.reserve(total_exact);
        }
        let shared_out = SharedOutPtr::<T> { ptr: out.as_mut_ptr() };
        pdata::each_mut_with(
            &mut scratch.ranges,
            run_opts,
            |rg: &mut ArrayRangeInfo| {
                let dst = if sizeof(T) == 0 {
                    shared_out.ptr
                } else {
                    unsafe (shared_out.ptr + rg.out_start)
                };
                rg.ok = parse_array_chunk_direct::<T>(src, rg.lo, rg.hi, dst, rg.exact_count, true, &mut rg.written);
            },
        );

        let mut all_ok = true;
        for i in 0..scratch.ranges.len() {
            if !scratch.ranges[i].ok {
                all_ok = false;
                break;
            }
        }
        if likely(all_ok) {
            unsafe out.set_len(total_exact);
            return true;
        }
        if sizeof(T) > 0 {
            let base = shared_out.ptr;
            for i in 0..scratch.ranges.len() {
                let rg = scratch.ranges[i];
                let mut k: usize = 0;
                while k < rg.written {
                    let vp = (&mut unsafe *(base + rg.out_start + k)) as *mut T;
                    vp.free();
                    k += 1;
                }
            }
        }
        return false;
    }

    return decode_ranges_via_slabs::<T>(src, run_opts, out, scratch);
}

fn try_decode_json_array_chunks<T: wire::Decode + Send>(src: str, opts: pdata::Options, min_parallel_bytes: usize) Option<
    Vector<NdjsonChunk<T>>
> {
    let mut chunks = Vector::<ArrayScanChunk>::new();
    let mut ranges = Vector::<ArrayRangeInfo>::new();
    switch build_json_array_ranges_into(src, opts, min_parallel_bytes, &mut chunks, &mut ranges) {
        Some(_) => {},
        None => {
            return None;
        },
    }
    let mut tasks = Vector::<NdjsonChunk<T>>::with_capacity(ranges.len());
    for i in 0..ranges.len() {
        let rg = ranges[i];
        tasks.push(NdjsonChunk::<T> { lo: rg.lo, hi: rg.hi, out_start: 0, result: Ok(Vector::<T>::new()) });
    }

    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }

    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut NdjsonChunk<T>| {
            let est = (t.hi - t.lo) / 64 + 16;
            let mut local = Vector::<T>::with_capacity(est);
            switch parse_array_chunk_into::<T>(src, t.lo, t.hi, &mut local) {
                Ok(_) => {
                    t.result = Ok(local);
                },
                Err(e) => {
                    t.result = Err(e);
                },
            }
        },
    );

    let mut total: usize = 0;
    for i in 0..tasks.len() {
        tasks[i].out_start = total;
        switch &tasks[i].result {
            Ok(v) => {
                total += v.len();
            },
            Err(_) => {
                return None;
            },
        }
    }
    return Some(tasks);
}

/// Parse a top-level JSON array of objects (`[{...},{...},...]`) into `Vector<T>` in parallel
/// across performance cores, preserving exact input order.
///
/// Falls back to single-threaded `wire::from_json` on small inputs (< 64 KiB), non-array/nested
/// edge cases, or invalid JSON so error categories and byte offsets match single-threaded decoding.
pub fn parse_json_array_parallel<T: wire::Decode + Send>(src: str) Result<Vector<T>, wire::WireError> {
    return parse_json_array_parallel_with::<T>(src, default_parallel_options(), ARRAY_PARALLEL_MIN_BYTES);
}

/// Parse a top-level JSON array of objects into `Vector<T>` in parallel with explicit options
/// and minimum parallel byte threshold.
pub fn parse_json_array_parallel_with<T: wire::Decode + Send>(src: str, opts: pdata::Options, min_parallel_bytes: usize) Result<
    Vector<T>,
    wire::WireError
> {
    let mut out = Vector::<T>::new();
    let mut scratch = ArrayParallelScratch::<T>::new();
    if try_parse_json_array_parallel_into_empty::<T>(src, opts, min_parallel_bytes, &mut out, &mut scratch) {
        return Ok(out);
    }
    return wire::from_json::<Vector<T>>(src);
}

/// Parse a top-level JSON array of objects into an existing reusable `Vector<T>` in parallel across
/// performance cores, avoiding fresh output allocations and zero-page fault storms across calls.
pub fn parse_json_array_parallel_into<T: wire::Decode + Send>(src: str, out: &mut Vector<T>) Result<
    Unit,
    wire::WireError
> {
    let mut scratch = ArrayParallelScratch::<T>::new();
    return parse_json_array_parallel_with_scratch::<T>(src, out, &mut scratch);
}

/// Parse a top-level JSON array of objects into an existing reusable `Vector<T>` using reusable
/// [`ArrayParallelScratch`] state (zero heap allocations per call after warmup).
pub fn parse_json_array_parallel_with_scratch<T: wire::Decode + Send>(
    src: str,
    out: &mut Vector<T>,
    scratch: &mut ArrayParallelScratch<T>,
) Result<Unit, wire::WireError> {
    out.clear();
    if try_parse_json_array_parallel_into_empty::<T>(
        src,
        default_parallel_options(),
        ARRAY_PARALLEL_MIN_BYTES,
        out,
        scratch,
    ) {
        return Ok(Unit {});
    }
    let fallback = wire::from_json::<Vector<T>>(src)?;
    *out = fallback;
    return Ok(Unit {});
}

fn try_reduce_array_ranges<
    T: wire::Decode,
    R: Send,
    MK: fn() R + Send + Sync,
    FOLD: fn(&T, &mut R) + Send + Sync,
    COMB: fn(R, R) R
>(src: str, opts: pdata::Options, ranges: &Vector<ArrayRangeInfo>, make: MK, fold: FOLD, combine: COMB) Option<R> {
    let mut tasks = Vector::<NdjsonReduceTask<R>>::with_capacity(ranges.len());
    for i in 0..ranges.len() {
        let rg = ranges[i];
        tasks.push(NdjsonReduceTask::<R> { lo: rg.lo, hi: rg.hi, result: None });
    }
    pdata::each_mut_with(
        &mut tasks,
        opts,
        |t: &mut NdjsonReduceTask<R>| {
            let mut acc = make();
            let chunk = unsafe str::from_raw(src.ptr() + t.lo, t.hi - t.lo);
            let mut r = wire::JsonReader::new(chunk);
            let mut err_opt: Option<wire::WireError> = None;
            if r.is_eof_after_ws() {
                err_opt = Some(wire::WireError::new(wire::WireErrorKind::UnexpectedToken, t.lo + r.offset()));
            } else {
                loop {
                    switch T::decode_json(&mut r) {
                        Ok(val) => {
                            fold(&val, &mut acc);
                        },
                        Err(e) => {
                            err_opt = Some(wire::WireError::new(e.kind, t.lo + e.offset));
                            break;
                        },
                    }
                    if r.is_eof_after_ws() {
                        break;
                    }
                    if let Err(e) = r.expect_byte(b',') {
                        err_opt = Some(wire::WireError::new(e.kind, t.lo + e.offset));
                        break;
                    }
                    if r.is_eof_after_ws() {
                        err_opt = Some(wire::WireError::new(wire::WireErrorKind::UnexpectedToken, t.lo + r.offset()));
                        break;
                    }
                }
            }
            switch err_opt {
                Some(e) => {
                    t.result = Some(Result::<R, wire::WireError>::Err(e));
                },
                None => {
                    t.result = Some(Result::<R, wire::WireError>::Ok(acc));
                },
            }
        },
    );

    for i in 0..tasks.len() {
        if let Some(Err(_)) = &tasks[i].result {
            return None;
        }
    }
    let mut acc_opt: Option<R> = None;
    for i in 0..tasks.len() {
        if let Some(Ok(part)) = tasks[i].result.take() {
            acc_opt = (switch acc_opt {
                Some(prev) => Some(combine(prev, part)),
                None => Some(part),
            });
        }
    }
    return Some(
        switch acc_opt {
            Some(acc) => acc,
            None => make(),
        },
    );
}

/// Zero-merge parallel JSON array reduction across performance cores.
///
/// Uses an O(chunks) speculative `},{` split (< 1 us) and decodes each element onto the worker's
/// stack in a SINGLE parallel barrier without allocating `Vector<T>` or running a Phase 1 full-file
/// scan; falls back to exact 2-state SIMD boundary resolution and then single-threaded decoding on
/// adversarial strings, nested arrays, or invalid JSON.
pub fn reduce_json_array_parallel<
    T: wire::Decode,
    R: Send,
    MK: fn() R + Send + Sync,
    FOLD: fn(&T, &mut R) + Send + Sync,
    COMB: fn(R, R) R
>(src: str, make: MK, fold: FOLD, combine: COMB) Result<R, wire::WireError> {
    let opts = default_parallel_options();
    let mut ranges = Vector::<ArrayRangeInfo>::new();

    // Fast path: 1-barrier speculative split + inductively verified decode+fold.
    if find_speculative_array_splits(src, opts, ARRAY_PARALLEL_MIN_BYTES, &mut ranges) {
        if let Some(acc) = try_reduce_array_ranges::<T, R, MK, FOLD, COMB>(src, opts, &ranges, make, fold, combine) {
            return Ok(acc);
        }
    }

    // Exact 2-state SIMD fallback (adversarial `},{` inside strings or nested arrays of objects).
    let mut chunks = Vector::<ArrayScanChunk>::new();
    if let Some(_) = build_json_array_ranges_into(src, opts, ARRAY_PARALLEL_MIN_BYTES, &mut chunks, &mut ranges) {
        if let Some(acc) = try_reduce_array_ranges::<T, R, MK, FOLD, COMB>(src, opts, &ranges, make, fold, combine) {
            return Ok(acc);
        }
    }

    // Single-threaded fallback (preserves exact error kinds & byte offsets).
    let mut acc = make();
    let mut r = wire::JsonReader::new(src);
    r.expect_byte(b'[')?;
    if r.peek() == Some(b']') {
        r.expect_byte(b']')?;
    } else {
        loop {
            let val = T::decode_json(&mut r)?;
            fold(&val, &mut acc);
            let sep = r.consume_array_sep();
            if sep == b',' {
                continue;
            }
            if sep == b']' {
                break;
            }
            return Err(wire::WireError::new(wire::WireErrorKind::UnexpectedToken, r.offset()));
        }
    }
    r.expect_eof()?;
    return Ok(acc);
}

/// Parse a top-level JSON array of objects (`[{...},{...},...]`) in parallel across performance
/// cores directly into a 64-byte-aligned `SoA<T>`.
///
/// Falls back to single-threaded `from_json_soa` on small inputs (< 64 KiB), non-array/nested
/// edge cases, or invalid JSON so correctness matches single-threaded decoding.
pub fn parse_json_array_soa_parallel<T: wire::Decode + Send>(src: str) Result<soa::SoA<T>, wire::WireError> {
    return parse_json_array_soa_parallel_with::<T>(src, default_parallel_options(), ARRAY_PARALLEL_MIN_BYTES);
}

/// Parse a top-level JSON array of objects into `SoA<T>` in parallel with explicit options
/// and minimum parallel byte threshold.
pub fn parse_json_array_soa_parallel_with<T: wire::Decode + Send>(
    src: str,
    opts: pdata::Options,
    min_parallel_bytes: usize,
) Result<soa::SoA<T>, wire::WireError> {
    let mut tasks = switch try_decode_json_array_chunks::<T>(src, opts, min_parallel_bytes) {
        Some(t) => t,
        None => {
            return jsoa::from_json_soa::<T>(src);
        },
    };
    let last_i = tasks.len() - 1;
    let total = tasks[last_i].out_start + (switch &tasks[last_i].result {
        Ok(v) => v.len(),
        Err(_) => 0usize,
    });
    return Ok(append_chunks_to_soa::<T>(&mut tasks, total));
}

// ============================================================================
// Speculative 2-State Parallel Stage 1 Structural Indexer
// ============================================================================

@derive(Copy)
struct Stage1ChunkTask {
    lo: usize,
    hi: usize,
    block_lo: usize,
    num_blocks: usize,
    is_first: bool,
    chosen_state: u64,
    out_start: usize,
    chunk_tokens: usize,
    spec: s1::SpecChunkSummary,
}

/// Speculative 2-state multi-core Stage 1 SIMD structural indexer over a 64-byte-padded input.
///
/// For inputs < 256 KB, runs single-threaded `stage1::index_padded` directly. For larger documents,
/// partitions input at 64-byte boundaries, runs hardware SIMD classification (`NEON+PMULL` /
/// `AVX2+PCLMULQDQ` / portable) and codepoint-aligned UTF-8 validation across performance cores
/// under both string-entry parities (`in_str = 0` and `in_str = 1`), resolves exact boundary parity
/// in O(chunks), and extracts structural `u32` offsets in parallel into `idx` using NEON LUT scatter.
///
/// Output offsets and error categories are bit-for-bit identical to single-threaded `stage1::index_padded`.
pub fn index_parallel(input: pad::PaddedSlice, check_utf8: bool, idx: &mut s1::Stage1Index) s1::Stage1Error {
    return index_parallel_with(input, check_utf8, idx, default_parallel_options(), STAGE1_PARALLEL_MIN_BYTES);
}

/// Speculative multi-core Stage 1 indexer with explicit parallel options and chunking threshold
/// (exposed so tests can exercise multi-chunk boundary resolution on small inputs).
pub fn index_parallel_with(
    input: pad::PaddedSlice,
    check_utf8: bool,
    idx: &mut s1::Stage1Index,
    opts: pdata::Options,
    min_parallel_bytes: usize,
) s1::Stage1Error {
    let n = input.len;
    if n == 0 {
        idx.clear();
        return s1::Stage1Error::Empty;
    }
    if n < min_parallel_bytes || n < 128 {
        return s1::index_padded(input, check_utf8, idx);
    }

    let workers = active_workers(opts);
    if workers < 2 {
        return s1::index_padded(input, check_utf8, idx);
    }
    let total_blocks = (n + 63) / 64;
    if total_blocks < 2 {
        return s1::index_padded(input, check_utf8, idx);
    }

    let is_static = switch opts.schedule {
        pdata::Schedule::Static => true,
        _ => false,
    };
    let mut num_chunks = if is_static {
        workers
    } else if n <= 16 * 1024 * 1024 {
        workers * 4
    } else {
        workers * 8
    };
    let max_chunks = if min_parallel_bytes >= 64 * 1024 {
        total_blocks / 128
    } else {
        total_blocks
    };
    if num_chunks > max_chunks {
        num_chunks = max_chunks;
    }
    if num_chunks < 2 {
        return s1::index_padded(input, check_utf8, idx);
    }

    let blocks_per_chunk = (total_blocks + num_chunks - 1) / num_chunks;
    let mut tasks = Vector::<Stage1ChunkTask>::with_capacity(num_chunks);
    let mut lo: usize = 0;
    let mut block_lo: usize = 0;
    let mut idx_c: usize = 0;
    while lo < n {
        let mut hi = lo + blocks_per_chunk * 64;
        if hi > n {
            hi = n;
        }
        let nb = (hi - lo + 63) / 64;
        tasks.push(
            Stage1ChunkTask {
                lo: lo,
                hi: hi,
                block_lo: block_lo,
                num_blocks: nb,
                is_first: idx_c == 0,
                chosen_state: 0u64,
                out_start: 0,
                chunk_tokens: 0,
                spec: s1::SpecChunkSummary::empty(),
            },
        );
        lo = hi;
        block_lo += nb;
        idx_c += 1;
    }

    if tasks.len() <= 1 {
        return s1::index_padded(input, check_utf8, idx);
    }

    // Reuse `idx`'s internal flat 2-state mask scratch (`masks0[0..total_blocks]` and
    // `masks1[0..total_blocks]`): zero heap alloc/free and zero zero-page fault storms across calls.
    let masks_ptr_base = idx.reserve_parallel_masks(total_blocks * 2);
    let shared_m0 = SharedU64Out { ptr: masks_ptr_base };
    let shared_m1 = SharedU64Out { ptr: unsafe (masks_ptr_base + total_blocks) };

    let shared_in = SharedPaddedPtr { ptr: input.ptr, total_len: n };
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }

    // Phase 1: Parallel SIMD 2-state scan + codepoint-aligned UTF-8 validation.
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut Stage1ChunkTask| {
            let m0 = unsafe (shared_m0.ptr + t.block_lo);
            let m1 = unsafe (shared_m1.ptr + t.block_lo);
            t.spec = unsafe s1::scan_chunk_speculative_raw(
                shared_in.ptr,
                shared_in.total_len,
                t.lo,
                t.hi,
                t.is_first,
                check_utf8,
                m0,
                m1,
            );
        },
    );

    // Phase 2: Serial O(chunks) parity resolution, error check, and output prefix-sum.
    let mut cur_in_str: u64 = 0u64;
    let mut any_ctrl_err = false;
    let mut any_utf8_err = false;
    let mut saw_bs = false;
    let mut total_tokens: usize = 0;

    for c in 0..tasks.len() {
        tasks[c].chosen_state = cur_in_str;
        tasks[c].out_start = total_tokens;
        let cnt = if cur_in_str == 0u64 {
            if tasks[c].spec.ctrl_err0 {
                any_ctrl_err = true;
            }
            tasks[c].spec.count0
        } else {
            if tasks[c].spec.ctrl_err1 {
                any_ctrl_err = true;
            }
            tasks[c].spec.count1
        };
        tasks[c].chunk_tokens = cnt;
        total_tokens += cnt;
        if !tasks[c].spec.utf8_ok {
            any_utf8_err = true;
        }
        if tasks[c].spec.saw_bs {
            saw_bs = true;
        }
        cur_in_str ^= tasks[c].spec.flip;
    }

    idx.clear();
    idx.input_len = n;
    idx.has_escapes = saw_bs;

    if cur_in_str != 0u64 {
        return s1::Stage1Error::UnclosedString;
    }
    if any_ctrl_err {
        return s1::Stage1Error::UnescapedControlChar;
    }
    if check_utf8 && any_utf8_err {
        return s1::Stage1Error::InvalidUtf8;
    }
    if total_tokens == 0 {
        return s1::Stage1Error::Empty;
    }

    let need = total_tokens + 64;
    if idx.offsets.len() < need {
        if idx.offsets.capacity() < need {
            idx.offsets.reserve(need - idx.offsets.len());
        }
        unsafe idx.offsets.set_len(need);
    }
    idx.count = total_tokens;

    let shared_out = SharedU32Out { ptr: idx.offsets.as_mut_ptr() };

    // Phase 3: Parallel NEON LUT bit extraction into strictly disjoint slices of `idx.offsets`.
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut Stage1ChunkTask| {
            if t.chunk_tokens == 0 {
                return;
            }
            let use_state1 = t.chosen_state != 0u64 && !t.is_first;
            let masks_ptr = if use_state1 {
                (unsafe (shared_m1.ptr + t.block_lo)) as *const u64
            } else {
                (unsafe (shared_m0.ptr + t.block_lo)) as *const u64
            };
            unsafe s1::extract_masks_chunk(masks_ptr, t.num_blocks, t.lo, shared_out.ptr, t.out_start, t.chunk_tokens);
        },
    );

    return s1::Stage1Error::Ok;
}

// ============================================================================
// Parallel Mutable Arena DOM (`ArenaDoc` per chunk, zero lock contention)
// ============================================================================

struct ArenaChunkTask {
    lo: usize,
    hi: usize,
    doc: Option<Result<jval::ArenaDoc, tape::JsonError>>,
}

/// Parse a JSONL / NDJSON document across performance cores into independent [`jval::ArenaDoc`]
/// chunks (each chunk's root is an `ArenaArray` of that chunk's records in exact input order).
///
/// Small inputs (< 64 KiB) parse on the calling thread into a single `ArenaDoc`.
pub fn parse_jsonl_arena_parallel(src: str) Result<Vector<jval::ArenaDoc>, tape::JsonError> {
    return parse_jsonl_arena_parallel_with(src, default_parallel_options());
}

/// Parse a JSONL / NDJSON document in parallel into [`jval::ArenaDoc`] chunks with explicit options.
pub fn parse_jsonl_arena_parallel_with(src: str, opts: pdata::Options) Result<Vector<jval::ArenaDoc>, tape::JsonError> {
    let n = src.len();
    let workers = active_workers(opts);
    if n < NDJSON_PARALLEL_MIN_BYTES || workers < 2 {
        let doc = jval::ArenaDoc::parse_jsonl(src)?;
        let mut out = Vector::<jval::ArenaDoc>::with_capacity(1);
        out.push(doc);
        return Ok(out);
    }
    let p = src.ptr();
    let num_chunks = tune_chunk_count(n, workers, 32 * 1024, true);
    if num_chunks <= 1 {
        let doc = jval::ArenaDoc::parse_jsonl(src)?;
        let mut out = Vector::<jval::ArenaDoc>::with_capacity(1);
        out.push(doc);
        return Ok(out);
    }

    let step = n / num_chunks;
    let mut tasks = Vector::<ArenaChunkTask>::with_capacity(num_chunks);
    let mut cur: usize = 0;
    let mut ci: usize = 0;
    while ci < num_chunks && cur < n {
        let lo = cur;
        let mut hi = if ci + 1 == num_chunks {
            n
        } else {
            let target = lo + step;
            if target >= n {
                n
            } else {
                let mut pos = target;
                while pos < n && unsafe *(p + pos) != b'\n' {
                    pos += 1;
                }
                if pos < n {
                    pos + 1
                } else {
                    n
                }
            }
        };
        if hi < lo {
            hi = lo;
        }
        tasks.push(ArenaChunkTask { lo: lo, hi: hi, doc: None });
        cur = hi;
        ci += 1;
    }

    let shared = SharedPaddedPtr { ptr: p, total_len: n };
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut ArenaChunkTask| {
            let chunk = unsafe str::from_raw(shared.ptr + t.lo, t.hi - t.lo);
            t.doc = Some(jval::ArenaDoc::parse_jsonl(chunk));
        },
    );

    let mut out = Vector::<jval::ArenaDoc>::with_capacity(tasks.len());
    for i in 0..tasks.len() {
        let mut slot = Option::<Result<jval::ArenaDoc, tape::JsonError>>::None;
        unsafe ptr::swap(&mut tasks[i].doc, &mut slot);
        switch slot {
            Some(Ok(doc)) => out.push(doc),
            Some(Err(e)) => {
                return Err(tape::JsonError::new(e.kind, tasks[i].lo + e.offset));
            },
            None => {},
        }
    }
    return Ok(out);
}

/// Parse a top-level JSON array (`[{...},{...},...]`) across performance cores into independent
/// [`jval::ArenaDoc`] chunks (each chunk's root is an `ArenaArray` of that chunk's elements in
/// exact input order). Falls back to single-threaded `ArenaDoc::parse` on small or non-array inputs.
pub fn parse_json_array_arena_parallel(src: str) Result<Vector<jval::ArenaDoc>, tape::JsonError> {
    return parse_json_array_arena_parallel_with(src, default_parallel_options(), ARRAY_PARALLEL_MIN_BYTES);
}

/// Parse a top-level JSON array in parallel into [`jval::ArenaDoc`] chunks with explicit options.
pub fn parse_json_array_arena_parallel_with(src: str, opts: pdata::Options, min_parallel_bytes: usize) Result<
    Vector<jval::ArenaDoc>,
    tape::JsonError
> {
    let mut ranges = Vector::<ArrayRangeInfo>::new();
    let has_splits = find_speculative_array_splits(src, opts, min_parallel_bytes, &mut ranges);
    if !has_splits || ranges.len() <= 1 {
        let doc = jval::ArenaDoc::parse(src)?;
        let mut out = Vector::<jval::ArenaDoc>::with_capacity(1);
        out.push(doc);
        return Ok(out);
    }

    let mut tasks = Vector::<ArenaChunkTask>::with_capacity(ranges.len());
    for i in 0..ranges.len() {
        tasks.push(ArenaChunkTask { lo: ranges[i].lo, hi: ranges[i].hi, doc: None });
    }
    let shared = SharedPaddedPtr { ptr: src.ptr(), total_len: src.len() };
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut ArenaChunkTask| {
            let chunk = unsafe str::from_raw(shared.ptr + t.lo, t.hi - t.lo);
            t.doc = Some(jval::ArenaDoc::parse_array_slice(chunk));
        },
    );

    let mut all_ok = true;
    for i in 0..tasks.len() {
        switch &tasks[i].doc {
            Some(Ok(_)) => {},
            _ => {
                all_ok = false;
                break;
            },
        }
    }
    if !all_ok {
        // Speculative comma cut landed inside a string or nested object; fall back cleanly.
        let doc = jval::ArenaDoc::parse(src)?;
        let mut out = Vector::<jval::ArenaDoc>::with_capacity(1);
        out.push(doc);
        return Ok(out);
    }

    let mut out = Vector::<jval::ArenaDoc>::with_capacity(tasks.len());
    for i in 0..tasks.len() {
        let mut slot = Option::<Result<jval::ArenaDoc, tape::JsonError>>::None;
        unsafe ptr::swap(&mut tasks[i].doc, &mut slot);
        if let Some(Ok(doc)) = slot {
            out.push(doc);
        }
    }
    return Ok(out);
}

// ============================================================================
// Parallel Typed & SoA Serialization (`to_json_parallel`, `to_jsonl_parallel`, `to_json_soa_parallel`)
// ============================================================================

const SERIALIZE_PARALLEL_MIN_ITEMS: usize = 256;

struct SerializeChunkTask {
    lo: usize,
    hi: usize,
    out_off: usize,
    buf: String,
}

@derive(Copy)
struct SharedSlicePtr<T> {
    ptr: *const T,
    len: usize,
}

unsafe extend<T: Sync> SharedSlicePtr<T> as Send {}
unsafe extend<T: Sync> SharedSlicePtr<T> as Sync {}

@derive(Copy)
struct SharedU8Out {
    ptr: *mut u8,
}

unsafe extend SharedU8Out as Send {}
unsafe extend SharedU8Out as Sync {}

@derive(Copy)
struct SharedSoaPtr<T> {
    ptr: *const soa::SoA<T>,
}

unsafe extend<T: Sync> SharedSoaPtr<T> as Send {}
unsafe extend<T: Sync> SharedSoaPtr<T> as Sync {}

fn join_serialize_chunks(tasks: &mut Vector<SerializeChunkTask>, run_opts: pdata::Options) String {
    let mut total: usize = 0;
    for i in 0..tasks.len() {
        tasks[i].out_off = total;
        total += tasks[i].buf.len();
    }
    let mut out = String::with_capacity(total);
    if total == 0 {
        return out;
    }
    out.advance_len(total);
    let dst = SharedU8Out { ptr: out.as_mut_ptr() };
    if total >= 65536 {
        pdata::each_mut_with(
            tasks.as_mut_slice(),
            run_opts,
            |t: &mut SerializeChunkTask| {
                let blen = t.buf.len();
                if blen > 0 {
                    unsafe ptr::copy_nonoverlapping(t.buf.as_str().ptr(), dst.ptr + t.out_off, blen);
                }
            },
        );
    } else {
        for i in 0..tasks.len() {
            let blen = tasks[i].buf.len();
            if blen > 0 {
                unsafe ptr::copy_nonoverlapping(tasks[i].buf.as_str().ptr(), dst.ptr + tasks[i].out_off, blen);
            }
        }
    }
    return out;
}

/// Serialize a slice `items: []T` into a compact JSON array `[{...},...]` in parallel across
/// performance cores. Produces byte-for-byte identical output to `wire::to_json`.
pub fn to_json_parallel<T: wire::Encode + Sync>(items: []T) String {
    return to_json_parallel_with::<T>(items, default_parallel_options());
}

/// Serialize `items: []T` into a compact JSON array in parallel with explicit options.
pub fn to_json_parallel_with<T: wire::Encode + Sync>(items: []T, opts: pdata::Options) String {
    let n = items.len();
    let workers = active_workers(opts);
    if n < SERIALIZE_PARALLEL_MIN_ITEMS || workers < 2 {
        let mut w = wire::JsonWriter::new();
        w.reserve(n * (sizeof(T) * 2 + 16) + 2);
        w.write_byte(b'[');
        for i in 0..n {
            if i > 0 {
                w.write_byte(b',');
            }
            items[i].encode_json(&mut w);
        }
        w.write_byte(b']');
        return w.into_string();
    }
    let num_chunks = if workers < n {
        workers
    } else {
        n
    };
    let mut tasks = Vector::<SerializeChunkTask>::with_capacity(num_chunks);
    let base_step = n / num_chunks;
    let rem = n % num_chunks;
    let mut cur: usize = 0;
    for c in 0..num_chunks {
        let sz = base_step + if c < rem {
            1usize
        } else {
            0usize
        };
        tasks.push(SerializeChunkTask { lo: cur, hi: cur + sz, out_off: 0, buf: String::new() });
        cur += sz;
    }
    let shared = SharedSlicePtr::<T> { ptr: items.as_ptr(), len: n };
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut SerializeChunkTask| {
            let count = t.hi - t.lo;
            let mut w = wire::JsonWriter::new();
            w.reserve(count * (sizeof(T) * 2 + 16) + 4);
            if t.lo == 0 {
                w.write_byte(b'[');
            } else {
                w.write_byte(b',');
            }
            for i in t.lo..t.hi {
                if i > t.lo {
                    w.write_byte(b',');
                }
                let elem = unsafe &*(shared.ptr + i);
                elem.encode_json(&mut w);
            }
            if t.hi == shared.len {
                w.write_byte(b']');
            }
            t.buf = w.into_string();
        },
    );
    return join_serialize_chunks(&mut tasks, run_opts);
}

/// Serialize a slice `items: []T` into newline-terminated JSONL in parallel across performance
/// cores. Produces byte-for-byte identical output to `stream::to_jsonl`.
pub fn to_jsonl_parallel<T: wire::Encode + Sync>(items: []T) String {
    return to_jsonl_parallel_with::<T>(items, default_parallel_options());
}

/// Serialize `items: []T` into newline-terminated JSONL in parallel with explicit options.
pub fn to_jsonl_parallel_with<T: wire::Encode + Sync>(items: []T, opts: pdata::Options) String {
    let n = items.len();
    let workers = active_workers(opts);
    if n < SERIALIZE_PARALLEL_MIN_ITEMS || workers < 2 {
        let mut w = wire::JsonWriter::new();
        w.reserve(n * (sizeof(T) * 2 + 16));
        for i in 0..n {
            items[i].encode_json(&mut w);
            w.write_byte(b'\n');
        }
        return w.into_string();
    }
    let num_chunks = if workers < n {
        workers
    } else {
        n
    };
    let mut tasks = Vector::<SerializeChunkTask>::with_capacity(num_chunks);
    let base_step = n / num_chunks;
    let rem = n % num_chunks;
    let mut cur: usize = 0;
    for c in 0..num_chunks {
        let sz = base_step + if c < rem {
            1usize
        } else {
            0usize
        };
        tasks.push(SerializeChunkTask { lo: cur, hi: cur + sz, out_off: 0, buf: String::new() });
        cur += sz;
    }
    let shared = SharedSlicePtr::<T> { ptr: items.as_ptr(), len: n };
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut SerializeChunkTask| {
            let count = t.hi - t.lo;
            let mut w = wire::JsonWriter::new();
            w.reserve(count * (sizeof(T) * 2 + 16));
            for i in t.lo..t.hi {
                let elem = unsafe &*(shared.ptr + i);
                elem.encode_json(&mut w);
                w.write_byte(b'\n');
            }
            t.buf = w.into_string();
        },
    );
    return join_serialize_chunks(&mut tasks, run_opts);
}

/// Serialize a `SoA<T>` container into a compact JSON array `[{...},...]` in parallel across
/// performance cores. Produces byte-for-byte identical output to `soa::to_json_soa`.
pub fn to_json_soa_parallel<T: wire::Encode + Copy + Sync>(s: &soa::SoA<T>) String {
    return to_json_soa_parallel_with::<T>(s, default_parallel_options());
}

/// Serialize `SoA<T>` into a compact JSON array in parallel with explicit options.
pub fn to_json_soa_parallel_with<T: wire::Encode + Copy + Sync>(s: &soa::SoA<T>, opts: pdata::Options) String {
    let n = s.len();
    let workers = active_workers(opts);
    if n < SERIALIZE_PARALLEL_MIN_ITEMS || workers < 2 {
        return jsoa::to_json_soa::<T>(s);
    }
    let num_chunks = if workers < n {
        workers
    } else {
        n
    };
    let mut tasks = Vector::<SerializeChunkTask>::with_capacity(num_chunks);
    let base_step = n / num_chunks;
    let rem = n % num_chunks;
    let mut cur: usize = 0;
    for c in 0..num_chunks {
        let sz = base_step + if c < rem {
            1usize
        } else {
            0usize
        };
        tasks.push(SerializeChunkTask { lo: cur, hi: cur + sz, out_off: 0, buf: String::new() });
        cur += sz;
    }
    let shared = SharedSoaPtr::<T> { ptr: s };
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut SerializeChunkTask| {
            let count = t.hi - t.lo;
            let soa_ref = unsafe &*shared.ptr;
            let mut w = wire::JsonWriter::new();
            w.reserve(count * (sizeof(T) * 2 + 16) + 4);
            if t.lo == 0 {
                w.write_byte(b'[');
            } else {
                w.write_byte(b',');
            }
            for i in t.lo..t.hi {
                if i > t.lo {
                    w.write_byte(b',');
                }
                let row = soa_ref.get(i);
                row.encode_json(&mut w);
            }
            if t.hi == n {
                w.write_byte(b']');
            }
            t.buf = w.into_string();
        },
    );
    return join_serialize_chunks(&mut tasks, run_opts);
}

/// Serialize a `SoA<T>` container into newline-terminated JSONL in parallel across performance cores.
pub fn to_jsonl_soa_parallel<T: wire::Encode + Copy + Sync>(s: &soa::SoA<T>) String {
    return to_jsonl_soa_parallel_with::<T>(s, default_parallel_options());
}

/// Serialize `SoA<T>` into newline-terminated JSONL in parallel with explicit options.
pub fn to_jsonl_soa_parallel_with<T: wire::Encode + Copy + Sync>(s: &soa::SoA<T>, opts: pdata::Options) String {
    let n = s.len();
    let workers = active_workers(opts);
    if n < SERIALIZE_PARALLEL_MIN_ITEMS || workers < 2 {
        let mut w = wire::JsonWriter::new();
        w.reserve(n * (sizeof(T) * 2 + 16));
        for i in 0..n {
            let row = s.get(i);
            row.encode_json(&mut w);
            w.write_byte(b'\n');
        }
        return w.into_string();
    }
    let num_chunks = if workers < n {
        workers
    } else {
        n
    };
    let mut tasks = Vector::<SerializeChunkTask>::with_capacity(num_chunks);
    let base_step = n / num_chunks;
    let rem = n % num_chunks;
    let mut cur: usize = 0;
    for c in 0..num_chunks {
        let sz = base_step + if c < rem {
            1usize
        } else {
            0usize
        };
        tasks.push(SerializeChunkTask { lo: cur, hi: cur + sz, out_off: 0, buf: String::new() });
        cur += sz;
    }
    let shared = SharedSoaPtr::<T> { ptr: s };
    let mut run_opts = opts;
    if run_opts.grain_size == 0 {
        run_opts.grain_size = 1;
    }
    pdata::each_mut_with(
        &mut tasks,
        run_opts,
        |t: &mut SerializeChunkTask| {
            let count = t.hi - t.lo;
            let soa_ref = unsafe &*shared.ptr;
            let mut w = wire::JsonWriter::new();
            w.reserve(count * (sizeof(T) * 2 + 16));
            for i in t.lo..t.hi {
                let row = soa_ref.get(i);
                row.encode_json(&mut w);
                w.write_byte(b'\n');
            }
            t.buf = w.into_string();
        },
    );
    return join_serialize_chunks(&mut tasks, run_opts);
}
