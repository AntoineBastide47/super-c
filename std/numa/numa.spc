// NUMA-aware topology queries, node-local allocation, thread pinning, and parallel first-touch memory ops.

import string as cstring;
import std::mem::ptr as mptr;
import std::mem::volatile as vol;
import std::parallel::data as pdata;
import std::platform::numa as pnuma;

// Chunk size for parallel copy/fill: 64 KiB ensures every worker touches distinct OS pages (4 KiB / 16 KiB)
// for NUMA first-touch locality without false sharing.
const PAR_CHUNK_BYTES: usize = 65536;
// Above 512 KiB on discrete-memory / multi-socket NUMA platforms, stream via `write_nontemporal` + `sfence`
// to avoid RFO cache-line reads. On Apple Silicon (`macos | ios`), unified-memory `memcpy`/`memset`
// (`stp` + `dc zva`) outperforms `stnp`.
const NT_STREAM_THRESHOLD: usize = 524288;
@platform(macos | ios)
const NT_STREAM_AUTO: bool = false;
@platform(linux | android | windows | wasm)
const NT_STREAM_AUTO: bool = true;

/// Number of online NUMA nodes (always at least 1; 1 on UMA platforms).
pub fn node_count() usize {
    return pnuma::node_count();
}

/// NUMA node backing the page containing `ptr`, or `-1` if unknown or `ptr == null`.
pub fn node_of(ptr: *const void) i32 {
    return pnuma::node_of(ptr);
}

/// Pin the calling OS thread to the CPUs of NUMA `node`.
/// Returns `false` if `SC_NUMA_NO_AFFINITY=1`, `node >= node_count()`, or the OS refuses affinity.
pub fn pin_thread_to_node(node: usize) bool {
    return pnuma::pin_thread_to_node(node);
}

/// Allocate `bytes` aligned to `align` bound to NUMA `node` (must be freed with `free_on_node`).
pub unsafe fn alloc_on_node(node: usize, bytes: usize, align: usize) *mut u8 {
    return unsafe pnuma::alloc_on_node(node, bytes, align);
}

/// Release memory previously returned by `alloc_on_node` with the exact same `(bytes, align)`.
pub unsafe fn free_on_node(ptr: *mut u8, bytes: usize, align: usize) {
    unsafe pnuma::free_on_node(ptr, bytes, align);
}

/// Parse a Linux sysfs node/CPU range string (e.g. `"0-3,8-11"`) into a bitset; returns `max_id + 1`.
pub const fn parse_sysfs_list(text: str, bits: []mut u64) usize {
    return pnuma::parse_sysfs_list(text, bits);
}

/// Owning contiguous buffer of `T: Copy + Zeroable` allocated on a specific NUMA node.
@no_const
pub struct NumaBuffer<T> {
    ptr: *mut T,
    len: usize,
    node_id: usize,
}

extend<T> NumaBuffer<T> as Free {
    pub fn free(self: &mut NumaBuffer<T>) {
        if self.ptr != null && self.len != 0 {
            let bytes = self.len * sizeof(T);
            unsafe free_on_node(self.ptr as *mut u8, bytes, alignof(T));
            self.ptr = null;
            self.len = 0;
        }
    }
}

extend<T: Copy> NumaBuffer<T> {
    /// Allocate `len` elements bound to NUMA `node` and fill each slot with `val`.
    pub fn new_filled(node: usize, len: usize, val: T) NumaBuffer<T> {
        if len == 0 || sizeof(T) == 0 {
            return NumaBuffer::<T> { ptr: null, len: len, node_id: node };
        }
        let bytes = len * sizeof(T);
        let raw = unsafe alloc_on_node(node, bytes, alignof(T));
        assert(raw != null, "NumaBuffer::new_filled: allocation failed");
        let ptr = raw as *mut T;
        for i in 0..len {
            unsafe {
                *(ptr + i) = val;
            }
        }
        return NumaBuffer::<T> { ptr: ptr, len: len, node_id: node };
    }
}

extend<T: Copy + Default> NumaBuffer<T> {
    /// Allocate `len` elements bound to NUMA `node`, initialized with `T::default()`.
    pub fn new_zeroed(node: usize, len: usize) NumaBuffer<T> {
        return NumaBuffer::<T>::new_filled(node, len, T::default());
    }
}

extend<T> NumaBuffer<T> {
    pub fn len(self: &Self) usize {
        return self.len;
    }

    pub fn is_empty(self: &Self) bool {
        return self.len == 0;
    }

    pub fn node(self: &Self) usize {
        return self.node_id;
    }

    pub fn as_ptr(self: &Self) *const T {
        return self.ptr;
    }

    pub fn as_mut_ptr(self: &mut Self) *mut T {
        return self.ptr;
    }

    pub fn as_slice(self: &Self) []T {
        return unsafe Slice::<T> { ptr: self.ptr, len: self.len };
    }

    pub fn as_mut_slice(self: &mut Self) []mut T {
        return unsafe SliceMut::<T> { ptr: self.ptr, len: self.len };
    }
}

@derive(Copy)
struct RawCopyCtx {
    dst: *mut u8,
    src: *const u8,
    total: usize,
}
unsafe extend RawCopyCtx as Send {}
unsafe extend RawCopyCtx as Sync {}

@derive(Copy)
struct RawFillCtx {
    dst: *mut u8,
    total: usize,
    val: u8,
}
unsafe extend RawFillCtx as Send {}
unsafe extend RawFillCtx as Sync {}

// Stream `len` bytes from `src` to `dst` using 64-byte unrolled paired non-temporal stores (`stnp`/`movnti`) + `sfence`.
unsafe const fn stream_copy_chunk(dst: *mut u8, src: *const u8, len: usize) {
    let mut i: usize = 0;
    let mis = dst as usize & 15;
    if mis != 0 {
        let head = 16 - mis;
        let n = if head < len {
            head
        } else {
            len
        };
        let _ = unsafe cstring::memcpy(dst, src, n);
        i = n;
    }
    while len - i >= 64 {
        let s0 = unsafe mptr::read_unaligned::<u64>(src + i);
        let s1 = unsafe mptr::read_unaligned::<u64>(src + i + 8);
        let s2 = unsafe mptr::read_unaligned::<u64>(src + i + 16);
        let s3 = unsafe mptr::read_unaligned::<u64>(src + i + 24);
        let s4 = unsafe mptr::read_unaligned::<u64>(src + i + 32);
        let s5 = unsafe mptr::read_unaligned::<u64>(src + i + 40);
        let s6 = unsafe mptr::read_unaligned::<u64>(src + i + 48);
        let s7 = unsafe mptr::read_unaligned::<u64>(src + i + 56);
        let dp = (dst + i) as *mut u64;
        unsafe vol::write_nontemporal(dp, s0);
        unsafe vol::write_nontemporal(dp + 1, s1);
        unsafe vol::write_nontemporal(dp + 2, s2);
        unsafe vol::write_nontemporal(dp + 3, s3);
        unsafe vol::write_nontemporal(dp + 4, s4);
        unsafe vol::write_nontemporal(dp + 5, s5);
        unsafe vol::write_nontemporal(dp + 6, s6);
        unsafe vol::write_nontemporal(dp + 7, s7);
        i += 64;
    }
    while len - i >= 16 {
        let a = unsafe mptr::read_unaligned::<u64>(src + i);
        let b = unsafe mptr::read_unaligned::<u64>(src + i + 8);
        let dp = (dst + i) as *mut u64;
        unsafe vol::write_nontemporal(dp, a);
        unsafe vol::write_nontemporal(dp + 1, b);
        i += 16;
    }
    if i < len {
        let _ = unsafe cstring::memcpy(dst + i, src + i, len - i);
    }
    vol::sfence();
}

// Stream `len` bytes of `val` into `dst` using 64-byte unrolled paired non-temporal stores (`stnp`/`movnti`) + `sfence`.
unsafe const fn stream_fill_chunk(dst: *mut u8, val: u8, len: usize) {
    let mut i: usize = 0;
    let mis = dst as usize & 15;
    if mis != 0 {
        let head = 16 - mis;
        let n = if head < len {
            head
        } else {
            len
        };
        let _ = unsafe cstring::memset(dst, val, n);
        i = n;
    }
    let word = val as u64 * 0x0101010101010101u64;
    while len - i >= 64 {
        let dp = (dst + i) as *mut u64;
        unsafe vol::write_nontemporal(dp, word);
        unsafe vol::write_nontemporal(dp + 1, word);
        unsafe vol::write_nontemporal(dp + 2, word);
        unsafe vol::write_nontemporal(dp + 3, word);
        unsafe vol::write_nontemporal(dp + 4, word);
        unsafe vol::write_nontemporal(dp + 5, word);
        unsafe vol::write_nontemporal(dp + 6, word);
        unsafe vol::write_nontemporal(dp + 7, word);
        i += 64;
    }
    while len - i >= 16 {
        let dp = (dst + i) as *mut u64;
        unsafe vol::write_nontemporal(dp, word);
        unsafe vol::write_nontemporal(dp + 1, word);
        i += 16;
    }
    if i < len {
        let _ = unsafe cstring::memset(dst + i, val, len - i);
    }
    vol::sfence();
}

/// Copy `src` into `dst` in parallel across page-aligned 64 KiB chunks for NUMA first-touch bandwidth.
/// Uses non-temporal streaming stores when `src.len() >= 512 KiB` to avoid cache pollution.
/// Panics if `dst.len() != src.len()`.
pub fn copy_parallel(dst: []mut u8, src: []u8) {
    assert(dst.len() == src.len(), "numa::copy_parallel: length mismatch");
    let total = src.len();
    if total == 0 {
        return;
    }
    if total < PAR_CHUNK_BYTES * 2 {
        unsafe {
            let _ = cstring::memcpy(dst.ptr, src.ptr, total);
        }
        return;
    }
    let stream = NT_STREAM_AUTO && total >= NT_STREAM_THRESHOLD;
    let nchunks = (total + PAR_CHUNK_BYTES - 1) / PAR_CHUNK_BYTES;
    let ctx = RawCopyCtx { dst: dst.ptr, src: src.ptr, total: total };
    pdata::range(
        0..nchunks,
        |ci| {
            let off = ci * PAR_CHUNK_BYTES;
            let rem = ctx.total - off;
            let len = if rem < PAR_CHUNK_BYTES {
                rem
            } else {
                PAR_CHUNK_BYTES
            };
            if stream {
                unsafe stream_copy_chunk(ctx.dst + off, ctx.src + off, len);
            } else {
                unsafe {
                    let _ = cstring::memcpy(ctx.dst + off, ctx.src + off, len);
                }
            }
        },
    );
}

/// Fill `dst` with `val` in parallel across page-aligned 64 KiB chunks for NUMA first-touch placement.
/// Uses non-temporal streaming stores when `dst.len() >= 512 KiB` to avoid cache pollution.
pub fn fill_parallel(dst: []mut u8, val: u8) {
    let total = dst.len();
    if total == 0 {
        return;
    }
    if total < PAR_CHUNK_BYTES * 2 {
        unsafe {
            let _ = cstring::memset(dst.ptr, val, total);
        }
        return;
    }
    let stream = NT_STREAM_AUTO && total >= NT_STREAM_THRESHOLD;
    let nchunks = (total + PAR_CHUNK_BYTES - 1) / PAR_CHUNK_BYTES;
    let ctx = RawFillCtx { dst: dst.ptr, total: total, val: val };
    pdata::range(
        0..nchunks,
        |ci| {
            let off = ci * PAR_CHUNK_BYTES;
            let rem = ctx.total - off;
            let len = if rem < PAR_CHUNK_BYTES {
                rem
            } else {
                PAR_CHUNK_BYTES
            };
            if stream {
                unsafe stream_fill_chunk(ctx.dst + off, ctx.val, len);
            } else {
                unsafe {
                    let _ = cstring::memset(ctx.dst + off, ctx.val, len);
                }
            }
        },
    );
}
