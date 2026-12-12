// NUMA-aware topology queries, node-local allocation, thread pinning, and parallel first-touch memory ops.

import string as cstring;
import std::parallel::data as pdata;
import std::platform::numa as pnuma;

// Chunk size for parallel copy/fill: 64 KiB ensures every worker touches distinct OS pages (4 KiB / 16 KiB)
// for NUMA first-touch locality without false sharing.
const PAR_CHUNK_BYTES: usize = 65536;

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

/// Copy `src` into `dst` in parallel across page-aligned 64 KiB chunks for NUMA first-touch bandwidth.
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
            unsafe {
                let _ = cstring::memcpy(ctx.dst + off, ctx.src + off, len);
            }
        },
    );
}

/// Fill `dst` with `val` in parallel across page-aligned 64 KiB chunks for NUMA first-touch placement.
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
            unsafe {
                let _ = cstring::memset(ctx.dst + off, ctx.val, len);
            }
        },
    );
}
