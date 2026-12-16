// NUMA-aware topology queries, node-local allocation, thread pinning, and parallel first-touch memory ops.

import string as cstring;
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

/// NUMA page placement policy (`Default`, `Preferred(node)`, `Bind(node)`, `Interleave(node_mask)`).
pub type MemPolicy = pnuma::MemPolicy;

/// Number of online NUMA nodes (always at least 1; 1 on UMA platforms).
pub fn node_count() usize {
    return pnuma::node_count();
}

/// NUMA node backing the page containing `ptr`, or `-1` if unknown or `ptr == null`.
pub fn node_of(ptr: *const void) i32 {
    return pnuma::node_of(ptr);
}

/// Logical CPU index currently running the calling thread (advisory).
pub fn current_cpu() i32 {
    return pnuma::current_cpu();
}

/// NUMA node currently running the calling thread (`0` on UMA platforms).
pub fn current_node() usize {
    return pnuma::current_node();
}

/// Pin the calling OS thread to the CPUs of NUMA `node`.
/// Returns `false` if `SC_NUMA_NO_AFFINITY=1`, `node >= node_count()`, or the OS refuses affinity.
pub fn pin_thread_to_node(node: usize) bool {
    return pnuma::pin_thread_to_node(node);
}

/// Pin the calling OS thread to a single logical `cpu`.
/// Returns `false` if `SC_NUMA_NO_AFFINITY=1`, `cpu` is out of range, or the OS lacks hard pinning.
pub fn pin_thread_to_cpu(cpu: usize) bool {
    return pnuma::pin_thread_to_cpu(cpu);
}

/// Pin the calling OS thread to the logical CPUs selected by `mask` (bit `c % 64` of `mask[c / 64]`).
pub fn pin_thread_to_cpus(mask: []u64) bool {
    return pnuma::pin_thread_to_cpus(mask);
}

/// Apply NUMA placement `policy` to the mapped range `[ptr, ptr + len)` (`mbind` on Linux).
pub unsafe fn set_memory_policy(ptr: *mut void, len: usize, policy: MemPolicy) bool {
    return unsafe pnuma::set_memory_policy(ptr, len, policy);
}

/// Allocate `bytes` aligned to `align` using NUMA placement `policy` (free with `free_with_policy`).
pub unsafe fn alloc_with_policy(policy: MemPolicy, bytes: usize, align: usize) *mut u8 {
    return unsafe pnuma::alloc_with_policy(policy, bytes, align);
}

/// Release memory previously returned by `alloc_with_policy` with the exact same `(bytes, align)`.
pub unsafe fn free_with_policy(ptr: *mut u8, bytes: usize, align: usize) {
    unsafe pnuma::free_with_policy(ptr, bytes, align);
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

/// Owning contiguous buffer of `T` allocated with a NUMA placement policy.
@no_const
pub struct NumaBuffer<T> {
    ptr: *mut T,
    len: usize,
    node_id: usize,
    mem_policy: MemPolicy,
}

unsafe extend<T: Send> NumaBuffer<T> as Send {}
unsafe extend<T: Sync> NumaBuffer<T> as Sync {}

extend<T> NumaBuffer<T> as Free {
    pub fn free(self: &mut NumaBuffer<T>) {
        if self.ptr != null && self.len != 0 {
            let bytes = self.len * sizeof(T);
            unsafe free_with_policy(self.ptr as *mut u8, bytes, alignof(T));
            self.ptr = null;
            self.len = 0;
        }
    }
}

extend<T: Copy> NumaBuffer<T> {
    /// Allocate `len` elements with placement `policy` and fill each slot with `val`.
    pub fn new_with_policy(policy: MemPolicy, len: usize, val: T) NumaBuffer<T> {
        let node = switch policy {
            Bind(n) => n,
            Preferred(n) => n,
            _ => 0usize,
        };
        if len == 0 || sizeof(T) == 0 {
            return NumaBuffer::<T> { ptr: null, len: len, node_id: node, mem_policy: policy };
        }
        let bytes = len * sizeof(T);
        let raw = unsafe alloc_with_policy(policy, bytes, alignof(T));
        assert(raw != null, "NumaBuffer::new_with_policy: allocation failed");
        let ptr = raw as *mut T;
        for i in 0..len {
            unsafe {
                *(ptr + i) = val;
            }
        }
        return NumaBuffer::<T> { ptr: ptr, len: len, node_id: node, mem_policy: policy };
    }

    /// Allocate `len` elements bound to NUMA `node` and fill each slot with `val`.
    pub fn new_filled(node: usize, len: usize, val: T) NumaBuffer<T> {
        return NumaBuffer::<T>::new_with_policy(MemPolicy::Bind(node), len, val);
    }
}

extend<T: Copy + Default> NumaBuffer<T> {
    /// Allocate `len` elements with placement `policy`, initialized with `T::default()`.
    pub fn new_zeroed_with_policy(policy: MemPolicy, len: usize) NumaBuffer<T> {
        return NumaBuffer::<T>::new_with_policy(policy, len, T::default());
    }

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

    pub fn policy(self: &Self) MemPolicy {
        return self.mem_policy;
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

/// Read-only per-NUMA-node replicated table: keeps one node-bound `NumaBuffer<T>` replica per online
/// NUMA node so threads read locally without cross-socket interconnect traffic.
@no_const
pub struct Replicated<T> {
    replicas: Vector<NumaBuffer<T>>,
    len: usize,
}

unsafe extend<T: Send> Replicated<T> as Send {}
unsafe extend<T: Sync> Replicated<T> as Sync {}

extend<T: Copy> Replicated<T> {
    /// Replicate `src` onto every online NUMA node (`0..node_count()`).
    pub fn from_slice(src: []T) Replicated<T> {
        let nc = node_count();
        let n = src.len();
        let mut reps = Vector::<NumaBuffer<T>>::with_capacity(nc);
        for nd in 0..nc {
            if n == 0 || sizeof(T) == 0 {
                reps.push(NumaBuffer::<T> { ptr: null, len: n, node_id: nd, mem_policy: MemPolicy::Bind(nd) });
            } else {
                let bytes = n * sizeof(T);
                let raw = unsafe alloc_with_policy(MemPolicy::Bind(nd), bytes, alignof(T));
                assert(raw != null, "Replicated::from_slice: allocation failed");
                unsafe {
                    let _ = cstring::memcpy(raw, src.ptr, bytes);
                }
                reps.push(NumaBuffer::<T> { ptr: raw as *mut T, len: n, node_id: nd, mem_policy: MemPolicy::Bind(nd) });
            }
        }
        return Replicated::<T> { replicas: reps, len: n };
    }
}

extend<T> Replicated<T> {
    /// Number of node-local replicas (equals `node_count()` at construction).
    pub fn node_count(self: &Self) usize {
        return self.replicas.len();
    }

    /// Number of elements in each replica.
    pub fn len(self: &Self) usize {
        return self.len;
    }

    /// Whether each replica has zero elements.
    pub fn is_empty(self: &Self) bool {
        return self.len == 0;
    }

    /// Read-only view of the replica bound to NUMA `node` (falls back to node 0 if `node >= node_count()`).
    pub fn for_node(self: &Self, node: usize) []T {
        let idx = if node < self.replicas.len() {
            node
        } else {
            0usize
        };
        return self.replicas[idx].as_slice();
    }

    /// Read-only view of the replica local to the calling thread's current NUMA node.
    pub fn local(self: &Self) []T {
        return self.for_node(current_node());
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
/// Uses non-temporal streaming stores when `src.len() >= 512 KiB` on discrete-memory targets.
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
                unsafe vol::copy_non_temporal(ctx.dst + off, ctx.src + off, len);
            } else {
                unsafe {
                    let _ = cstring::memcpy(ctx.dst + off, ctx.src + off, len);
                }
            }
        },
    );
}

/// Fill `dst` with `val` in parallel across page-aligned 64 KiB chunks for NUMA first-touch placement.
/// Uses non-temporal streaming stores when `dst.len() >= 512 KiB` on discrete-memory targets.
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
                unsafe vol::fill_non_temporal(ctx.dst + off, ctx.val, len);
            } else {
                unsafe {
                    let _ = cstring::memset(ctx.dst + off, ctx.val, len);
                }
            }
        },
    );
}

/// Stream `src` into `dst` using non-temporal stores across parallel 64 KiB chunks when large,
/// bypassing cache allocation for outputs exceeding LLC. Panics if `dst.len() != src.len()`.
pub fn copy_non_temporal(dst: []mut u8, src: []u8) {
    assert(dst.len() == src.len(), "numa::copy_non_temporal: length mismatch");
    let total = src.len();
    if total == 0 {
        return;
    }
    if total < PAR_CHUNK_BYTES * 2 {
        unsafe vol::copy_non_temporal(dst.ptr, src.ptr, total);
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
            unsafe vol::copy_non_temporal(ctx.dst + off, ctx.src + off, len);
        },
    );
}

/// Stream `val` into `dst` using non-temporal stores across parallel 64 KiB chunks when large,
/// bypassing cache allocation for outputs exceeding LLC.
pub fn fill_non_temporal(dst: []mut u8, val: u8) {
    let total = dst.len();
    if total == 0 {
        return;
    }
    if total < PAR_CHUNK_BYTES * 2 {
        unsafe vol::fill_non_temporal(dst.ptr, val, total);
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
            unsafe vol::fill_non_temporal(ctx.dst + off, ctx.val, len);
        },
    );
}
