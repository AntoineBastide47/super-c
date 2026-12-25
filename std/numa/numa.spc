// NUMA topology queries, node-local memory placement, thread affinity, and parallel first-touch ops.
// Exposes owned [`NumaBuffer`] and per-node [`Replicated`] tables alongside low-level policy
// allocators and non-temporal streaming copy/fill routines. Falls back cleanly to single-node
// behavior on UMA targets.
import string as cstring;
import std::mem::volatile as vol;
import std::parallel::data as pdata;
import std::platform::numa as pnuma;

// 64 KiB chunks keep workers on disjoint OS pages (4 KiB / 16 KiB) for NUMA first-touch locality.
const PAR_CHUNK_BYTES: usize = 65536;
// Above 512 KiB on discrete-memory targets, non-temporal stores avoid RFO cache-line reads;
// disabled by default on Apple Silicon unified memory where stp + dc zva is faster than stnp.
const NT_STREAM_THRESHOLD: usize = 524288;
@platform(macos | ios)
const NT_STREAM_AUTO: bool = false;
@platform(linux | android | windows | wasm)
const NT_STREAM_AUTO: bool = true;

/// NUMA page placement policy (`Default`, `Preferred(node)`, `Bind(node)`, `Interleave(mask)`).
pub type MemPolicy = pnuma::MemPolicy;

/// Return the number of online NUMA nodes (always `>= 1`; `1` on UMA platforms).
pub fn node_count() usize {
    return pnuma::node_count();
}

/// Return the NUMA node backing the page containing `ptr`, or `-1` if unknown or `ptr == null`.
pub fn node_of(ptr: *const void) i32 {
    return pnuma::node_of(ptr);
}

/// Return the advisory logical CPU index currently running the calling thread.
pub fn current_cpu() i32 {
    return pnuma::current_cpu();
}

/// Return the NUMA node currently executing the calling thread (`0` on UMA platforms).
pub fn current_node() usize {
    return pnuma::current_node();
}

/// Pin the calling OS thread to the CPUs of NUMA `node`.
///
/// Errors: returns `false` if `SC_NUMA_NO_AFFINITY=1`, `node >= node_count()`, or the OS refuses affinity.
pub fn pin_thread_to_node(node: usize) bool {
    return pnuma::pin_thread_to_node(node);
}

/// Pin the calling OS thread to logical CPU `cpu`.
///
/// Errors: returns `false` if `SC_NUMA_NO_AFFINITY=1`, `cpu` is out of range, or the OS lacks hard pinning.
pub fn pin_thread_to_cpu(cpu: usize) bool {
    return pnuma::pin_thread_to_cpu(cpu);
}

/// Pin the calling OS thread to the CPUs selected by `mask` (bit `c % 64` of `mask[c / 64]`).
pub fn pin_thread_to_cpus(mask: []u64) bool {
    return pnuma::pin_thread_to_cpus(mask);
}

/// Apply NUMA placement `policy` to mapped memory `[ptr, ptr + len)` (`mbind` on Linux).
///
/// Safety: `[ptr, ptr + len)` must refer to a valid mapped address range.
pub unsafe fn set_memory_policy(ptr: *mut void, len: usize, policy: MemPolicy) bool {
    return pnuma::set_memory_policy(ptr, len, policy);
}

/// Allocate `bytes` aligned to `align` under NUMA placement `policy`.
///
/// Safety: `align` must be a non-zero power of two; free the returned non-null pointer with
/// [`free_with_policy`] using the exact same `(bytes, align)`.
pub unsafe fn alloc_with_policy(policy: MemPolicy, bytes: usize, align: usize) *mut u8 {
    return pnuma::alloc_with_policy(policy, bytes, align);
}

/// Release memory previously returned by [`alloc_with_policy`].
///
/// Safety: `ptr` must have been returned by [`alloc_with_policy`] with the exact same `(bytes, align)`
/// and must not be freed again or accessed afterward.
pub unsafe fn free_with_policy(ptr: *mut u8, bytes: usize, align: usize) {
    pnuma::free_with_policy(ptr, bytes, align);
}

/// Allocate `bytes` aligned to `align` bound to NUMA `node`.
///
/// Safety: `align` must be a non-zero power of two; free the returned non-null pointer with
/// [`free_on_node`] using the exact same `(bytes, align)`.
pub unsafe fn alloc_on_node(node: usize, bytes: usize, align: usize) *mut u8 {
    return pnuma::alloc_on_node(node, bytes, align);
}

/// Release memory previously returned by [`alloc_on_node`].
///
/// Safety: `ptr` must have been returned by [`alloc_on_node`] with the exact same `(bytes, align)`
/// and must not be freed again or accessed afterward.
pub unsafe fn free_on_node(ptr: *mut u8, bytes: usize, align: usize) {
    pnuma::free_on_node(ptr, bytes, align);
}

/// Parse a Linux sysfs node or CPU range string (such as `"0-3,8-11"`) into `bits`, returning `max_id + 1`.
pub const fn parse_sysfs_list(text: str, bits: []mut u64) usize {
    return pnuma::parse_sysfs_list(text, bits);
}

/// Owning contiguous buffer of `T` allocated under a [`MemPolicy`] and released on drop.
@no_const
pub struct NumaBuffer<T> {
    ptr: *mut T,
    len: usize,
    node_id: usize,
    mem_policy: MemPolicy,
}

// Safety: `NumaBuffer<T>` exclusively owns its backing allocation of `T`.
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
    /// Allocate `len` elements under `policy` and initialize every slot to `val`.
    ///
    /// Panics: allocation fails.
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

    /// Allocate `len` elements bound to NUMA `node` and initialize every slot to `val`.
    ///
    /// Panics: allocation fails.
    pub fn new_filled(node: usize, len: usize, val: T) NumaBuffer<T> {
        return NumaBuffer::<T>::new_with_policy(MemPolicy::Bind(node), len, val);
    }
}

extend<T: Copy + Default> NumaBuffer<T> {
    /// Allocate `len` elements under `policy`, initialized with `T::default()`.
    ///
    /// Panics: allocation fails.
    pub fn new_zeroed_with_policy(policy: MemPolicy, len: usize) NumaBuffer<T> {
        return NumaBuffer::<T>::new_with_policy(policy, len, T::default());
    }

    /// Allocate `len` elements bound to NUMA `node`, initialized with `T::default()`.
    ///
    /// Panics: allocation fails.
    pub fn new_zeroed(node: usize, len: usize) NumaBuffer<T> {
        return NumaBuffer::<T>::new_filled(node, len, T::default());
    }
}

extend<T> NumaBuffer<T> {
    /// Return the number of elements in the buffer.
    pub fn len(self: &Self) usize {
        return self.len;
    }

    /// Return `true` when the buffer holds zero elements.
    pub fn is_empty(self: &Self) bool {
        return self.len == 0;
    }

    /// Return the primary NUMA node associated with this buffer's policy (`0` for non-node policies).
    pub fn node(self: &Self) usize {
        return self.node_id;
    }

    /// Return the [`MemPolicy`] used to allocate this buffer.
    pub fn policy(self: &Self) MemPolicy {
        return self.mem_policy;
    }

    /// Return a raw immutable pointer to the first element (may be `null` when empty or ZST).
    pub fn as_ptr(self: &Self) *const T {
        return self.ptr;
    }

    /// Return a raw mutable pointer to the first element (may be `null` when empty or ZST).
    pub fn as_mut_ptr(self: &mut Self) *mut T {
        return self.ptr;
    }

    /// Borrow the buffer elements as an immutable slice.
    pub fn as_slice(self: &Self) []T {
        return unsafe Slice::<T> { ptr: self.ptr, len: self.len };
    }

    /// Borrow the buffer elements as a mutable slice.
    pub fn as_mut_slice(self: &mut Self) []mut T {
        return unsafe SliceMut::<T> { ptr: self.ptr, len: self.len };
    }
}

/// Read-only per-NUMA-node replicated table holding one node-bound [`NumaBuffer`] per online node.
///
/// Note: allows threads on every socket to read locally without cross-socket interconnect traffic.
@no_const
pub struct Replicated<T> {
    replicas: Vector<NumaBuffer<T>>,
    len: usize,
}

// Safety: owns disjoint per-node `NumaBuffer<T>` replicas and exposes read-only views only.
unsafe extend<T: Send> Replicated<T> as Send {}
unsafe extend<T: Sync> Replicated<T> as Sync {}

extend<T: Copy> Replicated<T> {
    /// Copy `src` onto every online NUMA node (`0..node_count()`).
    ///
    /// Panics: any replica allocation fails.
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
    /// Return the number of node-local replicas (equal to [`node_count`] at construction).
    pub fn node_count(self: &Self) usize {
        return self.replicas.len();
    }

    /// Return the element count of each replica.
    pub fn len(self: &Self) usize {
        return self.len;
    }

    /// Return `true` when each replica has zero elements.
    pub fn is_empty(self: &Self) bool {
        return self.len == 0;
    }

    /// Return the read-only slice for NUMA `node`, falling back to node `0` if out of range.
    pub fn for_node(self: &Self, node: usize) []T {
        let idx = if node < self.replicas.len() {
            node
        } else {
            0usize
        };
        return self.replicas[idx].as_slice();
    }

    /// Return the read-only slice local to the calling thread's current NUMA node.
    pub fn local(self: &Self) []T {
        return self.for_node(current_node());
    }
}

// Send/Sync raw-pointer carrier for disjoint parallel chunk copies in `copy_parallel_impl`.
// Safety: workers touch non-overlapping `PAR_CHUNK_BYTES` ranges within `[0, total)` while buffers stay live.
@derive(Copy)
struct RawCopyCtx {
    dst: *mut u8,
    src: *const u8,
    total: usize,
}
unsafe extend RawCopyCtx as Send {}
unsafe extend RawCopyCtx as Sync {}

// Send/Sync raw-pointer carrier for disjoint parallel chunk fills in `fill_parallel_impl`.
// Safety: workers touch non-overlapping `PAR_CHUNK_BYTES` ranges within `[0, total)` while `dst` stays live.
@derive(Copy)
struct RawFillCtx {
    dst: *mut u8,
    total: usize,
    val: u8,
}
unsafe extend RawFillCtx as Send {}
unsafe extend RawFillCtx as Sync {}

fn copy_parallel_impl(dst: []mut u8, src: []u8, force_stream: bool) {
    let total = src.len();
    if total == 0 {
        return;
    }
    if total < PAR_CHUNK_BYTES * 2 {
        if force_stream {
            unsafe vol::copy_non_temporal(dst.ptr, src.ptr, total);
        } else {
            unsafe {
                let _ = cstring::memcpy(dst.ptr, src.ptr, total);
            }
        }
        return;
    }
    let stream = force_stream || NT_STREAM_AUTO && total >= NT_STREAM_THRESHOLD;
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

fn fill_parallel_impl(dst: []mut u8, val: u8, force_stream: bool) {
    let total = dst.len();
    if total == 0 {
        return;
    }
    if total < PAR_CHUNK_BYTES * 2 {
        if force_stream {
            unsafe vol::fill_non_temporal(dst.ptr, val, total);
        } else {
            unsafe {
                let _ = cstring::memset(dst.ptr, val, total);
            }
        }
        return;
    }
    let stream = force_stream || NT_STREAM_AUTO && total >= NT_STREAM_THRESHOLD;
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

/// Copy `src` into `dst` in parallel across 64 KiB chunks for NUMA first-touch locality.
///
/// Panics: `dst.len() != src.len()`.
/// Note: automatically switches to non-temporal stores at `>= 512 KiB` on discrete-memory targets.
pub fn copy_parallel(dst: []mut u8, src: []u8) {
    assert(dst.len() == src.len(), "numa::copy_parallel: length mismatch");
    copy_parallel_impl(dst, src, false);
}

/// Fill `dst` with `val` in parallel across 64 KiB chunks for NUMA first-touch placement.
///
/// Note: automatically switches to non-temporal stores at `>= 512 KiB` on discrete-memory targets.
pub fn fill_parallel(dst: []mut u8, val: u8) {
    fill_parallel_impl(dst, val, false);
}

/// Stream `src` into `dst` via non-temporal stores, parallelized in 64 KiB chunks when large.
///
/// Panics: `dst.len() != src.len()`.
pub fn copy_non_temporal(dst: []mut u8, src: []u8) {
    assert(dst.len() == src.len(), "numa::copy_non_temporal: length mismatch");
    copy_parallel_impl(dst, src, true);
}

/// Stream `val` into `dst` via non-temporal stores, parallelized in 64 KiB chunks when large.
pub fn fill_non_temporal(dst: []mut u8, val: u8) {
    fill_parallel_impl(dst, val, true);
}
