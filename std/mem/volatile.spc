// Volatile memory access, software prefetching, non-temporal streaming operations, and zeroization.
// Each volatile access reaches memory exactly once and in program order relative to every other
// volatile access; at compile time it is an ordinary load or store.

import std::mem::ptr as mptr;

@intrinsic("mem.volatile_load")
unsafe const fn volatile_load<T>(p: *const T) T;

@intrinsic("mem.volatile_store")
unsafe const fn volatile_store<T>(p: *mut T, v: T);

@intrinsic("mem.prefetch_read")
unsafe const fn intrin_prefetch_read<T>(p: *const T, locality: i32);

@intrinsic("mem.prefetch_write")
unsafe const fn intrin_prefetch_write<T>(p: *mut T, locality: i32);

@intrinsic("mem.nontemporal_load")
unsafe const fn intrin_nt_load<T>(p: *const T) T;

@intrinsic("mem.nontemporal_store")
unsafe const fn intrin_nt_store<T>(p: *mut T, v: T);

@intrinsic("mem.sfence")
unsafe const fn intrin_sfence();

/// Temporal locality hint for `prefetch_read` and `prefetch_write`.
@derive(Copy, Eq)
pub enum Locality {
    /// Non-temporal access: minimize cache pollution (`prefetchnta` / `prfm *l1strm`).
    Nta = 0,
    /// Low temporal locality: fetch into L3 / LLC (`prefetcht2` / `prfm *l3keep`).
    T2 = 1,
    /// Moderate temporal locality: fetch into L2 (`prefetcht1` / `prfm *l2keep`).
    T1 = 2,
    /// High temporal locality: fetch into all cache levels including L1 (`prefetcht0`/`prefetchw` / `prfm *l1keep`).
    T0 = 3,
}

/// Hint to the processor to prefetch the cache line holding `p` for reading with the given `locality`.
/// Pure performance hint: never faults even if `p` is unmapped.
@always_inline
pub const fn prefetch_read<T>(p: *const T, locality: Locality)
    panics if false
{
    switch locality {
        Locality::T0 => unsafe intrin_prefetch_read(p, 3),
        Locality::T1 => unsafe intrin_prefetch_read(p, 2),
        Locality::T2 => unsafe intrin_prefetch_read(p, 1),
        Locality::Nta => unsafe intrin_prefetch_read(p, 0),
    }
}

/// Hint to the processor to prefetch the cache line holding `p` for writing with the given `locality`.
/// Pure performance hint: never faults even if `p` is unmapped.
@always_inline
pub const fn prefetch_write<T>(p: *mut T, locality: Locality)
    panics if false
{
    switch locality {
        Locality::T0 => unsafe intrin_prefetch_write(p, 3),
        Locality::T1 => unsafe intrin_prefetch_write(p, 2),
        Locality::T2 => unsafe intrin_prefetch_write(p, 1),
        Locality::Nta => unsafe intrin_prefetch_write(p, 0),
    }
}

/// Read `*p` with a non-temporal (streaming) cache hint (`movntdqa`/`ldnp` where supported).
/// Safety: `p` is non-null, aligned for `T`, and points to an initialized `T`.
pub unsafe const fn read_nontemporal<T: Copy>(p: *const T) T
    panics if false
{
    return unsafe intrin_nt_load(p);
}

/// Store `v` at `*p` with a non-temporal (streaming) cache hint (`movnti`/`movntdq`/`stnp` where supported).
/// Call `sfence()` before publishing written memory to other threads on x86-64.
/// Safety: `p` is non-null, aligned for `T`, and valid for writes of a `T`.
pub unsafe const fn write_nontemporal<T: Copy>(p: *mut T, v: T)
    panics if false
{
    unsafe intrin_nt_store(p, v);
}

/// Order prior non-temporal stores before subsequent stores (`sfence` on x86-64, `dmb ishst` on arm64).
pub const fn sfence()
    panics if false
{
    unsafe intrin_sfence();
}

/// Stream `len` bytes from `src` to `dst` using 64-byte unrolled paired non-temporal stores
/// (`stnp` on arm64, `movnti` on x86-64) followed by `sfence()`, avoiding cache pollution for outputs
/// larger than LLC.
/// Safety: `dst` and `src` are valid for `len` bytes and do not overlap.
pub unsafe const fn copy_non_temporal(dst: *mut u8, src: *const u8, len: usize) {
    if len == 0 {
        return;
    }
    let mut i: usize = 0;
    let mis = dst as usize & 15;
    if mis != 0 {
        let head = 16 - mis;
        let n = if head < len {
            head
        } else {
            len
        };
        while i < n {
            unsafe {
                *(dst + i) = *(src + i);
            }
            i += 1;
        }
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
        unsafe write_nontemporal(dp, s0);
        unsafe write_nontemporal(dp + 1, s1);
        unsafe write_nontemporal(dp + 2, s2);
        unsafe write_nontemporal(dp + 3, s3);
        unsafe write_nontemporal(dp + 4, s4);
        unsafe write_nontemporal(dp + 5, s5);
        unsafe write_nontemporal(dp + 6, s6);
        unsafe write_nontemporal(dp + 7, s7);
        i += 64;
    }
    while len - i >= 16 {
        let a = unsafe mptr::read_unaligned::<u64>(src + i);
        let b = unsafe mptr::read_unaligned::<u64>(src + i + 8);
        let dp = (dst + i) as *mut u64;
        unsafe write_nontemporal(dp, a);
        unsafe write_nontemporal(dp + 1, b);
        i += 16;
    }
    while i < len {
        unsafe {
            *(dst + i) = *(src + i);
        }
        i += 1;
    }
    sfence();
}

/// Stream `len` bytes of `val` into `dst` using 64-byte unrolled paired non-temporal stores
/// (`stnp` on arm64, `movnti` on x86-64) followed by `sfence()`, avoiding cache pollution for outputs
/// larger than LLC.
/// Safety: `dst` is valid for writes of `len` bytes.
pub unsafe const fn fill_non_temporal(dst: *mut u8, val: u8, len: usize) {
    if len == 0 {
        return;
    }
    let mut i: usize = 0;
    let mis = dst as usize & 15;
    if mis != 0 {
        let head = 16 - mis;
        let n = if head < len {
            head
        } else {
            len
        };
        while i < n {
            unsafe {
                *(dst + i) = val;
            }
            i += 1;
        }
    }
    let word = val as u64 * 0x0101010101010101u64;
    while len - i >= 64 {
        let dp = (dst + i) as *mut u64;
        unsafe write_nontemporal(dp, word);
        unsafe write_nontemporal(dp + 1, word);
        unsafe write_nontemporal(dp + 2, word);
        unsafe write_nontemporal(dp + 3, word);
        unsafe write_nontemporal(dp + 4, word);
        unsafe write_nontemporal(dp + 5, word);
        unsafe write_nontemporal(dp + 6, word);
        unsafe write_nontemporal(dp + 7, word);
        i += 64;
    }
    while len - i >= 16 {
        let dp = (dst + i) as *mut u64;
        unsafe write_nontemporal(dp, word);
        unsafe write_nontemporal(dp + 1, word);
        i += 16;
    }
    while i < len {
        unsafe {
            *(dst + i) = val;
        }
        i += 1;
    }
    sfence();
}

/// Non-temporal streaming copy of `src` into `dst`. Panics if `dst.len() != src.len()`.
pub fn copy_non_temporal_slice(dst: []mut u8, src: []u8) {
    assert(dst.len() == src.len(), "copy_non_temporal_slice: length mismatch");
    unsafe copy_non_temporal(dst.ptr, src.ptr, src.len());
}

/// Non-temporal streaming fill of `dst` with `val`.
pub const fn fill_non_temporal_slice(dst: []mut u8, val: u8) {
    unsafe fill_non_temporal(dst.ptr, val, dst.len());
}

/// The value at `p`, read with one volatile access: no compiler pass removes the read, merges it with
/// another access, or moves it across another volatile access.
/// Safety: `p` is non-null, aligned for `T`, and points to an initialized `T`.
pub unsafe const fn read_volatile<T: Copy>(p: *const T) T
    panics if false
{
    return unsafe volatile_load(p);
}

/// Store `v` at `p` with one volatile access, with the guarantees of `read_volatile`.
/// Safety: `p` is non-null, aligned for `T`, and valid for writes of a `T`.
pub unsafe const fn write_volatile<T: Copy>(p: *mut T, v: T)
    panics if false
{
    unsafe volatile_store(p, v);
}

/// Overwrite every byte of `buf` with zero, also when nothing reads `buf` afterwards (a key or a
/// password that goes out of scope): the stores are volatile and a compiler memory fence follows them.
/// Covers the bytes of `buf` only: a copy made earlier (a move of the value, a register spilled to the
/// stack) keeps its contents.
pub fn zeroize(buf: []mut u8)
    panics if false
{
    unsafe zeroize_raw(buf.ptr, buf.len);
}

/// `zeroize` over the `n` bytes at `p`: volatile byte stores up to the first word boundary, volatile
/// word stores, then byte stores for the tail, and a compiler memory fence.
/// Safety: `p` is valid for writes of `n` bytes; any pointer when `n` is 0.
pub unsafe fn zeroize_raw(p: *mut u8, n: usize)
    panics if false
{
    let w = sizeof(usize);
    let mut i: usize = 0;
    unsafe {
        while i < n && (p + i) as usize % w != 0
            invariant i <= n
            decreases n - i
        {
            volatile_store(p + i, 0u8);
            i += 1;
        }
        while n - i >= w
            invariant i <= n
            decreases n - i
        {
            volatile_store((p + i) as *mut usize, 0usize);
            i += w;
        }
        while i < n
            invariant i <= n
            decreases n - i
        {
            volatile_store(p + i, 0u8);
            i += 1;
        }
        sc_sys_barrier();
    }
}

// A compiler memory barrier (`lir::ir::SYS_BARRIER`).
extern "C" {
    @trusted
    fn sc_sys_barrier()
        panics if false;
}
