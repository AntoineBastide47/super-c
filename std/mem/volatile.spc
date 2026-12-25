// Volatile memory access, cache prefetching, non-temporal streaming loads/stores, and dead-store-safe
// memory zeroization.
// Volatile operations reach memory once in program order relative to other volatile operations;
// non-temporal stores require [`sfence`] before publishing written memory to other threads.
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

/// Temporal locality hint for [`prefetch_read`] and [`prefetch_write`].
@derive(Copy, Eq)
pub enum Locality {
    Nta = 0, /// non-temporal access minimizing cache pollution
    T2 = 1, /// low temporal locality (L3 / LLC)
    T1 = 2, /// moderate temporal locality (L2)
    T0 = 3, /// high temporal locality (all cache levels including L1)
}

/// Hint the processor to prefetch the cache line containing `p` for reading at `locality`.
///
/// Note: pure performance hint; never faults even for unmapped addresses.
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

/// Hint the processor to prefetch the cache line containing `p` for writing at `locality`.
///
/// Note: pure performance hint; never faults even for unmapped addresses.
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

/// Load `*p` with a non-temporal streaming cache hint.
///
/// Safety: `p` must be non-null, aligned for `T`, and point to an initialized `T`.
pub unsafe const fn read_nontemporal<T: Copy>(p: *const T) T
    panics if false
{
    return intrin_nt_load(p);
}

/// Store `v` to `*p` with a non-temporal streaming cache hint.
///
/// Safety: `p` must be non-null, aligned for `T`, and valid for writes of `T`.
/// Note: call [`sfence`] before publishing written bytes to other threads on x86-64.
pub unsafe const fn write_nontemporal<T: Copy>(p: *mut T, v: T)
    panics if false
{
    intrin_nt_store(p, v);
}

/// Order prior non-temporal stores before subsequent stores (`sfence` on x86-64, `dmb ishst` on arm64).
pub const fn sfence()
    panics if false
{
    unsafe intrin_sfence();
}

/// Stream `len` bytes from `src` to `dst` using unrolled non-temporal stores followed by [`sfence`].
///
/// Safety: `src` must be valid for `len` reads, `dst` valid for `len` writes, and the regions must not overlap.
/// Complexity: O(len).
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
            {
                *(dst + i) = *(src + i);
            }
            i += 1;
        }
    }
    while len - i >= 64 {
        let s0 = mptr::read_unaligned::<u64>(src + i);
        let s1 = mptr::read_unaligned::<u64>(src + i + 8);
        let s2 = mptr::read_unaligned::<u64>(src + i + 16);
        let s3 = mptr::read_unaligned::<u64>(src + i + 24);
        let s4 = mptr::read_unaligned::<u64>(src + i + 32);
        let s5 = mptr::read_unaligned::<u64>(src + i + 40);
        let s6 = mptr::read_unaligned::<u64>(src + i + 48);
        let s7 = mptr::read_unaligned::<u64>(src + i + 56);
        let dp = (dst + i) as *mut u64;
        write_nontemporal(dp, s0);
        write_nontemporal(dp + 1, s1);
        write_nontemporal(dp + 2, s2);
        write_nontemporal(dp + 3, s3);
        write_nontemporal(dp + 4, s4);
        write_nontemporal(dp + 5, s5);
        write_nontemporal(dp + 6, s6);
        write_nontemporal(dp + 7, s7);
        i += 64;
    }
    while len - i >= 16 {
        let a = mptr::read_unaligned::<u64>(src + i);
        let b = mptr::read_unaligned::<u64>(src + i + 8);
        let dp = (dst + i) as *mut u64;
        write_nontemporal(dp, a);
        write_nontemporal(dp + 1, b);
        i += 16;
    }
    while i < len {
        {
            *(dst + i) = *(src + i);
        }
        i += 1;
    }
    sfence();
}

/// Stream `len` bytes of `val` into `dst` using unrolled non-temporal stores followed by [`sfence`].
///
/// Safety: `dst` must be valid for `len` writes.
/// Complexity: O(len).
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
            {
                *(dst + i) = val;
            }
            i += 1;
        }
    }
    let word = val as u64 * 0x0101010101010101u64;
    while len - i >= 64 {
        let dp = (dst + i) as *mut u64;
        write_nontemporal(dp, word);
        write_nontemporal(dp + 1, word);
        write_nontemporal(dp + 2, word);
        write_nontemporal(dp + 3, word);
        write_nontemporal(dp + 4, word);
        write_nontemporal(dp + 5, word);
        write_nontemporal(dp + 6, word);
        write_nontemporal(dp + 7, word);
        i += 64;
    }
    while len - i >= 16 {
        let dp = (dst + i) as *mut u64;
        write_nontemporal(dp, word);
        write_nontemporal(dp + 1, word);
        i += 16;
    }
    while i < len {
        {
            *(dst + i) = val;
        }
        i += 1;
    }
    sfence();
}

/// Copy `src` into `dst` using non-temporal streaming stores followed by [`sfence`].
///
/// Panics: `dst.len() != src.len()`.
pub fn copy_non_temporal_slice(dst: []mut u8, src: []u8) {
    assert(dst.len() == src.len(), "copy_non_temporal_slice: length mismatch");
    unsafe copy_non_temporal(dst.ptr, src.ptr, src.len());
}

/// Fill `dst` with `val` using non-temporal streaming stores followed by [`sfence`].
pub const fn fill_non_temporal_slice(dst: []mut u8, val: u8) {
    unsafe fill_non_temporal(dst.ptr, val, dst.len());
}

/// Load `*p` with a single volatile memory access that the optimizer cannot elide, merge, or reorder
/// across other volatile accesses.
///
/// Safety: `p` must be non-null, aligned for `T`, and point to an initialized `T`.
pub unsafe const fn read_volatile<T: Copy>(p: *const T) T
    panics if false
{
    return volatile_load(p);
}

/// Store `v` at `*p` with a single volatile memory access.
///
/// Safety: `p` must be non-null, aligned for `T`, and valid for writes of `T`.
pub unsafe const fn write_volatile<T: Copy>(p: *mut T, v: T)
    panics if false
{
    volatile_store(p, v);
}

/// Overwrite every byte of `buf` with zero using volatile stores and a compiler memory barrier so
/// dead-store elimination cannot remove the wipe.
///
/// Note: only wipes `buf` in place; prior copies in registers or other stack slots are unaffected.
pub fn zeroize(buf: []mut u8)
    panics if false
{
    unsafe zeroize_raw(buf.ptr, buf.len);
}

/// Overwrite `n` bytes at `p` with zero using word-aligned volatile stores and a compiler memory barrier.
///
/// Safety: `p` must be valid for `n` writes (any pointer is allowed when `n == 0`).
pub unsafe fn zeroize_raw(p: *mut u8, n: usize)
    panics if false
{
    let w = sizeof(usize);
    let mut i: usize = 0;
    {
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

extern "C" {
    @trusted
    fn sc_sys_barrier()
        panics if false;
}
