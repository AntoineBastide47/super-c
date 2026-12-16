// Volatile memory access and zeroization. Each volatile access reaches memory exactly once and in
// program order relative to every other volatile access, whatever the compiler knows about the
// location; at compile time it is an ordinary load or store.

@intrinsic("mem.volatile_load")
unsafe const fn volatile_load<T>(p: *const T) T;

@intrinsic("mem.volatile_store")
unsafe const fn volatile_store<T>(p: *mut T, v: T);

@intrinsic("mem.prefetch_read")
unsafe const fn intrin_prefetch_read<T>(p: *const T);

@intrinsic("mem.prefetch_write")
unsafe const fn intrin_prefetch_write<T>(p: *mut T);

@intrinsic("mem.nontemporal_load")
unsafe const fn intrin_nt_load<T>(p: *const T) T;

@intrinsic("mem.nontemporal_store")
unsafe const fn intrin_nt_store<T>(p: *mut T, v: T);

@intrinsic("mem.sfence")
unsafe const fn intrin_sfence();

/// Hint to the processor to prefetch the cache line holding `p` for reading into L1 (`prefetcht0`/`prfm pldl1keep`).
/// Pure performance hint: never faults even if `p` is unmapped.
pub const fn prefetch_read<T>(p: *const T)
    panics if false
{
    unsafe intrin_prefetch_read(p);
}

/// Hint to the processor to prefetch the cache line holding `p` for writing (`prefetchw`/`prfm pstl1keep`).
/// Pure performance hint: never faults even if `p` is unmapped.
pub const fn prefetch_write<T>(p: *mut T)
    panics if false
{
    unsafe intrin_prefetch_write(p);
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
