// Raw pointer memory primitives: unaligned reads/writes, bulk copies, swaps, byte fills, element
// pointer distance, explicit mutability conversions, and checked `bit_cast`.
// Memory-accessing operations are `unsafe` and move raw bits without invoking destructors; callers
// must uphold non-null, alignment (for aligned forms), bounds, and data-race preconditions.
extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memset(dst: *mut void, value: i32, n: usize) *mut void;
}

// Same-size type-punning overlay used by `bit_cast` after a compile-time `sizeof(T) == sizeof(U)` check.
union BitCast<T: Copy, U: Copy> {
    pub from: T,
    pub to: U,
}

/// Read a `T` from potentially unaligned byte address `p` as a bitwise copy.
///
/// Safety: `p` must address `sizeof(T)` readable bytes containing a valid representation of `T`.
/// Ownership: takes ownership of the moved bits; caller must avoid double-freeing the source.
pub unsafe const fn read_unaligned<T>(p: *const u8) T
    panics if false
{
    let mut v = Uninit::<T> { none: 0 };
    memcpy((&mut v) as *mut Uninit<T>, p, sizeof(T));
    return v.value;
}

/// Write `v` to potentially unaligned byte address `p` without dropping any prior value at `p`.
///
/// Safety: `p` must address `sizeof(T)` writable bytes.
/// Ownership: consumes `v` without running its destructor.
pub unsafe const fn write_unaligned<T>(p: *mut u8, v: T)
    panics if false
{
    memcpy(p, (&v) as *const T, sizeof(T));
    forget(v);
}

/// Copy `n` elements of `T` from `src` to `dst`; source and destination regions may overlap.
///
/// Safety: `src` must be valid for `n` reads, `dst` valid for `n` writes, and both aligned for `T`.
/// Panics: `n * sizeof(T)` overflows `usize`.
/// Complexity: O(n).
pub unsafe const fn copy<T>(src: *const T, dst: *mut T, n: usize)
    panics if n as int * sizeof(T) as int > usize::MAX as int
{
    memmove(dst, src, n * sizeof(T));
}

/// Copy `n` elements of `T` from `src` to `dst` across non-overlapping regions.
///
/// Safety: same preconditions as [`copy`], plus the regions must not overlap.
/// Panics: `n * sizeof(T)` overflows `usize`.
/// Complexity: O(n).
pub unsafe const fn copy_nonoverlapping<T>(src: *const T, dst: *mut T, n: usize)
    panics if n as int * sizeof(T) as int > usize::MAX as int
{
    memcpy(dst, src, n * sizeof(T));
}

/// Swap the values of `T` at `a` and `b`; the two regions may overlap.
///
/// Safety: `a` and `b` must be valid for reads and writes of `T` and properly aligned.
pub unsafe const fn swap<T>(a: *mut T, b: *mut T)
    panics if false
{
    let t = unsafe *a;
    memmove(a, b, sizeof(T));
    *b = t;
}

/// Swap `n` contiguous elements of `T` between non-overlapping regions `a` and `b`.
///
/// Safety: both regions must be valid for `n` aligned reads and writes and must not overlap.
/// Complexity: O(n).
pub unsafe const fn swap_nonoverlapping<T>(a: *mut T, b: *mut T, n: usize)
    panics if false
{
    for i in 0..n {
        unsafe {
            let t = a[i];
            a[i] = b[i];
            b[i] = t;
        }
    }
}

/// Fill `n * sizeof(T)` bytes starting at `dst` with `byte` without dropping overwritten values.
///
/// Safety: `dst` must be valid and aligned for `n` writes of `T`; caller must ensure valid `T` bits before reading.
/// Panics: `n * sizeof(T)` overflows `usize`.
/// Complexity: O(n).
pub unsafe const fn write_bytes<T>(dst: *mut T, byte: u8, n: usize)
    panics if n as int * sizeof(T) as int > usize::MAX as int
{
    let value: i32 = byte;
    memset(dst, value, n * sizeof(T));
}

/// Return the signed element distance `a - b` between two pointers into the same allocation.
///
/// Safety: `a` and `b` must point into (or one past) the same object, and their byte delta must be a multiple of `sizeof(T)`.
/// Panics: `sizeof(T) == 0`.
pub unsafe const fn offset_from<T>(a: *const T, b: *const T) isize
    panics if sizeof(T) == 0
{
    return a - b;
}

/// Convert a `*const T` pointer to `*mut T` without changing its address.
///
/// Note: writing through the result while an immutable borrow is live is undefined behavior unless
/// the target lies inside an `UnsafeCell`.
pub const fn cast_mut<T>(p: *const T) *mut T
    panics if false
{
    return bit_cast::<*mut T, *const T>(p);
}

/// Reconstruct a `*mut T` pointer from integer address `a`.
///
/// Note: writing through the result while an immutable borrow is live is undefined behavior unless
/// the target lies inside an `UnsafeCell`.
pub const fn from_addr_mut<T>(a: usize) *mut T
    panics if false
{
    return bit_cast::<*mut T, usize>(a);
}

/// Convert a `*mut T` pointer to `*const T`.
pub const fn cast_const<T>(p: *mut T) *const T
    ensures |r| r == p as *const T
{
    return p;
}

/// Reinterpret the bits of `v` as type `U` at compile time or run time.
///
/// Fails compilation unless `sizeof(U) == sizeof(T)` and `U` accepts every bit pattern (scalars,
/// pointers, SIMD vectors, or 1D arrays thereof). Padding bytes in `T` yield unspecified bits.
pub const fn bit_cast<U: Copy, T: Copy>(v: T) U
    panics if false
{
    static_assert(sizeof(U) == sizeof(T), "bit_cast: the two types differ in size");
    static_assert(every_pattern_valid(type_info::<U>()), "bit_cast: the target type does not accept every bit pattern");
    let c = BitCast::<T, U> { from: v };
    return unsafe c.to;
}

const fn every_pattern_valid(info: TypeInfo) bool
    panics if false
{
    let tag = if info.kind == TypeTag::Array {
        info.elem
    } else {
        info.kind
    };
    return tag == TypeTag::Int || tag == TypeTag::Uint || tag == TypeTag::Float || tag == TypeTag::Complex || tag == TypeTag::Pointer || tag == TypeTag::Simd;
}
