// Structure-of-Arrays (SoA) and Array-of-Structures-of-Arrays (AoSoA) containers, built on
// compile-time struct reflection (`Reflect::fields_of::<T>()`):
//
// - `SoAArray<T, const N: usize>`: inline fixed-size SoA (`[f.type; N]` per field, zero allocation).
// - `SoASlice<'a, T>` / `SoASliceMut<'a, T>`: borrowed views over parallel columns + shared `len`.
// - `SoA<T, A = Global>`: growable heap SoA backed by a single 64-byte-column-aligned slab.
// - `AoSoATile<T, const W: usize>` / `AoSoA<T, const W: usize = 8, A = Global>`: cache-line-aligned
//   tiled AoSoA with power-of-two lane width `W` for straight-line SIMD vectorization.
//
// Complexity: `push` is amortized O(1) (capacity doubles); `pop`, `swap_remove`, `swap`, `get`,
// `set`, and slicing are O(1); `clear` and `truncate` are O(n) in live elements. `SoA` allocates
// one contiguous slab per growth (all columns aligned to at least 64 bytes); zero-sized fields
// occupy no bytes. `AoSoA` allocates one contiguous array of 64-byte-aligned tiles and drops only
// live lanes (`0..len`). Thread safety: no internal synchronization; every container is `Send` and
// `Sync` when its elements and allocator are. Import with `import std::collections::soa;`.

import std::mem::ptr;

const SOA_COL_ALIGN: usize = 64;
const SOA_ISIZE_MAX: usize = isize::MAX as usize;

/// Column pointers for mutable SoA storage; every column pointer is exclusively owned (`@owned`)
/// so the optimizer treats distinct columns as disjoint without runtime alias checks.
pub struct SoAPtrs<T> {
    inline for f in Reflect::fields_of::<T>() {
        @owned
        pub f.name: *mut f.type,
    }
}

/// Column pointers for read-only SoA views (`Copy`).
@derive(Copy)
pub struct SoAConstPtrs<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: *const f.type,
    }
}

/// Fixed-size inline Structure-of-Arrays storing `N` elements of `T` as parallel `[f.type; N]` arrays.
pub struct SoAArray<T, const N: usize> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: [f.type; N],
    }
}

/// Borrowed read-only view over parallel SoA columns of length `len`.
@derive(Copy)
pub struct SoASlice<'a, T> {
    cols: SoAConstPtrs<T>,
    len: usize,
}

/// Borrowed writable exclusive view over parallel SoA columns of length `len`.
pub struct SoASliceMut<'a, T> {
    cols: SoAPtrs<T>,
    len: usize,
}

// Single-slab allocator owner for `SoA`: isolates allocator ownership invariant from column pointers.
struct SoASlab<A: Allocator>
    invariant self.ptr == null && self.size == 0 || self.size as int <= isize::MAX as int && self.align != 0 && (self.align & self.align - 1) == 0 && A::owns(
        self.ptr,
        self.size,
        self.align,
    )
{
    ptr: *mut u8,
    size: usize,
    align: usize,
    alloc: A,
}

extend<A: Allocator> SoASlab<A> {
    const fn empty(alloc: A) SoASlab<A> {
        return SoASlab::<A> { ptr: null, size: 0, align: 0, alloc: alloc };
    }

    const fn alloc_raw(self: &mut SoASlab<A>, size: usize, align: usize) *mut u8
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        ensures |r| A::owns(r, size, align)
    {
        return (unsafe self.alloc.alloc(size, align)) as *mut u8;
    }

    unsafe const fn replace(self: &mut SoASlab<A>, ptr: *mut u8, size: usize, align: usize)
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0 && A::owns(ptr, size, align)
    {
        let old_p = self.ptr;
        let old_s = self.size;
        let old_a = self.align;
        self.ptr = ptr;
        self.size = size;
        self.align = align;
        if old_p != null {
            unsafe self.alloc.dealloc(old_p, old_s, old_a);
        }
    }

    const fn realloc_replace(self: &mut SoASlab<A>, new_size: usize, align: usize) *mut u8
        requires new_size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0 && (self.ptr == null || self.align == align)
        ensures |r| self.ptr == r && self.size == new_size && self.align == align
    {
        let p = if self.ptr == null {
            (unsafe self.alloc.alloc(new_size, align)) as *mut u8
        } else {
            (unsafe self.alloc.realloc(self.ptr, self.size, new_size, align)) as *mut u8
        };
        self.ptr = p;
        self.size = new_size;
        self.align = align;
        return p;
    }

    const fn release(self: &mut SoASlab<A>) {
        if self.ptr != null {
            let p = self.ptr;
            let s = self.size;
            let al = self.align;
            self.ptr = null;
            self.size = 0;
            self.align = 0;
            unsafe self.alloc.dealloc(p, s, al);
        }
    }
}

/// Growable heap-backed Structure-of-Arrays storing all columns in one 64-byte-aligned slab.
pub struct SoA<T, A: Allocator = Global> {
    cols: SoAPtrs<T>,
    slab: SoASlab<A>,
    len: usize,
    cap: usize,
}

/// One SIMD-friendly tile of `W` elements of `T`, storing each field as `[f.type; W]`.
pub struct AoSoATile<T, const W: usize> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: [f.type; W],
    }
}

/// Growable tiled Array-of-Structures-of-Arrays (`W` must be a power of two, default 8).
pub struct AoSoA<T, const W: usize = 8, A: Allocator = Global> {
    @owned
    tiles: *mut AoSoATile<T, W>,
    slab: SoASlab<A>,
    len: usize,
    tile_cap: usize,
}

unsafe extend<'a, T: Sync> SoASlice<'a, T> as Send {}
unsafe extend<'a, T: Sync> SoASlice<'a, T> as Sync {}

unsafe extend<'a, T: Send> SoASliceMut<'a, T> as Send {}
unsafe extend<'a, T: Sync> SoASliceMut<'a, T> as Sync {}

unsafe extend<T: Send, A: Allocator + Send> SoA<T, A> as Send {}
unsafe extend<T: Sync, A: Allocator + Sync> SoA<T, A> as Sync {}

unsafe extend<T: Send, const W: usize, A: Allocator + Send> AoSoA<T, W, A> as Send {}
unsafe extend<T: Sync, const W: usize, A: Allocator + Sync> AoSoA<T, W, A> as Sync {}

// --- Low-level column helpers (inlined away per monomorphized field type) ---

@always_inline
const fn soa_align_up_checked(x: usize, align: usize) usize {
    if x > SOA_ISIZE_MAX - (align - 1) {
        panic("SoA: capacity overflow");
    }
    return x + (align - 1) & ~(align - 1);
}

@always_inline
const fn field_addr<A>(x: &A) *const u8 {
    return (x as *const A) as *const u8;
}

@always_inline
const fn field_addr_mut<A>(x: &mut A) *mut u8 {
    return (x as *mut A) as *mut u8;
}

@always_inline
const fn col_set_dangling_raw<F>(_tag: &F, slot: *mut *mut u8) {
    unsafe *slot = dangling::<F>() as *mut u8;
}

@always_inline
const fn col_measure_raw<F>(_tag: &F, new_cap: usize, total: &mut usize, slab_align: &mut usize) {
    let fsz = sizeof(F);
    if fsz == 0 {
        return;
    }
    let fa = alignof(F);
    let ca = if fa > SOA_COL_ALIGN {
        fa
    } else {
        SOA_COL_ALIGN
    };
    if ca > *slab_align {
        *slab_align = ca;
    }
    *total = soa_align_up_checked(*total, ca);
    if new_cap > (SOA_ISIZE_MAX - *total) / fsz {
        panic("SoA: capacity overflow");
    }
    *total = *total + new_cap * fsz;
}

@always_inline
unsafe const fn col_reloc_raw<F>(
    _tag: &F,
    slot: *mut *mut u8,
    new_slab: *mut u8,
    off: &mut usize,
    n: usize,
    new_cap: usize,
) {
    let fsz = sizeof(F);
    if fsz == 0 {
        unsafe *slot = dangling::<F>() as *mut u8;
        return;
    }
    let fa = alignof(F);
    let ca = if fa > SOA_COL_ALIGN {
        fa
    } else {
        SOA_COL_ALIGN
    };
    *off = soa_align_up_checked(*off, ca);
    let dst_bytes = unsafe (new_slab + *off);
    let new_ptr = dst_bytes as *mut F;
    if n > 0 {
        let old_ptr = (unsafe *slot) as *const F;
        unsafe ptr::copy_nonoverlapping(old_ptr, new_ptr, n);
    }
    unsafe *slot = dst_bytes;
    *off = *off + new_cap * fsz;
}

@always_inline
unsafe const fn col_free_range_raw<F>(_tag: &F, col_raw: *mut u8, lo: usize, hi: usize) {
    let col = col_raw as *mut F;
    let mut i = lo;
    while i < hi {
        unsafe col[i].free();
        i += 1;
    }
}

@always_inline
unsafe const fn col_swap_raw<F>(_tag: &F, col_raw: *mut u8, a: usize, b: usize) {
    if sizeof(F) != 0 && a != b {
        let col = col_raw as *mut F;
        let mut tmp = Uninit::<F> { none: 0 };
        unsafe ptr::copy_nonoverlapping(col + a, &mut tmp.value, 1);
        unsafe ptr::copy_nonoverlapping(col + b, col + a, 1);
        unsafe ptr::copy_nonoverlapping(&tmp.value, col + b, 1);
    }
}

@always_inline
unsafe const fn col_move_slot_raw<F>(_tag: &F, col_raw: *mut u8, dst: usize, src: usize) {
    if sizeof(F) != 0 && dst != src {
        let col = col_raw as *mut F;
        unsafe ptr::copy_nonoverlapping(col + src, col + dst, 1);
    }
}

@always_inline
unsafe const fn col_offset_const_raw<F>(_tag: &F, col_raw: *const u8, off: usize) *const u8 {
    if sizeof(F) == 0 {
        return col_raw;
    }
    let col = col_raw as *const F;
    return (col + off) as *const u8;
}

@always_inline
unsafe const fn col_offset_mut_raw<F>(_tag: &F, col_raw: *mut u8, off: usize) *mut u8 {
    if sizeof(F) == 0 {
        return col_raw;
    }
    let col = col_raw as *mut F;
    return (col + off) as *mut u8;
}

@always_inline
unsafe const fn copy_ptrs_to_const<T>(src: *const SoAPtrs<T>) SoAConstPtrs<T> {
    let mut out = Uninit::<SoAConstPtrs<T>> { none: 0 };
    unsafe ptr::copy_nonoverlapping(
        src as *const u8,
        ((&mut out.value) as *mut SoAConstPtrs<T>) as *mut u8,
        sizeof(SoAPtrs<T>),
    );
    return out.value;
}

@always_inline
unsafe const fn copy_ptrs_to_mut<T>(src: *const SoAPtrs<T>) SoAPtrs<T> {
    let mut out = Uninit::<SoAPtrs<T>> { none: 0 };
    unsafe ptr::copy_nonoverlapping(
        src as *const u8,
        ((&mut out.value) as *mut SoAPtrs<T>) as *mut u8,
        sizeof(SoAPtrs<T>),
    );
    return out.value;
}

@always_inline
unsafe const fn offset_ptrs_mut<T>(src_p: *const SoAPtrs<T>, start: usize) SoAPtrs<T> {
    let src = src_p as *const *mut u8;
    let mut cols = Uninit::<SoAPtrs<T>> { none: 0 };
    let dst = ((&mut cols.value) as *mut SoAPtrs<T>) as *mut *mut u8;
    let dummy = Uninit::<T> { none: 0 };
    inline for v in Reflect::fields(&dummy.value) {
        unsafe dst[v.index] = unsafe col_offset_mut_raw(&v.value, unsafe src[v.index], start);
    }
    return cols.value;
}

@always_inline
unsafe const fn col_write_at<F>(col_raw: *mut u8, idx: usize, val: *const F) {
    if sizeof(F) != 0 {
        let col = col_raw as *mut F;
        unsafe ptr::copy_nonoverlapping(val, col + idx, 1);
    }
}

@always_inline
unsafe const fn col_read_at<F>(col_raw: *const u8, idx: usize, dst: *mut F) {
    if sizeof(F) != 0 {
        let col = col_raw as *const F;
        unsafe ptr::copy_nonoverlapping(col + idx, dst, 1);
    }
}

@always_inline
unsafe const fn tile_read_lane<T, const W: usize>(tiles: *const AoSoATile<T, W>, t: usize, lane: usize) T {
    let tile = unsafe &tiles[t];
    let mut bases = Uninit::<SoAConstPtrs<T>> { none: 0 };
    let bp = ((&mut bases.value) as *mut SoAConstPtrs<T>) as *mut *const u8;
    inline for tf in Reflect::fields(tile) {
        unsafe bp[tf.index] = field_addr(&tf.value);
    }
    let mut out = Uninit::<T> { none: 0 };
    inline for v in Reflect::fields(&mut out.value) {
        unsafe col_read_at(unsafe bp[v.index], lane, &mut v.value);
    }
    return unsafe out.value;
}

@always_inline
unsafe const fn tile_write_lane<T, const W: usize>(tiles: *mut AoSoATile<T, W>, t: usize, lane: usize, value: T) {
    let tile = unsafe &mut tiles[t];
    let mut bases = Uninit::<SoAPtrs<T>> { none: 0 };
    let bp = ((&mut bases.value) as *mut SoAPtrs<T>) as *mut *mut u8;
    inline for tf in Reflect::fields(tile) {
        unsafe bp[tf.index] = field_addr_mut(&mut tf.value);
    }
    let tmp = Uninit::<T> { value: value };
    inline for v in Reflect::fields(&tmp.value) {
        unsafe col_write_at(unsafe bp[v.index], lane, &v.value);
    }
}

@always_inline
unsafe const fn tile_free_range<T, const W: usize>(tiles: *mut AoSoATile<T, W>, t: usize, lo: usize, hi: usize) {
    let tile = unsafe &mut tiles[t];
    let mut bases = Uninit::<SoAPtrs<T>> { none: 0 };
    let bp = ((&mut bases.value) as *mut SoAPtrs<T>) as *mut *mut u8;
    inline for tf in Reflect::fields(tile) {
        unsafe bp[tf.index] = field_addr_mut(&mut tf.value);
    }
    let dummy = Uninit::<T> { none: 0 };
    inline for v in Reflect::fields(&dummy.value) {
        unsafe col_free_range_raw(&v.value, unsafe bp[v.index], lo, hi);
    }
}

// --- Compiler-internal projection helpers (used by lowered `s.x` and bounds checks) ---

/// Projects one read-only column slice from a mutable column pointer, tying the borrow to that field.
@always_inline
pub const fn _soa_col_slice<'a, F>(col: &'a *mut F, len: usize) Slice<'a, F> {
    return unsafe Slice::<F> { ptr: *col, len: len };
}

/// Projects one mutable column slice from a mutable column pointer, tying the exclusive borrow to that field.
@always_inline
pub const fn _soa_col_slice_mut<'a, F>(col: &'a mut *mut F, len: usize) SliceMut<'a, F> {
    return unsafe SliceMut::<F> { ptr: *col, len: len };
}

/// Projects one read-only column slice from a const column pointer, tying the borrow to that field.
@always_inline
pub const fn _soa_const_col_slice<'a, F>(col: &'a *const F, len: usize) Slice<'a, F> {
    return unsafe Slice::<F> { ptr: *col, len: len };
}

/// Projects one read-only column slice from a by-value `SoASlice`, preserving its `'a` lifetime.
@always_inline
pub const fn _soa_slice_col<'a, T, F>(_s: SoASlice<'a, T>, p: *const F, len: usize) Slice<'a, F> {
    return unsafe Slice::<F> { ptr: p, len: len };
}

/// Projects one read-only column slice from a by-value `SoASliceMut`, preserving its `'a` lifetime.
@always_inline
pub const fn _soa_slice_mut_col<'a, T, F>(_s: SoASliceMut<'a, T>, p: *mut F, len: usize) Slice<'a, F> {
    return unsafe Slice::<F> { ptr: p, len: len };
}

/// Projects one mutable column slice from a by-value `SoASliceMut`, preserving its `'a` lifetime.
@always_inline
pub const fn _soa_slice_col_mut<'a, T, F>(_s: SoASliceMut<'a, T>, p: *mut F, len: usize) SliceMut<'a, F> {
    return unsafe SliceMut::<F> { ptr: p, len: len };
}

/// Borrows one tile from an `AoSoA` tile pointer array, tying the lifetime to `tiles`.
@always_inline
pub const fn _aosoa_tile_ref<'a, Tile>(tiles: &'a *mut Tile, idx: usize) &'a Tile {
    return unsafe &(*tiles)[idx];
}

/// Mutably borrows one tile from an `AoSoA` tile pointer array, tying the lifetime to `tiles`.
@always_inline
pub const fn _aosoa_tile_mut<'a, Tile>(tiles: &'a mut *mut Tile, idx: usize) &'a mut Tile {
    return unsafe &mut (*tiles)[idx];
}

/// Bounds check for lowered SoA indexing.
@always_inline
pub const fn _soa_check_bounds(index: usize, len: usize) {
    if unlikely(index >= len) {
        panic("SoA: index out of bounds");
    }
}

/// Bounds check for lowered AoSoA indexing.
@always_inline
pub const fn _aosoa_check_bounds(index: usize, len: usize) {
    if unlikely(index >= len) {
        panic("AoSoA: index out of bounds");
    }
}

// --- SoAArray<T, const N: usize> ---

extend<T, const N: usize> SoAArray<T, N> {
    /// Number of elements (`N`).
    pub const fn len(self: &SoAArray<T, N>) usize {
        return N;
    }

    /// True when `N == 0`.
    pub const fn is_empty(self: &SoAArray<T, N>) bool {
        return N == 0;
    }

    /// Builds a `SoAArray` by transposing an AoS array `[T; N]` into parallel field arrays.
    pub const fn from_array(items: [T; N]) SoAArray<T, N> {
        let mut out = Uninit::<SoAArray<T, N>> { none: 0 };
        let src = Uninit::<[T; N]> { value: items };
        let mut bases = Uninit::<SoAPtrs<T>> { none: 0 };
        let bp = ((&mut bases.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        inline for tf in Reflect::fields(unsafe &mut out.value) {
            unsafe bp[tf.index] = field_addr_mut(&mut tf.value);
        }
        for i in 0usize..N {
            inline for v in Reflect::fields(unsafe &src.value[i]) {
                unsafe col_write_at(unsafe bp[v.index], i, &v.value);
            }
        }
        return unsafe out.value;
    }

    /// Swaps elements at indices `a` and `b`. Panics when either index is `>= N`.
    pub const fn swap(self: &mut SoAArray<T, N>, a: usize, b: usize) {
        if a >= N || b >= N {
            panic("SoAArray::swap: index out of bounds");
        }
        if a == b {
            return;
        }
        let mut bases = Uninit::<SoAPtrs<T>> { none: 0 };
        let bp = ((&mut bases.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        inline for tf in Reflect::fields(self) {
            unsafe bp[tf.index] = field_addr_mut(&mut tf.value);
        }
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(unsafe &dummy.value) {
            unsafe col_swap_raw(&v.value, unsafe bp[v.index], a, b);
        }
    }

    /// Replaces element at `index` with `value`, freeing the old element. Panics when `index >= N`.
    pub const fn set(self: &mut SoAArray<T, N>, index: usize, value: T) {
        if index >= N {
            panic("SoAArray::set: index out of bounds");
        }
        let mut bases = Uninit::<SoAPtrs<T>> { none: 0 };
        let bp = ((&mut bases.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        inline for tf in Reflect::fields(self) {
            unsafe bp[tf.index] = field_addr_mut(&mut tf.value);
        }
        let mut old_u = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(unsafe &mut old_u.value) {
            unsafe col_read_at((unsafe bp[v.index]) as *const u8, index, &mut v.value);
        }
        let _replaced = unsafe old_u.value;
        let new_u = Uninit::<T> { value: value };
        inline for v in Reflect::fields(unsafe &new_u.value) {
            unsafe col_write_at(unsafe bp[v.index], index, &v.value);
        }
    }

    /// Borrows all `N` elements as a read-only `SoASlice<T>`.
    pub const fn as_slice(self: &SoAArray<T, N>) SoASlice<T> {
        let mut cols = Uninit::<SoAConstPtrs<T>> { none: 0 };
        let cp = ((&mut cols.value) as *mut SoAConstPtrs<T>) as *mut *const u8;
        inline for tf in Reflect::fields(self) {
            unsafe cp[tf.index] = field_addr(&tf.value);
        }
        return SoASlice::<T> { cols: unsafe cols.value, len: N };
    }

    /// Borrows all `N` elements as a writable `SoASliceMut<T>`.
    pub const fn as_mut_slice(self: &mut SoAArray<T, N>) SoASliceMut<T> {
        let mut cols = Uninit::<SoAPtrs<T>> { none: 0 };
        let cp = ((&mut cols.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        inline for tf in Reflect::fields(self) {
            unsafe cp[tf.index] = field_addr_mut(&mut tf.value);
        }
        return SoASliceMut::<T> { cols: unsafe cols.value, len: N };
    }

    /// Read-only sub-view over `r`. Panics when `r.start > r.end` or `r.end > N`.
    pub const fn index_range(self: &SoAArray<T, N>, r: Range<usize>) SoASlice<T> {
        return self.as_slice().index_range(r);
    }

    /// Writable sub-view over `r`. Panics when `r.start > r.end` or `r.end > N`.
    pub const fn index_range_mut(self: &mut SoAArray<T, N>, r: Range<usize>) SoASliceMut<T> {
        if r.start > r.end || r.end > N {
            panic("SoAArray: range out of bounds");
        }
        let mut bases = Uninit::<SoAPtrs<T>> { none: 0 };
        let bp = ((&mut bases.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        inline for tf in Reflect::fields(self) {
            unsafe bp[tf.index] = field_addr_mut(&mut tf.value);
        }
        let mut cols = Uninit::<SoAPtrs<T>> { none: 0 };
        let dst = ((&mut cols.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe dst[v.index] = unsafe col_offset_mut_raw(&v.value, unsafe bp[v.index], r.start);
        }
        return SoASliceMut::<T> { cols: cols.value, len: r.end - r.start };
    }
}

extend<T: Copy, const N: usize> SoAArray<T, N> {
    /// Gathers a copy of element `index`. Panics when `index >= N`.
    pub const fn get(self: &SoAArray<T, N>, index: usize) T {
        if index >= N {
            panic("SoAArray::get: index out of bounds");
        }
        let mut bases = Uninit::<SoAConstPtrs<T>> { none: 0 };
        let bp = ((&mut bases.value) as *mut SoAConstPtrs<T>) as *mut *const u8;
        inline for tf in Reflect::fields(self) {
            unsafe bp[tf.index] = field_addr(&tf.value);
        }
        let mut out = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(unsafe &mut out.value) {
            unsafe col_read_at(unsafe bp[v.index], index, &mut v.value);
        }
        return unsafe out.value;
    }
}

extend<T: Default, const N: usize> SoAArray<T, N> as Default {
    pub const fn default() SoAArray<T, N> {
        let mut out = Uninit::<SoAArray<T, N>> { none: 0 };
        let mut bases = Uninit::<SoAPtrs<T>> { none: 0 };
        let bp = ((&mut bases.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        inline for tf in Reflect::fields(unsafe &mut out.value) {
            unsafe bp[tf.index] = field_addr_mut(&mut tf.value);
        }
        for i in 0usize..N {
            let item = Uninit::<T> { value: T::default() };
            inline for v in Reflect::fields(unsafe &item.value) {
                unsafe col_write_at(unsafe bp[v.index], i, &v.value);
            }
        }
        return unsafe out.value;
    }
}

// --- SoASlice<'a, T> ---

extend<'a, T> SoASlice<'a, T> {
    /// Number of elements in the view.
    pub const fn len(self: &SoASlice<'a, T>) usize {
        return self.len;
    }

    /// True when the view has no elements.
    pub const fn is_empty(self: &SoASlice<'a, T>) bool {
        return self.len == 0;
    }

    /// Read-only sub-view over `r`. Panics when `r.start > r.end` or `r.end > len`.
    pub const fn index_range(self: &SoASlice<'a, T>, r: Range<usize>) SoASlice<'a, T> {
        if r.start > r.end || r.end > self.len {
            panic("SoASlice: range out of bounds");
        }
        let src = ((&self.cols) as *const SoAConstPtrs<T>) as *const *const u8;
        let mut cols = Uninit::<SoAConstPtrs<T>> { none: 0 };
        let dst = ((&mut cols.value) as *mut SoAConstPtrs<T>) as *mut *const u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe dst[v.index] = unsafe col_offset_const_raw(&v.value, unsafe src[v.index], r.start);
        }
        return SoASlice::<'a, T> { cols: cols.value, len: r.end - r.start };
    }
}

extend<'a, T: Copy> SoASlice<'a, T> {
    /// Gathers a copy of element `index`. Panics when `index >= len`.
    pub const fn get(self: &SoASlice<'a, T>, index: usize) T {
        if index >= self.len {
            panic("SoASlice::get: index out of bounds");
        }
        let cols_raw = ((&self.cols) as *const SoAConstPtrs<T>) as *const *const u8;
        let mut out = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&mut out.value) {
            unsafe col_read_at(unsafe cols_raw[v.index], index, &mut v.value);
        }
        return out.value;
    }
}

// --- SoASliceMut<'a, T> ---

extend<'a, T> SoASliceMut<'a, T> {
    /// Number of elements in the view.
    pub const fn len(self: &SoASliceMut<'a, T>) usize {
        return self.len;
    }

    /// True when the view has no elements.
    pub const fn is_empty(self: &SoASliceMut<'a, T>) bool {
        return self.len == 0;
    }

    /// Borrows this writable view as a read-only `SoASlice<T>`.
    pub const fn as_slice(self: &SoASliceMut<'a, T>) SoASlice<T> {
        let src = ((&self.cols) as *const SoAPtrs<T>) as *const *const u8;
        let mut cols = Uninit::<SoAConstPtrs<T>> { none: 0 };
        let dst = ((&mut cols.value) as *mut SoAConstPtrs<T>) as *mut *const u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe dst[v.index] = unsafe src[v.index];
        }
        return SoASlice::<T> { cols: cols.value, len: self.len };
    }

    /// Replaces element at `index` with `value`, freeing the old element. Panics when `index >= len`.
    pub const fn set(self: &mut SoASliceMut<'a, T>, index: usize, value: T) {
        if index >= self.len {
            panic("SoASliceMut::set: index out of bounds");
        }
        let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
        let mut old_u = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&mut old_u.value) {
            unsafe col_read_at(unsafe cols_raw[v.index], index, &mut v.value);
        }
        let _replaced = unsafe old_u.value;
        let new_u = Uninit::<T> { value: value };
        inline for v in Reflect::fields(&new_u.value) {
            unsafe col_write_at(unsafe cols_raw[v.index], index, &v.value);
        }
    }

    /// Swaps elements at indices `a` and `b`. Panics when either index is `>= len`.
    pub const fn swap(self: &mut SoASliceMut<'a, T>, a: usize, b: usize) {
        if a >= self.len || b >= self.len {
            panic("SoASliceMut::swap: index out of bounds");
        }
        if a == b {
            return;
        }
        let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe col_swap_raw(&v.value, unsafe cols_raw[v.index], a, b);
        }
    }

    /// Read-only sub-view over `r`. Panics when `r.start > r.end` or `r.end > len`.
    pub const fn index_range(self: &SoASliceMut<'a, T>, r: Range<usize>) SoASlice<T> {
        return self.as_slice().index_range(r);
    }

    /// Writable sub-view over `r`. Panics when `r.start > r.end` or `r.end > len`.
    pub const fn index_range_mut(self: &mut SoASliceMut<'a, T>, r: Range<usize>) SoASliceMut<T> {
        if r.start > r.end || r.end > self.len {
            panic("SoASliceMut: range out of bounds");
        }
        let src = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
        let mut cols = Uninit::<SoAPtrs<T>> { none: 0 };
        let dst = ((&mut cols.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe dst[v.index] = unsafe col_offset_mut_raw(&v.value, unsafe src[v.index], r.start);
        }
        return SoASliceMut::<T> { cols: cols.value, len: r.end - r.start };
    }
}

extend<'a, T: Copy> SoASliceMut<'a, T> {
    /// Gathers a copy of element `index`. Panics when `index >= len`.
    pub const fn get(self: &SoASliceMut<'a, T>, index: usize) T {
        return self.as_slice().get(index);
    }
}

// --- SoA<T, A: Allocator = Global> ---

extend<T, A: Allocator> SoA<T, A> {
    /// Empty SoA backed by an explicit allocator value (no allocation until elements are pushed).
    pub const fn new_in(alloc: A) SoA<T, A> {
        let mut cols = Uninit::<SoAPtrs<T>> { none: 0 };
        let dst = ((&mut cols.value) as *mut SoAPtrs<T>) as *mut *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            if sizeof(T) == 0 {
                col_set_dangling_raw(&v.value, unsafe (dst + v.index));
            } else {
                unsafe dst[v.index] = null;
            }
        }
        let init_cap = if sizeof(T) == 0 {
            ~(0 as usize)
        } else {
            0
        };
        return SoA::<T, A> { cols: cols.value, slab: SoASlab::<A>::empty(alloc), len: 0, cap: init_cap };
    }

    /// Pre-allocates one contiguous 64-byte-column-aligned slab for `cap` elements.
    pub const fn with_capacity_in(alloc: A, cap: usize) SoA<T, A> {
        let mut s = SoA::<T, A>::new_in(alloc);
        if cap > 0 && sizeof(T) != 0 {
            s.grow_to(cap);
        }
        return s;
    }

    /// Number of stored elements.
    pub const fn len(self: &SoA<T, A>) usize {
        return self.len;
    }

    /// Elements the current slab can hold without reallocating.
    pub const fn capacity(self: &SoA<T, A>) usize {
        return self.cap;
    }

    /// True when no element is stored.
    pub const fn is_empty(self: &SoA<T, A>) bool {
        return self.len == 0;
    }

    /// Ensures room for at least `additional` more elements, growing geometrically.
    pub const fn reserve(self: &mut SoA<T, A>, additional: usize) {
        if sizeof(T) == 0 {
            if additional > ~(0 as usize) - self.len {
                panic("SoA: length overflow");
            }
            return;
        }
        if unlikely(additional > self.cap - self.len) {
            self.grow_for(additional);
        }
    }

    /// Ensures room for at least `additional` more elements without doubling slack.
    pub const fn reserve_exact(self: &mut SoA<T, A>, additional: usize) {
        if sizeof(T) == 0 || additional <= self.cap - self.len {
            self.reserve(additional);
            return;
        }
        if additional > SOA_ISIZE_MAX - self.len {
            panic("SoA: capacity overflow");
        }
        self.grow_to(self.len + additional);
    }

    const fn grow_for(self: &mut SoA<T, A>, additional: usize) {
        if additional > SOA_ISIZE_MAX - self.len {
            panic("SoA: capacity overflow");
        }
        let needed = self.len + additional;
        let mut new_cap = if self.cap <= SOA_ISIZE_MAX / 2 {
            self.cap * 2
        } else {
            SOA_ISIZE_MAX
        };
        if new_cap < 8 {
            new_cap = 8;
        }
        if new_cap < needed {
            new_cap = needed;
        }
        self.grow_to(new_cap);
    }

    // Allocates one contiguous slab for `new_cap` elements with every non-ZST column aligned to
    // `max(64, alignof(field))`, relocates live elements column-by-column, and frees the old slab.
    const fn grow_to(self: &mut SoA<T, A>, new_cap: usize) {
        let mut total: usize = 0;
        let mut slab_align: usize = SOA_COL_ALIGN;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            col_measure_raw(&v.value, new_cap, &mut total, &mut slab_align);
        }
        let slots = ((&mut self.cols) as *mut SoAPtrs<T>) as *mut *mut u8;
        if total == 0 {
            inline for v in Reflect::fields(&dummy.value) {
                col_set_dangling_raw(&v.value, unsafe (slots + v.index));
            }
            self.cap = ~(0 as usize);
            return;
        }
        let new_size = soa_align_up_checked(total, slab_align);
        if new_size > SOA_ISIZE_MAX || slab_align == 0 || (slab_align & slab_align - 1) != 0 {
            panic("SoA: invalid slab layout");
        }
        let new_slab = self.slab.alloc_raw(new_size, slab_align);
        let mut off: usize = 0;
        let n = self.len;
        inline for v in Reflect::fields(&dummy.value) {
            unsafe col_reloc_raw(&v.value, unsafe (slots + v.index), new_slab, &mut off, n, new_cap);
        }
        unsafe self.slab.replace(new_slab, new_size, slab_align);
        self.cap = new_cap;
    }

    // Reads element `index` bitwise without modifying `len` (caller owns the resulting bits).
    @always_inline
    unsafe const fn read_unchecked(self: &SoA<T, A>, index: usize) T {
        let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *const u8;
        let mut out = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&mut out.value) {
            unsafe col_read_at(unsafe cols_raw[v.index], index, &mut v.value);
        }
        return unsafe out.value;
    }

    // Writes `value` into `index` bitwise without freeing any previous value at `index`.
    @always_inline
    unsafe const fn write_unchecked(self: &mut SoA<T, A>, index: usize, value: T) {
        let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
        let tmp = Uninit::<T> { value: value };
        inline for v in Reflect::fields(&tmp.value) {
            unsafe col_write_at(unsafe cols_raw[v.index], index, &v.value);
        }
    }

    /// Appends `value`, scattering each field into its column; amortized O(1).
    pub const fn push(self: &mut SoA<T, A>, value: T) {
        let n = self.len;
        if unlikely(n == self.cap) {
            self.reserve(1);
        }
        unsafe self.write_unchecked(n, value);
        self.len = n + 1;
    }

    /// Removes and returns the last element, or `None` when empty.
    pub const fn pop(self: &mut SoA<T, A>) Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len = self.len - 1;
        return Some(unsafe self.read_unchecked(self.len));
    }

    /// Removes and returns element `index`, moving the last element into its slot; O(1).
    pub const fn swap_remove(self: &mut SoA<T, A>, index: usize) Option<T> {
        if index >= self.len {
            return None;
        }
        let last = self.len - 1;
        let removed = unsafe self.read_unchecked(index);
        self.len = last;
        if index != last {
            let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
            let dummy = Uninit::<T> { none: 0 };
            inline for v in Reflect::fields(&dummy.value) {
                unsafe col_move_slot_raw(&v.value, unsafe cols_raw[v.index], index, last);
            }
        }
        return Some(removed);
    }

    /// Swaps elements at indices `a` and `b`. Panics when either index is `>= len`.
    pub const fn swap(self: &mut SoA<T, A>, a: usize, b: usize) {
        if a >= self.len || b >= self.len {
            panic("SoA::swap: index out of bounds");
        }
        if a == b {
            return;
        }
        let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe col_swap_raw(&v.value, unsafe cols_raw[v.index], a, b);
        }
    }

    /// Replaces element at `index` with `value`, freeing the old element. Panics when `index >= len`.
    pub const fn set(self: &mut SoA<T, A>, index: usize, value: T) {
        if index >= self.len {
            panic("SoA::set: index out of bounds");
        }
        let _replaced = unsafe self.read_unchecked(index);
        unsafe self.write_unchecked(index, value);
    }

    /// Frees every live element; keeps the allocated slab for reuse.
    pub const fn clear(self: &mut SoA<T, A>) {
        let n = self.len;
        self.len = 0;
        if n == 0 {
            return;
        }
        let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe col_free_range_raw(&v.value, unsafe cols_raw[v.index], 0, n);
        }
    }

    /// Shortens to `new_len` elements, freeing the dropped tail.
    pub const fn truncate(self: &mut SoA<T, A>, new_len: usize) {
        let n = self.len;
        if new_len >= n {
            return;
        }
        self.len = new_len;
        let cols_raw = ((&self.cols) as *const SoAPtrs<T>) as *const *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe col_free_range_raw(&v.value, unsafe cols_raw[v.index], new_len, n);
        }
    }

    /// Borrows all elements as a read-only `SoASlice<T>`.
    pub const fn as_slice(self: &SoA<T, A>) SoASlice<T> {
        return SoASlice::<T> { cols: unsafe copy_ptrs_to_const(&self.cols), len: self.len };
    }

    /// Borrows all elements as a writable `SoASliceMut<T>`.
    pub const fn as_mut_slice(self: &mut SoA<T, A>) SoASliceMut<T> {
        return SoASliceMut::<T> { cols: unsafe copy_ptrs_to_mut(&self.cols), len: self.len };
    }

    /// Read-only sub-view over `r`. Panics when `r.start > r.end` or `r.end > len`.
    pub const fn index_range(self: &SoA<T, A>, r: Range<usize>) SoASlice<T> {
        return self.as_slice().index_range(r);
    }

    /// Writable sub-view over `r`. Panics when `r.start > r.end` or `r.end > len`.
    pub const fn index_range_mut(self: &mut SoA<T, A>, r: Range<usize>) SoASliceMut<T> {
        if r.start > r.end || r.end > self.len {
            panic("SoA: range out of bounds");
        }
        return SoASliceMut::<T> { cols: unsafe offset_ptrs_mut(&self.cols, r.start), len: r.end - r.start };
    }
}

extend<T, A: Allocator + Default> SoA<T, A> {
    /// Empty SoA using a default-constructed allocator.
    pub const fn new() SoA<T, A> {
        return SoA::<T, A>::new_in(A::default());
    }

    /// Pre-allocates room for `cap` elements using a default-constructed allocator.
    pub const fn with_capacity(cap: usize) SoA<T, A> {
        return SoA::<T, A>::with_capacity_in(A::default(), cap);
    }
}

extend<T: Copy, A: Allocator> SoA<T, A> {
    /// Gathers a copy of element `index`. Panics when `index >= len`.
    pub const fn get(self: &SoA<T, A>, index: usize) T {
        if index >= self.len {
            panic("SoA::get: index out of bounds");
        }
        return unsafe self.read_unchecked(index);
    }
}

extend<T, A: Allocator> SoA<T, A> as Free {
    pub fn free(self: &mut SoA<T, A>) {
        self.clear();
        self.cap = 0;
        let slots = ((&mut self.cols) as *mut SoAPtrs<T>) as *mut *mut u8;
        let dummy = Uninit::<T> { none: 0 };
        inline for v in Reflect::fields(&dummy.value) {
            unsafe slots[v.index] = null;
        }
        self.slab.release();
    }
}

extend<T, A: Allocator + Default> SoA<T, A> as Default {
    pub const fn default() SoA<T, A> {
        return SoA::<T, A>::new();
    }
}

extend<T: Clone, A: Allocator> SoA<T, A> as Clone {
    pub const fn clone(self: &SoA<T, A>) SoA<T, A> {
        let mut out = SoA::<T, A>::with_capacity_in(self.slab.alloc, self.len);
        for i in 0..self.len {
            let tmp = Uninit::<T> { value: unsafe self.read_unchecked(i) };
            out.push(tmp.value.clone());
        }
        return out;
    }
}

// --- AoSoA<T, const W: usize = 8, A: Allocator = Global> ---

extend<T, const W: usize, A: Allocator> AoSoA<T, W, A> {
    @always_inline
    const fn tile_align() usize
        ensures |r| r != 0 && (r & r - 1) == 0 && r == if alignof(AoSoATile<T, W>) > 64 {
            alignof(AoSoATile<T, W>)
        } else {
            64
        }
    {
        let ta = alignof(AoSoATile<T, W>);
        return if ta > SOA_COL_ALIGN {
            ta
        } else {
            SOA_COL_ALIGN
        };
    }

    @always_inline
    const fn tile_stride() usize {
        return sizeof(AoSoATile<T, W>);
    }

    /// Empty AoSoA backed by an explicit allocator value (`W` must be a power of two).
    pub const fn new_in(alloc: A) AoSoA<T, W, A> {
        static_assert(W > 0 && (W & W - 1) == 0, "AoSoA: tile width W must be a power of two");
        if AoSoA::<T, W, A>::tile_stride() == 0 {
            return AoSoA::<T, W, A> {
                tiles: dangling::<AoSoATile<T, W>>(),
                slab: SoASlab::<A>::empty(alloc),
                len: 0,
                tile_cap: ~(0 as usize) / W,
            };
        }
        return AoSoA::<T, W, A> { tiles: null, slab: SoASlab::<A>::empty(alloc), len: 0, tile_cap: 0 };
    }

    /// Pre-allocates enough tiles to hold at least `cap` elements.
    pub const fn with_capacity_in(alloc: A, cap: usize) AoSoA<T, W, A> {
        let mut a = AoSoA::<T, W, A>::new_in(alloc);
        if cap > 0 && AoSoA::<T, W, A>::tile_stride() != 0 {
            let need_tiles = (cap - 1) / W + 1;
            let max_tiles = SOA_ISIZE_MAX / AoSoA::<T, W, A>::tile_stride();
            if need_tiles > max_tiles {
                panic("AoSoA: capacity overflow");
            }
            a.grow_tiles_to(need_tiles);
        }
        return a;
    }

    /// Number of stored elements.
    pub const fn len(self: &AoSoA<T, W, A>) usize {
        return self.len;
    }

    /// Number of elements that fit in currently allocated tiles (`tile_cap * W`).
    pub const fn capacity(self: &AoSoA<T, W, A>) usize {
        return self.tile_cap * W;
    }

    /// Tile lane width (`W`).
    pub const fn tile_width(self: &AoSoA<T, W, A>) usize {
        return W;
    }

    /// Total tiles holding at least one live element (including any partial tail tile).
    pub const fn tile_count(self: &AoSoA<T, W, A>) usize {
        if self.len == 0 {
            return 0;
        }
        return (self.len - 1) / W + 1;
    }

    /// Number of completely full tiles (`len / W`).
    pub const fn full_tile_count(self: &AoSoA<T, W, A>) usize {
        return self.len / W;
    }

    /// True when no element is stored.
    pub const fn is_empty(self: &AoSoA<T, W, A>) bool {
        return self.len == 0;
    }

    /// Ensures room for at least `additional` more elements, growing tile storage geometrically.
    pub const fn reserve(self: &mut AoSoA<T, W, A>, additional: usize) {
        if AoSoA::<T, W, A>::tile_stride() == 0 {
            if additional > ~(0 as usize) - self.len {
                panic("AoSoA: length overflow");
            }
            return;
        }
        let cap_elems = self.tile_cap * W;
        if unlikely(additional > cap_elems - self.len) {
            if additional > SOA_ISIZE_MAX - self.len {
                panic("AoSoA: capacity overflow");
            }
            let needed_elems = self.len + additional;
            let needed_tiles = (needed_elems - 1) / W + 1;
            let tsz = AoSoA::<T, W, A>::tile_stride();
            let max_tiles = SOA_ISIZE_MAX / tsz;
            if needed_tiles > max_tiles {
                panic("AoSoA: capacity overflow");
            }
            let mut new_tc = if self.tile_cap <= max_tiles / 2 {
                self.tile_cap * 2
            } else {
                max_tiles
            };
            if new_tc < 2 {
                new_tc = if max_tiles < 2 {
                    max_tiles
                } else {
                    2
                };
            }
            if new_tc < needed_tiles {
                new_tc = needed_tiles;
            }
            self.grow_tiles_to(new_tc);
        }
    }

    const fn grow_tiles_to(self: &mut AoSoA<T, W, A>, new_tc: usize) {
        let tsz = AoSoA::<T, W, A>::tile_stride();
        let tal = AoSoA::<T, W, A>::tile_align();
        if new_tc == 0 || tsz == 0 || new_tc > SOA_ISIZE_MAX / tsz {
            panic("AoSoA: capacity overflow");
        }
        let new_bytes = new_tc * tsz;
        if self.slab.ptr != null && self.slab.align != tal {
            panic("AoSoA: alignment mismatch");
        }
        self.tiles = self.slab.realloc_replace(new_bytes, tal) as *mut AoSoATile<T, W>;
        self.tile_cap = new_tc;
    }

    @always_inline
    unsafe const fn read_unchecked(self: &AoSoA<T, W, A>, index: usize) T {
        let t = index / W;
        let lane = index & W - 1;
        return unsafe tile_read_lane(self.tiles, t, lane);
    }

    @always_inline
    unsafe const fn write_unchecked(self: &mut AoSoA<T, W, A>, index: usize, value: T) {
        let t = index / W;
        let lane = index & W - 1;
        unsafe tile_write_lane(self.tiles, t, lane, value);
    }

    /// Appends `value` into the next lane of the active tile; amortized O(1).
    pub const fn push(self: &mut AoSoA<T, W, A>, value: T) {
        let n = self.len;
        if unlikely(n == self.tile_cap * W) {
            self.reserve(1);
        }
        unsafe self.write_unchecked(n, value);
        self.len = n + 1;
    }

    /// Removes and returns the last element, or `None` when empty.
    pub const fn pop(self: &mut AoSoA<T, W, A>) Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len = self.len - 1;
        return Some(unsafe self.read_unchecked(self.len));
    }

    /// Removes and returns element `index`, moving the last element into its lane; O(1).
    pub const fn swap_remove(self: &mut AoSoA<T, W, A>, index: usize) Option<T> {
        if index >= self.len {
            return None;
        }
        let last = self.len - 1;
        let removed = unsafe self.read_unchecked(index);
        self.len = last;
        if index != last {
            let moved = unsafe self.read_unchecked(last);
            unsafe self.write_unchecked(index, moved);
        }
        return Some(removed);
    }

    /// Swaps elements at indices `a` and `b`. Panics when either index is `>= len`.
    pub const fn swap(self: &mut AoSoA<T, W, A>, a: usize, b: usize) {
        if a >= self.len || b >= self.len {
            panic("AoSoA::swap: index out of bounds");
        }
        if a == b {
            return;
        }
        let va = unsafe self.read_unchecked(a);
        let vb = unsafe self.read_unchecked(b);
        unsafe self.write_unchecked(a, vb);
        unsafe self.write_unchecked(b, va);
    }

    /// Replaces element at `index` with `value`, freeing the old element. Panics when `index >= len`.
    pub const fn set(self: &mut AoSoA<T, W, A>, index: usize, value: T) {
        if index >= self.len {
            panic("AoSoA::set: index out of bounds");
        }
        let _replaced = unsafe self.read_unchecked(index);
        unsafe self.write_unchecked(index, value);
    }

    /// Frees every live element (`0..len`), leaving uninitialized tail lanes untouched; keeps tile memory.
    pub const fn clear(self: &mut AoSoA<T, W, A>) {
        let n = self.len;
        self.len = 0;
        if n == 0 {
            return;
        }
        let full = n / W;
        let rem = n & W - 1;
        for t in 0..full {
            unsafe tile_free_range(self.tiles, t, 0, W);
        }
        if rem != 0 {
            unsafe tile_free_range(self.tiles, full, 0, rem);
        }
    }

    /// Shortens to `new_len` elements, freeing only live lanes in `new_len..len`.
    pub const fn truncate(self: &mut AoSoA<T, W, A>, new_len: usize) {
        let n = self.len;
        if new_len >= n {
            return;
        }
        self.len = new_len;
        let mut t = new_len / W;
        let mut lo = new_len & W - 1;
        let end_t = n / W;
        let end_rem = n & W - 1;
        while t < end_t {
            unsafe tile_free_range(self.tiles, t, lo, W);
            t += 1;
            lo = 0;
        }
        if end_rem != 0 && lo < end_rem {
            unsafe tile_free_range(self.tiles, end_t, lo, end_rem);
        }
    }

    /// Borrows full tile `tile_idx`. Panics when `tile_idx >= full_tile_count()`.
    pub const fn tile(self: &AoSoA<T, W, A>, tile_idx: usize) &AoSoATile<T, W> {
        if tile_idx >= self.len / W {
            panic("AoSoA::tile: tile index out of bounds (only full tiles can be borrowed as AoSoATile)");
        }
        let p = self.tiles;
        return unsafe &p[tile_idx];
    }

    /// Mutably borrows full tile `tile_idx`. Panics when `tile_idx >= full_tile_count()`.
    pub const fn tile_mut(self: &mut AoSoA<T, W, A>, tile_idx: usize) &mut AoSoATile<T, W> {
        if tile_idx >= self.len / W {
            panic("AoSoA::tile_mut: tile index out of bounds (only full tiles can be borrowed as AoSoATile)");
        }
        let p = self.tiles;
        return unsafe &mut p[tile_idx];
    }

    /// Read-only slice of all completely full tiles (`0..len / W`).
    pub const fn full_tiles(self: &AoSoA<T, W, A>) []AoSoATile<T, W> {
        return unsafe Slice::<AoSoATile<T, W>> { ptr: self.tiles, len: self.len / W };
    }

    /// Writable slice of all completely full tiles (`0..len / W`).
    pub const fn full_tiles_mut(self: &mut AoSoA<T, W, A>) []mut AoSoATile<T, W> {
        return unsafe SliceMut::<AoSoATile<T, W>> { ptr: self.tiles, len: self.len / W };
    }
}

extend<T, const W: usize, A: Allocator + Default> AoSoA<T, W, A> {
    /// Empty AoSoA using a default-constructed allocator (`W` must be a power of two).
    pub const fn new() AoSoA<T, W, A> {
        return AoSoA::<T, W, A>::new_in(A::default());
    }

    /// Pre-allocates tiles for at least `cap` elements using a default-constructed allocator.
    pub const fn with_capacity(cap: usize) AoSoA<T, W, A> {
        return AoSoA::<T, W, A>::with_capacity_in(A::default(), cap);
    }
}

extend<T: Copy, const W: usize, A: Allocator> AoSoA<T, W, A> {
    /// Gathers a copy of element `index`. Panics when `index >= len`.
    pub const fn get(self: &AoSoA<T, W, A>, index: usize) T {
        if index >= self.len {
            panic("AoSoA::get: index out of bounds");
        }
        return unsafe self.read_unchecked(index);
    }
}

extend<T, const W: usize, A: Allocator> AoSoA<T, W, A> as Free {
    pub fn free(self: &mut AoSoA<T, W, A>) {
        self.clear();
        self.tiles = null;
        self.tile_cap = 0;
        self.slab.release();
    }
}

extend<T, const W: usize, A: Allocator + Default> AoSoA<T, W, A> as Default {
    pub const fn default() AoSoA<T, W, A> {
        return AoSoA::<T, W, A>::new();
    }
}

extend<T: Clone, const W: usize, A: Allocator> AoSoA<T, W, A> as Clone {
    pub const fn clone(self: &AoSoA<T, W, A>) AoSoA<T, W, A> {
        let mut out = AoSoA::<T, W, A>::with_capacity_in(self.slab.alloc, self.len);
        for i in 0..self.len {
            let tmp = Uninit::<T> { value: unsafe self.read_unchecked(i) };
            out.push(tmp.value.clone());
        }
        return out;
    }
}
