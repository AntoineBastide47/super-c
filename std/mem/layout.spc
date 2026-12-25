// Memory block layouts (`Layout`), alignment arithmetic, and layout-based allocator helpers.
// Every `Layout` maintains the invariant that `align` is a power of two and `size` rounded up to
// `align` fits in `isize::MAX`. Constructors return `None` on invalid inputs; alignment helpers
// panic on non-power-of-two alignments.
import std::mem::ptr;

const ISIZE_MAX: usize = isize::MAX as usize;

/// Validated `(size, align)` descriptor for a memory block.
///
/// Invariant: `align` is a power of two and `size` rounded up to `align` does not exceed `isize::MAX`.
@derive(Copy, Eq, Hash, Format)
pub struct Layout
    invariant self.size as int <= isize::MAX as int && self.align != 0 && (self.align & self.align - 1) == 0
{
    size: usize,
    align: usize,
}

/// Round `x` up to the next multiple of `align`.
///
/// Panics: `align` is not a power of two, or the rounded value overflows `usize`.
pub const fn align_up(x: usize, align: usize) usize {
    if !align.is_power_of_two() {
        panic("align_up: align is not a power of two");
    }
    if x > ~(0 as usize) - (align - 1) {
        panic("align_up: result overflows usize");
    }
    return x + (align - 1) & ~(align - 1);
}

/// Round `x` down to the previous multiple of `align`.
///
/// Panics: `align` is not a power of two.
pub const fn align_down(x: usize, align: usize) usize {
    if !align.is_power_of_two() {
        panic("align_down: align is not a power of two");
    }
    return x & ~(align - 1);
}

/// Return `true` when pointer `p` is aligned to `align`.
///
/// Panics: `align` is not a power of two.
pub const fn is_aligned<T>(p: *const T, align: usize) bool {
    if !align.is_power_of_two() {
        panic("is_aligned: align is not a power of two");
    }
    return (p as usize & align - 1) == 0;
}

/// Allocate a block matching layout `l` from `a`; release with [`dealloc_layout`] and the same `l`.
///
/// Note: a zero-size layout returns a non-null aligned dangling pointer without calling `a`; never
/// dereference it.
@always_inline
pub fn alloc_layout<A: Allocator>(a: &mut A, l: Layout) *mut void
    ensures |r| l.size() == 0 || A::owns(r, l.size(), l.align())
{
    if l.size == 0 {
        return ptr::from_addr_mut::<void>(l.align);
    }
    return unsafe a.alloc(l.size, l.align);
}

/// Release a block previously allocated by [`alloc_layout`]; zero-size layouts are a no-op.
///
/// Safety: `p` must be a live block allocated by `a` (or a compatible copy) with layout `l`.
@always_inline
pub unsafe fn dealloc_layout<A: Allocator>(a: &mut A, p: *mut void, l: Layout)
    requires l.size() == 0 || A::owns(p, l.size(), l.align())
{
    if l.size() == 0 {
        return;
    }
    a.dealloc(p, l.size(), l.align());
}

extend Layout {
    /// Return the layout of a single `T` (`sizeof(T)`, `alignof(T)`).
    pub const fn new<T>() Layout {
        return Layout { size: sizeof(T), align: alignof(T) };
    }

    /// Construct a layout of `size` bytes aligned to `align`, or return `None` if `align` is not a
    /// power of two or the rounded size exceeds `isize::MAX`.
    pub const fn from_size_align(size: usize, align: usize) Option<Layout> {
        if !align.is_power_of_two() || size > ISIZE_MAX - (align - 1) {
            return None;
        }
        return Some(Layout { size: size, align: align });
    }

    /// Construct a layout for `n` contiguous elements of `T`, or return `None` on overflow.
    pub const fn array<T>(n: usize) Option<Layout> {
        if sizeof(T) != 0 && n > (ISIZE_MAX - (alignof(T) - 1)) / sizeof(T) {
            return None;
        }
        return Some(Layout { size: n * sizeof(T), align: alignof(T) });
    }

    /// Return the block size in bytes.
    pub const fn size(self: &Layout) usize
        ensures |r| r == self.size
    {
        return self.size;
    }

    /// Return the block alignment in bytes (always a power of two).
    pub const fn align(self: &Layout) usize
        ensures |r| r == self.align
    {
        return self.align;
    }

    /// Return bytes of padding needed after `self.size()` to reach a multiple of `align`.
    ///
    /// Panics: `align` is not a power of two.
    pub const fn padding_needed_for(self: &Layout, align: usize) usize {
        if !align.is_power_of_two() {
            panic("Layout::padding_needed_for: align is not a power of two");
        }
        let rounded = self.size.wrapping_add(align - 1) & ~(align - 1);
        return rounded.wrapping_sub(self.size);
    }

    /// Return this layout with `size` rounded up to a multiple of `align` (array stride).
    pub const fn pad_to_align(self: &Layout) Layout {
        let size = self.size + (self.align - 1) & ~(self.align - 1);
        if size > ISIZE_MAX {
            panic("Layout::pad_to_align: the rounded size passes isize::MAX");
        }
        return Layout { size: size, align: self.align };
    }

    /// Return this layout with alignment raised to at least `align`, or `None` if invalid or overflowing.
    pub const fn align_to(self: &Layout, align: usize) Option<Layout> {
        if !align.is_power_of_two() {
            return None;
        }
        return Layout::from_size_align(self.size, self.align.max(align));
    }

    /// Compose `self` followed by `next` as C struct fields, returning `(combined_layout, next_offset)`
    /// or `None` on overflow.
    ///
    /// Note: the result omits trailing struct padding; call [`Layout::pad_to_align`] after the final field.
    pub const fn followed_by(self: &Layout, next: Layout) Option<(Layout, usize)> {
        let offset = self.size + self.padding_needed_for(next.align);
        if offset > ISIZE_MAX || next.size > ISIZE_MAX - offset {
            return None;
        }
        return switch Layout::from_size_align(offset + next.size, self.align.max(next.align)) {
            Some(l) => Some((l, offset)),
            None => Option::<(Layout, usize)>::None,
        };
    }
}
