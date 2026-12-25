// Zero-sized null allocator that panics on any allocation or reallocation.
// Pair with `Arena::<NoAlloc>::with_buffer` to enforce fixed-buffer allocation without heap fallback.

/// Allocator with no backing memory whose `alloc` and `realloc` always panic.
///
/// `NoAlloc` is zero-sized, `Copy`, `Send`, and `Sync`. Its `dealloc` is a no-op because no block
/// can originate from it.
@derive(Copy, Default)
pub struct NoAlloc {}

extend NoAlloc as Allocator {
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return false;
    }

    pub unsafe fn alloc(self: &mut NoAlloc, size: usize, align: usize) *mut void {
        panic("NoAlloc: allocation");
    }

    pub unsafe fn realloc(self: &mut NoAlloc, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        panic("NoAlloc: allocation");
    }

    pub unsafe fn dealloc(self: &mut NoAlloc, ptr: *mut void, size: usize, align: usize) {}
}
