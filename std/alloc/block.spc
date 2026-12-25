// Owned runtime-sized aligned chunk block used internally by `Arena` and `Pool`.
// Storing the block invariant on a dedicated struct lets chunks live inside `Vector` while
// automatically returning memory to allocator `A` on drop.

// Owned aligned memory block released back to `alloc` on drop; `ptr` is non-null and `align`-aligned.
pub(package) struct RawBlock<A: Allocator>
    invariant self.ptr != null && self.size != 0 && self.align != 0 && (self.ptr as usize & self.align - 1) == 0
    invariant A::owns(self.ptr, self.size, self.align)
{
    ptr: *mut u8,
    size: usize,
    align: usize,
    alloc: A,
}

extend<A: Allocator> RawBlock<A> {
    pub(package) fn new_in(alloc: A, size: usize, align: usize) RawBlock<A>
        requires size != 0 && size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        ensures |r| r.size == size && r.align == align
    {
        let mut a = alloc;
        let p = (unsafe a.alloc(size, align)) as *mut u8;
        return RawBlock::<A> { ptr: p, size: size, align: align, alloc: a };
    }

    /// Wrap an existing block allocated by `alloc` so dropping releases it.
    ///
    /// Safety: `ptr` must be a live allocation from `alloc` with `size` and `align`, not freed elsewhere.
    pub(package) unsafe const fn from_raw(alloc: A, ptr: *mut u8, size: usize, align: usize) RawBlock<A>
        requires ptr != null && size != 0 && align != 0 && (ptr as usize & align - 1) == 0
        requires A::owns(ptr, size, align)
    {
        return RawBlock::<A> { ptr: ptr, size: size, align: align, alloc: alloc };
    }

    pub(package) const fn ptr(self: &RawBlock<A>) *mut u8
        ensures |r| r == self.ptr && r != null && (r as usize & self.align - 1) == 0
    {
        return self.ptr;
    }

    pub(package) const fn size(self: &RawBlock<A>) usize
        ensures |r| r == self.size && r != 0
    {
        return self.size;
    }
}

extend<A: Allocator> RawBlock<A> as Free {
    fn free(self: &mut RawBlock<A>) {
        unsafe self.alloc.dealloc(self.ptr, self.size, self.align);
    }
}
