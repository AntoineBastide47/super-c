// Power-of-two size class (`16 << K` bytes) for `std::alloc::pool::Pool`.
// Each class maintains an intrusive singly-linked free list and an uncarved bump range `cur..end`
// over its newest chunk; blocks are aligned to their class size.

pub(package) const BLOCK_SIZE_MIN: usize = 16;
pub(package) const CLASS_COUNT: usize = 9;

// Per-class (`16 << K` bytes) free list and active chunk bump cursor for `Pool`.
// All block pointers on `free` and in `[cur, end)` are aligned to `BLOCK_SIZE_MIN << K`.
pub(package) struct PoolClass<const K: usize>
    invariant self.free == null || K < CLASS_COUNT && (self.free as usize & (BLOCK_SIZE_MIN << K) - 1) == 0
    invariant self.cur as usize <= self.end as usize && (self.cur == self.end || K < CLASS_COUNT && self.cur != null && (self.cur as usize & (BLOCK_SIZE_MIN << K) - 1) == 0)
{
    free: *mut u8, // intrusive singly-linked list of returned blocks (`FreeNode<K>`)
    cur: *mut u8, // next uncarved block address in the newest chunk
    end: *mut u8, // exclusive end of the newest chunk
    chunk_count: usize, // chunks acquired so far, driving geometric chunk-size growth
}

// Intrusive free-list header overlaid onto the first word of a returned class-`K` block.
struct FreeNode<const K: usize>
    invariant self.next == null || K < CLASS_COUNT && (self.next as usize & (BLOCK_SIZE_MIN << K) - 1) == 0
{
    next: *mut u8,
}

extend<const K: usize> PoolClass<K> {
    pub(package) const fn chunk_count(self: &Self) usize
        ensures |r| r == self.chunk_count
    {
        return self.chunk_count;
    }

    pub(package) const fn empty() PoolClass<K>
        ensures |r| r.free == null && r.cur == null && r.end == null && r.chunk_count == 0
    {
        return PoolClass::<K> { free: null, cur: null, end: null, chunk_count: 0 };
    }

    /// Pop the next free or uncarved block of class `K`, or return null if refill is required.
    ///
    /// Safety: every node reachable from `self.free` must point to a valid aligned block of class `K`.
    @always_inline
    pub(package) unsafe const fn take(self: &mut Self) *mut u8
        requires K < CLASS_COUNT
        ensures |r| r == null || (r as usize & (BLOCK_SIZE_MIN << K) - 1) == 0
    {
        let b = self.free;
        if likely(b != null) {
            self.free = (*(b as *mut FreeNode<K>)).next;
            return b;
        }
        let size = BLOCK_SIZE_MIN << K;
        if self.end as usize - self.cur as usize >= size {
            let p = self.cur;
            assert (p as usize & size - 1) == 0 by {};
            self.cur = p + size;
            return p;
        }
        return null;
    }

    /// Push block `p` onto the intrusive free list of class `K`.
    ///
    /// Safety: `p` must be a live, uniquely owned block of `16 << K` bytes aligned to its class size.
    @always_inline
    pub(package) unsafe const fn give(self: &mut Self, p: *mut u8)
        requires K < CLASS_COUNT && p != null && (p as usize & (BLOCK_SIZE_MIN << K) - 1) == 0
    {
        *(p as *mut FreeNode<K>) = FreeNode::<K> { next: self.free };
        self.free = p;
    }

    pub(package) const fn carve(self: &mut Self, count: usize, cur: *mut u8, end: *mut u8)
        requires K < CLASS_COUNT && cur as usize <= end as usize && (cur == end || cur != null && (cur as usize & (BLOCK_SIZE_MIN << K) - 1) == 0)
    {
        self.chunk_count = count;
        self.cur = cur;
        self.end = end;
    }
}
