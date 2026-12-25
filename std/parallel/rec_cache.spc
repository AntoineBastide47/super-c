// Intrusive size-class freelist (`RecList<K>`) caching recycled `call_c` job records (`64 << K`
// bytes, 16-byte aligned) for `std::parallel::blocking`.

pub(package) const CACHE_MIN: usize = 64;
pub(package) const CLASSES: usize = 7;

// Intrusive singly-linked free-list node stored at offset 0 of cached size-class `K` (`CACHE_MIN << K` bytes) blocks.
struct RecNode<const K: usize>
    invariant self.next == null || K < CLASSES && Global::owns(self.next, CACHE_MIN << K, 16)
{
    next: *mut RecNode<K>,
}

// Per-thread or per-pool head of cached reusable coroutine/job record blocks for size class `K`.
pub(package) struct RecList<const K: usize>
    invariant self.head == null || K < CLASSES && Global::owns(self.head, CACHE_MIN << K, 16)
{
    head: *mut RecNode<K>,
}

extend<const K: usize> RecList<K> {
    pub(package) const fn empty() RecList<K> {
        return RecList::<K> { head: null };
    }

    pub(package) const fn take(self: &mut Self) *mut void
        ensures |r| r == null || K < CLASSES && Global::owns(r, CACHE_MIN << K, 16)
    {
        let b = self.head;
        if b != null {
            self.head = unsafe (*b).next;
            unsafe (*b).next = null;
        }
        return b;
    }

    pub(package) const fn give(self: &mut Self, b: *mut void)
        requires K < CLASSES && Global::owns(b, CACHE_MIN << K, 16)
    {
        let n = b as *mut RecNode<K>;
        unsafe *n = RecNode::<K> { next: self.head };
        self.head = n;
    }

    pub(package) fn drain(self: &mut Self) {
        let mut g = Global {};
        let mut b = self.head;
        self.head = null;
        while b != null
            invariant b == null || K < CLASSES && Global::owns(b, CACHE_MIN << K, 16)
        {
            let nx = unsafe (*b).next;
            unsafe g.dealloc(b, CACHE_MIN << K, 16);
            b = nx;
        }
    }
}
