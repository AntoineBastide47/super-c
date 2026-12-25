// Thread- and task-safe synchronized size-class pool allocator wrapping `std::alloc::pool::Pool<A>`
// in a task-aware `Mutex`.
// Contended allocations park coroutines instead of blocking OS worker threads; [`SyncPoolAlloc`]
// handles are `Copy`, `Send`, and `Sync` when `A: Send`.
import std::alloc::pool as apool;
import std::parallel::sync;

/// Synchronized size-class allocator shared across threads and tasks via a task-aware `Mutex`.
///
/// Containers allocate through handles returned by [`SyncPool::allocator`].
@no_const
pub struct SyncPool<A: Allocator = Global> {
    pool: sync::Mutex<apool::Pool<A>>,
}

/// Borrowed `Allocator` handle for a [`SyncPool`], `Copy`, `Send`, and `Sync` when `A: Send`.
@no_const
@derive(Copy)
pub struct SyncPoolAlloc<'a, A: Allocator = Global> {
    pool: &'a sync::Mutex<apool::Pool<A>>,
}

extend<A: Allocator> SyncPool<A> {
    /// Create an empty synchronized pool backed by `upstream`.
    pub fn new_in(upstream: A) SyncPool<A> {
        return SyncPool::<A> { pool: sync::Mutex::<apool::Pool<A>>::new(apool::Pool::<A>::new_in(upstream)) };
    }

    /// Return a `Copy` [`SyncPoolAlloc`] handle borrowing this pool.
    pub fn allocator(self: &SyncPool<A>) SyncPoolAlloc<A> {
        return SyncPoolAlloc::<A> { pool: &self.pool };
    }

    /// Return all pooled chunks to `upstream`, invalidating all pooled blocks.
    pub fn release(self: &mut SyncPool<A>) {
        self.pool.get_mut().release();
    }

    /// Return total bytes held in pooled size-class chunks.
    pub fn bytes_reserved(self: &SyncPool<A>) usize {
        let g = self.pool.lock();
        return g.get().bytes_reserved();
    }

    /// Return total bytes of live allocations above the pooled limit forwarded upstream.
    pub fn bytes_unpooled(self: &SyncPool<A>) usize {
        let g = self.pool.lock();
        return g.get().bytes_unpooled();
    }
}

extend<A: Allocator + Default> SyncPool<A> {
    /// Create an empty synchronized pool backed by `A::default()`.
    pub fn new() SyncPool<A> {
        return SyncPool::<A>::new_in(A::default());
    }
}

extend<'a, A: Allocator> SyncPoolAlloc<'a, A> as Allocator {
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return apool::PoolAlloc::<A>::owns(ptr, size, align);
    }

    pub unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void {
        let g = self.pool.lock();
        let mut h = g.get().allocator();
        return h.alloc(size, align);
    }

    pub unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        let g = self.pool.lock();
        let mut h = g.get().allocator();
        return h.realloc(ptr, old_size, new_size, align);
    }

    pub unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) {
        let g = self.pool.lock();
        let mut h = g.get().allocator();
        h.dealloc(ptr, size, align);
    }
}

extend<A: Allocator + Default> SyncPool<A> as Default {
    pub fn default() SyncPool<A> {
        return SyncPool::<A>::new();
    }
}
