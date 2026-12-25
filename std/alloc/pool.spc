// Single-threaded size-class pool allocator over chunks from upstream allocator `A`.
// Requests up to `POOL_BLOCK_SIZE_MAX` (4096 bytes) route to 9 power-of-two intrusive free-list
// classes (16..4096 bytes) with O(1) amortized `alloc`/`dealloc`; larger requests pass directly to
// `A`. `Pool` is `Send` when `A` is `Send` and never `Sync`; [`PoolAlloc`] handles borrow the pool.
import std::alloc::block as blk;
import std::alloc::size_class as cls;
import std::mem::ptr;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

/// Smallest pooled block size in bytes (fits an intrusive free-list pointer).
pub const POOL_BLOCK_SIZE_MIN: usize = cls::BLOCK_SIZE_MIN;
/// Largest pooled block size in bytes; larger sizes or alignments pass through to upstream `A`.
pub const POOL_BLOCK_SIZE_MAX: usize = 4096;
const CLASS_COUNT: usize = cls::CLASS_COUNT;
const CLASS_SHIFT_MIN: usize = 4;
const CHUNK_BYTES_MIN: usize = 1024;
const CHUNK_BYTES_MAX: usize = 65536;
const USIZE_BITS: usize = 8 * sizeof(usize);

static_assert(POOL_BLOCK_SIZE_MIN << CLASS_COUNT - 1 == POOL_BLOCK_SIZE_MAX, "one class per power of two");
static_assert(1 << CLASS_SHIFT_MIN == POOL_BLOCK_SIZE_MIN, "the class index is log2(block size) - 4");

// Interior-mutable state of `Pool<A>`: nine fixed power-of-two size classes (`16 << k` bytes,
// `k = 0..8`), owned backing chunks, byte accounting, and upstream allocator. Unsynchronized.
struct PoolState<A: Allocator> {
    c0: cls::PoolClass<0>,
    c1: cls::PoolClass<1>,
    c2: cls::PoolClass<2>,
    c3: cls::PoolClass<3>,
    c4: cls::PoolClass<4>,
    c5: cls::PoolClass<5>,
    c6: cls::PoolClass<6>,
    c7: cls::PoolClass<7>,
    c8: cls::PoolClass<8>,
    chunks: Vector<blk::RawBlock<A>, A>, // backing slabs freed on `Pool::release` or drop
    reserved: usize, // total bytes allocated in `chunks`
    unpooled: usize, // bytes currently live in pass-through upstream allocations
    upstream: A,
}

/// Unsynchronized size-class allocator backed by upstream `A`.
///
/// Containers allocate through handles returned by [`Pool::allocator`]. Chunks for pooled classes
/// (16 to 4096 bytes) grow geometrically from 1 KiB to 64 KiB and are returned to `A` on drop or
/// [`Pool::release`].
///
/// ```superc
/// # import std::alloc::pool;
/// # fn main() i32 {
/// let p = pool::Pool::<Global>::new();
/// let mut v = Vector::<u64, pool::PoolAlloc<Global>>::new_in(p.allocator());
/// v.push(1);
/// v.push(2);
/// assert(v.len() == 2);
/// assert(p.bytes_reserved() >= 1024);
/// # return 0;
/// # }
/// ```
pub struct Pool<A: Allocator = Global> {
    state: UnsafeCell<PoolState<A>>,
}

/// Borrowed `Allocator` handle for a [`Pool`].
///
/// Ownership: borrows the pool for `'a`; the pool cannot be released, moved, or freed while live.
@derive(Copy)
pub struct PoolAlloc<'a, A: Allocator = Global> {
    state: *mut PoolState<A>,
}

@always_inline
const fn class_index(size: usize, align: usize) usize
    requires size != 0 || align != 0
    ensures |r| r >= CLASS_COUNT || size <= POOL_BLOCK_SIZE_MIN << r && align <= POOL_BLOCK_SIZE_MIN << r
{
    let n = if size > align {
        size
    } else {
        align
    };
    let x = n - 1 | POOL_BLOCK_SIZE_MIN - 1;
    assert x >> 3 != 0 by {};
    return USIZE_BITS - x.leading_zeros() - CLASS_SHIFT_MIN;
}

/// Specification predicate characterizing blocks owned by a [`Pool`] over `A` for `(size, align)`.
pub spec fn pool_owns<A: Allocator>(ptr: *mut void, size: usize, align: usize) bool {
    return if size == 0 {
        ptr != null && align != 0 && (ptr as usize & align - 1) == 0
    } else if class_index(size, align) >= CLASS_COUNT {
        A::owns(ptr, size, align)
    } else {
        ptr != null && (ptr as usize & (POOL_BLOCK_SIZE_MIN << class_index(size, align)) - 1) == 0
    };
}

lemma class_size(i: usize)
    requires i < CLASS_COUNT
    ensures POOL_BLOCK_SIZE_MIN << i >= POOL_BLOCK_SIZE_MIN && POOL_BLOCK_SIZE_MIN << i <= POOL_BLOCK_SIZE_MAX
    ensures (POOL_BLOCK_SIZE_MIN << i & (POOL_BLOCK_SIZE_MIN << i) - 1) == 0
{}

const fn chunk_bytes(i: usize, k: usize) usize
    requires i < CLASS_COUNT
    ensures |r| r >= POOL_BLOCK_SIZE_MIN << i && r <= 2 * CHUNK_BYTES_MAX
{
    let mut n = POOL_BLOCK_SIZE_MIN << i;
    if n < CHUNK_BYTES_MIN {
        n = CHUNK_BYTES_MIN;
    }
    let mut j: usize = 0;
    while j < k && n < CHUNK_BYTES_MAX
        invariant n >= POOL_BLOCK_SIZE_MIN << i && n <= 2 * CHUNK_BYTES_MAX
    {
        n = n * 2;
        j += 1;
    }
    return n;
}

extend<A: Allocator> PoolState<A> {
    @always_inline
    unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        panics if true
        ensures |r| r != null && (r as usize & align - 1) == 0 && pool_owns::<A>(r, size, align)
    {
        let i = class_index(size, align);
        if unlikely(i >= CLASS_COUNT || size == 0) {
            return self.alloc_unpooled(size, align);
        }
        let b = self.take_class(i);
        if likely(b != null) {
            return b;
        }
        return self.refill(i);
    }

    @noinline
    unsafe fn alloc_unpooled(self: &mut Self, size: usize, align: usize) *mut void
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        panics if true
        ensures |r| r != null && (r as usize & align - 1) == 0 && (size == 0 || A::owns(r, size, align))
    {
        if size == 0 {
            return ptr::from_addr_mut::<void>(align);
        }
        self.unpooled += size;
        return self.upstream.alloc(size, align);
    }

    @noinline
    unsafe fn refill(self: &mut Self, i: usize) *mut void
        requires i < CLASS_COUNT
        panics if true
        ensures |r| r != null && (r as usize & (POOL_BLOCK_SIZE_MIN << i) - 1) == 0
    {
        let size = POOL_BLOCK_SIZE_MIN << i;
        class_size(i);
        let k = self.class_chunks(i);
        let bytes = chunk_bytes(i, k);
        let mut up = self.upstream;
        let base = up.alloc(bytes, size) as *mut u8;
        let c = blk::RawBlock::<A>::from_raw(up, base, bytes, size);
        let cur = base + size;
        let end = base + bytes;
        self.chunks.push(c);
        self.reserved += bytes;
        self.carve_class(i, k + 1, cur, end);
        return base;
    }

    @always_inline
    unsafe const fn take_class(self: &mut Self, i: usize) *mut u8
        requires i < CLASS_COUNT
        ensures |r| r == null || (r as usize & (POOL_BLOCK_SIZE_MIN << i) - 1) == 0
    {
        return switch i {
            0 => self.c0.take(),
            1 => self.c1.take(),
            2 => self.c2.take(),
            3 => self.c3.take(),
            4 => self.c4.take(),
            5 => self.c5.take(),
            6 => self.c6.take(),
            7 => self.c7.take(),
            _ => self.c8.take(),
        };
    }

    @always_inline
    unsafe const fn give_class(self: &mut Self, i: usize, p: *mut u8)
        requires i < CLASS_COUNT && p != null && (p as usize & (POOL_BLOCK_SIZE_MIN << i) - 1) == 0
    {
        switch i {
            0 => self.c0.give(p),
            1 => self.c1.give(p),
            2 => self.c2.give(p),
            3 => self.c3.give(p),
            4 => self.c4.give(p),
            5 => self.c5.give(p),
            6 => self.c6.give(p),
            7 => self.c7.give(p),
            _ => self.c8.give(p),
        }
    }

    const fn class_chunks(self: &Self, i: usize) usize
        requires i < CLASS_COUNT
        panics if false
    {
        return switch i {
            0 => self.c0.chunk_count(),
            1 => self.c1.chunk_count(),
            2 => self.c2.chunk_count(),
            3 => self.c3.chunk_count(),
            4 => self.c4.chunk_count(),
            5 => self.c5.chunk_count(),
            6 => self.c6.chunk_count(),
            7 => self.c7.chunk_count(),
            _ => self.c8.chunk_count(),
        };
    }

    const fn carve_class(self: &mut Self, i: usize, count: usize, cur: *mut u8, end: *mut u8)
        requires i < CLASS_COUNT && cur as usize <= end as usize && (cur == end || cur != null && (cur as usize & (POOL_BLOCK_SIZE_MIN << i) - 1) == 0)
    {
        switch i {
            0 => self.c0.carve(count, cur, end),
            1 => self.c1.carve(count, cur, end),
            2 => self.c2.carve(count, cur, end),
            3 => self.c3.carve(count, cur, end),
            4 => self.c4.carve(count, cur, end),
            5 => self.c5.carve(count, cur, end),
            6 => self.c6.carve(count, cur, end),
            7 => self.c7.carve(count, cur, end),
            _ => self.c8.carve(count, cur, end),
        }
    }

    @always_inline
    unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize)
        requires ptr == null && size == 0 || pool_owns::<A>(ptr, size, align)
        panics if true
    {
        if size == 0 {
            return;
        }
        let i = class_index(size, align);
        if unlikely(i >= CLASS_COUNT) {
            self.dealloc_unpooled(ptr, size, align);
            return;
        }
        self.give_class(i, ptr as *mut u8);
    }

    @noinline
    unsafe fn dealloc_unpooled(self: &mut Self, ptr: *mut void, size: usize, align: usize)
        requires size != 0 && class_index(size, align) >= CLASS_COUNT && pool_owns::<A>(ptr, size, align)
        panics if true
    {
        self.unpooled -= size;
        self.upstream.dealloc(ptr, size, align);
    }

    @noinline
    unsafe fn realloc_unpooled(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void
        requires new_size != 0 && new_size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        requires old_size != 0 && class_index(new_size, align) >= CLASS_COUNT && A::owns(ptr, old_size, align)
        panics if true
        ensures |r| r != null && (r as usize & align - 1) == 0 && A::owns(r, new_size, align)
    {
        self.unpooled = self.unpooled - old_size + new_size;
        return self.upstream.realloc(ptr, old_size, new_size, align);
    }

    unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void
        requires new_size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        requires ptr == null && old_size == 0 || pool_owns::<A>(ptr, old_size, align)
        panics if true
        ensures |r| r != null && (r as usize & align - 1) == 0 && pool_owns::<A>(r, new_size, align)
    {
        if old_size != 0 && new_size != 0 && ptr != null {
            let oi = class_index(old_size, align);
            let ni = class_index(new_size, align);
            if oi == ni && oi < CLASS_COUNT {
                return ptr;
            }
            if oi >= CLASS_COUNT && ni >= CLASS_COUNT {
                return self.realloc_unpooled(ptr, old_size, new_size, align);
            }
        }
        let p = self.alloc(new_size, align);
        let n = if old_size < new_size {
            old_size
        } else {
            new_size
        };
        if n != 0 {
            memcpy(p, ptr, n);
        }
        self.dealloc(ptr, old_size, align);
        assert pool_owns::<A>(p, new_size, align) by {};
        return p;
    }

    const fn release(self: &mut Self)
        panics if true
    {
        self.c0 = cls::PoolClass::<0>::empty();
        self.c1 = cls::PoolClass::<1>::empty();
        self.c2 = cls::PoolClass::<2>::empty();
        self.c3 = cls::PoolClass::<3>::empty();
        self.c4 = cls::PoolClass::<4>::empty();
        self.c5 = cls::PoolClass::<5>::empty();
        self.c6 = cls::PoolClass::<6>::empty();
        self.c7 = cls::PoolClass::<7>::empty();
        self.c8 = cls::PoolClass::<8>::empty();
        self.chunks = Vector::<blk::RawBlock<A>, A>::new_in(self.upstream);
        self.reserved = 0;
    }
}

extend<A: Allocator> Pool<A> {
    /// Create an empty pool backed by `upstream` without allocating until the first request.
    pub const fn new_in(upstream: A) Pool<A>
        panics if false
    {
        let st = PoolState::<A> {
            c0: cls::PoolClass::<0>::empty(),
            c1: cls::PoolClass::<1>::empty(),
            c2: cls::PoolClass::<2>::empty(),
            c3: cls::PoolClass::<3>::empty(),
            c4: cls::PoolClass::<4>::empty(),
            c5: cls::PoolClass::<5>::empty(),
            c6: cls::PoolClass::<6>::empty(),
            c7: cls::PoolClass::<7>::empty(),
            c8: cls::PoolClass::<8>::empty(),
            chunks: Vector::<blk::RawBlock<A>, A>::new_in(upstream),
            reserved: 0,
            unpooled: 0,
            upstream: upstream,
        };
        return Pool::<A> { state: UnsafeCell::<PoolState<A>>::new(st) };
    }

    /// Return a `Copy` [`PoolAlloc`] handle bound to this pool borrow.
    pub const fn allocator(self: &Pool<A>) PoolAlloc<A>
        panics if false
    {
        return PoolAlloc::<A> { state: self.state.get() };
    }

    /// Return every pooled chunk to the upstream allocator, invalidating all pooled blocks.
    ///
    /// Complexity: O(chunks). Unpooled blocks are not tracked and remain owned by their callers.
    pub const fn release(self: &mut Pool<A>)
        panics if true
    {
        unsafe (*self.state.get()).release();
    }

    /// Return total bytes held in chunks across all pooled size classes.
    pub const fn bytes_reserved(self: &Pool<A>) usize
        panics if false
    {
        return self.state.get_ref().reserved;
    }

    /// Return total bytes of live allocations above [`POOL_BLOCK_SIZE_MAX`] forwarded upstream.
    pub const fn bytes_unpooled(self: &Pool<A>) usize
        panics if false
    {
        return self.state.get_ref().unpooled;
    }
}

extend<A: Allocator + Default> Pool<A> {
    /// Create an empty pool over a default-constructed upstream allocator.
    pub fn new() Pool<A>
        panics if false
    {
        return Pool::<A>::new_in(A::default());
    }
}

// Safety: handles are neither Send nor Sync and borrow the pool, so only one thread accesses
// `PoolState` and no reference outlives a single `Allocator` call.
extend<'a, A: Allocator> PoolAlloc<'a, A> as Allocator {
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return pool_owns::<A>(ptr, size, align);
    }

    @always_inline
    pub unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void {
        return (*self.state).alloc(size, align);
    }

    @always_inline
    pub unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        return (*self.state).realloc(ptr, old_size, new_size, align);
    }

    @always_inline
    pub unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) {
        (*self.state).dealloc(ptr, size, align);
    }
}

extend<A: Allocator + Default> Pool<A> as Default {
    pub fn default() Pool<A> {
        return Pool::<A>::new();
    }
}

// Safety: `Pool` owns its chunks and cannot move while any `PoolAlloc` borrow is live.
unsafe extend<A: Allocator + Send> Pool<A> as Send {}
