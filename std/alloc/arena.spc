// Monotonic bump allocator over an optional caller buffer and geometrically growing chunks from `A`.
// Chunks start at 4 KiB (or twice the caller buffer) and double up to 64 MiB; allocations bump in
// O(1) amortized time with no per-block header, and reverse-order frees reclaim immediately.
// `Arena` is `Send` when `A` is `Send` and never `Sync`; [`ArenaAlloc`] handles borrow the arena and
// prevent moving, resetting, or freeing it while any handle is live.
import std::alloc::block as blk;
import std::mem::ptr;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

const CHUNK_ALIGN: usize = 2 * sizeof(usize);
const CHUNK_SIZE_INITIAL: usize = 4096;
const CHUNK_SIZE_GROWTH_MAX: usize = 1 << 26;

@always_inline
const fn round_up(p: *mut u8, end: *mut u8, mask: usize) *mut u8
    requires mask < usize::MAX && (mask & mask + 1) == 0 && (p as usize) as int + mask as int <= (end as usize) as int
    ensures |r| (r as usize & mask) == 0 && p as usize <= r as usize && r as usize - p as usize <= mask
{
    return unsafe (p + ((p as usize).wrapping_neg() & mask));
}

// Sentinel non-null `base` prevents null pointers from empty containers from matching the cursor.
struct ArenaState<A: Allocator>
    invariant self.base != null && self.base as usize <= self.cur as usize && self.cur as usize <= self.end as usize && (self.buf_len == 0 || self.buf != null && (self.buf as usize) as int + self.buf_len as int <= usize::MAX as int) && self.max_chunk >= CHUNK_SIZE_INITIAL && self.max_chunk <= CHUNK_SIZE_GROWTH_MAX && self.next_size <= self.max_chunk
{
    cur: *mut u8,
    end: *mut u8,
    base: *mut u8,
    used_closed: usize,
    chunks: Vector<blk::RawBlock<A>, A>,
    spare: Option<blk::RawBlock<A>>,
    buf: *mut u8,
    buf_len: usize,
    reserved: usize,
    next_size: usize,
    max_chunk: usize,
    upstream: A,
}

/// Monotonic bump allocator backed by an optional caller buffer and chunks from upstream `A`.
///
/// Containers allocate through handles returned by [`Arena::allocator`]. Chunks are owned by the
/// arena and returned to `A` when dropped or discarded by [`Arena::reset`].
///
/// ```superc
/// # import std::alloc::arena;
/// # fn main() i32 {
/// let a = arena::Arena::<Global>::new();
/// let mut v = Vector::<i32, arena::ArenaAlloc<Global>>::new_in(a.allocator());
/// v.push(10);
/// v.push(20);
/// assert(v.len() == 2);
/// assert(a.bytes_used() >= 8);
/// # return 0;
/// # }
/// ```
pub struct Arena<'b, A: Allocator = Global> {
    state: UnsafeCell<ArenaState<A>>,
}

/// Borrowed `Allocator` handle for an [`Arena`].
///
/// Ownership: each handle borrows the arena for `'a`; the arena cannot be reset, moved, or freed
/// while any handle is live.
@derive(Copy)
pub struct ArenaAlloc<'a, A: Allocator = Global> {
    state: *mut ArenaState<A>,
}

const fn empty_region() *mut u8
    ensures |r| r != null
{
    return ptr::from_addr_mut::<u8>(CHUNK_ALIGN);
}

const fn grown(n: usize, max_chunk: usize) usize
    requires max_chunk >= CHUNK_SIZE_INITIAL && max_chunk <= CHUNK_SIZE_GROWTH_MAX
    ensures |r| r <= max_chunk
{
    if n >= max_chunk / 2 {
        return max_chunk;
    }
    return n * 2;
}

extend<A: Allocator> ArenaState<A> {
    const fn new(buf: *mut u8, buf_len: usize, max_chunk_in: usize, upstream: A) ArenaState<A>
        requires buf_len == 0 || buf != null && (buf as usize) as int + buf_len as int <= usize::MAX as int
    {
        let mut max_chunk = max_chunk_in;
        if max_chunk < CHUNK_SIZE_INITIAL {
            max_chunk = CHUNK_SIZE_INITIAL;
        }
        if max_chunk > CHUNK_SIZE_GROWTH_MAX {
            max_chunk = CHUNK_SIZE_GROWTH_MAX;
        }
        let mut next_size = grown(buf_len, max_chunk);
        if next_size < CHUNK_SIZE_INITIAL {
            next_size = CHUNK_SIZE_INITIAL;
        }
        let mut s = ArenaState::<A> {
            cur: empty_region(),
            end: empty_region(),
            base: empty_region(),
            used_closed: 0,
            chunks: Vector::<blk::RawBlock<A>, A>::new_in(upstream),
            spare: Option::<blk::RawBlock<A>>::none(),
            buf: buf,
            buf_len: buf_len,
            reserved: 0,
            next_size: next_size,
            max_chunk: max_chunk,
            upstream: upstream,
        };
        s.restart();
        return s;
    }

    const fn restart(self: &mut Self)
        ensures self.base == self.cur && self.cur as usize <= self.end as usize && self.used_closed == 0
        ensures self.chunks.view().len() == old(self.chunks.view().len())
    {
        let mut base = empty_region();
        let mut end = base;
        if self.buf_len != 0 {
            base = self.buf;
            end = unsafe (self.buf + self.buf_len);
        }
        self.base = base;
        self.end = end;
        self.cur = base;
        self.used_closed = 0;
    }

    @always_inline
    unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        panics if size as int + align as int + CHUNK_ALIGN as int > isize::MAX as int || self.used_closed as int + (self.cur as usize - self.base as usize) as int > usize::MAX as int || self.reserved as int + CHUNK_SIZE_GROWTH_MAX as int + size as int + align as int + CHUNK_ALIGN as int > usize::MAX as int || self.chunks.view().len() + 1 > Vector::<
            blk::RawBlock<A>,
            A
        >::max_len()
        ensures |r| r != null && (r as usize & align - 1) == 0
    {
        let at = self.cur as usize;
        let pad = at.wrapping_neg() & align - 1;
        let avail = self.end as usize - at;
        if likely(pad <= avail && size <= avail - pad) {
            let p = self.cur + pad;
            self.cur = p + size;
            return p;
        }
        return self.alloc_slow(size, align);
    }

    @noinline
    unsafe fn alloc_slow(self: &mut Self, size: usize, align: usize) *mut void
        requires size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0
        panics if size as int + align as int + CHUNK_ALIGN as int > isize::MAX as int || self.used_closed as int + (self.cur as usize - self.base as usize) as int > usize::MAX as int || self.reserved as int + CHUNK_SIZE_GROWTH_MAX as int + size as int + align as int + CHUNK_ALIGN as int > usize::MAX as int || self.chunks.view().len() + 1 > Vector::<
            blk::RawBlock<A>,
            A
        >::max_len()
        ensures |r| r != null && (r as usize & align - 1) == 0
    {
        if size == 0 {
            return ptr::from_addr_mut::<void>(align);
        }
        let pad_max = align - 1;
        let limit = isize::MAX as usize;
        if pad_max > limit || size > limit - pad_max {
            panic("Arena: allocation size overflow");
        }
        self.used_closed += self.cur as usize - self.base as usize;
        self.open_chunk(size + pad_max);
        let p = round_up(self.base, self.end, pad_max);
        self.cur = p + size;
        return p;
    }

    fn open_chunk(self: &mut Self, need: usize)
        requires need != 0 && need as int <= isize::MAX as int
        panics if self.reserved as int + CHUNK_SIZE_GROWTH_MAX as int + need as int > usize::MAX as int || self.chunks.view().len() + 1 > Vector::<
            blk::RawBlock<A>,
            A
        >::max_len()
        ensures self.base == self.cur && (self.base as usize) as int + need as int <= (self.end as usize) as int
        ensures self.used_closed == old(self.used_closed)
    {
        if let Some(c) = self.spare.take() {
            if c.size() >= need {
                self.use_chunk(c);
                return;
            }
            self.spare = Some(c);
        }
        let mut bytes = self.next_size;
        if bytes < need {
            bytes = need;
        }
        let c = blk::RawBlock::<A>::new_in(self.upstream, bytes, CHUNK_ALIGN);
        self.reserved += bytes;
        self.next_size = grown(self.next_size, self.max_chunk);
        self.use_chunk(c);
    }

    fn use_chunk(self: &mut Self, c: blk::RawBlock<A>)
        panics if self.chunks.view().len() + 1 > Vector::<blk::RawBlock<A>, A>::max_len()
        ensures self.base == self.cur && (self.end as usize) as int - (self.base as usize) as int == old(c.size()) as int
        ensures self.used_closed == old(self.used_closed) && self.reserved == old(self.reserved)
    {
        let n = c.size();
        let base = c.ptr();
        let end = unsafe (base + n);
        self.base = base;
        self.end = end;
        self.cur = base;
        self.chunks.push(c);
    }

    @always_inline
    unsafe const fn dealloc(self: &mut Self, ptr: *mut void, size: usize)
        ensures self.base == old(self.base) && self.end == old(self.end)
        ensures self.base as usize <= self.cur as usize && self.cur as usize <= old(self.cur as usize)
    {
        let at = ptr as usize;
        if at <= self.cur as usize && self.cur as usize - at == size && at >= self.base as usize {
            self.cur = ptr as *mut u8;
        }
    }

    unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void
        requires new_size as int <= isize::MAX as int && align != 0 && (align & align - 1) == 0 && (ptr as usize & align - 1) == 0
        panics if new_size as int + align as int + CHUNK_ALIGN as int > isize::MAX as int || self.used_closed as int + (self.cur as usize - self.base as usize) as int > usize::MAX as int || self.reserved as int + CHUNK_SIZE_GROWTH_MAX as int + new_size as int + align as int + CHUNK_ALIGN as int > usize::MAX as int || self.chunks.view().len() + 1 > Vector::<
            blk::RawBlock<A>,
            A
        >::max_len()
        ensures |r| r != null && (r as usize & align - 1) == 0
    {
        let at = ptr as usize;
        if at <= self.cur as usize && self.cur as usize - at == old_size && at >= self.base as usize && new_size <= self.end as usize - at {
            self.cur = ptr as *mut u8 + new_size;
            return ptr;
        }
        if new_size <= old_size && ptr != null {
            return ptr;
        }
        let p = self.alloc(new_size, align);
        if old_size != 0 {
            memcpy(p, ptr, old_size);
        }
        return p;
    }

    fn reset(self: &mut Self)
        ensures self.base == self.cur && self.used_closed == 0 && self.chunks.view().len() == 0
    {
        let mut keep = self.spare.take();
        while let Some(c) = self.chunks.pop() {
            let larger = switch keep.as_ref() {
                Some(k) => c.size() > k.size(),
                None => true,
            };
            if larger {
                keep = Some(c);
            }
        }
        self.reserved = (switch keep.as_ref() {
            Some(k) => k.size(),
            None => 0,
        });
        self.spare = keep;
        self.restart();
    }

    const fn bytes_used(self: &Self) usize
        panics if self.used_closed as int + (self.cur as usize - self.base as usize) as int > usize::MAX as int
        ensures |r| r as int == self.used_closed as int + ((self.cur as usize) as int - (self.base as usize) as int)
    {
        let cur_used = self.cur as usize - self.base as usize;
        if self.used_closed > usize::MAX - cur_used {
            panic("Arena: used byte count overflow");
        }
        return self.used_closed + cur_used;
    }
}

extend<'b, A: Allocator> Arena<'b, A> {
    /// Create an empty arena backed by `upstream` without requesting chunks until the first allocation.
    pub const fn new_in(upstream: A) Arena<'b, A>
        panics if false
    {
        return Arena::<A> {
            state: UnsafeCell::<ArenaState<A>>::new(ArenaState::<A>::new(null, 0, CHUNK_SIZE_GROWTH_MAX, upstream)),
        };
    }

    /// Create an empty arena backed by `upstream` whose geometric chunk growth is capped at `max_chunk`
    /// bytes (clamped to `[4 KiB, 64 MiB]`; single allocations larger than `max_chunk` still succeed).
    pub const fn with_max_chunk_in(max_chunk: usize, upstream: A) Arena<'b, A>
        panics if false
    {
        return Arena::<A> {
            state: UnsafeCell::<ArenaState<A>>::new(ArenaState::<A>::new(null, 0, max_chunk, upstream)),
        };
    }

    /// Create an arena that allocates from `buf` first and falls back to `upstream` once `buf` fills.
    ///
    /// Ownership: borrows `buf` for `'b` and never frees it.
    /// Panics: `buf` is non-empty with a null pointer or wraps past `usize::MAX`.
    pub const fn with_buffer_in(buf: []'b mut u8, upstream: A) Arena<'b, A>
        panics if buf.len != 0 && (buf.ptr == null || (buf.ptr as usize) as int + buf.len as int > usize::MAX as int)
    {
        if buf.len != 0 && (buf.ptr == null || buf.ptr as usize > usize::MAX - buf.len) {
            panic("Arena: invalid caller buffer");
        }
        let st = ArenaState::<A>::new(buf.ptr, buf.len, CHUNK_SIZE_GROWTH_MAX, upstream);
        return Arena::<A> { state: UnsafeCell::<ArenaState<A>>::new(st) };
    }

    /// Return a `Copy` [`ArenaAlloc`] handle bound to this arena borrow.
    pub const fn allocator(self: &Self) ArenaAlloc<A>
        panics if false
    {
        return ArenaAlloc::<A> { state: self.state.get() };
    }

    /// Rewind the arena to the caller buffer, keeping the largest chunk as a spare and returning all
    /// other chunks to the upstream allocator.
    ///
    /// Complexity: O(chunks).
    pub fn reset(self: &mut Self) {
        unsafe (*self.state.get()).reset();
    }

    /// Return bytes handed out since construction or the last [`Arena::reset`], including alignment
    /// padding and excluding LIFO-reclaimed bytes.
    ///
    /// Panics: total used bytes overflow `usize`.
    pub const fn bytes_used(self: &Self) usize
        panics if true
    {
        return self.state.get_ref().bytes_used();
    }

    /// Return total bytes currently available without requesting new chunks (caller buffer plus held
    /// chunks).
    pub const fn bytes_reserved(self: &Self) usize
        panics if true
    {
        let st = self.state.get_ref();
        return st.reserved + st.buf_len;
    }
}

extend<'b, A: Allocator + Default> Arena<'b, A> {
    /// Create an empty arena over a default-constructed upstream allocator.
    pub fn new() Arena<'b, A>
        panics if false
    {
        return Arena::<A>::new_in(A::default());
    }

    /// Create an empty arena over a default-constructed upstream allocator with chunk growth capped at
    /// `max_chunk` bytes (clamped to `[4 KiB, 64 MiB]`).
    pub fn with_max_chunk(max_chunk: usize) Arena<'b, A>
        panics if false
    {
        return Arena::<A>::with_max_chunk_in(max_chunk, A::default());
    }

    /// Create an arena over `buf` with a default-constructed upstream allocator.
    ///
    /// Panics: `buf` is non-empty with a null pointer or wraps past `usize::MAX`.
    /// Note: pair with `NoAlloc` to panic instead of touching the heap when `buf` is exhausted.
    pub fn with_buffer(buf: []'b mut u8) Arena<'b, A>
        panics if buf.len != 0 && (buf.ptr == null || (buf.ptr as usize) as int + buf.len as int > usize::MAX as int)
    {
        return Arena::<A>::with_buffer_in(buf, A::default());
    }
}

// Safety: handles are neither Send nor Sync and borrow the arena, so only one thread accesses
// `ArenaState` and no reference outlives a single `Allocator` call.
extend<'a, A: Allocator> ArenaAlloc<'a, A> {
    /// Reclaim the trailing `size` bytes ending at this arena's current bump cursor (no-op if not
    /// at the top of the active chunk).
    @always_inline
    pub unsafe const fn reclaim_tail(self: &mut Self, ptr: *mut void, size: usize) {
        (*self.state).dealloc(ptr, size);
    }
}

extend<'a, A: Allocator> ArenaAlloc<'a, A> as Allocator {
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return ptr != null && align != 0 && (ptr as usize & align - 1) == 0;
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
        (*self.state).dealloc(ptr, size);
    }
}

extend<'b, A: Allocator + Default> Arena<'b, A> as Default {
    pub fn default() Arena<'b, A> {
        return Arena::<A>::new();
    }
}

// Safety: `Arena` owns its chunks and cannot move while any `ArenaAlloc` borrow is live.
unsafe extend<'b, A: Allocator + Send> Arena<'b, A> as Send {}
