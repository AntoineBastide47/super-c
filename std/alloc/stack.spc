// Task-local bump-stack allocator backed by a lazily created 4 GiB virtual address region per
// coroutine or OS thread (`Global` fallback on WebAssembly).
// Pages commit geometrically starting at 64 KiB and decommit when usage falls below a quarter of
// committed space; reverse-order frees reclaim immediately and out-of-order frees mark headers for
// deferred collapse. `Stack` is zero-sized and neither `Send` nor `Sync`.
import sc_runtime;
import std::mem::ptr;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

/// Zero-sized task-local stack allocator handle (neither `Send` nor `Sync`).
///
/// Containers parameterized by `Stack` allocate from the running coroutine's or thread's reserved
/// stack region and cannot cross task boundaries.
@derive(Copy)
pub struct Stack {
    // Zero-length raw pointer array makes `Stack` !Send and !Sync without adding size.
    task_local: [*const u8; 0],
}

extend Stack {
    /// Create a handle to the current task's stack allocator.
    pub const fn new() Stack
        panics if false
    {
        return Stack { task_local: [] };
    }

    /// Return bytes currently held in the calling task's stack region, including 16-byte headers and
    /// alignment padding, or `0` when no region exists or on WebAssembly.
    @platform(!wasm)
    pub fn used() usize
        panics if true
    {
        let r = sc_runtime::sc_rt_stk_get() as *mut Region;
        if r == null {
            return 0;
        }
        return unsafe (*r).top - (r as usize + sizeof(Region));
    }
    /// Return `0` on WebAssembly, where `Stack` delegates directly to `Global`.
    @platform(wasm)
    pub fn used() usize
        ensures |r| r == 0
    {
        return 0;
    }
}

extend Stack as Default {
    pub const fn default() Stack {
        return Stack::new();
    }
}

@platform(!wasm)
extend Stack as Allocator {
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return ptr != null && align != 0 && (ptr as usize & align - 1) == 0 && (ptr as usize & 7) == 0 && ptr as usize >= HDR;
    }

    @always_inline
    pub unsafe fn alloc(self: &mut Stack, size: usize, align: usize) *mut void {
        return (*region()).alloc(size, align);
    }
    @always_inline
    pub unsafe fn realloc(self: &mut Stack, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        return (*region()).realloc(ptr, old_size, new_size, align);
    }
    @always_inline
    pub unsafe fn dealloc(self: &mut Stack, ptr: *mut void, _size: usize, _align: usize) {
        (*region()).dealloc(ptr);
    }
}

@platform(wasm)
extend Stack as Allocator {
    pub spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return Global::owns(ptr, size, align);
    }

    @always_inline
    pub unsafe fn alloc(self: &mut Stack, size: usize, align: usize) *mut void {
        let mut g = Global {};
        return g.alloc(size, align);
    }
    @always_inline
    pub unsafe fn realloc(self: &mut Stack, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        let mut g = Global {};
        return g.realloc(ptr, old_size, new_size, align);
    }
    @always_inline
    pub unsafe fn dealloc(self: &mut Stack, ptr: *mut void, size: usize, align: usize) {
        let mut g = Global {};
        g.dealloc(ptr, size, align);
    }
}

@platform(!wasm)
const REGION_BYTES: usize = 1 << 32;
@platform(!wasm)
const FIRST_COMMIT: usize = 1 << 16;
@platform(!wasm)
const HDR: usize = 2 * sizeof(usize);
@platform(!wasm)
const FREED: usize = 1;

// Region header stored at offset 0 of the reserved virtual range.
// `len` must remain first: `sc_rt_stk_release` reads it to unmap the region on exit.
@platform(!wasm)
struct Region {
    len: usize,
    top: usize,
    last: usize,
    commit: usize,
}

@platform(!wasm)
@always_inline
fn region() *mut Region
    panics if true
    ensures |r| r != null
{
    let r = sc_runtime::sc_rt_stk_get() as *mut Region;
    if likely(r != null) {
        return r;
    }
    return region_new();
}

@platform(!wasm)
@noinline
fn region_new() *mut Region
    panics if true
    ensures |r| r != null
{
    let page = sc_runtime::sc_rt_page_size();
    let first = (FIRST_COMMIT + page - 1) / page * page;
    let p = unsafe sc_runtime::sc_rt_region_reserve(REGION_BYTES);
    if p == null {
        panic("Stack: cannot reserve the address range of a region");
    }
    if !unsafe sc_runtime::sc_rt_region_commit(p, first) {
        panic("Stack: out of memory");
    }
    let r = p as *mut Region;
    let base = p as usize;
    if first < sizeof(Region) || base > usize::MAX - first {
        panic("Stack: invalid region layout");
    }
    unsafe *r = Region { len: REGION_BYTES, top: base + sizeof(Region), last: 0, commit: base + first };
    unsafe sc_runtime::sc_rt_stk_adopt(p);
    return r;
}

@platform(!wasm)
extend Region {
    @always_inline
    unsafe fn alloc(self: &mut Region, size: usize, align: usize) *mut void
        requires align != 0 && (align & align - 1) == 0
        panics if true
        ensures |r| r != null && (r as usize & align - 1) == 0 && (r as usize & 7) == 0 && r as usize >= HDR
    {
        let a = align.max(8);
        let limit = self.limit();
        if unlikely(self.top > limit || limit - self.top < HDR) {
            panic("Stack: the region is full");
        }
        let at = self.top + HDR;
        let pad = at.wrapping_neg() & a - 1;
        if unlikely(pad > limit - at || size > limit - at - pad) {
            panic("Stack: the region is full");
        }
        let p = at + pad;
        let end = p + size;
        if unlikely(end > self.commit) {
            self.grow(end);
        }
        let h = ptr::from_addr_mut::<usize>(p - HDR);
        *h = self.top;
        *(h + 1) = self.last;
        self.last = p;
        self.top = end;
        return ptr::from_addr_mut::<void>(p);
    }

    @always_inline
    unsafe fn dealloc(self: &mut Region, ptr: *mut void)
        requires ptr == null || ptr as usize >= HDR && (ptr as usize & 7) == 0
        panics if true
    {
        let at = ptr as usize;
        if at == 0 {
            return;
        }
        if at == self.last {
            self.pop();
        } else {
            *(ptr::from_addr_mut::<usize>(at - HDR) + 1) |= FREED;
        }
    }

    unsafe fn realloc(self: &mut Region, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void
        requires align != 0 && (align & align - 1) == 0
        requires ptr == null || (ptr as usize & align - 1) == 0 && (ptr as usize & 7) == 0 && ptr as usize >= HDR
        panics if true
        ensures |r| r != null && (r as usize & align - 1) == 0 && (r as usize & 7) == 0 && r as usize >= HDR
    {
        let at = ptr as usize;
        if at == 0 {
            return self.alloc(new_size, align);
        }
        if at == self.last {
            let lim = self.limit();
            if at > lim || new_size > lim - at {
                panic("Stack: the region is full");
            }
            let end = at + new_size;
            if end > self.commit {
                self.grow(end);
            }
            self.top = end;
            if new_size < old_size {
                self.shrunk();
            }
            return ptr;
        }
        if new_size <= old_size {
            return ptr;
        }
        let q = self.alloc(new_size, align);
        memcpy(q, ptr, old_size);
        *(ptr::from_addr_mut::<usize>(at - HDR) + 1) |= FREED;
        return q;
    }

    const fn limit(self: &Region) usize
        panics if (self as *const Region) as usize > usize::MAX - self.len
        ensures |r| r as int == ((self as *const Region) as usize) as int + self.len as int
    {
        let base = (self as *const Region) as usize;
        if base > usize::MAX - self.len {
            panic("Stack: region address overflow");
        }
        return base + self.len;
    }

    fn pop(self: &mut Region)
        requires self.last != 0
        panics if true
    {
        loop {
            let h = (self.last - HDR) as *const usize;
            let prev_top = unsafe *h;
            let prev_last = unsafe *(h + 1) & ~FREED;
            if prev_top > self.commit || prev_last != 0 && ((prev_last & 7) != 0 || prev_last < HDR || prev_last > prev_top) {
                panic("Stack: corrupt block header");
            }
            self.top = prev_top;
            self.last = prev_last;
            if self.last == 0 || (unsafe *((self.last - HDR) as *const usize + 1) & FREED) == 0 {
                self.shrunk();
                return;
            }
        }
    }

    @always_inline
    fn shrunk(self: &mut Region)
        panics if true
    {
        let base = (self as *mut Region) as usize;
        let used = (self.top - base).max(FIRST_COMMIT);
        if unlikely(self.commit - base > 4 * used) {
            self.trim(used);
        }
    }

    @noinline
    fn trim(self: &mut Region, used: usize)
        panics if true
    {
        let base = (self as *mut Region) as usize;
        let page = sc_runtime::sc_rt_page_size();
        let keep = (2 * used + page - 1) / page * page;
        if base > usize::MAX - keep || base + keep < self.top || base + keep > self.commit {
            return;
        }
        unsafe sc_runtime::sc_rt_region_decommit(ptr::from_addr_mut::<void>(base + keep), self.commit - base - keep);
        self.commit = base + keep;
    }

    @noinline
    fn grow(self: &mut Region, end: usize)
        panics if true
        ensures self.commit >= end
    {
        let base = (self as *mut Region) as usize;
        let page = sc_runtime::sc_rt_page_size();
        let have = self.commit - base;
        let mut want = if have > self.len / 2 {
            self.len
        } else {
            have * 2
        };
        if want < end - base {
            want = (end - base + page - 1) / page * page;
        }
        if base > usize::MAX - want || base + want < end {
            panic("Stack: out of memory");
        }
        if !unsafe sc_runtime::sc_rt_region_commit(ptr::from_addr_mut::<void>(self.commit), want - have) {
            panic("Stack: out of memory");
        }
        self.commit = base + want;
    }
}
