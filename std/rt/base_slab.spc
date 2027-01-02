// Slab allocator core metadata, OS memory mapping, radix directory, and per-thread heap lifecycle.

extern "C" {
    @import("__sc_atomic_load_i32")
    fn atomic_load_i32(p: *const i32, mo: i32) i32;
    @import("__sc_atomic_store_i32")
    fn atomic_store_i32(p: *mut i32, v: i32, mo: i32);
    @import("__sc_atomic_swap_i32")
    fn atomic_swap_i32(p: *mut i32, v: i32, mo: i32) i32;
    @import("__sc_atomic_cas_i32")
    fn atomic_cas_i32(p: *mut i32, expected: i32, desired: i32, weak: bool, so: i32, fo: i32) bool;
    @import("__sc_atomic_load_u32")
    fn atomic_load_u32(p: *const u32, mo: i32) u32;
    @import("__sc_atomic_store_u32")
    fn atomic_store_u32(p: *mut u32, v: u32, mo: i32);
    @import("__sc_atomic_load_usize")
    fn atomic_load_usize(p: *const usize, mo: i32) usize;
    @import("__sc_atomic_store_usize")
    fn atomic_store_usize(p: *mut usize, v: usize, mo: i32);
    @import("__sc_atomic_swap_usize")
    fn atomic_swap_usize(p: *mut usize, v: usize, mo: i32) usize;
    @import("__sc_atomic_cas_usize")
    fn atomic_cas_usize(p: *mut usize, expected: usize, desired: usize, weak: bool, so: i32, fo: i32) bool;
}

const RELAXED: i32 = 0;
const ACQUIRE: i32 = 1;
const RELEASE: i32 = 2;
const ACQ_REL: i32 = 3;

@platform(linux | android)
extern "C" "stdlib.h" {
    @import("getenv")
    fn c_getenv(name: *const char) *const char;
}

@platform(macos | ios | linux | android)
extern "C" "sys/mman.h" {
    fn mmap(addr: *mut void, len: usize, prot: i32, flags: i32, fd: i32, off: i64) *mut void;
    fn munmap(addr: *mut void, len: usize) i32;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_PRIVATE: i32 = 2;
    @platform(linux | android)
    @import("MAP_ANONYMOUS")
    const MAP_ANON: i32 = 0x20;
}
@platform(macos | ios)
const MAP_ANON: i32 = 0x1000;
@platform(macos | ios)
pub(package) const MAP_FIXED: i32 = 0x0010;

@platform(macos | ios | linux | android)
extern "C" {
    fn madvise(addr: *mut void, len: usize, advice: i32) i32;
}

@platform(windows)
extern "C" "windows.h" {
    fn VirtualAlloc(addr: *mut void, size: usize, kind: u32, protect: u32) *mut void;
    fn VirtualFree(addr: *mut void, size: usize, kind: u32) i32;
    const MEM_COMMIT: u32 = 0x1000;
    const MEM_RESERVE: u32 = 0x2000;
    const MEM_DECOMMIT: u32 = 0x4000;
    const MEM_RELEASE: u32 = 0x8000;
    const PAGE_READWRITE: u32 = 4;
}

@platform(macos | ios | linux | android)
fn slab_os_alloc_pages(n: usize) *mut void {
    let p = unsafe mmap(null, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    return if p as isize == -1 {
        null
    } else {
        p
    };
}

@platform(windows)
fn slab_os_alloc_pages(n: usize) *mut void {
    return unsafe VirtualAlloc(null, n, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
}

// Bit-cast union converting between integer virtual addresses and raw mutable pointers.
pub(package) union AddrPtr<T> {
    pub(package) a: usize,
    pub(package) p: *mut T,
}

pub(package) const fn addr_mut<T>(a: usize) *mut T {
    let u = AddrPtr::<T> { a: a };
    return u.p;
}
@platform(macos | ios)
pub(package) const MADV_FREE_REUSABLE: i32 = 7;
@platform(macos | ios)
const MADV_FREE_REUSE: i32 = 8;
@platform(linux | android)
pub(package) const MADV_DONTNEED: i32 = 4;
@platform(linux | android)
pub(package) const MADV_HUGEPAGE: i32 = 14;
@platform(linux | android)
pub(package) const THP_SIZE: usize = 2097152;
@platform(linux | android)
pub(package) const THP_MASK: usize = THP_SIZE - 1;
@platform(linux | android)
static mut THP_STATE: i32 = 0;

@platform(linux | android)
pub(package) fn thp_enabled() bool {
    let s = unsafe atomic_load_i32(&mut THP_STATE, RELAXED);
    if s != 0 {
        return s > 0;
    }
    let v = unsafe c_getenv("SC_NO_THP");
    let on = v == null || unsafe *v == '\0' || unsafe *v == '0';
    unsafe atomic_store_i32(
        &mut THP_STATE,
        if on {
            1
        } else {
            -1
        },
        RELAXED,
    );
    return on;
}

const SLAB_SHIFT: usize = 16;
pub(package) const SLAB_SIZE: usize = 65536;
pub(package) const SLAB_MASK: usize = 65535;
const SLAB_HDR_SIZE: usize = 256;
pub(package) const SLAB_DIRECT_MAX: usize = 1024;
const SLAB_DIRECT_LEN: usize = 65;
pub(package) const SLAB_MAX_BLOCK: usize = 32640;
pub(package) const SLAB_ALIGN_MAX_BLOCK: usize = 16384;
pub(package) const MED_MAX_BLOCK: usize = 65536;
pub(package) const SLAB_MAX_ALIGN: usize = 4096;
pub(package) const SLAB_CLASSES: usize = 42;
pub(package) const LK_CACHE_MARK: usize = 0x5ca1ab1e;
const USIZE_TOP_BIT: usize = sizeof(usize) * 8 - 1;

@platform(macos | ios | linux | android | windows)
const ARENA_SLABS: usize = 64;
@platform(macos | ios | linux | android | windows)
pub(package) const ARENA_SIZE: usize = 4194304;
@platform(macos | ios | linux | android | windows)
const ARENA_SENTINEL: usize = 0usize.wrapping_sub(ARENA_SIZE);
@platform(macos | ios | linux | android | windows)
pub(package) const SLAB_FULL_FLAG: u32 = 0x80000000;
@platform(macos | ios | linux | android | windows)
const HEAP_EMPTY_MIN: usize = 16;
@platform(macos | ios | linux | android | windows)
const HEAP_EMPTY_MAX: usize = 64;
@platform(macos | ios | linux | android | windows)
pub(package) const HEAP_MED_MAX: usize = 16;
@platform(macos | ios | linux | android | windows)
const GLOBAL_WARM_MAX: usize = 256;
@platform(macos | ios | linux | android | windows)
pub(package) const SLAB_TRANSFER_BATCH: usize = 8;
@platform(macos | ios | linux | android | windows)
const REMOTE_BATCH_MAX: u32 = 32;
@platform(macos | ios | linux | android | windows)
const SLAB_RADIX_TOP: usize = 65536;
@platform(macos | ios | linux | android | windows)
const SLAB_RADIX_LEAF_BYTES: usize = 8192;

@platform(macos | ios | linux | android | windows)
pub(package) const SLAB_ACTIVE: u8 = 0;
@platform(macos | ios | linux | android | windows)
pub(package) const SLAB_FULL: u8 = 1;
@platform(macos | ios | linux | android | windows)
const SLAB_ABANDONED: u8 = 2;
@platform(macos | ios | linux | android | windows)
const SLAB_EMPTY: u8 = 3;

@platform(macos | ios | linux | android | windows)
pub(package) const RS_NORMAL: usize = 0;
@platform(macos | ios | linux | android | windows)
pub(package) const RS_DELAYED: usize = 1;
@platform(macos | ios | linux | android | windows)
const RS_ABANDONED: usize = 2;
@platform(macos | ios | linux | android | windows)
pub(package) const RS_MASK: usize = 3;

static_assert(SLAB_MAX_BLOCK == 32640, "size-class formulas assume a 32640-byte ceiling");
static_assert(SLAB_CLASSES == slab_class(SLAB_MAX_BLOCK) + 1, "one class per size up to SLAB_MAX_BLOCK");
static_assert(slab_class(0) == 0 && slab_class(16) == 0 && slab_class(17) == 1 && slab_class(256) == 15, "small class boundaries");
static_assert(slab_class(257) == 16 && slab_class(320) == 16 && slab_class(321) == 17 && slab_class(512) == 19, "mid class boundaries");
static_assert(slab_class(1024) == 23 && slab_class(2048) == 27 && slab_class(4096) == 31 && slab_class(8192) == 35 && slab_class(
    16384,
) == 39 && slab_class(21760) == 40 && slab_class(32640) == 41, "large class boundaries");
static_assert(slab_class_size(0) == 16 && slab_class_size(3) == 64 && slab_class_size(15) == 256, "small classes");
static_assert(slab_class_size(31) == 4096 && slab_class_size(35) == 8192 && slab_class_size(39) == 16384 && slab_class_size(
    40,
) == 21760 && slab_class_size(41) == 32640, "large slab classes");
pub(package) const fn slab_class(n0: usize) usize {
    if n0 <= 256 {
        return if n0 == 0 {
            0
        } else {
            n0.wrapping_sub(1) >> 4
        };
    }
    if n0 > 16384 {
        return if n0 <= 21760 {
            40
        } else {
            41
        };
    }
    let x = n0.wrapping_sub(1);
    let b = USIZE_TOP_BIT.wrapping_sub(x.leading_zeros());
    return (b.wrapping_sub(5) << 2).wrapping_add(x >> b.wrapping_sub(2));
}

const fn slab_class_size(k: usize) usize {
    if k < 16 {
        return k + 1 << 4;
    }
    if k >= 40 {
        return if k == 40 {
            21760
        } else {
            32640
        };
    }
    let grp = k - 16 >> 2;
    let sub = (k - 16 & 3) + 1;
    return (256usize << grp) + (sub << 6 + grp);
}

@platform(macos | ios | linux | android | windows)
pub(package) const fn slab_class_aligned(n: usize, align: usize) usize {
    let m = if n > align {
        n
    } else {
        align
    };
    if m <= 32 {
        return 1;
    }
    if m <= 64 {
        return 3;
    }
    if m <= 128 {
        return 7;
    }
    if m <= 256 {
        return 15;
    }
    if m <= 512 {
        return 19;
    }
    if m <= 1024 {
        return 23;
    }
    if m <= 2048 {
        return 27;
    }
    if m <= 4096 {
        return 31;
    }
    if m <= 8192 {
        return 35;
    }
    return 39;
}

@platform(macos | ios | linux | android | windows)
const fn slab_block_start(bs: usize) usize {
    if (bs & bs - 1) == 0 && bs > SLAB_HDR_SIZE {
        return bs;
    }
    return SLAB_HDR_SIZE;
}

// Descriptor for a 64-slab virtual arena reserved from the OS (`ARENA_SIZE` bytes).
// Bitmaps are protected by `SLAB_ARENA_LOCK`; bit `i` corresponds to slab `base + i * SLAB_SIZE`.
@platform(macos | ios | linux | android | windows)
pub(package) struct ScArena {
    pub base: *mut u8,
    pub next: *mut ScArena,
    // Bitmask of slabs currently available for acquisition.
    pub free_mask: u64,
    // Bitmask of slabs whose backing pages are currently OS-committed.
    pub committed_mask: u64,
    // Bitmask of slabs committed at least once (used to choose `MADV_WILLNEED` vs fresh commit).
    pub ever_used_mask: u64,
}

// 256-byte header residing at the start of every aligned `SLAB_SIZE` slab.
// Owner-local fields sit on the first cache line; `remote_free` is isolated on the second
// cache line to avoid false sharing with cross-thread lock-free frees.
@platform(macos | ios | linux | android | windows)
@ordered
pub(package) struct ScSlab {
    pub local_free: *mut void,
    pub bump_cur: *mut u8,
    pub bump_end: *mut u8,
    // Owning `ScHeap` pointer; tagged/cleared on thread exit for orphaned slabs.
    pub owner_raw: usize,
    pub used: u32,
    pub block_size: u16,
    pub capacity: u16,
    pub class_idx: u16,
    pub arena_idx: u8,
    // Lifecycle tag (`SLAB_ACTIVE`, `SLAB_FULL`, `SLAB_EMPTY`, `SLAB_MED`, etc.).
    pub state: u8,
    pub pad0: u32,
    pub next: *mut ScSlab,
    pub prev: *mut ScSlab,
    pub pad_cl0: [u64; 8],
    // Lock-free Treiber stack head of cross-thread frees (packed pointer + state bits).
    pub remote_free: usize,
    pub arena: *mut ScArena,
    pub pad_cl1: [u64; 14],
}

@platform(macos | ios | linux | android | windows)
static_assert(sizeof(ScSlab) == SLAB_HDR_SIZE, "ScSlab header must occupy exactly 256 bytes");

// Thread-local allocator heap owning active/full slab lists, direct small-size lookup cache,
// and an isolated `delayed_free` MPSC stack on its own 128-byte cache line for cross-thread frees.
@platform(macos | ios | linux | android | windows)
@ordered
pub(package) struct ScHeap {
    // Small cache of recently seen arena base addresses for fast ownership checks.
    pub arena_bases: [usize; 4],
    // Snapshot of `SLAB_UNMAP_GEN.val` matching `arena_bases`; invalidates stale VAs after unmap.
    pub arena_gen: usize,
    // O(1) lookup table from small word-size index (0..=64) to active slab.
    pub direct: [*mut ScSlab; 65],
    // Buffered cross-thread free batch waiting to flush to a single remote slab.
    pub remote_slab: *mut ScSlab,
    pub remote_head: *mut void,
    pub remote_tail: *mut void,
    pub remote_cnt: u32,
    // Leaf spinlock guarding cross-thread trim access to `remote_*`, `med_*`, and `empty_*`.
    pub cache_lock: i32,
    // Thread-local free list of medium (64 KiB) blocks.
    pub med_head: *mut void,
    pub med_n: usize,
    // Thread-local cache of empty slabs awaiting reuse or global return.
    pub empty_head: *mut ScSlab,
    pub empty_n: usize,
    pub next_retired: *mut ScHeap,
    pub next_all: *mut ScHeap,
    pub trim_epoch: usize,
    pub live_slabs: u32,
    pub peak_slabs: u32,
    pub active: [*mut ScSlab; 42],
    pub full: [*mut ScSlab; 42],
    pub pad_line: [u64; 10],
    // Atomic MPSC head of blocks freed remotely while their slab was full.
    pub delayed_free: usize,
    pub pad_tail: [u64; 15],
}

@platform(macos | ios | linux | android | windows)
static_assert(sizeof(ScHeap) == 1536, "ScHeap must align delayed_free on a 128-byte boundary");

@platform(macos | ios | linux | android | windows)
static mut EMPTY_SLAB: ScSlab = ScSlab {
    local_free: null,
    bump_cur: null,
    bump_end: null,
    owner_raw: 0,
    used: 0,
    block_size: 0,
    capacity: 0,
    class_idx: 0,
    arena_idx: 0,
    state: SLAB_EMPTY,
    pad0: 0,
    next: null,
    prev: null,
    pad_cl0: [0u64; 8],
    remote_free: 0,
    arena: null,
    pad_cl1: [0u64; 14],
};

@platform(macos | ios | linux | android | windows)
@thread_local
pub(package) static mut SLAB_HEAP: *mut ScHeap = null;
@platform(macos | ios | linux | android | windows)
@thread_local
static mut SLAB_EXITING: bool = false;

@platform(macos)
@arch(aarch64)
static mut SLAB_TSD_OFS: usize = 0;

@platform(macos)
@arch(aarch64)
@always_inline
pub(package) fn slab_heap_get() *mut ScHeap {
    let ofs = unsafe atomic_load_usize(&SLAB_TSD_OFS, RELAXED);
    if likely(ofs != 0) {
        let mut raw: usize = 0;
        unsafe {
            asm("mrs %0, tpidrro_el0" : "=r"(raw));
        }
        let base = raw & ~7usize;
        return unsafe *(base.wrapping_add(ofs) as *const *mut ScHeap);
    }
    return null;
}

@platform(macos)
@arch(!aarch64)
@always_inline
pub(package) fn slab_heap_get() *mut ScHeap {
    return unsafe SLAB_HEAP;
}

@platform(ios | linux | android | windows)
@always_inline
pub(package) fn slab_heap_get() *mut ScHeap {
    return unsafe SLAB_HEAP;
}

@platform(macos)
@arch(aarch64)
@noinline
fn slab_tsd_probe(h: *mut ScHeap) {
    if unsafe atomic_load_usize(&SLAB_TSD_OFS, RELAXED) != 0 {
        return;
    }
    let key = unsafe LK_KEY;
    let ofs = key * sizeof(usize);
    if ofs == 0 {
        return;
    }
    let mut raw: usize = 0;
    unsafe {
        asm("mrs %0, tpidrro_el0" : "=r"(raw));
    }
    let base = raw & ~7usize;
    if base == 0 {
        return;
    }
    let slot = (base + ofs) as *const usize;
    if unsafe *slot != h as usize {
        return;
    }
    let probe = h as usize ^ 8usize;
    if unsafe pthread_setspecific(key, addr_mut::<void>(probe)) != 0 {
        let _ = unsafe pthread_setspecific(key, h);
        return;
    }
    let ok = unsafe *slot == probe;
    let _ = unsafe pthread_setspecific(key, h);
    if ok && unsafe *slot == h as usize {
        unsafe atomic_store_usize(&mut SLAB_TSD_OFS, ofs, RELEASE);
    }
}

@platform(macos)
@arch(!aarch64)
fn slab_tsd_probe(_h: *mut ScHeap) {}

@platform(ios | linux | android | windows)
fn slab_tsd_probe(_h: *mut ScHeap) {}

@platform(macos | ios | linux | android | windows)
pub(package) struct UnmapGenLine {
    pad0: [u64; 16],
    pub val: usize,
    pad1: [u64; 15],
}

@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_UNMAP_GEN: UnmapGenLine = UnmapGenLine { pad0: [0u64; 16], val: 1, pad1: [0u64; 15] };
@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_TRIM_EPOCH: usize = 0;

@platform(macos | ios | linux | android | windows)
static mut SLAB_RADIX: usize = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_RADIX_LOCK: i32 = 0;

@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_ARENA_LOCK: i32 = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_ARENAS: usize = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_DEAD_ARENAS: *mut ScArena = null;
@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_WARM_HEAD: *mut ScSlab = null;
@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_WARM_N: usize = 0;

@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_ABANDONED_LOCK: i32 = 0;
@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_ABANDONED_LIST: [*mut ScSlab; 42] = [null as *mut ScSlab; 42];

@platform(macos | ios | linux | android | windows)
static mut SLAB_HEAP_LOCK: i32 = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_RETIRED_HEAPS: *mut ScHeap = null;
@platform(macos | ios | linux | android | windows)
pub(package) static mut SLAB_ALL_HEAPS: usize = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_META_CUR: *mut u8 = null;
@platform(macos | ios | linux | android | windows)
static mut SLAB_META_END: *mut u8 = null;

@platform(macos | ios | linux | android | windows)
static mut LK_KEY_STATE: i32 = 0;

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_lock(l: *mut i32) {
    while unsafe atomic_swap_i32(l, 1, ACQUIRE) != 0 {}
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_unlock(l: *mut i32) {
    unsafe atomic_store_i32(l, 0, RELEASE);
}

@platform(macos | ios | linux | android | windows)
fn slab_meta_alloc(sz: usize) *mut void {
    let aligned = sz + 127 & ~127usize;
    slab_lock(unsafe &mut SLAB_HEAP_LOCK);
    let mut cur = unsafe SLAB_META_CUR;
    let mut end = unsafe SLAB_META_END;
    if cur == null || end as usize - cur as usize < aligned {
        let page = slab_os_alloc_pages(SLAB_SIZE) as *mut u8;
        if page == null {
            slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
            return null;
        }
        cur = page;
        end = unsafe (page + SLAB_SIZE);
        unsafe SLAB_META_END = end;
    }
    unsafe SLAB_META_CUR = unsafe (cur + aligned);
    slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
    return cur;
}

@platform(macos | ios)
fn slab_os_reserve_arena() *mut u8 {
    let raw = unsafe mmap(null, ARENA_SIZE + SLAB_SIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if raw as isize == -1 {
        return null;
    }
    let addr = raw as usize;
    let base = addr + SLAB_MASK & ~SLAB_MASK;
    let head = base - addr;
    if head != 0 {
        unsafe munmap(raw, head);
    }
    let tail = SLAB_SIZE - head;
    if tail != 0 {
        unsafe munmap(addr_mut::<void>(base + ARENA_SIZE), tail);
    }
    return addr_mut::<u8>(base);
}

@platform(linux | android)
fn slab_os_reserve_arena() *mut u8 {
    let use_thp = thp_enabled();
    let pad = if use_thp {
        THP_SIZE
    } else {
        SLAB_SIZE
    };
    let mask = pad - 1;
    let raw = unsafe mmap(null, ARENA_SIZE + pad, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if raw as isize == -1 {
        return null;
    }
    let addr = raw as usize;
    let base = addr + mask & ~mask;
    let head = base - addr;
    if head != 0 {
        unsafe munmap(raw, head);
    }
    let tail = pad - head;
    if tail != 0 {
        unsafe munmap(addr_mut::<void>(base + ARENA_SIZE), tail);
    }
    if use_thp {
        let _ = unsafe madvise(addr_mut::<void>(base), ARENA_SIZE, MADV_HUGEPAGE);
    }
    return addr_mut::<u8>(base);
}

@platform(windows)
fn slab_os_reserve_arena() *mut u8 {
    return (unsafe VirtualAlloc(null, ARENA_SIZE, MEM_RESERVE, PAGE_READWRITE)) as *mut u8;
}

@platform(macos | ios | linux | android)
fn slab_os_release_arena(base: *mut u8) {
    unsafe munmap(base, ARENA_SIZE);
}

@platform(windows)
fn slab_os_release_arena(base: *mut u8) {
    let _ = unsafe VirtualFree(base, 0, MEM_RELEASE);
}

@platform(macos | ios)
fn slab_os_commit(slab: *mut u8, ever_used: bool) bool {
    if ever_used {
        unsafe madvise(slab, SLAB_SIZE, MADV_FREE_REUSE);
    }
    return true;
}

@platform(linux | android)
fn slab_os_commit(_slab: *mut u8, _ever_used: bool) bool {
    return true;
}

@platform(windows)
fn slab_os_commit(slab: *mut u8, _ever_used: bool) bool {
    return unsafe VirtualAlloc(slab, SLAB_SIZE, MEM_COMMIT, PAGE_READWRITE) != null;
}

@platform(macos | ios)
fn slab_os_decommit(slab: *mut u8) {
    unsafe madvise(slab, SLAB_SIZE, MADV_FREE_REUSABLE);
}

@platform(linux | android)
fn slab_os_decommit(slab: *mut u8) {
    unsafe madvise(slab, SLAB_SIZE, MADV_DONTNEED);
}

@platform(windows)
fn slab_os_decommit(slab: *mut u8) {
    let _ = unsafe VirtualFree(slab, SLAB_SIZE, MEM_DECOMMIT);
}

@platform(macos | ios | linux | android | windows)
@always_inline
pub(package) fn slab_is_ours(p: *const void) bool {
    let top_raw = unsafe atomic_load_usize(&SLAB_RADIX, ACQUIRE);
    if top_raw == 0 {
        return false;
    }
    let id = p as usize >> SLAB_SHIFT;
    let hi = id >> 16;
    if hi >= SLAB_RADIX_TOP {
        return false;
    }
    let top = top_raw as *const usize;
    let leaf_raw = unsafe atomic_load_usize(top + hi, ACQUIRE);
    if leaf_raw == 0 {
        return false;
    }
    let lo = id & 65535;
    let leaf = leaf_raw as *const usize;
    let word = unsafe atomic_load_usize(leaf + (lo >> 6), ACQUIRE);
    return (word & 1usize << (lo & 63)) != 0;
}

@platform(wasm)
@always_inline
pub(package) fn slab_is_ours(_p: *const void) bool {
    return false;
}

@platform(macos | ios | linux | android | windows)
fn slab_radix_set(slab: *mut u8) bool {
    let id = slab as usize >> SLAB_SHIFT;
    let hi = id >> 16;
    if hi >= SLAB_RADIX_TOP {
        return false;
    }
    let mut top_raw = unsafe atomic_load_usize(&SLAB_RADIX, ACQUIRE);
    if top_raw == 0 {
        slab_lock(unsafe &mut SLAB_RADIX_LOCK);
        top_raw = unsafe atomic_load_usize(&SLAB_RADIX, RELAXED);
        if top_raw == 0 {
            let mem = slab_os_alloc_pages(SLAB_RADIX_TOP * sizeof(usize));
            if mem == null {
                slab_unlock(unsafe &mut SLAB_RADIX_LOCK);
                return false;
            }
            top_raw = mem as usize;
            unsafe atomic_store_usize(&mut SLAB_RADIX, top_raw, RELEASE);
        }
        slab_unlock(unsafe &mut SLAB_RADIX_LOCK);
    }
    let top = addr_mut::<usize>(top_raw);
    let mut leaf_raw = unsafe atomic_load_usize(top + hi, ACQUIRE);
    if leaf_raw == 0 {
        slab_lock(unsafe &mut SLAB_RADIX_LOCK);
        leaf_raw = unsafe atomic_load_usize(top + hi, RELAXED);
        if leaf_raw == 0 {
            let mem = slab_os_alloc_pages(SLAB_RADIX_LEAF_BYTES);
            if mem == null {
                slab_unlock(unsafe &mut SLAB_RADIX_LOCK);
                return false;
            }
            leaf_raw = mem as usize;
            unsafe atomic_store_usize(top + hi, leaf_raw, RELEASE);
        }
        slab_unlock(unsafe &mut SLAB_RADIX_LOCK);
    }
    let lo = id & 65535;
    let slot = unsafe (addr_mut::<usize>(leaf_raw) + (lo >> 6));
    let bit = 1usize << (lo & 63);
    let mut cur = unsafe atomic_load_usize(slot, RELAXED);
    for _ in 0..1024usize {
        if (cur & bit) != 0 {
            return true;
        }
        if unsafe atomic_cas_usize(slot, cur, cur | bit, false, RELEASE, RELAXED) {
            return true;
        }
        cur = unsafe atomic_load_usize(slot, RELAXED);
    }
    return true;
}

@platform(macos | ios | linux | android | windows)
fn slab_radix_clear(slab: *mut u8) {
    let top_raw = unsafe atomic_load_usize(&SLAB_RADIX, ACQUIRE);
    if top_raw == 0 {
        return;
    }
    let id = slab as usize >> SLAB_SHIFT;
    let hi = id >> 16;
    if hi >= SLAB_RADIX_TOP {
        return;
    }
    let leaf_raw = unsafe atomic_load_usize(top_raw as *const usize + hi, ACQUIRE);
    if leaf_raw == 0 {
        return;
    }
    let lo = id & 65535;
    let slot = unsafe (addr_mut::<usize>(leaf_raw) + (lo >> 6));
    let bit = 1usize << (lo & 63);
    let mut cur = unsafe atomic_load_usize(slot, RELAXED);
    for _ in 0..1024usize {
        if (cur & bit) == 0 {
            return;
        }
        if unsafe atomic_cas_usize(slot, cur, cur & ~bit, false, RELEASE, RELAXED) {
            return;
        }
        cur = unsafe atomic_load_usize(slot, RELAXED);
    }
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_list_push(head: *mut *mut ScSlab, s: *mut ScSlab) {
    let h = unsafe *head;
    unsafe (*s).prev = null;
    unsafe (*s).next = h;
    if h != null {
        unsafe (*h).prev = s;
    }
    unsafe *head = s;
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_list_remove(head: *mut *mut ScSlab, s: *mut ScSlab) {
    let p = unsafe (*s).prev;
    let n = unsafe (*s).next;
    if p != null {
        unsafe (*p).next = n;
    } else {
        unsafe *head = n;
    }
    if n != null {
        unsafe (*n).prev = p;
    }
    unsafe (*s).prev = null;
    unsafe (*s).next = null;
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_arena_cache_invalidate(heap: *mut ScHeap, g: usize) {
    for i in 0..4usize {
        unsafe (*heap).arena_bases[i] = ARENA_SENTINEL;
    }
    unsafe (*heap).arena_gen = g;
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_arena_cache_add(heap: *mut ScHeap, base: usize) {
    let g = unsafe atomic_load_usize(&SLAB_UNMAP_GEN.val, ACQUIRE);
    if unlikely(unsafe (*heap).arena_gen != g) {
        slab_arena_cache_invalidate(heap, g);
    }
    if unsafe (*heap).arena_bases[0] == base {
        return;
    }
    if unsafe (*heap).arena_bases[1] == base {
        unsafe (*heap).arena_bases[1] = unsafe (*heap).arena_bases[0];
        unsafe (*heap).arena_bases[0] = base;
        return;
    }
    if unsafe (*heap).arena_bases[2] == base {
        unsafe (*heap).arena_bases[2] = unsafe (*heap).arena_bases[1];
        unsafe (*heap).arena_bases[1] = unsafe (*heap).arena_bases[0];
        unsafe (*heap).arena_bases[0] = base;
        return;
    }
    unsafe (*heap).arena_bases[3] = unsafe (*heap).arena_bases[2];
    unsafe (*heap).arena_bases[2] = unsafe (*heap).arena_bases[1];
    unsafe (*heap).arena_bases[1] = unsafe (*heap).arena_bases[0];
    unsafe (*heap).arena_bases[0] = base;
}

@platform(macos | ios | linux | android | windows)
fn slab_sync_direct(heap: *mut ScHeap, k: usize) {
    if k >= 24 {
        return;
    }
    let h = unsafe (*heap).active[k];
    let target: *mut ScSlab = if h != null {
        h
    } else {
        unsafe &mut EMPTY_SLAB
    };
    if k == 0 {
        unsafe (*heap).direct[0] = target;
        unsafe (*heap).direct[1] = target;
        return;
    }
    if k < 16 {
        unsafe (*heap).direct[k + 1] = target;
        return;
    }
    let lo = (slab_class_size(k - 1) >> 4) + 1;
    let hi = slab_class_size(k) >> 4;
    for i in lo..=hi {
        unsafe (*heap).direct[i] = target;
    }
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_active_push(heap: *mut ScHeap, k: usize, s: *mut ScSlab) {
    slab_list_push(unsafe &mut (*heap).active[k], s);
    slab_sync_direct(heap, k);
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_active_remove(heap: *mut ScHeap, k: usize, s: *mut ScSlab) {
    slab_list_remove(unsafe &mut (*heap).active[k], s);
    slab_sync_direct(heap, k);
}

// Acquires one committed `SLAB_SIZE` slab from the warm cache, an existing arena, or a
// freshly reserved OS arena. When taking from `SLAB_WARM_HEAD` with a non-null `heap`,
// transfers up to `SLAB_TRANSFER_BATCH - 1` extra warm slabs into `heap`'s local cache.
@platform(macos | ios | linux | android | windows)
pub(package) fn slab_arena_acquire(heap: *mut ScHeap, for_med: bool) *mut ScSlab {
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    // Fast path: pop a batch of already-committed slabs from the global warm list.
    let warm = unsafe SLAB_WARM_HEAD;
    if warm != null {
        let mut cur = unsafe (*warm).next;
        let mut wn = unsafe SLAB_WARM_N - 1;
        unsafe (*warm).next = null;
        let mut extra: *mut ScSlab = null;
        if heap != null {
            let mut take: usize = 1;
            while cur != null && take < SLAB_TRANSFER_BATCH {
                let nxt = unsafe (*cur).next;
                unsafe (*cur).next = extra;
                extra = cur;
                cur = nxt;
                wn -= 1;
                take += 1;
            }
        }
        unsafe SLAB_WARM_HEAD = cur;
        unsafe SLAB_WARM_N = wn;
        slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
        if extra != null {
            if for_med {
                let mut mhead: *mut void = null;
                let mut mtail: *mut void = null;
                let mut mcnt: usize = 0;
                while extra != null {
                    let nxt = unsafe (*extra).next;
                    slab_arena_cache_add(heap, (unsafe (*(*extra).arena).base) as usize);
                    let mp = extra as *mut void;
                    unsafe *(mp as *mut *mut void) = mhead;
                    unsafe *(mp as *mut usize + 1) = mp as usize ^ LK_CACHE_MARK;
                    if mtail == null {
                        mtail = mp;
                    }
                    mhead = mp;
                    mcnt += 1;
                    extra = nxt;
                }
                slab_lock(unsafe &mut (*heap).cache_lock);
                unsafe *(mtail as *mut *mut void) = unsafe (*heap).med_head;
                unsafe (*heap).med_head = mhead;
                unsafe (*heap).med_n += mcnt;
                slab_unlock(unsafe &mut (*heap).cache_lock);
            } else {
                let mut ehead: *mut ScSlab = null;
                let mut etail: *mut ScSlab = null;
                let mut ecnt: usize = 0;
                while extra != null {
                    let nxt = unsafe (*extra).next;
                    unsafe (*extra).state = SLAB_EMPTY;
                    unsafe (*extra).prev = null;
                    unsafe (*extra).next = ehead;
                    if etail == null {
                        etail = extra;
                    }
                    ehead = extra;
                    ecnt += 1;
                    extra = nxt;
                }
                slab_lock(unsafe &mut (*heap).cache_lock);
                unsafe (*etail).next = unsafe (*heap).empty_head;
                unsafe (*heap).empty_head = ehead;
                unsafe (*heap).empty_n += ecnt;
                slab_unlock(unsafe &mut (*heap).cache_lock);
            }
        }
        return warm;
    }
    // Second path: claim a free bit in an existing arena and commit/register it outside the lock.
    let mut a = addr_mut::<ScArena>(unsafe atomic_load_usize(&SLAB_ARENAS, RELAXED));
    while a != null {
        let fm = unsafe (*a).free_mask;
        if fm != 0 {
            let idx = fm.trailing_zeros();
            let bit = 1u64 << idx as u64;
            unsafe (*a).free_mask = fm & ~bit;
            let was_committed = (unsafe (*a).committed_mask & bit) != 0;
            let was_ever = (unsafe (*a).ever_used_mask & bit) != 0;
            unsafe (*a).committed_mask |= bit;
            unsafe (*a).ever_used_mask |= bit;
            let base = unsafe ((*a).base + idx * SLAB_SIZE);
            slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
            if !was_committed && !slab_os_commit(base, was_ever) {
                slab_arena_rollback(a, bit);
                return null;
            }
            if !slab_radix_set(base) {
                slab_os_decommit(base);
                slab_arena_rollback(a, bit);
                return null;
            }
            let s = base as *mut ScSlab;
            unsafe (*s).arena = a;
            unsafe (*s).arena_idx = idx as u8;
            return s;
        }
        a = unsafe (*a).next;
    }
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
    // Slow path: reserve a new OS arena, verify radix-table bounds, commit slot 0, and publish.
    let mem = slab_os_reserve_arena();
    if mem == null {
        return null;
    }
    let hi0 = mem as usize >> SLAB_SHIFT + 16;
    let hi1 = mem as usize + ARENA_SIZE - 1 >> SLAB_SHIFT + 16;
    if hi0 >= SLAB_RADIX_TOP || hi1 >= SLAB_RADIX_TOP {
        slab_os_release_arena(mem);
        return null;
    }
    if !slab_os_commit(mem, false) {
        slab_os_release_arena(mem);
        return null;
    }
    if !slab_radix_set(mem) {
        slab_os_release_arena(mem);
        return null;
    }
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    let mut na = unsafe SLAB_DEAD_ARENAS;
    if na != null {
        unsafe SLAB_DEAD_ARENAS = unsafe (*na).next;
    }
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
    if na == null {
        na = slab_meta_alloc(sizeof(ScArena)) as *mut ScArena;
        if na == null {
            slab_radix_clear(mem);
            slab_os_release_arena(mem);
            return null;
        }
    }
    unsafe {
        (*na).base = mem;
        (*na).free_mask = ~1u64;
        (*na).committed_mask = 1u64;
        (*na).ever_used_mask = 1u64;
    }
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    unsafe (*na).next = addr_mut::<ScArena>(unsafe atomic_load_usize(&SLAB_ARENAS, RELAXED));
    unsafe atomic_store_usize(&mut SLAB_ARENAS, na as usize, RELEASE);
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
    let s = mem as *mut ScSlab;
    unsafe (*s).arena = na;
    unsafe (*s).arena_idx = 0;
    return s;
}

@platform(macos | ios | linux | android | windows)
fn slab_arena_unlink_locked(a: *mut ScArena) *mut u8 {
    let base = unsafe (*a).base;
    if base == null {
        return null;
    }
    let head = addr_mut::<ScArena>(unsafe atomic_load_usize(&SLAB_ARENAS, RELAXED));
    let mut prev: *mut ScArena = null;
    let mut cur = head;
    while cur != null {
        if cur == a {
            let nxt = unsafe (*cur).next;
            if prev == null {
                unsafe atomic_store_usize(&mut SLAB_ARENAS, nxt as usize, RELEASE);
            } else {
                unsafe (*prev).next = nxt;
            }
            break;
        }
        prev = cur;
        cur = unsafe (*cur).next;
    }
    unsafe {
        (*a).base = null;
        (*a).free_mask = 0;
        (*a).committed_mask = 0;
        (*a).ever_used_mask = 0;
        (*a).next = SLAB_DEAD_ARENAS;
        SLAB_DEAD_ARENAS = a;
    }
    let ug = unsafe atomic_load_usize(&SLAB_UNMAP_GEN.val, RELAXED);
    let _ = unsafe atomic_swap_usize(&mut SLAB_UNMAP_GEN.val, ug.wrapping_add(1), ACQ_REL);
    return base;
}

@platform(macos | ios | linux | android | windows)
fn slab_arena_rollback(a: *mut ScArena, bit: u64) {
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    unsafe (*a).committed_mask &= ~bit;
    unsafe (*a).free_mask |= bit;
    let mut unmap_base: *mut u8 = null;
    if unsafe (*a).free_mask == ~0u64 && unsafe (*a).committed_mask == 0 {
        unmap_base = slab_arena_unlink_locked(a);
    }
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
    if unmap_base != null {
        slab_os_release_arena(unmap_base);
    }
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_decommit_now(s: *mut ScSlab) {
    let a = unsafe (*s).arena;
    let idx = unsafe (*s).arena_idx;
    slab_radix_clear(s as *mut u8);
    slab_os_decommit(s as *mut u8);
    slab_arena_rollback(a, 1u64 << idx as u64);
}

@platform(macos | ios | linux | android | windows)
fn slab_return_global_batch(mut cur: *mut ScSlab) {
    let mut decommit: *mut ScSlab = null;
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    let mut wn = unsafe SLAB_WARM_N;
    let mut wh = unsafe SLAB_WARM_HEAD;
    while cur != null {
        let nxt = unsafe (*cur).next;
        if wn < GLOBAL_WARM_MAX {
            unsafe (*cur).next = wh;
            unsafe (*cur).prev = null;
            unsafe (*cur).state = SLAB_EMPTY;
            wh = cur;
            wn += 1;
        } else {
            unsafe (*cur).next = decommit;
            decommit = cur;
        }
        cur = nxt;
    }
    unsafe SLAB_WARM_HEAD = wh;
    unsafe SLAB_WARM_N = wn;
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
    while decommit != null {
        let nxt = unsafe (*decommit).next;
        slab_decommit_now(decommit);
        decommit = nxt;
    }
}

@platform(macos | ios | linux | android | windows)
fn slab_return_global(s: *mut ScSlab) {
    unsafe (*s).next = null;
    slab_return_global_batch(s);
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
pub(package) fn slab_med_release_batch(mut cur: *mut void, warm_ok: bool) {
    if cur == null {
        return;
    }
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    let arenas = addr_mut::<ScArena>(unsafe atomic_load_usize(&SLAB_ARENAS, RELAXED));
    let mut prepared: *mut ScSlab = null;
    while cur != null {
        let nxt = unsafe *(cur as *mut *mut void);
        let pa = cur as usize;
        let mut a = arenas;
        let mut found: *mut ScArena = null;
        let mut idx: usize = 0;
        while a != null {
            let base = (unsafe (*a).base) as usize;
            if pa.wrapping_sub(base) < ARENA_SIZE {
                found = a;
                idx = pa - base >> SLAB_SHIFT;
                break;
            }
            a = unsafe (*a).next;
        }
        if found != null {
            let s = cur as *mut ScSlab;
            unsafe (*s).arena = found;
            unsafe (*s).arena_idx = idx as u8;
            unsafe (*s).next = prepared;
            prepared = s;
        }
        cur = nxt;
    }
    if warm_ok {
        let mut wn = unsafe SLAB_WARM_N;
        let mut wh = unsafe SLAB_WARM_HEAD;
        let mut decommit: *mut ScSlab = null;
        while prepared != null {
            let nxt = unsafe (*prepared).next;
            if wn < GLOBAL_WARM_MAX {
                unsafe (*prepared).next = wh;
                unsafe (*prepared).prev = null;
                unsafe (*prepared).state = SLAB_EMPTY;
                wh = prepared;
                wn += 1;
            } else {
                unsafe (*prepared).next = decommit;
                decommit = prepared;
            }
            prepared = nxt;
        }
        unsafe SLAB_WARM_HEAD = wh;
        unsafe SLAB_WARM_N = wn;
        slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
        while decommit != null {
            let nxt = unsafe (*decommit).next;
            slab_decommit_now(decommit);
            decommit = nxt;
        }
        return;
    }
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
    while prepared != null {
        let nxt = unsafe (*prepared).next;
        slab_decommit_now(prepared);
        prepared = nxt;
    }
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
pub(package) fn slab_med_release_global(p: *mut void, warm_ok: bool) {
    unsafe *(p as *mut *mut void) = null;
    slab_med_release_batch(p, warm_ok);
}

@platform(macos | ios | linux | android | windows)
@always_inline
pub(package) fn heap_slab_inc(heap: *mut ScHeap) {
    let lv = (unsafe (*heap).live_slabs).wrapping_add(1);
    unsafe (*heap).live_slabs = lv;
    if lv > unsafe (*heap).peak_slabs {
        unsafe (*heap).peak_slabs = lv;
    }
}

@platform(macos | ios | linux | android | windows)
@always_inline
pub(package) fn heap_slab_dec(heap: *mut ScHeap) {
    let lv = unsafe (*heap).live_slabs;
    if lv > 0 {
        unsafe (*heap).live_slabs = lv - 1;
    }
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn heap_empty_cap(heap: *mut ScHeap) usize {
    let mut cap = (unsafe (*heap).peak_slabs) as usize >> 3;
    if cap < HEAP_EMPTY_MIN {
        cap = HEAP_EMPTY_MIN;
    } else if cap > HEAP_EMPTY_MAX {
        cap = HEAP_EMPTY_MAX;
    }
    return cap;
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_init_class(s: *mut ScSlab, heap: *mut ScHeap, k: usize) {
    let bs = slab_class_size(k);
    let start = slab_block_start(bs);
    let cap = (SLAB_SIZE - start) / bs;
    let base = s as *mut u8;
    unsafe {
        (*s).local_free = null;
        (*s).bump_cur = base + start;
        (*s).bump_end = base + start + cap * bs;
        (*s).next = null;
        (*s).prev = null;
        (*s).used = 0;
        (*s).capacity = cap as u16;
        (*s).block_size = bs as u16;
        (*s).class_idx = k as u16;
        (*s).state = SLAB_ACTIVE;
        atomic_store_usize(&mut (*s).remote_free, RS_NORMAL, RELEASE);
        atomic_store_usize(&mut (*s).owner_raw, heap as usize, RELEASE);
    }
    heap_slab_inc(heap);
    slab_arena_cache_add(heap, (unsafe (*(*s).arena).base) as usize);
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_drain_remote(s: *mut ScSlab) u32 {
    let raw = unsafe atomic_swap_usize(&mut (*s).remote_free, RS_NORMAL, ACQUIRE);
    let p = addr_mut::<void>(raw & ~RS_MASK);
    if p == null {
        return 0;
    }
    let head = p;
    let mut cnt: u32 = 1;
    let mut tail = p;
    loop {
        let next = unsafe *(tail as *mut *mut void);
        if next == null {
            break;
        }
        tail = next;
        cnt += 1;
    }
    unsafe *(tail as *mut *mut void) = unsafe (*s).local_free;
    unsafe (*s).local_free = head;
    unsafe (*s).used = (unsafe (*s).used).wrapping_sub(cnt);
    return cnt;
}

@platform(macos | ios | linux | android | windows)
@noinline
pub(package) fn slab_remote_free_batch(s: *mut ScSlab, head: *mut void, tail: *mut void, cnt: u32) {
    loop {
        let old = unsafe atomic_load_usize(&(*s).remote_free, RELAXED);
        let st = old & RS_MASK;
        if likely(st == RS_NORMAL) {
            unsafe *(tail as *mut usize) = old;
            if likely(unsafe atomic_cas_usize(&mut (*s).remote_free, old, head as usize, false, RELEASE, RELAXED)) {
                return;
            }
            continue;
        }
        if st == RS_DELAYED {
            let owner_raw = unsafe atomic_load_usize(&(*s).owner_raw, ACQUIRE);
            if owner_raw == 0 {
                continue;
            }
            if unsafe atomic_cas_usize(&mut (*s).remote_free, old, old & ~RS_MASK, false, ACQ_REL, RELAXED) {
                let owner = addr_mut::<ScHeap>(owner_raw);
                loop {
                    let dh = unsafe atomic_load_usize(&(*owner).delayed_free, RELAXED);
                    unsafe *(tail as *mut usize) = dh;
                    if unsafe atomic_cas_usize(&mut (*owner).delayed_free, dh, head as usize, false, RELEASE, RELAXED) {
                        return;
                    }
                }
            }
            continue;
        }
        slab_lock(unsafe &mut SLAB_ABANDONED_LOCK);
        let cur = unsafe atomic_load_usize(&(*s).remote_free, ACQUIRE);
        if (cur & RS_MASK) != RS_ABANDONED {
            slab_unlock(unsafe &mut SLAB_ABANDONED_LOCK);
            continue;
        }
        unsafe *(tail as *mut *mut void) = unsafe (*s).local_free;
        unsafe (*s).local_free = head;
        let u = (unsafe (*s).used).wrapping_sub(cnt);
        unsafe (*s).used = u;
        if u == 0 {
            let k = (unsafe (*s).class_idx) as usize;
            slab_list_remove(unsafe &mut SLAB_ABANDONED_LIST[k], s);
            slab_unlock(unsafe &mut SLAB_ABANDONED_LOCK);
            slab_return_global(s);
            return;
        }
        slab_unlock(unsafe &mut SLAB_ABANDONED_LOCK);
        return;
    }
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_remote_flush(heap: *mut ScHeap) {
    slab_lock(unsafe &mut (*heap).cache_lock);
    let s = unsafe (*heap).remote_slab;
    if s == null {
        slab_unlock(unsafe &mut (*heap).cache_lock);
        return;
    }
    let head = unsafe (*heap).remote_head;
    let tail = unsafe (*heap).remote_tail;
    let cnt = unsafe (*heap).remote_cnt;
    unsafe {
        (*heap).remote_slab = null;
        (*heap).remote_head = null;
        (*heap).remote_tail = null;
        (*heap).remote_cnt = 0;
    }
    slab_unlock(unsafe &mut (*heap).cache_lock);
    slab_remote_free_batch(s, head, tail, cnt);
}

@platform(macos | ios | linux | android | windows)
@noinline
pub(package) fn slab_remote_enqueue(heap: *mut ScHeap, s: *mut ScSlab, p: *mut void) {
    slab_lock(unsafe &mut (*heap).cache_lock);
    let cur_s = unsafe (*heap).remote_slab;
    if likely(cur_s == s) {
        let head = unsafe (*heap).remote_head;
        let cnt = (unsafe (*heap).remote_cnt).wrapping_add(1);
        unsafe *(p as *mut *mut void) = head;
        if likely(cnt < REMOTE_BATCH_MAX) {
            unsafe (*heap).remote_head = p;
            unsafe (*heap).remote_cnt = cnt;
            slab_unlock(unsafe &mut (*heap).cache_lock);
            return;
        }
        let tail = unsafe (*heap).remote_tail;
        unsafe {
            (*heap).remote_slab = null;
            (*heap).remote_head = null;
            (*heap).remote_tail = null;
            (*heap).remote_cnt = 0;
        }
        slab_unlock(unsafe &mut (*heap).cache_lock);
        slab_remote_free_batch(s, p, tail, cnt);
        return;
    }
    if cur_s != null {
        let old_head = unsafe (*heap).remote_head;
        let old_tail = unsafe (*heap).remote_tail;
        let old_cnt = unsafe (*heap).remote_cnt;
        unsafe *(p as *mut *mut void) = null;
        unsafe {
            (*heap).remote_slab = s;
            (*heap).remote_head = p;
            (*heap).remote_tail = p;
            (*heap).remote_cnt = 1;
        }
        slab_unlock(unsafe &mut (*heap).cache_lock);
        slab_remote_free_batch(cur_s, old_head, old_tail, old_cnt);
        return;
    }
    unsafe *(p as *mut *mut void) = null;
    unsafe {
        (*heap).remote_slab = s;
        (*heap).remote_head = p;
        (*heap).remote_tail = p;
        (*heap).remote_cnt = 1;
    }
    slab_unlock(unsafe &mut (*heap).cache_lock);
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
pub(package) fn slab_local_free_cold(heap: *mut ScHeap, s: *mut ScSlab, u0: u32) {
    let k = (unsafe (*s).class_idx) as usize;
    let mut u = u0;
    if (u0 & SLAB_FULL_FLAG) != 0 {
        slab_list_remove(unsafe &mut (*heap).full[k], s);
        unsafe (*s).used = u0 & ~SLAB_FULL_FLAG;
        let _ = slab_drain_remote(s);
        u = unsafe (*s).used;
        if u != 0 {
            unsafe (*s).state = SLAB_ACTIVE;
            slab_active_push(heap, k, s);
            return;
        }
    } else if u == 0 {
        slab_active_remove(heap, k, s);
    } else {
        return;
    }
    heap_slab_dec(heap);
    unsafe atomic_store_usize(&mut (*s).owner_raw, 0, RELEASE);
    unsafe (*s).state = SLAB_EMPTY;
    slab_lock(unsafe &mut (*heap).cache_lock);
    unsafe (*s).next = unsafe (*heap).empty_head;
    unsafe (*s).prev = null;
    unsafe (*heap).empty_head = s;
    let en = unsafe (*heap).empty_n + 1;
    if likely(en <= heap_empty_cap(heap)) {
        unsafe (*heap).empty_n = en;
        slab_unlock(unsafe &mut (*heap).cache_lock);
        return;
    }
    let mut batch: *mut ScSlab = null;
    let mut head = unsafe (*heap).empty_head;
    for _ in 0..SLAB_TRANSFER_BATCH {
        if head == null {
            break;
        }
        let nxt = unsafe (*head).next;
        unsafe (*head).next = batch;
        batch = head;
        head = nxt;
    }
    unsafe (*heap).empty_head = head;
    unsafe (*heap).empty_n = en - SLAB_TRANSFER_BATCH;
    slab_unlock(unsafe &mut (*heap).cache_lock);
    slab_return_global_batch(batch);
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_drain_delayed(heap: *mut ScHeap) {
    let mut p = addr_mut::<void>(unsafe atomic_swap_usize(&mut (*heap).delayed_free, 0, ACQUIRE));
    while p != null {
        let next = unsafe *(p as *mut *mut void);
        let s = addr_mut::<ScSlab>(p as usize & ~SLAB_MASK);
        if unsafe atomic_load_usize(&(*s).owner_raw, RELAXED) == heap as usize {
            unsafe *(p as *mut *mut void) = unsafe (*s).local_free;
            unsafe (*s).local_free = p;
            let u = (unsafe (*s).used).wrapping_sub(1);
            unsafe (*s).used = u;
            if u as i32 <= 0 {
                slab_local_free_cold(heap, s, u);
            }
        } else {
            slab_remote_free_batch(s, p, p, 1);
        }
        p = next;
    }
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_drain_retired() {
    slab_lock(unsafe &mut SLAB_HEAP_LOCK);
    let mut h = unsafe SLAB_RETIRED_HEAPS;
    let mut pending: *mut void = null;
    while h != null {
        let mut p = addr_mut::<void>(unsafe atomic_swap_usize(&mut (*h).delayed_free, 0, ACQUIRE));
        while p != null {
            let next = unsafe *(p as *mut *mut void);
            unsafe *(p as *mut *mut void) = pending;
            pending = p;
            p = next;
        }
        h = unsafe (*h).next_retired;
    }
    slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
    let mut p = pending;
    while p != null {
        let next = unsafe *(p as *mut *mut void);
        let s = addr_mut::<ScSlab>(p as usize & ~SLAB_MASK);
        slab_remote_free_batch(s, p, p, 1);
        p = next;
    }
}

@platform(macos | ios | linux | android | windows)
fn lk_key_ready() bool {
    let mut st = unsafe atomic_load_i32(&LK_KEY_STATE, ACQUIRE);
    if st == 2 {
        return true;
    }
    if st == 0 && unsafe atomic_cas_i32(&mut LK_KEY_STATE, 0, 1, false, ACQUIRE, RELAXED) {
        let ok = lk_key_make();
        let done = if ok {
            2
        } else {
            3
        };
        unsafe atomic_store_i32(&mut LK_KEY_STATE, done, RELEASE);
        return ok;
    }
    for _ in 0..1024usize {
        st = unsafe atomic_load_i32(&LK_KEY_STATE, ACQUIRE);
        if st != 1 {
            return st == 2;
        }
    }
    return false;
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_heap_init() *mut ScHeap {
    if unsafe SLAB_EXITING || !lk_key_ready() {
        return null;
    }
    slab_lock(unsafe &mut SLAB_HEAP_LOCK);
    let mut h = unsafe SLAB_RETIRED_HEAPS;
    let mut is_new = false;
    if h != null {
        unsafe SLAB_RETIRED_HEAPS = unsafe (*h).next_retired;
        unsafe (*h).next_retired = null;
    }
    slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
    if h == null {
        h = slab_meta_alloc(sizeof(ScHeap)) as *mut ScHeap;
        if h == null {
            return null;
        }
        is_new = true;
        unsafe {
            (*h).cache_lock = 0;
            (*h).next_retired = null;
            (*h).next_all = null;
            atomic_store_usize(&mut (*h).delayed_free, 0, RELAXED);
        }
    }
    if !is_new {
        slab_lock(unsafe &mut (*h).cache_lock);
    }
    for i in 0..4usize {
        unsafe (*h).arena_bases[i] = ARENA_SENTINEL;
    }
    unsafe (*h).arena_gen = unsafe atomic_load_usize(&SLAB_UNMAP_GEN.val, ACQUIRE);
    unsafe (*h).trim_epoch = unsafe atomic_load_usize(&SLAB_TRIM_EPOCH, RELAXED);
    let es: *mut ScSlab = unsafe &mut EMPTY_SLAB;
    for i in 0..SLAB_DIRECT_LEN {
        unsafe (*h).direct[i] = es;
    }
    for k in 0..SLAB_CLASSES {
        unsafe (*h).active[k] = null;
        unsafe (*h).full[k] = null;
    }
    unsafe {
        (*h).remote_slab = null;
        (*h).remote_head = null;
        (*h).remote_tail = null;
        (*h).remote_cnt = 0;
        (*h).med_head = null;
        (*h).med_n = 0;
        (*h).empty_head = null;
        (*h).empty_n = 0;
        (*h).live_slabs = 0;
        (*h).peak_slabs = 0;
    }
    if !is_new {
        slab_unlock(unsafe &mut (*h).cache_lock);
    } else {
        slab_lock(unsafe &mut SLAB_HEAP_LOCK);
        unsafe (*h).next_all = addr_mut::<ScHeap>(unsafe atomic_load_usize(&SLAB_ALL_HEAPS, RELAXED));
        unsafe atomic_store_usize(&mut SLAB_ALL_HEAPS, h as usize, RELEASE);
        slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
    }
    if !lk_key_set(h) {
        slab_lock(unsafe &mut SLAB_HEAP_LOCK);
        unsafe (*h).next_retired = unsafe SLAB_RETIRED_HEAPS;
        unsafe SLAB_RETIRED_HEAPS = h;
        slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
        return null;
    }
    unsafe SLAB_HEAP = h;
    slab_tsd_probe(h);
    if unsafe atomic_load_usize(&(*h).delayed_free, RELAXED) != 0 {
        slab_drain_delayed(h);
    }
    return h;
}

@platform(macos | ios | linux | android | windows)
fn slab_abandon_list(head: *mut ScSlab, k: usize) {
    let mut s = head;
    while s != null {
        let next = unsafe (*s).next;
        unsafe (*s).next = null;
        unsafe (*s).prev = null;
        unsafe (*s).used &= ~SLAB_FULL_FLAG;
        let _ = slab_drain_remote(s);
        if unsafe (*s).used == 0 {
            unsafe atomic_store_usize(&mut (*s).owner_raw, 0, RELEASE);
            slab_return_global(s);
        } else {
            slab_lock(unsafe &mut SLAB_ABANDONED_LOCK);
            unsafe atomic_store_usize(&mut (*s).owner_raw, 0, RELEASE);
            let raw = unsafe atomic_swap_usize(&mut (*s).remote_free, RS_ABANDONED, ACQ_REL);
            let mut p = addr_mut::<void>(raw & ~RS_MASK);
            let mut cnt: u32 = 0;
            while p != null {
                let q = unsafe *(p as *mut *mut void);
                unsafe *(p as *mut *mut void) = unsafe (*s).local_free;
                unsafe (*s).local_free = p;
                cnt += 1;
                p = q;
            }
            let u = (unsafe (*s).used).wrapping_sub(cnt);
            unsafe (*s).used = u;
            if u == 0 {
                slab_unlock(unsafe &mut SLAB_ABANDONED_LOCK);
                slab_return_global(s);
            } else {
                unsafe (*s).state = SLAB_ABANDONED;
                slab_list_push(unsafe &mut SLAB_ABANDONED_LIST[k], s);
                slab_unlock(unsafe &mut SLAB_ABANDONED_LOCK);
            }
        }
        s = next;
    }
}

@platform(macos | ios | linux | android | windows)
fn slab_heap_exit(v: *mut void) {
    let h = v as *mut ScHeap;
    if h == null {
        return;
    }
    unsafe SLAB_EXITING = true;
    unsafe SLAB_HEAP = null;
    slab_remote_flush(h);
    slab_drain_delayed(h);
    let es: *mut ScSlab = unsafe &mut EMPTY_SLAB;
    for i in 0..SLAB_DIRECT_LEN {
        unsafe (*h).direct[i] = es;
    }
    for k in 0..SLAB_CLASSES {
        let a = unsafe (*h).active[k];
        let f = unsafe (*h).full[k];
        unsafe (*h).active[k] = null;
        unsafe (*h).full[k] = null;
        if a != null {
            slab_abandon_list(a, k);
        }
        if f != null {
            slab_abandon_list(f, k);
        }
    }
    for i in 0..4usize {
        unsafe (*h).arena_bases[i] = ARENA_SENTINEL;
    }
    slab_lock(unsafe &mut (*h).cache_lock);
    let m = unsafe (*h).med_head;
    unsafe (*h).med_head = null;
    unsafe (*h).med_n = 0;
    let e = unsafe (*h).empty_head;
    unsafe (*h).empty_head = null;
    unsafe (*h).empty_n = 0;
    slab_unlock(unsafe &mut (*h).cache_lock);
    unsafe (*h).live_slabs = 0;
    unsafe (*h).peak_slabs = 0;
    if m != null {
        slab_med_release_batch(m, true);
    }
    if e != null {
        slab_return_global_batch(e);
    }
    slab_lock(unsafe &mut SLAB_HEAP_LOCK);
    unsafe (*h).next_retired = unsafe SLAB_RETIRED_HEAPS;
    unsafe SLAB_RETIRED_HEAPS = h;
    slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
}
@platform(macos | ios)
static mut LK_KEY: usize = 0;
@platform(linux | android)
static mut LK_KEY: u32 = 0;

@platform(macos | ios | linux | android)
extern "C" "pthread.h" {
    @platform(macos | ios)
    fn pthread_key_create(key: *mut usize, destructor: fn(*mut void)) i32;
    @platform(linux | android)
    fn pthread_key_create(key: *mut u32, destructor: fn(*mut void)) i32;
    @platform(macos | ios)
    fn pthread_setspecific(key: usize, value: *const void) i32;
    @platform(linux | android)
    fn pthread_setspecific(key: u32, value: *const void) i32;
}

@platform(macos | ios | linux | android)
fn lk_key_make() bool {
    return unsafe pthread_key_create(&mut LK_KEY, slab_heap_exit) == 0;
}
@platform(macos | ios | linux | android)
fn lk_key_set(v: *mut void) bool {
    return unsafe pthread_setspecific(LK_KEY, v) == 0;
}

@platform(windows)
static mut LK_KEY: u32 = 0;

@platform(windows)
extern "C" "windows.h" {
    fn FlsAlloc(callback: fn(*mut void)) u32;
    fn FlsSetValue(index: u32, value: *mut void) i32;
    const FLS_OUT_OF_INDEXES: u32 = 0xFFFFFFFF;
}

@platform(windows)
fn lk_key_make() bool {
    let i = unsafe FlsAlloc(slab_heap_exit);
    unsafe LK_KEY = i;
    return i != FLS_OUT_OF_INDEXES;
}
@platform(windows)
fn lk_key_set(v: *mut void) bool {
    return unsafe FlsSetValue(LK_KEY, v) != 0;
}

@platform(macos | ios | linux | android | windows)
pub(package) fn slab_core_fork_child_reset() {
    unsafe SLAB_RADIX_LOCK = 0;
    unsafe SLAB_ARENA_LOCK = 0;
    unsafe SLAB_ABANDONED_LOCK = 0;
    unsafe SLAB_HEAP_LOCK = 0;
    unsafe SLAB_WARM_HEAD = null;
    unsafe SLAB_WARM_N = 0;
    unsafe SLAB_RETIRED_HEAPS = null;
    for k in 0..SLAB_CLASSES {
        unsafe SLAB_ABANDONED_LIST[k] = null;
    }
    let mut h = addr_mut::<ScHeap>(unsafe atomic_load_usize(&SLAB_ALL_HEAPS, RELAXED));
    while h != null {
        unsafe (*h).cache_lock = 0;
        h = unsafe (*h).next_all;
    }
}
