// Virtual memory reservation, page commitment, protection, paging advice, prefaulting, explicit
// huge pages, and read-only file mapping (`mmap`/`mprotect`/`madvise` on POSIX, `VirtualAlloc` on
// Windows). WASI has a single linear memory and returns `Unsupported` for reservations and advice.

import sc_runtime;
import std::platform::error;
import std::platform::fs;

@platform(macos | ios | linux | android)
extern "C" "sys/mman.h" {
    fn mmap(addr: *mut void, len: usize, prot: i32, flags: i32, fd: i32, off: i64) *mut void;
    fn munmap(addr: *mut void, len: usize) i32;
    fn mprotect(addr: *mut void, len: usize, prot: i32) i32;
    const PROT_NONE: i32 = 0;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_PRIVATE: i32 = 2;
    @platform(linux | android)
    @import("MAP_ANONYMOUS")
    const MAP_ANON: i32 = 0x20;
}

@platform(macos | ios | linux | android)
extern "C" {
    fn madvise(addr: *mut void, len: usize, advice: i32) i32;
}

@platform(macos | ios)
const MAP_ANON: i32 = 0x1000;
@platform(macos | ios)
const VM_FLAGS_SUPERPAGE_SIZE_2MB: i32 = 0x20000;

@platform(linux | android)
const MAP_POPULATE: i32 = 0x8000;
@platform(linux | android)
const MAP_HUGETLB: i32 = 0x40000;
@platform(linux | android)
const MADV_HUGEPAGE: i32 = 14;
@platform(linux | android)
const MADV_NOHUGEPAGE: i32 = 15;

@platform(macos | ios | linux | android)
const MADV_NORMAL: i32 = 0;
@platform(macos | ios | linux | android)
const MADV_RANDOM: i32 = 1;
@platform(macos | ios | linux | android)
const MADV_SEQUENTIAL: i32 = 2;
@platform(macos | ios | linux | android)
const MADV_WILLNEED: i32 = 3;
@platform(macos | ios | linux | android)
const MADV_DONTNEED: i32 = 4;

@platform(macos | ios | linux | android)
const DEFAULT_HUGE_PAGE_SIZE: usize = 2 * 1024 * 1024;

@platform(windows)
extern "C" "windows.h" {
    fn VirtualAlloc(addr: *mut void, size: usize, kind: u32, protect: u32) *mut void;
    fn VirtualFree(addr: *mut void, size: usize, kind: u32) i32;
    fn VirtualProtect(addr: *mut void, size: usize, protect: u32, old: *mut void) i32;
    fn GetLargePageMinimum() usize;
    const MEM_COMMIT: u32 = 0x1000;
    const MEM_RESERVE: u32 = 0x2000;
    const MEM_RELEASE: u32 = 0x8000;
    const MEM_RESET: u32 = 0x80000;
    const MEM_LARGE_PAGES: u32 = 0x20000000;
    const PAGE_NOACCESS: u32 = 1;
    const PAGE_READONLY: u32 = 2;
    const PAGE_READWRITE: u32 = 4;
}

/// Page access permissions applied by [`Mapping::protect`].
@derive(Eq, Format)
pub enum Protection {
    /// No read or write access (`PROT_NONE` / `PAGE_NOACCESS`).
    None,
    /// Read-only access (`PROT_READ` / `PAGE_READONLY`).
    Read,
    /// Read-write access (`PROT_READ | PROT_WRITE` / `PAGE_READWRITE`).
    ReadWrite,
}

/// Virtual memory access pattern or Transparent Huge Page hint for [`advise`] and [`Mapping::advise`].
@derive(Copy, Eq, Format)
pub enum Advice {
    /// Default kernel paging behavior (`MADV_NORMAL`).
    Normal,
    /// Expect sequential reads; increase kernel readahead (`MADV_SEQUENTIAL`).
    Sequential,
    /// Expect random access; suppress kernel readahead (`MADV_RANDOM`).
    Random,
    /// Prefault pages into RAM ahead of access (`MADV_WILLNEED`).
    WillNeed,
    /// Allow the kernel to discard or reclaim pages (`MADV_DONTNEED` / `MEM_RESET`).
    DontNeed,
    /// Enable Transparent Huge Pages for this range (`MADV_HUGEPAGE` on Linux; `Unsupported` elsewhere).
    HugePage,
    /// Disable Transparent Huge Pages for this range (`MADV_NOHUGEPAGE` on Linux; `Unsupported` elsewhere).
    NoHugePage,
}

/// Configuration options for [`reserve_with`].
@derive(Copy, Eq)
pub struct ReserveOptions {
    /// Immediately commit and prefault pages (`MAP_POPULATE` / `MADV_WILLNEED`).
    pub prefault: bool,
    /// Request explicit OS huge pages (`MAP_HUGETLB` / `VM_FLAGS_SUPERPAGE_SIZE_2MB` / `MEM_LARGE_PAGES`).
    pub huge_pages: bool,
}

/// Owned virtual address range (whole pages for anonymous reservations, file length for file maps).
///
/// Ownership: Unmaps and releases the virtual address range when dropped.
@no_const
pub struct Mapping {
    ptr: *mut u8,
    len: usize,
}

/// Returns the host virtual memory page size in bytes (`65536` on WASI).
pub fn page_size() Result<usize, IoError> {
    return Ok(sc_runtime::sc_rt_page_size());
}

/// Returns the explicit OS huge-page size in bytes (`2 MiB` on POSIX).
@platform(macos | ios | linux | android)
pub fn huge_page_size() usize {
    return DEFAULT_HUGE_PAGE_SIZE;
}

/// Returns the explicit OS large-page minimum size via `GetLargePageMinimum()`.
@platform(windows)
pub fn huge_page_size() usize {
    let h = unsafe GetLargePageMinimum();
    return if h > 0 {
        h
    } else {
        2 * 1024 * 1024
    };
}

/// Returns `0` on WASI because explicit huge pages are unsupported.
@platform(wasm)
pub fn huge_page_size() usize {
    return 0;
}

/// Applies kernel paging `advice` to `[ptr, ptr + len)`.
///
/// Errors: Returns `InvalidInput` if `ptr == null` or `len == 0`, or `Unsupported` on targets
/// lacking the requested advice.
///
/// Safety: `[ptr, ptr + len)` must refer to a valid mapped address range.
pub unsafe fn advise(ptr: *mut u8, len: usize, advice: Advice) Result<Unit, IoError> {
    if ptr == null || len == 0 {
        return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Advise));
    }
    return os_advise(ptr, len, advice);
}

@platform(macos | ios)
unsafe fn os_advise(ptr: *mut u8, len: usize, advice: Advice) Result<Unit, IoError> {
    let code = switch advice {
        Normal => MADV_NORMAL,
        Sequential => MADV_SEQUENTIAL,
        Random => MADV_RANDOM,
        WillNeed => MADV_WILLNEED,
        DontNeed => MADV_DONTNEED,
        HugePage | NoHugePage => -1,
    };
    if code < 0 {
        return Err(error::unsupported(IoOp::Advise));
    }
    if madvise(ptr, len, code) != 0 {
        return Err(error::last_error(IoOp::Advise));
    }
    return Ok(Unit {});
}

@platform(linux | android)
unsafe fn os_advise(ptr: *mut u8, len: usize, advice: Advice) Result<Unit, IoError> {
    let code = switch advice {
        Normal => MADV_NORMAL,
        Sequential => MADV_SEQUENTIAL,
        Random => MADV_RANDOM,
        WillNeed => MADV_WILLNEED,
        DontNeed => MADV_DONTNEED,
        HugePage => MADV_HUGEPAGE,
        NoHugePage => MADV_NOHUGEPAGE,
    };
    if madvise(ptr, len, code) != 0 {
        return Err(error::last_error(IoOp::Advise));
    }
    return Ok(Unit {});
}

@platform(windows)
unsafe fn os_advise(ptr: *mut u8, len: usize, advice: Advice) Result<Unit, IoError> {
    switch advice {
        Normal | Sequential | Random | WillNeed => {
            return Ok(Unit {});
        },
        DontNeed => {
            if VirtualAlloc(ptr, len, MEM_RESET, PAGE_READWRITE) == null {
                return Err(error::last_error(IoOp::Advise));
            }
            return Ok(Unit {});
        },
        HugePage | NoHugePage => {
            return Err(error::unsupported(IoOp::Advise));
        },
    }
}

@platform(wasm)
unsafe fn os_advise(_ptr: *mut u8, _len: usize, _advice: Advice) Result<Unit, IoError> {
    return Err(error::unsupported(IoOp::Advise));
}

/// Reserves `len` bytes (rounded up to whole pages) with `Protection::None` and no backing RAM.
///
/// Errors: Returns `InvalidInput` for `len == 0` or OS error on reservation failure.
pub fn reserve(len: usize) Result<Mapping, IoError> {
    let page = sc_runtime::sc_rt_page_size();
    if len == 0 || len > usize::MAX - page {
        return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Reserve));
    }
    let size = (len + page - 1) / page * page;
    let p = os_reserve(size);
    if p == null {
        return Err(reserve_error());
    }
    return Ok(Mapping::adopt(p as *mut u8, size));
}

/// Reserves `len` bytes with optional prefaulting or explicit huge pages via `opts`.
///
/// Immediately commits pages read-write when `opts.prefault` or `opts.huge_pages` is true.
///
/// Errors: Returns `InvalidInput` for `len == 0` or OS error on allocation failure.
pub fn reserve_with(len: usize, opts: ReserveOptions) Result<Mapping, IoError> {
    if !opts.prefault && !opts.huge_pages {
        return reserve(len);
    }
    let gran = if opts.huge_pages {
        let h = huge_page_size();
        if h == 0 {
            return Err(error::unsupported(IoOp::Reserve));
        }
        h
    } else {
        sc_runtime::sc_rt_page_size()
    };
    if len == 0 || len > usize::MAX - gran {
        return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Reserve));
    }
    let size = (len + gran - 1) / gran * gran;
    let p = os_reserve_with(size, opts);
    if p == null {
        return Err(reserve_error());
    }
    return Ok(Mapping::adopt(p as *mut u8, size));
}

/// Reserves and commits `len` bytes backed by explicit OS huge pages.
///
/// Errors: Returns [`IoError`] if huge pages are unavailable or lack process privileges.
pub fn reserve_huge(len: usize) Result<Mapping, IoError> {
    return reserve_with(len, ReserveOptions { prefault: false, huge_pages: true });
}

/// Maps regular file `path` read-only into the process address space (`MAP_PRIVATE`).
///
/// Errors: Returns `InvalidInput` for empty or non-regular files, or OS error on failure.
@platform(macos | ios | linux | android)
pub fn map_file_readonly(path: str) Result<Mapping, IoError> {
    let f = fs::open(path, fs::OpenOptions { read: true })?;
    let md = f.metadata()?;
    if md.kind != fs::FileKind::File || md.size == 0 || md.size > usize::MAX as u64 {
        return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Reserve));
    }
    let len = md.size as usize;
    let p = unsafe mmap(null, len, PROT_READ, MAP_PRIVATE, f.raw(), 0);
    if p as isize == -1 {
        return Err(error::last_error(IoOp::Reserve));
    }
    return Ok(Mapping::adopt(p as *mut u8, len));
}

/// Always returns `Unsupported` on targets without read-only file `mmap`.
@platform(windows | wasm)
pub fn map_file_readonly(_path: str) Result<Mapping, IoError> {
    return Err(error::unsupported(IoOp::Reserve));
}

fn prefault_touch(ptr: *mut u8, len: usize) {
    let page = sc_runtime::sc_rt_page_size();
    let mut off: usize = 0;
    while off < len {
        unsafe {
            *(ptr + off) = 0;
        }
        off += page;
    }
}

@platform(macos | ios)
fn os_reserve_with(size: usize, opts: ReserveOptions) *mut void {
    let fd = if opts.huge_pages {
        VM_FLAGS_SUPERPAGE_SIZE_2MB
    } else {
        -1
    };
    let p = unsafe mmap(null, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, fd, 0);
    if p as isize == -1 {
        return null;
    }
    if opts.prefault {
        unsafe {
            let _ = madvise(p, size, MADV_WILLNEED);
        }
        prefault_touch(p as *mut u8, size);
    }
    return p;
}

@platform(linux | android)
fn os_reserve_with(size: usize, opts: ReserveOptions) *mut void {
    let mut flags = MAP_PRIVATE | MAP_ANON;
    if opts.huge_pages {
        flags |= MAP_HUGETLB;
    }
    if opts.prefault {
        flags |= MAP_POPULATE;
    }
    let p = unsafe mmap(null, size, PROT_READ | PROT_WRITE, flags, -1, 0);
    if p as isize == -1 {
        return null;
    }
    if opts.prefault {
        unsafe {
            let _ = madvise(p, size, MADV_WILLNEED);
        }
    }
    return p;
}

@platform(windows)
fn os_reserve_with(size: usize, opts: ReserveOptions) *mut void {
    let mut flags = MEM_RESERVE | MEM_COMMIT;
    if opts.huge_pages {
        flags |= MEM_LARGE_PAGES;
    }
    let p = unsafe VirtualAlloc(null, size, flags, PAGE_READWRITE);
    if p != null && opts.prefault {
        prefault_touch(p as *mut u8, size);
    }
    return p;
}

@platform(wasm)
fn os_reserve_with(_size: usize, _opts: ReserveOptions) *mut void {
    return null;
}

@platform(macos | ios | linux | android)
fn os_reserve(size: usize) *mut void {
    let p = unsafe mmap(null, size, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if p as isize == -1 {
        return null;
    }
    return p;
}
@platform(windows)
fn os_reserve(size: usize) *mut void {
    return unsafe VirtualAlloc(null, size, MEM_RESERVE, PAGE_NOACCESS);
}
@platform(wasm)
fn os_reserve(_size: usize) *mut void {
    return null;
}

@platform(!wasm)
fn reserve_error() IoError {
    return error::last_error(IoOp::Reserve);
}
@platform(wasm)
fn reserve_error() IoError {
    return error::unsupported(IoOp::Reserve);
}

extend Mapping {
    fn adopt(ptr: *mut u8, len: usize) Mapping {
        return Mapping { ptr: ptr, len: len };
    }
    /// Returns the base pointer of the mapped address range.
    pub fn as_ptr(self: &Mapping) *mut u8 {
        return self.ptr;
    }
    /// Returns the length of the mapping in bytes.
    pub fn len(self: &Mapping) usize {
        return self.len;
    }
    /// Commits `[offset, offset + len)` with zero-filled read-write backing pages.
    ///
    /// Panics: If `offset` or `len` is not page-aligned or exceeds `self.len()`.
    ///
    /// Errors: Returns [`IoError`] if the OS cannot commit the range.
    pub fn commit(self: &mut Mapping, offset: usize, len: usize) Result<Unit, IoError> {
        self.check(offset, len);
        return self.os_commit(offset, len);
    }
    /// Commits `[offset, offset + len)` and prefaults every page into RAM to avoid minor faults.
    ///
    /// Panics: If `offset` or `len` is not page-aligned or exceeds `self.len()`.
    ///
    /// Errors: Returns [`IoError`] if commitment fails.
    pub fn commit_prefault(self: &mut Mapping, offset: usize, len: usize) Result<Unit, IoError> {
        self.check(offset, len);
        let r = self.os_commit(offset, len);
        if r.is_err() {
            return r;
        }
        if len > 0 {
            let p = unsafe (self.ptr + offset);
            let _ = unsafe os_advise(p, len, Advice::WillNeed);
            prefault_touch(p, len);
        }
        return Ok(Unit {});
    }
    /// Changes access permissions on committed pages `[offset, offset + len)` to `prot`.
    ///
    /// Panics: If `offset` or `len` is not page-aligned or exceeds `self.len()`.
    ///
    /// Errors: Returns [`IoError`] if `mprotect`/`VirtualProtect` fails.
    pub fn protect(self: &mut Mapping, offset: usize, len: usize, prot: Protection) Result<Unit, IoError> {
        self.check(offset, len);
        return self.os_protect(offset, len, prot);
    }
    /// Applies kernel paging `advice` to `[offset, offset + len)` within this mapping.
    ///
    /// Panics: If `offset` or `len` is not page-aligned or exceeds `self.len()`.
    ///
    /// Errors: Returns [`IoError`] if the advice fails or is unsupported.
    pub fn advise(self: &mut Mapping, offset: usize, len: usize, advice: Advice) Result<Unit, IoError> {
        self.check(offset, len);
        if len == 0 {
            return Ok(Unit {});
        }
        return unsafe os_advise(self.ptr + offset, len, advice);
    }
    /// Applies kernel paging `advice` to the entire mapping (works on unaligned file mappings).
    ///
    /// Errors: Returns [`IoError`] if the advice fails or is unsupported.
    pub fn advise_all(self: &mut Mapping, advice: Advice) Result<Unit, IoError> {
        if self.len == 0 {
            return Ok(Unit {});
        }
        return unsafe os_advise(self.ptr, self.len, advice);
    }

    fn check(self: &Mapping, offset: usize, len: usize) {
        let page = sc_runtime::sc_rt_page_size();
        assert(offset % page == 0, "vm: offset is not page-aligned");
        assert(len % page == 0, "vm: length is not a whole number of pages");
        assert(offset <= self.len && len <= self.len - offset, "vm: range leaves the mapping");
    }

    @platform(macos | ios | linux | android)
    fn os_commit(self: &mut Mapping, offset: usize, len: usize) Result<Unit, IoError> {
        return self.os_protect(offset, len, Protection::ReadWrite);
    }
    @platform(windows)
    fn os_commit(self: &mut Mapping, offset: usize, len: usize) Result<Unit, IoError> {
        if unsafe VirtualAlloc(self.ptr + offset, len, MEM_COMMIT, PAGE_READWRITE) == null {
            return Err(error::last_error(IoOp::Commit));
        }
        return Ok(Unit {});
    }
    @platform(wasm)
    fn os_commit(self: &mut Mapping, _offset: usize, _len: usize) Result<Unit, IoError> {
        return Err(error::unsupported(IoOp::Commit));
    }

    @platform(macos | ios | linux | android)
    fn os_protect(self: &mut Mapping, offset: usize, len: usize, prot: Protection) Result<Unit, IoError> {
        let p = switch prot {
            None => PROT_NONE,
            Read => PROT_READ,
            ReadWrite => PROT_READ | PROT_WRITE,
        };
        if unsafe mprotect(self.ptr + offset, len, p) != 0 {
            return Err(error::last_error(IoOp::Protect));
        }
        return Ok(Unit {});
    }
    @platform(windows)
    fn os_protect(self: &mut Mapping, offset: usize, len: usize, prot: Protection) Result<Unit, IoError> {
        let p = switch prot {
            None => PAGE_NOACCESS,
            Read => PAGE_READONLY,
            ReadWrite => PAGE_READWRITE,
        };
        let mut old: u32 = 0;
        if unsafe VirtualProtect(self.ptr + offset, len, p, &mut old) == 0 {
            return Err(error::last_error(IoOp::Protect));
        }
        return Ok(Unit {});
    }
    @platform(wasm)
    fn os_protect(self: &mut Mapping, _offset: usize, _len: usize, _prot: Protection) Result<Unit, IoError> {
        return Err(error::unsupported(IoOp::Protect));
    }
}

extend Mapping as Free {
    @platform(macos | ios | linux | android)
    pub fn free(self: &mut Mapping) {
        if unsafe munmap(self.ptr, self.len) != 0 {
            panic("vm: cannot release a reserved range");
        }
    }
    @platform(windows)
    pub fn free(self: &mut Mapping) {
        if unsafe VirtualFree(self.ptr, 0, MEM_RELEASE) == 0 {
            panic("vm: cannot release a reserved range");
        }
    }
    @platform(wasm)
    pub fn free(self: &mut Mapping) {}
}
