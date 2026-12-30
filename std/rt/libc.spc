// WASI preview 1 C standard library (`std::rt::libc`) linked on WebAssembly targets.
// Implements process startup (`_start`), `malloc`/heap allocator, string/ctype/locale routines,
// clocks and calendar time, preopened-directory POSIX filesystem I/O, buffered `stdio`,
// `printf`/`scanf`, `strtod`, `qsort`/`bsearch`, and single-threaded signal/pthread shims.

import std::rt::libc_scan as *;
import std::rt::libc_fmt as *;

asm(M"(
.functype sc_wasi_args_get (i32, i32) -> (i32)
.import_module sc_wasi_args_get, wasi_snapshot_preview1
.import_name sc_wasi_args_get, args_get
.functype sc_wasi_args_sizes_get (i32, i32) -> (i32)
.import_module sc_wasi_args_sizes_get, wasi_snapshot_preview1
.import_name sc_wasi_args_sizes_get, args_sizes_get
.functype sc_wasi_environ_get (i32, i32) -> (i32)
.import_module sc_wasi_environ_get, wasi_snapshot_preview1
.import_name sc_wasi_environ_get, environ_get
.functype sc_wasi_environ_sizes_get (i32, i32) -> (i32)
.import_module sc_wasi_environ_sizes_get, wasi_snapshot_preview1
.import_name sc_wasi_environ_sizes_get, environ_sizes_get
.functype sc_wasi_clock_time_get (i32, i64, i32) -> (i32)
.import_module sc_wasi_clock_time_get, wasi_snapshot_preview1
.import_name sc_wasi_clock_time_get, clock_time_get
.functype sc_wasi_fd_close (i32) -> (i32)
.import_module sc_wasi_fd_close, wasi_snapshot_preview1
.import_name sc_wasi_fd_close, fd_close
.functype sc_wasi_fd_fdstat_get (i32, i32) -> (i32)
.import_module sc_wasi_fd_fdstat_get, wasi_snapshot_preview1
.import_name sc_wasi_fd_fdstat_get, fd_fdstat_get
.functype sc_wasi_fd_fdstat_set_flags (i32, i32) -> (i32)
.import_module sc_wasi_fd_fdstat_set_flags, wasi_snapshot_preview1
.import_name sc_wasi_fd_fdstat_set_flags, fd_fdstat_set_flags
.functype sc_wasi_fd_filestat_get (i32, i32) -> (i32)
.import_module sc_wasi_fd_filestat_get, wasi_snapshot_preview1
.import_name sc_wasi_fd_filestat_get, fd_filestat_get
.functype sc_wasi_fd_prestat_get (i32, i32) -> (i32)
.import_module sc_wasi_fd_prestat_get, wasi_snapshot_preview1
.import_name sc_wasi_fd_prestat_get, fd_prestat_get
.functype sc_wasi_fd_prestat_dir_name (i32, i32, i32) -> (i32)
.import_module sc_wasi_fd_prestat_dir_name, wasi_snapshot_preview1
.import_name sc_wasi_fd_prestat_dir_name, fd_prestat_dir_name
.functype sc_wasi_fd_pread (i32, i32, i32, i64, i32) -> (i32)
.import_module sc_wasi_fd_pread, wasi_snapshot_preview1
.import_name sc_wasi_fd_pread, fd_pread
.functype sc_wasi_fd_pwrite (i32, i32, i32, i64, i32) -> (i32)
.import_module sc_wasi_fd_pwrite, wasi_snapshot_preview1
.import_name sc_wasi_fd_pwrite, fd_pwrite
.functype sc_wasi_fd_read (i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_fd_read, wasi_snapshot_preview1
.import_name sc_wasi_fd_read, fd_read
.functype sc_wasi_fd_renumber (i32, i32) -> (i32)
.import_module sc_wasi_fd_renumber, wasi_snapshot_preview1
.import_name sc_wasi_fd_renumber, fd_renumber
.functype sc_wasi_fd_readdir (i32, i32, i32, i64, i32) -> (i32)
.import_module sc_wasi_fd_readdir, wasi_snapshot_preview1
.import_name sc_wasi_fd_readdir, fd_readdir
.functype sc_wasi_fd_seek (i32, i64, i32, i32) -> (i32)
.import_module sc_wasi_fd_seek, wasi_snapshot_preview1
.import_name sc_wasi_fd_seek, fd_seek
.functype sc_wasi_fd_sync (i32) -> (i32)
.import_module sc_wasi_fd_sync, wasi_snapshot_preview1
.import_name sc_wasi_fd_sync, fd_sync
.functype sc_wasi_fd_write (i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_fd_write, wasi_snapshot_preview1
.import_name sc_wasi_fd_write, fd_write
.functype sc_wasi_path_create_directory (i32, i32, i32) -> (i32)
.import_module sc_wasi_path_create_directory, wasi_snapshot_preview1
.import_name sc_wasi_path_create_directory, path_create_directory
.functype sc_wasi_path_filestat_get (i32, i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_path_filestat_get, wasi_snapshot_preview1
.import_name sc_wasi_path_filestat_get, path_filestat_get
.functype sc_wasi_path_filestat_set_times (i32, i32, i32, i32, i64, i64, i32) -> (i32)
.import_module sc_wasi_path_filestat_set_times, wasi_snapshot_preview1
.import_name sc_wasi_path_filestat_set_times, path_filestat_set_times
.functype sc_wasi_path_link (i32, i32, i32, i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_path_link, wasi_snapshot_preview1
.import_name sc_wasi_path_link, path_link
.functype sc_wasi_path_symlink (i32, i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_path_symlink, wasi_snapshot_preview1
.import_name sc_wasi_path_symlink, path_symlink
.functype sc_wasi_path_open (i32, i32, i32, i32, i32, i64, i64, i32, i32) -> (i32)
.import_module sc_wasi_path_open, wasi_snapshot_preview1
.import_name sc_wasi_path_open, path_open
.functype sc_wasi_path_readlink (i32, i32, i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_path_readlink, wasi_snapshot_preview1
.import_name sc_wasi_path_readlink, path_readlink
.functype sc_wasi_path_remove_directory (i32, i32, i32) -> (i32)
.import_module sc_wasi_path_remove_directory, wasi_snapshot_preview1
.import_name sc_wasi_path_remove_directory, path_remove_directory
.functype sc_wasi_path_rename (i32, i32, i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_path_rename, wasi_snapshot_preview1
.import_name sc_wasi_path_rename, path_rename
.functype sc_wasi_path_unlink_file (i32, i32, i32) -> (i32)
.import_module sc_wasi_path_unlink_file, wasi_snapshot_preview1
.import_name sc_wasi_path_unlink_file, path_unlink_file
.functype sc_wasi_poll_oneoff (i32, i32, i32, i32) -> (i32)
.import_module sc_wasi_poll_oneoff, wasi_snapshot_preview1
.import_name sc_wasi_poll_oneoff, poll_oneoff
.functype sc_wasi_proc_exit (i32) -> ()
.import_module sc_wasi_proc_exit, wasi_snapshot_preview1
.import_name sc_wasi_proc_exit, proc_exit
.functype sc_wasi_random_get (i32, i32) -> (i32)
.import_module sc_wasi_random_get, wasi_snapshot_preview1
.import_name sc_wasi_random_get, random_get
.functype sc_wasi_sched_yield () -> (i32)
.import_module sc_wasi_sched_yield, wasi_snapshot_preview1
.import_name sc_wasi_sched_yield, sched_yield
.globl sc_wasm_memory_grow
.type sc_wasm_memory_grow,@function
sc_wasm_memory_grow:
.functype sc_wasm_memory_grow (i32) -> (i32)
local.get 0
memory.grow 0
end_function
.globl sc_wasm_memory_size
.type sc_wasm_memory_size,@function
sc_wasm_memory_size:
.functype sc_wasm_memory_size () -> (i32)
memory.size 0
end_function
.globl sc_wasm_trap
.type sc_wasm_trap,@function
sc_wasm_trap:
.functype sc_wasm_trap () -> ()
unreachable
end_function
.weak sc_wasm_thread_spawn
.type sc_wasm_thread_spawn,@function
sc_wasm_thread_spawn:
.functype sc_wasm_thread_spawn (i32) -> (i32)
i32.const -1
end_function
.weak sc_wasm_wait32
.type sc_wasm_wait32,@function
sc_wasm_wait32:
.functype sc_wasm_wait32 (i32, i32, i64) -> (i32)
i32.const 0
end_function
.weak sc_wasm_notify
.type sc_wasm_notify,@function
sc_wasm_notify:
.functype sc_wasm_notify (i32, i32) -> (i32)
i32.const 0
end_function
.weak sc_wasm_fence
.type sc_wasm_fence,@function
sc_wasm_fence:
.functype sc_wasm_fence () -> ()
end_function
.weak sc_wasm_thread_tls_cleanup
.type sc_wasm_thread_tls_cleanup,@function
sc_wasm_thread_tls_cleanup:
.functype sc_wasm_thread_tls_cleanup () -> ()
end_function
)");

extern "C" {
    fn sc_wasi_args_get(argv: *mut *mut char, buf: *mut char) u16;
    fn sc_wasi_args_sizes_get(argc: *mut usize, size: *mut usize) u16;
    fn sc_wasi_environ_get(env: *mut *mut char, buf: *mut char) u16;
    fn sc_wasi_environ_sizes_get(count: *mut usize, size: *mut usize) u16;
    fn sc_wasi_clock_time_get(id: u32, precision: u64, out: *mut u64) u16;
    fn sc_wasi_fd_close(fd: i32) u16;
    fn sc_wasi_fd_fdstat_get(fd: i32, out: *mut FdStat) u16;
    fn sc_wasi_fd_fdstat_set_flags(fd: i32, flags: u16) u16;
    fn sc_wasi_fd_filestat_get(fd: i32, out: *mut FileStat) u16;
    fn sc_wasi_fd_prestat_get(fd: i32, out: *mut PreStat) u16;
    fn sc_wasi_fd_prestat_dir_name(fd: i32, path: *mut u8, len: usize) u16;
    fn sc_wasi_fd_pread(fd: i32, iovs: *const IoVec, n: usize, offset: u64, out: *mut usize) u16;
    fn sc_wasi_fd_pwrite(fd: i32, iovs: *const IoVec, n: usize, offset: u64, out: *mut usize) u16;
    fn sc_wasi_fd_read(fd: i32, iovs: *const IoVec, n: usize, out: *mut usize) u16;
    fn sc_wasi_fd_renumber(fd: i32, to: i32) u16;
    fn sc_wasi_fd_readdir(fd: i32, buf: *mut u8, len: usize, cookie: u64, out: *mut usize) u16;
    fn sc_wasi_fd_seek(fd: i32, offset: i64, whence: u8, out: *mut u64) u16;
    fn sc_wasi_fd_sync(fd: i32) u16;
    fn sc_wasi_fd_write(fd: i32, iovs: *const IoVec, n: usize, out: *mut usize) u16;
    fn sc_wasi_path_create_directory(fd: i32, path: *const char, len: usize) u16;
    fn sc_wasi_path_filestat_get(fd: i32, flags: u32, path: *const char, len: usize, out: *mut FileStat) u16;
    fn sc_wasi_path_filestat_set_times(
        fd: i32,
        flags: u32,
        path: *const char,
        len: usize,
        atim: u64,
        mtim: u64,
        fst: u16,
    ) u16;
    fn sc_wasi_path_link(fd: i32, flags: u32, path: *const char, len: usize, fd2: i32, path2: *const char, len2: usize) u16;
    fn sc_wasi_path_open(
        fd: i32,
        dirflags: u32,
        path: *const char,
        len: usize,
        oflags: u16,
        base: u64,
        inheriting: u64,
        fdflags: u16,
        out: *mut i32,
    ) u16;
    fn sc_wasi_path_readlink(fd: i32, path: *const char, len: usize, buf: *mut u8, cap: usize, out: *mut usize) u16;
    fn sc_wasi_path_remove_directory(fd: i32, path: *const char, len: usize) u16;
    fn sc_wasi_path_symlink(path: *const char, len: usize, fd: i32, path2: *const char, len2: usize) u16;
    fn sc_wasi_path_rename(fd: i32, path: *const char, len: usize, fd2: i32, path2: *const char, len2: usize) u16;
    fn sc_wasi_path_unlink_file(fd: i32, path: *const char, len: usize) u16;
    fn sc_wasi_poll_oneoff(subs: *const Subscription, events: *mut Event, n: usize, out: *mut usize) u16;
    @noreturn
    fn sc_wasi_proc_exit(code: i32);
    fn sc_wasi_random_get(buf: *mut u8, len: usize) u16;
    fn sc_wasi_sched_yield() u16;
    fn sc_wasm_wait32(word: *mut i32, expected: i32, timeout_ns: i64) i32;
    fn sc_wasm_notify(word: *mut i32, count: i32) i32;
    fn sc_wasm_fence();
    fn sc_wasm_thread_tls_cleanup();
    fn sc_wasm_memory_grow(pages: usize) isize;
    fn sc_wasm_memory_size() usize;
    @noreturn
    fn sc_wasm_trap();
    static mut __heap_base: u8;
    static mut __tls_size: u8;
    static mut __tls_align: u8;
    fn __wasm_call_ctors();
    @import("__main_argc_argv")
    fn c_main(argc: i32, argv: *mut *mut char) i32;
    @import("__sc_atomic_load_i32")
    fn atomic_load_i32(p: *const i32, mo: i32) i32;
    @import("__sc_atomic_store_i32")
    fn atomic_store_i32(p: *mut i32, v: i32, mo: i32);
    @import("__sc_atomic_swap_i32")
    fn atomic_swap_i32(p: *mut i32, v: i32, mo: i32) i32;
    @import("__sc_atomic_cas_i32")
    fn atomic_cas_i32(p: *mut i32, expected: i32, desired: i32, weak: bool, so: i32, fo: i32) bool;
    @import("__sc_atomic_load_u64")
    fn atomic_load_u64(p: *const u64, mo: i32) u64;
    @import("__sc_atomic_cas_u64")
    fn atomic_cas_u64(p: *mut u64, expected: u64, desired: u64, weak: bool, so: i32, fo: i32) bool;
}

const WASM_THREADED: bool = (TARGET_FEATURES[0] >> 61 & 1) != 0;

const fn wasm_threaded() bool {
    return WASM_THREADED;
}

const LOCK_SPIN_ITERS: i32 = 48;

@noinline
@cold
fn lock_acquire_slow(word: *mut i32) {
    let mut spins: i32 = 0;
    while spins < LOCK_SPIN_ITERS {
        let v = unsafe atomic_load_i32(word, 0);
        if v == 0 {
            if unsafe atomic_cas_i32(word, 0, 1, false, 1, 0) {
                return;
            }
        } else if v == 2 {
            break;
        }
        spins += 1;
    }
    loop {
        if unsafe atomic_load_i32(word, 0) == 2 || unsafe atomic_cas_i32(word, 1, 2, false, 0, 0) {
            let _ = unsafe sc_wasm_wait32(word, 2, -1);
        }
        if unsafe atomic_cas_i32(word, 0, 2, false, 1, 0) {
            return;
        }
    }
}

@inline
fn lock_acquire(word: *mut i32) {
    if !wasm_threaded() {
        return;
    }
    if unlikely(!unsafe atomic_cas_i32(word, 0, 1, false, 1, 0)) {
        lock_acquire_slow(word);
    }
}

@noinline
@cold
fn lock_release_slow(word: *mut i32) {
    let _ = unsafe sc_wasm_notify(word, 1);
}

@inline
fn lock_release(word: *mut i32) {
    if !wasm_threaded() {
        return;
    }
    if unlikely(unsafe atomic_swap_i32(word, 0, 2) == 2) {
        lock_release_slow(word);
    }
}

// Startup descriptor shared between `sc_runtime` and `wasi_thread_start` asm trampoline.
struct WasmThreadDesc {
    pub stack_top: usize,
    pub tls_ptr: usize,
    pub done: i32,
    pub detached: i32,
    pub entry: fn(*mut void) *mut void,
    pub arg: *mut void,
}

@export("sc_wasi_thread_entry")
pub fn wasi_thread_entry(_tid: i32, raw: *mut void) {
    let d = raw as *mut WasmThreadDesc;
    let f = unsafe (*d).entry;
    let a = unsafe (*d).arg;
    let _ = f(a);
    unsafe sc_wasm_thread_tls_cleanup();
    if unsafe ABS_BUF != null {
        heap_free(unsafe ABS_BUF);
        unsafe ABS_BUF = null;
        unsafe ABS_CAP = 0;
    }
    tcache_drain_all();
}

@export("sc_wasm_tls_size")
pub fn wasm_tls_size() usize {
    return (unsafe &__tls_size) as usize;
}

@export("sc_wasm_tls_align")
pub fn wasm_tls_align() usize {
    return (unsafe &__tls_align) as usize;
}

@export("sc_wasm_sched_yield")
pub fn wasm_sched_yield() {
    let _ = unsafe sc_wasi_sched_yield();
}

// WASI `ciovec`/`iovec` ABI descriptor passed to `fd_read`/`fd_write`.
struct IoVec {
    pub buf: *const u8,
    pub len: usize,
}

// WASI `fdstat` ABI structure returned by `fd_fdstat_get`.
struct FdStat {
    pub filetype: u8,
    pub flags: u16,
    pub rights_base: u64,
    pub rights_inheriting: u64,
}

// WASI `filestat` ABI structure returned by `fd_filestat_get`/`path_filestat_get`.
struct FileStat {
    pub dev: u64,
    pub ino: u64,
    pub filetype: u8,
    pub nlink: u64,
    pub size: u64,
    // Access, modification, and status-change timestamps in nanoseconds since Unix epoch.
    pub atim: u64,
    pub mtim: u64,
    pub ctim: u64,
}

// WASI `prestat` ABI header returned by `fd_prestat_get` (`tag == 0` for preopened dir).
struct PreStat {
    pub tag: u8,
    pub name_len: u32,
}

// WASI `subscription` ABI structure submitted to `poll_oneoff`.
struct Subscription {
    // Opaque caller cookie echoed back in the corresponding `Event.userdata`.
    pub userdata: u64,
    // Event type discriminator (`EVENTTYPE_CLOCK`, `EVENTTYPE_FD_READ`, `EVENTTYPE_FD_WRITE`).
    pub tag: u8,
    pub pad: [u8; 7],
    // Clock ID (for `EVENTTYPE_CLOCK`) or file descriptor (for FD readiness subscriptions).
    pub id: u32,
    pub timeout: u64,
    pub precision: u64,
    pub flags: u16,
}

// WASI `event` ABI structure filled by `poll_oneoff`.
struct Event {
    pub userdata: u64,
    pub error: u16,
    pub kind: u8,
    pub nbytes: u64,
    pub rwflags: u16,
}

const E2BIG: i32 = 1;
const EACCES: i32 = 2;
const EAGAIN: i32 = 6;
const EBADF: i32 = 8;
const EDOM: i32 = 18;
const EEXIST: i32 = 20;
const EIO: i32 = 29;
const EISDIR: i32 = 31;
const ELOOP: i32 = 32;
const EMFILE: i32 = 33;
const ENAMETOOLONG: i32 = 37;
const ENOENT: i32 = 44;
const ENOMEM: i32 = 48;
const ENOSYS: i32 = 52;
const ENOTDIR: i32 = 54;
const ENOTSUP: i32 = 58;
const ENOTTY: i32 = 59;
const EPIPE: i32 = 64;
const ESPIPE: i32 = 70;
const ENOTCAPABLE: i32 = 76;

const FILETYPE_CHARACTER_DEVICE: u8 = 2;
const FILETYPE_DIRECTORY: u8 = 3;
const RIGHTS_FD_DATASYNC: u64 = 1;
const RIGHTS_FD_READ: u64 = 2;
const RIGHTS_FD_SEEK: u64 = 4;
const RIGHTS_FD_TELL: u64 = 32;
const RIGHTS_FD_WRITE: u64 = 64;
const RIGHTS_FD_ALLOCATE: u64 = 256;
const RIGHTS_FD_READDIR: u64 = 16384;
const RIGHTS_FD_FILESTAT_SET_SIZE: u64 = 4194304;
const LOOKUP_SYMLINK_FOLLOW: u32 = 1;
const CLOCK_REALTIME: u32 = 0;
const CLOCK_MONOTONIC: u32 = 1;
const EVENTTYPE_CLOCK: u8 = 0;
const EVENTTYPE_FD_READ: u8 = 1;
const EVENTTYPE_FD_WRITE: u8 = 2;
const EVENT_HANGUP: u16 = 1;

/// Thread-local POSIX/WASI error code set by failing C library calls.
@export("errno")
@thread_local
pub static mut ERRNO: i32 = 0;

fn set_errno(code: i32) {
    unsafe ERRNO = code;
}

fn fail(e: u16) i32 {
    set_errno(e);
    return -1;
}

/// NULL-terminated array of `NAME=VALUE` process environment strings.
@export("environ")
pub static mut ENV: *mut *mut char = null;
static mut ENV_OWN: *mut bool = null;
static mut ENV_LEN: usize = 0;
static mut ENV_CAP: usize = 0;

/// WASI program entry point initializing arguments, environment, stdio, and calling `main`.
@export("_start")
pub fn start() {
    let _ = unsafe sc_wasi_random_get(((&mut STACK_CHK_GUARD) as *mut usize) as *mut u8, sizeof(usize));
    unsafe STACK_CHK_GUARD &= ~0xFFusize;
    unsafe __wasm_call_ctors();
    let mut argc: usize = 0;
    let mut asize: usize = 0;
    if unsafe sc_wasi_args_sizes_get(&mut argc, &mut asize) != 0 {
        unsafe sc_wasi_proc_exit(71);
    }
    let argv = heap_alloc((argc + 1) * sizeof(*mut char)) as *mut *mut char;
    let abuf = heap_alloc(asize + 1) as *mut char;
    if argv == null || abuf == null || unsafe sc_wasi_args_get(argv, abuf) != 0 {
        unsafe sc_wasi_proc_exit(71);
    }
    unsafe argv[argc] = null;
    env_init();
    exit(unsafe c_main(argc as i32, argv));
}

fn env_init() {
    let mut count: usize = 0;
    let mut size: usize = 0;
    if unsafe sc_wasi_environ_sizes_get(&mut count, &mut size) != 0 {
        unsafe sc_wasi_proc_exit(71);
    }
    let cap = count + 8;
    let env = heap_alloc(cap * sizeof(*mut char)) as *mut *mut char;
    let own = heap_alloc(cap) as *mut bool;
    let buf = heap_alloc(size + 1) as *mut char;
    if env == null || own == null || buf == null || unsafe sc_wasi_environ_get(env, buf) != 0 {
        unsafe sc_wasi_proc_exit(71);
    }
    for i in 0..cap {
        unsafe own[i] = false;
    }
    unsafe env[count] = null;
    unsafe ENV = env;
    unsafe ENV_OWN = own;
    unsafe ENV_LEN = count;
    unsafe ENV_CAP = cap;
}

static mut AT_FIXED: [fn(); 32] = [noop_handler; 32];
static mut AT_HEAP: *mut fn() = null;
static mut AT_LEN: usize = 0;
static mut AT_CAP: usize = 32;
static mut AT_LOCK: i32 = 0;

const fn noop_handler() {}

/// Registers `f` to run in LIFO order during normal process termination via `exit`.
@export("atexit")
pub fn c_atexit(f: fn()) i32 {
    lock_acquire(unsafe &mut AT_LOCK);
    if unsafe AT_LEN == unsafe AT_CAP {
        let cap = unsafe AT_CAP * 2;
        let p = heap_alloc(cap * sizeof(fn())) as *mut fn();
        if p == null {
            lock_release(unsafe &mut AT_LOCK);
            return -1;
        }
        for i in 0..unsafe AT_LEN {
            unsafe p[i] = at_slot(i);
        }
        heap_free(unsafe AT_HEAP);
        unsafe AT_HEAP = p;
        unsafe AT_CAP = cap;
    }
    let i = unsafe AT_LEN;
    if unsafe AT_HEAP != null {
        unsafe AT_HEAP[i] = f;
    } else {
        unsafe AT_FIXED[i] = f;
    }
    unsafe AT_LEN = i + 1;
    lock_release(unsafe &mut AT_LOCK);
    return 0;
}

fn at_slot(i: usize) fn() {
    if unsafe AT_HEAP != null {
        return unsafe AT_HEAP[i];
    }
    return unsafe AT_FIXED[i];
}

/// Runs `atexit` handlers, flushes open stdio streams, and terminates the WASI process with `code`.
@export("exit")
@noreturn
pub fn exit(code: i32) {
    unsafe sc_wasm_thread_tls_cleanup();
    while unsafe AT_LEN > 0 {
        unsafe AT_LEN -= 1;
        let f = at_slot(unsafe AT_LEN);
        f();
    }
    let _ = flush_all();
    unsafe sc_wasi_proc_exit(code);
}

/// Terminates the WASI process immediately with `code` without running `atexit` handlers.
@export("_Exit")
@noreturn
pub fn exit_now(code: i32) {
    unsafe sc_wasi_proc_exit(code);
}

/// Terminates the WASI process abnormally by trapping (`unreachable`).
@export("abort")
@noreturn
pub fn abort() {
    unsafe sc_wasm_trap();
}

/// Stack-protector canary value initialized from WASI entropy at startup.
@export("__stack_chk_guard")
pub static mut STACK_CHK_GUARD: usize = 0;

/// Aborts execution when a stack-protector canary check fails.
@export("__stack_chk_fail")
@noreturn
pub fn stack_chk_fail() {
    abort();
}

/// Returns the synthetic process identifier (`1` under WASI).
@export("getpid")
pub const fn getpid() i32 {
    return 42;
}

/// Reports shell unavailability (`0` for null `cmd`, `-1` with `ENOSYS` otherwise).
@export("system")
pub fn system(cmd: *const char) i32 {
    if cmd == null {
        return 0;
    }
    set_errno(ENOSYS);
    return -1;
}

/// Yields execution cooperatively to the WASI host via `sched_yield`.
@export("sched_yield")
pub fn sched_yield() i32 {
    let e = unsafe sc_wasi_sched_yield();
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Fills `buf[0..len]` with cryptographically secure bytes from WASI `random_get`.
@export("__wasi_random_get")
pub fn wasi_random_get(buf: *mut u8, len: usize) u16 {
    return unsafe sc_wasi_random_get(buf, len);
}

/// Reads WASI clock `id` with `precision` nanoseconds into `*out`.
@export("__wasi_clock_time_get")
pub fn wasi_clock_time_get(id: u32, precision: u64, out: *mut u64) u16 {
    return unsafe sc_wasi_clock_time_get(id, precision, out);
}

/// Fills `buf[0..len]` (at most 256 bytes) with OS entropy, returning `0` or `-1`.
@export("getentropy")
pub fn getentropy(buf: *mut void, len: usize) i32 {
    if len > 256 {
        set_errno(5);
        return -1;
    }
    let e = unsafe sc_wasi_random_get(buf as *mut u8, len);
    if e != 0 {
        return fail(e);
    }
    return 0;
}

const NSIG: i32 = 65;
const SIGKILL: i32 = 9;
const SIGSTOP: i32 = 19;

static mut SIG_HANDLERS: [usize; 65] = [0usize; 65];

/// Signal disposition sentinel ignoring delivered signals.
@export("__SIG_IGN")
pub const fn sig_ign(_sig: i32) {}

/// Signal disposition sentinel returned by `signal` on error.
@export("__SIG_ERR")
@noreturn
pub fn sig_err(_sig: i32) {
    unsafe sc_wasm_trap();
}

/// Returns a static human-readable description string for signal number `sig`.
@export("strsignal")
pub const fn strsignal(sig: i32) *mut char {
    let i = if (sig as u32).wrapping_sub(1) >= (NSIG - 1) as u32 {
        0usize
    } else {
        sig as usize
    };
    return cast_mut(SIG_NAMES[i].ptr() as *const char);
}

/// Installs signal disposition `func` for `sig`, returning the previous handler or `SIG_ERR`.
@export("signal")
pub fn signal(sig: i32, func: fn(i32)) fn(i32) {
    if sig < 0 || sig >= NSIG || sig == SIGKILL || sig == SIGSTOP {
        set_errno(EINVAL);
        return sig_err;
    }
    let old = unsafe SIG_HANDLERS[sig as usize];
    unsafe SIG_HANDLERS[sig as usize] = func as usize;
    return unsafe (old as fn(i32));
}

/// Delivers signal `sig` to the current single-threaded WASI process.
@export("raise")
pub fn raise(sig: i32) i32 {
    if sig < 0 || sig >= NSIG {
        set_errno(EINVAL);
        return -1;
    }
    let h = unsafe SIG_HANDLERS[sig as usize];
    if h != 0 {
        let f = unsafe (h as fn(i32));
        f(sig);
        return 0;
    }
    let kind = if sig < 32 {
        SIG_DEFAULT[sig as usize]
    } else {
        4u8
    };
    if kind == 0 {
        return 0;
    }
    if kind == 4 {
        unsafe sc_wasm_trap();
    }
    let what = if kind == 1 {
        "Program received fatal signal: "
    } else if kind == 2 {
        "Program received termination signal: "
    } else {
        "Program received stop signal: "
    };
    let e = stdio_stream(2);
    let _ = fputs(what.ptr() as *const char, e);
    let _ = fputs(strsignal(sig), e);
    let _ = fputs("\n".ptr() as *const char, e);
    abort();
}

extern "C" {
    @import("struct __pthread")
    pub type PThread;
}

@thread_local
static mut MAIN_THREAD: u8 = 0;

/// Returns the calling thread's unique identifier handle under WASI.
@export("pthread_self")
pub fn pthread_self() *mut PThread {
    return ((unsafe &mut MAIN_THREAD) as *mut u8) as *mut PThread;
}

/// Returns non-zero if thread handles `a` and `b` refer to the same thread.
@export("pthread_equal")
pub const fn pthread_equal(a: *mut PThread, b: *mut PThread) i32 {
    return (a == b) as i32;
}

/// Terminates the calling thread by exiting the single-threaded WASI process.
@export("pthread_exit")
@noreturn
pub fn pthread_exit(_result: *mut void) {
    exit(0);
}

const ALIGN: usize = 16;
const HDR: usize = 4;
const MIN_BLOCK: usize = 16;
const USED: usize = 1;
const PREV_USED: usize = 2;
const SIZE_MASK: usize = ~15usize;
const PAGE: usize = 65536;
const SL_LOG: usize = 4;
const SMALL: usize = 256;
const FL_COUNT: usize = 25;
const SL_COUNT: usize = 16;

static mut FL_MAP: u32 = 0;
static mut SL_MAP: [u32; FL_COUNT] = [0u32; FL_COUNT];
static mut HEADS: [usize; FL_COUNT * SL_COUNT] = [0usize; FL_COUNT * SL_COUNT];
static mut HEAP_END: usize = 0;
static mut HEAP_TOP: usize = 0;
static mut HEAP_ZERO_FROM: usize = 0;
static mut HEAP_LOCK: i32 = 0;

const TCACHE_BINS: usize = 32;
const TCACHE_MAX_SIZE: usize = TCACHE_BINS * ALIGN;

struct TCache {
    pub heads: [usize; TCACHE_BINS],
    pub counts: [u16; TCACHE_BINS],
}

@thread_local
static mut TCACHE: TCache = TCache { heads: [0usize; TCACHE_BINS], counts: [0u16; TCACHE_BINS] };

const fn tcache_cap(bin: usize) u16 {
    if bin < 8 {
        return 64;
    }
    if bin < 16 {
        return 32;
    }
    return 16;
}

const fn tcache_batch(bin: usize) u16 {
    if bin < 8 {
        return 16;
    }
    if bin < 16 {
        return 8;
    }
    return 4;
}

const fn word(a: usize) usize {
    return unsafe *(a as *const usize);
}

const fn set_word(a: usize, v: usize) {
    unsafe *addr_mut::<usize>(a) = v;
}

@inline
fn set_hdr(a: usize, v: usize) {
    if wasm_threaded() {
        unsafe atomic_store_i32(addr_mut::<i32>(a), v as i32, 0);
    } else {
        set_word(a, v);
    }
}

const fn bsize(b: usize) usize {
    return word(b) & SIZE_MASK;
}

@inline
fn bsize_atomic(b: usize) usize {
    let w = if wasm_threaded() {
        (unsafe atomic_load_i32(b as *const i32, 0)) as usize
    } else {
        word(b)
    };
    return w & SIZE_MASK;
}

const fn floor_log2(x: usize) usize {
    return 31 - (x as u32).leading_zeros();
}

const fn class_of(size: usize, fl: &mut usize, sl: &mut usize) {
    if size < SMALL {
        *fl = 0;
        *sl = size / 16;
        return;
    }
    let l = floor_log2(size);
    *fl = l - 7;
    *sl = size >> l - SL_LOG & SL_COUNT - 1;
}

fn link_free(b: usize) {
    let mut fl: usize = 0;
    let mut sl: usize = 0;
    class_of(bsize(b), &mut fl, &mut sl);
    let head = unsafe HEADS[fl * SL_COUNT + sl];
    set_word(b + 4, head);
    set_word(b + 8, 0);
    if head != 0 {
        set_word(head + 8, b);
    }
    unsafe HEADS[fl * SL_COUNT + sl] = b;
    unsafe FL_MAP |= 1u32 << fl as u32;
    unsafe SL_MAP[fl] |= 1u32 << sl as u32;
}

fn unlink_free(b: usize) {
    let mut fl: usize = 0;
    let mut sl: usize = 0;
    class_of(bsize(b), &mut fl, &mut sl);
    let next = word(b + 4);
    let prev = word(b + 8);
    if next != 0 {
        set_word(next + 8, prev);
    }
    if prev != 0 {
        set_word(prev + 4, next);
    } else {
        unsafe HEADS[fl * SL_COUNT + sl] = next;
        if next == 0 {
            unsafe SL_MAP[fl] &= ~(1u32 << sl as u32);
            if unsafe SL_MAP[fl] == 0 {
                unsafe FL_MAP &= ~(1u32 << fl as u32);
            }
        }
    }
}

fn put_free(b: usize, size: usize, prev_used: usize) {
    set_hdr(b, size | prev_used);
    set_word(b + size - 4, size);
    let n = b + size;
    set_hdr(n, word(n) & ~PREV_USED);
    link_free(b);
}

fn find_free(size: usize) usize {
    let mut s = size;
    if s >= SMALL {
        s += (1usize << floor_log2(s) - SL_LOG) - 1;
    }
    let mut fl: usize = 0;
    let mut sl: usize = 0;
    class_of(s, &mut fl, &mut sl);
    if fl >= FL_COUNT {
        return 0;
    }
    let mut smap = unsafe SL_MAP[fl] & ~0u32 << sl as u32;
    if smap == 0 {
        if fl + 1 >= FL_COUNT {
            return 0;
        }
        let fmap = unsafe FL_MAP & ~0u32 << (fl + 1) as u32;
        if fmap == 0 {
            return 0;
        }
        fl = fmap.trailing_zeros();
        smap = unsafe SL_MAP[fl];
    }
    sl = smap.trailing_zeros();
    let b = unsafe HEADS[fl * SL_COUNT + sl];
    unlink_free(b);
    return b;
}

fn take(b: usize, size: usize) {
    let have = bsize(b);
    let prev = word(b) & PREV_USED;
    let end = b + size;
    let z = unsafe HEAP_ZERO_FROM;
    if have - size >= MIN_BLOCK {
        set_hdr(b, size | USED | prev);
        put_free(end, have - size, PREV_USED);
        if z != 0 && z < unsafe HEAP_END && end + ALIGN > z {
            unsafe HEAP_ZERO_FROM = if end + ALIGN < unsafe HEAP_END {
                end + ALIGN
            } else {
                0usize
            };
        }
    } else {
        set_hdr(b, have | USED | prev);
        let n = b + have;
        set_hdr(n, word(n) | PREV_USED);
        if z != 0 && z < unsafe HEAP_END && n > z {
            unsafe HEAP_ZERO_FROM = 0usize;
        }
    }
}

fn init_heap() {
    let base = (unsafe &__heap_base) as usize + HDR + ALIGN - 1 & ~(ALIGN - 1);
    let top = unsafe sc_wasm_memory_size() * PAGE;
    unsafe HEAP_TOP = top;
    unsafe HEAP_END = base - HDR;
    set_hdr(unsafe HEAP_END, USED | PREV_USED);
    if top >= base + MIN_BLOCK + ALIGN {
        extend_heap(top - HDR);
    }
}

fn grow(size: usize) bool {
    let need = size + (size >> 3) + 4 * MIN_BLOCK;
    let pages = (need + PAGE - 1) / PAGE;
    let ask = if pages < 16 {
        16usize
    } else {
        pages
    };
    let mut old = unsafe sc_wasm_memory_grow(ask);
    if old < 0 && ask != pages {
        old = unsafe sc_wasm_memory_grow(pages);
    }
    if old < 0 {
        return false;
    }
    let prev_top = unsafe HEAP_TOP;
    let start = old as usize * PAGE;
    let mut fresh_base = start;
    if start != prev_top {
        let e = unsafe HEAP_END;
        let n = start + ALIGN - HDR;
        set_hdr(e, n - e | USED | word(e) & PREV_USED);
        set_hdr(n, USED | PREV_USED);
        unsafe HEAP_END = n;
        fresh_base = n;
    }
    let top = unsafe sc_wasm_memory_size() * PAGE;
    unsafe HEAP_TOP = top;
    extend_heap(top - HDR);
    let z = fresh_base + ALIGN;
    unsafe HEAP_ZERO_FROM = if z < unsafe HEAP_END {
        z
    } else {
        0usize
    };
    return true;
}

fn extend_heap(end: usize) {
    let old = unsafe HEAP_END;
    let mut b = old;
    let mut prev = word(old) & PREV_USED;
    if prev == 0 {
        b = old - word(old - 4);
        unlink_free(b);
        prev = word(b) & PREV_USED;
    }
    let lim = (end + HDR & ~(ALIGN - 1)) - HDR;
    unsafe HEAP_END = lim;
    set_hdr(lim, USED);
    put_free(b, lim - b, prev);
}

const fn block_size(n: usize) usize {
    let s = n + HDR + ALIGN - 1 & ~(ALIGN - 1);
    return if s < MIN_BLOCK {
        MIN_BLOCK
    } else {
        s
    };
}

fn heap_alloc_size_unlocked(size: usize) *mut void {
    if unsafe HEAP_END == 0 {
        init_heap();
    }
    let mut b = find_free(size);
    if b == 0 {
        if !grow(size) {
            return null;
        }
        b = find_free(size);
        if b == 0 {
            return null;
        }
    }
    take(b, size);
    return addr_mut::<void>(b + HDR);
}

fn heap_alloc_zero_unlocked(size: usize, dirty: &mut usize) *mut void {
    if unsafe HEAP_END == 0 {
        init_heap();
    }
    let mut b = find_free(size);
    if b == 0 {
        if !grow(size) {
            return null;
        }
        b = find_free(size);
        if b == 0 {
            return null;
        }
    }
    let z = unsafe HEAP_ZERO_FROM;
    let p = b + HDR;
    let end = b + size;
    if z != 0 && z < end {
        *dirty = if z > p {
            z - p
        } else {
            0usize
        };
    } else {
        *dirty = size - HDR;
    }
    take(b, size);
    return addr_mut::<void>(p);
}

fn heap_alloc_unlocked(n: usize) *mut void {
    if n > 0x7FFF0000 {
        return null;
    }
    return heap_alloc_size_unlocked(block_size(n));
}

fn heap_free_unlocked(p: *mut void) {
    if p == null {
        return;
    }
    let mut b = p as usize - HDR;
    let mut size = bsize(b);
    let mut prev = word(b) & PREV_USED;
    let n = b + size;
    if (word(n) & USED) == 0 {
        unlink_free(n);
        size += bsize(n);
    }
    if prev == 0 {
        let pb = b - word(b - 4);
        unlink_free(pb);
        size += bsize(pb);
        b = pb;
        prev = word(pb) & PREV_USED;
    }
    put_free(b, size, prev);
}

@noinline
@cold
fn tcache_refill(size: usize, bin: usize) *mut void {
    lock_acquire(unsafe &mut HEAP_LOCK);
    let first = heap_alloc_size_unlocked(size);
    if first == null {
        lock_release(unsafe &mut HEAP_LOCK);
        return null;
    }
    let extra = tcache_batch(bin) - 1;
    let mut head: usize = 0;
    let mut got: u16 = 0;
    while got < extra {
        let b = find_free(size);
        if b == 0 {
            break;
        }
        take(b, size);
        let p = b + HDR;
        set_word(p, head);
        head = p;
        got += 1;
    }
    lock_release(unsafe &mut HEAP_LOCK);
    if got != 0 {
        unsafe TCACHE.heads[bin] = head;
        unsafe TCACHE.counts[bin] = got;
    }
    return first;
}

@noinline
@cold
fn tcache_drain_bin(bin: usize, n: u16) {
    let head = unsafe TCACHE.heads[bin];
    let have = unsafe TCACHE.counts[bin];
    let take_n = if n < have {
        n
    } else {
        have
    };
    if take_n == 0 {
        return;
    }
    let mut cur = head;
    let mut i: u16 = 1;
    while i < take_n {
        cur = word(cur);
        i += 1;
    }
    let rest = word(cur);
    set_word(cur, 0);
    unsafe TCACHE.heads[bin] = rest;
    unsafe TCACHE.counts[bin] = have - take_n;
    lock_acquire(unsafe &mut HEAP_LOCK);
    let mut p = head;
    while p != 0 {
        let nxt = word(p);
        heap_free_unlocked(addr_mut::<void>(p));
        p = nxt;
    }
    lock_release(unsafe &mut HEAP_LOCK);
}

fn tcache_drain_all() {
    if !wasm_threaded() {
        return;
    }
    let mut any = false;
    let mut i: usize = 0;
    while i < TCACHE_BINS {
        if unsafe TCACHE.heads[i] != 0 {
            any = true;
            break;
        }
        i += 1;
    }
    if !any {
        return;
    }
    lock_acquire(unsafe &mut HEAP_LOCK);
    i = 0;
    while i < TCACHE_BINS {
        let mut p = unsafe TCACHE.heads[i];
        if p != 0 {
            unsafe TCACHE.heads[i] = 0;
            unsafe TCACHE.counts[i] = 0;
            while p != 0 {
                let nxt = word(p);
                heap_free_unlocked(addr_mut::<void>(p));
                p = nxt;
            }
        }
        i += 1;
    }
    lock_release(unsafe &mut HEAP_LOCK);
}

fn heap_alloc(n: usize) *mut void {
    if !wasm_threaded() {
        return heap_alloc_unlocked(n);
    }
    if n > 0x7FFF0000 {
        return null;
    }
    let size = block_size(n);
    if likely(size <= TCACHE_MAX_SIZE) {
        let bin = (size >> 4) - 1;
        let p = unsafe TCACHE.heads[bin];
        if likely(p != 0) {
            unsafe TCACHE.heads[bin] = word(p);
            unsafe TCACHE.counts[bin] -= 1;
            return addr_mut::<void>(p);
        }
        return tcache_refill(size, bin);
    }
    lock_acquire(unsafe &mut HEAP_LOCK);
    let p = heap_alloc_size_unlocked(size);
    lock_release(unsafe &mut HEAP_LOCK);
    return p;
}

fn heap_free(p: *mut void) {
    if p == null {
        return;
    }
    if !wasm_threaded() {
        heap_free_unlocked(p);
        return;
    }
    let size = bsize_atomic(p as usize - HDR);
    if likely(size <= TCACHE_MAX_SIZE) {
        let bin = (size >> 4) - 1;
        let cnt = unsafe TCACHE.counts[bin];
        let cap = tcache_cap(bin);
        if unlikely(cnt >= cap) {
            tcache_drain_bin(bin, cap >> 1);
        }
        let pa = p as usize;
        set_word(pa, unsafe TCACHE.heads[bin]);
        unsafe TCACHE.heads[bin] = pa;
        unsafe TCACHE.counts[bin] += 1;
        return;
    }
    lock_acquire(unsafe &mut HEAP_LOCK);
    heap_free_unlocked(p);
    lock_release(unsafe &mut HEAP_LOCK);
}

fn resize_in_place(p: *mut void, size: usize) bool {
    let b = p as usize - HDR;
    let have = bsize(b);
    if size <= have {
        if have - size >= MIN_BLOCK {
            let prev = word(b) & PREV_USED;
            set_hdr(b, size | USED | prev);
            let mut tail = have - size;
            let n = b + have;
            if (word(n) & USED) == 0 {
                unlink_free(n);
                tail += bsize(n);
            }
            put_free(b + size, tail, PREV_USED);
        }
        return true;
    }
    let n = b + have;
    if (word(n) & USED) != 0 || have + bsize(n) < size {
        return false;
    }
    unlink_free(n);
    let total = have + bsize(n);
    let prev = word(b) & PREV_USED;
    set_hdr(b, total | USED | prev);
    let nn = b + total;
    set_hdr(nn, word(nn) | PREV_USED);
    take(b, size);
    return true;
}

/// Allocates `n` uninitialized bytes from WASI linear memory, or `null` on failure.
@export("malloc")
pub fn malloc(n: usize) *mut void {
    let p = heap_alloc(n);
    if p == null {
        set_errno(ENOMEM);
    }
    return p;
}

/// Releases memory previously returned by `malloc`, `calloc`, `realloc`, or `aligned_alloc`.
@export("free")
pub fn free(p: *mut void) {
    heap_free(p);
}

/// Allocates zero-initialized storage for `count` elements of `n` bytes, or `null` on overflow/OOM.
@export("calloc")
pub fn calloc(count: usize, n: usize) *mut void {
    if n != 0 && count > 0x7FFF0000 / n {
        set_errno(ENOMEM);
        return null;
    }
    let total = count * n;
    let size = block_size(total);
    if !wasm_threaded() || size > TCACHE_MAX_SIZE {
        lock_acquire(unsafe &mut HEAP_LOCK);
        let mut dirty: usize = 0;
        let p = heap_alloc_zero_unlocked(size, &mut dirty);
        lock_release(unsafe &mut HEAP_LOCK);
        if p == null {
            set_errno(ENOMEM);
            return null;
        }
        if dirty >= total {
            fill(p as *mut u8, 0, total);
        } else {
            if dirty > 0 {
                fill(p as *mut u8, 0, dirty);
            }
            set_word(p as usize - HDR + size - 4, 0);
        }
        return p;
    }
    let p = heap_alloc(total);
    if p == null {
        set_errno(ENOMEM);
        return null;
    }
    fill(p as *mut u8, 0, total);
    return p;
}

/// Resizes allocation `p` to `n` bytes, preserving up to the smaller of old and new sizes.
@export("realloc")
pub fn realloc(p: *mut void, n: usize) *mut void {
    if p == null {
        return malloc(n);
    }
    if n > 0x7FFF0000 {
        set_errno(ENOMEM);
        return null;
    }
    let want = block_size(n);
    let have = bsize_atomic(p as usize - HDR);
    if want <= have && have - want < MIN_BLOCK {
        return p;
    }
    lock_acquire(unsafe &mut HEAP_LOCK);
    let in_place = resize_in_place(p, want);
    lock_release(unsafe &mut HEAP_LOCK);
    if in_place {
        return p;
    }
    let q = heap_alloc(n);
    if q == null {
        set_errno(ENOMEM);
        return null;
    }
    let old_payload = have - HDR;
    copy(
        q as *mut u8,
        p as *const u8,
        if old_payload < n {
            old_payload
        } else {
            n
        },
    );
    heap_free(p);
    return q;
}

/// Allocates `n` bytes aligned to power-of-two `align`, or `null` on invalid arguments/OOM.
@export("aligned_alloc")
pub fn aligned_alloc(align: usize, n: usize) *mut void {
    if align == 0 || (align & align - 1) != 0 {
        set_errno(EINVAL);
        return null;
    }
    if align <= ALIGN {
        return malloc(n);
    }
    if align > 0x10000000 || n > 0x7FFF0000 - align {
        set_errno(ENOMEM);
        return null;
    }
    lock_acquire(unsafe &mut HEAP_LOCK);
    let raw = heap_alloc_unlocked(n + align + MIN_BLOCK);
    if raw == null {
        lock_release(unsafe &mut HEAP_LOCK);
        set_errno(ENOMEM);
        return null;
    }
    let b = raw as usize - HDR;
    let p = raw as usize + align - 1 & ~(align - 1);
    if p == raw as usize {
        lock_release(unsafe &mut HEAP_LOCK);
        return raw;
    }
    let nb = p - HDR;
    let lead = nb - b;
    let total = bsize(b);
    let prev = word(b) & PREV_USED;
    set_hdr(nb, total - lead | USED | PREV_USED);
    set_hdr(b, lead | USED | prev);
    heap_free_unlocked(raw);
    let _ = resize_in_place(addr_mut::<void>(p), block_size(n));
    lock_release(unsafe &mut HEAP_LOCK);
    return addr_mut::<void>(p);
}

/// Allocates `n` bytes aligned to `align` into `*out`, returning `0` or an `errno` code.
@export("posix_memalign")
pub fn posix_memalign(out: *mut *mut void, align: usize, n: usize) i32 {
    if align < sizeof(*mut void) || (align & align - 1) != 0 {
        return EINVAL;
    }
    let p = aligned_alloc(align, n);
    if p == null {
        return ENOMEM;
    }
    unsafe *out = p;
    return 0;
}

/// Adjusts the WASI heap break by `inc` bytes and returns the previous break address.
@export("sbrk")
pub fn sbrk(inc: isize) *mut void {
    if inc == 0 {
        return addr_mut::<void>(unsafe sc_wasm_memory_size() * PAGE);
    }
    if inc % PAGE as isize != 0 || inc < 0 {
        abort();
    }
    lock_acquire(unsafe &mut HEAP_LOCK);
    if unsafe HEAP_END == 0 {
        init_heap();
    }
    let old = unsafe sc_wasm_memory_grow(inc as usize / PAGE);
    lock_release(unsafe &mut HEAP_LOCK);
    if old < 0 {
        set_errno(ENOMEM);
        return addr_mut::<void>(~0usize);
    }
    return addr_mut::<void>(old as usize * PAGE);
}

/// Allocates and returns a heap copy of NUL-terminated string `s`, or `null` on OOM.
@export("strdup")
pub fn strdup(s: *const char) *mut char {
    let n = strlen(s);
    let p = malloc(n + 1) as *mut u8;
    if p != null {
        copy(p, s as *const u8, n + 1);
    }
    return p as *mut char;
}

fn env_find(name: *const u8, nl: usize) usize {
    let n = unsafe ENV_LEN;
    for i in 0..n {
        let e = (unsafe ENV[i]) as *const u8;
        let mut k: usize = 0;
        while k < nl && unsafe e[k] == unsafe name[k] {
            k += 1;
        }
        if k == nl && unsafe e[nl] == 61 {
            return i;
        }
    }
    return n;
}

static mut ENV_LOCK: i32 = 0;

/// Returns the value string of environment variable `name`, or `null` if unset.
@export("getenv")
pub fn getenv(name: *const char) *mut char {
    let nl = strnlen(name, 4096);
    let p = name as *const u8;
    if nl == 0 || unsafe *chrnul(p, 61) != 0 {
        return null;
    }
    lock_acquire(unsafe &mut ENV_LOCK);
    if unsafe ENV == null {
        lock_release(unsafe &mut ENV_LOCK);
        return null;
    }
    let i = env_find(p, nl);
    let r = if i == unsafe ENV_LEN {
        null
    } else {
        unsafe (ENV[i] + (nl + 1))
    };
    lock_release(unsafe &mut ENV_LOCK);
    return r;
}

/// Sets environment variable `name` to `value` (updating if `overwrite != 0`), returning `0` or `-1`.
@export("setenv")
pub fn setenv(name: *const char, value: *const char, overwrite: i32) i32 {
    let p = name as *const u8;
    let nl = strlen(name);
    if nl == 0 || unsafe *chrnul(p, 61) != 0 {
        set_errno(EINVAL);
        return -1;
    }
    lock_acquire(unsafe &mut ENV_LOCK);
    let i = env_find(p, nl);
    if i < unsafe ENV_LEN && overwrite == 0 {
        lock_release(unsafe &mut ENV_LOCK);
        return 0;
    }
    let vl = strlen(value);
    let e = heap_alloc(nl + vl + 2) as *mut u8;
    if e == null {
        lock_release(unsafe &mut ENV_LOCK);
        set_errno(ENOMEM);
        return -1;
    }
    copy(e, p, nl);
    unsafe e[nl] = 61;
    copy(unsafe (e + (nl + 1)), value as *const u8, vl + 1);
    if i < unsafe ENV_LEN {
        if unsafe ENV_OWN[i] {
            heap_free(unsafe ENV[i]);
        }
        unsafe ENV[i] = e as *mut char;
        unsafe ENV_OWN[i] = true;
        lock_release(unsafe &mut ENV_LOCK);
        return 0;
    }
    if unsafe ENV_LEN + 1 >= unsafe ENV_CAP {
        let cap = unsafe ENV_CAP * 2;
        let env = heap_alloc(cap * sizeof(*mut char)) as *mut *mut char;
        let own = heap_alloc(cap) as *mut bool;
        if env == null || own == null {
            heap_free(env);
            heap_free(own);
            heap_free(e);
            lock_release(unsafe &mut ENV_LOCK);
            set_errno(ENOMEM);
            return -1;
        }
        for k in 0..unsafe ENV_LEN {
            unsafe env[k] = unsafe ENV[k];
            unsafe own[k] = unsafe ENV_OWN[k];
        }
        heap_free(unsafe ENV);
        heap_free(unsafe ENV_OWN);
        unsafe ENV = env;
        unsafe ENV_OWN = own;
        unsafe ENV_CAP = cap;
    }
    let n = unsafe ENV_LEN;
    unsafe ENV[n] = e as *mut char;
    unsafe ENV_OWN[n] = true;
    unsafe ENV[n + 1] = null;
    unsafe ENV_LEN = n + 1;
    lock_release(unsafe &mut ENV_LOCK);
    return 0;
}

/// Removes environment variable `name`, returning `0` on success or `-1` on invalid name.
@export("unsetenv")
pub fn unsetenv(name: *const char) i32 {
    let p = name as *const u8;
    let nl = strlen(name);
    if nl == 0 || unsafe *chrnul(p, 61) != 0 {
        set_errno(EINVAL);
        return -1;
    }
    lock_acquire(unsafe &mut ENV_LOCK);
    let i = env_find(p, nl);
    let n = unsafe ENV_LEN;
    if i == n {
        lock_release(unsafe &mut ENV_LOCK);
        return 0;
    }
    if unsafe ENV_OWN[i] {
        heap_free(unsafe ENV[i]);
    }
    for k in i..n - 1 {
        unsafe ENV[k] = unsafe ENV[k + 1];
        unsafe ENV_OWN[k] = unsafe ENV_OWN[k + 1];
    }
    unsafe ENV[n - 1] = null;
    unsafe ENV_LEN = n - 1;
    lock_release(unsafe &mut ENV_LOCK);
    return 0;
}

/// Returns the process `environ` array pointer.
@export("__wasilibc_get_environ")
pub fn environ() *mut *mut char {
    return unsafe ENV;
}

// Input cursor with single-character pushback and field-width limiting shared by
@export("strtol")
pub fn strtol(s: *const char, end: *mut *mut char, base: i32) isize {
    return strtox(s, end, base, 0x80000000u64, set_errno) as isize;
}

/// Parses unsigned `usize` integer from `s` in `base`, storing the stop pointer in `*end`.
@export("strtoul")
pub fn strtoul(s: *const char, end: *mut *mut char, base: i32) usize {
    return strtox(s, end, base, 0xFFFFFFFFu64, set_errno) as usize;
}

/// Parses signed 64-bit integer from `s` in `base`, storing the stop pointer in `*end`.
@export("strtoll")
pub fn strtoll(s: *const char, end: *mut *mut char, base: i32) i64 {
    return strtox(s, end, base, 0x8000000000000000u64, set_errno) as i64;
}

/// Parses unsigned 64-bit integer from `s` in `base`, storing the stop pointer in `*end`.
@export("strtoull")
pub fn strtoull(s: *const char, end: *mut *mut char, base: i32) u64 {
    return strtox(s, end, base, ~0u64, set_errno);
}

/// Parses a base-10 `i32` integer from string `s`.
@export("atoi")
pub const fn atoi(s: *const char) i32 {
    return ato(s) as i32;
}

/// Parses a base-10 `isize` integer from string `s`.
@export("atol")
pub const fn atol(s: *const char) isize {
    return ato(s) as isize;
}

/// Parses a base-10 `i64` integer from string `s`.
@export("atoll")
pub const fn atoll(s: *const char) i64 {
    return ato(s);
}

/// Returns the absolute value of `i32` integer `x`.
@export("abs")
pub const fn abs(x: i32) i32 {
    return if x < 0 {
        x.wrapping_neg()
    } else {
        x
    };
}

/// Returns the absolute value of `isize` integer `x`.
@export("labs")
pub const fn labs(x: isize) isize {
    return if x < 0 {
        x.wrapping_neg()
    } else {
        x
    };
}

/// Returns the absolute value of `i64` integer `x`.
@export("llabs")
pub const fn llabs(x: i64) i64 {
    return if x < 0 {
        x.wrapping_neg()
    } else {
        x
    };
}

extern "C" "stdlib.h" {
    @import("div_t")
    pub struct div_t {
        pub quot: i32,
        pub rem: i32,
    }
    @import("ldiv_t")
    pub struct ldiv_t {
        pub quot: isize,
        pub rem: isize,
    }
    @import("lldiv_t")
    pub struct lldiv_t {
        pub quot: i64,
        pub rem: i64,
    }
}

/// Computes quotient and remainder of `n / d` as `div_t`.
@export("div")
pub const fn div(n: i32, d: i32) div_t {
    return div_t { quot: n / d, rem: n % d };
}

/// Computes quotient and remainder of `n / d` as `ldiv_t`.
@export("ldiv")
pub const fn ldiv(n: isize, d: isize) ldiv_t {
    return ldiv_t { quot: n / d, rem: n % d };
}

/// Computes quotient and remainder of `n / d` as `lldiv_t`.
@export("lldiv")
pub const fn lldiv(n: i64, d: i64) lldiv_t {
    return lldiv_t { quot: n / d, rem: n % d };
}

static mut RAND_SEED: u64 = 0;
static mut RAND_LOCK: i32 = 0;

/// Seeds the C standard library pseudo-random number generator with `s`.
@export("srand")
pub fn srand(s: u32) {
    lock_acquire(unsafe &mut RAND_LOCK);
    unsafe RAND_SEED = (s as u64).wrapping_sub(1);
    lock_release(unsafe &mut RAND_LOCK);
}

/// Returns the next pseudo-random integer in `0..=RAND_MAX`.
@export("rand")
pub fn rand() i32 {
    lock_acquire(unsafe &mut RAND_LOCK);
    unsafe RAND_SEED = unsafe RAND_SEED.wrapping_mul(6364136223846793005u64).wrapping_add(1);
    let r = (unsafe RAND_SEED >> 33) as i32;
    lock_release(unsafe &mut RAND_LOCK);
    return r;
}

extern "C" "time.h" {
    pub struct timespec {
        pub tv_sec: i64,
        pub tv_nsec: isize,
    }
    @import("struct __clockid")
    pub type ClockTag;
}

/// Reads the WASI clock selected by `clock` into `*tp`, returning `0` or `-1`.
@export("clock_gettime")
pub fn clock_gettime(clock: *const ClockTag, tp: *mut timespec) i32 {
    let mut ts: u64 = 0;
    let e = unsafe sc_wasi_clock_time_get((clock as usize - 1) as u32, 1, &mut ts);
    if e != 0 {
        return fail(e);
    }
    unsafe *tp = timespec { tv_sec: (ts / 1000000000) as i64, tv_nsec: (ts % 1000000000) as isize };
    return 0;
}

/// Returns current UTC wall-clock seconds since the Unix epoch and optionally writes `*out`.
@export("time")
pub fn time(out: *mut i64) i64 {
    let mut ts: u64 = 0;
    let _ = unsafe sc_wasi_clock_time_get(CLOCK_REALTIME, 1000000000, &mut ts);
    let t = (ts / 1000000000) as i64;
    if out != null {
        unsafe *out = t;
    }
    return t;
}

static mut CLOCK_START: u64 = 0;

/// Returns processor time elapsed in `CLOCKS_PER_SEC` ticks.
@export("clock")
pub fn clock() i64 {
    let mut ts: u64 = 0;
    if unsafe sc_wasi_clock_time_get(CLOCK_MONOTONIC, 0, &mut ts) != 0 {
        return -1;
    }
    let mut start = if wasm_threaded() {
        unsafe atomic_load_u64(&CLOCK_START, 1)
    } else {
        unsafe CLOCK_START
    };
    if start == 0 {
        let init = if ts == 0 {
            1u64
        } else {
            ts
        };
        if wasm_threaded() {
            if unsafe atomic_cas_u64(&mut CLOCK_START, 0, init, false, 4, 1) {
                start = init;
            } else {
                start = unsafe atomic_load_u64(&CLOCK_START, 1);
            }
        } else {
            unsafe CLOCK_START = init;
            start = init;
        }
    }
    return if ts >= start {
        (ts - start) as i64
    } else {
        0i64
    };
}

/// Returns the difference `a - b` between two Unix timestamps in seconds as `f64`.
@export("difftime")
pub const fn difftime(a: i64, b: i64) f64 {
    return a as f64 - b as f64;
}

fn sleep_ns(ns: u64) u16 {
    let sub = Subscription {
        userdata: 0,
        tag: EVENTTYPE_CLOCK,
        pad: [0u8; 7],
        id: CLOCK_MONOTONIC,
        timeout: ns,
        precision: 0,
        flags: 0,
    };
    let mut ev = Event { userdata: 0, error: 0, kind: 0, nbytes: 0, rwflags: 0 };
    let mut n: usize = 0;
    let e = unsafe sc_wasi_poll_oneoff(&sub, &mut ev, 1, &mut n);
    if e != 0 {
        return e;
    }
    return ev.error;
}

/// Sleeps for the duration specified by `*req` using WASI `poll_oneoff`.
@export("nanosleep")
pub fn nanosleep(req: *const timespec, _rem: *mut timespec) i32 {
    let s = unsafe (*req).tv_sec;
    let ns = unsafe (*req).tv_nsec;
    if s < 0 || ns < 0 || ns >= 1000000000 {
        set_errno(EINVAL);
        return -1;
    }
    let total = if s as u64 > 18446744072 {
        ~0u64
    } else {
        s as u64 * 1000000000 + ns as u64
    };
    if sleep_ns(total) != 0 {
        set_errno(ENOTSUP);
        return -1;
    }
    return 0;
}

/// Sleeps for `secs` seconds, returning remaining unslept seconds (`0` on completion).
@export("sleep")
pub fn sleep(secs: u32) u32 {
    let _ = sleep_ns(secs as u64 * 1000000000);
    return 0;
}

const UTC: str<'static> = "UTC";

@thread_local
static mut GM_TM: tm = tm {
    tm_sec: 0,
    tm_min: 0,
    tm_hour: 0,
    tm_mday: 0,
    tm_mon: 0,
    tm_year: 0,
    tm_wday: 0,
    tm_yday: 0,
    tm_isdst: 0,
    gmtoff: 0,
    zone: null,
    nsec: 0,
};
@thread_local
static mut LOCAL_TM: tm = tm {
    tm_sec: 0,
    tm_min: 0,
    tm_hour: 0,
    tm_mday: 0,
    tm_mon: 0,
    tm_year: 0,
    tm_wday: 0,
    tm_yday: 0,
    tm_isdst: 0,
    gmtoff: 0,
    zone: null,
    nsec: 0,
};

@export("gmtime")
pub fn gmtime(t: *const i64) *mut tm {
    let out = unsafe &mut GM_TM;
    if !secs_to_tm(unsafe *t, out) {
        set_errno(EOVERFLOW);
        return null;
    }
    out.tm_isdst = 0;
    out.gmtoff = 0;
    out.zone = UTC.ptr() as *const char;
    return out;
}

/// Converts Unix timestamp `*t` into broken-down calendar time (UTC under WASI).
@export("localtime")
pub fn localtime(t: *const i64) *mut tm {
    let s = unsafe *t;
    let out = unsafe &mut LOCAL_TM;
    out.tm_isdst = 0;
    out.gmtoff = 0;
    out.zone = UTC.ptr() as *const char;
    if !secs_to_tm(s, out) {
        set_errno(EOVERFLOW);
        return null;
    }
    return out;
}

/// Normalizes broken-down calendar time `*t` and converts it to a Unix timestamp.
@export("mktime")
pub fn mktime(t: *mut tm) i64 {
    let s = tm_to_secs(unsafe &*t);
    let mut new = tm {
        tm_sec: 0,
        tm_min: 0,
        tm_hour: 0,
        tm_mday: 0,
        tm_mon: 0,
        tm_year: 0,
        tm_wday: 0,
        tm_yday: 0,
        tm_isdst: 0,
        gmtoff: 0,
        zone: UTC.ptr() as *const char,
        nsec: 0,
    };
    if !secs_to_tm(s, &mut new) {
        set_errno(EOVERFLOW);
        return -1;
    }
    unsafe *t = new;
    return s;
}

/// Formats broken-down time `*t` according to format string `f` into `s[0..n]`.
@export("strftime")
pub fn strftime(s: *mut char, n: usize, f: *const char, t: *const tm) usize {
    return strftime_into(s as *mut u8, n, f as *const u8, unsafe &*t);
}

// Cached WASI preopened directory mapping a normalized path prefix to its capability FD.
struct Preopen {
    pub prefix: *mut u8,
    pub len: usize,
    pub fd: i32,
}

static mut PRE: *mut Preopen = null;
static mut PRE_LEN: usize = 0;
static mut PRE_STATE: i32 = 0;
static mut CWD: *mut u8 = null;
static mut CWD_OWN: bool = false;
static mut FS_LOCK: i32 = 0;
@thread_local
static mut ABS_BUF: *mut u8 = null;
@thread_local
static mut ABS_CAP: usize = 0;

fn preopens_init() {
    if unsafe atomic_load_i32(&PRE_STATE, 1) == 2 {
        return;
    }
    lock_acquire(unsafe &mut FS_LOCK);
    if unsafe atomic_load_i32(&PRE_STATE, 0) == 2 {
        lock_release(unsafe &mut FS_LOCK);
        return;
    }
    let mut cap: usize = 0;
    let mut fd: i32 = 3;
    while fd > 0 {
        let mut ps = PreStat { tag: 0, name_len: 0 };
        let e = unsafe sc_wasi_fd_prestat_get(fd, &mut ps);
        if e == EBADF as u16 {
            break;
        }
        if e != 0 {
            exit_now(71);
        }
        if ps.tag == 0 {
            let nl = ps.name_len as usize;
            let name = heap_alloc(nl + 1) as *mut u8;
            if name == null {
                exit_now(70);
            }
            if unsafe sc_wasi_fd_prestat_dir_name(fd, name, nl) != 0 {
                exit_now(71);
            }
            unsafe name[nl] = 0;
            let mut k: usize = 0;
            loop {
                if unsafe name[k] == 47 {
                    k += 1;
                } else if unsafe name[k] == 46 && unsafe name[k + 1] == 47 {
                    k += 2;
                } else if unsafe name[k] == 46 && unsafe name[k + 1] == 0 {
                    k += 1;
                } else {
                    break;
                }
            }
            if unsafe PRE_LEN == cap {
                let ncap = if cap == 0 {
                    4usize
                } else {
                    cap * 2
                };
                let np = heap_alloc(ncap * sizeof(Preopen)) as *mut Preopen;
                if np == null {
                    exit_now(70);
                }
                for i in 0..unsafe PRE_LEN {
                    unsafe np[i] = unsafe PRE[i];
                }
                heap_free(unsafe PRE);
                unsafe PRE = np;
                cap = ncap;
            }
            unsafe PRE[PRE_LEN] = Preopen { prefix: unsafe (name + k), len: nl - k, fd: fd };
            unsafe PRE_LEN += 1;
        }
        fd += 1;
    }
    let need_pwd = unsafe CWD == null;
    unsafe atomic_store_i32(&mut PRE_STATE, 2, 2);
    lock_release(unsafe &mut FS_LOCK);
    if need_pwd {
        let pwd = getenv("PWD".ptr() as *const char);
        if pwd != null && unsafe *(pwd as *const u8) == 47 {
            let saved = unsafe ERRNO;
            let _ = chdir(pwd);
            unsafe ERRNO = saved;
        }
    }
}

const fn prefix_matches(pre: *const u8, pl: usize, path: *const u8) bool {
    if unsafe path[0] != 47 && pl == 0 {
        return true;
    }
    for i in 0..pl {
        if unsafe path[i] != unsafe pre[i] {
            return false;
        }
    }
    let mut i = pl;
    while i > 0 && unsafe pre[i - 1] == 47 {
        i -= 1;
    }
    let last = unsafe path[i];
    return last == 47 || last == 0;
}

fn ensure_abs_buf(need: usize) *mut u8 {
    if need > unsafe ABS_CAP {
        let mut cap = if unsafe ABS_CAP == 0 {
            256usize
        } else {
            unsafe ABS_CAP
        };
        while cap < need {
            cap *= 2;
        }
        let nb = heap_alloc(cap) as *mut u8;
        if nb == null {
            return null;
        }
        heap_free(unsafe ABS_BUF);
        unsafe ABS_BUF = nb;
        unsafe ABS_CAP = cap;
    }
    return unsafe ABS_BUF;
}

fn make_absolute(path: *const u8) *const u8 {
    if unsafe path[0] == 47 {
        return path;
    }
    lock_acquire(unsafe &mut FS_LOCK);
    let cwd = if unsafe CWD == null {
        "/".ptr()
    } else {
        (unsafe CWD) as *const u8
    };
    let mut p = path;
    if unsafe p[0] == 0 || unsafe p[0] == 46 && unsafe p[1] == 0 || unsafe p[0] == 46 && unsafe p[1] == 47 && unsafe p[2] == 0 {
        let cl = strlen(cwd as *const char);
        let b = ensure_abs_buf(cl + 1);
        if b != null {
            copy(b, cwd, cl + 1);
        }
        lock_release(unsafe &mut FS_LOCK);
        return b;
    }
    if unsafe p[0] == 46 && unsafe p[1] == 47 {
        p = unsafe (p + 2);
    }
    let cl = strlen(cwd as *const char);
    let pl = strlen(p as *const char);
    let slash = if unsafe cwd[cl - 1] == 47 {
        0usize
    } else {
        1usize
    };
    let need = cl + slash + pl + 1;
    let b = ensure_abs_buf(need);
    if b == null {
        lock_release(unsafe &mut FS_LOCK);
        return null;
    }
    copy(b, cwd, cl);
    if slash == 1 {
        unsafe b[cl] = 47;
    }
    copy(unsafe (b + (cl + slash)), p, pl + 1);
    lock_release(unsafe &mut FS_LOCK);
    return b;
}

fn find_rel(path: *const char, rel: &mut *const u8, pre: &mut *const u8) i32 {
    preopens_init();
    let abs0 = make_absolute(path as *const u8);
    if abs0 == null {
        set_errno(ENOMEM);
        return -1;
    }
    let mut abs = abs0;
    while unsafe abs[0] == 47 {
        abs = unsafe (abs + 1);
    }
    let mut fd: i32 = -1;
    let mut mlen: usize = 0;
    let mut i = unsafe PRE_LEN;
    while i > 0 {
        i -= 1;
        let pr = unsafe PRE[i];
        if (fd == -1 || pr.len > mlen) && prefix_matches(pr.prefix, pr.len, abs) {
            fd = pr.fd;
            mlen = pr.len;
            *pre = pr.prefix;
        }
    }
    if fd == -1 {
        set_errno(ENOENT);
        return -1;
    }
    let mut r = unsafe (abs + mlen);
    while unsafe r[0] == 47 {
        r = unsafe (r + 1);
    }
    if unsafe r[0] == 0 {
        r = ".".ptr();
    }
    *rel = r;
    return fd;
}

fn resolve(path: *const char, rel: &mut *const u8) i32 {
    let mut pre: *const u8 = null;
    let fd = find_rel(path, rel, &mut pre);
    if fd == -1 {
        set_errno(ENOENT);
    }
    return fd;
}

fn dup_path(p: *const u8) *mut u8 {
    let n = strlen(p as *const char);
    let d = heap_alloc(n + 1) as *mut u8;
    if d != null {
        copy(d, p, n + 1);
    }
    return d;
}

/// Writes the current working directory path into `buf[0..size]`, or allocates if `buf == null`.
@export("getcwd")
pub fn getcwd(buf: *mut char, size: usize) *mut char {
    preopens_init();
    lock_acquire(unsafe &mut FS_LOCK);
    let cwd = if unsafe CWD == null {
        "/".ptr()
    } else {
        (unsafe CWD) as *const u8
    };
    if buf == null {
        let d = strdup(cwd as *const char);
        lock_release(unsafe &mut FS_LOCK);
        if d == null {
            set_errno(ENOMEM);
        }
        return d;
    }
    let n = strlen(cwd as *const char);
    if size < n + 1 {
        lock_release(unsafe &mut FS_LOCK);
        set_errno(ERANGE);
        return null;
    }
    copy(buf as *mut u8, cwd, n + 1);
    lock_release(unsafe &mut FS_LOCK);
    return buf;
}

/// Changes the WASI virtual current working directory to `path`, returning `0` or `-1`.
@export("chdir")
pub fn chdir(path: *const char) i32 {
    let mut rel: *const u8 = null;
    let mut pre: *const u8 = null;
    let fd = find_rel(path, &mut rel, &mut pre);
    if fd == -1 {
        return -1;
    }
    let mut fs = zero_filestat();
    let e = unsafe sc_wasi_path_filestat_get(
        fd,
        LOOKUP_SYMLINK_FOLLOW,
        rel as *const char,
        strlen(rel as *const char),
        &mut fs,
    );
    if e != 0 {
        return fail(e);
    }
    if fs.filetype != FILETYPE_DIRECTORY {
        set_errno(ENOTDIR);
        return -1;
    }
    let pl = strlen(pre as *const char);
    let copy_rel = !(unsafe rel[0] == 46 && unsafe rel[1] == 0);
    let mid = copy_rel && pl != 0;
    let rl = if copy_rel {
        strlen(rel as *const char)
    } else {
        0usize
    };
    let n = 1 + pl + mid as usize + rl;
    let c = heap_alloc(n + 1) as *mut u8;
    if c == null {
        set_errno(ENOMEM);
        return -1;
    }
    unsafe c[0] = 47;
    copy(unsafe (c + 1), pre, pl);
    if mid {
        unsafe c[1 + pl] = 47;
    }
    copy(unsafe (c + (1 + pl + mid as usize)), rel, rl);
    unsafe c[n] = 0;
    lock_acquire(unsafe &mut FS_LOCK);
    if unsafe CWD_OWN {
        heap_free(unsafe CWD);
    }
    unsafe CWD = c;
    unsafe CWD_OWN = true;
    lock_release(unsafe &mut FS_LOCK);
    return 0;
}

const O_APPEND: i32 = 1;
const O_NONBLOCK: i32 = 4;
const O_CREAT: i32 = 1 << 12;
const O_DIRECTORY: i32 = 2 << 12;
const O_EXCL: i32 = 4 << 12;
const O_TRUNC: i32 = 8 << 12;
const O_NOFOLLOW: i32 = 0x01000000;
const O_EXEC: i32 = 0x02000000;
const O_RDONLY: i32 = 0x04000000;
const O_SEARCH: i32 = 0x08000000;
const O_WRONLY: i32 = 0x10000000;
const O_RDWR: i32 = O_RDONLY | O_WRONLY;
const O_ACCMODE: i32 = O_EXEC | O_RDWR | O_SEARCH;
const AT_SYMLINK_NOFOLLOW: i32 = 1;
const AT_SYMLINK_FOLLOW: i32 = 2;
const S_IFMT: u32 = 0xf000;
const S_IFBLK: u32 = 0x6000;
const S_IFCHR: u32 = 0x2000;
const S_IFDIR: u32 = 0x4000;
const S_IFLNK: u32 = 0xa000;
const S_IFREG: u32 = 0x8000;
const S_IFSOCK: u32 = 0xc000;

extern "C" "sys/stat.h" {
    pub struct stat {
        pub st_dev: u64,
        pub st_ino: u64,
        pub st_nlink: u64,
        pub st_mode: u32,
        pub st_uid: u32,
        pub st_gid: u32,
        pub __pad0: u32,
        pub st_rdev: u64,
        pub st_size: i64,
        pub st_blksize: isize,
        pub st_blocks: i64,
        pub st_atim: timespec,
        pub st_mtim: timespec,
        pub st_ctim: timespec,
        pub __reserved: [i64; 3],
    }
}

const fn zero_filestat() FileStat {
    return FileStat { dev: 0, ino: 0, filetype: 0, nlink: 0, size: 0, atim: 0, mtim: 0, ctim: 0 };
}

const fn ts_of(t: u64) timespec {
    return timespec { tv_sec: (t / 1000000000) as i64, tv_nsec: (t % 1000000000) as isize };
}

const fn put_stat(fs: &FileStat, out: *mut stat) {
    let mode = if fs.filetype == 1 {
        S_IFBLK
    } else if fs.filetype == 2 {
        S_IFCHR
    } else if fs.filetype == 3 {
        S_IFDIR
    } else if fs.filetype == 4 {
        S_IFREG
    } else if fs.filetype == 5 || fs.filetype == 6 {
        S_IFSOCK
    } else if fs.filetype == 7 {
        S_IFLNK
    } else {
        0u32
    };
    unsafe *out = stat {
        st_dev: fs.dev,
        st_ino: fs.ino,
        st_nlink: fs.nlink,
        st_mode: mode,
        st_uid: 0,
        st_gid: 0,
        __pad0: 0,
        st_rdev: 0,
        st_size: fs.size as i64,
        st_blksize: 0,
        st_blocks: 0,
        st_atim: ts_of(fs.atim),
        st_mtim: ts_of(fs.mtim),
        st_ctim: ts_of(fs.ctim),
        __reserved: [0i64; 3],
    };
}

fn open_at(dirfd: i32, path: *const u8, oflag: i32) i32 {
    let mut max = ~(RIGHTS_FD_DATASYNC | RIGHTS_FD_READ | RIGHTS_FD_WRITE | RIGHTS_FD_ALLOCATE | RIGHTS_FD_READDIR | RIGHTS_FD_FILESTAT_SET_SIZE);
    let acc = oflag & O_ACCMODE;
    if acc == O_RDONLY || acc == O_WRONLY || acc == O_RDWR {
        if (oflag & O_RDONLY) != 0 {
            max |= RIGHTS_FD_READ | RIGHTS_FD_READDIR;
        }
        if (oflag & O_WRONLY) != 0 {
            max |= RIGHTS_FD_DATASYNC | RIGHTS_FD_WRITE | RIGHTS_FD_ALLOCATE | RIGHTS_FD_FILESTAT_SET_SIZE;
        }
    } else if acc != O_EXEC && acc != O_SEARCH {
        set_errno(EINVAL);
        return -1;
    }
    let mut st = FdStat { filetype: 0, flags: 0, rights_base: 0, rights_inheriting: 0 };
    let e = unsafe sc_wasi_fd_fdstat_get(dirfd, &mut st);
    if e != 0 {
        return fail(e);
    }
    let lookup = if (oflag & O_NOFOLLOW) == 0 {
        LOOKUP_SYMLINK_FOLLOW
    } else {
        0u32
    };
    let mut fd: i32 = -1;
    let e2 = unsafe sc_wasi_path_open(
        dirfd,
        lookup,
        path as *const char,
        strlen(path as *const char),
        (oflag >> 12 & 0xfff) as u16,
        max & st.rights_inheriting,
        st.rights_inheriting,
        (oflag & 0xfff) as u16,
        &mut fd,
    );
    if e2 != 0 {
        return fail(e2);
    }
    return fd;
}

/// Opens or creates `path` relative to preopened WASI directories with `oflag`.
@export("open")
pub fn open(path: *const char, oflag: i32, ...) i32 {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    return open_at(dirfd, rel, oflag);
}

/// Creates or truncates `path` for writing with `mode` (`O_WRONLY | O_CREAT | O_TRUNC`).
@export("creat")
pub fn creat(path: *const char, mode: u32) i32 {
    return open(path, O_WRONLY | O_CREAT | O_TRUNC, mode);
}

/// Closes file descriptor `fd`, returning `0` on success or `-1` on error.
@export("close")
pub fn close(fd: i32) i32 {
    let e = unsafe sc_wasi_fd_close(fd);
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Reads up to `n` bytes from descriptor `fd` into `buf`, returning bytes read or `-1`.
@export("read")
pub fn read(fd: i32, buf: *mut void, n: usize) isize {
    let iov = IoVec { buf: buf as *const u8, len: n };
    let mut got: usize = 0;
    let e = unsafe sc_wasi_fd_read(fd, &iov, 1, &mut got);
    if e != 0 {
        set_errno(
            if e == ENOTCAPABLE as u16 {
                EBADF
            } else {
                e
            },
        );
        return -1;
    }
    return got as isize;
}

/// Writes up to `n` bytes from `buf` to descriptor `fd`, returning bytes written or `-1`.
@export("write")
pub fn write(fd: i32, buf: *const void, n: usize) isize {
    let iov = IoVec { buf: buf as *const u8, len: n };
    let mut put: usize = 0;
    let e = unsafe sc_wasi_fd_write(fd, &iov, 1, &mut put);
    if e != 0 {
        set_errno(
            if e == ENOTCAPABLE as u16 {
                EBADF
            } else {
                e
            },
        );
        return -1;
    }
    return put as isize;
}

/// Reads up to `n` bytes from `fd` at `offset` without altering the file cursor.
@export("pread")
pub fn pread(fd: i32, buf: *mut void, n: usize, offset: i64) isize {
    if offset < 0 {
        set_errno(EINVAL);
        return -1;
    }
    let iov = IoVec { buf: buf as *const u8, len: n };
    let mut got: usize = 0;
    let e = unsafe sc_wasi_fd_pread(fd, &iov, 1, offset as u64, &mut got);
    if e != 0 {
        set_errno(
            if e == ENOTCAPABLE as u16 {
                EBADF
            } else {
                e
            },
        );
        return -1;
    }
    return got as isize;
}

/// Writes up to `n` bytes to `fd` at `offset` without altering the file cursor.
@export("pwrite")
pub fn pwrite(fd: i32, buf: *const void, n: usize, offset: i64) isize {
    if offset < 0 {
        set_errno(EINVAL);
        return -1;
    }
    let iov = IoVec { buf: buf as *const u8, len: n };
    let mut put: usize = 0;
    let e = unsafe sc_wasi_fd_pwrite(fd, &iov, 1, offset as u64, &mut put);
    if e != 0 {
        set_errno(
            if e == ENOTCAPABLE as u16 {
                EBADF
            } else {
                e
            },
        );
        return -1;
    }
    return put as isize;
}

/// Repositions the file offset of `fd` according to `offset` and `whence`.
@export("lseek")
pub fn lseek(fd: i32, offset: i64, whence: i32) i64 {
    return seek(fd, offset, whence);
}

/// Returns the current file offset of `fd` without moving the cursor.
@export("__wasilibc_tell")
pub fn wasilibc_tell(fd: i32) i64 {
    return seek(fd, 0, 1);
}

fn seek(fd: i32, offset: i64, whence: i32) i64 {
    let mut at: u64 = 0;
    let e = unsafe sc_wasi_fd_seek(fd, offset, whence as u8, &mut at);
    if e != 0 {
        set_errno(
            if e == ENOTCAPABLE as u16 {
                ESPIPE
            } else {
                e
            },
        );
        return -1;
    }
    return at as i64;
}

/// Flushes data and metadata of `fd` to storage via WASI `fd_sync`.
@export("fsync")
pub fn fsync(fd: i32) i32 {
    let e = unsafe sc_wasi_fd_sync(fd);
    if e != 0 {
        set_errno(
            if e == ENOTCAPABLE as u16 {
                EINVAL
            } else {
                e
            },
        );
        return -1;
    }
    return 0;
}

/// Returns `1` if `fd` refers to a character device/TTY, else `0`.
@export("isatty")
pub fn isatty(fd: i32) i32 {
    let mut st = FdStat { filetype: 0, flags: 0, rights_base: 0, rights_inheriting: 0 };
    let e = unsafe sc_wasi_fd_fdstat_get(fd, &mut st);
    if e != 0 {
        set_errno(e);
        return 0;
    }
    if st.filetype != FILETYPE_CHARACTER_DEVICE || (st.rights_base & (RIGHTS_FD_SEEK | RIGHTS_FD_TELL)) != 0 {
        set_errno(ENOTTY);
        return 0;
    }
    return 1;
}

/// Performs file-descriptor control operation `cmd` on `fd`.
@export("fcntl")
pub fn fcntl(fd: i32, cmd: i32, ...) i32 {
    if cmd == 1 {
        return 1;
    }
    if cmd == 2 {
        return 0;
    }
    if cmd == 3 {
        let mut st = FdStat { filetype: 0, flags: 0, rights_base: 0, rights_inheriting: 0 };
        let e = unsafe sc_wasi_fd_fdstat_get(fd, &mut st);
        if e != 0 {
            return fail(e);
        }
        let mut fl = st.flags as i32;
        if (st.rights_base & (RIGHTS_FD_READ | RIGHTS_FD_READDIR)) != 0 {
            fl |= if (st.rights_base & RIGHTS_FD_WRITE) != 0 {
                O_RDWR
            } else {
                O_RDONLY
            };
        } else if (st.rights_base & RIGHTS_FD_WRITE) != 0 {
            fl |= O_WRONLY;
        } else {
            fl |= O_SEARCH;
        }
        return fl;
    }
    if cmd == 4 {
        let ap: va_list;
        va_start(ap, cmd);
        let flags = unsafe va_arg(ap, i32);
        va_end(ap);
        let e = unsafe sc_wasi_fd_fdstat_set_flags(fd, (flags & 0xfff) as u16);
        if e != 0 {
            return fail(e);
        }
        return 0;
    }
    set_errno(EINVAL);
    return -1;
}

fn stat_at(path: *const char, out: *mut stat, follow: bool) i32 {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let mut fs = zero_filestat();
    let e = unsafe sc_wasi_path_filestat_get(
        dirfd,
        if follow {
            LOOKUP_SYMLINK_FOLLOW
        } else {
            0u32
        },
        rel as *const char,
        strlen(rel as *const char),
        &mut fs,
    );
    if e != 0 {
        return fail(e);
    }
    put_stat(&fs, out);
    return 0;
}

/// Retrieves file metadata for `path` into `*out`, following symbolic links.
@export("stat")
pub fn c_stat(path: *const char, out: *mut stat) i32 {
    return stat_at(path, out, true);
}

/// Retrieves file metadata for `path` into `*out` without following a final symlink.
@export("lstat")
pub fn lstat(path: *const char, out: *mut stat) i32 {
    return stat_at(path, out, false);
}

/// Retrieves file metadata for open descriptor `fd` into `*out`.
@export("fstat")
pub fn fstat(fd: i32, out: *mut stat) i32 {
    let mut fs = zero_filestat();
    let e = unsafe sc_wasi_fd_filestat_get(fd, &mut fs);
    if e != 0 {
        return fail(e);
    }
    put_stat(&fs, out);
    return 0;
}

/// Creates directory `path` under a preopened WASI root.
@export("mkdir")
pub fn mkdir(path: *const char, _mode: u32) i32 {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let e = unsafe sc_wasi_path_create_directory(dirfd, rel as *const char, strlen(rel as *const char));
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Removes empty directory `path` under a preopened WASI root.
@export("rmdir")
pub fn rmdir(path: *const char) i32 {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let e = unsafe sc_wasi_path_remove_directory(dirfd, rel as *const char, strlen(rel as *const char));
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Unlinks file or symlink `path` under a preopened WASI root.
@export("unlink")
pub fn unlink(path: *const char) i32 {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let e = unsafe sc_wasi_path_unlink_file(dirfd, rel as *const char, strlen(rel as *const char));
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Removes file or empty directory `path`, returning `0` or `-1`.
@export("remove")
pub fn remove(path: *const char) i32 {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let rl = strlen(rel as *const char);
    let e = unsafe sc_wasi_path_unlink_file(dirfd, rel as *const char, rl);
    if e == 0 {
        return 0;
    }
    if e != EISDIR as u16 && e != ENOENT as u16 {
        return fail(e);
    }
    let e2 = unsafe sc_wasi_path_remove_directory(dirfd, rel as *const char, rl);
    if e2 != 0 {
        return fail(
            if e2 == ENOTDIR as u16 {
                ENOENT as u16
            } else {
                e2
            },
        );
    }
    return 0;
}

fn resolve2(a: *const char, b: *const char, fa: &mut i32, ra: &mut *mut u8, fb: &mut i32, rb: &mut *const u8) bool {
    let mut r: *const u8 = null;
    *fa = resolve(a, &mut r);
    if *fa == -1 {
        return false;
    }
    *ra = dup_path(r);
    if *ra == null {
        set_errno(ENOMEM);
        return false;
    }
    *fb = resolve(b, rb);
    if *fb == -1 {
        heap_free(*ra);
        return false;
    }
    return true;
}

/// Renames filesystem entry `from` to `to` across preopened WASI directories.
@export("rename")
pub fn rename(from: *const char, to: *const char) i32 {
    let mut fa: i32 = -1;
    let mut fb: i32 = -1;
    let mut ra: *mut u8 = null;
    let mut rb: *const u8 = null;
    if !resolve2(from, to, &mut fa, &mut ra, &mut fb, &mut rb) {
        return -1;
    }
    let e = unsafe sc_wasi_path_rename(
        fa,
        ra as *const char,
        strlen(ra as *const char),
        fb,
        rb as *const char,
        strlen(rb as *const char),
    );
    heap_free(ra);
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Creates a hard link at `to` referring to `from`.
@export("link")
pub fn link(from: *const char, to: *const char) i32 {
    let mut fa: i32 = -1;
    let mut fb: i32 = -1;
    let mut ra: *mut u8 = null;
    let mut rb: *const u8 = null;
    if !resolve2(from, to, &mut fa, &mut ra, &mut fb, &mut rb) {
        return -1;
    }
    let e = unsafe sc_wasi_path_link(
        fa,
        0,
        ra as *const char,
        strlen(ra as *const char),
        fb,
        rb as *const char,
        strlen(rb as *const char),
    );
    heap_free(ra);
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Creates symbolic link `link` pointing to `target`.
@export("symlink")
pub fn symlink(target: *const char, link: *const char) i32 {
    let mut rel: *const u8 = null;
    let dirfd = resolve(link, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let e = unsafe sc_wasi_path_symlink(target, strlen(target), dirfd, rel as *const char, strlen(rel as *const char));
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Returns `-1` with `ENOSYS` because WASI does not expose POSIX permission bits.
@export("chmod")
pub fn chmod(_path: *const char, _mode: u32) i32 {
    set_errno(ENOSYS);
    return -1;
}

/// Checks whether `path` exists under preopened WASI directories.
@export("access")
pub fn access(path: *const char, _mode: i32) i32 {
    let mut st = stat {
        st_dev: 0,
        st_ino: 0,
        st_nlink: 0,
        st_mode: 0,
        st_uid: 0,
        st_gid: 0,
        __pad0: 0,
        st_rdev: 0,
        st_size: 0,
        st_blksize: 0,
        st_blocks: 0,
        st_atim: timespec { tv_sec: 0, tv_nsec: 0 },
        st_mtim: timespec { tv_sec: 0, tv_nsec: 0 },
        st_ctim: timespec { tv_sec: 0, tv_nsec: 0 },
        __reserved: [0i64; 3],
    };
    return stat_at(path, &mut st, true);
}

const fn utime_args(times: *const timespec, at: &mut u64, mt: &mut u64, fl: &mut u16) bool {
    if times == null {
        *fl = 2 | 8;
        *at = 0;
        *mt = 0;
        return true;
    }
    *fl = 0;
    for k in 0..2 {
        let t = unsafe times[k];
        let mut v: u64 = 0;
        if t.tv_nsec == -1 {
            *fl |= if k == 0 {
                2u16
            } else {
                8u16
            };
        } else if t.tv_nsec != -2 {
            if t.tv_sec < 0 || t.tv_nsec < 0 || t.tv_nsec >= 1000000000 || t.tv_sec as u64 > 18446744072 {
                return false;
            }
            *fl |= if k == 0 {
                1u16
            } else {
                4u16
            };
            v = t.tv_sec as u64 * 1000000000 + t.tv_nsec as u64;
        }
        if k == 0 {
            *at = v;
        } else {
            *mt = v;
        }
    }
    return true;
}

/// Sets access and modification timestamps on `path` via WASI `path_filestat_set_times`.
@export("utimensat")
pub fn utimensat(_dirfd: i32, path: *const char, times: *const timespec, flag: i32) i32 {
    let mut at: u64 = 0;
    let mut mt: u64 = 0;
    let mut fl: u16 = 0;
    if !utime_args(times, &mut at, &mut mt, &mut fl) {
        set_errno(EINVAL);
        return -1;
    }
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let lookup = if (flag & AT_SYMLINK_NOFOLLOW) == 0 {
        LOOKUP_SYMLINK_FOLLOW
    } else {
        0u32
    };
    let e = unsafe sc_wasi_path_filestat_set_times(
        dirfd,
        lookup,
        rel as *const char,
        strlen(rel as *const char),
        at,
        mt,
        fl,
    );
    if e != 0 {
        return fail(e);
    }
    return 0;
}

/// Reads symbolic link `path` into `buf[0..cap]`, returning byte count or `-1`.
@export("readlink")
pub fn readlink(path: *const char, buf: *mut char, cap: usize) isize {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return -1;
    }
    let mut n: usize = 0;
    let e = unsafe sc_wasi_path_readlink(
        dirfd,
        rel as *const char,
        strlen(rel as *const char),
        buf as *mut u8,
        cap,
        &mut n,
    );
    if e != 0 {
        set_errno(e);
        return -1;
    }
    return n as isize;
}

const fn slash_len(s: *const u8) usize {
    let mut i: usize = 0;
    while unsafe s[i] == 47 {
        i += 1;
    }
    return i;
}

/// Resolves `path` to a normalized absolute path within preopened WASI directories.
@export("realpath")
pub fn realpath(path: *const char, out: *mut char) *mut char {
    if path == null {
        set_errno(EINVAL);
        return null;
    }
    let mut stack = [0u8; 4097];
    let mut output = [0u8; 4096];
    let len = strnlen(path, 4097);
    if len == 0 {
        set_errno(ENOENT);
        return null;
    }
    if len >= 4096 {
        set_errno(ENAMETOOLONG);
        return null;
    }
    let mut p = 4097 - len - 1;
    let mut q: usize = 0;
    let mut cnt: usize = 0;
    let mut nup: usize = 0;
    let mut check_dir = false;
    // Push input onto the tail of `stack` and walk components left-to-right, splicing symlink targets in front.
    copy(&mut stack[p], path as *const u8, len + 1);
    loop {
        if stack[p] == 47 {
            check_dir = false;
            nup = 0;
            q = 0;
            output[q] = 47;
            q += 1;
            p += 1;
            if stack[p] == 47 && stack[p + 1] != 47 {
                output[q] = 47;
                q += 1;
            }
            p += slash_len(&stack[p]);
            continue;
        }
        let l0 = chrnul(&stack[p], 47) as usize - (&stack[p]) as usize;
        let mut l = l0;
        if l == 0 && !check_dir {
            break;
        }
        if l == 1 && stack[p] == 46 {
            p += l;
            p += slash_len(&stack[p]);
            continue;
        }
        if q != 0 && output[q - 1] != 47 {
            if p == 0 {
                set_errno(ENAMETOOLONG);
                return null;
            }
            p -= 1;
            stack[p] = 47;
            l += 1;
        }
        if q + l >= 4096 {
            set_errno(ENAMETOOLONG);
            return null;
        }
        copy(&mut output[q], &stack[p], l);
        output[q + l] = 0;
        p += l;
        let mut up = false;
        let mut link = true;
        if l0 == 2 && stack[p - 2] == 46 && stack[p - 1] == 46 {
            up = true;
            if q <= 3 * nup {
                nup += 1;
                q += l;
                p += slash_len(&stack[p]);
                continue;
            }
            if !check_dir {
                link = false;
            }
        }
        // Probe for a symlink at `output[0..q+l]`; on hit, prepend target onto `stack` (max 40 hops).
        if link {
            let k = readlink(((&output[0]) as *const u8) as *const char, ((&mut stack[0]) as *mut u8) as *mut char, p);
            if k == p as isize {
                set_errno(ENAMETOOLONG);
                return null;
            }
            if k == 0 {
                set_errno(ENOENT);
                return null;
            }
            if k > 0 {
                cnt += 1;
                if cnt == 40 {
                    set_errno(ELOOP);
                    return null;
                }
                let ku = k as usize;
                if stack[ku - 1] == 47 {
                    p += slash_len(&stack[p]);
                }
                p -= ku;
                let _ = memmove((&mut stack[p]) as *mut u8, (&stack[0]) as *const u8, ku);
                continue;
            }
            if unsafe ERRNO != EINVAL {
                return null;
            }
        }
        check_dir = false;
        if up {
            while q != 0 && output[q - 1] != 47 {
                q -= 1;
            }
            if q > 1 && (q > 2 || output[0] != 47) {
                q -= 1;
            }
            p += slash_len(&stack[p]);
            continue;
        }
        if l0 != 0 {
            q += l;
        }
        check_dir = stack[p] != 0;
        p += slash_len(&stack[p]);
    }
    output[q] = 0;
    // Anchor relative paths against `getcwd` and collapse any remaining leading `..` hops (`nup`).
    if output[0] != 47 {
        if getcwd(((&mut stack[0]) as *mut u8) as *mut char, 4097) == null {
            return null;
        }
        let mut l = strlen(((&stack[0]) as *const u8) as *const char);
        let mut pp: usize = 0;
        while nup > 0 {
            nup -= 1;
            while l > 1 && stack[l - 1] != 47 {
                l -= 1;
            }
            if l > 1 {
                l -= 1;
            }
            pp += 2;
            if pp < q {
                pp += 1;
            }
        }
        if q - pp != 0 && stack[l - 1] != 47 {
            stack[l] = 47;
            l += 1;
        }
        if l + (q - pp) + 1 >= 4096 {
            set_errno(ENAMETOOLONG);
            return null;
        }
        let _ = memmove((&mut output[l]) as *mut u8, (&output[pp]) as *const u8, q - pp + 1);
        copy(&mut output[0], &stack[0], l);
        q = l + q - pp;
    }
    if out != null {
        copy(out as *mut u8, &output[0], q + 1);
        return out;
    }
    return strdup(((&output[0]) as *const u8) as *const char);
}

extern "C" "dirent.h" {
    pub type DIR;
    @import("struct dirent")
    @layout(16, 8)
    pub type dirent;
}

// Backing state for WASI `DIR*` directory streams buffered over `fd_readdir`.
struct Dir {
    pub fd: i32,
    // Opaque WASI `dircookie` cursor for resuming `fd_readdir`.
    pub cookie: u64,
    // Raw buffer receiving packed WASI `dirent` records.
    pub buf: *mut u8,
    pub done: usize,
    pub size: usize,
    pub used: usize,
    // Reusable POSIX `struct dirent` returned to `readdir` callers.
    pub ent: *mut u8,
    pub ent_size: usize,
}

const DIRENT_BUF: usize = 4096;
const WDIRENT: usize = 24;

fn grow_buf(buf: &mut *mut u8, size: &mut usize, want: usize) bool {
    if *size >= want {
        return true;
    }
    let mut n = *size;
    while n < want {
        n *= 2;
    }
    let nb = realloc(*buf, n) as *mut u8;
    if nb == null {
        return false;
    }
    *buf = nb;
    *size = n;
    return true;
}

/// Opens directory `path` for iteration and returns a `DIR` stream, or `null` on error.
@export("opendir")
pub fn opendir(path: *const char) *mut DIR {
    let mut rel: *const u8 = null;
    let dirfd = resolve(path, &mut rel);
    if dirfd == -1 {
        return null;
    }
    let fd = open_at(dirfd, rel, O_RDONLY | O_NONBLOCK | O_DIRECTORY);
    if fd == -1 {
        return null;
    }
    let d = malloc(sizeof(Dir)) as *mut Dir;
    let buf = malloc(DIRENT_BUF) as *mut u8;
    if d == null || buf == null {
        free(d);
        free(buf);
        let _ = close(fd);
        return null;
    }
    let mut used: usize = 0;
    let e = unsafe sc_wasi_fd_readdir(fd, buf, DIRENT_BUF, 0, &mut used);
    if e != 0 {
        free(buf);
        free(d);
        let _ = close(fd);
        set_errno(e);
        return null;
    }
    unsafe *d = Dir { fd: fd, cookie: 0, buf: buf, done: 0, size: DIRENT_BUF, used: used, ent: null, ent_size: 1 };
    return d as *mut DIR;
}

const fn rd_u64(p: *const u8) u64 {
    let mut v: u64 = 0;
    for i in 0..8 {
        v |= (unsafe p[i]) as u64 << (8 * i) as u64;
    }
    return v;
}

const fn rd_u32(p: *const u8) u32 {
    let mut v: u32 = 0;
    for i in 0..4 {
        v |= (unsafe p[i]) as u32 << (8 * i) as u32;
    }
    return v;
}

const fn dt_of(m: u32) u8 {
    let t = m & S_IFMT;
    return if t == S_IFBLK {
        1u8
    } else if t == S_IFCHR {
        2u8
    } else if t == S_IFDIR {
        3u8
    } else if t == S_IFREG {
        4u8
    } else if t == S_IFSOCK {
        20u8
    } else if t == S_IFLNK {
        7u8
    } else {
        0u8
    };
}

/// Reads the next entry from directory stream `dir`, or `null` at end or error.
@export("readdir")
pub fn readdir(dir: *mut DIR) *mut dirent {
    let d = dir as *mut Dir;
    loop {
        let left = unsafe (*d).used - unsafe (*d).done;
        let mut refill = false;
        if left < WDIRENT {
            if unsafe (*d).used < unsafe (*d).size {
                return null;
            }
            refill = true;
        } else {
            let at = unsafe ((*d).buf + (*d).done);
            let next = rd_u64(at);
            let ino = rd_u64(unsafe (at + 8));
            let nl = rd_u32(unsafe (at + 16)) as usize;
            let kind = unsafe at[20];
            let esize = WDIRENT + nl;
            if nl == 0 {
                unsafe (*d).done += esize;
                continue;
            }
            if left < esize {
                if !grow_buf(unsafe &mut (*d).buf, unsafe &mut (*d).size, esize) {
                    return null;
                }
                refill = true;
            } else {
                let name = unsafe (at + WDIRENT);
                if memchr(name, 0, nl) != null {
                    unsafe (*d).done += esize;
                    continue;
                }
                if !grow_buf(unsafe &mut (*d).ent, unsafe &mut (*d).ent_size, 9 + nl + 1) {
                    return null;
                }
                let ent = unsafe (*d).ent;
                copy(unsafe (ent + 9), name, nl);
                unsafe ent[9 + nl] = 0;
                let mut d_ino = ino;
                let mut d_type = kind;
                if ino == 0 && strcmp((unsafe (ent + 9)) as *const char, "..".ptr() as *const char) != 0 {
                    let mut fs = zero_filestat();
                    let e = unsafe sc_wasi_path_filestat_get((*d).fd, 0, (ent + 9) as *const char, nl, &mut fs);
                    if e != 0 {
                        if e == ENOENT as u16 {
                            unsafe (*d).done += esize;
                            continue;
                        }
                        set_errno(e);
                        return null;
                    }
                    let mut st = stat {
                        st_dev: 0,
                        st_ino: 0,
                        st_nlink: 0,
                        st_mode: 0,
                        st_uid: 0,
                        st_gid: 0,
                        __pad0: 0,
                        st_rdev: 0,
                        st_size: 0,
                        st_blksize: 0,
                        st_blocks: 0,
                        st_atim: timespec { tv_sec: 0, tv_nsec: 0 },
                        st_mtim: timespec { tv_sec: 0, tv_nsec: 0 },
                        st_ctim: timespec { tv_sec: 0, tv_nsec: 0 },
                        __reserved: [0i64; 3],
                    };
                    put_stat(&fs, &mut st);
                    d_ino = st.st_ino;
                    d_type = dt_of(st.st_mode);
                }
                unsafe *(ent as *mut u64) = d_ino;
                unsafe ent[8] = d_type;
                unsafe (*d).cookie = next;
                unsafe (*d).done += esize;
                return ent as *mut dirent;
            }
        }
        if refill {
            unsafe (*d).used = unsafe (*d).size;
            unsafe (*d).done = unsafe (*d).size;
            let mut used: usize = 0;
            let e = unsafe sc_wasi_fd_readdir((*d).fd, (*d).buf, (*d).size, (*d).cookie, &mut used);
            if e != 0 {
                set_errno(e);
                return null;
            }
            unsafe (*d).used = used;
            unsafe (*d).done = 0;
        }
    }
}

/// Closes directory stream `dir` and releases its descriptor and buffer.
@export("closedir")
pub fn closedir(dir: *mut DIR) i32 {
    let d = dir as *mut Dir;
    let fd = unsafe (*d).fd;
    free(unsafe (*d).buf);
    free(unsafe (*d).ent);
    free(d);
    return close(fd);
}

/// Resets directory stream `dir` to the beginning of the directory.
@export("rewinddir")
pub const fn rewinddir(dir: *mut DIR) {
    let d = dir as *mut Dir;
    unsafe (*d).cookie = 0;
    unsafe (*d).used = unsafe (*d).size;
    unsafe (*d).done = unsafe (*d).size;
}

extern "C" "poll.h" {
    pub struct pollfd {
        pub fd: i32,
        pub events: i16,
        pub revents: i16,
    }
}

const POLLRDNORM: i16 = 1;
const POLLWRNORM: i16 = 2;
const POLLERR: i16 = 0x1000;
const POLLHUP: i16 = 0x2000;
const POLLNVAL: i16 = 0x4000;

/// Polls `fds[0..nfds]` for readiness with `timeout` milliseconds via WASI `poll_oneoff`.
@export("poll")
pub fn poll(fds: *mut pollfd, nfds: usize, timeout: i32) i32 {
    let max = 2 * nfds + 1;
    let subs = heap_alloc(max * sizeof(Subscription)) as *mut Subscription;
    let evs = heap_alloc(max * sizeof(Event)) as *mut Event;
    if subs == null || evs == null {
        heap_free(subs);
        heap_free(evs);
        set_errno(ENOMEM);
        return -1;
    }
    // Build WASI read/write readiness subscriptions plus optional monotonic/realtime timeout.
    let mut n: usize = 0;
    for i in 0..nfds {
        let pf = unsafe &mut fds[i];
        if pf.fd < 0 {
            continue;
        }
        let mut made = false;
        for k in 0..2 {
            let bit = if k == 0 {
                POLLRDNORM
            } else {
                POLLWRNORM
            };
            if (pf.events & bit) != 0 {
                unsafe subs[n] = Subscription {
                    userdata: ((pf as *mut pollfd) as usize) as u64,
                    tag: if k == 0 {
                        EVENTTYPE_FD_READ
                    } else {
                        EVENTTYPE_FD_WRITE
                    },
                    pad: [0u8; 7],
                    id: pf.fd as u32,
                    timeout: 0,
                    precision: 0,
                    flags: 0,
                };
                n += 1;
                made = true;
            }
        }
        if !made {
            heap_free(subs);
            heap_free(evs);
            set_errno(ENOSYS);
            return -1;
        }
    }
    if timeout >= 0 {
        unsafe subs[n] = Subscription {
            userdata: 0,
            tag: EVENTTYPE_CLOCK,
            pad: [0u8; 7],
            id: CLOCK_REALTIME,
            timeout: timeout as u64 * 1000000,
            precision: 0,
            flags: 0,
        };
        n += 1;
    }
    // Wait via `poll_oneoff`, then translate WASI events and error codes back into `pollfd.revents`.
    let mut got: usize = 0;
    let e = unsafe sc_wasi_poll_oneoff(subs, evs, n, &mut got);
    if e != 0 {
        heap_free(subs);
        heap_free(evs);
        set_errno(
            if n == 0 {
                ENOTSUP
            } else {
                e
            },
        );
        return -1;
    }
    for i in 0..nfds {
        unsafe fds[i].revents = 0;
    }
    for i in 0..got {
        let ev = unsafe evs[i];
        if ev.kind == EVENTTYPE_FD_READ || ev.kind == EVENTTYPE_FD_WRITE {
            let pf = addr_mut::<pollfd>(ev.userdata as usize);
            if ev.error == EBADF as u16 {
                unsafe (*pf).revents |= POLLNVAL;
            } else if ev.error == EPIPE as u16 {
                unsafe (*pf).revents |= POLLHUP;
            } else if ev.error != 0 {
                unsafe (*pf).revents |= POLLERR;
            } else {
                unsafe (*pf).revents |= if ev.kind == EVENTTYPE_FD_READ {
                    POLLRDNORM
                } else {
                    POLLWRNORM
                };
                if (ev.rwflags & EVENT_HANGUP) != 0 {
                    unsafe (*pf).revents |= POLLHUP;
                }
            }
        }
    }
    heap_free(subs);
    heap_free(evs);
    let mut ready: i32 = 0;
    for i in 0..nfds {
        if (unsafe fds[i].revents & POLLHUP) != 0 {
            unsafe fds[i].revents &= ~POLLWRNORM;
        }
        if unsafe fds[i].revents != 0 {
            ready += 1;
        }
    }
    return ready;
}

extern "C" "stdio.h" {
    pub type FILE;
}

// Buffered `FILE` stream backing WASI `stdio.h` operations.
// Linked into `OPEN_STREAMS` for flush-all on `fflush(null)` and process exit.
struct Stream {
    pub fd: i32,
    // Bitmask of `F_READ`/`F_WRITE`/`F_EOF`/`F_ERR`/`F_LINE`/`F_UNBUF`/`F_OWNBUF`.
    pub flags: u32,
    pub buf: *mut u8,
    pub cap: usize,
    // Active read window `buf[rpos..rend]`.
    pub rpos: usize,
    pub rend: usize,
    // Buffered pending write bytes `buf[0..wlen]`.
    pub wlen: usize,
    // Per-stream futex lock; strict lock order is `STDIO_LOCK` -> `stream.lock` (-> `STD_OUT.lock`).
    pub lock: i32,
    pub next: *mut Stream,
}

const F_READ: u32 = 1;
const F_WRITE: u32 = 2;
const F_EOF: u32 = 4;
const F_ERR: u32 = 8;
const F_LINE: u32 = 16;
const F_NOBUF: u32 = 32;
const F_SET: u32 = 64;
const F_STD: u32 = 128;

const BUFSIZ: usize = 4096;
const EOF: i32 = -1;

static mut STD_IN: Stream = Stream {
    fd: 0,
    flags: F_READ | F_SET | F_STD,
    buf: null,
    cap: 0,
    rpos: 0,
    rend: 0,
    wlen: 0,
    lock: 0,
    next: null,
};
static mut STD_OUT: Stream = Stream {
    fd: 1,
    flags: F_WRITE | F_STD,
    buf: null,
    cap: 0,
    rpos: 0,
    rend: 0,
    wlen: 0,
    lock: 0,
    next: null,
};
static mut STD_ERR: Stream = Stream {
    fd: 2,
    flags: F_WRITE | F_NOBUF | F_SET | F_STD,
    buf: null,
    cap: 0,
    rpos: 0,
    rend: 0,
    wlen: 0,
    lock: 0,
    next: null,
};
static mut OPEN: *mut Stream = null;
static mut STDIO_LOCK: i32 = 0;

/// Returns the `FILE` stream corresponding to standard descriptor `fd` (`0`, `1`, or `2`).
@export("sc_stdio_stream")
pub fn stdio_stream(fd: i32) *mut FILE {
    if fd == 0 {
        return ((unsafe &mut STD_IN) as *mut Stream) as *mut FILE;
    }
    if fd == 1 {
        return ((unsafe &mut STD_OUT) as *mut Stream) as *mut FILE;
    }
    return ((unsafe &mut STD_ERR) as *mut Stream) as *mut FILE;
}

const fn st<'a>(f: *mut FILE) &'a mut Stream {
    return unsafe &mut *(f as *mut Stream);
}

fn settle(f: &mut Stream) {
    if (f.flags & F_SET) == 0 {
        f.flags |= F_SET;
        if f.fd == 1 && isatty(1) != 0 {
            f.flags |= F_LINE;
        }
    }
    if f.cap == 0 && (f.flags & F_NOBUF) == 0 {
        let b = heap_alloc(BUFSIZ) as *mut u8;
        if b == null {
            f.flags |= F_NOBUF;
        } else {
            f.buf = b;
            f.cap = BUFSIZ;
        }
    }
}

fn write_all(f: &mut Stream, p: *const u8, n: usize) bool {
    let mut done: usize = 0;
    while done < n {
        let w = write(f.fd, unsafe (p + done), n - done);
        if w <= 0 {
            f.flags |= F_ERR;
            return false;
        }
        done += w as usize;
    }
    return true;
}

fn flush_out(f: &mut Stream) bool {
    if f.wlen == 0 {
        return true;
    }
    let n = f.wlen;
    f.wlen = 0;
    return write_all(f, f.buf, n);
}

fn drop_input(f: &mut Stream) {
    if f.rend > f.rpos {
        let _ = lseek(f.fd, 0 - (f.rend - f.rpos) as i64, 1);
    }
    f.rpos = 0;
    f.rend = 0;
}

fn put_bytes(f: &mut Stream, p: *const u8, n: usize) usize {
    if (f.flags & F_WRITE) == 0 {
        f.flags |= F_ERR;
        set_errno(EBADF);
        return 0;
    }
    if f.rend != 0 {
        drop_input(f);
    }
    settle(f);
    if (f.flags & F_NOBUF) != 0 {
        return if write_all(f, p, n) {
            n
        } else {
            0usize
        };
    }
    if f.wlen + n > f.cap {
        if !flush_out(f) {
            return 0;
        }
        if n >= f.cap {
            return if write_all(f, p, n) {
                n
            } else {
                0usize
            };
        }
    }
    copy(unsafe (f.buf + f.wlen), p, n);
    f.wlen += n;
    if (f.flags & F_LINE) != 0 && memchr(p, 10, n) != null && !flush_out(f) {
        return 0;
    }
    return n;
}

fn fill_input(f: &mut Stream, keep: usize) bool {
    if (f.flags & F_READ) == 0 {
        f.flags |= F_ERR;
        set_errno(EBADF);
        return false;
    }
    if f.fd == 0 && f as *mut Stream != (unsafe &mut STD_OUT) as *mut Stream {
        lock_acquire(unsafe &mut STD_OUT.lock);
        if unsafe STD_OUT.wlen != 0 {
            let _ = flush_out(unsafe &mut STD_OUT);
        }
        lock_release(unsafe &mut STD_OUT.lock);
    }
    if !flush_out(f) {
        return false;
    }
    settle(f);
    if f.cap == 0 {
        let b = heap_alloc(BUFSIZ) as *mut u8;
        if b == null {
            f.flags |= F_ERR;
            set_errno(ENOMEM);
            return false;
        }
        f.buf = b;
        f.cap = BUFSIZ;
    }
    if keep != 0 {
        let _ = memmove(f.buf, unsafe (f.buf + (f.rpos - keep)), keep);
    }
    let want = if (f.flags & F_NOBUF) != 0 {
        1usize
    } else {
        f.cap - keep
    };
    let r = read(f.fd, unsafe (f.buf + keep), want);
    f.rpos = keep;
    if r <= 0 {
        f.flags |= if r == 0 {
            F_EOF
        } else {
            F_ERR
        };
        f.rend = keep;
        return false;
    }
    f.rend = keep + r as usize;
    return true;
}

fn get_byte(f: &mut Stream) i32 {
    if f.rpos == f.rend && !fill_input(f, 0) {
        return EOF;
    }
    let c = (unsafe f.buf[f.rpos]) as i32;
    f.rpos += 1;
    return c;
}

fn mode_flags(mode: *const char) i32 {
    let m = mode as *const u8;
    let c = unsafe m[0];
    if c != 114 && c != 119 && c != 97 {
        set_errno(EINVAL);
        return -1;
    }
    let plus = unsafe *chrnul(m, 43) != 0;
    let mut fl = if plus {
        O_RDWR
    } else if c == 114 {
        O_RDONLY
    } else {
        O_WRONLY
    };
    if unsafe *chrnul(m, 120) != 0 {
        fl |= O_EXCL;
    }
    if c != 114 {
        fl |= O_CREAT;
    }
    if c == 119 {
        fl |= O_TRUNC;
    }
    if c == 97 {
        fl |= O_APPEND;
    }
    return fl;
}

fn new_stream(fd: i32, fl: i32) *mut Stream {
    let f = heap_alloc(sizeof(Stream)) as *mut Stream;
    if f == null {
        set_errno(ENOMEM);
        return null;
    }
    let mut flags: u32 = F_SET;
    if (fl & O_RDONLY) != 0 {
        flags |= F_READ;
    }
    if (fl & O_WRONLY) != 0 {
        flags |= F_WRITE;
    }
    lock_acquire(unsafe &mut STDIO_LOCK);
    unsafe *f = Stream {
        fd: fd,
        flags: flags,
        buf: null,
        cap: 0,
        rpos: 0,
        rend: 0,
        wlen: 0,
        lock: 0,
        next: unsafe OPEN,
    };
    unsafe OPEN = f;
    lock_release(unsafe &mut STDIO_LOCK);
    return f;
}

/// Opens file `path` as a buffered `FILE` stream according to `mode`.
@export("fopen")
pub fn fopen(path: *const char, mode: *const char) *mut FILE {
    let fl = mode_flags(mode);
    if fl < 0 {
        return null;
    }
    let fd = open(path, fl);
    if fd < 0 {
        return null;
    }
    let f = new_stream(fd, fl);
    if f == null {
        let _ = close(fd);
    }
    return f as *mut FILE;
}

/// Wraps open file descriptor `fd` in a buffered `FILE` stream according to `mode`.
@export("fdopen")
pub fn fdopen(fd: i32, mode: *const char) *mut FILE {
    let fl = mode_flags(mode);
    if fl < 0 {
        return null;
    }
    return new_stream(fd, fl) as *mut FILE;
}

/// Closes stream `f` and reopens it on `path` with `mode`.
@export("freopen")
pub fn freopen(path: *const char, mode: *const char, f: *mut FILE) *mut FILE {
    let s = st(f);
    lock_acquire(&mut s.lock);
    let _ = flush_out(s);
    if path == null {
        lock_release(&mut s.lock);
        set_errno(EBADF);
        let _ = fclose(f);
        return null;
    }
    let fl = mode_flags(mode);
    let fd = if fl < 0 {
        -1
    } else {
        open(path, fl)
    };
    if fd < 0 {
        lock_release(&mut s.lock);
        let _ = fclose(f);
        return null;
    }
    if unsafe sc_wasi_fd_renumber(fd, s.fd) != 0 {
        lock_release(&mut s.lock);
        let _ = close(fd);
        let _ = fclose(f);
        return null;
    }
    s.flags = s.flags & (F_STD | F_NOBUF | F_LINE | F_SET) | if (fl & O_RDONLY) != 0 {
        F_READ
    } else {
        0u32
    } | if (fl & O_WRONLY) != 0 {
        F_WRITE
    } else {
        0u32
    };
    s.rpos = 0;
    s.rend = 0;
    s.wlen = 0;
    lock_release(&mut s.lock);
    return f;
}

/// Flushes and closes buffered stream `f`, releasing its resources.
@export("fclose")
pub fn fclose(f: *mut FILE) i32 {
    let me = f as *mut Stream;
    lock_acquire(unsafe &mut STDIO_LOCK);
    let s = st(f);
    lock_acquire(&mut s.lock);
    let mut r: i32 = 0;
    if !flush_out(s) {
        r = EOF;
    }
    if close(s.fd) != 0 {
        r = EOF;
    }
    if (s.flags & F_STD) != 0 {
        s.flags &= ~(F_READ | F_WRITE);
        lock_release(&mut s.lock);
        lock_release(unsafe &mut STDIO_LOCK);
        return r;
    }
    if unsafe OPEN == me {
        unsafe OPEN = s.next;
    } else {
        let mut p = unsafe OPEN;
        while p != null && unsafe (*p).next != me {
            p = unsafe (*p).next;
        }
        if p != null {
            unsafe (*p).next = s.next;
        }
    }
    let buf = s.buf;
    lock_release(&mut s.lock);
    lock_release(unsafe &mut STDIO_LOCK);
    heap_free(buf);
    heap_free(me);
    return r;
}

fn flush_all() bool {
    lock_acquire(unsafe &mut STDIO_LOCK);
    lock_acquire(unsafe &mut STD_OUT.lock);
    let ok_out = flush_out(unsafe &mut STD_OUT);
    lock_release(unsafe &mut STD_OUT.lock);
    lock_acquire(unsafe &mut STD_ERR.lock);
    let ok_err = flush_out(unsafe &mut STD_ERR);
    lock_release(unsafe &mut STD_ERR.lock);
    let mut ok = ok_out && ok_err;
    let mut p = unsafe OPEN;
    while p != null {
        lock_acquire(&mut unsafe (*p).lock);
        ok = flush_out(unsafe &mut *p) && ok;
        lock_release(&mut unsafe (*p).lock);
        p = unsafe (*p).next;
    }
    lock_release(unsafe &mut STDIO_LOCK);
    return ok;
}

/// Flushes buffered output for `f` (or all open output streams when `f == null`).
@export("fflush")
pub fn fflush(f: *mut FILE) i32 {
    if f == null {
        return if flush_all() {
            0
        } else {
            EOF
        };
    }
    let s = st(f);
    lock_acquire(&mut s.lock);
    if !flush_out(s) {
        lock_release(&mut s.lock);
        return EOF;
    }
    if s.rend != 0 {
        drop_input(s);
    }
    lock_release(&mut s.lock);
    return 0;
}

/// Configures buffering mode (`_IOFBF`, `_IOLBF`, `_IONBF`) on stream `f`.
@export("setvbuf")
pub fn setvbuf(f: *mut FILE, _buf: *mut char, mode: i32, _size: usize) i32 {
    let s = st(f);
    lock_acquire(&mut s.lock);
    let _ = flush_out(s);
    s.flags = s.flags & ~(F_LINE | F_NOBUF) | F_SET;
    if mode == 1 {
        s.flags |= F_LINE;
    } else if mode == 2 {
        s.flags |= F_NOBUF;
    } else if mode != 0 {
        lock_release(&mut s.lock);
        return -1;
    }
    lock_release(&mut s.lock);
    return 0;
}

/// Reads up to `count` items of `size` bytes from stream `f` into `p`.
@export("fread")
pub fn fread(p: *mut void, size: usize, count: usize, f: *mut FILE) usize {
    let total = size * count;
    if total == 0 {
        return 0;
    }
    let s = st(f);
    lock_acquire(&mut s.lock);
    let d = p as *mut u8;
    let mut got: usize = 0;
    while got < total {
        if s.rpos < s.rend {
            let n = if s.rend - s.rpos < total - got {
                s.rend - s.rpos
            } else {
                total - got
            };
            copy(unsafe (d + got), unsafe (s.buf + s.rpos), n);
            s.rpos += n;
            got += n;
            continue;
        }
        if (s.flags & F_READ) == 0 {
            s.flags |= F_ERR;
            set_errno(EBADF);
            break;
        }
        if total - got >= BUFSIZ {
            if !flush_out(s) {
                break;
            }
            let r = read(s.fd, unsafe (d + got), total - got);
            if r <= 0 {
                s.flags |= if r == 0 {
                    F_EOF
                } else {
                    F_ERR
                };
                break;
            }
            got += r as usize;
            continue;
        }
        if !fill_input(s, 0) {
            break;
        }
    }
    lock_release(&mut s.lock);
    return got / size;
}

/// Writes up to `count` items of `size` bytes from `p` to stream `f`.
@export("fwrite")
pub fn fwrite(p: *const void, size: usize, count: usize, f: *mut FILE) usize {
    let total = size * count;
    if total == 0 {
        return 0;
    }
    let s = st(f);
    lock_acquire(&mut s.lock);
    let n = put_bytes(s, p as *const u8, total);
    lock_release(&mut s.lock);
    return if n == total {
        count
    } else {
        n / size
    };
}

/// Reads and returns the next unsigned byte from stream `f`, or `EOF`.
@export("fgetc")
pub fn fgetc(f: *mut FILE) i32 {
    let s = st(f);
    lock_acquire(&mut s.lock);
    let r = get_byte(s);
    lock_release(&mut s.lock);
    return r;
}

/// Reads and returns the next unsigned byte from stream `f`, or `EOF`.
@export("getc")
pub fn getc(f: *mut FILE) i32 {
    return fgetc(f);
}

/// Reads and returns the next unsigned byte from `stdin`, or `EOF`.
@export("getchar")
pub fn getchar() i32 {
    lock_acquire(unsafe &mut STD_IN.lock);
    let r = get_byte(unsafe &mut STD_IN);
    lock_release(unsafe &mut STD_IN.lock);
    return r;
}

/// Writes byte `c` to stream `f`, returning the written byte or `EOF`.
@export("fputc")
pub fn fputc(c: i32, f: *mut FILE) i32 {
    let b = c as u8;
    let s = st(f);
    lock_acquire(&mut s.lock);
    let ok = put_bytes(s, &b, 1) == 1;
    lock_release(&mut s.lock);
    if !ok {
        return EOF;
    }
    return b;
}

/// Writes byte `c` to stream `f`, returning the written byte or `EOF`.
@export("putc")
pub fn putc(c: i32, f: *mut FILE) i32 {
    return fputc(c, f);
}

/// Writes byte `c` to `stdout`, returning the written byte or `EOF`.
@export("putchar")
pub fn putchar(c: i32) i32 {
    let b = c as u8;
    lock_acquire(unsafe &mut STD_OUT.lock);
    let ok = put_bytes(unsafe &mut STD_OUT, &b, 1) == 1;
    lock_release(unsafe &mut STD_OUT.lock);
    if !ok {
        return EOF;
    }
    return b;
}

/// Writes NUL-terminated string `s` to stream `f` without appending a newline.
@export("fputs")
pub fn fputs(s: *const char, f: *mut FILE) i32 {
    let n = strlen(s);
    let stream = st(f);
    lock_acquire(&mut stream.lock);
    let ok = put_bytes(stream, s as *const u8, n) == n;
    lock_release(&mut stream.lock);
    if !ok {
        return EOF;
    }
    return 0;
}

/// Writes NUL-terminated string `s` followed by a newline to `stdout`.
@export("puts")
pub fn puts(s: *const char) i32 {
    let n = strlen(s);
    let nl: u8 = 10;
    let out = unsafe &mut STD_OUT;
    lock_acquire(&mut out.lock);
    let ok = put_bytes(out, s as *const u8, n) == n && put_bytes(out, &nl, 1) == 1;
    lock_release(&mut out.lock);
    if !ok {
        return EOF;
    }
    return 0;
}

/// Reads at most `size - 1` bytes up to newline or EOF from `f` into `buf`.
@export("fgets")
pub fn fgets(buf: *mut char, size: i32, f: *mut FILE) *mut char {
    let b = buf as *mut u8;
    if size < 1 {
        return null;
    }
    let max = (size - 1) as usize;
    let mut n: usize = 0;
    let s = st(f);
    lock_acquire(&mut s.lock);
    while n < max {
        let c = get_byte(s);
        if c == EOF {
            if n == 0 || (s.flags & F_ERR) != 0 {
                lock_release(&mut s.lock);
                return null;
            }
            break;
        }
        unsafe b[n] = c as u8;
        n += 1;
        if c == 10 {
            break;
        }
    }
    lock_release(&mut s.lock);
    unsafe b[n] = 0;
    return buf;
}

/// Returns non-zero if the end-of-file indicator is set on stream `f`.
@export("feof")
pub const fn feof(f: *mut FILE) i32 {
    return ((st(f).flags & F_EOF) != 0) as i32;
}

/// Returns non-zero if the error indicator is set on stream `f`.
@export("ferror")
pub const fn ferror(f: *mut FILE) i32 {
    return ((st(f).flags & F_ERR) != 0) as i32;
}

/// Clears the EOF and error indicators on stream `f`.
@export("clearerr")
pub const fn clearerr(f: *mut FILE) {
    st(f).flags &= ~(F_EOF | F_ERR);
}

/// Returns the underlying file descriptor of buffered stream `f`.
@export("fileno")
pub const fn fileno(f: *mut FILE) i32 {
    return st(f).fd;
}

/// Repositions stream `f` by `offset` relative to `whence`, discarding buffered reads.
@export("fseek")
pub fn fseek(f: *mut FILE, offset: isize, whence: i32) i32 {
    let s = st(f);
    lock_acquire(&mut s.lock);
    if !flush_out(s) {
        lock_release(&mut s.lock);
        return -1;
    }
    let mut off = offset as i64;
    if whence == 1 {
        off -= (s.rend - s.rpos) as i64;
    }
    s.rpos = 0;
    s.rend = 0;
    if lseek(s.fd, off, whence) < 0 {
        lock_release(&mut s.lock);
        return -1;
    }
    s.flags &= ~F_EOF;
    lock_release(&mut s.lock);
    return 0;
}

/// Returns the current logical byte offset of stream `f`, or `-1` on error.
@export("ftell")
pub fn ftell(f: *mut FILE) isize {
    let s = st(f);
    lock_acquire(&mut s.lock);
    let at = lseek(s.fd, 0, 1);
    if at < 0 {
        lock_release(&mut s.lock);
        return -1;
    }
    let pos = at + s.wlen as i64 - (s.rend - s.rpos) as i64;
    lock_release(&mut s.lock);
    if pos > 0x7FFFFFFF {
        set_errno(EOVERFLOW);
        return -1;
    }
    return pos as isize;
}

/// Resets stream `f` to byte offset `0` and clears its error indicator.
@export("rewind")
pub fn rewind(f: *mut FILE) {
    let _ = fseek(f, 0, 0);
    let s = st(f);
    lock_acquire(&mut s.lock);
    s.flags &= ~F_ERR;
    lock_release(&mut s.lock);
}

/// Writes `prefix` (if non-empty) and the `strerror(errno)` message to `stderr`.
@export("perror")
pub fn perror(prefix: *const char) {
    let e = unsafe ERRNO;
    let m = strerror(e);
    let nl: u8 = 10;
    let err = unsafe &mut STD_ERR;
    lock_acquire(&mut err.lock);
    if prefix != null && unsafe *prefix != 0 as char {
        let _ = put_bytes(err, prefix as *const u8, strlen(prefix));
        let _ = put_bytes(err, ": ".ptr(), 2);
    }
    let _ = put_bytes(err, m as *const u8, strlen(m));
    let _ = put_bytes(err, &nl, 1);
    lock_release(&mut err.lock);
}

extern "C" "locale.h" {
    pub struct lconv {
        pub decimal_point: *mut char,
        pub thousands_sep: *mut char,
        pub grouping: *mut char,
        pub int_curr_symbol: *mut char,
        pub currency_symbol: *mut char,
        pub mon_decimal_point: *mut char,
        pub mon_thousands_sep: *mut char,
        pub mon_grouping: *mut char,
        pub positive_sign: *mut char,
        pub negative_sign: *mut char,
        pub int_frac_digits: char,
        pub frac_digits: char,
        pub p_cs_precedes: char,
        pub p_sep_by_space: char,
        pub n_cs_precedes: char,
        pub n_sep_by_space: char,
        pub p_sign_posn: char,
        pub n_sign_posn: char,
        pub int_p_cs_precedes: char,
        pub int_p_sep_by_space: char,
        pub int_n_cs_precedes: char,
        pub int_n_sep_by_space: char,
        pub int_p_sign_posn: char,
        pub int_n_sign_posn: char,
    }
}

const LC_CTYPE: i32 = 0;
const LC_ALL: i32 = 6;
const LOCALE_NAME_MAX: usize = 23;
const C_UTF8: str<'static> = "C.UTF-8";

// Interned `locale_t` name node in the static locale linked list.
struct LocName {
    pub name: [u8; 24],
    pub next: *mut LocName,
}

static mut LOC_NAMES: *mut LocName = null;
static mut LOC_CAT: [*const u8; 6] = [null as *const u8; 6];
static mut LOC_ALL: [u8; 144] = [0u8; 144];
static mut LCONV: lconv = lconv {
    decimal_point: null,
    thousands_sep: null,
    grouping: null,
    int_curr_symbol: null,
    currency_symbol: null,
    mon_decimal_point: null,
    mon_thousands_sep: null,
    mon_grouping: null,
    positive_sign: null,
    negative_sign: null,
    int_frac_digits: 0 as char,
    frac_digits: 0 as char,
    p_cs_precedes: 0 as char,
    p_sep_by_space: 0 as char,
    n_cs_precedes: 0 as char,
    n_sep_by_space: 0 as char,
    p_sign_posn: 0 as char,
    n_sign_posn: 0 as char,
    int_p_cs_precedes: 0 as char,
    int_p_sep_by_space: 0 as char,
    int_n_cs_precedes: 0 as char,
    int_n_sep_by_space: 0 as char,
    int_p_sign_posn: 0 as char,
    int_n_sign_posn: 0 as char,
};

fn utf8_ctype() bool {
    return unsafe LOC_CAT[0] != null;
}

/// Returns maximum bytes per multibyte character (`1` in C locale, `4` in UTF-8).
@export("__ctype_get_mb_cur_max")
pub fn ctype_get_mb_cur_max() usize {
    return if utf8_ctype() {
        4usize
    } else {
        1usize
    };
}

fn get_locale(cat: i32, val0: *const u8) *const u8 {
    let mut val = val0;
    if unsafe *val == 0 {
        let vars = ["LC_CTYPE", "LC_NUMERIC", "LC_TIME", "LC_COLLATE", "LC_MONETARY", "LC_MESSAGES"];
        let names = ["LC_ALL", unsafe vars[cat as usize], "LANG"];
        val = C_UTF8.ptr();
        for v in names {
            let e = getenv(v.ptr() as *const char) as *const u8;
            if e != null && unsafe *e != 0 {
                val = e;
                break;
            }
        }
    }
    let mut n: usize = 0;
    while n < LOCALE_NAME_MAX && unsafe val[n] != 0 && unsafe val[n] != 47 {
        n += 1;
    }
    if unsafe val[0] == 46 || unsafe val[n] != 0 {
        val = C_UTF8.ptr();
        n = 7;
    }
    let c = val as *const char;
    if strcmp(c, "C".ptr() as *const char) == 0 || strcmp(c, "POSIX".ptr() as *const char) == 0 {
        return null;
    }
    if strcmp(c, C_UTF8.ptr() as *const char) == 0 {
        return if cat == LC_CTYPE {
            C_UTF8.ptr()
        } else {
            null
        };
    }
    let mut p = unsafe LOC_NAMES;
    while p != null {
        if strcmp(((unsafe &(*p).name[0]) as *const u8) as *const char, c) == 0 {
            return unsafe &(*p).name[0];
        }
        p = unsafe (*p).next;
    }
    let l = heap_alloc(sizeof(LocName)) as *mut LocName;
    if l == null {
        return if cat == LC_CTYPE {
            C_UTF8.ptr()
        } else {
            null
        };
    }
    copy(unsafe &mut (*l).name[0], val, n);
    unsafe (*l).name[n] = 0;
    unsafe (*l).next = unsafe LOC_NAMES;
    unsafe LOC_NAMES = l;
    return unsafe &(*l).name[0];
}

const fn loc_name(l: *const u8) *const u8 {
    return if l == null {
        "C".ptr()
    } else {
        l
    };
}

/// Queries or selects the C/UTF-8 locale for category `cat`.
@export("setlocale")
pub fn setlocale(cat: i32, name: *const char) *mut char {
    if cat as u32 > LC_ALL as u32 {
        return null;
    }
    if cat != LC_ALL {
        if name != null {
            unsafe LOC_CAT[cat as usize] = get_locale(cat, name as *const u8);
        }
        return cast_mut(loc_name(unsafe LOC_CAT[cat as usize]) as *const char);
    }
    if name != null {
        let mut part = [0u8; 24];
        copy(&mut part[0], C_UTF8.ptr(), 8);
        let mut p = name as *const u8;
        let mut tmp = [null as *const u8; 6];
        for i in 0..6usize {
            let z = chrnul(p, 59);
            let len = z as usize - p as usize;
            if len <= LOCALE_NAME_MAX {
                copy(&mut part[0], p, len);
                part[len] = 0;
                if unsafe *z != 0 {
                    p = unsafe (z + 1);
                }
            }
            tmp[i] = get_locale(i as i32, &part[0]);
        }
        for i in 0..6usize {
            unsafe LOC_CAT[i] = tmp[i];
        }
    }
    let mut same: usize = 0;
    let mut k: usize = 0;
    let mut last: *const u8 = null;
    for i in 0..6usize {
        let l = unsafe LOC_CAT[i];
        if l == unsafe LOC_CAT[0] {
            same += 1;
        }
        last = loc_name(l);
        let n = strlen(last as *const char);
        copy(unsafe &mut LOC_ALL[k], last, n);
        unsafe LOC_ALL[k + n] = 59;
        k += n + 1;
    }
    unsafe LOC_ALL[k - 1] = 0;
    return if same == 6 {
        cast_mut(last as *const char)
    } else {
        ((unsafe &mut LOC_ALL[0]) as *mut u8) as *mut char
    };
}

/// Returns a pointer to the static `lconv` numeric formatting conventions struct.
@export("localeconv")
pub fn localeconv() *mut lconv {
    let e = cast_mut("".ptr() as *const char);
    let none = 255 as char;
    unsafe LCONV = lconv {
        decimal_point: cast_mut(".".ptr() as *const char),
        thousands_sep: e,
        grouping: e,
        int_curr_symbol: e,
        currency_symbol: e,
        mon_decimal_point: e,
        mon_thousands_sep: e,
        mon_grouping: e,
        positive_sign: e,
        negative_sign: e,
        int_frac_digits: none,
        frac_digits: none,
        p_cs_precedes: none,
        p_sep_by_space: none,
        n_cs_precedes: none,
        n_sep_by_space: none,
        p_sign_posn: none,
        n_sign_posn: none,
        int_p_cs_precedes: none,
        int_p_sep_by_space: none,
        int_n_cs_precedes: none,
        int_n_sep_by_space: none,
        int_p_sign_posn: none,
        int_n_sign_posn: none,
    };
    return unsafe &mut LCONV;
}

/// Returns a static descriptive string for `errno` value `code`.
@export("strerror")
pub const fn strerror(code: i32) *mut char {
    let i = if code < 0 || code >= 77 {
        0usize
    } else {
        code as usize
    };
    return cast_mut(ERR_MSG[i].ptr() as *const char);
}

fn out_stream_write(fp: *mut void, s: *const u8, l: usize) {
    let f = unsafe &mut *(fp as *mut Stream);
    if (f.flags & F_ERR) == 0 {
        let _ = put_bytes(f, s, l);
    }
}

const fn out_noop_write(_fp: *mut void, _s: *const u8, _l: usize) {}

fn vformat(o: &mut Out, fmt: *const char, ap: va_list) i32 {
    let mut nl_type = [0u32; 10];
    let mut nl_arg = [Arg { i: 0, f: 0.0 }; 10];
    let mut ap2 = ap;
    let utf8 = utf8_ctype();
    let err_s = strerror(unsafe ERRNO) as *const u8;
    if printf_core(null, fmt, &mut ap2, &mut nl_arg[0], &mut nl_type[0], utf8, err_s, set_errno) < 0 {
        return -1;
    }
    if o.f == null {
        return printf_core(o, fmt, &mut ap2, &mut nl_arg[0], &mut nl_type[0], utf8, err_s, set_errno);
    }
    let f = unsafe &mut *(o.f as *mut Stream);
    let olderr = f.flags & F_ERR;
    f.flags &= ~F_ERR;
    let mut tmp = [0u8; 80];
    let nobuf = (f.flags & F_NOBUF) != 0 && f.cap == 0;
    if nobuf {
        f.flags &= ~F_NOBUF;
        f.buf = &mut tmp[0];
        f.cap = 80;
        f.wlen = 0;
    }
    let mut ret = printf_core(o, fmt, &mut ap2, &mut nl_arg[0], &mut nl_type[0], utf8, err_s, set_errno);
    if nobuf {
        let _ = flush_out(f);
        f.flags |= F_NOBUF;
        f.buf = null;
        f.cap = 0;
    }
    if (f.flags & F_ERR) != 0 {
        ret = -1;
    }
    f.flags |= olderr;
    return ret;
}

/// Formats `ap` according to `fmt` and writes the result to stream `f`.
@export("vfprintf")
pub fn vfprintf(f: *mut FILE, fmt: *const char, ap: va_list) i32 {
    let s = st(f);
    if wasm_threaded() {
        let mut sbuf = [0u8; 256];
        let mut o = Out { f: null, write_fn: out_noop_write, buf: &mut sbuf[0], cap: 256, len: 0 };
        let r = vformat(&mut o, fmt, ap);
        if r < 0 {
            return r;
        }
        if o.len <= 256 {
            lock_acquire(&mut s.lock);
            let olderr = s.flags & F_ERR;
            s.flags &= ~F_ERR;
            let mut ret = r;
            if o.len > 0 {
                let _ = put_bytes(s, &sbuf[0], o.len);
            } else if (s.flags & F_WRITE) == 0 {
                s.flags |= F_ERR;
                set_errno(EBADF);
            }
            if (s.flags & F_ERR) != 0 {
                ret = -1;
            }
            s.flags |= olderr;
            lock_release(&mut s.lock);
            return ret;
        }
    }
    lock_acquire(&mut s.lock);
    let mut o = Out { f: f, write_fn: out_stream_write, buf: null, cap: 0, len: 0 };
    let r = vformat(&mut o, fmt, ap);
    lock_release(&mut s.lock);
    return r;
}

/// Formats variadic arguments according to `fmt` and writes the result to stream `f`.
@export("fprintf")
pub fn fprintf(f: *mut FILE, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = vfprintf(f, fmt, ap);
    va_end(ap);
    return r;
}

/// Formats `ap` according to `fmt` and writes the result to `stdout`.
@export("vprintf")
pub fn vprintf(fmt: *const char, ap: va_list) i32 {
    return vfprintf(stdio_stream(1), fmt, ap);
}

/// Formats variadic arguments according to `fmt` and writes the result to `stdout`.
@export("printf")
pub fn printf(fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = vfprintf(stdio_stream(1), fmt, ap);
    va_end(ap);
    return r;
}

/// Formats `ap` according to `fmt` into `buf[0..n]`, returning total characters needed.
@export("vsnprintf")
pub fn vsnprintf(buf: *mut char, n: usize, fmt: *const char, ap: va_list) i32 {
    let mut o = Out {
        f: null,
        write_fn: out_noop_write,
        buf: buf as *mut u8,
        cap: if n == 0 {
            0usize
        } else {
            n - 1
        },
        len: 0,
    };
    let r = vformat(&mut o, fmt, ap);
    if n != 0 {
        let end = if o.len < o.cap {
            o.len
        } else {
            o.cap
        };
        unsafe buf[end] = 0 as char;
    }
    return r;
}

/// Formats variadic arguments according to `fmt` into `buf[0..n]`, returning total length.
@export("snprintf")
pub fn snprintf(buf: *mut char, n: usize, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = vsnprintf(buf, n, fmt, ap);
    va_end(ap);
    return r;
}

/// Formats `ap` according to `fmt` into `buf` without length bounds.
@export("vsprintf")
pub fn vsprintf(buf: *mut char, fmt: *const char, ap: va_list) i32 {
    return vsnprintf(buf, 0x7FFFFFFF, fmt, ap);
}

/// Formats variadic arguments according to `fmt` into `buf` without length bounds.
@export("sprintf")
pub fn sprintf(buf: *mut char, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = vsnprintf(buf, 0x7FFFFFFF, fmt, ap);
    va_end(ap);
    return r;
}

fn scan_stream_get(sp: *mut void) i32 {
    let f = unsafe &mut *(sp as *mut Stream);
    if f.rpos == f.rend && !fill_input(
        f,
        if f.rpos < 8 {
            f.rpos
        } else {
            8usize
        },
    ) {
        return -1;
    }
    let c = (unsafe f.buf[f.rpos]) as i32;
    f.rpos += 1;
    return c;
}

const fn scan_stream_unget(sp: *mut void) {
    unsafe (*(sp as *mut Stream)).rpos -= 1;
}

const fn scan_noop_get_c(_sp: *mut void) i32 {
    return -1;
}

const fn scan_noop_unget_c(_sp: *mut void) {}

fn vscan_stream(f: *mut FILE, fmt: *const char, ap: va_list) i32 {
    let s = st(f);
    lock_acquire(&mut s.lock);
    if (s.flags & F_READ) == 0 {
        s.flags |= F_ERR;
        lock_release(&mut s.lock);
        return -1;
    }
    let mut c = scan_of(2, null, s as *mut Stream, scan_stream_get, scan_stream_unget, set_errno, utf8_ctype());
    let sa = ScanAlloc { alloc: malloc, realloc: realloc, free: free };
    let r = vscan(&mut c, fmt, ap, sa);
    lock_release(&mut s.lock);
    return r;
}

/// Parses formatted input from string `s` according to `fmt` into pointer arguments.
@export("sscanf")
pub fn sscanf(s: *const char, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let mut c = scan_of(1, s as *const u8, null, scan_noop_get_c, scan_noop_unget_c, set_errno, utf8_ctype());
    let sa = ScanAlloc { alloc: malloc, realloc: realloc, free: free };
    let r = vscan(&mut c, fmt, ap, sa);
    va_end(ap);
    return r;
}

/// Parses formatted input from stream `f` according to `fmt` into pointer arguments.
@export("fscanf")
pub fn fscanf(f: *mut FILE, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = vscan_stream(f, fmt, ap);
    va_end(ap);
    return r;
}

/// Parses formatted input from `stdin` according to `fmt` into pointer arguments.
@export("scanf")
pub fn scanf(fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let r = vscan_stream(stdio_stream(0), fmt, ap);
    va_end(ap);
    return r;
}

@export("strtod")
pub fn strtod(s: *const char, end: *mut *mut char) f64 {
    let mut f = scan_of(0, s as *const u8, null, scan_noop_get_c, scan_noop_unget_c, set_errno, false);
    let y = floatscan(&mut f, 1, true);
    if end != null {
        unsafe *end = cast_mut(unsafe (s + f.used()));
    }
    return y;
}

/// Parses an `f32` floating-point number from `s`, storing the stop pointer in `*end`.
@export("strtof")
pub fn strtof(s: *const char, end: *mut *mut char) f32 {
    let mut f = scan_of(0, s as *const u8, null, scan_noop_get_c, scan_noop_unget_c, set_errno, false);
    let y = floatscan(&mut f, 0, true);
    if end != null {
        unsafe *end = cast_mut(unsafe (s + f.used()));
    }
    return y as f32;
}

/// Parses an `f64` floating-point number from string `s`.
@export("atof")
pub fn atof(s: *const char) f64 {
    return strtod(s, null);
}

/// Copies `n` non-overlapping bytes from `src` to `dst`, returning `dst`.
@export("memcpy")
pub const fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void {
    return memcpy_impl(dst, src, n);
}

/// Copies `n` possibly overlapping bytes from `src` to `dst`, returning `dst`.
@export("memmove")
pub const fn memmove(dst: *mut void, src: *const void, n: usize) *mut void {
    return memmove_impl(dst, src, n);
}

/// Fills `n` bytes starting at `dst` with `(c as u8)`, returning `dst`.
@export("memset")
pub const fn memset(dst: *mut void, c: i32, n: usize) *mut void {
    return memset_impl(dst, c, n);
}

/// Compares `n` bytes at `a` and `b` lexicographically as unsigned bytes.
@export("memcmp")
pub const fn memcmp(a: *const void, b: *const void, n: usize) i32 {
    return memcmp_impl(a, b, n);
}

/// Returns a pointer to the first byte equal to `(c as u8)` in `s[0..n]`, or null.
@export("memchr")
pub const fn memchr(s: *const void, c: i32, n: usize) *mut void {
    return memchr_impl(s, c, n);
}

/// Returns the byte length of null-terminated C string `s`.
@export("strlen")
pub const fn strlen(s: *const char) usize {
    return strlen_impl(s);
}

/// Returns the byte length of null-terminated C string `s`, capped at `n`.
@export("strnlen")
pub const fn strnlen(s: *const char, n: usize) usize {
    return strnlen_impl(s, n);
}

/// Compares null-terminated C strings `a` and `b` lexicographically as unsigned bytes.
@export("strcmp")
pub const fn strcmp(a: *const char, b: *const char) i32 {
    return strcmp_impl(a, b);
}

/// Compares up to `n` bytes of C strings `a` and `b` lexicographically as unsigned bytes.
@export("strncmp")
pub const fn strncmp(a: *const char, b: *const char, n: usize) i32 {
    return strncmp_impl(a, b, n);
}

/// Returns a pointer to the first occurrence of `(c as u8)` in C string `s`, or null.
@export("strchr")
pub const fn strchr(s: *const char, c: i32) *mut char {
    return strchr_impl(s, c);
}

/// Returns a pointer to the last occurrence of `(c as u8)` in C string `s`, or null.
@export("strrchr")
pub const fn strrchr(s: *const char, c: i32) *mut char {
    return strrchr_impl(s, c);
}

/// Returns a pointer to the first occurrence of substring `needle` in `haystack`, or null.
@export("strstr")
pub const fn strstr(haystack: *const char, needle: *const char) *mut char {
    return strstr_impl(haystack, needle);
}

/// Copies null-terminated C string `src` into `dst`, returning `dst`.
@export("strcpy")
pub const fn strcpy(dst: *mut char, src: *const char) *mut char {
    return strcpy_impl(dst, src);
}

/// Returns non-zero if `c` is an ASCII alphabetic character.
@export("isalpha")
pub const fn isalpha(c: i32) i32 {
    return isalpha_impl(c);
}

/// Returns non-zero if `c` is an ASCII decimal digit.
@export("isdigit")
pub const fn isdigit(c: i32) i32 {
    return isdigit_impl(c);
}

/// Returns non-zero if `c` is an ASCII alphanumeric character.
@export("isalnum")
pub const fn isalnum(c: i32) i32 {
    return isalnum_impl(c);
}

/// Returns non-zero if `c` is an ASCII whitespace character.
@export("isspace")
pub const fn isspace(c: i32) i32 {
    return isspace_impl(c);
}

/// Returns non-zero if `c` is an ASCII uppercase letter.
@export("isupper")
pub const fn isupper(c: i32) i32 {
    return isupper_impl(c);
}

/// Returns non-zero if `c` is an ASCII lowercase letter.
@export("islower")
pub const fn islower(c: i32) i32 {
    return islower_impl(c);
}

/// Returns non-zero if `c` is a printable non-space ASCII character.
@export("isgraph")
pub const fn isgraph(c: i32) i32 {
    return isgraph_impl(c);
}

/// Returns non-zero if `c` is a printable ASCII character including space.
@export("isprint")
pub const fn isprint(c: i32) i32 {
    return isprint_impl(c);
}

/// Returns non-zero if `c` is an ASCII punctuation character.
@export("ispunct")
pub const fn ispunct(c: i32) i32 {
    return ispunct_impl(c);
}

/// Returns non-zero if `c` is an ASCII control character.
@export("iscntrl")
pub const fn iscntrl(c: i32) i32 {
    return iscntrl_impl(c);
}

/// Returns non-zero if `c` is ASCII space or horizontal tab.
@export("isblank")
pub const fn isblank(c: i32) i32 {
    return isblank_impl(c);
}

/// Returns non-zero if `c` is an ASCII hexadecimal digit.
@export("isxdigit")
pub const fn isxdigit(c: i32) i32 {
    return isxdigit_impl(c);
}

/// Converts ASCII lowercase letter `c` to uppercase; leaves other values unchanged.
@export("toupper")
pub const fn toupper(c: i32) i32 {
    return toupper_impl(c);
}

/// Converts ASCII uppercase letter `c` to lowercase; leaves other values unchanged.
@export("tolower")
pub const fn tolower(c: i32) i32 {
    return tolower_impl(c);
}

/// Sorts `nel` elements of `width` bytes starting at `base` using comparator `cmp`.
@export("qsort")
pub fn qsort(base: *mut void, nel: usize, width: usize, cmp: fn(*const void, *const void) i32) {
    qsort_impl(base, nel, width, cmp);
}

/// Binary-searches sorted array `base[0..nel]` of `width`-byte elements for `key`.
@export("bsearch")
pub fn bsearch(key: *const void, base: *const void, nel: usize, width: usize, cmp: fn(*const void, *const void) i32) *mut void {
    return bsearch_impl(key, base, nel, width, cmp);
}
