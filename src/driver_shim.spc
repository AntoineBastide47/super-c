// Non-portable compiler process glue: host platform/arch IDs, WASI `argv[0]` capture,
// process-tree jobserver (`SC_JOBSERVER` byte-range locks on a shared slot file), and
// SIGABRT crash traces. Uses libc on POSIX, Win32 on Windows, and no-ops on WASI where
// neither file locks nor signals exist.
import errno;
import fcntl;
import signal;
import stdio;
import stdlib;
import string as cstring;
import unistd;

@platform(macos | ios | linux | android)
extern "C" "stdlib.h" {
    fn mkstemp(template: *mut char) i32;
    fn setenv(name: *const char, value: *const char, overwrite: i32) i32;
}

@platform(macos | ios | linux | android)
extern "C" "unistd.h" {
    fn unlink(path: *const char) i32;
}

@platform(macos | ios)
extern "C" "fcntl.h" {
    // BSD/Darwin POSIX advisory lock layout (`l_start`/`l_len` precede `l_type`/`l_whence`).
    struct flock {
        pub(package) l_start: i64,
        pub(package) l_len: i64,
        pub(package) l_pid: i32,
        pub(package) l_type: i16,
        pub(package) l_whence: i16,
    }
}
@platform(linux | android)
extern "C" "fcntl.h" {
    // Linux/Android POSIX advisory lock layout (`l_type`/`l_whence` precede `l_start`/`l_len`).
    struct flock {
        pub(package) l_type: i16,
        pub(package) l_whence: i16,
        pub(package) l_start: i64,
        pub(package) l_len: i64,
        pub(package) l_pid: i32,
    }
}
@platform(macos | ios | linux | android)
extern "C" "fcntl.h" {
    const F_SETLK: i32;
    const F_WRLCK: i32;
    const F_UNLCK: i32;
}

@platform(macos | ios | linux | android)
extern "C" "errno.h" {
    const EINTR: i32;
    const EACCES: i32;
    const EAGAIN: i32;
}

@platform(macos | ios | linux | android)
extern "C" "execinfo.h" {
    fn backtrace(frames: *mut *mut void, size: i32) i32;
    fn backtrace_symbols_fd(frames: *const *mut void, size: i32, fd: i32) void;
}

@platform(windows)
extern "C" "windows.h" {
    // Win32 asynchronous I/O and byte-range lock descriptor passed to `LockFileEx`/`UnlockFileEx`.
    @import("OVERLAPPED")
    struct OVERLAPPED {
        pub(package) Internal: usize,
        pub(package) InternalHigh: usize,
        pub(package) Offset: u32, // overlays anonymous union Pointer low word
        pub(package) OffsetHigh: u32, // overlays anonymous union Pointer high word
        pub(package) hEvent: *mut void,
    }
    fn CreateFileA(
        path: *const char,
        access: u32,
        share: u32,
        security: *mut void,
        disposition: u32,
        flags: u32,
        template: *mut void,
    ) *mut void;
    fn CloseHandle(h: *mut void) i32;
    fn GetModuleHandleA(name: *const char) *mut void;
    fn GetTempPathA(size: u32, buf: *mut char) u32;
    fn GetCurrentProcessId() u32;
    fn GetTickCount64() u64;
    fn SetEnvironmentVariableA(name: *const char, value: *const char) i32;
    fn LockFileEx(h: *mut void, flags: u32, reserved: u32, low: u32, high: u32, ov: *mut OVERLAPPED) i32;
    fn UnlockFileEx(h: *mut void, reserved: u32, low: u32, high: u32, ov: *mut OVERLAPPED) i32;
    fn GetLastError() u32;
    fn RtlCaptureStackBackTrace(skip: u32, n: u32, frames: *mut *mut void, hash: *mut void) u16;

    const INVALID_HANDLE_VALUE: *mut void;
    const FILE_ATTRIBUTE_NORMAL: u32 = 0x80;
    const FILE_ATTRIBUTE_TEMPORARY: u32 = 0x100;
    const FILE_FLAG_DELETE_ON_CLOSE: u32 = 0x04000000;
    const FILE_SHARE_READ: u32 = 1;
    const FILE_SHARE_WRITE: u32 = 2;
    const FILE_SHARE_DELETE: u32 = 4;
    const GENERIC_READ: u32 = 0x80000000;
    const GENERIC_WRITE: u32 = 0x40000000;
    const CREATE_NEW: u32 = 1;
    const OPEN_EXISTING: u32 = 3;
    const LOCKFILE_FAIL_IMMEDIATELY: u32 = 1;
    const LOCKFILE_EXCLUSIVE_LOCK: u32 = 2;
    const ERROR_LOCK_VIOLATION: u32 = 33;
    const MAX_PATH: u32 = 260;
}

/// Host platform index (0 windows, 1 macos/ios, 2 linux, 3 wasm, 5 android).
pub(package) unsafe const fn sc_host_platform() i32 {
    return switch PLATFORM {
        Windows => 0,
        MacOS | IOS => 1,
        Linux => 2,
        Wasm => 3,
        Android => 5,
    };
}

/// Host architecture index (0 x86_64, 1 aarch64, 2 wasm32).
pub(package) unsafe const fn sc_host_arch() i32 {
    return switch ARCH {
        X86_64 => 0,
        AArch64 => 1,
        Wasm32 => 2,
    };
}

@platform(wasm)
static mut ARGV0: *const char = null;

/// Record the process `argv[0]` for WASI module path discovery.
/// Safety: `argv0` must be null or a NUL-terminated string outliving every `argv0_path` call.
@platform(wasm)
pub(package) unsafe fn sc_set_argv0(argv0: *const char) {
    ARGV0 = argv0;
}
/// No-op on non-WASI hosts where the OS reports the executable path directly.
@platform(!wasm)
pub(package) unsafe const fn sc_set_argv0(_argv0: *const char) {}

/// Return the running WASI module's path when `argv[0]` is absolute; empty otherwise.
/// Relative paths resolve against guest cwd rather than host and are rejected.
@platform(wasm)
pub(package) fn argv0_path() String {
    let a = unsafe ARGV0;
    if a == null || unsafe a[0] != '/' {
        return String::new();
    }
    return unsafe String::from_cstr(a);
}
/// Return empty string on non-WASI hosts.
@platform(!wasm)
pub(package) fn argv0_path() String {
    return String::new();
}

// Process-tree jobserver state: one implicit slot belongs to the current process, and up to
// `JS_SLOTS` extra slots are byte-range locks on the shared slot file (`SC_JOBSERVER`:
// "<slots>,<fd>" on POSIX, "<slots>,<path>" on Windows). OS kernel releases locks on process exit.
const JS_MAX: i32 = 1024;
static mut JS_CLAIMED: i32 = 0;
static mut JS_RELEASE_REGISTERED: bool = false;
static mut JS_LOADED: bool = false;
static mut JS_SLOTS: i32 = 0;
static mut JS_OWN: [bool; JS_MAX as usize] = [false; JS_MAX as usize];
@platform(windows)
static mut JS_FILE: *mut void = null;
@platform(macos | ios | linux | android)
static mut JS_FD: i32 = -1;

@platform(!wasm)
const fn scan_int(s: str, i: &mut usize) Option<i32> {
    while *i < s.len() && (s.byte_at(*i) == b' ' || s.byte_at(*i) >= b'\t' && s.byte_at(*i) <= b'\r') {
        *i += 1;
    }
    let neg = *i < s.len() && s.byte_at(*i) == b'-';
    if *i < s.len() && (s.byte_at(*i) == b'-' || s.byte_at(*i) == b'+') {
        *i += 1;
    }
    let start = *i;
    let mut v: i64 = 0;
    while *i < s.len() && s.byte_at(*i) >= b'0' && s.byte_at(*i) <= b'9' {
        v = v * 10 + (s.byte_at(*i) - b'0') as i64;
        if v > i32::MAX as i64 + 1 {
            return None;
        }
        *i += 1;
    }
    if *i == start {
        return None;
    }
    if neg {
        v = -v;
    }
    if v > i32::MAX as i64 {
        return None;
    }
    return Some(v as i32);
}

@platform(!wasm)
const fn js_extra_slots(capacity: i32) i32 {
    if capacity < 1 {
        return 0;
    }
    return (capacity - 1).min(JS_MAX);
}

@platform(windows)
unsafe fn jobserver_load() bool {
    if JS_LOADED {
        return true;
    }
    let v = stdlib::getenv("SC_JOBSERVER");
    if v == null {
        return false;
    }
    let s = str::from_cstr(v);
    let mut i: usize = 0;
    let mut n: i32 = 0;
    if let Some(x) = scan_int(s, &mut i) {
        n = x;
    } else {
        return false;
    }
    if i >= s.len() || s.byte_at(i) != b',' || n < 0 || n > JS_MAX {
        return false;
    }
    let share = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
    let rw = GENERIC_READ | GENERIC_WRITE;
    let h = CreateFileA(&v[i + 1], rw, share, null, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, null);
    if h == INVALID_HANDLE_VALUE {
        return false;
    }
    JS_FILE = h;
    JS_SLOTS = n;
    JS_LOADED = true;
    return true;
}

/// Join an existing `SC_JOBSERVER` or create a new process-tree slot file for `capacity` total slots.
/// Returns 1 when a shared jobserver is active, 0 on setup failure.
@platform(windows)
pub(package) unsafe fn sc_jobserver_init(capacity: i32) i32 {
    if jobserver_load() {
        return 1;
    }
    let n = js_extra_slots(capacity);
    let mut dir: [char; 260] = [0 as char; 260];
    let dl = GetTempPathA(MAX_PATH, &mut dir[0]);
    if dl == 0 || dl >= MAX_PATH {
        return 0;
    }
    let mut path = String::from_str(str::from_cbuf(dir));
    path.format_into("super-c-jobs-{}-{}", GetCurrentProcessId(), GetTickCount64());
    let share = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
    let rw = GENERIC_READ | GENERIC_WRITE;
    let temp = FILE_ATTRIBUTE_TEMPORARY | FILE_FLAG_DELETE_ON_CLOSE;
    let h = CreateFileA(path.cstr(), rw, share, null, CREATE_NEW, temp, null);
    if h == INVALID_HANDLE_VALUE {
        return 0;
    }
    let mut text = String::new();
    text.format_into("{},{}", n, path.as_str());
    if SetEnvironmentVariableA("SC_JOBSERVER".ptr() as *const char, text.cstr()) == 0 {
        CloseHandle(h);
        return 0;
    }
    JS_FILE = h;
    JS_SLOTS = n;
    JS_LOADED = true;
    return 1;
}

// Lock or unlock slot byte `i`; returns 1 on success, 0 if held by another process, -1 on error.
@platform(windows)
unsafe fn jobserver_lock(i: i32, lock: bool) i32 {
    let mut ov = zeroed::<OVERLAPPED>();
    ov.Offset = i as u32;
    if !lock {
        if UnlockFileEx(JS_FILE, 0, 1, 0, &mut ov) != 0 {
            return 1;
        }
        return -1;
    }
    if LockFileEx(JS_FILE, LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, 1, 0, &mut ov) != 0 {
        return 1;
    }
    if GetLastError() == ERROR_LOCK_VIOLATION {
        return 0;
    }
    return -1;
}

@platform(macos | ios | linux | android)
unsafe fn jobserver_load() bool {
    if JS_LOADED {
        return true;
    }
    let v = stdlib::getenv("SC_JOBSERVER");
    if v == null {
        return false;
    }
    let s = str::from_cstr(v);
    let mut i: usize = 0;
    let mut n: i32 = 0;
    let mut fd: i32 = 0;
    if let Some(x) = scan_int(s, &mut i) {
        n = x;
    } else {
        return false;
    }
    if i >= s.len() || s.byte_at(i) != b',' {
        return false;
    }
    i += 1;
    if let Some(x) = scan_int(s, &mut i) {
        fd = x;
    } else {
        return false;
    }
    if i != s.len() || n < 0 || n > JS_MAX || fd < 0 {
        return false;
    }
    if fcntl::fcntl(fd, fcntl::F_GETFD) < 0 {
        return false;
    }
    JS_FD = fd;
    JS_SLOTS = n;
    JS_LOADED = true;
    return true;
}

/// Join an existing `SC_JOBSERVER` or create a new unlinked slot file for `capacity` total slots.
/// Leaves `fd` without `FD_CLOEXEC` so child processes inherit it. Returns 1 when active, 0 on failure.
@platform(macos | ios | linux | android)
pub(package) unsafe fn sc_jobserver_init(capacity: i32) i32 {
    if jobserver_load() {
        return 1;
    }
    let n = js_extra_slots(capacity);
    let dir = stdlib::getenv("TMPDIR");
    let mut path = if dir != null && dir[0] != 0 as char {
        String::from_cstr(dir)
    } else {
        String::from_str("/tmp")
    };
    path.push_str("/super-c-jobs-XXXXXX");
    if path.len() >= 1024 {
        return 0;
    }
    let fd = mkstemp(path.cstr_mut());
    if fd < 0 {
        return 0;
    }
    if unlink(path.cstr()) != 0 {
        unistd::close(fd);
        return 0;
    }
    let mut text = String::new();
    text.format_into("{},{}", n, fd);
    if setenv("SC_JOBSERVER".ptr() as *const char, text.cstr(), 1) != 0 {
        unistd::close(fd);
        return 0;
    }
    JS_FD = fd;
    JS_SLOTS = n;
    JS_LOADED = true;
    return 1;
}

// Lock or unlock slot byte `i`; returns 1 on success, 0 if held by another process, -1 on error.
@platform(macos | ios | linux | android)
unsafe fn jobserver_lock(i: i32, lock: bool) i32 {
    let mut fl = zeroed::<flock>();
    fl.l_type = if lock {
        F_WRLCK as i16
    } else {
        F_UNLCK as i16
    };
    fl.l_whence = stdio::SEEK_SET as i16;
    fl.l_start = i;
    fl.l_len = 1;
    loop {
        if fcntl::fcntl(JS_FD, F_SETLK, &mut fl) == 0 {
            return 1;
        }
        let e = errno::errno();
        if e != EINTR {
            if lock && (e == EACCES || e == EAGAIN) {
                return 0;
            }
            return -1;
        }
    }
}

/// Disabled on WASI (no child processes or file locks); always returns 0.
@platform(wasm)
pub(package) unsafe fn sc_jobserver_init(_capacity: i32) i32 {
    return 0;
}

@platform(wasm)
unsafe fn jobserver_load() bool {
    return false;
}

@platform(wasm)
unsafe fn jobserver_lock(_i: i32, _lock: bool) i32 {
    return -1;
}

unsafe fn jobserver_try_acquire() bool {
    if !jobserver_load() {
        return false;
    }
    for i in 0..JS_SLOTS {
        if JS_OWN[i as usize] {
            continue;
        }
        let r = jobserver_lock(i, true);
        if r < 0 {
            stdlib::abort();
        }
        if r == 1 {
            JS_OWN[i as usize] = true;
            return true;
        }
    }
    return false;
}

unsafe fn jobserver_release() bool {
    if !jobserver_load() {
        return false;
    }
    for i in 0..JS_SLOTS {
        if JS_OWN[i as usize] {
            if jobserver_lock(i, false) != 1 {
                stdlib::abort();
            }
            JS_OWN[i as usize] = false;
            return true;
        }
    }
    return false;
}

/// Release all extra jobserver slots held by this process before waiting on child work.
/// Panics: aborts if unlocking a held slot fails.
pub(package) unsafe fn sc_jobserver_release_claim() {
    while JS_CLAIMED > 1 {
        if !jobserver_release() {
            stdlib::abort();
        }
        JS_CLAIMED -= 1;
    }
    JS_CLAIMED = 0;
}

fn release_claim_at_exit() {
    unsafe sc_jobserver_release_claim();
}

/// Reserve up to `wanted` worker slots (including the implicit slot), registering an `atexit`
/// release handler. Returns the granted slot count (>= 1); aborts on OS lock or `atexit` failure.
pub(package) unsafe fn sc_jobserver_claim(wanted: i32) i32 {
    let want = wanted.max(1);
    if !jobserver_load() {
        return want;
    }
    if JS_CLAIMED != 0 {
        return JS_CLAIMED;
    }
    JS_CLAIMED = 1;
    while JS_CLAIMED < want && jobserver_try_acquire() {
        JS_CLAIMED += 1;
    }
    if !JS_RELEASE_REGISTERED {
        if stdlib::atexit(release_claim_at_exit) != 0 {
            stdlib::abort();
        }
        JS_RELEASE_REGISTERED = true;
    }
    return JS_CLAIMED;
}

@platform(macos | ios | linux | android)
fn trace_abort(_sig: i32) {
    let mut bt: [*mut void; 32] = [null as *mut void; 32];
    let n = unsafe backtrace(&mut bt[0], 32);
    unsafe backtrace_symbols_fd(&bt[0], n, 2);
}
// Prints ASLR-independent offsets from the PE image base for offline `addr2line` lookup.
@platform(windows)
fn trace_abort(_sig: i32) {
    let mut bt: [*mut void; 32] = [null as *mut void; 32];
    let n = unsafe RtlCaptureStackBackTrace(0, 32, &mut bt[0], null);
    let base = unsafe GetModuleHandleA(null);
    unsafe stdio::fprintf(stdio::stderr(), "trace: base %p\n".ptr() as *const char, base);
    for i in 0..n as usize {
        let off = (bt[i] as usize).wrapping_sub(base as usize) as u64;
        unsafe stdio::fprintf(stdio::stderr(), "trace: +0x%llx\n".ptr() as *const char, off);
    }
    unsafe stdio::fflush(stdio::stderr());
}

/// Install the SIGABRT handler so panics print a backtrace before aborting.
@platform(!wasm)
pub(package) unsafe fn sc_trace_install() {
    signal::signal(signal::SIGABRT, trace_abort);
}
/// No-op on WASI (no signals or runtime backtrace).
@platform(wasm)
pub(package) unsafe fn sc_trace_install() {}
