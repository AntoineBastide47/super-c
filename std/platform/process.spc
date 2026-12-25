// Child process spawning without a shell, wait/kill management, pipes, and process queries
// (PID, executable path, working directory, peak RSS, open-file limit) across POSIX (`posix_spawn`),
// Windows (`CreateProcessW`), and WASI (returns `Unsupported` where processes do not exist).

import errno;
import fcntl;
import string as cstring;
import unistd;
import std::platform::env;
import std::platform::error;
import std::platform::fs;
import std::platform::path;
import std::text::utf16;

@platform(macos | ios)
type mode_t = u16;
@platform(linux | android)
type mode_t = u32;

@platform(macos | ios | android)
extern "C" "spawn.h" {
    @layout(sizeof(usize), sizeof(usize))
    type posix_spawn_file_actions_t;
}
@platform(linux)
extern "C" "spawn.h" {
    @layout(80, 8)
    type posix_spawn_file_actions_t;
}
@platform(macos | ios | linux | android)
extern "C" "spawn.h" {
    type posix_spawnattr_t;
    fn posix_spawn(
        pid: *mut i32,
        path: *const char,
        actions: *const posix_spawn_file_actions_t,
        attr: *const posix_spawnattr_t,
        argv: *const *mut char,
        envp: *const *mut char,
    ) i32;
    fn posix_spawnp(
        pid: *mut i32,
        file: *const char,
        actions: *const posix_spawn_file_actions_t,
        attr: *const posix_spawnattr_t,
        argv: *const *mut char,
        envp: *const *mut char,
    ) i32;
    fn posix_spawn_file_actions_init(fa: *mut posix_spawn_file_actions_t) i32;
    fn posix_spawn_file_actions_destroy(fa: *mut posix_spawn_file_actions_t) i32;
    fn posix_spawn_file_actions_addopen(
        fa: *mut posix_spawn_file_actions_t,
        fd: i32,
        path: *const char,
        oflag: i32,
        mode: mode_t,
    ) i32;
    fn posix_spawn_file_actions_adddup2(fa: *mut posix_spawn_file_actions_t, fd: i32, newfd: i32) i32;
}

@platform(macos | linux)
extern "C" {
    fn posix_spawn_file_actions_addchdir_np(fa: *mut posix_spawn_file_actions_t, path: *const char) i32;
}

@platform(macos | ios | linux | android)
extern "C" "sys/wait.h" {
    fn waitpid(pid: i32, status: *mut i32, options: i32) i32;
    const WNOHANG: i32;
}

@platform(macos | ios | linux | android)
extern "C" "signal.h" {
    @import("kill")
    fn c_kill(pid: i32, sig: i32) i32;
    const SIGKILL: i32;
}

@platform(macos | ios | linux | android)
extern "C" "errno.h" {
    const EPERM: i32;
    const ESRCH: i32;
}

@platform(!windows)
extern "C" "errno.h" {
    const ERANGE: i32;
}

@platform(macos | ios)
extern "C" "sys/resource.h" {
    struct timeval {
        pub tv_sec: isize,
        pub tv_usec: i32,
    }
    struct rusage {
        pub ru_utime: timeval,
        pub ru_stime: timeval,
        pub ru_opaque: [isize; 14],
    }
    fn getrusage(who: i32, usage: *mut rusage) i32;
    const RUSAGE_SELF: i32;
}
@platform(macos | ios | linux | android)
extern "C" "sys/resource.h" {
    struct rlimit {
        pub rlim_cur: u64,
        pub rlim_max: u64,
    }
    fn getrlimit(resource: i32, rl: *mut rlimit) i32;
    fn setrlimit(resource: i32, rl: *const rlimit) i32;
    const RLIMIT_NOFILE: i32;
    const RLIM_INFINITY: u64;
}

@platform(macos | ios)
extern "C" "mach-o/dyld.h" {
    fn _NSGetExecutablePath(buf: *mut char, size: *mut u32) i32;
}

@platform(linux | android)
extern "C" {
    fn pipe2(fds: *mut i32, flags: i32) i32;
}

@platform(windows)
extern "C" "windows.h" {
    @import("SECURITY_ATTRIBUTES")
    struct SECURITY_ATTRIBUTES {
        pub nLength: u32,
        pub lpSecurityDescriptor: *mut void,
        pub bInheritHandle: i32,
    }
    @import("STARTUPINFOW")
    struct STARTUPINFOW {
        pub cb: u32,
        pub lpReserved: *mut u16,
        pub lpDesktop: *mut u16,
        pub lpTitle: *mut u16,
        pub dwX: u32,
        pub dwY: u32,
        pub dwXSize: u32,
        pub dwYSize: u32,
        pub dwXCountChars: u32,
        pub dwYCountChars: u32,
        pub dwFillAttribute: u32,
        pub dwFlags: u32,
        pub wShowWindow: u16,
        pub cbReserved2: u16,
        pub lpReserved2: *mut u8,
        pub hStdInput: *mut void,
        pub hStdOutput: *mut void,
        pub hStdError: *mut void,
    }
    @import("PROCESS_INFORMATION")
    struct PROCESS_INFORMATION {
        pub hProcess: *mut void,
        pub hThread: *mut void,
        pub dwProcessId: u32,
        pub dwThreadId: u32,
    }

    fn CreateProcessW(
        app: *const u16,
        cmd: *mut u16,
        process_security: *mut SECURITY_ATTRIBUTES,
        thread_security: *mut SECURITY_ATTRIBUTES,
        inherit: i32,
        flags: u32,
        env: *mut void,
        cwd: *const u16,
        si: *mut STARTUPINFOW,
        pi: *mut PROCESS_INFORMATION,
    ) i32;
    fn CreateFileW(
        path: *const u16,
        access: u32,
        share: u32,
        security: *mut SECURITY_ATTRIBUTES,
        disposition: u32,
        flags: u32,
        template: *mut void,
    ) *mut void;
    fn CreatePipe(read: *mut *mut void, write: *mut *mut void, security: *mut SECURITY_ATTRIBUTES, size: u32) i32;
    fn DuplicateHandle(
        src_process: *mut void,
        src: *mut void,
        dst_process: *mut void,
        dst: *mut *mut void,
        access: u32,
        inherit: i32,
        options: u32,
    ) i32;
    fn CloseHandle(h: *mut void) i32;
    fn GetStdHandle(which: u32) *mut void;
    fn GetCurrentProcess() *mut void;
    fn GetCurrentProcessId() u32;
    fn OpenProcess(access: u32, inherit: i32, pid: u32) *mut void;
    fn GetExitCodeProcess(h: *mut void, code: *mut void) i32;
    fn TerminateProcess(h: *mut void, code: u32) i32;
    fn WaitForSingleObject(h: *mut void, ms: u32) u32;
    fn WaitForMultipleObjects(n: u32, handles: *const *mut void, all: i32, ms: u32) u32;
    fn GetModuleFileNameW(module: *mut void, buf: *mut u16, size: u32) u32;
    fn GetCurrentDirectoryW(size: u32, buf: *mut u16) u32;
    fn SetCurrentDirectoryW(path: *const u16) i32;
    fn GetLastError() u32;

    const INVALID_HANDLE_VALUE: *mut void;
    const FILE_ATTRIBUTE_NORMAL: u32 = 0x80;
    const FILE_SHARE_READ: u32 = 1;
    const FILE_SHARE_WRITE: u32 = 2;
    const GENERIC_READ: u32 = 0x80000000;
    const GENERIC_WRITE: u32 = 0x40000000;
    const FILE_APPEND_DATA: u32 = 4;
    const SYNCHRONIZE: u32 = 0x00100000;
    const CREATE_ALWAYS: u32 = 2;
    const OPEN_EXISTING: u32 = 3;
    const STARTF_USESTDHANDLES: u32 = 0x100;
    const STD_INPUT_HANDLE: u32 = 0xFFFFFFF6;
    const STD_OUTPUT_HANDLE: u32 = 0xFFFFFFF5;
    const STD_ERROR_HANDLE: u32 = 0xFFFFFFF4;
    const DUPLICATE_SAME_ACCESS: u32 = 2;
    const CREATE_UNICODE_ENVIRONMENT: u32 = 0x400;
    const PROCESS_QUERY_LIMITED_INFORMATION: u32 = 0x1000;
    const STILL_ACTIVE: u32 = 0x103;
    const INFINITE: u32 = 0xFFFFFFFF;
    const WAIT_OBJECT_0: u32 = 0;
    const WAIT_TIMEOUT: u32 = 258;
    const MAXIMUM_WAIT_OBJECTS: u32 = 64;
    const ERROR_ACCESS_DENIED: u32 = 5;
    const ERROR_INVALID_PARAMETER: u32 = 87;
}

@platform(windows)
extern "C" "psapi.h" {
    @import("PROCESS_MEMORY_COUNTERS")
    struct PROCESS_MEMORY_COUNTERS {
        pub cb: u32,
        pub PageFaultCount: u32,
        pub PeakWorkingSetSize: usize,
        pub WorkingSetSize: usize,
        pub QuotaPeakPagedPoolUsage: usize,
        pub QuotaPagedPoolUsage: usize,
        pub QuotaPeakNonPagedPoolUsage: usize,
        pub QuotaNonPagedPoolUsage: usize,
        pub PagefileUsage: usize,
        pub PeakPagefileUsage: usize,
    }
    fn K32GetProcessMemoryInfo(process: *mut void, pmc: *mut PROCESS_MEMORY_COUNTERS, cb: u32) i32;
}

/// Termination status of a reaped child process.
@derive(Eq, Format)
pub enum ExitStatus {
    /// Exited normally with exit code (low 8 bits on POSIX; full 32-bit code on Windows).
    Code(i32),
    /// Terminated by POSIX signal number.
    Signal(i32),
}

/// Destination or source for one standard stream of a spawned child process.
pub enum Redirect<'a> {
    /// Inherit the parent process's corresponding stream.
    Inherit,
    /// Redirect to the null device (`/dev/null` or `NUL`).
    Null,
    /// Redirect from or to the file at the given path (output truncates then appends).
    Path(str<'a>),
    /// Duplicate an open [`fs::File`] or pipe end into the child.
    Handle(&'a fs::File),
    /// Redirect `stderr` to the same target as `stdout` (`2>&1`; invalid for `stdin`/`stdout`).
    Stdout,
}

/// Specification of a child process passed to [`spawn`].
///
/// Examples:
/// ```superc,no_run
/// # import std::platform::process;
/// # fn main() i32 {
/// let args: [str; 2] = ["echo", "hello"];
/// let mut child = process::spawn(process::Command::new(&args[0..2])).unwrap();
/// let _ = child.wait().unwrap();
/// # return 0;
/// # }
/// ```
pub struct Command<'a> {
    /// Argument vector delivered verbatim; `argv[0]` names the executable searched in `PATH`.
    pub argv: Slice<'a, str<'a>>,
    /// Explicit executable path overriding `argv[0]` lookup (POSIX falls back to `argv[0]` on failure).
    pub program: Option<str<'a>>,
    /// Complete child environment as `NAME=VALUE` entries, or `None` to inherit parent environment.
    pub env: Option<Slice<'a, str<'a>>>,
    /// Working directory for the child, or `None` to inherit (unsupported on iOS and Android).
    pub cwd: Option<str<'a>>,
    /// Windows-only verbatim command line replacing quoted `argv` (`Unsupported` on other targets).
    pub command_line: Option<str<'a>>,
    /// Standard input redirection.
    pub stdin: Redirect<'a>,
    /// Standard output redirection.
    pub stdout: Redirect<'a>,
    /// Standard error redirection.
    pub stderr: Redirect<'a>,
}

/// Handle to a running or reaped child process.
///
/// Dropping a [`Child`] neither waits for nor kills it; callers must call [`Child::wait`] to avoid
/// leaving POSIX zombies.
@no_const
pub struct Child {
    raw: ChildRaw,
    pid: u32,
    status: Option<ExitStatus>,
}

@platform(!windows)
type ChildRaw = i32;
@platform(windows)
type ChildRaw = *mut void;

/// Starts the child process described by `cmd` via `posix_spawn`.
///
/// Errors: Returns `InvalidInput` for empty `argv`, interior NULs, or invalid redirects; `NotFound`
/// if the executable is missing.
@platform(macos | ios | linux | android)
pub fn spawn(cmd: Command) Result<Child, IoError> {
    if cmd.command_line.is_some() {
        return Err(error::unsupported(IoOp::Spawn));
    }
    if cmd.argv.len() == 0 || stdout_misused(&cmd) {
        return invalid::<Child>(IoOp::Spawn);
    }
    let mut text = String::new();
    let mut offs = Vector::<usize>::new();
    if !pack(&mut text, &mut offs, cmd.argv) {
        return invalid::<Child>(IoOp::Spawn);
    }
    let nargs = offs.len();
    if let Some(env) = cmd.env {
        if !pack(&mut text, &mut offs, env) {
            return invalid::<Child>(IoOp::Spawn);
        }
    }
    let base = text.as_mut_ptr() as *mut char;
    let mut ptrs = Vector::<*mut char>::with_capacity(offs.len() + 2);
    for i in 0..nargs {
        ptrs.push(unsafe (base + *offs.at(i)));
    }
    ptrs.push(null);
    for i in nargs..offs.len() {
        ptrs.push(unsafe (base + *offs.at(i)));
    }
    ptrs.push(null);
    let argv = ptrs.as_ptr();
    let envp: *const *mut char = if cmd.env.is_some() {
        unsafe (argv + nargs + 1)
    } else {
        unsafe env::environ()
    };
    let mut fa = unsafe zeroed::<posix_spawn_file_actions_t>();
    unsafe posix_spawn_file_actions_init(&mut fa);
    let r = spawn_with(&cmd, &mut fa, argv, envp);
    unsafe posix_spawn_file_actions_destroy(&mut fa);
    return r;
}
/// Starts the child process described by `cmd` via `CreateProcessW`.
///
/// Errors: Returns `InvalidInput` for invalid arguments or redirects; `NotFound` if missing.
@platform(windows)
pub fn spawn(cmd: Command) Result<Child, IoError> {
    if cmd.argv.len() == 0 && cmd.command_line.is_none() || stdout_misused(&cmd) {
        return invalid::<Child>(IoOp::Spawn);
    }
    let mut line = String::new();
    if let Some(l) = cmd.command_line {
        line.push_str(l);
    } else {
        for i in 0..cmd.argv.len() {
            if i != 0 {
                line.push_byte(b' ');
            }
            win_quote_into(&mut line, cmd.argv[i]);
        }
    }
    let mut wline = path::native(&line, IoOp::Spawn)?;
    let mut block = Vector::<u16>::new();
    let mut flags: u32 = 0;
    if let Some(env) = cmd.env {
        flags = CREATE_UNICODE_ENVIRONMENT;
        for e in env {
            if e.find_byte(0) >= 0 || utf16::encode(e, &mut block).is_err() {
                return invalid::<Child>(IoOp::Spawn);
            }
            block.push(0);
        }
        if block.len() == 0 {
            block.push(0);
        }
        block.push(0);
    }
    let program = win_program(&cmd)?;
    let cwd = if let Some(d) = cmd.cwd {
        Option::<path::NativePath>::Some(path::native(d, IoOp::Spawn)?)
    } else {
        Option::<path::NativePath>::None
    };
    let mut si = unsafe zeroed::<STARTUPINFOW>();
    si.cb = sizeof(STARTUPINFOW) as u32;
    let mut owned = StdHandles::empty();
    let redirected = !cmd.stdin.is_inherit() || !cmd.stdout.is_inherit() || !cmd.stderr.is_inherit();
    if redirected {
        si.dwFlags = STARTF_USESTDHANDLES;
        si.hStdInput = owned.take(child_handle(&cmd.stdin, STD_INPUT_HANDLE, false)?);
        si.hStdOutput = owned.take(child_handle(&cmd.stdout, STD_OUTPUT_HANDLE, true)?);
        si.hStdError = if cmd.stderr.is_stdout() {
            si.hStdOutput
        } else {
            owned.take(child_handle(&cmd.stderr, STD_ERROR_HANDLE, true)?)
        };
    }
    let app: *const u16 = if let Some(p) = &program {
        p.ptr()
    } else {
        null
    };
    let dir: *const u16 = if let Some(d) = &cwd {
        d.ptr()
    } else {
        null
    };
    let envp: *mut void = if cmd.env.is_some() {
        block.index_range_mut(0..block.len()).as_mut_ptr()
    } else {
        null
    };
    let mut pi = unsafe zeroed::<PROCESS_INFORMATION>();
    let ok = unsafe CreateProcessW(app, wline.ptr_mut(), null, null, 1, flags, envp, dir, &mut si, &mut pi) != 0;
    if !ok {
        return fail::<Child>(IoOp::Spawn);
    }
    unsafe CloseHandle(pi.hThread);
    return Ok(Child::adopt(pi.hProcess, pi.dwProcessId));
}

@platform(windows)
const fn has_separator(p: str) bool {
    for i in 0..p.len() {
        if path::is_separator(p.byte_at(i)) {
            return true;
        }
    }
    return false;
}

@platform(windows)
fn win_program(cmd: &Command) Result<Option<path::NativePath>, IoError> {
    if let Some(p) = cmd.program {
        return Ok(Some(path::native(p, IoOp::Spawn)?));
    }
    if cmd.command_line.is_some() || cmd.argv.len() == 0 {
        return Ok(None);
    }
    let p = cmd.argv[0];
    if !has_separator(p) || path::is_absolute(p) {
        return Ok(None);
    }
    let mut cand = String::new();
    if p.len() > 0 && path::is_separator(p.byte_at(0)) || p.len() >= 2 && p.byte_at(1) == b':' {
        cand.push_str(p);
    } else {
        if let Some(d) = cmd.cwd {
            if path::is_absolute(d) {
                cand.push_str(d);
            } else {
                let base = current_dir()?;
                cand.push_str(&base);
                if cand.len() > 0 && !path::is_separator(cand.byte(cand.len() - 1)) {
                    cand.push_byte(b'/');
                }
                cand.push_str(d);
            }
        } else {
            let base = current_dir()?;
            cand.push_str(&base);
        }
        if cand.len() > 0 && !path::is_separator(cand.byte(cand.len() - 1)) {
            cand.push_byte(b'/');
        }
        cand.push_str(p);
    }
    let is_file = switch fs::stat(&cand) {
        Ok(md) => md.kind == fs::FileKind::File,
        Err(_) => false,
    };
    if !is_file {
        let mut exe = cand.clone();
        exe.push_str(".exe");
        let exe_file = switch fs::stat(&exe) {
            Ok(md) => md.kind == fs::FileKind::File,
            Err(_) => false,
        };
        if exe_file {
            cand = exe;
        }
    }
    for i in 0..cand.len() {
        if cand.byte(i) == b'/' {
            cand.set_byte(i, b'\\');
        }
    }
    return Ok(Some(path::native(&cand, IoOp::Spawn)?));
}
/// Always returns `Unsupported` because WASI cannot spawn processes.
@platform(wasm)
pub fn spawn(_cmd: Command) Result<Child, IoError> {
    return Err(error::unsupported(IoOp::Spawn));
}

@platform(!wasm)
const fn stdout_misused(cmd: &Command) bool {
    return cmd.stdin.is_stdout() || cmd.stdout.is_stdout();
}

@platform(macos | ios | linux | android)
fn pack(text: &mut String, offs: &mut Vector<usize>, items: []str) bool {
    for s in items {
        if s.find_byte(0) >= 0 {
            return false;
        }
        offs.push(text.len());
        text.push_str(s);
        text.push_byte(0);
    }
    return true;
}

@platform(macos | ios | linux | android)
fn spawn_with(cmd: &Command, fa: &mut posix_spawn_file_actions_t, argv: *const *mut char, envp: *const *mut char) Result<
    Child,
    IoError
> {
    let p0 = add_redirect(fa, &cmd.stdin, 0)?;
    let p1 = add_redirect(fa, &cmd.stdout, 1)?;
    let p2 = add_redirect(fa, &cmd.stderr, 2)?;
    let mut dir = Option::<path::NativePath>::None;
    if let Some(d) = cmd.cwd {
        let nd = path::native(d, IoOp::Spawn)?;
        add_chdir(fa, nd.ptr())?;
        dir = Some(nd);
    }
    let mut pid: i32 = 0;
    let mut rc: i32 = -1;
    if let Some(p) = cmd.program {
        let np = path::native(p, IoOp::Spawn)?;
        rc = unsafe posix_spawn(&mut pid, np.ptr(), fa, null, argv, envp);
    }
    if rc != 0 {
        rc = unsafe posix_spawnp(&mut pid, *argv, fa, null, argv, envp);
    }
    let _ = (p0, p1, p2, dir);
    if rc != 0 {
        return Err(error::code_error(rc, IoOp::Spawn));
    }
    return Ok(Child::adopt(pid, pid as u32));
}

@platform(macos | ios | linux | android)
fn add_redirect(fa: &mut posix_spawn_file_actions_t, r: &Redirect, fd: i32) Result<Option<path::NativePath>, IoError> {
    let none = Option::<path::NativePath>::None;
    let wflags = fcntl::O_WRONLY | fcntl::O_CREAT | fcntl::O_TRUNC | fcntl::O_APPEND;
    let rc = switch *r {
        Inherit => 0,
        Null => {
            let flags = if fd == 0 {
                fcntl::O_RDONLY
            } else {
                fcntl::O_WRONLY
            };
            unsafe posix_spawn_file_actions_addopen(fa, fd, "/dev/null".ptr() as *const char, flags, 0)
        },
        Path(p) => {
            let np = path::native(p, IoOp::Spawn)?;
            let flags = if fd == 0 {
                fcntl::O_RDONLY
            } else {
                wflags
            };
            let rc = unsafe posix_spawn_file_actions_addopen(fa, fd, np.ptr(), flags, 0o644);
            if rc != 0 {
                return Err(error::code_error(rc, IoOp::Spawn));
            }
            return Ok(Some(np));
        },
        Handle(f) => unsafe posix_spawn_file_actions_adddup2(fa, f.raw(), fd),
        Stdout => unsafe posix_spawn_file_actions_adddup2(fa, 1, 2),
    };
    if rc != 0 {
        return Err(error::code_error(rc, IoOp::Spawn));
    }
    return Ok(none);
}

@platform(macos | linux)
fn add_chdir(fa: &mut posix_spawn_file_actions_t, cwd: *const char) Result<Unit, IoError> {
    let rc = unsafe posix_spawn_file_actions_addchdir_np(fa, cwd);
    if rc != 0 {
        return Err(error::code_error(rc, IoOp::Spawn));
    }
    return Ok(Unit {});
}
@platform(ios | android)
fn add_chdir(_fa: &mut posix_spawn_file_actions_t, _cwd: *const char) Result<Unit, IoError> {
    return Result::<Unit, IoError>::Err(error::unsupported(IoOp::Spawn));
}

// Owned Win32 stdio handles created for child `STARTUPINFOW` redirection and closed after `CreateProcessW`.
@platform(windows)
struct StdHandles {
    pub hs: [*mut void; 3], // owned handles for stdin/stdout/stderr (only `hs[0..n]` are valid)
    pub n: usize, // count of owned handles recorded in `hs` (`0..=3`)
}

@platform(windows)
extend StdHandles {
    pub fn empty() StdHandles {
        return StdHandles { hs: [null as *mut void; 3], n: 0 };
    }
    pub fn take(self: &mut StdHandles, h: (*mut void, bool)) *mut void {
        let (v, own) = h;
        if own && self.n < 3 {
            self.hs[self.n] = v;
            self.n += 1;
        }
        return v;
    }
}

@platform(windows)
extend StdHandles as Free {
    pub fn free(self: &mut StdHandles) {
        let n = self.n.min(3);
        for i in 0..n {
            unsafe CloseHandle(self.hs[i]);
        }
    }
}

@platform(windows)
fn child_handle(r: &Redirect, which: u32, write: bool) Result<(*mut void, bool), IoError> {
    let mut sa = SECURITY_ATTRIBUTES {
        nLength: sizeof(SECURITY_ATTRIBUTES) as u32,
        lpSecurityDescriptor: null,
        bInheritHandle: 1,
    };
    let share = FILE_SHARE_READ | FILE_SHARE_WRITE;
    switch *r {
        Inherit => {
            return Ok((unsafe GetStdHandle(which), false));
        },
        Handle(f) => {
            let me = unsafe GetCurrentProcess();
            let mut h: *mut void = null;
            if unsafe DuplicateHandle(me, f.raw(), me, &mut h, 0, 1, DUPLICATE_SAME_ACCESS) == 0 {
                return fail::<(*mut void, bool)>(IoOp::Spawn);
            }
            return Ok((h, true));
        },
        Stdout => {
            return invalid::<(*mut void, bool)>(IoOp::Spawn);
        },
        _ => {},
    }
    let name = if let Path(p) = *r {
        p
    } else {
        "NUL"
    };
    let np = path::native(name, IoOp::Spawn)?;
    let mut h = INVALID_HANDLE_VALUE;
    if !write {
        h = unsafe CreateFileW(np.ptr(), GENERIC_READ, share, &mut sa, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, null);
    } else {
        let trunc = unsafe CreateFileW(np.ptr(), GENERIC_WRITE, share, null, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, null);
        if trunc == INVALID_HANDLE_VALUE {
            return fail::<(*mut void, bool)>(IoOp::Spawn);
        }
        unsafe CloseHandle(trunc);
        let append = FILE_APPEND_DATA | SYNCHRONIZE;
        h = unsafe CreateFileW(np.ptr(), append, share, &mut sa, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, null);
    }
    if h == INVALID_HANDLE_VALUE {
        return fail::<(*mut void, bool)>(IoOp::Spawn);
    }
    return Ok((h, true));
}

@platform(windows)
fn win_quote_into(w: &mut String, a: str) {
    let mut plain = a.len() != 0;
    for i in 0..a.len() {
        let c = a.byte_at(i);
        if c == b' ' || c == b'\t' || c == b'"' {
            plain = false;
        }
    }
    if plain {
        w.push_str(a);
        return;
    }
    w.push_byte(b'"');
    let mut bs: usize = 0;
    for i in 0..a.len() {
        let c = a.byte_at(i);
        if c == b'\\' {
            bs += 1;
            w.push_byte(b'\\');
        } else if c == b'"' {
            for _ in 0..bs + 1 {
                w.push_byte(b'\\');
            }
            bs = 0;
            w.push_byte(b'"');
        } else {
            bs = 0;
            w.push_byte(c);
        }
    }
    for _ in 0..bs {
        w.push_byte(b'\\');
    }
    w.push_byte(b'"');
}

/// Blocks until any unreaped child in `children` exits, returning `(index, status)`.
///
/// Uses `waitpid(-1)` on POSIX, so unreaped children outside `children` may also be reaped.
///
/// Errors: Returns `InvalidInput` if no unreaped children remain in `children`.
@platform(macos | ios | linux | android)
pub fn wait_any(children: []mut Child) Result<(usize, ExitStatus), IoError> {
    if first_live(children) == children.len() {
        return invalid::<(usize, ExitStatus)>(IoOp::Wait);
    }
    loop {
        let mut st: i32 = 0;
        let p = unsafe waitpid(-1, &mut st, 0);
        if p < 0 {
            if error::interrupted() {
                continue;
            }
            return fail::<(usize, ExitStatus)>(IoOp::Wait);
        }
        for i in 0..children.len() {
            if let Some(s) = children[i].reap_if(p, st) {
                return Ok((i, s));
            }
        }
    }
}
/// Blocks until any unreaped child in `children` exits, returning `(index, status)`.
///
/// Errors: Returns `InvalidInput` if no unreaped children remain in `children`.
@platform(windows)
pub fn wait_any(children: []mut Child) Result<(usize, ExitStatus), IoError> {
    let fl = first_live(children);
    if fl == children.len() {
        return invalid::<(usize, ExitStatus)>(IoOp::Wait);
    }
    loop {
        let first_ms = if children.len() <= 64 {
            INFINITE
        } else {
            0
        };
        if let Some(r) = wait_group(children, 0, first_ms)? {
            return Ok(r);
        }
        let mut from: usize = 64;
        while from < children.len() {
            if let Some(r) = wait_group(children, from, 0)? {
                return Ok(r);
            }
            from += 64;
        }
        if let Some(r) = wait_group(children, fl, 10)? {
            return Ok(r);
        }
    }
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn wait_any(_children: []mut Child) Result<(usize, ExitStatus), IoError> {
    return Err(error::unsupported(IoOp::Wait));
}

/// Polls `children` without blocking, returning `Some((index, status))` if one has exited.
///
/// Never reaps processes outside `children`.
pub fn try_wait_any(children: []mut Child) Result<Option<(usize, ExitStatus)>, IoError> {
    for i in 0..children.len() {
        if children[i].reaped() {
            continue;
        }
        if let Some(s) = children[i].try_wait()? {
            return Ok(Some((i, s)));
        }
    }
    return Ok(None);
}

@platform(!wasm)
fn first_live(children: []mut Child) usize {
    for i in 0..children.len() {
        if !children[i].reaped() {
            return i;
        }
    }
    return children.len();
}

@platform(windows)
fn wait_group(children: []mut Child, from: usize, ms: u32) Result<Option<(usize, ExitStatus)>, IoError> {
    let mut hs: [*mut void; 64] = [null as *mut void; 64];
    let mut at: [usize; 64] = [0; 64];
    let mut n: usize = 0;
    let end = (from + 64).min(children.len());
    for i in from..end {
        if !children[i].reaped() {
            hs[n] = children[i].raw_handle();
            at[n] = i;
            n += 1;
        }
    }
    if n == 0 {
        return Ok(None);
    }
    let w = unsafe WaitForMultipleObjects(n as u32, &hs[0], 0, ms);
    if w == WAIT_TIMEOUT {
        return Ok(None);
    }
    if w >= n as u32 {
        return fail::<Option<(usize, ExitStatus)>>(IoOp::Wait);
    }
    let i = at[w as usize];
    let s = children[i].exit_code()?;
    return Ok(Some((i, s)));
}

@platform(macos | ios | linux | android)
const fn status_of(st: i32) ExitStatus {
    if (st & 0x7f) == 0 {
        return Code(st >> 8 & 0xff);
    }
    return Signal(st & 0x7f);
}

/// Returns the current process ID.
@platform(!wasm)
pub fn pid() Result<u32, IoError> {
    return Ok(os_pid());
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn pid() Result<u32, IoError> {
    return Err(error::unsupported(IoOp::ProcessId));
}

@platform(macos | ios | linux | android)
fn os_pid() u32 {
    return unistd::getpid() as u32;
}
@platform(windows)
fn os_pid() u32 {
    return unsafe GetCurrentProcessId();
}

/// Reports whether process `pid` exists (including unreaped zombies).
///
/// Errors: Returns `InvalidInput` for `pid == 0`.
@platform(macos | ios | linux | android)
pub fn is_alive(pid: u32) Result<bool, IoError> {
    if pid == 0 || pid > i32::MAX as u32 {
        return invalid::<bool>(IoOp::Signal);
    }
    if unsafe c_kill(pid as i32, 0) == 0 {
        return Ok(true);
    }
    let e = errno::errno();
    if e == EPERM {
        return Ok(true);
    }
    if e == ESRCH {
        return Ok(false);
    }
    return fail::<bool>(IoOp::Signal);
}
/// Reports whether process `pid` is still running.
///
/// Errors: Returns `InvalidInput` for `pid == 0`.
@platform(windows)
pub fn is_alive(pid: u32) Result<bool, IoError> {
    if pid == 0 {
        return invalid::<bool>(IoOp::Signal);
    }
    let h = unsafe OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid);
    if h == null {
        let e = unsafe GetLastError();
        if e == ERROR_INVALID_PARAMETER {
            return Ok(false);
        }
        if e == ERROR_ACCESS_DENIED {
            return Ok(true);
        }
        return Err(error::code_error(e as i32, IoOp::Signal));
    }
    let mut code: u32 = 0;
    let ok = unsafe GetExitCodeProcess(h, &mut code) != 0;
    unsafe CloseHandle(h);
    if !ok {
        return fail::<bool>(IoOp::Signal);
    }
    return Ok(code == STILL_ACTIVE);
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn is_alive(_pid: u32) Result<bool, IoError> {
    return Err(error::unsupported(IoOp::Signal));
}

/// Returns the absolute path of the current executable.
@platform(macos | ios)
pub fn exe_path() Result<String, IoError> {
    let mut size: u32 = 1024;
    for _ in 0..3 {
        let mut out = String::with_capacity(size as usize);
        let mut sz = size;
        if unsafe _NSGetExecutablePath(out.spare_mut(size as usize) as *mut char, &mut sz) == 0 {
            out.advance_len(unsafe cstring::strnlen(out.as_ptr() as *const char, size as usize));
            return Ok(out);
        }
        size = sz;
    }
    return Err(IoError::new(IoErrorKind::Other, IoOp::ExePath));
}
/// Returns the absolute path of the current executable via `/proc/self/exe`.
@platform(linux | android)
pub fn exe_path() Result<String, IoError> {
    return fs::readlink("/proc/self/exe");
}
/// Returns the current executable path normalized with `'/'` separators.
@platform(windows)
pub fn exe_path() Result<String, IoError> {
    let mut buf = Vector::<u16>::new();
    let mut cap: u32 = 512;
    while cap <= 65536 {
        buf.clear();
        buf.resize_default(cap as usize);
        let n = unsafe GetModuleFileNameW(null, buf.index_range_mut(0..cap as usize).as_mut_ptr(), cap);
        if n == 0 {
            return fail::<String>(IoOp::ExePath);
        }
        if n < cap {
            let mut out = String::new();
            path::push_wide(&mut out, buf[0..n as usize], true, IoOp::ExePath)?;
            return Ok(out);
        }
        cap = cap * 2;
    }
    return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::ExePath));
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn exe_path() Result<String, IoError> {
    return Err(error::unsupported(IoOp::ExePath));
}

/// Returns the process working directory.
@platform(!windows)
pub fn current_dir() Result<String, IoError> {
    let mut cap: usize = 1024;
    while cap <= 1 << 20 {
        let mut out = String::with_capacity(cap);
        if unsafe unistd::getcwd(out.spare_mut(cap) as *mut char, cap) != null {
            out.advance_len(unsafe cstring::strnlen(out.as_ptr() as *const char, cap));
            return Ok(out);
        }
        if errno::errno() != ERANGE {
            return fail::<String>(IoOp::CurrentDir);
        }
        cap = cap * 2;
    }
    return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::CurrentDir));
}
/// Returns the process working directory normalized with `'/'` separators.
@platform(windows)
pub fn current_dir() Result<String, IoError> {
    let mut buf = Vector::<u16>::new();
    let mut cap: u32 = 512;
    for _ in 0..3 {
        buf.clear();
        buf.resize_default(cap as usize);
        let n = unsafe GetCurrentDirectoryW(cap, buf.index_range_mut(0..cap as usize).as_mut_ptr());
        if n == 0 {
            return fail::<String>(IoOp::CurrentDir);
        }
        if n < cap {
            let mut out = String::new();
            path::push_wide(&mut out, buf[0..n as usize], true, IoOp::CurrentDir)?;
            return Ok(out);
        }
        cap = n;
    }
    return Err(IoError::new(IoErrorKind::Other, IoOp::CurrentDir));
}

/// Changes the working directory of the entire process to `path`.
///
/// Errors: Returns [`IoError`] if `chdir` fails.
@platform(!windows)
pub fn set_current_dir(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::SetCurrentDir)?;
    if unsafe unistd::chdir(np.ptr()) != 0 {
        return fail::<Unit>(IoOp::SetCurrentDir);
    }
    return Ok(Unit {});
}
/// Changes the working directory of the entire process to `path`.
///
/// Errors: Returns [`IoError`] if `SetCurrentDirectoryW` fails.
@platform(windows)
pub fn set_current_dir(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::SetCurrentDir)?;
    if unsafe SetCurrentDirectoryW(np.ptr()) == 0 {
        return fail::<Unit>(IoOp::SetCurrentDir);
    }
    return Ok(Unit {});
}

/// Creates an anonymous close-on-exec OS pipe returning `(read_end, write_end)`.
@platform(linux | android)
pub fn pipe() Result<(fs::File, fs::File), IoError> {
    let mut fds: [i32; 2] = [-1, -1];
    if unsafe pipe2(&mut fds[0], fcntl::O_CLOEXEC) != 0 {
        return fail::<(fs::File, fs::File)>(IoOp::Pipe);
    }
    return Ok((unsafe fs::File::from_raw(fds[0]), unsafe fs::File::from_raw(fds[1])));
}
/// Creates an anonymous close-on-exec OS pipe returning `(read_end, write_end)`.
@platform(macos | ios)
pub fn pipe() Result<(fs::File, fs::File), IoError> {
    let mut fds: [i32; 2] = [-1, -1];
    if unsafe unistd::pipe(&mut fds[0]) != 0 {
        return fail::<(fs::File, fs::File)>(IoOp::Pipe);
    }
    let p = (unsafe fs::File::from_raw(fds[0]), unsafe fs::File::from_raw(fds[1]));
    for fd in fds {
        if unsafe fcntl::fcntl(fd, fcntl::F_SETFD, fcntl::FD_CLOEXEC) != 0 {
            return fail::<(fs::File, fs::File)>(IoOp::Pipe);
        }
    }
    return Ok(p);
}
/// Creates an anonymous non-inheritable OS pipe returning `(read_end, write_end)`.
@platform(windows)
pub fn pipe() Result<(fs::File, fs::File), IoError> {
    let mut r: *mut void = null;
    let mut w: *mut void = null;
    if unsafe CreatePipe(&mut r, &mut w, null, 0) == 0 {
        return fail::<(fs::File, fs::File)>(IoOp::Pipe);
    }
    return Ok((unsafe fs::File::from_raw(r), unsafe fs::File::from_raw(w)));
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn pipe() Result<(fs::File, fs::File), IoError> {
    return Err(error::unsupported(IoOp::Pipe));
}

/// Returns the process peak resident set size in bytes via `getrusage`.
@platform(macos | ios)
pub fn peak_rss() Result<u64, IoError> {
    let mut ru = unsafe zeroed::<rusage>();
    if unsafe getrusage(RUSAGE_SELF, &mut ru) != 0 {
        return fail::<u64>(IoOp::ResourceUsage);
    }
    return Ok(ru.ru_opaque[0] as u64);
}
/// Returns this process's peak resident set size (`VmHWM`) in bytes.
@platform(linux | android)
pub fn peak_rss() Result<u64, IoError> {
    let fd = unsafe fcntl::open("/proc/self/status".ptr() as *const char, fcntl::O_RDONLY);
    if fd < 0 {
        return fail::<u64>(IoOp::ResourceUsage);
    }
    let mut buf: [char; 4096] = [0 as char; 4096];
    let got = unsafe unistd::read(fd, (&mut buf[0]) as *mut char, 4095);
    let _ = unsafe unistd::close(fd);
    if got <= 0 {
        return fail::<u64>(IoOp::ResourceUsage);
    }
    let text = str::from_cbuf(buf);
    let at = text.find("\nVmHWM:");
    if at < 0 {
        return Err(error::unsupported(IoOp::ResourceUsage));
    }
    let rest = text.slice(at as usize + 7, text.len());
    let end = rest.find(" kB");
    if end < 0 {
        return Err(error::unsupported(IoOp::ResourceUsage));
    }
    return switch rest.slice(0, end as usize).trim().parse_u64() {
        Some(kib) => Ok(kib * 1024),
        None => Err(error::unsupported(IoOp::ResourceUsage)),
    };
}
/// Returns the process peak working set size in bytes via `GetProcessMemoryInfo`.
@platform(windows)
pub fn peak_rss() Result<u64, IoError> {
    let mut pmc = unsafe zeroed::<PROCESS_MEMORY_COUNTERS>();
    if unsafe K32GetProcessMemoryInfo(GetCurrentProcess(), &mut pmc, sizeof(PROCESS_MEMORY_COUNTERS) as u32) == 0 {
        return fail::<u64>(IoOp::ResourceUsage);
    }
    return Ok(pmc.PeakWorkingSetSize as u64);
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn peak_rss() Result<u64, IoError> {
    return Err(error::unsupported(IoOp::ResourceUsage));
}

/// Raises the process soft `RLIMIT_NOFILE` limit to at least `need`.
///
/// Errors: Returns `LimitExceeded` if the hard limit is below `need`.
@platform(macos | ios | linux | android)
pub fn raise_open_file_limit(need: u64) Result<Unit, IoError> {
    let mut r = rlimit { rlim_cur: 0, rlim_max: 0 };
    if unsafe getrlimit(RLIMIT_NOFILE, &mut r) != 0 {
        return fail::<Unit>(IoOp::SetLimit);
    }
    if r.rlim_cur != RLIM_INFINITY && r.rlim_cur < need {
        if r.rlim_max != RLIM_INFINITY && r.rlim_max < need {
            return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::SetLimit));
        }
        r.rlim_cur = need;
        if unsafe setrlimit(RLIMIT_NOFILE, &r) != 0 {
            return fail::<Unit>(IoOp::SetLimit);
        }
    }
    return Ok(Unit {});
}
/// No-op succeeding unconditionally on Windows (no POSIX descriptor soft limit).
@platform(windows)
pub fn raise_open_file_limit(_need: u64) Result<Unit, IoError> {
    return Ok(Unit {});
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn raise_open_file_limit(_need: u64) Result<Unit, IoError> {
    return Err(error::unsupported(IoOp::SetLimit));
}

fn fail<T>(op: IoOp) Result<T, IoError> {
    return Err(error::last_error(op));
}

@platform(!wasm)
const fn invalid<T>(op: IoOp) Result<T, IoError> {
    return Err(IoError::new(IoErrorKind::InvalidInput, op));
}

extend<'a> Redirect<'a> {
    @platform(windows)
    fn is_inherit(self: &Redirect<'a>) bool {
        return switch *self {
            Inherit => true,
            _ => false,
        };
    }
    @platform(!wasm)
    const fn is_stdout(self: &Redirect<'a>) bool {
        return switch *self {
            Stdout => true,
            _ => false,
        };
    }
}

extend<'a> Command<'a> {
    /// Builds a [`Command`] for `argv` inheriting environment, working directory, and streams.
    pub const fn new(argv: Slice<'a, str<'a>>) Command<'a> {
        return Command::<'a> {
            argv: argv,
            program: None,
            env: None,
            cwd: None,
            command_line: None,
            stdin: Inherit,
            stdout: Inherit,
            stderr: Inherit,
        };
    }
}

extend Child {
    @platform(!wasm)
    fn adopt(raw: ChildRaw, pid: u32) Child {
        return Child { raw: raw, pid: pid, status: None };
    }

    /// Returns the child process's OS identifier.
    pub fn id(self: &Child) u32 {
        return self.pid;
    }

    fn reaped(self: &Child) bool {
        return self.status.is_some();
    }

    @platform(macos | ios | linux | android)
    fn reap_if(self: &mut Child, pid: i32, st: i32) Option<ExitStatus> {
        if self.status.is_some() || self.raw != pid {
            return None;
        }
        self.status = Some(status_of(st));
        return self.status;
    }

    /// Blocks until the child exits and returns its [`ExitStatus`] (cached for repeat calls).
    @platform(macos | ios | linux | android)
    pub fn wait(self: &mut Child) Result<ExitStatus, IoError> {
        if let Some(s) = self.status {
            return Ok(s);
        }
        let mut st: i32 = 0;
        while unsafe waitpid(self.raw, &mut st, 0) < 0 {
            if !error::interrupted() {
                return fail::<ExitStatus>(IoOp::Wait);
            }
        }
        let s = status_of(st);
        self.status = Some(s);
        return Ok(s);
    }
    /// Blocks until the child exits and returns its [`ExitStatus`] (cached for repeat calls).
    @platform(windows)
    pub fn wait(self: &mut Child) Result<ExitStatus, IoError> {
        if let Some(s) = self.status {
            return Ok(s);
        }
        if unsafe WaitForSingleObject(self.raw, INFINITE) != WAIT_OBJECT_0 {
            return fail::<ExitStatus>(IoOp::Wait);
        }
        return self.exit_code();
    }
    /// Always returns `Unsupported` on WASI.
    @platform(wasm)
    pub fn wait(self: &mut Child) Result<ExitStatus, IoError> {
        return Err(error::unsupported(IoOp::Wait));
    }

    /// Checks whether the child has exited without blocking, returning `None` if still running.
    @platform(macos | ios | linux | android)
    pub fn try_wait(self: &mut Child) Result<Option<ExitStatus>, IoError> {
        if self.status.is_some() {
            return Ok(self.status);
        }
        let mut st: i32 = 0;
        loop {
            let r = unsafe waitpid(self.raw, &mut st, WNOHANG);
            if r == self.raw {
                self.status = Some(status_of(st));
                return Ok(self.status);
            }
            if r == 0 {
                return Ok(None);
            }
            if !error::interrupted() {
                return fail::<Option<ExitStatus>>(IoOp::Wait);
            }
        }
    }
    /// Checks whether the child has exited without blocking, returning `None` if still running.
    @platform(windows)
    pub fn try_wait(self: &mut Child) Result<Option<ExitStatus>, IoError> {
        if self.status.is_some() {
            return Ok(self.status);
        }
        let w = unsafe WaitForSingleObject(self.raw, 0);
        if w == WAIT_TIMEOUT {
            return Ok(None);
        }
        if w != WAIT_OBJECT_0 {
            return fail::<Option<ExitStatus>>(IoOp::Wait);
        }
        let s = self.exit_code()?;
        return Ok(Some(s));
    }
    /// Always returns `Unsupported` on WASI.
    @platform(wasm)
    pub fn try_wait(self: &mut Child) Result<Option<ExitStatus>, IoError> {
        return Err(error::unsupported(IoOp::Wait));
    }

    @platform(windows)
    fn raw_handle(self: &Child) *mut void {
        return self.raw;
    }

    @platform(windows)
    fn exit_code(self: &mut Child) Result<ExitStatus, IoError> {
        let mut code: u32 = 1;
        if unsafe GetExitCodeProcess(self.raw, &mut code) == 0 {
            return fail::<ExitStatus>(IoOp::Wait);
        }
        let s = ExitStatus::Code(code as i32);
        self.status = Some(s);
        return Ok(s);
    }

    /// Forcefully terminates the child (`SIGKILL`; caller must still call [`Child::wait`]).
    @platform(macos | ios | linux | android)
    pub fn kill(self: &mut Child) Result<Unit, IoError> {
        if self.status.is_none() && unsafe c_kill(self.raw, SIGKILL) != 0 {
            return fail::<Unit>(IoOp::Kill);
        }
        return Ok(Unit {});
    }
    /// Forcefully terminates the child (`TerminateProcess` with code 137; no-op if already reaped).
    @platform(windows)
    pub fn kill(self: &mut Child) Result<Unit, IoError> {
        if self.status.is_none() && unsafe TerminateProcess(self.raw, 137) == 0 {
            if unsafe WaitForSingleObject(self.raw, 0) != WAIT_OBJECT_0 {
                return fail::<Unit>(IoOp::Kill);
            }
        }
        return Ok(Unit {});
    }
    /// Always returns `Unsupported` on WASI.
    @platform(wasm)
    pub fn kill(self: &mut Child) Result<Unit, IoError> {
        return Err(error::unsupported(IoOp::Kill));
    }
}

@platform(windows)
extend Child as Free {
    pub fn free(self: &mut Child) {
        unsafe CloseHandle(self.raw);
    }
}
