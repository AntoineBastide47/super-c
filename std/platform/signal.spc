// OS signal handling (POSIX `Signal`) and console control events (Windows `ConsoleEvent`).
// WASI returns `Unsupported` for signal registration; custom handlers are `unsafe` because
// POSIX handlers run asynchronously and may call only async-signal-safe operations.

import std::platform::error;
import std::mem::ptr;

@platform(macos | ios)
type sigset_t = u32;

@platform(macos | ios | linux | android)
extern "C" "signal.h" {
    @platform(linux)
    @import("sigset_t")
    struct sigset_t {
        @import("__val")
        pub val: [u64; 16],
    }
    @platform(android)
    @layout(8, 8)
    type sigset_t;
    @platform(macos | ios)
    struct sigaction {
        @import("sa_handler")
        pub handler: fn(i32),
        pub sa_mask: sigset_t,
        pub sa_flags: i32,
    }
    @platform(linux)
    struct sigaction {
        @import("sa_handler")
        pub handler: fn(i32),
        pub sa_mask: sigset_t,
        pub sa_flags: i32,
        pub sa_restorer: fn(),
    }
    @platform(android)
    struct sigaction {
        pub sa_flags: u32,
        @import("sa_handler")
        pub handler: fn(i32),
        pub sa_mask: sigset_t,
        pub sa_restorer: fn(),
    }
    @import("sigaction")
    fn c_sigaction(sig: i32, act: *const sigaction, old: *mut sigaction) i32;
    fn sigemptyset(set: *mut sigset_t) i32;
    const SIGHUP: i32;
    const SIGINT: i32;
    const SIGQUIT: i32;
    const SIGPIPE: i32;
    const SIGALRM: i32;
    const SIGTERM: i32;
    const SIGCHLD: i32;
    const SIGUSR1: i32;
    const SIGUSR2: i32;
    @platform(macos | ios)
    const SA_RESTART: i32 = 2;
    @platform(linux)
    const SA_RESTART: i32 = 0x10000000;
    @platform(android)
    const SA_RESTART: u32 = 0x10000000;
}

@platform(macos | ios | linux | android)
const SIGWINCH: i32 = 28;

@platform(windows)
extern "C" "windows.h" {
    @layout(8, 8)
    type PHANDLER_ROUTINE;
    fn SetConsoleCtrlHandler(routine: PHANDLER_ROUTINE, add: i32) i32;
}

/// Standard POSIX signals that programs commonly handle or ignore.
@platform(!windows)
@derive(Eq, Format)
pub enum Signal {
    /// Terminal hangup (`SIGHUP`).
    Hangup,
    /// Interactive keyboard interrupt (`SIGINT`).
    Interrupt,
    /// Interactive quit signal (`SIGQUIT`).
    Quit,
    /// Write to a closed pipe or socket (`SIGPIPE`).
    Pipe,
    /// Timer expiration (`SIGALRM`).
    Alarm,
    /// Polite termination request (`SIGTERM`).
    Terminate,
    /// Child process status change (`SIGCHLD`).
    Child,
    /// User-defined signal 1 (`SIGUSR1`).
    User1,
    /// User-defined signal 2 (`SIGUSR2`).
    User2,
    /// Terminal window resize (`SIGWINCH`).
    WindowChange,
}

/// Windows console control event codes (`CTRL_*_EVENT`).
@platform(windows)
@derive(Eq, Format)
pub enum ConsoleEvent {
    /// Ctrl+C received (`CTRL_C_EVENT`).
    CtrlC = 0,
    /// Ctrl+Break received (`CTRL_BREAK_EVENT`).
    CtrlBreak = 1,
    /// Console window closed (`CTRL_CLOSE_EVENT`).
    Close = 2,
    /// User logoff notification (`CTRL_LOGOFF_EVENT`).
    Logoff = 5,
    /// System shutdown notification (`CTRL_SHUTDOWN_EVENT`).
    Shutdown = 6,
}

// Function-pointer to `*mut void` bit-cast overlay for passing POSIX `sigaction` handlers across FFI.
@platform(macos | ios | linux | android)
union SignalHandler {
    pub f: fn(i32),
    pub p: *mut void,
}

// Function-pointer bit-cast overlay for registering Win32 `SetConsoleCtrlHandler` callbacks (`PHANDLER_ROUTINE`).
@platform(windows)
union ConsoleHandler {
    pub f: fn(u32) i32,
    pub p: *mut void,
    pub h: PHANDLER_ROUTINE,
}

/// Returns the platform-specific POSIX signal number for `s`.
@platform(macos | ios | linux | android)
pub const fn number(s: Signal) i32 {
    return switch s {
        Hangup => SIGHUP,
        Interrupt => SIGINT,
        Quit => SIGQUIT,
        Pipe => SIGPIPE,
        Alarm => SIGALRM,
        Terminate => SIGTERM,
        Child => SIGCHLD,
        User1 => SIGUSR1,
        User2 => SIGUSR2,
        WindowChange => SIGWINCH,
    };
}

/// Restores the OS default disposition for signal `s`.
///
/// Errors: Returns [`IoError`] if `sigaction` fails or `Unsupported` on WASI.
@platform(!windows)
pub fn set_default(s: Signal) Result<Unit, IoError> {
    return install(s, null);
}

/// Configures signal `s` to be ignored (inherited across `exec` by child processes).
///
/// Errors: Returns [`IoError`] if `sigaction` fails or `Unsupported` on WASI.
@platform(!windows)
pub fn ignore(s: Signal) Result<Unit, IoError> {
    return install(s, ptr::from_addr_mut::<void>(1));
}

/// Installs `handler(signum)` for signal `s` with `SA_RESTART`.
///
/// Errors: Returns [`IoError`] if `sigaction` fails.
///
/// Safety: `handler` may only invoke async-signal-safe functions and touch atomic/volatile state.
@platform(macos | ios | linux | android)
pub unsafe fn set_handler(s: Signal, handler: fn(i32)) Result<Unit, IoError> {
    return install(s, SignalHandler { f: handler }.p);
}
/// Always returns `Unsupported` on WASI.
///
/// Safety: Matches the cross-platform `set_handler` contract.
@platform(wasm)
pub unsafe fn set_handler(_s: Signal, _handler: fn(i32)) Result<Unit, IoError> {
    return Err(error::unsupported(IoOp::Signal));
}

@platform(macos | ios | linux | android)
fn install(s: Signal, h: *mut void) Result<Unit, IoError> {
    let mut sa = unsafe zeroed::<sigaction>();
    sa.handler = SignalHandler { p: h }.f;
    sa.sa_flags = SA_RESTART;
    unsafe sigemptyset(&mut sa.sa_mask);
    if unsafe c_sigaction(number(s), &sa, null) != 0 {
        return Err(error::last_error(IoOp::Signal));
    }
    return Ok(Unit {});
}
@platform(wasm)
fn install(_s: Signal, _h: *mut void) Result<Unit, IoError> {
    return Err(error::unsupported(IoOp::Signal));
}

/// Registers Windows console control handler `routine` via `SetConsoleCtrlHandler`.
///
/// Errors: Returns [`IoError`] if registration fails.
///
/// Safety: `routine` runs asynchronously on an OS-created thread and must be thread-safe.
@platform(windows)
pub unsafe fn add_console_handler(routine: fn(u32) i32) Result<Unit, IoError> {
    return console_handler(ConsoleHandler { f: routine }.p, 1);
}

/// Unregisters Windows console control handler `routine`.
///
/// Errors: Returns [`IoError`] if removal fails.
@platform(windows)
pub fn remove_console_handler(routine: fn(u32) i32) Result<Unit, IoError> {
    return console_handler(ConsoleHandler { f: routine }.p, 0);
}

/// Enables or disables ignoring Ctrl+C events for this process (inherited by children).
///
/// Errors: Returns [`IoError`] if `SetConsoleCtrlHandler` fails.
@platform(windows)
pub fn ignore_ctrl_c(on: bool) Result<Unit, IoError> {
    return console_handler(null, on as i32);
}

/// Converts a raw Win32 `CTRL_*_EVENT` code into a [`ConsoleEvent`], or `None` if unknown.
@platform(windows)
pub fn console_event(code: u32) Option<ConsoleEvent> {
    return switch code {
        0 => Some(CtrlC),
        1 => Some(CtrlBreak),
        2 => Some(Close),
        5 => Some(Logoff),
        6 => Some(Shutdown),
        _ => None,
    };
}

@platform(windows)
fn console_handler(p: *mut void, add: i32) Result<Unit, IoError> {
    if unsafe SetConsoleCtrlHandler(ConsoleHandler { p: p }.h, add) == 0 {
        return Err(error::last_error(IoOp::Signal));
    }
    return Ok(Unit {});
}
