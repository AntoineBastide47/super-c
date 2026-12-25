// The runtime every program links (`loader::Package::rt_module`): the traps the emitted code calls
// (`__sc_panic`, `__sc_assert_fail` and the rest `super_rt.h` declares, `emit::rt_h`), the coroutine
// scheduler's preemption and cancellation hooks, the reflection registry, the allocation tracker that
// every extern C `malloc`, `calloc`, `realloc` and `free` call reaches (`Mangler::tracked_alloc`), the
// stack-overflow and illegal-instruction reports, and the test-timeout stack dumps.
//
// The module allocates through the C allocator itself, never through the tracker (its `malloc` binding
// keeps its C name), and no std container: the tracker's tables are pages from the system. Its signal
// handlers call only async-signal-safe functions, and it prints no preemption safepoints
// (`loader::runtime_path`). It imports no module and names no prelude item, so that a program emits only
// the std code it uses (`compute_emit_live`).
// The atomics of `super_rt.h`, bound by C name: an import of `atomic` would emit that module into every
// program.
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

// The C allocator and the process calls, under their C names.
extern "C" "stdlib.h" {
    @import("malloc")
    fn c_malloc(n: usize) *mut void;
    @import("calloc")
    fn c_calloc(count: usize, n: usize) *mut void;
    @import("realloc")
    fn c_realloc(p: *mut void, n: usize) *mut void;
    @import("free")
    fn c_free(p: *mut void);
    @platform(!windows)
    @import("aligned_alloc")
    fn c_aligned_alloc(align: usize, n: usize) *mut void;
    @import("getenv")
    fn c_getenv(name: *const char) *const char;
    @import("_Exit")
    fn c_exit_now(code: i32);
    @import("abort")
    fn c_abort();
    @import("atexit")
    fn c_atexit(f: fn()) i32;
    @import("qsort")
    fn c_qsort(base: *mut void, n: usize, size: usize, cmp: fn(*const void, *const void) i32);
}

// glibc keeps `atexit` in its static `libc_nonshared.a`, which only its C toolchain links; the own linker
// links the shared C library alone. The runtime defines it as that archive does: a handler of this image
// (`__dso_handle`, which the C toolchain's start files or the own linker define).
@platform(linux)
extern "C" {
    fn __cxa_atexit(f: fn(), arg: *mut void, dso: *mut void) i32;
    static mut __dso_handle: u8;
}

@platform(linux)
@export("atexit")
fn own_atexit(f: fn()) i32 {
    return unsafe __cxa_atexit(f, null, &mut __dso_handle);
}

extern "C" "stdio.h" {
    @import("fflush")
    fn c_fflush(f: *mut void) i32;
    @import("snprintf")
    fn c_snprintf(buf: *mut char, n: usize, fmt: *const char, ...) i32;
}

// The bytes the reports print go straight to file descriptor 2, unbuffered as C's stderr is.
@platform(!windows)
extern "C" "unistd.h" {
    @import("write")
    fn c_write(fd: i32, buf: *const void, n: usize) isize;
}
@platform(windows)
extern "C" "io.h" {
    @import("_write")
    fn c_write(fd: i32, buf: *const void, n: u32) i32;
}

extern "C" "string.h" {
    @import("memcpy")
    fn c_memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    @import("memset")
    fn c_memset(dst: *mut void, c: i32, n: usize) *mut void;
    @import("strlen")
    fn c_strlen(s: *const char) usize;
}

// ---- output ---------------------------------------------------------------------------------------

// The `n` bytes at `p` on stderr.
@platform(!windows)
fn put_bytes(p: *const u8, n: usize) {
    unsafe c_write(2, p, n);
}
@platform(windows)
fn put_bytes(p: *const u8, n: usize) {
    unsafe c_write(2, p, n as u32);
}

// `s` (NUL-terminated) on stderr.
fn put(s: *const char) {
    put_bytes(s as *const u8, unsafe c_strlen(s));
}

// `v` in decimal on stderr.
fn put_dec(v: u64) {
    let mut b = [0u8; 24];
    let n = dec_text(&mut b, v);
    put_bytes(&b[24 - n], n);
}

// `v` in lowercase hexadecimal after `0x` on stderr.
fn put_hex(v: u64) {
    let mut b = [0u8; 18];
    let mut i: usize = 18;
    let mut x = v;
    loop {
        i -= 1;
        b[i] = hex_digit((x & 15) as u8);
        x >>= 4;
        if x == 0 {
            break;
        }
    }
    i -= 2;
    b[i] = b'0';
    b[i + 1] = b'x';
    put_bytes(&b[i], 18 - i);
}

// The lowercase hexadecimal digit of `d` (below 16).
const fn hex_digit(d: u8) u8 {
    if d < 10 {
        return b'0' + d;
    }
    return b'a' + (d - 10);
}

// The decimal digits of `v` at the end of `b`; returns how many.
const fn dec_text(b: &mut [u8; 24], v: u64) usize {
    let mut i: usize = 24;
    let mut x = v;
    loop {
        i -= 1;
        b[i] = b'0' + (x % 10) as u8;
        x /= 10;
        if x == 0 {
            break;
        }
    }
    return 24 - i;
}

// End the process after a trap: abort does not flush, and stdout is block-buffered when captured into a
// pipe or a file, so the output printed before the trap would be lost.
@noreturn
fn die() {
    unsafe c_fflush(null);
    unsafe c_abort();
}

// ---- traps --------------------------------------------------------------------------------------------

// The id of the coroutine running on this thread, 0 on a plain thread: a panic names its task.
@thread_local
static mut TASK_ID: u64 = 0;

// Record the id of the coroutine this thread runs (0: none), which a panic names.
@export("__sc_set_task_id")
fn set_task_id(id: u64) {
    unsafe TASK_ID = id;
}

// Per-thread hooks installed by `std::rt::counts` in `-fblock-counts` builds (unused otherwise).
const fn bc_noop() {}
static mut BC_HOOKS_ON: i32 = 0;
static mut BC_ENTER: fn() = bc_noop;
static mut BC_EXIT: fn() = bc_noop;

@export("__sc_rt_bc_hooks")
fn rt_bc_hooks(enter: fn(), exit: fn()) {
    unsafe BC_ENTER = enter;
    unsafe BC_EXIT = exit;
    unsafe atomic_store_i32(&mut BC_HOOKS_ON, 1, RELEASE);
}

@export("__sc_bc_has_hooks")
fn bc_has_hooks() i32 {
    return unsafe atomic_load_i32(&BC_HOOKS_ON, ACQUIRE);
}

@export("__sc_bc_on_thread_enter")
fn bc_on_thread_enter() {
    if unsafe atomic_load_i32(&BC_HOOKS_ON, ACQUIRE) != 0 {
        let f = unsafe BC_ENTER;
        f();
    }
}

@export("__sc_bc_on_thread_exit")
fn bc_on_thread_exit() {
    if unsafe atomic_load_i32(&BC_HOOKS_ON, ACQUIRE) != 0 {
        let f = unsafe BC_EXIT;
        f();
    }
}

// `<prefix>[task <id>] ` on stderr, the task part only on a coroutine.
fn trap_head(prefix: *const char) {
    put(prefix);
    let id = unsafe TASK_ID;
    if id != 0 {
        put("[task ");
        put_dec(id);
        put("] ");
    }
}

// `super-c: <m>` on stderr, then abort.
@export("__sc_panic")
@noreturn
@cold
fn trap(m: *const char) {
    trap_head("super-c: ");
    put(m);
    put("\n");
    die();
}

// `panic: <the n bytes at p>` on stderr, then abort: `panic` of std's core.
@export("__sc_panic_str")
@noreturn
@cold
fn trap_str(p: *const u8, n: usize) {
    trap_head("panic: ");
    put_bytes(p, n);
    put("\n");
    die();
}

// `panic: <the n bytes at p><the m bytes at q>` on stderr, then abort: `panic_parts` of std's core.
@export("__sc_panic_str2")
@noreturn
@cold
fn trap_str2(p: *const u8, n: usize, q: *const u8, m: usize) {
    trap_head("panic: ");
    put_bytes(p, n);
    put_bytes(q, m);
    put("\n");
    die();
}

// A failed `assert`: `head`, the `n` bytes at `m` and `tail` on stderr, then abort.
@export("__sc_assert_fail")
@noreturn
@cold
@noinline
fn assert_fail(head: *const char, m: *const u8, n: usize, tail: *const char) {
    put(head);
    if n != 0 {
        put_bytes(m, n);
    }
    put(tail);
    die();
}

// A failed `assert_eq` or `assert_ne` the native backends compile: `head`, the two operands of kind `kind`
// (`ASSERT_*`: a signed or unsigned integer, an f64 by its bits, a bool, a `str` of `n` bytes at `v`, or
// none to print) as C prints them, and `tail`; then abort.
@export("__sc_assert_vals")
@noreturn
@cold
@noinline
fn assert_vals(head: *const char, kind: u32, l: u64, ln: u64, r: u64, rn: u64, tail: *const char) {
    put(head);
    assert_val("  left:  ", kind, l, ln);
    assert_val("  right: ", kind, r, rn);
    put(tail);
    die();
}

const ASSERT_I64: u32 = 1;
const ASSERT_U64: u32 = 2;
const ASSERT_F64: u32 = 3;
const ASSERT_BOOL: u32 = 4;
const ASSERT_STR: u32 = 5;

// One operand line of `assert_vals`.
fn assert_val(label: *const char, kind: u32, v: u64, n: u64) {
    if kind == 0 || kind > ASSERT_STR {
        return;
    }
    put(label);
    if kind == ASSERT_I64 && v >> 63 != 0 {
        put("-");
        put_dec(~v + 1);
    } else if kind == ASSERT_I64 || kind == ASSERT_U64 {
        put_dec(v);
    } else if kind == ASSERT_F64 {
        let mut b = [0 as char; 64];
        // The bits as a double, by a copy: a cast pointer would break C's aliasing rules.
        let mut f: f64 = 0.0;
        unsafe c_memcpy(&mut f, &v, 8);
        // A NaN's sign is the machine's (IEEE 754 leaves it open): every NaN prints as `nan`.
        if f != f {
            put("nan");
        } else {
            let w = unsafe c_snprintf(&mut b[0], 64, "%g", f);
            put_bytes(((&b[0]) as *const char) as *const u8, w as usize);
        }
    } else if kind == ASSERT_BOOL {
        put(
            if v != 0 {
                "true"
            } else {
                "false"
            },
        );
    } else {
        put("\"");
        put_bytes(v as *const u8, n as usize);
        put("\"");
    }
    put("\n");
}

// An atomic operation given a memory order it cannot take.
@export("__sc_trap_order")
@noreturn
@cold
fn trap_order() {
    trap("invalid memory order");
}

// A pointer distance over a zero-sized element type: bytes cannot encode an element count.
@export("__sc_zst_ptrdiff")
@noreturn
@cold
fn zst_ptrdiff() {
    trap("pointer distance on a zero-sized element type");
}

// ---- scheduler hooks --------------------------------------------------------------------------------
// Installed by the scheduler before it starts any worker. A thread the program started itself runs
// safepoints too, maybe while another thread starts the scheduler: the hooks are read and written with
// relaxed atomics, as the functions' addresses (0: none yet).

static mut PRE_HOOK: usize = 0;
static mut CANCEL_HOOK: usize = 0;

// Install the preemption hook every safepoint of a running task calls.
@export("__sc_set_preempt_hook")
fn set_preempt_hook(f: fn()) {
    unsafe atomic_store_usize(&mut PRE_HOOK, f as usize, RELAXED);
}

// Install the cancellation hook a combined safepoint asks: 1 when it accepted a pending cancellation.
@export("__sc_set_cancel_hook")
fn set_cancel_hook(f: fn() i32) {
    unsafe atomic_store_usize(&mut CANCEL_HOOK, f as usize, RELAXED);
}

// The cold half of a safepoint tick: run the preemption hook, and hand back the tick budget.
@export("__sc_preempt_check")
fn preempt_check() i32 {
    let f = unsafe atomic_load_usize(&PRE_HOOK, RELAXED);
    if f != 0 {
        let h = unsafe {
            f as fn()
        };
        h();
    }
    return 2048;
}

// The cancellation half of a combined safepoint: 1 when the hook accepted a pending cancellation.
@export("__sc_cancel_tick")
fn cancel_tick() i32 {
    let f = unsafe atomic_load_usize(&CANCEL_HOOK, RELAXED);
    if f == 0 {
        return 0;
    }
    let h = unsafe {
        f as fn() i32
    };
    return h();
}

// ---- reflection registry ------------------------------------------------------------------------
// The registry unit's constructor records its static table of the `@reflect` descriptors before main;
// the runtime keeps only the table's address. External tools dlopen the binary and read it through
// `__sc_reflect_types`.

static mut REFL: *const *const void = null;
static mut REFL_N: usize = 0;

@export("__sc_reflect_register")
fn reflect_register(roots: *const *const void, n: usize) {
    unsafe REFL = roots;
    unsafe REFL_N = n;
}

@export("__sc_reflect_types")
fn reflect_types(n: *mut usize) *const *const void {
    if n != null {
        unsafe *n = unsafe REFL_N;
    }
    return unsafe REFL;
}

// ---- POSIX bindings ------------------------------------------------------------------------------

@platform(macos | ios | linux | android)
extern "C" "unistd.h" {
    @import("close")
    fn c_close(fd: i32) i32;
    @import("getpid")
    fn c_getpid() i32;
    @import("sysconf")
    fn c_sysconf(name: i32) isize;
    @import("_exit")
    fn c_exit_fast(code: i32);
    @platform(macos | ios)
    @import("_SC_PAGESIZE")
    const SC_PAGESIZE: i32 = 29;
    @platform(linux | android)
    @import("_SC_PAGESIZE")
    const SC_PAGESIZE: i32 = 30;
}

@platform(macos | ios | linux | android)
extern "C" "fcntl.h" {
    @import("open")
    fn c_open(path: *const char, flags: i32, ...) i32;
    const O_WRONLY: i32 = 1;
    @platform(macos | ios)
    const O_APPEND: i32 = 8;
    @platform(linux | android)
    const O_APPEND: i32 = 0o2000;
    @platform(macos | ios)
    const O_CREAT: i32 = 0x200;
    @platform(linux | android)
    const O_CREAT: i32 = 0o100;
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
// <sys/mman.h> defines MAP_ANON on Darwin only for _DARWIN_C_SOURCE, which the build's POSIX level hides.
@platform(macos | ios)
const MAP_ANON: i32 = 0x1000;

@platform(macos | ios | linux | android)
extern "C" "time.h" {
    struct timespec {
        pub tv_sec: i64,
        pub tv_nsec: isize,
    }
    fn nanosleep(req: *const timespec, rem: *mut timespec) i32;
}

// `sa_mask` of `struct sigaction`: an integer on Darwin, a struct of words on glibc.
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
    // `sa_handler` is the header's macro over the handler union's first member; `sa_sigaction` is the
    // same storage.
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
    // Bionic LP64 orders `sa_flags` before the handler union and uses an 8-byte `sigset_t`.
    @platform(android)
    struct sigaction {
        pub sa_flags: i32,
        @import("sa_handler")
        pub handler: fn(i32),
        pub sa_mask: sigset_t,
        pub sa_restorer: fn(),
    }
    @platform(macos | ios)
    @import("stack_t")
    struct stack_t {
        pub ss_sp: *mut void,
        pub ss_size: usize,
        pub ss_flags: i32,
    }
    @platform(linux | android)
    @import("stack_t")
    struct stack_t {
        pub ss_sp: *mut void,
        pub ss_flags: i32,
        pub ss_size: usize,
    }
    @import("sigaction")
    fn c_sigaction(sig: i32, act: *const sigaction, old: *mut sigaction) i32;
    fn sigemptyset(set: *mut sigset_t) i32;
    fn sigaltstack(ss: *const stack_t, old: *mut stack_t) i32;
    fn raise(sig: i32) i32;
    const SIGILL: i32 = 4;
    const SIGSEGV: i32 = 11;
    @platform(macos | ios)
    const SIGBUS: i32 = 10;
    @platform(linux | android)
    const SIGBUS: i32 = 7;
    @platform(macos | ios)
    const SIGUSR2: i32 = 31;
    @platform(linux | android)
    const SIGUSR2: i32 = 12;
    @platform(macos | ios)
    const SIGURG: i32 = 16;
    @platform(linux | android)
    const SIGURG: i32 = 23;
    @platform(macos | ios)
    const SA_ONSTACK: i32 = 1;
    @platform(linux | android)
    const SA_ONSTACK: i32 = 0x08000000;
    @platform(macos | ios)
    const SA_RESTART: i32 = 2;
    @platform(linux | android)
    const SA_RESTART: i32 = 0x10000000;
    @platform(macos | ios)
    const SA_SIGINFO: i32 = 0x40;
    @platform(linux | android)
    const SA_SIGINFO: i32 = 4;
    const SS_ONSTACK: i32 = 1;
    @platform(macos | ios)
    const SS_DISABLE: i32 = 4;
    @platform(linux | android)
    const SS_DISABLE: i32 = 2;
    const SEGV_MAPERR: i32 = 1;
    const SEGV_ACCERR: i32 = 2;
    const BUS_ADRALN: i32 = 1;
    const BUS_ADRERR: i32 = 2;
    const BUS_OBJERR: i32 = 3;
}

// A signal handler as `sa_handler` holds it, for either handler form, and its address (SIG_DFL is 0,
// SIG_IGN 1).
@platform(macos | ios | linux | android)
union HandlerBits {
    pub f: fn(i32),
    pub info: fn(i32, *mut void, *mut void),
    pub n: usize,
}

// The kernel's signal records, read at fixed offsets: `siginfo_t` holds its fault address in a union the
// headers name only through macros, and a `ucontext_t` is several kilobytes of state of which only the
// stack pointer is read. `si_code` sits at byte 8 everywhere.
@platform(macos | ios)
const SI_ADDR_AT: usize = 24;
@platform(linux | android)
const SI_ADDR_AT: usize = 16;
const SI_CODE_AT: usize = 8;
// Darwin: `uc_mcontext` points to the machine context, whose thread state follows a 16-byte exception
// state: `__sp` after x0..x28, fp and lr on arm64, `__rsp` the eighth register on x86_64.
@platform(macos | ios)
const UC_MCONTEXT_AT: usize = 48;
@platform(macos | ios)
@arch(aarch64)
const MC_SP_AT: usize = 264;
@platform(macos | ios)
@arch(x86_64)
const MC_SP_AT: usize = 72;
// Linux: the machine context sits in the context after uc_flags, uc_link and uc_stack (40 bytes):
// gregs[REG_RSP] (15) on x86_64; on arm64 after a 128-byte signal mask, 16-aligned at 176, then
// fault_address and regs[31].
@platform(linux | android)
@arch(x86_64)
const UC_SP_AT: usize = 160;
@platform(linux | android)
@arch(aarch64)
const UC_SP_AT: usize = 432;

// ---- POSIX stack-overflow report -------------------------------------------------------------------
// A stack that runs into its guard faults, and without a handler the process dies on a bare SIGSEGV or
// SIGBUS. This prints which stack ran out and exits with 134, the status of the abort a panic ends in
// (the test runner reads both as a panic). The main thread is armed before main; std's runtime arms every
// thread it starts (`stack_arm`). An armed thread runs the handler on a signal stack of its own, since the
// faulting stack has no room left, and the base of that signal stack records the bounds of the thread's
// own stack. The handler finds the record through sigaltstack, so it reads no thread-local storage before
// it knows the thread is armed. A fault is an overflow when its address is in the guard region below the
// running thread's own stack or, while the thread runs on another stack (a coroutine's), within STK_NEAR
// of the stack pointer. Any other fault goes to the handler installed before this one, else to the
// default action: a wild pointer still crashes as one.

@platform(macos | ios | linux | android)
const STK_MAGIC: u64 = 0x31544b535f4353; // "SC_STK1"
// A fault this close to the stack pointer is the stack running out: wider than any frame that stays near
// its guard, far narrower than where a wild pointer lands.
@platform(macos | ios | linux | android)
const STK_NEAR: usize = 128 << 10;
// Around a stack's low end: its guard (glibc counted the guard into the stack, pages may be 64 KiB), and
// how far below it a frame has already moved the stack pointer at the fault where no probe touches the
// frame first (Linux). Smaller than a coroutine stack, so a coroutine stack mapped just below a worker's
// own stack does not read as the worker's.
@platform(macos | ios | linux | android)
const STK_SLACK: usize = 64 << 10;
// Each signal stack: SIGSTKSZ, at least 64 KiB.
@platform(macos | ios)
const STK_ALT_MIN: usize = 131072;
@platform(linux | android)
const STK_ALT_MIN: usize = 65536;
// Signal stacks of ended threads, kept for the next armed thread: a fresh mapping, its first touch and its
// unmap cost about 2 us of each thread's start. Each slot is taken and filled with one atomic operation,
// so the cache needs no lock; at most STK_CACHE stacks wait in it, the rest are unmapped.
@platform(macos | ios | linux | android)
const STK_CACHE: usize = 64;

// The record at the base of a thread's signal stack: its own stack runs from lo up to hi (lo 0: unknown).
@platform(macos | ios | linux | android)
struct StkRec {
    pub magic: u64,
    pub lo: usize,
    pub hi: usize,
    pub main: u64,
}

// The task stack size std's runtime hands out, for the message only.
@platform(!wasm)
static mut STK_TASK: usize = 0;
@platform(macos | ios | linux | android)
static mut STK_ON: i32 = 0; // the handler is installed
@platform(macos | ios | linux | android)
static mut STK_ALT: usize = 0; // bytes of each signal stack
// The actions installed before this runtime's, which `sigaction` fills in at startup.
@platform(macos | ios | linux | android)
static mut STK_PREV_SEGV: sigaction = unset_action();
@platform(macos | ios | linux | android)
static mut STK_PREV_BUS: sigaction = unset_action();
@platform(macos | ios | linux | android)
static mut ILL_PREV: sigaction = unset_action();

// An action whose handler is `sig_unset`, every other member zero.
@platform(macos | ios | linux | android)
const fn unset_action() sigaction {
    let mut a = unsafe zeroed::<sigaction>();
    a.handler = sig_unset;
    return a;
}

// The handler a previous action holds until `sigaction` records the real one.
@platform(macos | ios | linux | android)
const fn sig_unset(_sig: i32) {}
@platform(macos | ios | linux | android)
@thread_local
static mut STK_MINE: *mut void = null; // this thread's signal stack
@platform(macos | ios | linux | android)
static mut STK_CACHED: [usize; 64] = [0usize; 64];

// Record the usable task stack size the overflow report quotes.
@platform(!wasm)
@export("__sc_stack_task_size")
fn stack_task_size(bytes: usize) {
    unsafe atomic_store_usize(&mut STK_TASK, bytes, RELAXED);
}

// Append the NUL-terminated `s` to the 256-byte report `b` at `n`.
@platform(!wasm)
const fn stk_put(b: &mut [u8; 256], n: usize, s: *const char) usize {
    let mut k = n;
    let mut i: usize = 0;
    while (unsafe s[i]) as u8 != 0 && k < 255 {
        b[k] = (unsafe s[i]) as u8;
        k += 1;
        i += 1;
    }
    return k;
}

// Append `v` in decimal to the report `b` at `n`.
@platform(!wasm)
const fn stk_num(b: &mut [u8; 256], n: usize, v: u64) usize {
    let mut d = [0u8; 24];
    let w = dec_text(&mut d, v);
    let mut k = n;
    for i in 24 - w..24 {
        if k < 255 {
            b[k] = d[i];
            k += 1;
        }
    }
    return k;
}

// The report, into `b` so it reaches stderr in one write: `task` when the running coroutine's stack ran
// out, else the thread's own stack (the main thread's when `main`), of `size` bytes when known.
@platform(!wasm)
fn stk_text(b: &mut [u8; 256], task: bool, main: bool, size: u64) usize {
    let mut n = stk_put(b, 0, "\nsuper-c: ");
    let id = unsafe TASK_ID;
    if id != 0 {
        n = stk_put(b, n, "[task ");
        n = stk_num(b, n, id);
        n = stk_put(b, n, "] ");
    }
    n = stk_put(b, n, "stack overflow");
    let ts = unsafe atomic_load_usize(&mut STK_TASK, RELAXED);
    if task && ts != 0 {
        n = stk_put(b, n, " (");
        n = stk_num(b, n, ts as u64);
        n = stk_put(b, n, " byte task stack exhausted; raise it with runtime::set_stack_size)");
    } else if !task {
        n = stk_put(
            b,
            n,
            if main {
                " in the main thread"
            } else {
                " in a thread"
            },
        );
        if size != 0 {
            n = stk_put(b, n, " (");
            n = stk_num(b, n, size);
            n = stk_put(b, n, " byte stack)");
        }
    }
    return stk_put(b, n, "\n");
}

@platform(macos | ios | linux | android)
fn stk_take() *mut void {
    for i in 0..STK_CACHE {
        let m = unsafe atomic_swap_usize(&mut STK_CACHED[i], 0, ACQUIRE);
        if m != 0 {
            return addr_mut::<void>(m);
        }
    }
    return null;
}

@platform(macos | ios | linux | android)
fn stk_give(m: *mut void) {
    for i in 0..STK_CACHE {
        if unsafe atomic_cas_usize(&mut STK_CACHED[i], 0, m as usize, false, RELEASE, RELAXED) {
            return;
        }
    }
    unsafe munmap(m, STK_ALT);
}

// Darwin's non-portable stack queries, which the build's POSIX level hides: their own prototypes.
@platform(macos | ios)
extern "C" "pthread.h" {
    @layout(sizeof(usize), sizeof(usize))
    type pthread_t;
    fn pthread_self() pthread_t;
    fn pthread_kill(t: pthread_t, sig: i32) i32;
}
@platform(macos | ios)
extern "C" {
    fn pthread_get_stackaddr_np(t: pthread_t) *mut void;
    fn pthread_get_stacksize_np(t: pthread_t) usize;
    fn pthread_from_mach_thread_np(port: u32) pthread_t;
}

@platform(linux | android)
extern "C" "sys/resource.h" {
    struct rlimit {
        pub rlim_cur: u64,
        pub rlim_max: u64,
    }
    fn getrlimit(what: i32, out: *mut rlimit) i32;
    const RLIMIT_STACK: i32 = 3;
}
@platform(linux | android)
extern "C" "sys/auxv.h" {
    fn getauxval(kind: usize) usize;
    const AT_EXECFN: usize = 31;
}

// The calling thread's stack (lo, hi), when it can be known without reading /proc; (0, 0) otherwise.
@platform(macos | ios)
fn stk_bounds(_main: bool) (usize, usize) {
    let t = unsafe pthread_self();
    let hi = (unsafe pthread_get_stackaddr_np(t)) as usize;
    return (hi - unsafe pthread_get_stacksize_np(t), hi);
}
// The main thread's on Linux, from its size limit and its top, where the kernel copies the program's path
// (AT_EXECFN): pthread_getattr_np would read /proc/self/maps.
@platform(linux | android)
fn stk_bounds(main: bool) (usize, usize) {
    if !main {
        return (0, 0);
    }
    let top = unsafe getauxval(AT_EXECFN);
    let mut rl = rlimit { rlim_cur: 0, rlim_max: 0 };
    if top == 0 || unsafe getrlimit(RLIMIT_STACK, &mut rl) != 0 || rl.rlim_cur == ~0u64 {
        return (0, 0);
    }
    let pg = (unsafe c_sysconf(SC_PAGESIZE)) as usize;
    let hi = top + unsafe c_strlen(top as *const char) + pg & ~(pg - 1);
    if rl.rlim_cur as usize >= hi {
        return (0, 0);
    }
    return (hi - rl.rlim_cur as usize, hi);
}

// The stack pointer at the fault, from the signal context; 0 on an instruction set with no table entry (a
// check for a target this runtime does not run on), which reports every fault as one beyond the slack.
@platform(macos | ios)
@arch(x86_64 | aarch64)
const fn stk_sp(uc: *mut void) usize {
    let mc = unsafe *((uc as usize + UC_MCONTEXT_AT) as *const usize);
    return unsafe *((mc + MC_SP_AT) as *const usize);
}
@platform(linux | android)
@arch(x86_64 | aarch64)
fn stk_sp(uc: *mut void) usize {
    return unsafe *((uc as usize + UC_SP_AT) as *const usize);
}
@platform(macos | ios | linux | android)
@arch(wasm32)
fn stk_sp(_uc: *mut void) usize {
    return 0;
}

// The action installed before this runtime's for `sig`: its handler runs, else the default action.
@platform(macos | ios | linux | android)
fn stk_chain(sig: i32, prev: *const sigaction, si: *mut void, uc: *mut void) {
    let bits = HandlerBits { f: unsafe (*prev).handler };
    let info = (unsafe (*prev).sa_flags & SA_SIGINFO) != 0;
    if info && bits.n != 0 {
        bits.info(sig, si, uc);
        return;
    }
    if !info && bits.n > 1 {
        bits.f(sig);
        return;
    }
    let mut d = unsafe zeroed::<sigaction>();
    unsafe sigemptyset(&mut d.sa_mask);
    unsafe c_sigaction(sig, &d, null);
    unsafe raise(sig);
}

@platform(macos | ios | linux | android)
fn stk_fault(sig: i32, si: *mut void, uc: *mut void) {
    let mut cur = unsafe zeroed::<stack_t>();
    let mut r: *const StkRec = null;
    if unsafe sigaltstack(null, &mut cur) == 0 && (cur.ss_flags & SS_ONSTACK) != 0 && cur.ss_size >= sizeof(StkRec) {
        let rec = cur.ss_sp as *const StkRec;
        if unsafe (*rec).magic == STK_MAGIC {
            r = rec;
        }
    }
    let code = unsafe *((si as usize + SI_CODE_AT) as *const i32);
    let fault = if sig == SIGSEGV {
        code == SEGV_MAPERR || code == SEGV_ACCERR
    } else {
        code == BUS_ADRALN || code == BUS_ADRERR || code == BUS_OBJERR
    };
    if r != null && fault {
        let lo = unsafe (*r).lo;
        let hi = unsafe (*r).hi;
        let a = unsafe *((si as usize + SI_ADDR_AT) as *const usize);
        let sp = stk_sp(uc);
        let near = sp != 0 && if a > sp {
            a - sp
        } else {
            sp - a
        } < STK_NEAR;
        let floor = if lo > STK_SLACK {
            lo - STK_SLACK
        } else {
            0
        };
        let own = lo != 0 && sp >= floor && sp < hi;
        let guard = lo != 0 && a >= floor && a < lo + STK_SLACK;
        // On its own stack, the thread overflowed when the fault is at the guard, or near the stack pointer
        // below the top (the Linux main thread grows until another mapping stops it).
        let overflow = if own || sp == 0 {
            guard || own && near && a >= floor && a < hi
        } else {
            near
        };
        if overflow {
            let mut b = [0u8; 256];
            // Off the thread's own stack: a coroutine's.
            let task = !own && sp != 0 && unsafe TASK_ID != 0;
            let n = stk_text(
                &mut b,
                task,
                unsafe (*r).main != 0,
                if own {
                    (hi - lo) as u64
                } else {
                    0
                },
            );
            unsafe c_write(2, &b[0], n);
            unsafe c_exit_fast(134);
        }
    }
    let prev = if sig == SIGSEGV {
        (unsafe &STK_PREV_SEGV) as *const sigaction
    } else {
        (unsafe &STK_PREV_BUS) as *const sigaction
    };
    stk_chain(sig, prev, si, uc);
}

// Arm the calling thread (`stack_arm`); `main` for the main thread at startup.
@platform(macos | ios | linux | android)
fn stk_arm(lo0: usize, hi0: usize, main: bool) *mut void {
    // Reading the thread-local first also has macOS allocate this thread's block here, never in the
    // handler (which reads TASK_ID).
    if unsafe STK_MINE != null || unsafe atomic_load_i32(&mut STK_ON, ACQUIRE) == 0 {
        return null;
    }
    let sz = unsafe STK_ALT;
    let mut m = stk_take();
    if m == null {
        m = unsafe mmap(null, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    }
    if m as isize == -1 {
        return null;
    }
    let mut lo = lo0;
    let mut hi = hi0;
    if lo == 0 {
        let (l, h) = stk_bounds(main);
        lo = l;
        hi = h;
    }
    unsafe *(m as *mut StkRec) = StkRec { magic: STK_MAGIC, lo: lo, hi: hi, main: main as u64 };
    let ss = stack_t { ss_sp: m, ss_size: sz, ss_flags: 0 };
    let mut old = unsafe zeroed::<stack_t>();
    if unsafe sigaltstack(&ss, &mut old) != 0 {
        stk_give(m);
        return null;
    }
    unsafe STK_MINE = m;
    return m;
}

// Arm the calling thread to report a stack overflow, its stack from `lo` up to `hi` when the caller knows
// it (0, 0 otherwise). Returns the signal stack to release with `stack_disarm` when the thread ends, or
// null when nothing was armed: no handler, already armed, or no memory.
@platform(macos | ios | linux | android)
@export("__sc_stack_arm")
fn stack_arm(lo: usize, hi: usize) *mut void {
    return stk_arm(lo, hi, false);
}

// Release the signal stack `alt` of `stack_arm` when its thread ends.
@platform(macos | ios | linux | android)
@export("__sc_stack_disarm")
fn stack_disarm(alt: *mut void) {
    let ss = stack_t { ss_sp: null, ss_size: unsafe STK_ALT, ss_flags: SS_DISABLE }; // Darwin checks the size
    unsafe sigaltstack(&ss, null);
    stk_give(alt);
}

// An illegal instruction is a jump through a corrupt code address, or code for a CPU feature this one
// lacks: the report names the address, then the handler installed before, else the default action, ends
// the process (its status still says SIGILL). Async-signal-safe, as the overflow handler.
@platform(macos | ios | linux | android)
fn ill_fault(sig: i32, si: *mut void, uc: *mut void) {
    let mut b = [0u8; 256];
    let mut n = stk_put(&mut b, 0, "\nsuper-c: illegal instruction at 0x");
    let a = unsafe *((si as usize + SI_ADDR_AT) as *const usize);
    let mut s: i32 = 60;
    while s >= 0 {
        b[n] = hex_digit((a >> s as usize & 15) as u8);
        n += 1;
        s -= 4;
    }
    b[n] = b'\n';
    unsafe c_write(2, &b[0], n + 1);
    stk_chain(sig, unsafe &ILL_PREV, si, uc);
}

// Install the SIGILL report and the overflow handler, and arm the main thread.
@platform(macos | ios | linux | android)
fn stk_boot() {
    let ill = HandlerBits { info: ill_fault };
    let mut sa = unsafe zeroed::<sigaction>();
    sa.handler = ill.f;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    unsafe sigemptyset(&mut sa.sa_mask);
    unsafe c_sigaction(SIGILL, &sa, &mut ILL_PREV);
    let pg = (unsafe c_sysconf(SC_PAGESIZE)) as usize;
    unsafe STK_ALT = STK_ALT_MIN + pg - 1 & ~(pg - 1);
    let h = HandlerBits { info: stk_fault };
    sa.handler = h.f;
    if unsafe c_sigaction(SIGSEGV, &sa, &mut STK_PREV_SEGV) != 0 {
        return;
    }
    if PLATFORM == Platform::MacOS || PLATFORM == Platform::IOS {
        // Darwin reports a guard-page hit as SIGBUS.
        unsafe c_sigaction(SIGBUS, &sa, &mut STK_PREV_BUS);
    }
    unsafe atomic_store_i32(&mut STK_ON, 1, RELEASE);
    stk_arm(0, 0, true);
}

// ---- Windows stack-overflow report ----------------------------------------------------------------
// Windows raises EXCEPTION_STACK_OVERFLOW for an exhausted stack only: a vectored handler reports it, and
// every armed thread keeps a stack guarantee for the report to run in.

@platform(windows)
extern "C" "windows.h" {
    @import("EXCEPTION_RECORD")
    struct EXCEPTION_RECORD {
        @import("ExceptionCode")
        pub code: u32,
        @import("ExceptionFlags")
        pub flags: u32,
        @import("ExceptionRecord")
        pub chained: *mut EXCEPTION_RECORD,
        @import("ExceptionAddress")
        pub address: *mut void,
        @import("NumberParameters")
        pub nparams: u32,
        @import("ExceptionInformation")
        pub info: [usize; 15],
    }
    @import("EXCEPTION_POINTERS")
    struct EXCEPTION_POINTERS {
        @import("ExceptionRecord")
        pub record: *mut EXCEPTION_RECORD,
        @import("ContextRecord")
        pub context: *mut void,
    }
    @layout(8, 8)
    type PVECTORED_EXCEPTION_HANDLER;
    fn AddVectoredExceptionHandler(first: u32, handler: PVECTORED_EXCEPTION_HANDLER) *mut void;
    // `PULONG` and `LPDWORD` point to an `unsigned long`, which no Super-C type spells: the 4-byte object
    // passes as `void *`.
    fn SetThreadStackGuarantee(bytes: *mut void) i32;
    fn GetCurrentThreadId() u32;
    fn GetCurrentThreadStackLimits(lo: *mut usize, hi: *mut usize);
    fn GetStdHandle(which: u32) *mut void;
    fn WriteFile(h: *mut void, p: *const void, n: u32, done: *mut void, ov: *mut void) i32;
    fn GetCurrentProcess() *mut void;
    fn TerminateProcess(p: *mut void, code: u32) i32;
    fn GetModuleHandleA(name: *const char) *mut void;
    const STD_ERROR_HANDLE: u32 = 0xFFFFFFF4;
    const EXCEPTION_STACK_OVERFLOW: u32 = 0xC00000FD;
}

// A vectored exception handler as AddVectoredExceptionHandler takes it: its C result type is `LONG`, a C
// `long`, which is `i32`'s ABI type on Windows.
@platform(windows)
union VehBits {
    pub f: fn(*mut EXCEPTION_POINTERS) i32,
    pub h: PVECTORED_EXCEPTION_HANDLER,
}

@platform(windows)
static mut STK_MAIN_ID: u32 = 0;

// The report, then the end of the process: not ExitProcess, whose DLL detach and CRT teardown would run
// on the exhausted stack.
@platform(windows)
@noreturn
fn stk_report(task: bool) {
    let mut b = [0u8; 256];
    let mut lo: usize = 0;
    let mut hi: usize = 0;
    if !task {
        unsafe GetCurrentThreadStackLimits(&mut lo, &mut hi);
    }
    let n = stk_text(&mut b, task, unsafe GetCurrentThreadId() == unsafe STK_MAIN_ID, (hi - lo) as u64);
    let mut w: u32 = 0;
    unsafe WriteFile(GetStdHandle(STD_ERROR_HANDLE), &b[0], n as u32, &mut w, null);
    unsafe TerminateProcess(GetCurrentProcess(), 134);
    unsafe c_abort();
}

// Report an exhausted coroutine stack (std's runtime grows and guards those itself), then end the process.
@platform(windows)
@export("__sc_stack_overflow")
@noreturn
fn stack_overflow() {
    stk_report(true);
}

@platform(windows)
fn stk_veh(ep: *mut EXCEPTION_POINTERS) i32 {
    if unsafe (*(*ep).record).code == EXCEPTION_STACK_OVERFLOW {
        stk_report(false);
    }
    return 0; // EXCEPTION_CONTINUE_SEARCH
}

// Arm the calling thread to report a stack overflow: the stack the report runs in once the guard is gone
// (the exception record alone, with its AVX-512 register state, fills the page the system leaves).
@platform(windows)
@export("__sc_stack_arm")
fn stack_arm(_lo: usize, _hi: usize) *mut void {
    let mut g: u32 = 16384;
    unsafe SetThreadStackGuarantee(&mut g);
    return null;
}

// Release what `stack_arm` armed: nothing on Windows.
@platform(windows)
@export("__sc_stack_disarm")
fn stack_disarm(_alt: *mut void) {}

@platform(windows)
extern "C" "io.h" {
    fn _setmode(fd: i32, mode: i32) i32;
}
// The C name, read where it is used: a constant with a value would leave its check to the registry unit,
// which would then include <windows.h> and compile alone.
@platform(windows)
extern "C" "fcntl.h" {
    @import("_O_BINARY")
    const O_BINARY: i32;
}

// Windows opens the standard streams in text mode, which writes "\n" as "\r\n" and folds "\r\n" to "\n" on
// read: every program switches them to binary before main, so they carry the same bytes on every host.
// Then the overflow report is armed.
@platform(windows)
fn stk_boot() {
    for fd in 0..3 {
        unsafe _setmode(fd, O_BINARY);
    }
    unsafe STK_MAIN_ID = unsafe GetCurrentThreadId();
    let v = VehBits { f: stk_veh };
    unsafe AddVectoredExceptionHandler(0, v.h);
    stack_arm(0, 0);
}

// ---- allocation tracker -----------------------------------------------------------------------------
// Gated at run time by SC_LEAK_CHECK: when unset every entry is a branch over the C call. When set, every
// live block is recorded with the address of the call that allocated it, survivors are reported to stderr
// at normal exit grouped by that site (`f`/`F` prefix: the exit status is 23 when anything leaked), and a
// second free or a realloc of a freed block is reported. The registry is sharded by address; each shard is
// an open-addressing table under a spinlock, plus a short history of freed blocks that it keeps allocated,
// so no allocator can hand out a held address and a later free of one is always a real double free.

// One recorded block.
struct LkEnt {
    pub ptr: *mut void,
    pub site: *mut void,
    pub size: usize,
    pub epoch: u32, // `LK_EPOCH` when the block was recorded
    pub aligned: u32, // 1: from sc_lk_aligned_alloc, released by `lk_release_block`
}

const LK_EPOCHS: usize = 8;
const LK_SHARDS: usize = 64;
const LK_SHARD_BITS: usize = 6;
const LK_FREED_HISTORY: usize = 32;
static_assert(LK_SHARDS == 1 << LK_SHARD_BITS, "the shard bits match the power-of-two shard count");

const LK_NONE: LkEnt = LkEnt { ptr: null, site: null, size: 0, epoch: 0, aligned: 0 };

struct LkShard {
    pub tab: *mut LkEnt,
    pub cap: usize, // a power of two
    pub live: usize,
    pub bytes: usize,
    pub dbl: usize,
    pub alloc_n: usize, // recorded allocation calls, cumulative
    pub alloc_bytes: usize, // bytes those calls requested, cumulative
    pub freed: [LkEnt; 32],
    pub freed_next: usize,
    pub freed_count: usize,
    pub lock: i32,
}

// The address of the 64 shards, made by the first switch-on (`lk_made`): zeroed pages from the system, so
// that no static holds them (a static is evaluated at compile time, within the program's budget).
static mut LK_TABLE: usize = 0;

// The `*mut` pointer an address kept in an atomic word came from (`std::mem::ptr::from_addr_mut`, which
// this module cannot import).
union AddrPtr<T> {
    a: usize,
    p: *mut T,
}

const fn addr_mut<T>(a: usize) *mut T {
    let u = AddrPtr::<T> { a: a };
    return u.p;
}
// Lower two bits: tracker mode (0 unprobed, 1 off, 2 report, 3 fatal); bit 2 (`LK_HELD_BIT`): cache held
// while allocation accounting counts every request (`sc_lk_cache_hold`). `LK_STATE == 1` is the single
// check for the unmonitored fast path: probed, tracking off, and cache active.
const LK_MODE_MASK: i32 = 3;
const LK_HELD_BIT: i32 = 4;
static mut LK_STATE: i32 = 0;
static mut LK_EPOCH: u32 = 0; // the tag of every allocation recorded from now on (`sc_lk_epoch_set`)
// Per-thread site-suppression depth for coroutine and fiber stacks.
@thread_local
static mut LK_BT_OFF: i32 = 0;

// Release block `e` with the call matching its allocation.
fn lk_release_block(e: &LkEnt) {
    if slab_is_ours(e.ptr) {
        slab_free(e.ptr);
        return;
    }
    if large_free_if_ours(e.ptr) {
        return;
    }
    lk_release_c_block(e);
}

@platform(!windows)
fn lk_release_c_block(e: &LkEnt) {
    unsafe c_free(e.ptr);
}
@platform(windows)
fn lk_release_c_block(e: &LkEnt) {
    if e.aligned != 0 {
        unsafe _aligned_free(e.ptr);
    } else {
        unsafe c_free(e.ptr);
    }
}

@platform(windows)
extern "C" "malloc.h" {
    fn _aligned_malloc(n: usize, align: usize) *mut void;
    fn _aligned_free(p: *mut void);
}

// The tracker's own tables take zeroed pages from the system, never the malloc family: a program that
// interposes the family to count its calls (std::testing::bench_sys) counts the program's allocations
// alone. wasm has no such program and keeps calloc.
@platform(macos | ios | linux | android)
fn lk_table_new(n: usize) *mut void {
    let p = unsafe mmap(null, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    return if p as isize == -1 {
        null
    } else {
        p
    };
}
@platform(windows)
fn lk_table_new(n: usize) *mut void {
    return unsafe VirtualAlloc(null, n, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
}
@platform(wasm)
fn lk_table_new(n: usize) *mut void {
    return unsafe c_calloc(1, n);
}
@platform(macos | ios | linux | android)
fn lk_table_free(p: *mut void, n: usize) {
    if p != null {
        unsafe munmap(p, n);
    }
}
@platform(windows)
fn lk_table_free(p: *mut void, _n: usize) {
    if p != null {
        let _ = unsafe VirtualFree(p, 0, MEM_RELEASE);
    }
}
@platform(wasm)
fn lk_table_free(p: *mut void, _n: usize) {
    unsafe c_free(p);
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

@platform(macos | ios)
const MADV_FREE_REUSABLE: i32 = 7;
@platform(macos | ios)
const MADV_FREE_REUSE: i32 = 8;
@platform(linux | android)
const MADV_DONTNEED: i32 = 4;
@platform(linux | android)
const MADV_HUGEPAGE: i32 = 14;
@platform(linux | android)
const THP_SIZE: usize = 2097152;
@platform(linux | android)
const THP_MASK: usize = THP_SIZE - 1;
@platform(linux | android)
static mut THP_STATE: i32 = 0; // 0 = unknown, 1 = enabled, -1 = disabled (`SC_NO_THP=1`)

@platform(linux | android)
fn thp_enabled() bool {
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

// Declared by the headers only above the build's strict POSIX level, so madvise carries its own prototype.
@platform(macos | ios | linux | android)
extern "C" {
    fn madvise(addr: *mut void, len: usize, advice: i32) i32;
}

@always_inline
fn lk_raw() i32 {
    return unsafe atomic_load_i32(&mut LK_STATE, RELAXED);
}

@always_inline
fn lk_get() i32 {
    return lk_raw() & LK_MODE_MASK;
}

@always_inline
fn lk_fast() bool {
    return lk_raw() == 1;
}

@always_inline
fn lk_held() bool {
    return (lk_raw() & LK_HELD_BIT) != 0;
}

fn lk_set(st: i32) {
    let mut cur = lk_raw();
    for _ in 0..1024usize {
        let next = cur & LK_HELD_BIT | st & LK_MODE_MASK;
        if cur == next || unsafe atomic_cas_i32(&mut LK_STATE, cur, next, false, RELAXED, RELAXED) {
            return;
        }
        cur = lk_raw();
    }
}

// xorshift of the address: shifts drop the bits they push out, so no step overflows.
const fn lk_hash(p: *const void) usize {
    let mut x = p as usize >> 4;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

// The shard table, made once: false when there is no memory for it.
fn lk_made() bool {
    if unsafe atomic_load_usize(&mut LK_TABLE, ACQUIRE) != 0 {
        return true;
    }
    let t = lk_table_new(LK_SHARDS * sizeof(LkShard));
    if t == null {
        return false;
    }
    if !unsafe atomic_cas_usize(&mut LK_TABLE, 0, t as usize, false, RELEASE, RELAXED) {
        lk_table_free(t, LK_SHARDS * sizeof(LkShard)); // another thread made it
    }
    return true;
}

// The shards there are to read: none before the table is made.
fn lk_made_shards() usize {
    if unsafe atomic_load_usize(&mut LK_TABLE, ACQUIRE) == 0 {
        return 0;
    }
    return LK_SHARDS;
}

// Shard `h` of the table, which `lk_on` found made.
fn lk_shard(h: usize) *mut LkShard {
    return unsafe (addr_mut::<LkShard>(atomic_load_usize(&mut LK_TABLE, ACQUIRE)) + h);
}

fn lk_shard_for(p: *const void) *mut LkShard {
    return lk_shard(lk_hash(p) & LK_SHARDS - 1);
}

fn lk_acquire(s: *mut LkShard) {
    while unsafe atomic_swap_i32(&mut (*s).lock, 1, ACQUIRE) != 0 {}
}

fn lk_release(s: *mut LkShard) {
    unsafe atomic_store_i32(&mut (*s).lock, 0, RELEASE);
}

// Drop a shard's table, counters and freed history, releasing the blocks the history holds (the lock word
// is left to the caller).
fn lk_shard_clear(s: *mut LkShard) {
    unsafe {
        for i in 0..(*s).freed_count {
            lk_release_block(&(*s).freed[i]);
        }
        lk_table_free((*s).tab, (*s).cap * sizeof(LkEnt));
        (*s).tab = null;
        (*s).cap = 0;
        (*s).live = 0;
        (*s).bytes = 0;
        (*s).dbl = 0;
        (*s).alloc_n = 0;
        (*s).alloc_bytes = 0;
        (*s).freed_next = 0;
        (*s).freed_count = 0;
    }
}

const fn lk_slot(p: *const void, cap: usize) usize {
    return lk_hash(p) >> LK_SHARD_BITS & cap - 1;
}

// The live entry of `p` in shard `s`, or null.
const fn lk_find(s: *mut LkShard, p: *const void) *mut LkEnt {
    let cap = unsafe (*s).cap;
    if cap == 0 {
        return null;
    }
    let tab = unsafe (*s).tab;
    let mut i = lk_slot(p, cap);
    for _ in 0..cap {
        let e = unsafe (tab + i);
        if unsafe (*e).ptr == null {
            return null;
        }
        if (unsafe (*e).ptr) as *const void == p {
            return e;
        }
        i = i + 1 & cap - 1;
    }
    return null;
}

fn lk_put(tab: *mut LkEnt, cap: usize, e: LkEnt) {
    let mut i = lk_slot(e.ptr, cap);
    for _ in 0..cap {
        if unsafe (*(tab + i)).ptr == null {
            unsafe *(tab + i) = e;
            return;
        }
        i = i + 1 & cap - 1;
    }
    unsafe c_abort();
}

fn lk_grow(s: *mut LkShard) bool {
    let cap = unsafe (*s).cap;
    // A power of two: lk_slot and the probes mask with cap - 1. 128 entries fill one 4 KiB page on a
    // 64-bit host.
    let ncap = if cap != 0 {
        cap * 2
    } else {
        128usize
    };
    if ncap > ~0usize / sizeof(LkEnt) {
        return false;
    }
    let nt = lk_table_new(ncap * sizeof(LkEnt)) as *mut LkEnt;
    if nt == null {
        return false;
    }
    let tab = unsafe (*s).tab;
    for i in 0..cap {
        let e = unsafe *(tab + i);
        if e.ptr != null {
            lk_put(nt, ncap, e);
        }
    }
    lk_table_free(tab, cap * sizeof(LkEnt));
    unsafe (*s).tab = nt;
    unsafe (*s).cap = ncap;
    return true;
}

// Remove `entry` from its table, moving later entries of the probe run back into the hole.
const fn lk_erase(s: *mut LkShard, entry: *mut LkEnt) {
    let tab = unsafe (*s).tab;
    let cap = unsafe (*s).cap;
    let mut hole = (entry as usize - tab as usize) / sizeof(LkEnt);
    let mut i = hole + 1 & cap - 1;
    for _ in 0..cap {
        let e = unsafe *(tab + i);
        if e.ptr == null {
            break;
        }
        let home = lk_slot(e.ptr, cap);
        if (i + cap - home & cap - 1) >= (i + cap - hole & cap - 1) {
            unsafe *(tab + hole) = e;
            hole = i;
        }
        i = i + 1 & cap - 1;
    }
    unsafe *(tab + hole) = LK_NONE;
}

// Keep freed block `entry` (freed at `site`) in the history, releasing the oldest one when it is full.
fn lk_remember_free(s: *mut LkShard, entry: LkEnt, site: *mut void) {
    unsafe {
        if (*s).freed_count == LK_FREED_HISTORY {
            // The oldest freed block leaves the history: no double free of it is reported from here on, so
            // the allocator may hand it out again.
            let old = (*s).freed[(*s).freed_next];
            lk_release_block(&old);
        }
        let mut freed = entry;
        freed.site = if LK_BT_OFF == 0 {
            site
        } else {
            null
        };
        (*s).freed[(*s).freed_next] = freed;
        (*s).freed_next = ((*s).freed_next + 1) % LK_FREED_HISTORY;
        if (*s).freed_count < LK_FREED_HISTORY {
            (*s).freed_count += 1;
        }
    }
}

// The freed-history entry of `p` in shard `s`, newest first, or null.
const fn lk_find_freed(s: *mut LkShard, p: *const void) *mut LkEnt {
    let mut i = unsafe (*s).freed_next;
    for _ in 0..unsafe (*s).freed_count {
        i = (i + LK_FREED_HISTORY - 1) % LK_FREED_HISTORY;
        if (unsafe (*s).freed[i].ptr) as *const void == p {
            return unsafe &mut (*s).freed[i];
        }
    }
    return null;
}

// Suspend allocation-site capture on this thread: a coroutine runtime brackets task execution with this
// and `lk_bt_resume`, because a coroutine stack has no standard frame base. Detection stays active.
@export("sc_lk_bt_pause")
fn lk_bt_pause() {
    unsafe LK_BT_OFF += 1;
}

// Resume what `lk_bt_pause` suspended.
@export("sc_lk_bt_resume")
fn lk_bt_resume() {
    unsafe LK_BT_OFF -= 1;
}

fn lk_capture(p: *mut void, n: usize, site: *mut void) LkEnt {
    return LkEnt {
        ptr: p,
        site: if unsafe LK_BT_OFF == 0 {
            site
        } else {
            null
        },
        size: n,
        epoch: unsafe atomic_load_u32(&mut LK_EPOCH, RELAXED),
        aligned: 0,
    };
}

@platform(macos | ios | linux)
extern "C" "execinfo.h" {
    fn backtrace(buf: *mut *mut void, n: i32) i32;
    fn backtrace_symbols(buf: *const *mut void, n: i32) *mut *mut char;
    fn backtrace_symbols_fd(buf: *const *mut void, n: i32, fd: i32);
}

// The allocation site `site` on stderr: its symbol where the platform names one, else its address.
@platform(macos | ios | linux)
fn lk_site_print(site: *mut void) {
    if site == null {
        return;
    }
    let syms = unsafe backtrace_symbols(&site, 1);
    if syms != null {
        put("    ");
        put(unsafe *syms);
        put("\n");
        unsafe c_free(syms);
        return;
    }
    put("    ");
    put_hex(site as u64);
    put("\n");
}
// No runtime DWARF symbolizer: an ASLR-stable offset from the image base, which `addr2line` resolves.
@platform(windows)
fn lk_site_print(site: *mut void) {
    if site == null {
        return;
    }
    let base = (unsafe GetModuleHandleA(null)) as usize;
    put("    leak-site +");
    put_hex((site as usize - base) as u64);
    put("\n");
}
// bionic declares <execinfo.h> only from API 33, and wasm has no frame walk: the address alone.
@platform(android | wasm)
fn lk_site_print(site: *mut void) {
    if site == null {
        return;
    }
    put("    ");
    put_hex(site as u64);
    put("\n");
}

// End the process at a double free in a fatal run.
fn lk_fatal_stop() {
    if lk_get() == 3 {
        die();
    }
}

// Report the double free of `p`; `snap` holds the entry recorded when the block was first freed.
fn lk_double(p: *const void, snap: LkEnt, site: *mut void) {
    put("== super-c double free: ");
    put_hex(p as u64);
    put(" (");
    put_dec(snap.size as u64);
    put(" byte(s)) ==\npreviously freed at:\n");
    lk_site_print(snap.site);
    put("freed again at:\n");
    lk_site_print(site);
    lk_fatal_stop();
}

// The report's order: by site, then by size.
const fn lk_group_cmp(va: *const void, vb: *const void) i32 {
    let a = unsafe *(va as *const LkEnt);
    let b = unsafe *(vb as *const LkEnt);
    if a.site != b.site {
        return if a.site as usize < b.site as usize {
            -1
        } else {
            1
        };
    }
    if a.size != b.size {
        return if a.size < b.size {
            -1
        } else {
            1
        };
    }
    return 0;
}

// The exit report: the survivors grouped by site (the first 64 sites), the double-free count, and in a
// fatal run exit status 23 when either is not zero. Tracking stops for good.
fn lk_report() {
    for h in 0..LK_SHARDS {
        lk_acquire(lk_shard(h));
    }
    let enabled = lk_get() >= 2;
    let mut n: usize = 0;
    let mut bytes: usize = 0;
    let mut dbl: usize = 0;
    if enabled {
        for h in 0..LK_SHARDS {
            let s = lk_shard(h);
            n += unsafe (*s).live;
            bytes += unsafe (*s).bytes;
            dbl += unsafe (*s).dbl;
        }
    }
    let mut v: *mut LkEnt = null;
    let mut vbytes: usize = 0; // the size of `v`'s table: `n` becomes the entries copied
    if n != 0 && n <= ~0usize / sizeof(LkEnt) {
        vbytes = n * sizeof(LkEnt);
        v = lk_table_new(vbytes) as *mut LkEnt;
    }
    if v != null {
        let mut k: usize = 0;
        for h in 0..LK_SHARDS {
            let s = lk_shard(h);
            for i in 0..unsafe (*s).cap {
                let e = unsafe *((*s).tab + i);
                if k < n && e.ptr != null {
                    unsafe *(v + k) = e;
                    k += 1;
                }
            }
        }
        n = k;
    } else {
        n = 0;
    }
    let fatal = enabled && lk_get() == 3;
    lk_set(1); // the report's own prints may allocate: stop tracking
    for h in 0..LK_SHARDS {
        let s = lk_shard(h);
        lk_shard_clear(s);
        lk_release(s);
    }
    if n != 0 {
        unsafe c_qsort(v, n, sizeof(LkEnt), lk_group_cmp);
        put("== super-c leaks: ");
        put_dec(n as u64);
        put(" allocation(s), ");
        put_dec(bytes as u64);
        put(" byte(s) ==\n");
        let mut shown: usize = 0;
        let mut i: usize = 0;
        while i < n {
            let mut j = i;
            let mut gbytes: usize = 0;
            while j < n && lk_group_cmp(unsafe (v + i), unsafe (v + j)) == 0 {
                gbytes += unsafe (*(v + j)).size;
                j += 1;
            }
            if shown < 64 {
                put("leak: ");
                put_dec((j - i) as u64);
                put(" allocation(s), ");
                put_dec(gbytes as u64);
                put(" byte(s)\n");
                lk_site_print(unsafe (*(v + i)).site);
            }
            shown += 1;
            i = j;
        }
        if shown > 64 {
            put("... (");
            put_dec((shown - 64) as u64);
            put(" more leak site(s))\n");
        }
    }
    lk_table_free(v, vbytes);
    if dbl != 0 {
        put("== super-c double frees: ");
        put_dec(dbl as u64);
        put(" ==\n");
    }
    if fatal && (n != 0 || dbl != 0) {
        unsafe c_fflush(null); // _Exit does not flush
        unsafe c_exit_now(23);
    }
}

// First-time probe of SC_LEAK_CHECK; kept out of line from `lk_on`.
@noinline
fn lk_init() i32 {
    let e = unsafe c_getenv("SC_LEAK_CHECK");
    let mut st: i32 = 1;
    if e != null && (unsafe e[0]) as u8 != 0 && (unsafe e[0]) as u8 != b'0' {
        st = if (unsafe e[0]) as u8 == b'f' || (unsafe e[0]) as u8 == b'F' {
            3
        } else {
            2
        };
    }
    if st >= 2 && !lk_made() {
        st = 1; // no memory for the table: no tracking
    }
    // One probe wins the move out of the unprobed state, so the exit report is registered once.
    let mut cur = lk_raw();
    for _ in 0..1024usize {
        if (cur & LK_MODE_MASK) != 0 {
            return cur & LK_MODE_MASK;
        }
        let next = cur & LK_HELD_BIT | st;
        if unsafe atomic_cas_i32(&mut LK_STATE, cur, next, false, RELAXED, RELAXED) {
            if st >= 2 {
                unsafe c_atexit(lk_report);
            }
            return st;
        }
        cur = lk_raw();
    }
    return lk_get();
}

// Whether tracking is on, probing SC_LEAK_CHECK the first time.
@always_inline
fn lk_on() bool {
    let mut cur = lk_get();
    if cur == 0 {
        cur = lk_init();
    }
    // The state is relaxed: the table's own load makes its pages visible to this thread.
    return cur >= 2 && unsafe atomic_load_usize(&mut LK_TABLE, ACQUIRE) != 0;
}

// Forget every record in a forked child, whose parent's other threads may have held a shard lock.
@export("sc_lk_fork_child_reset")
fn lk_fork_child_reset() {
    slab_fork_child_reset();
    if !lk_on() {
        return;
    }
    for h in 0..LK_SHARDS {
        let s = lk_shard(h);
        unsafe (*s).lock = 0;
        lk_shard_clear(s);
    }
}

// Report the survivors now instead of at exit, and stop tracking.
@export("sc_lk_report_now")
fn lk_report_now() {
    if lk_on() {
        lk_report();
    }
}

// Track from here on without an exit report (SC_LEAK_CHECK, when set, keeps its own state). Returns 1: the
// tracker counts.
@export("sc_lk_stats_enable")
fn lk_stats_enable() i32 {
    lk_on();
    if lk_made() {
        let mut cur = lk_raw();
        for _ in 0..1024usize {
            if (cur & LK_MODE_MASK) != 1 {
                break;
            }
            let next = cur & LK_HELD_BIT | 2;
            if unsafe atomic_cas_i32(&mut LK_STATE, cur, next, false, RELAXED, RELAXED) {
                break;
            }
            cur = lk_raw();
        }
    }
    return 1;
}

// Tag every allocation recorded from now on with epoch `e`.
@export("sc_lk_epoch_set")
fn lk_epoch_set(e: u32) {
    unsafe atomic_store_u32(&mut LK_EPOCH, e, RELAXED);
}

// `out[0]` the allocation calls, `out[1]` the bytes they requested: the cumulative counters alone.
@export("sc_lk_counts")
unsafe fn lk_counts(out: *mut u64) {
    let mut n: u64 = 0;
    let mut bytes: u64 = 0;
    for h in 0..lk_made_shards() {
        let s = lk_shard(h);
        lk_acquire(s);
        n += (*s).alloc_n as u64;
        bytes += (*s).alloc_bytes as u64;
        lk_release(s);
    }
    out[0] = n;
    out[1] = bytes;
}

// The words of `lk_stats`: two counters, then a live count and live bytes per epoch.
const LK_STATS_WORDS: usize = 2 + 2 * LK_EPOCHS;

// `out[0]` the allocation calls, `out[1]` the bytes requested, `out[2 + 2e]` and `out[3 + 2e]` the live
// count and bytes of epoch `e` (epochs past the last slot fold into it), `LK_STATS_WORDS` words. All zero
// while tracking is off.
@export("sc_lk_stats")
unsafe fn lk_stats(out: *mut u64) {
    let mut w = [0u64; 18];
    static_assert(LK_STATS_WORDS == 18, "the record's words");
    for h in 0..lk_made_shards() {
        let s = lk_shard(h);
        lk_acquire(s);
        w[0] += (*s).alloc_n as u64;
        w[1] += (*s).alloc_bytes as u64;
        let tab = (*s).tab;
        for i in 0..(*s).cap {
            let e = *(tab + i);
            if e.ptr != null {
                let k = if e.epoch as usize < LK_EPOCHS {
                    e.epoch as usize
                } else {
                    LK_EPOCHS - 1
                };
                w[2 + 2 * k] += 1;
                w[3 + 2 * k] += e.size as u64;
            }
        }
        lk_release(s);
    }
    for i in 0..LK_STATS_WORDS {
        out[i] = w[i];
    }
}

// Insert `e` under the held lock. A live entry for the same address means the block was freed behind the
// tracker's back and then reused. False when bookkeeping memory ran out.
fn lk_insert(s: *mut LkShard, e: LkEnt) bool {
    unsafe {
        (*s).alloc_n += 1;
        (*s).alloc_bytes += e.size;
        let old = lk_find(s, e.ptr);
        if old != null {
            (*s).bytes -= (*old).size;
            *old = e;
            (*s).bytes += e.size;
            return true;
        }
        if ((*s).live + 1) * 10 >= (*s).cap * 7 && !lk_grow(s) {
            return false;
        }
        lk_put((*s).tab, (*s).cap, e);
        (*s).live += 1;
        (*s).bytes += e.size;
    }
    return true;
}

// Record new block `p` of `n` bytes allocated at `site`.
@noinline
fn lk_track(p: *mut void, n: usize, site: *mut void, aligned: u32) {
    if p == null || !lk_on() {
        return;
    }
    let mut e = lk_capture(p, n, site);
    e.aligned = aligned;
    let s = lk_shard_for(p);
    lk_acquire(s);
    if lk_get() >= 2 && !lk_insert(s, e) {
        lk_set(1);
    }
    lk_release(s);
}

// The code address an allocation entry returns to: its caller's call site. Each entry is `@noinline`, so
// the address is in its caller in every profile.
@intrinsic("frame.return_address")
const fn return_address() *mut void;
@intrinsic("hint.likely")
const fn likely(c: bool) bool;
@intrinsic("hint.unlikely")
const fn unlikely(c: bool) bool;

@noinline
@cold
unsafe fn lk_malloc_slow(n: usize, site: *mut void) *mut void {
    let track = lk_on();
    let p = if !lk_held() && n <= SLAB_MAX_BLOCK {
        slab_alloc_or_c(n)
    } else if !lk_held() && n <= MED_MAX_BLOCK {
        slab_med_alloc_or_c(n, 16)
    } else if !lk_held() {
        large_alloc(n, 16)
    } else {
        c_malloc(n)
    };
    if track {
        lk_track(p, n, site, 0);
    }
    return p;
}

@export("sc_lk_malloc")
@noinline
unsafe fn lk_malloc(n: usize) *mut void {
    if likely(lk_fast()) {
        if likely(n <= SLAB_DIRECT_MAX) {
            return slab_alloc_direct_fast(n);
        }
        if n <= SLAB_MAX_BLOCK {
            return slab_alloc_large_fast(n);
        }
        if n <= MED_MAX_BLOCK {
            return slab_med_alloc(n, 16);
        }
        return large_alloc(n, 16);
    }
    return lk_malloc_slow(n, return_address());
}

// Fast small-allocation entry for callers with a known direct-table index `idx == (n + 15) >> 4`
// (`1 <= n <= SLAB_DIRECT_MAX`): skips the size-tier branch and bucket index arithmetic on the hot path.
@export("sc_lk_malloc_idx")
@noinline
unsafe fn lk_malloc_idx(n: usize, idx: usize) *mut void {
    if likely(lk_fast()) {
        return slab_alloc_idx_fast(n, idx);
    }
    return lk_malloc_slow(n, return_address());
}

@export("sc_lk_calloc")
@noinline
unsafe fn lk_calloc(count: usize, n: usize) *mut void {
    if likely(lk_fast()) {
        // Strict `<` keeps `count * n <= 65535 * 65535 <= u32::MAX` overflow-free on 32-bit targets.
        if count < MED_MAX_BLOCK && n < MED_MAX_BLOCK {
            let total = count * n;
            if total <= SLAB_MAX_BLOCK {
                let p = slab_alloc_fast(total);
                if p != null && total != 0 {
                    c_memset(p, 0, total);
                }
                return p;
            }
            if total <= MED_MAX_BLOCK {
                let p = slab_med_alloc(total, 16);
                if p != null {
                    c_memset(p, 0, total);
                }
                return p;
            }
            return large_alloc(total, 16);
        }
        if count != 0 && n != 0 && n <= ~0usize / count {
            let total = count * n;
            if total <= MED_MAX_BLOCK {
                let p = slab_med_alloc(total, 16);
                if p != null {
                    c_memset(p, 0, total);
                }
                return p;
            }
            return large_alloc(total, 16);
        }
        return c_calloc(count, n);
    }
    if lk_get() == 1 {
        return c_calloc(count, n);
    }
    let site = return_address();
    let p = if !lk_held() && count != 0 && n != 0 && n <= ~0usize / count && count * n > MED_MAX_BLOCK {
        large_alloc(count * n, 16)
    } else {
        c_calloc(count, n)
    };
    if p != null {
        lk_track(p, count * n, site, 0); // calloc fails on an overflowing product
    }
    return p;
}

@noinline
@cold
unsafe fn lk_aligned_alloc_slow(n: usize, align: usize, site: *mut void) *mut void {
    let track = lk_on();
    let p = if !lk_held() && align <= SLAB_MAX_ALIGN && n <= SLAB_ALIGN_MAX_BLOCK {
        slab_alloc_aligned_or_c(n, align)
    } else if !lk_held() && align <= SLAB_SIZE && n <= MED_MAX_BLOCK {
        slab_med_alloc_or_c(n, align)
    } else if !lk_held() {
        large_alloc(n, align)
    } else {
        aligned_block(n, align)
    };
    if track {
        lk_track(p, n, site, 1);
    }
    return p;
}

// An over-aligned block (std's Global allocator): `align` is a power of two, at least `sizeof(usize)`.
@export("sc_lk_aligned_alloc")
@noinline
unsafe fn lk_aligned_alloc(n: usize, align: usize) *mut void {
    if likely(lk_fast()) {
        if likely(align <= SLAB_MAX_ALIGN && n <= SLAB_ALIGN_MAX_BLOCK) {
            return slab_alloc_aligned_fast(n, align);
        }
        if align <= SLAB_SIZE && n <= MED_MAX_BLOCK {
            return slab_med_alloc(n, align);
        }
        return large_alloc(n, align);
    }
    return lk_aligned_alloc_slow(n, align, return_address());
}

@platform(windows)
fn aligned_block(n: usize, align: usize) *mut void {
    return unsafe _aligned_malloc(n, align);
}
// C11 aligned_alloc takes a size that is a multiple of the alignment.
@platform(!windows)
fn aligned_block(n: usize, align: usize) *mut void {
    if n > ~0usize - align {
        return null;
    }
    return unsafe c_aligned_alloc(align, n + align - 1 & ~(align - 1));
}

// A realloc. The registry key is an ADDRESS, and an address survives the realloc that invalidates the
// pointer holding it: reading `p` again after a realloc is undefined. A tracked block therefore never goes
// through realloc: it is copied into a new block and the freed history keeps the old one allocated, so no
// other thread can receive its address before the bookkeeping is done. Only untracked blocks go through
// realloc.
@noinline
@cold
unsafe fn lk_realloc_slow(p: *mut void, n: usize, site: *mut void) *mut void {
    let track = lk_on();
    let use_slab = !lk_held() && n <= SLAB_MAX_BLOCK;
    let use_med = !lk_held() && n > SLAB_MAX_BLOCK && n <= MED_MAX_BLOCK;
    let use_large = !lk_held() && n > MED_MAX_BLOCK;
    if p == null {
        let q = if use_slab {
            slab_alloc_or_c(n)
        } else if use_med {
            slab_med_alloc_or_c(n, 16)
        } else if use_large {
            large_alloc(n, 16)
        } else {
            c_malloc(n)
        };
        if track {
            lk_track(q, n, site, 0);
        }
        return q;
    }
    let mut held: *mut LkShard = null;
    let mut old: *mut LkEnt = null;
    if p != null && track {
        held = lk_shard_for(p);
        lk_acquire(held);
    }
    if p != null && track && lk_get() >= 2 {
        old = lk_find(held, p);
        let freed = if old == null {
            lk_find_freed(held, p)
        } else {
            null
        };
        if freed != null {
            let snap = *freed;
            (*held).dbl += 1;
            lk_release(held);
            put("== super-c realloc of freed pointer: ");
            put_hex(p as u64);
            put(" ==\npreviously freed at:\n");
            lk_site_print(snap.site);
            put("reallocated again at:\n");
            lk_site_print(site);
            lk_fatal_stop();
            // The history still holds the old block: hand back fresh memory with its contents.
            let fresh = c_malloc(n);
            lk_track(fresh, n, site, 0);
            if fresh != null {
                c_memcpy(
                    fresh,
                    p,
                    if snap.size < n {
                        snap.size
                    } else {
                        n
                    },
                );
            }
            return fresh;
        }
    }
    let q = if old != null {
        // A tracked block moves, and the old one goes to the freed history, which keeps it allocated.
        let fresh = if use_slab {
            slab_alloc_or_c(n)
        } else if use_med {
            slab_med_alloc_or_c(n, 16)
        } else if use_large {
            large_alloc(n, 16)
        } else {
            c_malloc(n)
        };
        let osz = (*old).size;
        if fresh != null {
            c_memcpy(
                fresh,
                p,
                if osz < n {
                    osz
                } else {
                    n
                },
            );
        }
        fresh
    } else if slab_is_ours(p) {
        if lk_held() {
            let osz = slab_block_size_of(p);
            let fresh = c_malloc(n);
            if fresh != null {
                c_memcpy(
                    fresh,
                    p,
                    if osz < n {
                        osz
                    } else {
                        n
                    },
                );
                slab_free(p);
            }
            fresh
        } else {
            slab_realloc(p, n)
        }
    } else {
        let mut lq: *mut void = null;
        if large_realloc_if_ours(p, n, lk_held(), &mut lq) {
            lq
        } else {
            c_realloc(p, n)
        }
    };
    if q != null && track && lk_get() >= 2 {
        let e = lk_capture(q, n, site);
        // Memory the tracker never saw (a foreign allocator) stays untracked.
        if old != null || p == null {
            if old != null {
                let consumed = *old;
                (*held).bytes -= consumed.size;
                (*held).live -= 1;
                lk_erase(held, old);
                lk_remember_free(held, consumed, site);
            }
            let next = lk_shard_for(q);
            if next != held {
                if held != null {
                    lk_release(held);
                }
                lk_acquire(next);
                held = next;
            }
            if lk_get() >= 2 && !lk_insert(held, e) {
                lk_set(1);
            }
        }
    }
    if held != null {
        lk_release(held);
    }
    return q;
}

@export("sc_lk_realloc")
@noinline
unsafe fn lk_realloc(p: *mut void, n: usize) *mut void {
    if likely(lk_fast()) {
        if p == null {
            if n <= SLAB_MAX_BLOCK {
                return slab_alloc_fast(n);
            }
            if n <= MED_MAX_BLOCK {
                return slab_med_alloc(n, 16);
            }
            return large_alloc(n, 16);
        }
        if slab_is_ours_fast(p) {
            return slab_realloc(p, n);
        }
        let mut lq: *mut void = null;
        if large_realloc_if_ours(p, n, false, &mut lq) {
            return lq;
        }
        return c_realloc(p, n);
    }
    return lk_realloc_slow(p, n, return_address());
}

// Unrecord block `p` freed at `site`, reporting a double free. True when the caller must not release the
// block: the freed history holds it, or it was freed before.
@noinline
fn lk_untrack(p: *mut void, site: *mut void) bool {
    if p == null || !lk_on() {
        return false;
    }
    let mut skip = false;
    let mut dbl = false;
    let mut snap = LK_NONE;
    let s = lk_shard_for(p);
    lk_acquire(s);
    if lk_get() >= 2 {
        let e = lk_find(s, p);
        if e != null {
            let freed = unsafe *e;
            unsafe (*s).bytes -= freed.size;
            unsafe (*s).live -= 1;
            lk_erase(s, e);
            lk_remember_free(s, freed, site);
            skip = true; // the history holds the block
        } else {
            let freed = lk_find_freed(s, p);
            if freed != null {
                snap = unsafe *freed;
                dbl = true;
                skip = true; // the block may belong to someone else now: never free it twice
                unsafe (*s).dbl += 1;
            }
        }
    }
    lk_release(s);
    if dbl {
        lk_double(p, snap, site);
    }
    return skip;
}

@export("sc_lk_free")
@noinline
unsafe fn lk_free(p: *mut void) {
    if unlikely(p == null) {
        return;
    }
    if likely(lk_get() == 1) {
        slab_free_fast_or_c(p, false);
        return;
    }
    if !lk_untrack(p, return_address()) {
        slab_free_fast_or_c(p, false);
    }
}

// Release a block of `lk_aligned_alloc`.
@export("sc_lk_aligned_free")
@noinline
unsafe fn lk_aligned_free(p: *mut void) {
    if unlikely(p == null) {
        return;
    }
    if likely(lk_get() == 1) {
        slab_free_fast_or_c(p, true);
        return;
    }
    if lk_untrack(p, return_address()) {
        return;
    }
    slab_free_fast_or_c(p, true);
}

@platform(windows)
fn aligned_release(p: *mut void) {
    unsafe _aligned_free(p);
}
@platform(!windows)
fn aligned_release(p: *mut void) {
    unsafe c_free(p);
}

@noinline
@cold
unsafe fn lk_free_sized_slow(p: *mut void, n: usize, site: *mut void) {
    if lk_on() {
        lk_size_check(p, n, site);
        if lk_untrack(p, site) {
            return;
        }
    }
    if slab_is_ours(p) {
        slab_free(p);
    } else {
        large_free_or_c(p, false);
    }
}

// A block of `n` bytes, as its owner sized it (std's `Global::dealloc`), freed: returned to its native slab
// (or to the OS large-block tier when larger than `MED_MAX_BLOCK`, or to the C allocator when allocated
// while held). Under the tracker it first checks that the owner's size is not larger than recorded for the
// block, and a tracked block enters the freed history before returning to its slab.
@export("sc_lk_free_sized")
@noinline
unsafe fn lk_free_sized(p: *mut void, n: usize) {
    if unlikely(p == null) {
        return;
    }
    if likely(lk_fast()) {
        if likely(n <= SLAB_MAX_BLOCK) {
            slab_free_small_fast(p);
            return;
        }
        if n <= MED_MAX_BLOCK {
            slab_med_free_or_c(p, false);
            return;
        }
        large_free_or_c(p, false);
        return;
    }
    lk_free_sized_slow(p, n, return_address());
}

// Report a free of tracked block `p` whose owner sizes it `n` bytes, more than recorded for it.
@noinline
fn lk_size_check(p: *mut void, n: usize, site: *mut void) {
    let s = lk_shard_for(p);
    lk_acquire(s);
    let mut rec: usize = 0;
    let mut bad = false;
    if lk_get() >= 2 {
        let e = lk_find(s, p);
        if e != null && n > unsafe (*e).size {
            rec = unsafe (*e).size;
            bad = true;
        }
    }
    lk_release(s);
    if bad {
        put("== super-c free of a block sized larger than allocated: ");
        put_hex(p as u64);
        put(" (");
        put_dec(n as u64);
        put(" byte(s), allocated ");
        put_dec(rec as u64);
        put(") ==\nfreed at:\n");
        lk_site_print(site);
        lk_fatal_stop();
    }
}

// ---- native slab allocator ------------------------------------------------------------------------------
// Per-thread 64 KiB slab allocator serving small requests up to `SLAB_MAX_BLOCK` (16384 bytes), medium
// whole-slab requests up to `MED_MAX_BLOCK` (65536 bytes), and alignments up to `SLAB_MAX_ALIGN` (4096 bytes;
// up to 65536 bytes in the medium tier) on macOS, Linux, and Windows (wasm stays on `c_malloc`/`c_free`).
//
// - 40 size classes: step 16 up to 256, then 4 per power of two up to 16384. `n <= 1024` indexes a 65-entry
//   direct table (`ScHeap.direct[(n + 15) >> 4]`) pre-filled with `&EMPTY_SLAB` so the fast path skips both
//   size-class bit scans and null-slab checks.
// - Hot paths take no locks and no atomics: local alloc pops `slab.local_free` or bumps `slab.bump_cur`;
//   local free pushes `slab.local_free` and checks/writes `LK_CACHE_MARK` in word 1 for double-free detection.
// - Cross-thread frees batch up to `REMOTE_BATCH_MAX` (32) blocks per slab in the freeing thread's heap and
//   flush the entire batch with one atomic CAS onto `slab.remote_free` (or `owner.delayed_free` when full).
// - Arenas hold 64 slabs (4 MiB) with a 4-slot MRU arena cache per thread (16 MiB) before `SLAB_RADIX`.
// - Empty slabs stay warm up to `clamp(peak_slabs / 8, 16, 64)` (1–4 MiB) per thread (plus `HEAP_MED_MAX`
//   = 1 MiB medium spans) and `GLOBAL_WARM_MAX` (16 MiB) globally; excess empty slabs and `sc_lk_trim` decommit immediately.
const SLAB_SHIFT: usize = 16;
const SLAB_SIZE: usize = 65536;
const SLAB_MASK: usize = 65535;
const SLAB_HDR_SIZE: usize = 256;
const SLAB_DIRECT_MAX: usize = 1024;
const SLAB_DIRECT_LEN: usize = 65;
const SLAB_MAX_BLOCK: usize = 32640;
const SLAB_ALIGN_MAX_BLOCK: usize = 16384;
const MED_MAX_BLOCK: usize = 65536;
const SLAB_MAX_ALIGN: usize = 4096;
const SLAB_CLASSES: usize = 42;
const LK_CACHE_MARK: usize = 0x5ca1ab1e;
const USIZE_TOP_BIT: usize = sizeof(usize) * 8 - 1;

@platform(macos | ios | linux | android | windows)
const ARENA_SLABS: usize = 64;
@platform(macos | ios | linux | android | windows)
const ARENA_SIZE: usize = 4194304; // 64 * 64 KiB = 4 MiB
@platform(macos | ios | linux | android | windows)
const ARENA_SENTINEL: usize = 0usize.wrapping_sub(ARENA_SIZE);
@platform(macos | ios | linux | android | windows)
const SLAB_FULL_FLAG: u32 = 0x80000000;
@platform(macos | ios | linux | android | windows)
const HEAP_EMPTY_MIN: usize = 16; // 1 MiB minimum warm empty slabs per thread
@platform(macos | ios | linux | android | windows)
const HEAP_EMPTY_MAX: usize = 64; // 4 MiB maximum warm empty slabs per thread
@platform(macos | ios | linux | android | windows)
const HEAP_MED_MAX: usize = 16; // 1 MiB warm medium 64 KiB spans per thread
@platform(macos | ios | linux | android | windows)
const GLOBAL_WARM_MAX: usize = 256; // 16 MiB warm empty slabs process-wide
@platform(macos | ios | linux | android | windows)
const SLAB_TRANSFER_BATCH: usize = 8; // slabs moved per global warm lock acquisition
@platform(macos | ios | linux | android | windows)
const REMOTE_BATCH_MAX: u32 = 32;
@platform(macos | ios | linux | android | windows)
const SLAB_RADIX_TOP: usize = 65536; // 48-bit VA: 16-bit top + 16-bit leaf + 16-bit slab offset
@platform(macos | ios | linux | android | windows)
const SLAB_RADIX_LEAF_BYTES: usize = 8192; // 1024 * 8 bytes = 65536 bits = 4 GiB VA

// Slab list state (owner-thread field `ScSlab.state`).
@platform(macos | ios | linux | android | windows)
const SLAB_ACTIVE: u8 = 0;
@platform(macos | ios | linux | android | windows)
const SLAB_FULL: u8 = 1;
@platform(macos | ios | linux | android | windows)
const SLAB_ABANDONED: u8 = 2;
@platform(macos | ios | linux | android | windows)
const SLAB_EMPTY: u8 = 3;

// Low-2-bit state encoded in `ScSlab.remote_free` (block pointers are >= 16-byte aligned).
@platform(macos | ios | linux | android | windows)
const RS_NORMAL: usize = 0;
@platform(macos | ios | linux | android | windows)
const RS_DELAYED: usize = 1;
@platform(macos | ios | linux | android | windows)
const RS_ABANDONED: usize = 2;
@platform(macos | ios | linux | android | windows)
const RS_MASK: usize = 3;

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

// Hold the native allocator (`on` nonzero) or release it: while held, allocations go to the C allocator so
// allocation accounting (`std::testing::bench_sys`) counts each request.
@export("sc_lk_cache_hold")
fn lk_cache_hold(on: i32) {
    let mut cur = lk_raw();
    for _ in 0..1024usize {
        let next = if on != 0 {
            cur | LK_HELD_BIT
        } else {
            cur & ~LK_HELD_BIT
        };
        if cur == next || unsafe atomic_cas_i32(&mut LK_STATE, cur, next, false, RELAXED, RELAXED) {
            return;
        }
        cur = lk_raw();
    }
}

// Release warm idle slabs back to the OS (`Global::trim`).
@export("sc_lk_trim")
fn lk_trim() {
    slab_trim();
}

// Release physical pages in the unused tail `[keep_bytes .. cap_bytes)` of a large OS allocation
// without freeing its virtual range so reusable worker buffers stop free+regrow churn without
// pinning RSS.
@export("sc_lk_decommit_tail")
fn lk_decommit_tail(p: *mut void, keep_bytes: usize, cap_bytes: usize) {
    large_decommit_tail(p, keep_bytes, cap_bytes);
}

// Size class index `0..SLAB_CLASSES` for `n0 <= SLAB_MAX_BLOCK` (`0` takes class `0`).
const fn slab_class(n0: usize) usize {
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

// Block size in bytes for class `k` (`0..SLAB_CLASSES`).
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

// Power-of-two class index for over-aligned request (`align > 16`, `align <= 4096`, `n <= 16384`).
@platform(macos | ios | linux | android | windows)
const fn slab_class_aligned(n: usize, align: usize) usize {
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

// First block byte offset inside a 64 KiB slab for block size `bs`. Power-of-two classes align naturally.
@platform(macos | ios | linux | android | windows)
const fn slab_block_start(bs: usize) usize {
    if (bs & bs - 1) == 0 && bs > SLAB_HDR_SIZE {
        return bs;
    }
    return SLAB_HDR_SIZE;
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn lk_cache_double_free(p: *mut void, n: usize) {
    put("== super-c double free: ");
    put_hex(p as u64);
    put(" (");
    put_dec(n as u64);
    put(" byte(s)) is already free ==\n");
    die();
}

@platform(macos | ios | linux | android | windows)
struct ScArena {
    pub base: *mut u8,
    pub next: *mut ScArena,
    pub free_mask: u64,
    pub committed_mask: u64,
    pub ever_used_mask: u64,
}

// 256-byte header at offset 0 of every 64 KiB slab. Bytes 0..63 hold owner-only fields (including read-mostly
// `owner_raw`); `remote_free` starts at byte 128 to prevent false sharing on both 128-byte Apple Silicon
// cache lines and 64-byte x86-64 spatial-prefetcher line pairs.
@platform(macos | ios | linux | android | windows)
@ordered
struct ScSlab {
    pub local_free: *mut void,
    pub bump_cur: *mut u8,
    pub bump_end: *mut u8,
    pub owner_raw: usize,
    pub used: u32,
    pub block_size: u16,
    pub capacity: u16,
    pub class_idx: u16,
    pub arena_idx: u8,
    pub state: u8,
    pub pad0: u32,
    pub next: *mut ScSlab,
    pub prev: *mut ScSlab,
    pub pad_cl0: [u64; 8],
    pub remote_free: usize,
    pub arena: *mut ScArena,
    pub pad_cl1: [u64; 14],
}

@platform(macos | ios | linux | android | windows)
static_assert(sizeof(ScSlab) == SLAB_HDR_SIZE, "ScSlab header must occupy exactly 256 bytes");

// Per-thread heap record allocated from permanent metadata pages (never unmapped, recycled across threads)
// so a remote thread pushing to `owner.delayed_free` is always memory-safe.
// `arena_bases[0]` sits at offset 0 and `direct[0..12]` shares the first 128-byte cache line with it;
// `delayed_free` sits at offset 1280 (10 * 128) to isolate remote writes from owner-only hot fields.
@platform(macos | ios | linux | android | windows)
@ordered
struct ScHeap {
    pub arena_bases: [usize; 4],
    pub direct: [*mut ScSlab; 65],
    pub remote_slab: *mut ScSlab,
    pub remote_head: *mut void,
    pub remote_tail: *mut void,
    pub remote_cnt: u32,
    pub pad_rem: u32,
    pub med_head: *mut void,
    pub med_n: usize,
    pub empty_head: *mut ScSlab,
    pub empty_n: usize,
    pub next_retired: *mut ScHeap,
    pub live_slabs: u32,
    pub peak_slabs: u32,
    pub active: [*mut ScSlab; 42],
    pub full: [*mut ScSlab; 42],
    pub pad_line: [u64; 13],
    pub delayed_free: usize,
    pub pad_tail: [u64; 15],
}

@platform(macos | ios | linux | android | windows)
static_assert(sizeof(ScHeap) == 1536, "ScHeap must align delayed_free on a 128-byte boundary");

// Permanent empty slab sentinel stored in `ScHeap.direct[i]` whenever class `k` has no active slab:
// `local_free == null` and `bump_cur == bump_end == null` funnel straight into `slab_alloc_class_slow`
// without a null-slab check on the hot path.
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
static mut SLAB_HEAP: *mut ScHeap = null;
@platform(macos | ios | linux | android | windows)
@thread_local
static mut SLAB_EXITING: bool = false;

// macOS ARM64 fast TLS: `tpidrro_el0 & ~7` points to the pthread TSD array, where slot `LK_KEY` holds this
// thread's `*mut ScHeap`. `slab_tsd_probe` self-verifies the slot offset at first init before publishing a
// nonzero `SLAB_TSD_OFS`; while `SLAB_TSD_OFS == 0`, `slab_heap_get` returns `null` so hot paths stay
// frameless leaf functions and slow paths fall back to `@thread_local SLAB_HEAP`.
@platform(macos)
@arch(aarch64)
static mut SLAB_TSD_OFS: usize = 0;

@platform(macos)
@arch(aarch64)
@always_inline
fn slab_heap_get() *mut ScHeap {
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
fn slab_heap_get() *mut ScHeap {
    return unsafe SLAB_HEAP;
}

@platform(ios | linux | android | windows)
@always_inline
fn slab_heap_get() *mut ScHeap {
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

// Global allocator state. The four spinlocks never nest.
@platform(macos | ios | linux | android | windows)
static mut SLAB_RADIX: usize = 0; // *mut usize (SLAB_RADIX_TOP entries), lazily mapped
@platform(macos | ios | linux | android | windows)
static mut SLAB_RADIX_LOCK: i32 = 0;

@platform(macos | ios | linux | android | windows)
static mut SLAB_ARENA_LOCK: i32 = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_ARENAS: usize = 0; // *mut ScArena, prepend-only (atomic RELEASE/ACQUIRE)
@platform(macos | ios | linux | android | windows)
static mut SLAB_WARM_HEAD: *mut ScSlab = null;
@platform(macos | ios | linux | android | windows)
static mut SLAB_WARM_N: usize = 0;

@platform(macos | ios | linux | android | windows)
static mut SLAB_ABANDONED_LOCK: i32 = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_ABANDONED_LIST: [*mut ScSlab; 42] = [null as *mut ScSlab; 42];

@platform(macos | ios | linux | android | windows)
static mut SLAB_HEAP_LOCK: i32 = 0;
@platform(macos | ios | linux | android | windows)
static mut SLAB_RETIRED_HEAPS: *mut ScHeap = null;
@platform(macos | ios | linux | android | windows)
static mut SLAB_META_CUR: *mut u8 = null;
@platform(macos | ios | linux | android | windows)
static mut SLAB_META_END: *mut u8 = null;

// The exit hook's key: 0 none, 1 being made, 2 made, 3 none to be had (atomic).
@platform(macos | ios | linux | android | windows)
static mut LK_KEY_STATE: i32 = 0;

@platform(macos | ios | linux | android | windows)
fn slab_lock(l: *mut i32) {
    while unsafe atomic_swap_i32(l, 1, ACQUIRE) != 0 {}
}

@platform(macos | ios | linux | android | windows)
fn slab_unlock(l: *mut i32) {
    unsafe atomic_store_i32(l, 0, RELEASE);
}

// Allocate `sz` bytes (128-byte aligned) from permanent OS pages for `ScHeap`/`ScArena` metadata.
@platform(macos | ios | linux | android | windows)
fn slab_meta_alloc(sz: usize) *mut void {
    let aligned = sz + 127 & ~127usize;
    slab_lock(unsafe &mut SLAB_HEAP_LOCK);
    let mut cur = unsafe SLAB_META_CUR;
    let mut end = unsafe SLAB_META_END;
    if cur == null || end as usize - cur as usize < aligned {
        let page = lk_table_new(SLAB_SIZE) as *mut u8;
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

// ---- OS virtual memory for 4 MiB arenas and 64 KiB slabs ----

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

// ---- lock-free 2-level radix membership bitmap ----

@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_is_ours(p: *const void) bool {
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
    let word = unsafe atomic_load_usize(leaf + (lo >> 6), RELAXED);
    return (word & 1usize << (lo & 63)) != 0;
}

@platform(wasm)
@always_inline
fn slab_is_ours(_p: *const void) bool {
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
            let mem = lk_table_new(SLAB_RADIX_TOP * sizeof(usize));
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
            let mem = lk_table_new(SLAB_RADIX_LEAF_BYTES);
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

// ---- doubly-linked intrusive slab lists & direct-table / arena-cache helpers ----

@platform(macos | ios | linux | android | windows)
fn slab_list_push(head: *mut *mut ScSlab, s: *mut ScSlab) {
    let h = unsafe *head;
    unsafe (*s).prev = null;
    unsafe (*s).next = h;
    if h != null {
        unsafe (*h).prev = s;
    }
    unsafe *head = s;
}

@platform(macos | ios | linux | android | windows)
fn slab_list_remove(head: *mut *mut ScSlab, s: *mut ScSlab) {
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

// Record `base` at slot 0 of `heap.arena_bases` (4-slot MRU cache covering 16 MiB).
@platform(macos | ios | linux | android | windows)
fn slab_arena_cache_add(heap: *mut ScHeap, base: usize) {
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

// Mirror `heap.active[k]` into `heap.direct[..]` for direct classes `k < 24` (`n <= 1024`).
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
fn slab_active_push(heap: *mut ScHeap, k: usize, s: *mut ScSlab) {
    slab_list_push(unsafe &mut (*heap).active[k], s);
    slab_sync_direct(heap, k);
}

@platform(macos | ios | linux | android | windows)
fn slab_active_remove(heap: *mut ScHeap, k: usize, s: *mut ScSlab) {
    slab_list_remove(unsafe &mut (*heap).active[k], s);
    slab_sync_direct(heap, k);
}

// ---- arena slab acquisition & decommit ----

@platform(macos | ios | linux | android | windows)
fn slab_arena_acquire(heap: *mut ScHeap, for_med: bool) *mut ScSlab {
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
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
        while extra != null {
            let nxt = unsafe (*extra).next;
            if for_med {
                slab_arena_cache_add(heap, (unsafe (*(*extra).arena).base) as usize);
                let mp = extra as *mut void;
                unsafe *(mp as *mut *mut void) = unsafe (*heap).med_head;
                unsafe *(mp as *mut usize + 1) = mp as usize ^ LK_CACHE_MARK;
                unsafe (*heap).med_head = mp;
                unsafe (*heap).med_n += 1;
            } else {
                unsafe (*extra).state = SLAB_EMPTY;
                unsafe (*extra).next = unsafe (*heap).empty_head;
                unsafe (*extra).prev = null;
                unsafe (*heap).empty_head = extra;
                unsafe (*heap).empty_n += 1;
            }
            extra = nxt;
        }
        return warm;
    }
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
                slab_lock(unsafe &mut SLAB_ARENA_LOCK);
                unsafe (*a).committed_mask &= ~bit;
                unsafe (*a).free_mask |= bit;
                slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
                return null;
            }
            if !slab_radix_set(base) {
                slab_os_decommit(base);
                slab_lock(unsafe &mut SLAB_ARENA_LOCK);
                unsafe (*a).committed_mask &= ~bit;
                unsafe (*a).free_mask |= bit;
                slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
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
    // Reserve a fresh 4 MiB arena outside the lock.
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
    let na = slab_meta_alloc(sizeof(ScArena)) as *mut ScArena;
    if na == null {
        slab_radix_clear(mem);
        slab_os_release_arena(mem);
        return null;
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

// Decommit empty slab `s` immediately and return its slot to its parent arena.
@platform(macos | ios | linux | android | windows)
fn slab_decommit_now(s: *mut ScSlab) {
    let a = unsafe (*s).arena;
    let idx = unsafe (*s).arena_idx;
    slab_radix_clear(s as *mut u8);
    slab_os_decommit(s as *mut u8);
    let bit = 1u64 << idx as u64;
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    unsafe (*a).committed_mask &= ~bit;
    unsafe (*a).free_mask |= bit;
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
}

// Return a `next`-linked batch of empty slabs to the global warm cache under one lock acquisition,
// then decommit any excess outside the lock.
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

// Return empty slab `s` to the global warm cache, or decommit it when the warm cache is full.
@platform(macos | ios | linux | android | windows)
fn slab_return_global(s: *mut ScSlab) {
    unsafe (*s).next = null;
    slab_return_global_batch(s);
}

// Restore `arena`/`arena_idx` on a linked list of 64 KiB medium spans lock-free (since `SLAB_ARENAS`
// is prepend-only), then batch-cache them in `SLAB_WARM_HEAD` (`warm_ok`) or decommit them.
@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn slab_med_release_batch(mut cur: *mut void, warm_ok: bool) {
    let arenas = addr_mut::<ScArena>(unsafe atomic_load_usize(&SLAB_ARENAS, ACQUIRE));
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
        slab_return_global_batch(prepared);
        return;
    }
    while prepared != null {
        let nxt = unsafe (*prepared).next;
        slab_decommit_now(prepared);
        prepared = nxt;
    }
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn slab_med_release_global(p: *mut void, warm_ok: bool) {
    unsafe *(p as *mut *mut void) = null;
    slab_med_release_batch(p, warm_ok);
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn heap_slab_inc(heap: *mut ScHeap) {
    let lv = (unsafe (*heap).live_slabs).wrapping_add(1);
    unsafe (*heap).live_slabs = lv;
    if lv > unsafe (*heap).peak_slabs {
        unsafe (*heap).peak_slabs = lv;
    }
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn heap_slab_dec(heap: *mut ScHeap) {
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

// Initialize a freshly acquired or warm empty slab `s` for size class `k` owned by `heap`.
@platform(macos | ios | linux | android | windows)
fn slab_init_class(s: *mut ScSlab, heap: *mut ScHeap, k: usize) {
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

// ---- remote-free batching, draining, delayed frees, and abandoned slabs ----

// Drain `s.remote_free` into `s.local_free` and clear `RS_DELAYED` (called only by `s`'s live owner).
@platform(macos | ios | linux | android | windows)
fn slab_drain_remote(s: *mut ScSlab) u32 {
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

// Push a singly-linked batch `head..=tail` of `cnt` blocks (whose marks are already set) onto slab `s`
// owned by another thread or an exited thread, using one atomic CAS.
@platform(macos | ios | linux | android | windows)
@noinline
fn slab_remote_free_batch(s: *mut ScSlab, head: *mut void, tail: *mut void, cnt: u32) {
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
            // Clear RS_DELAYED -> RS_NORMAL, claiming the one-time wakeup push to `owner.delayed_free`.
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
        // RS_ABANDONED: owner thread exited; guard slab mutation and retirement with SLAB_ABANDONED_LOCK.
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

// Flush any pending client-side remote-free batch held in `heap`.
@platform(macos | ios | linux | android | windows)
fn slab_remote_flush(heap: *mut ScHeap) {
    let s = unsafe (*heap).remote_slab;
    if s == null {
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
    slab_remote_free_batch(s, head, tail, cnt);
}

// Buffer a remote free of `p` (mark already set) in `heap`'s per-slab batch; flush on slab switch or full batch.
@platform(macos | ios | linux | android | windows)
@noinline
fn slab_remote_enqueue(heap: *mut ScHeap, s: *mut ScSlab, p: *mut void) {
    let cur_s = unsafe (*heap).remote_slab;
    if likely(cur_s == s) {
        let head = unsafe (*heap).remote_head;
        let cnt = (unsafe (*heap).remote_cnt).wrapping_add(1);
        unsafe *(p as *mut *mut void) = head;
        if likely(cnt < REMOTE_BATCH_MAX) {
            unsafe (*heap).remote_head = p;
            unsafe (*heap).remote_cnt = cnt;
            return;
        }
        let tail = unsafe (*heap).remote_tail;
        unsafe {
            (*heap).remote_slab = null;
            (*heap).remote_head = null;
            (*heap).remote_tail = null;
            (*heap).remote_cnt = 0;
        }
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
}

// Handle local-free edge transitions: slab became empty (`u == 0`) or moved out of `SLAB_FULL`.
@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn slab_local_free_cold(heap: *mut ScHeap, s: *mut ScSlab, u0: u32) {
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
    // `u == 0`: zero live blocks and zero in-flight remote frees exist in `s`.
    heap_slab_dec(heap);
    unsafe atomic_store_usize(&mut (*s).owner_raw, 0, RELEASE);
    unsafe (*s).state = SLAB_EMPTY;
    unsafe (*s).next = unsafe (*heap).empty_head;
    unsafe (*s).prev = null;
    unsafe (*heap).empty_head = s;
    let en = unsafe (*heap).empty_n + 1;
    if likely(en <= heap_empty_cap(heap)) {
        unsafe (*heap).empty_n = en;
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
    slab_return_global_batch(batch);
}

// Drain `heap.delayed_free`, returning remote-freed blocks to their slabs.
@platform(macos | ios | linux | android | windows)
fn slab_drain_delayed(heap: *mut ScHeap) {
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

// Drain any late `delayed_free` blocks posted to retired heaps after their threads exited.
@platform(macos | ios | linux | android | windows)
fn slab_drain_retired() {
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

// ---- per-thread heap lifecycle ----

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
fn slab_heap_init() *mut ScHeap {
    if unsafe SLAB_EXITING || !lk_key_ready() {
        return null;
    }
    // Reuse a retired heap record when one exists so memory stays bounded across thread churn.
    slab_lock(unsafe &mut SLAB_HEAP_LOCK);
    let mut h = unsafe SLAB_RETIRED_HEAPS;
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
    }
    for i in 0..4usize {
        unsafe (*h).arena_bases[i] = ARENA_SENTINEL;
    }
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
    if !lk_key_set(h) {
        slab_lock(unsafe &mut SLAB_HEAP_LOCK);
        unsafe (*h).next_retired = unsafe SLAB_RETIRED_HEAPS;
        unsafe SLAB_RETIRED_HEAPS = h;
        slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
        return null;
    }
    unsafe SLAB_HEAP = h;
    slab_tsd_probe(h);
    // Drain any late remote frees that arrived while `h` sat on the retired list.
    if unsafe atomic_load_usize(&(*h).delayed_free, RELAXED) != 0 {
        slab_drain_delayed(h);
    }
    return h;
}

// Abandon one slab list of an exiting thread: reclaim empty slabs, move live ones to `SLAB_ABANDONED`.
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

// Thread-exit destructor (pthread key / Windows FLS): flush remote batch, retire empty/medium slabs, and
// abandon live slabs.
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
    let m = unsafe (*h).med_head;
    unsafe (*h).med_head = null;
    unsafe (*h).med_n = 0;
    if m != null {
        slab_med_release_batch(m, true);
    }
    let e = unsafe (*h).empty_head;
    unsafe (*h).empty_head = null;
    unsafe (*h).empty_n = 0;
    unsafe (*h).live_slabs = 0;
    unsafe (*h).peak_slabs = 0;
    if e != null {
        slab_return_global_batch(e);
    }
    slab_lock(unsafe &mut SLAB_HEAP_LOCK);
    unsafe (*h).next_retired = unsafe SLAB_RETIRED_HEAPS;
    unsafe SLAB_RETIRED_HEAPS = h;
    slab_unlock(unsafe &mut SLAB_HEAP_LOCK);
}

// ---- medium 64 KiB whole-slab tier (16385..=65536 bytes) ----

@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn slab_med_alloc_slow(mut heap: *mut ScHeap, n: usize, align: usize) *mut void {
    if heap == null {
        heap = unsafe SLAB_HEAP;
    }
    if heap == null {
        heap = slab_heap_init();
    }
    if heap != null {
        let e = unsafe (*heap).empty_head;
        if e != null {
            unsafe (*heap).empty_head = unsafe (*e).next;
            unsafe (*heap).empty_n -= 1;
            let p = e as *mut void;
            unsafe *(p as *mut usize + 1) = 0;
            return p;
        }
    }
    let s = slab_arena_acquire(heap, true);
    if s == null {
        return if align > 16 {
            aligned_block(n, align)
        } else {
            unsafe c_malloc(n)
        };
    }
    if heap != null {
        slab_arena_cache_add(heap, (unsafe (*(*s).arena).base) as usize);
    }
    let p = s as *mut void;
    unsafe *(p as *mut usize + 1) = 0;
    return p;
}

@platform(macos | ios | linux | android | windows)
@noinline
fn slab_med_alloc(n: usize, align: usize) *mut void {
    let heap = slab_heap_get();
    if likely(heap != null) {
        let p = unsafe (*heap).med_head;
        if likely(p != null) {
            unsafe (*heap).med_head = unsafe *(p as *mut *mut void);
            unsafe (*heap).med_n -= 1;
            unsafe *(p as *mut usize + 1) = 0;
            return p;
        }
    }
    return slab_med_alloc_slow(heap, n, align);
}

@platform(wasm)
fn slab_med_alloc(n: usize, align: usize) *mut void {
    return if align > 16 {
        aligned_block(n, align)
    } else {
        unsafe c_malloc(n)
    };
}

@platform(macos | ios | linux | android | windows)
fn slab_med_alloc_or_c(n: usize, align: usize) *mut void {
    return slab_med_alloc(n, align);
}

@platform(wasm)
fn slab_med_alloc_or_c(n: usize, align: usize) *mut void {
    return slab_med_alloc(n, align);
}

@platform(macos | ios | linux | android | windows)
fn slab_med_free(p: *mut void, heap: *mut ScHeap) {
    let mark = p as usize ^ LK_CACHE_MARK;
    if unlikely(unsafe *(p as *mut usize + 1) == mark) {
        lk_cache_double_free(p, SLAB_SIZE);
        return;
    }
    unsafe *(p as *mut usize + 1) = mark;
    let h = if heap != null {
        heap
    } else {
        unsafe SLAB_HEAP
    };
    if likely(h != null) {
        unsafe *(p as *mut *mut void) = unsafe (*h).med_head;
        unsafe (*h).med_head = p;
        let mn = unsafe (*h).med_n + 1;
        if likely(mn <= HEAP_MED_MAX) {
            unsafe (*h).med_n = mn;
            return;
        }
        let mut batch: *mut void = null;
        let mut head = unsafe (*h).med_head;
        for _ in 0..SLAB_TRANSFER_BATCH {
            if head == null {
                break;
            }
            let nxt = unsafe *(head as *mut *mut void);
            unsafe *(head as *mut *mut void) = batch;
            batch = head;
            head = nxt;
        }
        unsafe (*h).med_head = head;
        unsafe (*h).med_n = mn - SLAB_TRANSFER_BATCH;
        slab_med_release_batch(batch, true);
        return;
    }
    slab_med_release_global(p, true);
}

@platform(macos | ios | linux | android | windows)
@noinline
fn slab_med_free_or_c(p: *mut void, aligned: bool) {
    let heap = slab_heap_get();
    if likely(
        (p as usize & SLAB_MASK) == 0 && (heap != null && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE || slab_is_ours(
            p,
        )),
    ) {
        slab_med_free(p, heap);
        return;
    }
    if aligned {
        aligned_release(p);
    } else {
        unsafe c_free(p);
    }
}

@platform(wasm)
fn slab_med_free_or_c(p: *mut void, aligned: bool) {
    if aligned {
        aligned_release(p);
    } else {
        unsafe c_free(p);
    }
}

// ---- core slab alloc, free, realloc, trim, and fork reset ----

// Pop or bump one block from slab `s`, or return null when `s` is full.
@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_take_from(s: *mut ScSlab) *mut void {
    let p = unsafe (*s).local_free;
    if p != null {
        unsafe (*s).local_free = unsafe *(p as *mut *mut void);
        unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
        unsafe *(p as *mut usize + 1) = 0;
        return p;
    }
    let cur = unsafe (*s).bump_cur;
    if cur < unsafe (*s).bump_end {
        unsafe (*s).bump_cur = unsafe (cur + (*s).block_size as usize);
        unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
        unsafe *(cur as *mut usize + 1) = 0;
        return cur;
    }
    return null;
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn slab_alloc_class_slow(k: usize, n: usize, align: usize) *mut void {
    let mut heap = unsafe SLAB_HEAP;
    if heap == null {
        heap = slab_heap_init();
        if heap == null {
            return if align > 16 {
                aligned_block(n, align)
            } else {
                unsafe c_malloc(n)
            };
        }
    }
    // 1. Drain any remote-free wakeups posted to this heap.
    if unsafe atomic_load_usize(&(*heap).delayed_free, RELAXED) != 0 {
        slab_drain_delayed(heap);
    }
    // 2. Scan active slabs of class `k`, draining remote frees and retiring truly full slabs to `full[k]`.
    while unsafe (*heap).active[k] != null {
        let s = unsafe (*heap).active[k];
        let p = slab_take_from(s);
        if p != null {
            return p;
        }
        if slab_drain_remote(s) != 0 {
            let q = slab_take_from(s);
            if q != null {
                return q;
            }
        }
        // Truly full: unlink from `active[k]`, link to `full[k]`, and arm `RS_DELAYED`.
        slab_active_remove(heap, k, s);
        unsafe (*s).state = SLAB_FULL;
        unsafe (*s).used |= SLAB_FULL_FLAG;
        slab_list_push(unsafe &mut (*heap).full[k], s);
        if !unsafe atomic_cas_usize(&mut (*s).remote_free, RS_NORMAL, RS_DELAYED, false, ACQ_REL, RELAXED) {
            // A remote free raced in before `RS_DELAYED` armed: pull `s` back to `active[k]`.
            slab_list_remove(unsafe &mut (*heap).full[k], s);
            unsafe (*s).used &= ~SLAB_FULL_FLAG;
            let _ = slab_drain_remote(s);
            unsafe (*s).state = SLAB_ACTIVE;
            slab_active_push(heap, k, s);
            let q = slab_take_from(s);
            if q != null {
                return q;
            }
        }
    }
    // 3. Reuse a local warm empty slab.
    let mut s = unsafe (*heap).empty_head;
    if s != null {
        unsafe (*heap).empty_head = unsafe (*s).next;
        unsafe (*heap).empty_n -= 1;
        slab_init_class(s, heap, k);
        slab_active_push(heap, k, s);
        return slab_take_from(s);
    }
    // 4. Adopt an abandoned slab of class `k` that has free blocks.
    slab_lock(unsafe &mut SLAB_ABANDONED_LOCK);
    let mut ab = unsafe SLAB_ABANDONED_LIST[k];
    while ab != null {
        if unsafe (*ab).local_free != null || unsafe (*ab).bump_cur < unsafe (*ab).bump_end {
            slab_list_remove(unsafe &mut SLAB_ABANDONED_LIST[k], ab);
            unsafe atomic_store_usize(&mut (*ab).owner_raw, heap as usize, RELEASE);
            unsafe atomic_store_usize(&mut (*ab).remote_free, RS_NORMAL, RELEASE);
            unsafe (*ab).state = SLAB_ACTIVE;
            slab_unlock(unsafe &mut SLAB_ABANDONED_LOCK);
            heap_slab_inc(heap);
            slab_arena_cache_add(heap, (unsafe (*(*ab).arena).base) as usize);
            slab_active_push(heap, k, ab);
            return slab_take_from(ab);
        }
        ab = unsafe (*ab).next;
    }
    slab_unlock(unsafe &mut SLAB_ABANDONED_LOCK);
    // 5. Acquire a global warm slab or commit one from an arena.
    s = slab_arena_acquire(heap, false);
    if s == null {
        return if align > 16 {
            aligned_block(n, align)
        } else {
            unsafe c_malloc(n)
        };
    }
    slab_init_class(s, heap, k);
    slab_active_push(heap, k, s);
    return slab_take_from(s);
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn slab_alloc_direct_slow(n: usize) *mut void {
    return slab_alloc_class_slow(slab_class(n), n, 16);
}

// Fast path for a precomputed direct-table bucket index `idx == (n + 15) >> 4` (`n <= 1024`).
@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_alloc_idx_fast(n: usize, idx: usize) *mut void {
    let heap = slab_heap_get();
    if likely(heap != null) {
        let s = unsafe (*heap).direct[idx];
        let p = unsafe (*s).local_free;
        if likely(p != null) {
            unsafe (*s).local_free = unsafe *(p as *mut *mut void);
            unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
            unsafe *(p as *mut usize + 1) = 0;
            return p;
        }
        let cur = unsafe (*s).bump_cur;
        if likely(cur < unsafe (*s).bump_end) {
            unsafe (*s).bump_cur = unsafe (cur + (*s).block_size as usize);
            unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
            unsafe *(cur as *mut usize + 1) = 0;
            return cur;
        }
    }
    return slab_alloc_direct_slow(n);
}

@platform(wasm)
@always_inline
fn slab_alloc_idx_fast(n: usize, _idx: usize) *mut void {
    return unsafe c_malloc(n);
}

// Fast path for `n <= 1024`: direct 65-entry table lookup (`(n + 15) >> 4`), no `n == 0` check, no `bsr`/`clz`,
// and no null-slab check (`EMPTY_SLAB` sentinel falls straight through to `slab_alloc_direct_slow`).
@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_alloc_direct_fast(n: usize) *mut void {
    return slab_alloc_idx_fast(n, n.wrapping_add(15) >> 4);
}

@platform(wasm)
@always_inline
fn slab_alloc_direct_fast(n: usize) *mut void {
    return unsafe c_malloc(n);
}

@platform(macos | ios | linux | android | windows)
@noinline
fn slab_alloc_large_fast(n: usize) *mut void {
    let k = slab_class(n);
    let heap = slab_heap_get();
    if likely(heap != null) {
        let s = unsafe (*heap).active[k];
        if likely(s != null) {
            let p = unsafe (*s).local_free;
            if likely(p != null) {
                unsafe (*s).local_free = unsafe *(p as *mut *mut void);
                unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
                unsafe *(p as *mut usize + 1) = 0;
                return p;
            }
            let cur = unsafe (*s).bump_cur;
            if likely(cur < unsafe (*s).bump_end) {
                unsafe (*s).bump_cur = unsafe (cur + (*s).block_size as usize);
                unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
                unsafe *(cur as *mut usize + 1) = 0;
                return cur;
            }
        }
    }
    return slab_alloc_class_slow(k, n, 16);
}

@platform(wasm)
fn slab_alloc_large_fast(n: usize) *mut void {
    return unsafe c_malloc(n);
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_alloc_fast(n: usize) *mut void {
    if likely(n <= SLAB_DIRECT_MAX) {
        return slab_alloc_direct_fast(n);
    }
    return slab_alloc_large_fast(n);
}

@platform(wasm)
@always_inline
fn slab_alloc_fast(n: usize) *mut void {
    return unsafe c_malloc(n);
}

@platform(macos | ios | linux | android | windows)
fn slab_alloc_or_c(n: usize) *mut void {
    return slab_alloc_fast(n);
}

@platform(wasm)
fn slab_alloc_or_c(n: usize) *mut void {
    return unsafe c_malloc(n);
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_alloc_aligned_fast(n: usize, align: usize) *mut void {
    let k = slab_class_aligned(n, align);
    let heap = slab_heap_get();
    if likely(heap != null) {
        let s = unsafe (*heap).active[k];
        if likely(s != null) {
            let p = unsafe (*s).local_free;
            if likely(p != null) {
                unsafe (*s).local_free = unsafe *(p as *mut *mut void);
                unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
                unsafe *(p as *mut usize + 1) = 0;
                return p;
            }
            let cur = unsafe (*s).bump_cur;
            if likely(cur < unsafe (*s).bump_end) {
                unsafe (*s).bump_cur = unsafe (cur + (*s).block_size as usize);
                unsafe (*s).used = (unsafe (*s).used).wrapping_add(1);
                unsafe *(cur as *mut usize + 1) = 0;
                return cur;
            }
        }
    }
    return slab_alloc_class_slow(k, n, align);
}

@platform(wasm)
@always_inline
fn slab_alloc_aligned_fast(n: usize, align: usize) *mut void {
    return aligned_block(n, align);
}

@platform(macos | ios | linux | android | windows)
fn slab_alloc_aligned_or_c(n: usize, align: usize) *mut void {
    return slab_alloc_aligned_fast(n, align);
}

@platform(wasm)
fn slab_alloc_aligned_or_c(n: usize, align: usize) *mut void {
    return aligned_block(n, align);
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_is_ours_fast(p: *const void) bool {
    let heap = slab_heap_get();
    if likely(heap != null && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE) {
        return true;
    }
    return slab_is_ours(p);
}

@platform(wasm)
@always_inline
fn slab_is_ours_fast(_p: *const void) bool {
    return false;
}

@platform(macos | ios | linux | android | windows)
@noinline
@cold
fn slab_free_or_c_slow(p: *mut void, mut heap: *mut ScHeap, aligned: bool) {
    if heap == null {
        heap = unsafe SLAB_HEAP;
    }
    let mut ours = false;
    if heap != null {
        let pa = p as usize;
        if pa.wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE {
            ours = true;
        } else if pa.wrapping_sub(unsafe (*heap).arena_bases[1]) < ARENA_SIZE {
            let b = unsafe (*heap).arena_bases[1];
            unsafe (*heap).arena_bases[1] = unsafe (*heap).arena_bases[0];
            unsafe (*heap).arena_bases[0] = b;
            ours = true;
        } else if pa.wrapping_sub(unsafe (*heap).arena_bases[2]) < ARENA_SIZE {
            let b = unsafe (*heap).arena_bases[2];
            unsafe (*heap).arena_bases[2] = unsafe (*heap).arena_bases[1];
            unsafe (*heap).arena_bases[1] = unsafe (*heap).arena_bases[0];
            unsafe (*heap).arena_bases[0] = b;
            ours = true;
        } else if pa.wrapping_sub(unsafe (*heap).arena_bases[3]) < ARENA_SIZE {
            let b = unsafe (*heap).arena_bases[3];
            unsafe (*heap).arena_bases[3] = unsafe (*heap).arena_bases[2];
            unsafe (*heap).arena_bases[2] = unsafe (*heap).arena_bases[1];
            unsafe (*heap).arena_bases[1] = unsafe (*heap).arena_bases[0];
            unsafe (*heap).arena_bases[0] = b;
            ours = true;
        }
    }
    if !ours && !slab_is_ours(p) {
        large_free_or_c(p, aligned);
        return;
    }
    if (p as usize & SLAB_MASK) == 0 {
        slab_med_free(p, heap);
        return;
    }
    let s = addr_mut::<ScSlab>(p as usize & ~SLAB_MASK);
    let mark = p as usize ^ LK_CACHE_MARK;
    if unlikely(unsafe *(p as *mut usize + 1) == mark) {
        lk_cache_double_free(p, (unsafe (*s).block_size) as usize);
        return;
    }
    unsafe *(p as *mut usize + 1) = mark;
    if heap == null {
        heap = slab_heap_init();
    }
    if heap != null {
        slab_arena_cache_add(heap, (unsafe (*(*s).arena).base) as usize);
        if unsafe atomic_load_usize(&(*s).owner_raw, RELAXED) == heap as usize {
            unsafe *(p as *mut *mut void) = unsafe (*s).local_free;
            unsafe (*s).local_free = p;
            let u = (unsafe (*s).used).wrapping_sub(1);
            unsafe (*s).used = u;
            if unlikely(u as i32 <= 0) {
                slab_local_free_cold(heap, s, u);
            }
            return;
        }
        slab_remote_enqueue(heap, s, p);
        return;
    }
    slab_remote_free_batch(s, p, p, 1);
}

// Fast path for sized small free (`n <= SLAB_MAX_BLOCK`): any pointer in `arena_bases[0]` is a regular slab
// block (medium spans are 64 KiB-aligned and only reached via `n > SLAB_MAX_BLOCK` or unsized `lk_free`).
@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_free_small_fast(p: *mut void) {
    let heap = slab_heap_get();
    if likely(heap != null && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE) {
        let s = addr_mut::<ScSlab>(p as usize & ~SLAB_MASK);
        let mark = p as usize ^ LK_CACHE_MARK;
        if unlikely(unsafe *(p as *mut usize + 1) == mark) {
            lk_cache_double_free(p, (unsafe (*s).block_size) as usize);
            return;
        }
        unsafe *(p as *mut usize + 1) = mark;
        if likely(unsafe atomic_load_usize(&(*s).owner_raw, RELAXED) == heap as usize) {
            unsafe *(p as *mut *mut void) = unsafe (*s).local_free;
            unsafe (*s).local_free = p;
            let u = (unsafe (*s).used).wrapping_sub(1);
            unsafe (*s).used = u;
            if unlikely(u as i32 <= 0) {
                slab_local_free_cold(heap, s, u);
            }
            return;
        }
        slab_remote_enqueue(heap, s, p);
        return;
    }
    slab_free_or_c_slow(p, heap, false);
}

@platform(wasm)
@always_inline
fn slab_free_small_fast(p: *mut void) {
    unsafe c_free(p);
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_free_fast_or_c(p: *mut void, aligned: bool) {
    let heap = slab_heap_get();
    if likely(
        heap != null && (p as usize & SLAB_MASK) != 0 && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE,
    ) {
        let s = addr_mut::<ScSlab>(p as usize & ~SLAB_MASK);
        let mark = p as usize ^ LK_CACHE_MARK;
        if unlikely(unsafe *(p as *mut usize + 1) == mark) {
            lk_cache_double_free(p, (unsafe (*s).block_size) as usize);
            return;
        }
        unsafe *(p as *mut usize + 1) = mark;
        if likely(unsafe atomic_load_usize(&(*s).owner_raw, RELAXED) == heap as usize) {
            unsafe *(p as *mut *mut void) = unsafe (*s).local_free;
            unsafe (*s).local_free = p;
            let u = (unsafe (*s).used).wrapping_sub(1);
            unsafe (*s).used = u;
            if unlikely(u as i32 <= 0) {
                slab_local_free_cold(heap, s, u);
            }
            return;
        }
        slab_remote_enqueue(heap, s, p);
        return;
    }
    slab_free_or_c_slow(p, heap, aligned);
}

@platform(wasm)
@always_inline
fn slab_free_fast_or_c(p: *mut void, aligned: bool) {
    if aligned {
        aligned_release(p);
    } else {
        unsafe c_free(p);
    }
}

@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_free(p: *mut void) {
    let heap = slab_heap_get();
    if unlikely((p as usize & SLAB_MASK) == 0) {
        slab_med_free(p, heap);
        return;
    }
    let s = addr_mut::<ScSlab>(p as usize & ~SLAB_MASK);
    let mark = p as usize ^ LK_CACHE_MARK;
    if unlikely(unsafe *(p as *mut usize + 1) == mark) {
        lk_cache_double_free(p, (unsafe (*s).block_size) as usize);
        return;
    }
    unsafe *(p as *mut usize + 1) = mark;
    if likely(heap != null && unsafe atomic_load_usize(&(*s).owner_raw, RELAXED) == heap as usize) {
        unsafe *(p as *mut *mut void) = unsafe (*s).local_free;
        unsafe (*s).local_free = p;
        let u = (unsafe (*s).used).wrapping_sub(1);
        unsafe (*s).used = u;
        if unlikely(u as i32 <= 0) {
            slab_local_free_cold(heap, s, u);
        }
        return;
    }
    if heap != null {
        slab_remote_enqueue(heap, s, p);
        return;
    }
    slab_remote_free_batch(s, p, p, 1);
}

@platform(wasm)
fn slab_free(_p: *mut void) {}

@platform(macos | ios | linux | android | windows)
fn slab_block_size_of(p: *const void) usize {
    if (p as usize & SLAB_MASK) == 0 {
        return SLAB_SIZE;
    }
    let s = (p as usize & ~SLAB_MASK) as *const ScSlab;
    return (unsafe (*s).block_size) as usize;
}

@platform(wasm)
fn slab_block_size_of(_p: *const void) usize {
    return 0;
}

@platform(macos | ios | linux | android | windows)
fn slab_realloc(p: *mut void, n: usize) *mut void {
    let osz = slab_block_size_of(p);
    if n <= osz && (n >= osz >> 1 || osz <= 64) {
        return p;
    }
    let q = if n <= SLAB_MAX_BLOCK {
        slab_alloc_fast(n)
    } else if n <= MED_MAX_BLOCK {
        slab_med_alloc(n, 16)
    } else {
        large_alloc(n, 16)
    };
    if q == null {
        return null;
    }
    unsafe c_memcpy(
        q,
        p,
        if osz < n {
            osz
        } else {
            n
        },
    );
    slab_free(p);
    return q;
}

@platform(wasm)
fn slab_realloc(p: *mut void, n: usize) *mut void {
    return unsafe c_realloc(p, n);
}

@platform(macos | ios | linux | android | windows)
fn slab_trim() {
    slab_drain_retired();
    let heap = unsafe SLAB_HEAP;
    if heap != null {
        slab_remote_flush(heap);
        slab_drain_delayed(heap);
        for k in 0..SLAB_CLASSES {
            let mut s = unsafe (*heap).active[k];
            while s != null {
                let next = unsafe (*s).next;
                if (unsafe atomic_load_usize(&(*s).remote_free, RELAXED) & ~RS_MASK) != 0 {
                    let _ = slab_drain_remote(s);
                    if unsafe (*s).used == 0 {
                        heap_slab_dec(heap);
                        slab_active_remove(heap, k, s);
                        unsafe atomic_store_usize(&mut (*s).owner_raw, 0, RELEASE);
                        slab_decommit_now(s);
                    }
                }
                s = next;
            }
        }
        let m = unsafe (*heap).med_head;
        unsafe (*heap).med_head = null;
        unsafe (*heap).med_n = 0;
        if m != null {
            slab_med_release_batch(m, false);
        }
        let mut e = unsafe (*heap).empty_head;
        unsafe (*heap).empty_head = null;
        unsafe (*heap).empty_n = 0;
        unsafe (*heap).peak_slabs = unsafe (*heap).live_slabs;
        while e != null {
            let next = unsafe (*e).next;
            slab_decommit_now(e);
            e = next;
        }
    }
    slab_lock(unsafe &mut SLAB_ARENA_LOCK);
    let mut w = unsafe SLAB_WARM_HEAD;
    unsafe SLAB_WARM_HEAD = null;
    unsafe SLAB_WARM_N = 0;
    slab_unlock(unsafe &mut SLAB_ARENA_LOCK);
    while w != null {
        let next = unsafe (*w).next;
        slab_decommit_now(w);
        w = next;
    }
}

@platform(wasm)
fn slab_trim() {}

// ---- direct OS large-block allocator (> MED_MAX_BLOCK = 65536 bytes) ----
// Serves allocations larger than 64 KiB directly from OS virtual memory (`mmap`/`munmap` on POSIX,
// `VirtualAlloc`/`VirtualFree` on Windows) so freed large buffers drop from process physical footprint
// immediately instead of accumulating in C malloc empty magazines.

@platform(macos | ios)
const LARGE_PAGE: usize = 16384;
@platform(linux | android | windows)
const LARGE_PAGE: usize = 4096;

@platform(macos | ios | linux | android | windows)
struct LargeEnt {
    ptr: *mut void,
    map_len: usize,
    req_len: usize,
}

@platform(macos | ios | linux | android | windows)
static mut LARGE_LOCK: i32 = 0;
@platform(macos | ios | linux | android | windows)
static mut LARGE_LIVE: usize = 0;
@platform(macos | ios | linux | android | windows)
static mut LARGE_TAB: *mut LargeEnt = null;
@platform(macos | ios | linux | android | windows)
static mut LARGE_CAP: usize = 0;
@platform(macos | ios | linux | android | windows)
static mut LARGE_LEN: usize = 0;
@platform(macos | ios | linux | android | windows)
static mut LARGE_TOMB: usize = 0;

@platform(macos | ios)
fn large_os_alloc(map_len: usize, align: usize) *mut void {
    if align <= LARGE_PAGE {
        let raw = unsafe mmap(null, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if raw as isize == -1 {
            return null;
        }
        return raw;
    }
    if map_len > ~0usize - align {
        return null;
    }
    let raw = unsafe mmap(null, map_len + align, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if raw as isize == -1 {
        return null;
    }
    let addr = raw as usize;
    let mask = align - 1;
    let base = addr + mask & ~mask;
    let head = base - addr;
    if head != 0 {
        unsafe munmap(raw, head);
    }
    let tail = align - head;
    if tail != 0 {
        unsafe munmap(addr_mut::<void>(base + map_len), tail);
    }
    return addr_mut::<void>(base);
}

@platform(linux | android)
fn large_os_alloc(map_len: usize, align: usize) *mut void {
    let use_thp = map_len >= THP_SIZE && thp_enabled();
    let eff_align = if use_thp && align < THP_SIZE {
        THP_SIZE
    } else {
        align
    };
    let mut res: *mut void = null;
    if eff_align <= LARGE_PAGE {
        let raw = unsafe mmap(null, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if raw as isize == -1 {
            return null;
        }
        res = raw;
    } else {
        if map_len > ~0usize - eff_align {
            return null;
        }
        let raw = unsafe mmap(null, map_len + eff_align, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if raw as isize == -1 {
            return null;
        }
        let addr = raw as usize;
        let mask = eff_align - 1;
        let base = addr + mask & ~mask;
        let head = base - addr;
        if head != 0 {
            unsafe munmap(raw, head);
        }
        let tail = eff_align - head;
        if tail != 0 {
            unsafe munmap(addr_mut::<void>(base + map_len), tail);
        }
        res = addr_mut::<void>(base);
    }
    if use_thp {
        let thp_len = map_len & ~THP_MASK;
        if thp_len != 0 {
            let _ = unsafe madvise(res, thp_len, MADV_HUGEPAGE);
        }
    }
    return res;
}

@platform(windows)
fn large_os_alloc(map_len: usize, align: usize) *mut void {
    if align > 65536 {
        return null;
    }
    return unsafe VirtualAlloc(null, map_len, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
}

@platform(macos | ios | linux | android)
fn large_os_free(p: *mut void, map_len: usize) {
    unsafe munmap(p, map_len);
}

@platform(windows)
fn large_os_free(p: *mut void, _map_len: usize) {
    let _ = unsafe VirtualFree(p, 0, MEM_RELEASE);
}

@platform(macos | ios)
fn large_os_decommit_range(p: *mut void, len: usize) {
    unsafe madvise(p, len, MADV_FREE_REUSABLE);
}

@platform(linux | android)
fn large_os_decommit_range(p: *mut void, len: usize) {
    unsafe madvise(p, len, MADV_DONTNEED);
}

@platform(windows)
fn large_os_decommit_range(p: *mut void, len: usize) {
    let _ = unsafe VirtualAlloc(p, len, 0x00080000u32, PAGE_READWRITE); // MEM_RESET
}

@platform(macos | ios | linux | android | windows)
fn large_decommit_tail(p: *mut void, keep_bytes: usize, cap_bytes: usize) {
    if p == null || lk_held() || cap_bytes <= MED_MAX_BLOCK || keep_bytes >= cap_bytes {
        return;
    }
    let mask = LARGE_PAGE - 1;
    if (p as usize & mask) != 0 {
        return;
    }
    let start_off = keep_bytes + mask & ~mask;
    let end_off = cap_bytes & ~mask;
    if end_off <= start_off {
        return;
    }
    large_os_decommit_range(addr_mut::<void>(p as usize + start_off), end_off - start_off);
}

@platform(wasm)
fn large_decommit_tail(_p: *mut void, _keep_bytes: usize, _cap_bytes: usize) {}

@platform(macos | ios | linux | android | windows)
fn large_rehash() bool {
    let old_tab = unsafe LARGE_TAB;
    let old_cap = unsafe LARGE_CAP;
    let new_cap = if old_cap == 0 {
        512usize
    } else if unsafe LARGE_LEN * 2 >= old_cap {
        old_cap * 2
    } else {
        old_cap
    };
    let raw = lk_table_new(new_cap * sizeof(LargeEnt));
    if raw == null {
        return false;
    }
    let new_tab = raw as *mut LargeEnt;
    let mask = new_cap - 1;
    let tomb = addr_mut::<void>(1);
    for i in 0..old_cap {
        let e = unsafe *(old_tab + i);
        if e.ptr != null && e.ptr != tomb {
            let mut idx = lk_hash(e.ptr) & mask;
            for _ in 0..new_cap {
                let dst = unsafe {
                    new_tab + idx
                };
                if unsafe (*dst).ptr == null {
                    unsafe *dst = e;
                    break;
                }
                idx = idx + 1 & mask;
            }
        }
    }
    unsafe {
        LARGE_TAB = new_tab;
        LARGE_CAP = new_cap;
        LARGE_TOMB = 0;
    }
    if old_tab != null {
        lk_table_free(old_tab, old_cap * sizeof(LargeEnt));
    }
    return true;
}

@platform(macos | ios | linux | android | windows)
fn large_find_slot(p: *const void) *mut LargeEnt {
    let cap = unsafe LARGE_CAP;
    if cap == 0 {
        return null;
    }
    let tab = unsafe LARGE_TAB;
    let mask = cap - 1;
    let mut idx = lk_hash(p) & mask;
    for _ in 0..cap {
        let s = unsafe {
            tab + idx
        };
        let sp = unsafe (*s).ptr;
        if sp == null {
            return null;
        }
        if sp == p {
            return s;
        }
        idx = idx + 1 & mask;
    }
    return null;
}

@platform(macos | ios | linux | android | windows)
@noinline
fn large_alloc(n: usize, align: usize) *mut void {
    let a = if align < 16 {
        16usize
    } else {
        align
    };
    if n > ~0usize - LARGE_PAGE {
        return null;
    }
    let map_len = n + (LARGE_PAGE - 1) & ~(LARGE_PAGE - 1);
    let p = large_os_alloc(map_len, a);
    if p == null {
        if a > 65536 {
            return aligned_block(n, a);
        }
        return null;
    }
    slab_lock(unsafe &mut LARGE_LOCK);
    let cap = unsafe LARGE_CAP;
    if cap == 0 || (unsafe LARGE_LEN + unsafe LARGE_TOMB + 1) * 10 >= cap * 7 {
        if !large_rehash() {
            slab_unlock(unsafe &mut LARGE_LOCK);
            large_os_free(p, map_len);
            return null;
        }
    }
    let tab = unsafe LARGE_TAB;
    let cap2 = unsafe LARGE_CAP;
    let mask = cap2 - 1;
    let tomb = addr_mut::<void>(1);
    let mut idx = lk_hash(p) & mask;
    let mut first_tomb: *mut LargeEnt = null;
    for _ in 0..cap2 {
        let s = unsafe {
            tab + idx
        };
        let sp = unsafe (*s).ptr;
        if sp == null {
            let dst = if first_tomb != null {
                unsafe LARGE_TOMB -= 1;
                first_tomb
            } else {
                s
            };
            unsafe *dst = LargeEnt { ptr: p, map_len: map_len, req_len: n };
            unsafe LARGE_LEN += 1;
            unsafe atomic_store_usize(&mut LARGE_LIVE, LARGE_LEN, RELEASE);
            slab_unlock(unsafe &mut LARGE_LOCK);
            return p;
        }
        if sp == tomb && first_tomb == null {
            first_tomb = s;
        }
        idx = idx + 1 & mask;
    }
    slab_unlock(unsafe &mut LARGE_LOCK);
    large_os_free(p, map_len);
    return null;
}

@platform(wasm)
fn large_alloc(n: usize, align: usize) *mut void {
    return if align > 16 {
        aligned_block(n, align)
    } else {
        unsafe c_malloc(n)
    };
}

@platform(macos | ios | linux | android | windows)
fn large_free_if_ours(p: *mut void) bool {
    if (p as usize & 4095) != 0 || unsafe atomic_load_usize(&LARGE_LIVE, ACQUIRE) == 0 {
        return false;
    }
    slab_lock(unsafe &mut LARGE_LOCK);
    let s = large_find_slot(p);
    if s == null {
        slab_unlock(unsafe &mut LARGE_LOCK);
        return false;
    }
    let map_len = unsafe (*s).map_len;
    unsafe {
        (*s).ptr = addr_mut::<void>(1);
        (*s).map_len = 0;
        (*s).req_len = 0;
        LARGE_LEN -= 1;
        LARGE_TOMB += 1;
        atomic_store_usize(&mut LARGE_LIVE, LARGE_LEN, RELEASE);
    }
    slab_unlock(unsafe &mut LARGE_LOCK);
    large_os_free(p, map_len);
    return true;
}

@platform(wasm)
fn large_free_if_ours(_p: *mut void) bool {
    return false;
}

@platform(macos | ios | linux | android | windows)
@noinline
fn large_free_or_c(p: *mut void, aligned: bool) {
    if large_free_if_ours(p) {
        return;
    }
    if aligned {
        aligned_release(p);
    } else {
        unsafe c_free(p);
    }
}

@platform(wasm)
fn large_free_or_c(p: *mut void, aligned: bool) {
    if aligned {
        aligned_release(p);
    } else {
        unsafe c_free(p);
    }
}

@platform(macos | ios | linux | android | windows)
@noinline
fn large_realloc_if_ours(p: *mut void, n: usize, held: bool, out: *mut *mut void) bool {
    if (p as usize & 4095) != 0 || unsafe atomic_load_usize(&LARGE_LIVE, ACQUIRE) == 0 {
        return false;
    }
    slab_lock(unsafe &mut LARGE_LOCK);
    let s = large_find_slot(p);
    if s == null {
        slab_unlock(unsafe &mut LARGE_LOCK);
        return false;
    }
    let old_map = unsafe (*s).map_len;
    let old_req = unsafe (*s).req_len;
    if !held && n > MED_MAX_BLOCK && n <= old_map && n >= old_map >> 1 {
        unsafe (*s).req_len = n;
        slab_unlock(unsafe &mut LARGE_LOCK);
        unsafe *out = p;
        return true;
    }
    slab_unlock(unsafe &mut LARGE_LOCK);
    let q = if held {
        unsafe c_malloc(n)
    } else if n <= SLAB_MAX_BLOCK {
        slab_alloc_fast(n)
    } else if n <= MED_MAX_BLOCK {
        slab_med_alloc(n, 16)
    } else {
        large_alloc(n, 16)
    };
    if q == null {
        unsafe *out = null;
        return true;
    }
    let copy_n = if old_req < n {
        old_req
    } else {
        n
    };
    if copy_n != 0 {
        unsafe c_memcpy(q, p, copy_n);
    }
    let _ = large_free_if_ours(p);
    unsafe *out = q;
    return true;
}

@platform(wasm)
fn large_realloc_if_ours(_p: *mut void, _n: usize, _held: bool, _out: *mut *mut void) bool {
    return false;
}

// Reset global spinlocks and discard potentially torn global idle lists in a forked child.
@platform(macos | ios | linux | android | windows)
fn slab_fork_child_reset() {
    unsafe SLAB_RADIX_LOCK = 0;
    unsafe SLAB_ARENA_LOCK = 0;
    unsafe SLAB_ABANDONED_LOCK = 0;
    unsafe SLAB_HEAP_LOCK = 0;
    unsafe LARGE_LOCK = 0;
    unsafe SLAB_WARM_HEAD = null;
    unsafe SLAB_WARM_N = 0;
    unsafe SLAB_RETIRED_HEAPS = null;
    for k in 0..SLAB_CLASSES {
        unsafe SLAB_ABANDONED_LIST[k] = null;
    }
}

@platform(wasm)
fn slab_fork_child_reset() {}

// The pthread key whose destructor runs `slab_heap_exit`, in `pthread_key_t`'s own integer type: `unsigned
// long` on Darwin, `unsigned int` on Linux.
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

// ---- test-timeout diagnostics -------------------------------------------------------------------------
// A process whose environment names a file in SC_TEST_DIAG (the test runner sets it in each test's
// process; every process the test starts inherits it) answers SIGURG by appending to that file a header
// naming itself and the stack of each of its threads, one thread at a time, each asked with SIGUSR2. SIGURG
// is ignored by default, so the runner can ask every process of a test's tree: one that is not a Super-C
// program (cc, ld) ignores it. The handlers use only open, write, close, backtrace and short sleeps: the
// process is killed after it. Elsewhere SIGURG keeps its default.

// The capture file's path, copied from SC_TEST_DIAG (a heap block: a static is evaluated at compile time).
@platform(macos | ios | linux | android)
static mut DIAG_PATH: *mut char = null;
@platform(macos | ios | linux | android)
static mut DIAG_FD: i32 = -1;
@platform(macos | ios | linux | android)
static mut DIAG_ACK: i32 = 0;

@platform(macos | ios | linux | android)
fn diag_say(s: *const char) {
    unsafe c_write(DIAG_FD, s, c_strlen(s));
}

@platform(macos | ios | linux | android)
fn diag_num(v: u64) {
    let mut b = [0u8; 24];
    let n = dec_text(&mut b, v);
    unsafe c_write(DIAG_FD, &b[24 - n], n);
}

// This thread's stack into the file, then the acknowledgement the asking thread waits for.
@platform(macos | ios | linux)
fn diag_stack(_sig: i32) {
    let mut f = [null as *mut void; 64];
    let n = unsafe backtrace(&mut f[0], 64);
    diag_say("--- thread\n");
    unsafe backtrace_symbols_fd(&f[0], n, DIAG_FD);
    unsafe atomic_store_i32(&mut DIAG_ACK, 1, RELEASE);
}
@platform(android)
fn diag_stack(_sig: i32) {
    diag_say("--- thread (no backtrace on this platform)\n");
    unsafe atomic_store_i32(&mut DIAG_ACK, 1, RELEASE);
}

// Ask thread `t` for its stack with `send` and wait for it, at most half a second.
@platform(macos | ios | linux | android)
fn diag_ask(sent: bool) {
    if !sent {
        return;
    }
    let ms = timespec { tv_sec: 0, tv_nsec: 1000000 };
    for _ in 0..500 {
        if unsafe atomic_load_i32(&mut DIAG_ACK, ACQUIRE) != 0 {
            return;
        }
        unsafe nanosleep(&ms, null);
    }
    diag_say("--- thread (did not answer: it blocks the signal)\n");
}

// Mach's thread list. The calls take prototypes of their own: <mach/mach.h> declares a `panic` of its own.
// A Mach port is a C `unsigned int`.
@platform(macos | ios)
extern "C" "mach/mach_init.h" {
    static mut mach_task_self_: u32;
}
@platform(macos | ios)
extern "C" {
    fn task_threads(task: u32, list: *mut *mut u32, n: *mut u32) i32;
    fn mach_port_deallocate(task: u32, name: u32) i32;
    fn vm_deallocate(task: u32, addr: usize, size: usize) i32;
}
// The program's name: the build's POSIX level hides `getprogname` on Darwin.
@platform(macos | ios)
extern "C" "crt_externs.h" {
    fn _NSGetProgname() *mut *mut char;
}

// Every other thread's stack: Mach lists the task's threads.
@platform(macos | ios)
fn diag_threads() {
    let task = unsafe mach_task_self_;
    let mut th: *mut u32 = null;
    let mut nth: u32 = 0;
    if unsafe task_threads(task, &mut th, &mut nth) != 0 {
        return;
    }
    let me = unsafe pthread_self();
    for i in 0..nth as usize {
        let t = unsafe pthread_from_mach_thread_np(th[i]);
        let tb = unsafe *(((&t) as *const pthread_t) as *const usize);
        if tb != 0 && tb != unsafe *(((&me) as *const pthread_t) as *const usize) {
            unsafe atomic_store_i32(&mut DIAG_ACK, 0, RELAXED);
            diag_ask(unsafe pthread_kill(t, SIGUSR2) == 0);
        }
        unsafe mach_port_deallocate(task, th[i]);
    }
    unsafe vm_deallocate(task, th as usize, nth as usize * sizeof(u32));
}

// Without a header: glibc declares `syscall` only under _DEFAULT_SOURCE, which the build's strict POSIX
// level does not define. The prototype is `intptr_t syscall(intptr_t, ...)`, the C library's `long` one.
@platform(linux | android)
extern "C" {
    fn syscall(n: isize, ...) isize;
}
@platform(linux | android)
@arch(x86_64)
const SYS_GETTID: isize = 186;
@platform(linux | android)
@arch(x86_64)
const SYS_TGKILL: isize = 234;
@platform(linux | android)
@arch(aarch64)
const SYS_GETTID: isize = 178;
@platform(linux | android)
@arch(aarch64)
const SYS_TGKILL: isize = 131;
// No Linux runs on wasm32 (a check for that pair only): the calls fail with ENOSYS.
@platform(linux | android)
@arch(wasm32)
const SYS_GETTID: isize = -1;
@platform(linux | android)
@arch(wasm32)
const SYS_TGKILL: isize = -1;
// `d_name` of `struct dirent` (glibc and bionic: after d_ino, d_off, d_reclen and d_type).
@platform(linux | android)
const DIRENT_NAME_AT: usize = 19;

@platform(android)
extern "C" {
    fn getprogname() *const char;
}
@platform(linux | android)
extern "C" "dirent.h" {
    type DIR;
    fn opendir(path: *const char) *mut DIR;
    fn readdir(dir: *mut DIR) *mut void;
    fn closedir(dir: *mut DIR) i32;
}

// Every other thread's stack: /proc lists the task's threads, tgkill asks each.
@platform(linux | android)
fn diag_threads() {
    let d = unsafe opendir("/proc/self/task");
    if d == null {
        return;
    }
    let pid = unsafe c_getpid();
    let me = unsafe syscall(SYS_GETTID);
    loop {
        let e = unsafe readdir(d);
        if e == null {
            break;
        }
        let name = (e as usize + DIRENT_NAME_AT) as *const char;
        let mut tid: isize = 0;
        let mut i: usize = 0;
        while (unsafe name[i]) as u8 >= b'0' && (unsafe name[i]) as u8 <= b'9' && i < 12 {
            tid = tid * 10 + ((unsafe name[i]) as u8 - b'0') as isize;
            i += 1;
        }
        if i != 0 && tid != me {
            unsafe atomic_store_i32(&mut DIAG_ACK, 0, RELAXED);
            diag_ask(unsafe syscall(SYS_TGKILL, pid as isize, tid, SIGUSR2 as isize) == 0);
        }
    }
    unsafe closedir(d);
}

@platform(macos | ios)
fn prog_name() *const char {
    return unsafe *_NSGetProgname();
}
@platform(android)
fn prog_name() *const char {
    return unsafe getprogname();
}
// The last component of the executed file's path (the kernel's AT_EXECFN): glibc's
// `program_invocation_short_name` needs _GNU_SOURCE.
@platform(linux)
fn prog_name() *const char {
    let p = unsafe getauxval(AT_EXECFN);
    if p == 0 {
        return "?";
    }
    let mut k = unsafe c_strlen(p as *const char);
    while k > 0 && unsafe *((p + k - 1) as *const u8) != b'/' {
        k -= 1;
    }
    return (p + k) as *const char;
}

@platform(macos | ios | linux | android)
fn diag_dump(_sig: i32) {
    unsafe DIAG_FD = unsafe c_open(DIAG_PATH, O_WRONLY | O_APPEND | O_CREAT, 0o644);
    if unsafe DIAG_FD < 0 {
        return;
    }
    diag_say("\n--- process ");
    diag_num((unsafe c_getpid()) as u64);
    diag_say(" ");
    diag_say(prog_name());
    diag_say(": the stack of every thread\n");
    diag_stack(0);
    diag_threads();
    unsafe c_close(DIAG_FD);
    unsafe DIAG_FD = -1;
}

// Install the dump when SC_TEST_DIAG names a file: at startup, and again by the test runner once it has
// set the variable in a test's process.
@platform(macos | ios | linux | android)
@export("__sc_diag_install")
fn diag_install() {
    let p = unsafe c_getenv("SC_TEST_DIAG");
    if p == null || (unsafe p[0]) as u8 == 0 {
        return;
    }
    // A block of the C allocator, never released: the handler may run until the process ends.
    let n = unsafe c_strlen(p);
    let copy = (unsafe c_malloc(n + 1)) as *mut char;
    if copy == null {
        return;
    }
    unsafe c_memcpy(copy, p, n + 1);
    unsafe DIAG_PATH = copy;
    diag_warm();
    let mut sa = unsafe zeroed::<sigaction>();
    unsafe sigemptyset(&mut sa.sa_mask);
    sa.sa_flags = SA_RESTART;
    sa.handler = diag_stack;
    unsafe c_sigaction(SIGUSR2, &sa, null);
    sa.handler = diag_dump;
    unsafe c_sigaction(SIGURG, &sa, null);
}
@platform(windows | wasm)
@export("__sc_diag_install")
fn diag_install() {}

// The first backtrace loads the unwinder, which allocates: never in a handler.
@platform(macos | ios | linux)
fn diag_warm() {
    let mut f = [null as *mut void; 1];
    unsafe backtrace(&mut f[0], 1);
}
@platform(android)
fn diag_warm() {}

// ---- startup ------------------------------------------------------------------------------------------

// Before main: the overflow and illegal-instruction reports (and on Windows binary standard streams), and
// the test-timeout dump. wasm has neither.
@platform(!wasm)
fn boot() {
    stk_boot();
    diag_install();
}

// The init-array entry of the platform's executable format: the loader calls it before `main`.
@platform(macos | ios)
@unsafe(link_section = "__DATA,__mod_init_func,mod_init_funcs")
static mut INIT_ENTRY: fn() = boot;
@platform(linux | android)
@unsafe(link_section = ".init_array")
static mut INIT_ENTRY: fn() = boot;
@platform(windows)
@unsafe(link_section = ".CRT$XCU")
static mut INIT_ENTRY: fn() = boot;
