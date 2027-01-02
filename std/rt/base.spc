// Core language runtime linked into every Super-C binary: trap/panic handlers (`__sc_panic`,
// `__sc_assert_fail`), coroutine preemption/cancellation hooks, reflection registry, slab allocator
// and allocation/leak tracker, stack-overflow/signal diagnostics, and test-timeout stack dumps.
// Allocates directly through raw C/OS memory APIs and imports no std modules to keep binaries lean.

import std::rt::base_slab as *;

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

@platform(!windows)
fn put_bytes(p: *const u8, n: usize) {
    unsafe c_write(2, p, n);
}
@platform(windows)
fn put_bytes(p: *const u8, n: usize) {
    unsafe c_write(2, p, n as u32);
}

fn put(s: *const char) {
    put_bytes(s as *const u8, unsafe c_strlen(s));
}

fn put_dec(v: u64) {
    let mut b = [0u8; 24];
    let n = dec_text(&mut b, v);
    put_bytes(&b[24 - n], n);
}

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

const fn hex_digit(d: u8) u8 {
    if d < 10 {
        return b'0' + d;
    }
    return b'a' + (d - 10);
}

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

@noreturn
fn die() {
    unsafe c_fflush(null);
    unsafe c_abort();
}

@thread_local
static mut TASK_ID: u64 = 0;

@export("__sc_set_task_id")
fn set_task_id(id: u64) {
    unsafe TASK_ID = id;
}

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

fn trap_head(prefix: *const char) {
    put(prefix);
    let id = unsafe TASK_ID;
    if id != 0 {
        put("[task ");
        put_dec(id);
        put("] ");
    }
}

@export("__sc_panic")
@noreturn
@cold
fn trap(m: *const char) {
    trap_head("super-c: ");
    put(m);
    put("\n");
    die();
}

@export("__sc_panic_str")
@noreturn
@cold
fn trap_str(p: *const u8, n: usize) {
    trap_head("panic: ");
    put_bytes(p, n);
    put("\n");
    die();
}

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
        let mut f: f64 = 0.0;
        unsafe c_memcpy(&mut f, &v, 8);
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

@export("__sc_trap_order")
@noreturn
@cold
fn trap_order() {
    trap("invalid memory order");
}

@export("__sc_zst_ptrdiff")
@noreturn
@cold
fn zst_ptrdiff() {
    trap("pointer distance on a zero-sized element type");
}

static mut PRE_HOOK: usize = 0;
static mut CANCEL_HOOK: usize = 0;

@export("__sc_set_preempt_hook")
fn set_preempt_hook(f: fn()) {
    unsafe atomic_store_usize(&mut PRE_HOOK, f as usize, RELAXED);
}

@export("__sc_set_cancel_hook")
fn set_cancel_hook(f: fn() i32) {
    unsafe atomic_store_usize(&mut CANCEL_HOOK, f as usize, RELAXED);
}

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

// Reinterprets POSIX signal handler function pointers as `usize` for `sigaction` comparisons.
@platform(macos | ios | linux | android)
union HandlerBits {
    pub f: fn(i32),
    pub info: fn(i32, *mut void, *mut void),
    pub n: usize,
}

@platform(macos | ios)
const SI_ADDR_AT: usize = 24;
@platform(linux | android)
const SI_ADDR_AT: usize = 16;
const SI_CODE_AT: usize = 8;
@platform(macos | ios)
const UC_MCONTEXT_AT: usize = 48;
@platform(macos | ios)
@arch(aarch64)
const MC_SP_AT: usize = 264;
@platform(macos | ios)
@arch(x86_64)
const MC_SP_AT: usize = 72;
@platform(linux | android)
@arch(x86_64)
const UC_SP_AT: usize = 160;
@platform(linux | android)
@arch(aarch64)
const UC_SP_AT: usize = 432;

@platform(macos | ios | linux | android)
const STK_MAGIC: u64 = 0x31544b535f4353;
@platform(macos | ios | linux | android)
const STK_NEAR: usize = 128 << 10;
@platform(macos | ios | linux | android)
const STK_SLACK: usize = 64 << 10;
@platform(macos | ios)
const STK_ALT_MIN: usize = 131072;
@platform(linux | android)
const STK_ALT_MIN: usize = 65536;
@platform(macos | ios | linux | android)
const STK_CACHE: usize = 64;

// Per-thread cached OS stack bounds read inside async-signal-safe SIGSEGV/SIGBUS handlers.
@platform(macos | ios | linux | android)
struct StkRec {
    // Set to `STK_MAGIC` once `lo`/`hi` are populated; zero means uninitialized.
    pub magic: u64,
    // Low (guard-adjacent) and high (base) virtual addresses of the thread stack.
    pub lo: usize,
    pub hi: usize,
    // Non-zero when this record belongs to the process main thread.
    pub main: u64,
}

@platform(!wasm)
static mut STK_TASK: usize = 0;
@platform(macos | ios | linux | android)
static mut STK_ON: i32 = 0;
@platform(macos | ios | linux | android)
static mut STK_ALT: usize = 0;
@platform(macos | ios | linux | android)
static mut STK_PREV_SEGV: sigaction = unset_action();
@platform(macos | ios | linux | android)
static mut STK_PREV_BUS: sigaction = unset_action();
@platform(macos | ios | linux | android)
static mut ILL_PREV: sigaction = unset_action();

@platform(macos | ios | linux | android)
const fn unset_action() sigaction {
    let mut a = unsafe zeroed::<sigaction>();
    a.handler = sig_unset;
    return a;
}

@platform(macos | ios | linux | android)
const fn sig_unset(_sig: i32) {}
@platform(macos | ios | linux | android)
@thread_local
static mut STK_MINE: *mut void = null;
@platform(macos | ios | linux | android)
static mut STK_CACHED: [usize; 64] = [0usize; 64];

@platform(!wasm)
@export("__sc_stack_task_size")
fn stack_task_size(bytes: usize) {
    unsafe atomic_store_usize(&mut STK_TASK, bytes, RELAXED);
}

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

@platform(macos | ios)
fn stk_bounds(_main: bool) (usize, usize) {
    let t = unsafe pthread_self();
    let hi = (unsafe pthread_get_stackaddr_np(t)) as usize;
    return (hi - unsafe pthread_get_stacksize_np(t), hi);
}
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
        let overflow = if own || sp == 0 {
            guard || own && near && a >= floor && a < hi
        } else {
            near
        };
        if overflow {
            let mut b = [0u8; 256];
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

@platform(macos | ios | linux | android)
fn stk_arm(lo0: usize, hi0: usize, main: bool) *mut void {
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

@platform(macos | ios | linux | android)
@export("__sc_stack_arm")
fn stack_arm(lo: usize, hi: usize) *mut void {
    return stk_arm(lo, hi, false);
}

@platform(macos | ios | linux | android)
@export("__sc_stack_disarm")
fn stack_disarm(alt: *mut void) {
    let ss = stack_t { ss_sp: null, ss_size: unsafe STK_ALT, ss_flags: SS_DISABLE };
    unsafe sigaltstack(&ss, null);
    stk_give(alt);
}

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
        unsafe c_sigaction(SIGBUS, &sa, &mut STK_PREV_BUS);
    }
    unsafe atomic_store_i32(&mut STK_ON, 1, RELEASE);
    stk_arm(0, 0, true);
}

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

// Converts a Super-C handler function pointer into Win32 `PVECTORED_EXCEPTION_HANDLER`.
@platform(windows)
union VehBits {
    pub f: fn(*mut EXCEPTION_POINTERS) i32,
    pub h: PVECTORED_EXCEPTION_HANDLER,
}

@platform(windows)
static mut STK_MAIN_ID: u32 = 0;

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
    return 0;
}

@platform(windows)
@export("__sc_stack_arm")
fn stack_arm(_lo: usize, _hi: usize) *mut void {
    let mut g: u32 = 16384;
    unsafe SetThreadStackGuarantee(&mut g);
    return null;
}

@platform(windows)
@export("__sc_stack_disarm")
fn stack_disarm(_alt: *mut void) {}

@platform(windows)
extern "C" "io.h" {
    fn _setmode(fd: i32, mode: i32) i32;
}
@platform(windows)
extern "C" "fcntl.h" {
    @import("_O_BINARY")
    const O_BINARY: i32;
}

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

// One tracked heap allocation (or tombstone/empty slot) in a leak-checker shard table.
struct LkEnt {
    // Allocation pointer; `null` marks empty and `LK_TOMB` marks a deleted slot.
    pub ptr: *mut void,
    // Return address captured at the allocation or free call site.
    pub site: *mut void,
    pub size: usize,
    // Epoch counter active when allocated, used by scoped leak snapshots.
    pub epoch: u32,
    // Non-zero if allocated through an aligned entry point (must match aligned free).
    pub aligned: u32,
}

const LK_EPOCHS: usize = 8;
const LK_SHARDS: usize = 64;
const LK_SHARD_BITS: usize = 6;
const LK_FREED_HISTORY: usize = 32;
static_assert(LK_SHARDS == 1 << LK_SHARD_BITS, "the shard bits match the power-of-two shard count");

const LK_NONE: LkEnt = LkEnt { ptr: null, site: null, size: 0, epoch: 0, aligned: 0 };

// One of 64 spinlock-protected shards partitioning the `SC_LEAK_CHECK` allocation table.
// Also retains a 32-entry ring buffer of recent frees for double-free/UAF diagnostics.
struct LkShard {
    pub tab: *mut LkEnt,
    pub cap: usize,
    pub live: usize,
    pub bytes: usize,
    // Count of detected double-free or realloc-of-freed-pointer violations.
    pub dbl: usize,
    pub alloc_n: usize,
    pub alloc_bytes: usize,
    // Circular history of recently freed pointers for diagnostic reporting.
    pub freed: [LkEnt; 32],
    pub freed_next: usize,
    pub freed_count: usize,
    // Atomic spinlock guarding all fields of this shard.
    pub lock: i32,
}

static mut LK_TABLE: usize = 0;
const LK_MODE_MASK: i32 = 3;
const LK_HELD_BIT: i32 = 4;
static mut LK_STATE: i32 = 0;
static mut LK_EPOCH: u32 = 0;
@thread_local
static mut LK_BT_OFF: i32 = 0;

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

const fn lk_hash(p: *const void) usize {
    let mut x = p as usize >> 4;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

fn lk_made() bool {
    if unsafe atomic_load_usize(&mut LK_TABLE, ACQUIRE) != 0 {
        return true;
    }
    let t = lk_table_new(LK_SHARDS * sizeof(LkShard));
    if t == null {
        return false;
    }
    if !unsafe atomic_cas_usize(&mut LK_TABLE, 0, t as usize, false, RELEASE, RELAXED) {
        lk_table_free(t, LK_SHARDS * sizeof(LkShard));
    }
    return true;
}

fn lk_made_shards() usize {
    if unsafe atomic_load_usize(&mut LK_TABLE, ACQUIRE) == 0 {
        return 0;
    }
    return LK_SHARDS;
}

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

fn lk_remember_free(s: *mut LkShard, entry: LkEnt, site: *mut void) {
    unsafe {
        if (*s).freed_count == LK_FREED_HISTORY {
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

@export("sc_lk_bt_pause")
fn lk_bt_pause() {
    unsafe LK_BT_OFF += 1;
}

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
@platform(android | wasm)
fn lk_site_print(site: *mut void) {
    if site == null {
        return;
    }
    put("    ");
    put_hex(site as u64);
    put("\n");
}

fn lk_fatal_stop() {
    if lk_get() == 3 {
        die();
    }
}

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
    let mut vbytes: usize = 0;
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
    lk_set(1);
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
        unsafe c_fflush(null);
        unsafe c_exit_now(23);
    }
}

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
        st = 1;
    }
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

@always_inline
fn lk_on() bool {
    let mut cur = lk_get();
    if cur == 0 {
        cur = lk_init();
    }
    return cur >= 2 && unsafe atomic_load_usize(&mut LK_TABLE, ACQUIRE) != 0;
}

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

@export("sc_lk_report_now")
fn lk_report_now() {
    if lk_on() {
        lk_report();
    }
}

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

@export("sc_lk_epoch_set")
fn lk_epoch_set(e: u32) {
    unsafe atomic_store_u32(&mut LK_EPOCH, e, RELAXED);
}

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

const LK_STATS_WORDS: usize = 2 + 2 * LK_EPOCHS;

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
        slab_alloc_fast(n)
    } else if !lk_held() && n <= MED_MAX_BLOCK {
        slab_med_alloc(n, 16)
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
            return large_calloc(total);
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
            return large_calloc(total);
        }
        return c_calloc(count, n);
    }
    if lk_get() == 1 {
        return c_calloc(count, n);
    }
    let site = return_address();
    let p = if !lk_held() && count != 0 && n != 0 && n <= ~0usize / count && count * n > MED_MAX_BLOCK {
        large_calloc(count * n)
    } else {
        c_calloc(count, n)
    };
    if p != null {
        lk_track(p, count * n, site, 0);
    }
    return p;
}

@noinline
@cold
unsafe fn lk_aligned_alloc_slow(n: usize, align: usize, site: *mut void) *mut void {
    let track = lk_on();
    let p = if !lk_held() && align <= SLAB_MAX_ALIGN && n <= SLAB_ALIGN_MAX_BLOCK {
        slab_alloc_aligned_fast(n, align)
    } else if !lk_held() && align <= SLAB_SIZE && n <= MED_MAX_BLOCK {
        slab_med_alloc(n, align)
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
@platform(!windows)
fn aligned_block(n: usize, align: usize) *mut void {
    if n > ~0usize - align {
        return null;
    }
    return unsafe c_aligned_alloc(align, n + align - 1 & ~(align - 1));
}

// Cold reallocation path used when leak tracking is active or fast-path slab realloc
// cannot handle `p`. Detects realloc-of-freed pointers under `SC_LEAK_CHECK`, dispatches
// across slab/medium/large/libc allocators, and updates shard tracking metadata atomically.
@noinline
@cold
unsafe fn lk_realloc_slow(p: *mut void, n: usize, site: *mut void) *mut void {
    let track = lk_on();
    let use_slab = !lk_held() && n <= SLAB_MAX_BLOCK;
    let use_med = !lk_held() && n > SLAB_MAX_BLOCK && n <= MED_MAX_BLOCK;
    let use_large = !lk_held() && n > MED_MAX_BLOCK;
    if p == null {
        let q = if use_slab {
            slab_alloc_fast(n)
        } else if use_med {
            slab_med_alloc(n, 16)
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
    // Check live table and recent-free ring buffer to catch realloc-after-free.
    let mut held: *mut LkShard = null;
    let mut old: *mut LkEnt = null;
    if track {
        held = lk_shard_for(p);
        lk_acquire(held);
    }
    if track && lk_get() >= 2 {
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
    // Allocate the replacement block and copy preserved prefix bytes.
    let q = if old != null {
        let fresh = if use_slab {
            slab_alloc_fast(n)
        } else if use_med {
            slab_med_alloc(n, 16)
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
    // Retire the old tracking entry and insert `q` into its destination shard.
    if q != null && track && lk_get() >= 2 {
        let e = lk_capture(q, n, site);
        if old != null {
            let consumed = *old;
            (*held).bytes -= consumed.size;
            (*held).live -= 1;
            lk_erase(held, old);
            lk_remember_free(held, consumed, site);
            let next = lk_shard_for(q);
            if next != held {
                lk_release(held);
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
            skip = true;
        } else {
            let freed = lk_find_freed(s, p);
            if freed != null {
                snap = unsafe *freed;
                dbl = true;
                skip = true;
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

@export("sc_lk_trim")
fn lk_trim() {
    slab_trim();
}

@export("sc_lk_decommit_tail")
fn lk_decommit_tail(p: *mut void, keep_bytes: usize, cap_bytes: usize) {
    large_decommit_tail(p, keep_bytes, cap_bytes);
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
        slab_trim_check(heap);
        slab_lock(unsafe &mut (*heap).cache_lock);
        let e = unsafe (*heap).empty_head;
        if e != null {
            unsafe (*heap).empty_head = unsafe (*e).next;
            unsafe (*heap).empty_n -= 1;
            slab_unlock(unsafe &mut (*heap).cache_lock);
            slab_arena_cache_add(heap, (unsafe (*(*e).arena).base) as usize);
            let p = e as *mut void;
            unsafe *(p as *mut usize + 1) = 0;
            return p;
        }
        slab_unlock(unsafe &mut (*heap).cache_lock);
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
        slab_lock(unsafe &mut (*heap).cache_lock);
        let p = unsafe (*heap).med_head;
        if likely(p != null) {
            unsafe (*heap).med_head = unsafe *(p as *mut *mut void);
            unsafe (*heap).med_n -= 1;
            slab_unlock(unsafe &mut (*heap).cache_lock);
            unsafe *(p as *mut usize + 1) = 0;
            return p;
        }
        slab_unlock(unsafe &mut (*heap).cache_lock);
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
        slab_lock(unsafe &mut (*h).cache_lock);
        unsafe *(p as *mut *mut void) = unsafe (*h).med_head;
        unsafe (*h).med_head = p;
        let mn = unsafe (*h).med_n + 1;
        if likely(mn <= HEAP_MED_MAX) {
            unsafe (*h).med_n = mn;
            slab_unlock(unsafe &mut (*h).cache_lock);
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
        slab_unlock(unsafe &mut (*h).cache_lock);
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
        (p as usize & SLAB_MASK) == 0 && (heap != null && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE && unsafe (*heap).arena_gen == unsafe atomic_load_usize(
            &SLAB_UNMAP_GEN.val,
            ACQUIRE,
        ) || slab_is_ours(p)),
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
    slab_trim_check(heap);
    if unsafe atomic_load_usize(&(*heap).delayed_free, RELAXED) != 0 {
        slab_drain_delayed(heap);
    }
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
        slab_active_remove(heap, k, s);
        unsafe (*s).state = SLAB_FULL;
        unsafe (*s).used |= SLAB_FULL_FLAG;
        slab_list_push(unsafe &mut (*heap).full[k], s);
        if !unsafe atomic_cas_usize(&mut (*s).remote_free, RS_NORMAL, RS_DELAYED, false, ACQ_REL, RELAXED) {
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
    slab_lock(unsafe &mut (*heap).cache_lock);
    let mut s = unsafe (*heap).empty_head;
    if s != null {
        unsafe (*heap).empty_head = unsafe (*s).next;
        unsafe (*heap).empty_n -= 1;
        slab_unlock(unsafe &mut (*heap).cache_lock);
        slab_init_class(s, heap, k);
        slab_active_push(heap, k, s);
        return slab_take_from(s);
    }
    slab_unlock(unsafe &mut (*heap).cache_lock);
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
@always_inline
fn slab_is_ours_fast(p: *const void) bool {
    let heap = slab_heap_get();
    if likely(
        heap != null && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE && unsafe (*heap).arena_gen == unsafe atomic_load_usize(
            &SLAB_UNMAP_GEN.val,
            ACQUIRE,
        ),
    ) {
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
        let g = unsafe atomic_load_usize(&SLAB_UNMAP_GEN.val, ACQUIRE);
        if unlikely(unsafe (*heap).arena_gen != g) {
            slab_arena_cache_invalidate(heap, g);
        } else {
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

@platform(macos | ios | linux | android | windows)
@always_inline
fn slab_free_small_fast(p: *mut void) {
    let heap = slab_heap_get();
    if likely(
        heap != null && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE && unsafe (*heap).arena_gen == unsafe atomic_load_usize(
            &SLAB_UNMAP_GEN.val,
            ACQUIRE,
        ),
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
        heap != null && (p as usize & SLAB_MASK) != 0 && (p as usize).wrapping_sub(unsafe (*heap).arena_bases[0]) < ARENA_SIZE && unsafe (*heap).arena_gen == unsafe atomic_load_usize(
            &SLAB_UNMAP_GEN.val,
            ACQUIRE,
        ),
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
fn slab_trim_heap_caches(h: *mut ScHeap, flush_remote: bool) {
    slab_lock(unsafe &mut (*h).cache_lock);
    let mut rs: *mut ScSlab = null;
    let mut rh: *mut void = null;
    let mut rt: *mut void = null;
    let mut rc: u32 = 0;
    if flush_remote {
        rs = unsafe (*h).remote_slab;
        rh = unsafe (*h).remote_head;
        rt = unsafe (*h).remote_tail;
        rc = unsafe (*h).remote_cnt;
        if rs != null {
            unsafe {
                (*h).remote_slab = null;
                (*h).remote_head = null;
                (*h).remote_tail = null;
                (*h).remote_cnt = 0;
            }
        }
    }
    let m = unsafe (*h).med_head;
    unsafe (*h).med_head = null;
    unsafe (*h).med_n = 0;
    let mut e = unsafe (*h).empty_head;
    unsafe (*h).empty_head = null;
    unsafe (*h).empty_n = 0;
    slab_unlock(unsafe &mut (*h).cache_lock);
    if rs != null {
        slab_remote_free_batch(rs, rh, rt, rc);
    }
    if m != null {
        slab_med_release_batch(m, false);
    }
    while e != null {
        let next = unsafe (*e).next;
        slab_decommit_now(e);
        e = next;
    }
}

@platform(macos | ios | linux | android | windows)
@noinline
fn slab_trim_local(heap: *mut ScHeap) {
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
    unsafe (*heap).peak_slabs = unsafe (*heap).live_slabs;
    slab_trim_heap_caches(heap, false);
}

@platform(macos | ios | linux | android | windows)
fn slab_trim_check(heap: *mut ScHeap) {
    let te = unsafe atomic_load_usize(&SLAB_TRIM_EPOCH, ACQUIRE);
    if unlikely(unsafe (*heap).trim_epoch != te) {
        unsafe (*heap).trim_epoch = te;
        slab_trim_local(heap);
    }
}

@platform(macos | ios | linux | android | windows)
fn slab_trim() {
    let mut te = unsafe atomic_load_usize(&SLAB_TRIM_EPOCH, RELAXED);
    loop {
        if unsafe atomic_cas_usize(&mut SLAB_TRIM_EPOCH, te, te.wrapping_add(1), false, ACQ_REL, RELAXED) {
            te = te.wrapping_add(1);
            break;
        }
        te = unsafe atomic_load_usize(&SLAB_TRIM_EPOCH, RELAXED);
    }
    let self_heap = unsafe SLAB_HEAP;
    let mut h = addr_mut::<ScHeap>(unsafe atomic_load_usize(&SLAB_ALL_HEAPS, ACQUIRE));
    while h != null {
        if h != self_heap {
            slab_trim_heap_caches(h, true);
        }
        h = unsafe (*h).next_all;
    }
    slab_drain_retired();
    if self_heap != null {
        unsafe (*self_heap).trim_epoch = te;
        slab_trim_local(self_heap);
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

@platform(macos | ios)
const LARGE_PAGE: usize = 16384;
@platform(linux | android | windows)
const LARGE_PAGE: usize = 4096;

// Open-addressed hash entry tracking one direct OS-mapped allocation (`> MED_MAX_BLOCK`).
// Protected by `LARGE_LOCK`; `ptr == null` marks empty and `ptr == LARGE_TOMB_PTR` marks a tombstone.
@platform(macos | ios | linux | android | windows)
struct LargeEnt {
    ptr: *mut void,
    // Page-rounded virtual mapping size passed to `munmap`/`VirtualFree`.
    map_len: usize,
    // Original caller-requested byte size for `realloc` copy bounds.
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
    let r = unsafe mmap(p, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
    if r as isize == -1 {
        unsafe madvise(p, len, MADV_FREE_REUSABLE);
    }
}

@platform(linux | android)
fn large_os_decommit_range(p: *mut void, len: usize) {
    unsafe madvise(p, len, MADV_DONTNEED);
}

@platform(windows)
fn large_os_decommit_range(p: *mut void, len: usize) {
    let _ = unsafe VirtualAlloc(p, len, 0x00080000u32, PAGE_READWRITE);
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

@platform(macos | ios | linux | android | windows)
fn large_calloc(n: usize) *mut void {
    return large_alloc(n, 16);
}

@platform(wasm)
fn large_calloc(n: usize) *mut void {
    return unsafe c_calloc(1, n);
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

@platform(macos | ios | linux | android | windows)
fn slab_fork_child_reset() {
    slab_core_fork_child_reset();
    unsafe LARGE_LOCK = 0;
}

@platform(wasm)
fn slab_fork_child_reset() {}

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
@platform(macos | ios)
extern "C" "crt_externs.h" {
    fn _NSGetProgname() *mut *mut char;
}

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
@platform(linux | android)
@arch(wasm32)
const SYS_GETTID: isize = -1;
@platform(linux | android)
@arch(wasm32)
const SYS_TGKILL: isize = -1;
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

@platform(macos | ios | linux | android)
@export("__sc_diag_install")
fn diag_install() {
    let p = unsafe c_getenv("SC_TEST_DIAG");
    if p == null || (unsafe p[0]) as u8 == 0 {
        return;
    }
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

@platform(macos | ios | linux)
fn diag_warm() {
    let mut f = [null as *mut void; 1];
    unsafe backtrace(&mut f[0], 1);
}
@platform(android)
fn diag_warm() {}

@platform(!wasm)
fn boot() {
    stk_boot();
    diag_install();
}

@platform(macos | ios)
@unsafe(link_section = "__DATA,__mod_init_func,mod_init_funcs")
static mut INIT_ENTRY: fn() = boot;
@platform(linux | android)
@unsafe(link_section = ".init_array")
static mut INIT_ENTRY: fn() = boot;
@platform(windows)
@unsafe(link_section = ".CRT$XCU")
static mut INIT_ENTRY: fn() = boot;
