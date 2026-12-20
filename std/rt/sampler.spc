// In-process statistical CPU sampler for `-fsample-profile` (`build_system::manifest::CG_SAMPLE_PROFILE`).
// Loaded only in `-fsample-profile` builds (`Package::rt_sampler`). `main` calls `__sc_sp_init` at startup
// and registers `__sc_sp_dump` with `atexit`. Inactive (zero threads, zero allocations) unless
// `$SC_SAMPLE_PROFILE` is set.
//
// Platform strategies (all unprivileged, zero external tools):
// - macOS/iOS: background pthread sampling sibling `TH_STATE_RUNNING` Mach threads via `thread_suspend` ->
//   `thread_get_state` -> stack-bounded FP walk into a stack-local buffer -> `thread_resume`, then folding
//   into a flat hash table strictly outside the suspended window (no locks or allocations while suspended).
// - Linux/Android: `setitimer(ITIMER_PROF)` + async-signal-safe `SIGPROF` handler walking `ucontext_t` PC
//   and FP chain into a pre-allocated lock-free sample slab, folded at exit.
// - Windows: background Win32 thread walking sibling threads via `SuspendThread` -> `GetThreadContext` ->
//   FP walk -> `ResumeThread`.
// - WASM: no-op stubs.
import stdio;
import stdlib;
@platform(macos | ios | linux | android)
import unistd;

const MAX_DEPTH: usize = 32;
const RELAXED: i32 = 0;
const ACQUIRE: i32 = 1;
const RELEASE: i32 = 2;

const INIT_CAP: usize = 8192;
const MAX_CAP: usize = 131072;
const MAX_MAIN_SYMS: usize = 4096;
const MAX_EXT_SYMS: usize = 8192;
const SEEN_CAP: usize = 65536;

// One deduplicated call stack (`pcs[0]` is leaf PC, `pcs[1..depth]` are caller return-site PCs).
struct StackSlot {
    hash: u64,
    count: u64,
    depth: u32,
    _pad: u32,
    pcs: [u64; 32],
}

extern "C" {
    @import("__sc_atomic_load_i32")
    fn atomic_load_i32(p: *const i32, mo: i32) i32;
    @import("__sc_atomic_store_i32")
    fn atomic_store_i32(p: *mut i32, v: i32, mo: i32);
    @import("__sc_atomic_cas_i32")
    fn atomic_cas_i32(p: *mut i32, expected: i32, desired: i32, weak: bool, so: i32, fo: i32) bool;
    @import("__sc_atomic_load_usize")
    fn atomic_load_usize(p: *const usize, mo: i32) usize;
    @import("__sc_atomic_store_usize")
    fn atomic_store_usize(p: *mut usize, v: usize, mo: i32);
    @import("__sc_atomic_cas_usize")
    fn atomic_cas_usize(p: *mut usize, expected: usize, desired: usize, weak: bool, so: i32, fo: i32) bool;
}

// Raw C allocator so sampler tables bypass the leak tracker.
extern "C" "stdlib.h" {
    @import("malloc")
    fn c_malloc(n: usize) *mut void;
    @import("calloc")
    fn c_calloc(count: usize, n: usize) *mut void;
    @import("free")
    fn c_free(p: *mut void);
}

static mut SP_ACTIVE: i32 = 0;
static mut SP_STOP: i32 = 0;
static mut SP_PID: u32 = 0;
static mut SP_HZ: u64 = 999;
static mut SP_MAX_DEPTH: usize = 32;
static mut SP_SLOTS: *mut StackSlot = null;
static mut SP_CAP: usize = 0;
static mut SP_USED: usize = 0;
static mut SP_TOTAL: u64 = 0;

// ---- Hash table for deduplicated stacks (caller owns single-writer access) ----

fn sp_table_init() bool {
    let p = (unsafe c_calloc(INIT_CAP, sizeof(StackSlot))) as *mut StackSlot;
    if p == null {
        return false;
    }
    unsafe SP_SLOTS = p;
    unsafe SP_CAP = INIT_CAP;
    unsafe SP_USED = 0;
    unsafe SP_TOTAL = 0;
    return true;
}

@platform(macos | ios | linux | android | windows)
const fn sp_hash_stack(pcs: *const u64, depth: usize) u64 {
    let mut h: u64 = 14695981039346656037u64;
    for i in 0..depth {
        let v = unsafe *(pcs + i);
        h = (h ^ v).wrapping_mul(1099511628211u64);
    }
    h = (h ^ depth as u64).wrapping_mul(1099511628211u64);
    return if h == 0 {
        1u64
    } else {
        h
    };
}

@platform(macos | ios | linux | android | windows)
fn sp_table_grow() {
    let old_cap = unsafe SP_CAP;
    if old_cap >= MAX_CAP {
        return;
    }
    let new_cap = old_cap * 2;
    let np = (unsafe c_calloc(new_cap, sizeof(StackSlot))) as *mut StackSlot;
    if np == null {
        return;
    }
    let old = unsafe SP_SLOTS;
    let mask = new_cap - 1;
    for i in 0..old_cap {
        let src = unsafe (old + i);
        let h = unsafe (*src).hash;
        if h == 0 {
            continue;
        }
        let mut idx = h as usize & mask;
        for _ in 0..new_cap {
            let dst = unsafe (np + idx);
            if unsafe (*dst).hash == 0 {
                unsafe {
                    *dst = *src;
                }
                break;
            }
            idx = idx + 1 & mask;
        }
    }
    unsafe c_free(old);
    unsafe SP_SLOTS = np;
    unsafe SP_CAP = new_cap;
}

@platform(macos | ios | linux | android | windows)
fn sp_record_stack(pcs: *const u64, depth: usize) {
    if depth == 0 || unsafe SP_SLOTS == null {
        return;
    }
    let d = if depth > MAX_DEPTH {
        MAX_DEPTH
    } else {
        depth
    };
    if unsafe {
        SP_USED * 2 >= SP_CAP && SP_CAP < MAX_CAP
    } {
        sp_table_grow();
    }
    let cap = unsafe SP_CAP;
    let slots = unsafe SP_SLOTS;
    let h = sp_hash_stack(pcs, d);
    let mask = cap - 1;
    let mut idx = h as usize & mask;
    for _ in 0..cap {
        let sl = unsafe (slots + idx);
        let sh = unsafe (*sl).hash;
        if sh == 0 {
            unsafe (*sl).hash = h;
            unsafe (*sl).count = 1;
            unsafe (*sl).depth = d as u32;
            for k in 0..d {
                unsafe {
                    (*sl).pcs[k] = *(pcs + k);
                }
            }
            unsafe SP_USED += 1;
            unsafe SP_TOTAL += 1;
            return;
        }
        if sh == h && (unsafe (*sl).depth) as usize == d {
            let mut eq = true;
            for k in 0..d {
                if unsafe {
                    (*sl).pcs[k] != *(pcs + k)
                } {
                    eq = false;
                    break;
                }
            }
            if eq {
                unsafe (*sl).count += 1;
                unsafe SP_TOTAL += 1;
                return;
            }
        }
        idx = idx + 1 & mask;
    }
}

// ---- PAC stripping ----

@platform(macos | ios)
@arch(aarch64)
fn strip_pac(addr: u64) u64 {
    return addr & 0x0000_7fff_ffff_ffffu64;
}

@platform(linux | android)
@arch(aarch64)
fn strip_pac(addr: u64) u64 {
    return addr & 0x0000_ffff_ffff_ffffu64;
}

@platform(macos | ios | linux | android)
@arch(x86_64)
fn strip_pac(addr: u64) u64 {
    return addr;
}

// ---- Platform: macOS / iOS (Mach thread sampling) ----

@platform(macos | ios)
extern "C" "time.h" {
    struct timespec {
        pub tv_sec: i64,
        pub tv_nsec: isize,
    }
    fn nanosleep(req: *const timespec, rem: *mut timespec) i32;
}

@platform(macos | ios)
extern "C" {
    static mut mach_task_self_: u32;
    fn mach_thread_self() u32;
    fn task_threads(task: u32, list: *mut *mut u32, n: *mut u32) i32;
    fn mach_port_deallocate(task: u32, name: u32) i32;
    fn vm_deallocate(task: u32, addr: usize, size: usize) i32;
    fn thread_suspend(th: u32) i32;
    fn thread_resume(th: u32) i32;
    fn thread_info(th: u32, flavor: i32, out: *mut u32, count: *mut u32) i32;
    fn thread_get_state(th: u32, flavor: i32, state: *mut u32, count: *mut u32) i32;
    fn _dyld_get_image_vmaddr_slide(idx: u32) isize;
    fn pthread_create(t: *mut usize, attr: *const void, entry: fn(*mut void) *mut void, arg: *mut void) i32;
    fn pthread_join(t: usize, ret: *mut *mut void) i32;
    fn pthread_from_mach_thread_np(port: u32) usize;
    fn pthread_get_stackaddr_np(t: usize) *mut void;
    fn pthread_get_stacksize_np(t: usize) usize;
}

@platform(macos | ios)
const MACH_THREAD_BASIC_INFO: i32 = 3;
@platform(macos | ios)
const MACH_THREAD_BASIC_INFO_COUNT: u32 = 10;
@platform(macos | ios)
const MACH_TH_STATE_RUNNING: i32 = 1;

@platform(macos | ios)
static mut MAC_THREAD: usize = 0;

@platform(macos | ios)
@arch(aarch64)
fn mac_get_regs(th: u32, pc: &mut u64, fp: &mut usize, sp: &mut usize, lr: &mut u64) bool {
    let mut st: [u64; 34] = [0; 34];
    let mut cnt: u32 = 68;
    if unsafe thread_get_state(th, 6, ((&mut st[0]) as *mut u64) as *mut u32, &mut cnt) != 0 {
        return false;
    }
    *fp = strip_pac(st[29]) as usize;
    *lr = strip_pac(st[30]);
    *sp = st[31] as usize;
    *pc = strip_pac(st[32]);
    return true;
}

@platform(macos | ios)
@arch(x86_64)
fn mac_get_regs(th: u32, pc: &mut u64, fp: &mut usize, sp: &mut usize, lr: &mut u64) bool {
    let mut st: [u64; 21] = [0; 21];
    let mut cnt: u32 = 42;
    if unsafe thread_get_state(th, 4, ((&mut st[0]) as *mut u64) as *mut u32, &mut cnt) != 0 {
        return false;
    }
    *fp = st[6] as usize;
    *sp = st[7] as usize;
    *pc = st[16];
    *lr = 0;
    return true;
}

@platform(macos | ios)
fn mac_walk_frames(pc: u64, mut fp: usize, sp: usize, lr: u64, slo: usize, shi: usize, max_d: usize, out: *mut u64) usize {
    let mut d: usize = 0;
    if pc >= 0x10000 {
        unsafe *(out + d) = pc;
        d += 1;
    }
    if d >= max_d {
        return d;
    }
    // Safe readable stack window: full pthread stack if `sp` is inside it, else the current 4 KiB
    // mapped page of `sp` (handles coroutine stacks without crossing guard pages).
    let wlo = sp;
    let whi = if shi > slo && sp >= slo && sp < shi {
        shi
    } else {
        (sp & ~4095usize).wrapping_add(4096)
    };
    // On aarch64, a leaf function may not push `(fp, lr)`; include `lr - 1` if it differs from the
    // return address stored at `*(fp + 8)`.
    if lr >= 0x10000 {
        let mut saved_ra: u64 = 0;
        if fp >= wlo && fp + 16 <= whi && (fp & 7) == 0 {
            saved_ra = strip_pac(unsafe *((fp + 8) as *const u64));
        }
        if lr != saved_ra {
            unsafe *(out + d) = lr - 1;
            d += 1;
        }
    }
    while d < max_d && fp >= wlo && fp + 16 <= whi && (fp & 7) == 0 {
        let next_fp = strip_pac(unsafe *(fp as *const u64)) as usize;
        let ra = strip_pac(unsafe *((fp + 8) as *const u64));
        if ra < 0x10000 {
            break;
        }
        unsafe *(out + d) = ra - 1;
        d += 1;
        if next_fp <= fp {
            break;
        }
        fp = next_fp;
    }
    return d;
}

@platform(macos | ios)
fn mac_sampler_main(_arg: *mut void) *mut void {
    let task = unsafe mach_task_self_;
    let self_th = unsafe mach_thread_self();
    let hz = unsafe SP_HZ;
    let max_d = unsafe SP_MAX_DEPTH;
    let period_ns: isize = (1000000000u64 / hz) as isize;
    let mut first = true;
    let mut frames: [u64; 32] = [0; 32];

    while unsafe atomic_load_i32(&SP_STOP, ACQUIRE) == 0 {
        let ns = if first {
            first = false;
            period_ns / 2
        } else {
            period_ns
        };
        let req = timespec { tv_sec: (ns / 1000000000) as i64, tv_nsec: ns % 1000000000 };
        let _ = unsafe nanosleep(&req, null);
        if unsafe atomic_load_i32(&SP_STOP, ACQUIRE) != 0 {
            break;
        }
        let mut list: *mut u32 = null;
        let mut nth: u32 = 0;
        if unsafe task_threads(task, &mut list, &mut nth) != 0 || list == null {
            continue;
        }
        for i in 0..nth as usize {
            let th = unsafe *(list + i);
            if th == self_th {
                let _ = unsafe mach_port_deallocate(task, th);
                continue;
            }
            let mut info: [i32; 10] = [0; 10];
            let mut ic: u32 = MACH_THREAD_BASIC_INFO_COUNT;
            let got_info = unsafe thread_info(
                th,
                MACH_THREAD_BASIC_INFO,
                ((&mut info[0]) as *mut i32) as *mut u32,
                &mut ic,
            ) == 0;
            // `info[6]` is `run_state` at byte offset 24 of `thread_basic_info_data_t`.
            if !got_info || info[6] != MACH_TH_STATE_RUNNING {
                let _ = unsafe mach_port_deallocate(task, th);
                continue;
            }
            let pt = unsafe pthread_from_mach_thread_np(th);
            let mut slo: usize = 0;
            let mut shi: usize = 0;
            if pt != 0 {
                let hi = (unsafe pthread_get_stackaddr_np(pt)) as usize;
                let sz = unsafe pthread_get_stacksize_np(pt);
                if hi > sz {
                    slo = hi - sz;
                    shi = hi;
                }
            }
            // Suspended window: zero locks, zero heap allocations, zero I/O.
            let mut depth: usize = 0;
            if unsafe thread_suspend(th) == 0 {
                let mut pc: u64 = 0;
                let mut fp: usize = 0;
                let mut sp: usize = 0;
                let mut lr: u64 = 0;
                if mac_get_regs(th, &mut pc, &mut fp, &mut sp, &mut lr) {
                    depth = mac_walk_frames(pc, fp, sp, lr, slo, shi, max_d, &mut frames[0]);
                }
                let _ = unsafe thread_resume(th);
            }
            let _ = unsafe mach_port_deallocate(task, th);
            if depth > 0 {
                sp_record_stack(&frames[0], depth);
            }
        }
        let _ = unsafe vm_deallocate(task, list as usize, nth as usize * sizeof(u32));
    }
    let _ = unsafe mach_port_deallocate(task, self_th);
    return null;
}

@platform(macos | ios)
fn platform_start() bool {
    let mut t: usize = 0;
    if unsafe pthread_create(&mut t, null, mac_sampler_main, null) != 0 {
        return false;
    }
    unsafe MAC_THREAD = t;
    return true;
}

@platform(macos | ios)
fn platform_stop() {
    let t = unsafe MAC_THREAD;
    if t != 0 {
        unsafe MAC_THREAD = 0;
        let _ = unsafe pthread_join(t, null);
    }
}

@platform(macos | ios)
fn image_slide() u64 {
    return (unsafe _dyld_get_image_vmaddr_slide(0)) as u64;
}

// ---- Platform: Linux / Android (SIGPROF + ITIMER_PROF into lock-free slab) ----

@platform(linux | android)
const LINUX_SLAB_CAP: usize = 65536;
@platform(linux | android)
const SIGPROF: i32 = 27;
@platform(linux | android)
const ITIMER_PROF: i32 = 2;
@platform(linux | android)
const SA_SIGINFO: i32 = 4;
@platform(linux | android)
const SA_RESTART: i32 = 0x10000000;

@platform(linux | android)
struct RawSample {
    depth: u32,
    _pad: u32,
    pcs: [u64; 32],
}

@platform(linux | android)
struct Timeval {
    tv_sec: i64,
    tv_usec: i64,
}

@platform(linux | android)
struct Itimerval {
    it_interval: Timeval,
    it_value: Timeval,
}

@platform(linux | android)
struct LinuxSigset {
    val: [u64; 16],
}

@platform(linux | android)
struct LinuxSigaction {
    sa_sigaction: fn(i32, *mut void, *mut void),
    sa_mask: LinuxSigset,
    sa_flags: i32,
    sa_restorer: *mut void,
}

@platform(linux | android)
struct DlPhdrInfo {
    dlpi_addr: usize,
    dlpi_name: *const char,
    dlpi_phdr: *const void,
    dlpi_phnum: u16,
}

@platform(linux | android)
extern "C" {
    @import("sigaction")
    fn linux_sigaction(sig: i32, act: *const LinuxSigaction, old: *mut LinuxSigaction) i32;
    fn setitimer(which: i32, val: *const Itimerval, old: *mut Itimerval) i32;
    fn dl_iterate_phdr(cb: fn(*mut DlPhdrInfo, usize, *mut void) i32, data: *mut void) i32;
}

@platform(linux | android)
static mut LINUX_SLAB: *mut RawSample = null;
@platform(linux | android)
static mut LINUX_SLAB_LEN: usize = 0;
@platform(linux | android)
static mut LINUX_IN_HANDLER: i32 = 0;
@platform(linux | android)
static mut LINUX_PREV_SA: LinuxSigaction = LinuxSigaction {
    sa_sigaction: linux_sigprof_noop,
    sa_mask: LinuxSigset { val: [0; 16] },
    sa_flags: 0,
    sa_restorer: null,
};

@platform(linux | android)
fn linux_sigprof_noop(_sig: i32, _si: *mut void, _uc: *mut void) {}

@platform(linux | android)
@arch(x86_64)
fn linux_uc_regs(uc: *const u8, pc: &mut u64, fp: &mut usize, sp: &mut usize, lr: &mut u64) {
    // glibc/musl x86_64 `ucontext_t`: `uc_mcontext.gregs` starts at offset 40;
    // REG_RBP=10 (+120), REG_RSP=15 (+160), REG_RIP=16 (+168).
    *fp = (unsafe *((uc + 120) as *const u64)) as usize;
    *sp = (unsafe *((uc + 160) as *const u64)) as usize;
    *pc = unsafe *((uc + 168) as *const u64);
    *lr = 0;
}

@platform(linux | android)
@arch(aarch64)
fn linux_uc_regs(uc: *const u8, pc: &mut u64, fp: &mut usize, sp: &mut usize, lr: &mut u64) {
    // glibc/musl aarch64 `ucontext_t`: `uc_mcontext` (`sigcontext`) at offset 176;
    // `regs[29]` (fp) at +416, `regs[30]` (lr) at +424, `sp` at +432, `pc` at +440.
    *fp = strip_pac(unsafe *((uc + 416) as *const u64)) as usize;
    *lr = strip_pac(unsafe *((uc + 424) as *const u64));
    *sp = (unsafe *((uc + 432) as *const u64)) as usize;
    *pc = strip_pac(unsafe *((uc + 440) as *const u64));
}

@platform(linux | android)
fn linux_sigprof_handler(_sig: i32, _si: *mut void, uc_raw: *mut void) {
    if unsafe atomic_load_i32(&SP_STOP, ACQUIRE) != 0 || uc_raw == null {
        return;
    }
    let slab = unsafe LINUX_SLAB;
    if slab == null {
        return;
    }
    // Track active handlers via CAS increment so `platform_stop` waits cleanly.
    loop {
        let cur = unsafe atomic_load_i32(&LINUX_IN_HANDLER, ACQUIRE);
        if unsafe atomic_cas_i32(&mut LINUX_IN_HANDLER, cur, cur + 1, false, ACQUIRE, RELAXED) {
            break;
        }
    }
    // Claim one slot atomically.
    let mut slot_idx: usize = LINUX_SLAB_CAP;
    loop {
        let cur = unsafe atomic_load_usize(&LINUX_SLAB_LEN, RELAXED);
        if cur >= LINUX_SLAB_CAP {
            break;
        }
        if unsafe atomic_cas_usize(&mut LINUX_SLAB_LEN, cur, cur + 1, false, ACQUIRE, RELAXED) {
            slot_idx = cur;
            break;
        }
    }
    if slot_idx < LINUX_SLAB_CAP {
        let mut pc: u64 = 0;
        let mut fp: usize = 0;
        let mut sp: usize = 0;
        let mut lr: u64 = 0;
        linux_uc_regs(uc_raw as *const u8, &mut pc, &mut fp, &mut sp, &mut lr);
        let rec = unsafe (slab + slot_idx);
        let max_d = unsafe SP_MAX_DEPTH;
        let mut d: usize = 0;
        if pc >= 0x10000 {
            unsafe (*rec).pcs[d] = pc;
            d += 1;
        }
        // Conservative monotonic frame-pointer walk (each frame delta <= 256 KiB).
        if lr >= 0x10000 && d < max_d {
            let mut saved_ra: u64 = 0;
            if fp >= sp && fp - sp <= 262144 && (fp & 7) == 0 {
                saved_ra = strip_pac(unsafe *((fp + 8) as *const u64));
            }
            if lr != saved_ra {
                unsafe (*rec).pcs[d] = lr - 1;
                d += 1;
            }
        }
        let mut prev_fp = sp;
        while d < max_d && fp >= prev_fp && fp - prev_fp <= 262144 && (fp & 7) == 0 {
            let next_fp = strip_pac(unsafe *(fp as *const u64)) as usize;
            let ra = strip_pac(unsafe *((fp + 8) as *const u64));
            if ra < 0x10000 {
                break;
            }
            unsafe (*rec).pcs[d] = ra - 1;
            d += 1;
            if next_fp <= fp {
                break;
            }
            prev_fp = fp;
            fp = next_fp;
        }
        unsafe (*rec).depth = d as u32;
    }
    loop {
        let cur = unsafe atomic_load_i32(&LINUX_IN_HANDLER, ACQUIRE);
        if unsafe atomic_cas_i32(&mut LINUX_IN_HANDLER, cur, cur - 1, false, RELEASE, RELAXED) {
            break;
        }
    }
}

@platform(linux | android)
fn platform_start() bool {
    let slab = (unsafe c_calloc(LINUX_SLAB_CAP, sizeof(RawSample))) as *mut RawSample;
    if slab == null {
        return false;
    }
    unsafe LINUX_SLAB = slab;
    unsafe atomic_store_usize(&mut LINUX_SLAB_LEN, 0, RELEASE);
    let sa = LinuxSigaction {
        sa_sigaction: linux_sigprof_handler,
        sa_mask: LinuxSigset { val: [0; 16] },
        sa_flags: SA_SIGINFO | SA_RESTART,
        sa_restorer: null,
    };
    if unsafe linux_sigaction(SIGPROF, &sa, &mut LINUX_PREV_SA) != 0 {
        unsafe c_free(slab);
        unsafe LINUX_SLAB = null;
        return false;
    }
    let usec = (1000000u64 / unsafe SP_HZ).max(100) as i64;
    let it = Itimerval {
        it_interval: Timeval { tv_sec: usec / 1000000, tv_usec: usec % 1000000 },
        it_value: Timeval { tv_sec: usec / 1000000, tv_usec: usec % 1000000 },
    };
    if unsafe setitimer(ITIMER_PROF, &it, null) != 0 {
        let _ = unsafe linux_sigaction(SIGPROF, &LINUX_PREV_SA, null);
        unsafe c_free(slab);
        unsafe LINUX_SLAB = null;
        return false;
    }
    return true;
}

@platform(linux | android)
fn platform_stop() {
    let zero = Itimerval { it_interval: Timeval { tv_sec: 0, tv_usec: 0 }, it_value: Timeval { tv_sec: 0, tv_usec: 0 } };
    let _ = unsafe setitimer(ITIMER_PROF, &zero, null);
    let _ = unsafe linux_sigaction(SIGPROF, &LINUX_PREV_SA, null);
    while unsafe atomic_load_i32(&LINUX_IN_HANDLER, ACQUIRE) != 0 {}
    let slab = unsafe LINUX_SLAB;
    if slab != null {
        let n = unsafe atomic_load_usize(&LINUX_SLAB_LEN, ACQUIRE);
        let lim = if n > LINUX_SLAB_CAP {
            LINUX_SLAB_CAP
        } else {
            n
        };
        for i in 0..lim {
            let rec = unsafe (slab + i);
            let d = (unsafe (*rec).depth) as usize;
            if d > 0 {
                sp_record_stack(unsafe &(*rec).pcs[0], d);
            }
        }
        unsafe c_free(slab);
        unsafe LINUX_SLAB = null;
    }
}

@platform(linux | android)
fn linux_phdr_cb(info: *mut DlPhdrInfo, _sz: usize, data: *mut void) i32 {
    let nm = unsafe (*info).dlpi_name;
    if nm == null || unsafe *(nm as *const u8) == 0 {
        unsafe {
            *(data as *mut u64) = (*info).dlpi_addr as u64;
        }
        return 1;
    }
    return 0;
}

@platform(linux | android)
fn image_slide() u64 {
    let mut slide: u64 = 0;
    let _ = unsafe dl_iterate_phdr(linux_phdr_cb, &mut slide);
    return slide;
}

// ---- Platform: Windows (Win32 thread snapshot sampler) ----

@platform(windows)
const TH32CS_SNAPTHREAD: u32 = 4;
@platform(windows)
const THREAD_SUSPEND_RESUME: u32 = 2;
@platform(windows)
const THREAD_GET_CONTEXT: u32 = 8;
@platform(windows)
const THREAD_QUERY_LIMITED_INFORMATION: u32 = 0x0800;
@platform(windows)
const CREATE_WAITABLE_TIMER_HIGH_RESOLUTION: u32 = 0x00000002;
@platform(windows)
const TIMER_ALL_ACCESS: u32 = 0x001F0003;
@platform(windows)
const THREAD_PRIORITY_ABOVE_NORMAL: i32 = 1;
@platform(windows)
const WIN_MAX_THREADS: usize = 64;
@platform(windows)
const CONTEXT_CONTROL_X64: u32 = 0x00100001;
@platform(windows)
const CONTEXT_INTEGER_X64: u32 = 0x00100002;
@platform(windows)
const CONTEXT_CONTROL_ARM64: u32 = 0x00400001;
@platform(windows)
const CONTEXT_INTEGER_ARM64: u32 = 0x00400002;
@platform(windows)
const INVALID_HANDLE: usize = ~0usize;

@platform(windows)
struct ThreadEntry32 {
    dw_size: u32,
    cnt_usage: u32,
    th32_thread_id: u32,
    th32_owner_process_id: u32,
    tp_base_pri: i32,
    tp_delta_pri: i32,
    dw_flags: u32,
}

@platform(windows)
extern "C" {
    fn GetCurrentProcessId() u32;
    fn GetCurrentProcess() *mut void;
    fn GetCurrentThreadId() u32;
    fn GetCurrentThread() *mut void;
    fn DuplicateHandle(
        src_proc: *mut void,
        src_h: *mut void,
        dst_proc: *mut void,
        dst_h: *mut *mut void,
        access: u32,
        inherit: i32,
        options: u32,
    ) i32;
    fn SetThreadPriority(h: *mut void, pri: i32) i32;
    fn GetModuleHandleA(name: *const char) usize;
    fn CreateThread(sa: *mut void, stack: usize, start: fn(*mut void) u32, arg: *mut void, flags: u32, tid: *mut u32) *mut void;
    fn WaitForSingleObject(h: *mut void, ms: u32) u32;
    fn CloseHandle(h: *mut void) i32;
    fn Sleep(ms: u32);
    fn CreateWaitableTimerExW(sa: *mut void, name: *const u16, flags: u32, access: u32) *mut void;
    fn SetWaitableTimer(h: *mut void, due: *const i64, period: i32, comp: *mut void, arg: *mut void, resume: i32) i32;
    fn CreateToolhelp32Snapshot(flags: u32, pid: u32) *mut void;
    fn Thread32First(snap: *mut void, te: *mut ThreadEntry32) i32;
    fn Thread32Next(snap: *mut void, te: *mut ThreadEntry32) i32;
    fn OpenThread(access: u32, inherit: i32, tid: u32) *mut void;
    fn SuspendThread(h: *mut void) u32;
    fn ResumeThread(h: *mut void) u32;
    fn GetThreadContext(h: *mut void, ctx: *mut void) i32;
    fn QueryThreadCycleTime(h: *mut void, cycles: *mut u64) i32;
    fn VirtualQuery(addr: *const void, buf: *mut void, len: usize) usize;
}

@platform(windows)
static mut WIN_THREAD: *mut void = null;
@platform(windows)
static mut WIN_MAIN_HANDLE: *mut void = null;
@platform(windows)
static mut WIN_MAIN_TID: u32 = 0;
@platform(windows)
static mut WIN_READY: i32 = 0;

@platform(windows)
@arch(x86_64)
fn win_get_regs(h: *mut void, pc: &mut u64, fp: &mut usize, sp: &mut usize, lr: &mut u64) bool {
    // 16-byte aligned CONTEXT (1232 bytes): ContextFlags at +48, Rsp at +152, Rbp at +160, Rip at +248.
    let mut buf: [u64; 160] = [0; 160];
    let raw = ((&mut buf[0]) as *mut u64) as *mut u8;
    let pad = 16usize - (raw as usize & 15usize) & 15usize;
    let aligned = unsafe (raw + pad);
    unsafe {
        *((aligned + 48) as *mut u32) = CONTEXT_CONTROL_X64 | CONTEXT_INTEGER_X64;
    }
    if unsafe GetThreadContext(h, aligned) == 0 {
        return false;
    }
    *sp = (unsafe *((aligned + 152) as *const u64)) as usize;
    *fp = (unsafe *((aligned + 160) as *const u64)) as usize;
    *pc = unsafe *((aligned + 248) as *const u64);
    *lr = 0;
    return true;
}

@platform(windows)
@arch(aarch64)
fn win_get_regs(h: *mut void, pc: &mut u64, fp: &mut usize, sp: &mut usize, lr: &mut u64) bool {
    // ARM64 CONTEXT (912 bytes): ContextFlags at +0, X0..X28 at +8, Fp (X29) at +240, Lr (X30) at +248, Sp at +256, Pc at +264.
    let mut buf: [u64; 120] = [0; 120];
    let raw = ((&mut buf[0]) as *mut u64) as *mut u8;
    let pad = 16usize - (raw as usize & 15usize) & 15usize;
    let aligned = unsafe (raw + pad);
    unsafe {
        *(aligned as *mut u32) = CONTEXT_CONTROL_ARM64 | CONTEXT_INTEGER_ARM64;
    }
    if unsafe GetThreadContext(h, aligned) == 0 {
        return false;
    }
    *fp = (unsafe *((aligned + 240) as *const u64)) as usize;
    *lr = unsafe *((aligned + 248) as *const u64);
    *sp = (unsafe *((aligned + 256) as *const u64)) as usize;
    *pc = unsafe *((aligned + 264) as *const u64);
    return true;
}

@platform(windows)
fn win_refresh_threads(
    my_pid: u32,
    my_tid: u32,
    tids: &mut [u32; 64],
    handles: &mut [*mut void; 64],
    cycles: &mut [u64; 64],
    count: &mut usize,
) {
    let snap = unsafe CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0);
    if snap as usize == INVALID_HANDLE || snap == null {
        return;
    }
    let mut seen: [u8; 64] = [0; 64];
    let mut te = ThreadEntry32 {
        dw_size: sizeof(ThreadEntry32) as u32,
        cnt_usage: 0,
        th32_thread_id: 0,
        th32_owner_process_id: 0,
        tp_base_pri: 0,
        tp_delta_pri: 0,
        dw_flags: 0,
    };
    let access = THREAD_SUSPEND_RESUME | THREAD_GET_CONTEXT | THREAD_QUERY_LIMITED_INFORMATION;
    if unsafe Thread32First(snap, &mut te) != 0 {
        loop {
            if te.th32_owner_process_id == my_pid && te.th32_thread_id != my_tid {
                let mut found: usize = WIN_MAX_THREADS;
                for i in 0..*count {
                    if tids[i] == te.th32_thread_id {
                        seen[i] = 1;
                        found = i;
                        break;
                    }
                }
                if found == WIN_MAX_THREADS && *count < WIN_MAX_THREADS {
                    let th = unsafe OpenThread(access, 0, te.th32_thread_id);
                    if th != null {
                        let mut cyc: u64 = 0;
                        let _ = unsafe QueryThreadCycleTime(th, &mut cyc);
                        let idx = *count;
                        tids[idx] = te.th32_thread_id;
                        handles[idx] = th;
                        cycles[idx] = cyc;
                        seen[idx] = 1;
                        *count = idx + 1;
                    }
                }
            }
            te.dw_size = sizeof(ThreadEntry32) as u32;
            if unsafe Thread32Next(snap, &mut te) == 0 {
                break;
            }
        }
    }
    let _ = unsafe CloseHandle(snap);
    // Drop handles for threads that exited since the last snapshot.
    let mut i: usize = 0;
    while i < *count {
        if seen[i] == 0 {
            let _ = unsafe CloseHandle(handles[i]);
            let last = *count - 1;
            tids[i] = tids[last];
            handles[i] = handles[last];
            cycles[i] = cycles[last];
            seen[i] = seen[last];
            handles[last] = null;
            *count = last;
        } else {
            i += 1;
        }
    }
}

@platform(windows)
fn win_sampler_main(_arg: *mut void) u32 {
    let _ = unsafe SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_ABOVE_NORMAL);
    let my_pid = unsafe GetCurrentProcessId();
    let my_tid = unsafe GetCurrentThreadId();
    let hz = unsafe SP_HZ;
    let max_d = unsafe SP_MAX_DEPTH;
    let ms = (1000u64 / hz).max(1) as u32;
    // High-resolution waitable timer (~0.5-1 ms on Win10 1803+) avoids the 15.6 ms `Sleep(1)` tick.
    let timer = unsafe CreateWaitableTimerExW(null, null, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);
    let period_100ns: i64 = -((10000000u64 / hz).max(1000) as i64);
    let mut frames: [u64; 32] = [0; 32];
    let mut tids: [u32; 64] = [0; 64];
    let mut handles: [*mut void; 64] = [null as *mut void; 64];
    let mut cycles: [u64; 64] = [0; 64];
    let mut nthreads: usize = 0;

    // Seed the main thread immediately from `WIN_MAIN_HANDLE` (duplicated in `platform_start`)
    // without waiting on a slow system-wide `CreateToolhelp32Snapshot` before sampling begins.
    let main_h = unsafe WIN_MAIN_HANDLE;
    if main_h != null {
        unsafe WIN_MAIN_HANDLE = null;
        let mut cyc: u64 = 0;
        let _ = unsafe QueryThreadCycleTime(main_h, &mut cyc);
        tids[0] = unsafe WIN_MAIN_TID;
        handles[0] = main_h;
        cycles[0] = cyc;
        nthreads = 1;
    }
    unsafe atomic_store_i32(&mut WIN_READY, 1, RELEASE);

    let mut first = true;
    let mut tick: u32 = 0;
    while unsafe atomic_load_i32(&SP_STOP, ACQUIRE) == 0 {
        if timer != null {
            let due = if first {
                first = false;
                period_100ns / 2
            } else {
                period_100ns
            };
            if unsafe SetWaitableTimer(timer, &due, 0, null, null, 0) != 0 {
                let _ = unsafe WaitForSingleObject(timer, 100);
            } else {
                unsafe Sleep(ms);
            }
        } else {
            unsafe Sleep(ms);
        }
        if unsafe atomic_load_i32(&SP_STOP, ACQUIRE) != 0 {
            break;
        }
        tick += 1;
        if nthreads == 0 || (tick & 15) == 0 {
            win_refresh_threads(my_pid, my_tid, &mut tids, &mut handles, &mut cycles, &mut nthreads);
        }
        let mut ti: usize = 0;
        while ti < nthreads {
            let th = handles[ti];
            let mut depth: usize = 0;
            let mut alive = true;
            if unsafe SuspendThread(th) != 0xFFFFFFFFu32 {
                // After `SuspendThread`, Windows has flushed the thread's `CycleTime`; require
                // >= 50,000 retired cycles (~15 us) so idle thread-pool workers woken only by
                // suspend/resume APC overhead are skipped.
                let mut cyc: u64 = 0;
                let has_cyc = unsafe QueryThreadCycleTime(th, &mut cyc) != 0;
                let active = !has_cyc || cyc.wrapping_sub(cycles[ti]) >= 50000;
                if has_cyc {
                    cycles[ti] = cyc;
                }
                if active {
                    let mut pc: u64 = 0;
                    let mut fp: usize = 0;
                    let mut sp: usize = 0;
                    let mut lr: u64 = 0;
                    if win_get_regs(th, &mut pc, &mut fp, &mut sp, &mut lr) {
                        if pc >= 0x10000 {
                            frames[0] = pc;
                            depth = 1;
                        }
                        // Query committed stack region containing `sp` (`MEMORY_BASIC_INFORMATION`: 48 bytes
                        // on 64-bit Windows) so walking a non-FP frame cannot read past StackBase.
                        let mut mbi: [u64; 6] = [0; 6];
                        let mut whi = sp;
                        if sp >= 0x10000 && unsafe VirtualQuery(sp as *const void, (&mut mbi[0]) as *mut u64, 48) >= 48 {
                            let base = mbi[0] as usize;
                            let rsize = mbi[3] as usize;
                            let state = (mbi[4] & 0xffffffffu64) as u32;
                            let prot = (mbi[4] >> 32) as u32;
                            if state == 0x1000u32 && (prot & 0x101u32) == 0 {
                                whi = base.wrapping_add(rsize);
                            }
                        }
                        if lr >= 0x10000 && depth < max_d {
                            let mut saved_ra: u64 = 0;
                            if fp >= sp && fp + 16 <= whi && (fp & 7) == 0 {
                                saved_ra = unsafe *((fp + 8) as *const u64);
                            }
                            if lr != saved_ra {
                                frames[depth] = lr - 1;
                                depth += 1;
                            }
                        }
                        let mut prev_fp = sp;
                        while depth < max_d && fp >= prev_fp && fp + 16 <= whi && fp - prev_fp <= 262144 && (fp & 7) == 0 {
                            let next_fp = unsafe *(fp as *const usize);
                            let ra = unsafe *((fp + 8) as *const u64);
                            if ra < 0x10000 {
                                break;
                            }
                            frames[depth] = ra - 1;
                            depth += 1;
                            if next_fp <= fp {
                                break;
                            }
                            prev_fp = fp;
                            fp = next_fp;
                        }
                    }
                }
                let _ = unsafe ResumeThread(th);
            } else {
                alive = false;
            }
            if depth > 0 {
                sp_record_stack(&frames[0], depth);
            }
            if !alive {
                let _ = unsafe CloseHandle(th);
                let last = nthreads - 1;
                tids[ti] = tids[last];
                handles[ti] = handles[last];
                cycles[ti] = cycles[last];
                handles[last] = null;
                nthreads = last;
            } else {
                ti += 1;
            }
        }
    }
    for i in 0..nthreads {
        if handles[i] != null {
            let _ = unsafe CloseHandle(handles[i]);
        }
    }
    if timer != null {
        let _ = unsafe CloseHandle(timer);
    }
    return 0;
}

@platform(windows)
fn platform_start() bool {
    let access = THREAD_SUSPEND_RESUME | THREAD_GET_CONTEXT | THREAD_QUERY_LIMITED_INFORMATION;
    let mut main_h: *mut void = null;
    let proc = unsafe GetCurrentProcess();
    if unsafe DuplicateHandle(proc, GetCurrentThread(), proc, &mut main_h, access, 0, 0) != 0 {
        let main_tid = unsafe GetCurrentThreadId();
        unsafe WIN_MAIN_HANDLE = main_h;
        unsafe WIN_MAIN_TID = main_tid;
    } else {
        unsafe WIN_MAIN_HANDLE = null;
        unsafe WIN_MAIN_TID = 0;
    }
    unsafe atomic_store_i32(&mut WIN_READY, 0, RELEASE);
    let mut tid: u32 = 0;
    let h = unsafe CreateThread(null, 0, win_sampler_main, null, 0, &mut tid);
    if h == null {
        let mh = unsafe WIN_MAIN_HANDLE;
        if mh != null {
            unsafe WIN_MAIN_HANDLE = null;
            let _ = unsafe CloseHandle(mh);
        }
        return false;
    }
    let _ = unsafe SetThreadPriority(h, THREAD_PRIORITY_ABOVE_NORMAL);
    unsafe WIN_THREAD = h;
    // Wait briefly so the sampler thread is scheduled and holding `main`'s handle before short
    // user workloads begin (prevents 0-sample runs under heavy CPU contention).
    for i in 0..100 {
        if unsafe atomic_load_i32(&WIN_READY, ACQUIRE) != 0 {
            break;
        }
        unsafe Sleep(
            if i < 16 {
                0
            } else {
                1
            },
        );
    }
    return true;
}

@platform(windows)
fn platform_stop() {
    let h = unsafe WIN_THREAD;
    if h != null {
        unsafe WIN_THREAD = null;
        let _ = unsafe WaitForSingleObject(h, 5000);
        let _ = unsafe CloseHandle(h);
    }
}

@platform(windows)
fn image_slide() u64 {
    return (unsafe GetModuleHandleA(null)) as u64;
}

// ---- Platform: WASM (no-op stubs) ----

@platform(wasm)
fn platform_start() bool {
    return false;
}

@platform(wasm)
fn platform_stop() {}

@platform(wasm)
fn image_slide() u64 {
    return 0;
}

// ---- External / offline symbol lookup (`dladdr`) at dump time ----

@platform(macos | ios | linux | android)
struct DlInfo {
    dli_fname: *const char,
    dli_fbase: *mut void,
    dli_sname: *const char,
    dli_saddr: *mut void,
}

@platform(macos | ios | linux | android)
extern "C" {
    fn dladdr(addr: *const void, info: *mut DlInfo) i32;
}

@platform(macos | ios | linux | android)
fn main_image_base() *mut void {
    let mut di = DlInfo { dli_fname: null, dli_fbase: null, dli_sname: null, dli_saddr: null };
    if unsafe dladdr(&SP_ACTIVE, &mut di) != 0 {
        return di.dli_fbase;
    }
    return null;
}

@platform(windows | wasm)
fn main_image_base() *mut void {
    return null;
}

@platform(macos | ios | linux | android)
fn emit_dladdr_sym(out: &mut String, pc: u64, main_base: *mut void, main_n: &mut usize, ext_n: &mut usize) {
    let mut di = DlInfo { dli_fname: null, dli_fbase: null, dli_sname: null, dli_saddr: null };
    if unsafe dladdr(pc as *const void, &mut di) != 0 && di.dli_sname != null {
        let is_main = main_base != null && di.dli_fbase == main_base;
        if is_main {
            if *main_n >= MAX_MAIN_SYMS {
                return;
            }
            *main_n += 1;
        } else {
            if *ext_n >= MAX_EXT_SYMS {
                return;
            }
            *ext_n += 1;
        }
        let sname = unsafe str::from_cstr(di.dli_sname);
        if sname.len() != 0 {
            out.push_str("SYM ");
            push_hex_u64(out, pc);
            out.push_byte(b' ');
            push_hex_u64(out, di.dli_saddr as u64);
            out.push_byte(b' ');
            out.push_str(sname);
            out.push_byte(b'\n');
        }
    }
}

@platform(windows | wasm)
fn emit_dladdr_sym(_out: &mut String, _pc: u64, _main_base: *mut void, _main_n: &mut usize, _ext_n: &mut usize) {}

// ---- Shared helpers & entry points ----

fn push_hex_u64(out: &mut String, mut v: u64) {
    if v == 0 {
        out.push_byte(b'0');
        return;
    }
    let digits = "0123456789abcdef";
    let mut buf: [u8; 16] = [0; 16];
    let mut n: usize = 0;
    while v != 0 && n < 16 {
        buf[n] = digits.byte_at((v & 15) as usize);
        v = v >> 4;
        n += 1;
    }
    while n > 0 {
        n -= 1;
        out.push_byte(buf[n]);
    }
}

fn parse_env_u64(var: str, def: u64, lo: u64, hi: u64) u64 {
    let p = stdlib::getenv(var);
    if p == null {
        return def;
    }
    let s = unsafe str::from_cstr(p);
    if s.len() == 0 {
        return def;
    }
    let mut v: u64 = 0;
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if c < b'0' || c > b'9' {
            return def;
        }
        v = v.saturating_mul(10).saturating_add(c - b'0');
    }
    if v < lo {
        return lo;
    }
    if v > hi {
        return hi;
    }
    return v;
}

@platform(macos | ios | linux | android)
fn process_id() u32 {
    return unistd::getpid() as u32;
}

@platform(windows)
fn process_id() u32 {
    return unsafe GetCurrentProcessId();
}

@platform(wasm)
fn process_id() u32 {
    return 0;
}

fn write_profile_file(var: str, text: &String) {
    let v = stdlib::getenv(var);
    if v == null {
        return;
    }
    let tmpl = unsafe str::from_cstr(v);
    if tmpl.len() == 0 {
        return;
    }
    let mut path = String::new();
    let mut i: usize = 0;
    while i < tmpl.len() {
        if tmpl.byte_at(i) == b'%' && i + 1 < tmpl.len() && tmpl.byte_at(i + 1) == b'p' {
            path.format_into("{}", process_id());
            i += 2;
        } else {
            path.push_byte(tmpl.byte_at(i));
            i += 1;
        }
    }
    let f = stdio::fopen(&path, "wb");
    if f == null {
        return;
    }
    let _ = unsafe stdio::fwrite(text.as_str().ptr(), 1, text.len(), f);
    let _ = unsafe stdio::fclose(f);
}

/// Start the statistical CPU sampler if `$SC_SAMPLE_PROFILE` is set.
@export("__sc_sp_init")
pub fn init() {
    let env_p = stdlib::getenv("SC_SAMPLE_PROFILE");
    if env_p == null {
        return;
    }
    let s = unsafe str::from_cstr(env_p);
    if s.len() == 0 {
        return;
    }
    if !unsafe atomic_cas_i32(&mut SP_ACTIVE, 0, 1, false, ACQUIRE, RELAXED) {
        return;
    }
    unsafe SP_PID = process_id();
    unsafe SP_HZ = parse_env_u64("SC_SAMPLE_HZ", 999, 10, 10000);
    unsafe SP_MAX_DEPTH = parse_env_u64("SC_SAMPLE_MAX_DEPTH", 32, 1, 32) as usize;
    unsafe atomic_store_i32(&mut SP_STOP, 0, RELEASE);
    if !sp_table_init() {
        unsafe atomic_store_i32(&mut SP_ACTIVE, 0, RELEASE);
        return;
    }
    if !platform_start() {
        unsafe {
            c_free(SP_SLOTS);
            SP_SLOTS = null;
            SP_CAP = 0;
            atomic_store_i32(&mut SP_ACTIVE, 0, RELEASE);
        }
    }
}

/// Stop the sampler, symbolize external/unique PCs via `dladdr`, and write the sample profile to
/// `$SC_SAMPLE_PROFILE`.
@export("__sc_sp_dump")
pub fn dump() {
    if unsafe atomic_load_i32(&SP_ACTIVE, ACQUIRE) == 0 {
        return;
    }
    // A forked child never started its own sampler thread; do not join or clobber the parent's file.
    if process_id() != unsafe SP_PID {
        return;
    }
    if !unsafe atomic_cas_i32(&mut SP_ACTIVE, 1, 0, false, ACQUIRE, RELAXED) {
        return;
    }
    unsafe atomic_store_i32(&mut SP_STOP, 1, RELEASE);
    platform_stop();

    let slots = unsafe SP_SLOTS;
    let cap = unsafe SP_CAP;
    if slots == null || cap == 0 {
        return;
    }

    let mut out = String::new();
    out.push_str("SC_SAMPLE_PROFILE 1\n");
    out.format_into("HZ {}\n", unsafe SP_HZ);
    out.push_str("SLIDE ");
    push_hex_u64(&mut out, image_slide());
    out.push_byte(b'\n');
    out.format_into("TOTAL {}\n", unsafe SP_TOTAL);

    // Emit deduplicated `SYM` fallback entries for unique PCs. External/libc symbols have their
    // own budget so large binaries never crowd out `malloc`/`memmove`/syscall frames.
    let main_base = main_image_base();
    let seen = (unsafe c_calloc(SEEN_CAP, sizeof(u64))) as *mut u64;
    if seen != null {
        let mut main_n: usize = 0;
        let mut ext_n: usize = 0;
        let mut seen_n: usize = 0;
        let smask = SEEN_CAP - 1;
        for i in 0..cap {
            if main_n >= MAX_MAIN_SYMS && ext_n >= MAX_EXT_SYMS || seen_n * 2 >= SEEN_CAP {
                break;
            }
            let sl = unsafe (slots + i);
            if unsafe (*sl).hash == 0 {
                continue;
            }
            let d = (unsafe (*sl).depth) as usize;
            for k in 0..d {
                if main_n >= MAX_MAIN_SYMS && ext_n >= MAX_EXT_SYMS || seen_n * 2 >= SEEN_CAP {
                    break;
                }
                let pc = unsafe (*sl).pcs[k];
                if pc == 0 {
                    continue;
                }
                let mut idx = (pc.wrapping_mul(11400714819323198485u64) >> 48) as usize & smask;
                for _ in 0..SEEN_CAP {
                    let cur = unsafe *(seen + idx);
                    if cur == 0 {
                        unsafe *(seen + idx) = pc;
                        seen_n += 1;
                        emit_dladdr_sym(&mut out, pc, main_base, &mut main_n, &mut ext_n);
                        break;
                    }
                    if cur == pc {
                        break;
                    }
                    idx = idx + 1 & smask;
                }
            }
        }
        unsafe c_free(seen);
    }

    // Emit aggregated call stacks.
    for i in 0..cap {
        let sl = unsafe (slots + i);
        if unsafe (*sl).hash == 0 || unsafe (*sl).count == 0 {
            continue;
        }
        let d = (unsafe (*sl).depth) as usize;
        if d == 0 {
            continue;
        }
        out.format_into("STACK {}", unsafe (*sl).count);
        for k in 0..d {
            out.push_byte(b' ');
            push_hex_u64(&mut out, unsafe (*sl).pcs[k]);
        }
        out.push_byte(b'\n');
    }

    write_profile_file("SC_SAMPLE_PROFILE", &out);
    unsafe c_free(slots);
    unsafe SP_SLOTS = null;
    unsafe SP_CAP = 0;
    unsafe SP_USED = 0;
}
