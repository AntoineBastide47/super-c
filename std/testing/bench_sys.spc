// Platform-neutral OS glue for `std::testing::bench`: hardware cycles, instructions, CPU time,
// malloc-family allocation accounting, resident memory, CPU identity, fork/wait, and sink barrier.
// Every metric pairs with an explicit availability check so unavailable counters are never
// misreported as zero work. All public entrypoints are `unsafe` FFI/runtime primitives.
import stdlib;
import stdio;
import atomic;
@platform(macos | ios | linux | android)
import unistd;
@platform(linux | android)
import errno;
@platform(linux | android)
import fcntl;
@platform(linux | android)
import filesystem;
@platform(wasm)
import time;
import std::mem::ptr;
import std::platform::process;

const RELAXED: i32 = 0;
const ACQUIRE: i32 = 1;
const RELEASE: i32 = 2;

/// [`sc_bs_cycles_scope`] bit: counts every thread of the process rather than only the caller.
pub const CYC_ALL: i32 = 1;
/// [`sc_bs_cycles_scope`] bit: includes kernel-mode cycles in addition to user mode.
pub const CYC_KERNEL: i32 = 2;
/// [`sc_bs_cycles_scope`] bit: counts threads that existed before the first counter query.
pub const CYC_EXISTING: i32 = 4;

/// Return cumulative CPU cycles covered by [`sc_bs_cycles_scope`] (`0` when unavailable).
///
/// Safety: caller must not race initialization with thread spawning on platforms using per-thread counters.
@platform(windows)
pub unsafe fn sc_bs_cycles() i64 {
    let mut c: u64 = 0;
    if QueryProcessCycleTime(GetCurrentProcess(), &mut c) == 0 {
        return 0;
    }
    return c as i64;
}

/// Return a [`CYC_ALL`]/[`CYC_KERNEL`]/[`CYC_EXISTING`] bitmask describing cycle coverage, or `0` if unavailable.
///
/// Safety: first call should occur before spawning worker pools on platforms that open per-thread PMU events.
@platform(windows)
pub unsafe fn sc_bs_cycles_scope() i32 {
    return CYC_ALL | CYC_KERNEL | CYC_EXISTING;
}

/// Return cumulative CPU cycles covered by [`sc_bs_cycles_scope`] (`0` on WebAssembly).
///
/// Safety: always returns `0` on `wasm`.
@platform(wasm)
pub unsafe fn sc_bs_cycles() i64 {
    return 0;
}

/// Return cycle counter coverage bitmask (`0` on WebAssembly).
///
/// Safety: always returns `0` on `wasm`.
@platform(wasm)
pub unsafe fn sc_bs_cycles_scope() i32 {
    return 0;
}

/// Return cumulative process CPU cycles from `proc_pid_rusage` (`0` when unavailable).
///
/// Safety: FFI call into Darwin process accounting.
@platform(macos | ios)
pub unsafe fn sc_bs_cycles() i64 {
    return mac_cycles().max(0);
}

@platform(macos | ios)
static mut MAC_SCOPE: i32 = -1;

/// Return cycle counter coverage bitmask (`0` if `proc_pid_rusage` cycles do not advance, e.g. in VMs).
///
/// Safety: probes `proc_pid_rusage` once via a dependent multiply loop and caches the result atomically.
@platform(macos | ios)
pub unsafe fn sc_bs_cycles_scope() i32 {
    let s0 = atomic::load_i32(&MAC_SCOPE, ACQUIRE);
    if s0 >= 0 {
        return s0;
    }
    let c0 = mac_cycles();
    let mut s: i32 = 0;
    if c0 >= 0 {
        // VMs can return a frozen rusage cycle counter; require >= 1 cycle per dependent multiply step.
        let steps: i64 = 200000;
        let mut x: u64 = 1;
        for i in 0..steps {
            x = x.wrapping_mul(6364136223846793005u64).wrapping_add(i as u64);
            sc_bs_sink(x);
        }
        if mac_cycles() - c0 >= steps {
            s = CYC_ALL | CYC_KERNEL | CYC_EXISTING;
        }
    }
    atomic::store_i32(&mut MAC_SCOPE, s, RELEASE);
    return s;
}

@platform(macos | ios)
fn mac_cycles() i64 {
    let mut ri = unsafe zeroed::<RusageInfoV4>();
    if !rusage_info(unistd::getpid(), &mut ri) {
        return -1;
    }
    return ri.ri_cycles as i64;
}

/// Return cumulative CPU cycles across all opened Linux `perf_event` descriptors (`0` when unavailable).
///
/// Safety: first call must not race another caller; initialize via [`sc_bs_cycles_scope`] before spawning threads.
@platform(linux | android)
pub unsafe fn sc_bs_cycles() i64 {
    if sc_bs_cycles_scope() == 0 {
        return 0;
    }
    let mut total: i64 = 0;
    for i in 0..PERF_NFD {
        let mut v: i64 = 0;
        if unistd::read(PERF_FDS[i as usize], (&mut v) as *mut i64, 8) != 8 {
            return 0;
        }
        total = total.wrapping_add(v);
    }
    return total;
}

/// Open inherited Linux `PERF_COUNT_HW_CPU_CYCLES` events per live thread and return `CYC_*` scope (`0` if unavailable).
///
/// Safety: the first call mutates process-global `PERF_FDS`/`PERF_SCOPE` unsynchronized and must run on `main` before thread creation.
@platform(linux | android)
pub unsafe fn sc_bs_cycles_scope() i32 {
    if PERF_SCOPE < 0 {
        PERF_SCOPE = perf_open();
    }
    return PERF_SCOPE;
}

/// Return cumulative retired instructions, or `-1` on platforms without hardware instruction counters.
///
/// Safety: always returns `-1` on this target.
@platform(windows | wasm | macos | ios)
pub unsafe fn sc_bs_instructions() i64 {
    return -1;
}

/// Return cumulative retired instructions via Linux `PERF_COUNT_HW_INSTRUCTIONS`, or `-1` when unavailable.
///
/// Safety: the first call mutates process-global `PERF_INSN_*` unsynchronized and must not race concurrent calls.
@platform(linux | android)
pub unsafe fn sc_bs_instructions() i64 {
    if PERF_INSN_STATE < 0 {
        PERF_INSN_STATE = perf_open_insn();
    }
    if PERF_INSN_STATE == 0 {
        return -1;
    }
    let mut total: i64 = 0;
    for i in 0..PERF_INSN_NFD {
        let mut v: i64 = 0;
        if unistd::read(PERF_INSN_FDS[i as usize], (&mut v) as *mut i64, 8) != 8 {
            return -1;
        }
        total = total.wrapping_add(v);
    }
    return total;
}

@platform(linux | android)
const PERF_MAX_EVENTS: i32 = 256;
@platform(linux | android)
static mut PERF_FDS: [i32; 256] = [0; 256];
@platform(linux | android)
static mut PERF_NFD: i32 = 0;
@platform(linux | android)
static mut PERF_SCOPE: i32 = -1;
@platform(linux | android)
static mut PERF_INSN_FDS: [i32; 256] = [0; 256];
@platform(linux | android)
static mut PERF_INSN_NFD: i32 = 0;
@platform(linux | android)
static mut PERF_INSN_STATE: i32 = -1;

// Matches kernel `struct perf_event_attr` version 0 (64 bytes, checked by `PERF_ATTR_SIZE_VER0`).
@platform(linux | android)
struct PerfAttr {
    pub kind: u32,
    pub size: u32,
    pub config: u64,
    pub sample_period: u64,
    pub sample_type: u64,
    pub read_format: u64,
    pub flags: u64,
    pub wakeup_events: u32,
    pub bp_type: u32,
    pub config1: u64,
}

@platform(linux | android)
const PERF_INHERIT: u64 = 1 << 1;
@platform(linux | android)
const PERF_EXCLUDE_KERNEL: u64 = 1 << 5;
@platform(linux | android)
const PERF_EXCLUDE_HV: u64 = 1 << 6;

@platform(linux | android)
extern "C" "linux/perf_event.h" {
    const PERF_TYPE_HARDWARE: u32 = 0;
    const PERF_COUNT_HW_CPU_CYCLES: u64 = 0;
    const PERF_COUNT_HW_INSTRUCTIONS: u64 = 1;
    const PERF_ATTR_SIZE_VER0: u32 = 64;
}

@platform(linux | android)
extern "C" "sys/syscall.h" {
    @arch(x86_64)
    const SYS_perf_event_open: stdlib::c_long = 298;
    @arch(aarch64)
    const SYS_perf_event_open: stdlib::c_long = 241;
}

@platform(linux | android)
extern "C" "errno.h" {
    const EACCES: i32 = 13;
    const EPERM: i32 = 1;
}

@platform(linux | android)
extern "C" {
    fn syscall(number: stdlib::c_long, ...) stdlib::c_long;
}

@platform(linux | android)
extern "C" "dirent.h" {
    struct dirent {
        pub d_ino: u64,
        pub d_off: i64,
        pub d_reclen: u16,
        pub d_type: u8,
        pub d_name: [char; 256],
    }
}

@platform(linux | android)
fn perf_open_one(tid: i32, config: u64, exclude_kernel: bool) i32 {
    static_assert(sizeof(PerfAttr) == PERF_ATTR_SIZE_VER0 as usize, "PerfAttr has the version-0 size");
    let mut flags = PERF_INHERIT | PERF_EXCLUDE_HV;
    if exclude_kernel {
        flags = flags | PERF_EXCLUDE_KERNEL;
    }
    let mut pe = PerfAttr { kind: PERF_TYPE_HARDWARE, size: PERF_ATTR_SIZE_VER0, config: config, flags: flags };
    return (unsafe syscall(SYS_perf_event_open, (&mut pe) as *mut PerfAttr, tid, -1i32, -1i32, 0 as stdlib::c_ulong)) as i32;
}

@platform(linux | android)
fn perf_close_fds(fds: *mut i32, nfd: &mut i32) {
    for i in 0..*nfd {
        unsafe unistd::close(*(fds + i as usize));
    }
    *nfd = 0;
}

@platform(linux | android)
fn perf_close_all() {
    perf_close_fds(&mut unsafe PERF_FDS[0], &mut unsafe PERF_NFD);
    perf_close_fds(&mut unsafe PERF_INSN_FDS[0], &mut unsafe PERF_INSN_NFD);
}

@platform(linux | android)
fn perf_open_events(fds: *mut i32, nfd: &mut i32, config: u64, scope_mode: bool) i32 {
    let path = "/proc/self/task".ptr() as *const char;
    let mut kernel = true;
    let mut all_existing = true;
    let mut d = unsafe filesystem::opendir(path);
    if d == null {
        return 0;
    }
    loop {
        let e = (unsafe filesystem::readdir(d)) as *const dirent;
        if e == null {
            break;
        }
        let tid = task_id(unsafe &(*e).d_name);
        if tid < 0 {
            continue;
        }
        if *nfd >= PERF_MAX_EVENTS {
            all_existing = false;
            break;
        }
        let fd = perf_open_one(tid as i32, config, !kernel);
        let err = errno::errno();
        if fd < 0 && kernel && (err == EACCES || err == EPERM) {
            kernel = false;
            perf_close_fds(fds, nfd);
            unsafe filesystem::closedir(d);
            d = unsafe filesystem::opendir(path);
            if d == null {
                return 0;
            }
            continue;
        }
        if fd < 0 {
            perf_close_fds(fds, nfd);
            unsafe filesystem::closedir(d);
            return 0;
        }
        unsafe *(fds + (*nfd) as usize) = fd;
        *nfd += 1;
    }
    unsafe filesystem::closedir(d);
    if *nfd == 0 {
        return 0;
    }
    if !scope_mode {
        return 1;
    }
    let mut s = CYC_ALL;
    if kernel {
        s = s | CYC_KERNEL;
    }
    if all_existing {
        s = s | CYC_EXISTING;
    }
    return s;
}

@platform(linux | android)
fn perf_open_insn() i32 {
    return perf_open_events(&mut unsafe PERF_INSN_FDS[0], &mut unsafe PERF_INSN_NFD, PERF_COUNT_HW_INSTRUCTIONS, false);
}

@platform(linux | android)
fn task_id(name: &[char; 256]) i64 {
    let mut v: i64 = 0;
    let mut i: usize = 0;
    while i < 256 && (unsafe name[i]) as u8 >= b'0' && (unsafe name[i]) as u8 <= b'9' {
        v = v * 10 + ((unsafe name[i]) as u8 - b'0') as i64;
        i += 1;
    }
    return if i == 0 {
        -1
    } else {
        v
    };
}

@platform(linux | android)
fn perf_open() i32 {
    return perf_open_events(&mut unsafe PERF_FDS[0], &mut unsafe PERF_NFD, PERF_COUNT_HW_CPU_CYCLES, true);
}

/// Return process-wide user plus system CPU time in nanoseconds, or `-1` on failure.
///
/// Safety: FFI call into `GetProcessTimes`.
@platform(windows)
pub unsafe fn sc_bs_cpu_ns() i64 {
    let mut c = FileTime { low: 0, high: 0 };
    let mut e = FileTime { low: 0, high: 0 };
    let mut k = FileTime { low: 0, high: 0 };
    let mut u = FileTime { low: 0, high: 0 };
    if GetProcessTimes(GetCurrentProcess(), &mut c, &mut e, &mut k, &mut u) == 0 {
        return -1;
    }
    return ((k.ticks() + u.ticks()) * 100) as i64;
}

/// Return process CPU time in nanoseconds from `clock()`.
///
/// Safety: FFI call into libc `clock`.
@platform(wasm)
pub unsafe fn sc_bs_cpu_ns() i64 {
    return (time::clock() as f64 * (1e9 / time::CLOCKS_PER_SEC as f64)) as i64;
}

/// Return process-wide user plus system CPU time in nanoseconds via `getrusage`, or `-1` on failure.
///
/// Safety: FFI call into `getrusage`.
@platform(macos | ios | linux | android)
pub unsafe fn sc_bs_cpu_ns() i64 {
    let mut ru = zeroed::<rusage>();
    if getrusage(RUSAGE_SELF, &mut ru) != 0 {
        return -1;
    }
    let sec = ru.ru_utime.tv_sec as i64 + ru.ru_stime.tv_sec as i64;
    let usec = ru.ru_utime.tv_usec as i64 + ru.ru_stime.tv_usec as i64;
    return sec * 1000000000 + usec * 1000;
}

@platform(macos | ios)
extern "C" "sys/time.h" {
    struct timeval {
        pub tv_sec: stdlib::c_long,
        pub tv_usec: i32,
    }
}
@platform(macos | ios)
extern "C" "sys/resource.h" {
    struct rusage {
        pub ru_utime: timeval,
        pub ru_stime: timeval,
        pub ru_opaque: [stdlib::c_long; 14],
    }
    fn getrusage(who: i32, usage: *mut rusage) i32;
    const RUSAGE_SELF: i32 = 0;
}
@platform(linux | android)
extern "C" "sys/time.h" {
    struct timeval {
        pub tv_sec: stdlib::c_long,
        pub tv_usec: stdlib::c_long,
    }
}
@platform(linux | android)
extern "C" "sys/resource.h" {
    struct rusage {
        pub ru_utime: timeval,
        pub ru_stime: timeval,
        pub ru_maxrss: stdlib::c_long,
        pub ru_ixrss: stdlib::c_long,
        pub ru_idrss: stdlib::c_long,
        pub ru_isrss: stdlib::c_long,
        pub ru_minflt: stdlib::c_long,
        pub ru_majflt: stdlib::c_long,
        pub ru_nswap: stdlib::c_long,
        pub ru_inblock: stdlib::c_long,
        pub ru_oublock: stdlib::c_long,
        pub ru_msgsnd: stdlib::c_long,
        pub ru_msgrcv: stdlib::c_long,
        pub ru_nsignals: stdlib::c_long,
        pub ru_nvcsw: stdlib::c_long,
        pub ru_nivcsw: stdlib::c_long,
    }
    fn getrusage(who: i32, usage: *mut rusage) i32;
    const RUSAGE_SELF: i32 = 0;
}

// Matches Darwin `struct rusage_info_v4` (296 bytes, verified by static_assert in `rusage_info`).
@platform(macos | ios)
@ordered
struct RusageInfoV4 {
    pub ri_uuid: [u8; 16],
    pub ri_user_time: u64,
    pub ri_system_time: u64,
    pub ri_pkg_idle_wkups: u64,
    pub ri_interrupt_wkups: u64,
    pub ri_pageins: u64,
    pub ri_wired_size: u64,
    pub ri_resident_size: u64,
    pub ri_phys_footprint: u64,
    pub ri_proc_start_abstime: u64,
    pub ri_proc_exit_abstime: u64,
    pub ri_child_user_time: u64,
    pub ri_child_system_time: u64,
    pub ri_child_pkg_idle_wkups: u64,
    pub ri_child_interrupt_wkups: u64,
    pub ri_child_pageins: u64,
    pub ri_child_elapsed_abstime: u64,
    pub ri_diskio_bytesread: u64,
    pub ri_diskio_byteswritten: u64,
    pub ri_cpu_time_qos_default: u64,
    pub ri_cpu_time_qos_maintenance: u64,
    pub ri_cpu_time_qos_background: u64,
    pub ri_cpu_time_qos_utility: u64,
    pub ri_cpu_time_qos_legacy: u64,
    pub ri_cpu_time_qos_user_initiated: u64,
    pub ri_cpu_time_qos_user_interactive: u64,
    pub ri_billed_system_time: u64,
    pub ri_serviced_system_time: u64,
    pub ri_logical_writes: u64,
    pub ri_lifetime_max_phys_footprint: u64,
    pub ri_instructions: u64,
    pub ri_cycles: u64,
    pub ri_billed_energy: u64,
    pub ri_serviced_energy: u64,
    pub ri_interval_max_phys_footprint: u64,
    pub ri_runnable_time: u64,
}

@platform(macos | ios)
const RUSAGE_INFO_V4: i32 = 4;

@platform(macos | ios)
extern "C" {
    fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut *mut void) i32;
    fn sysctlbyname(name: *const char, oldp: *mut void, oldlenp: *mut usize, newp: *mut void, newlen: usize) i32;
}

@platform(macos | ios)
fn rusage_info(pid: i32, ri: &mut RusageInfoV4) bool {
    static_assert(sizeof(RusageInfoV4) == 296, "rusage_info_v4 is 296 bytes");
    return unsafe proc_pid_rusage(pid, RUSAGE_INFO_V4, (ri as *mut RusageInfoV4) as *mut *mut void) == 0;
}

@platform(windows)
const HKEY_LOCAL_MACHINE: isize = (0x80000002u32 as i32) as isize;
@platform(windows)
const RRF_RT_REG_SZ: stdlib::c_ulong = 2;
@platform(windows)
const ERROR_SUCCESS: stdlib::c_long = 0;

@platform(windows)
extern "C" "windows.h" {
    @import("FILETIME")
    struct FileTime {
        @import("dwLowDateTime")
        pub low: stdlib::c_ulong,
        @import("dwHighDateTime")
        pub high: stdlib::c_ulong,
    }
    fn GetCurrentProcess() *mut void;
    fn OpenProcess(access: stdlib::c_ulong, inherit: i32, pid: stdlib::c_ulong) *mut void;
    fn WaitForSingleObject(handle: *mut void, ms: stdlib::c_ulong) stdlib::c_ulong;
    fn GetExitCodeProcess(process: *mut void, code: *mut void) i32;
    fn CloseHandle(handle: *mut void) i32;
    const SYNCHRONIZE: stdlib::c_ulong;
    const PROCESS_QUERY_LIMITED_INFORMATION: stdlib::c_ulong;
    const INFINITE: stdlib::c_ulong;
    const WAIT_OBJECT_0: stdlib::c_ulong;
    fn QueryProcessCycleTime(process: *mut void, cycles: *mut u64) i32;
    fn GetProcessTimes(
        process: *mut void,
        creation: *mut FileTime,
        exit: *mut FileTime,
        kernel: *mut FileTime,
        user: *mut FileTime,
    ) i32;
    fn RegGetValueA(
        key: *mut void,
        sub_key: *const char,
        value: *const char,
        flags: stdlib::c_ulong,
        kind: *mut void,
        data: *mut void,
        data_len: *mut void,
    ) stdlib::c_long;
}

@platform(windows)
extern "C" "psapi.h" {
    @import("PROCESS_MEMORY_COUNTERS")
    struct ProcessMemoryCounters {
        pub cb: stdlib::c_ulong,
        @import("PageFaultCount")
        pub page_fault_count: stdlib::c_ulong,
        @import("PeakWorkingSetSize")
        pub peak_working_set_size: usize,
        @import("WorkingSetSize")
        pub working_set_size: usize,
        @import("QuotaPeakPagedPoolUsage")
        pub quota_peak_paged_pool_usage: usize,
        @import("QuotaPagedPoolUsage")
        pub quota_paged_pool_usage: usize,
        @import("QuotaPeakNonPagedPoolUsage")
        pub quota_peak_non_paged_pool_usage: usize,
        @import("QuotaNonPagedPoolUsage")
        pub quota_non_paged_pool_usage: usize,
        @import("PagefileUsage")
        pub pagefile_usage: usize,
        @import("PeakPagefileUsage")
        pub peak_pagefile_usage: usize,
    }
    fn K32GetProcessMemoryInfo(process: *mut void, counters: *mut ProcessMemoryCounters, cb: stdlib::c_ulong) i32;
}

@platform(windows)
fn memory_counters(process: *mut void, pmc: &mut ProcessMemoryCounters) bool {
    static_assert(sizeof(ProcessMemoryCounters) == 72, "PROCESS_MEMORY_COUNTERS is 72 bytes");
    return unsafe K32GetProcessMemoryInfo(process, pmc, sizeof(ProcessMemoryCounters) as stdlib::c_ulong) != 0;
}

const ACCT_THREADS: u32 = 1024;

// Cache-line-padded per-thread allocation counters avoiding false sharing across worker threads.
// Writers update `bytes` before `calls` so lock-free snapshots observing a call observe its bytes.
@align(64)
struct Line {
    pub calls: u64, // monotonic allocation call count (relaxed atomic)
    pub bytes: u64, // monotonic requested byte sum (relaxed atomic)
}

static mut LINES: [Line; 1024] = [Line { calls: 0, bytes: 0 }; 1024];
static mut OVER: Line = Line { calls: 0, bytes: 0 };
static mut LINE_N: u32 = 0;
static mut ACCT_ON: i32 = 0;
@thread_local
static mut MINE: *mut Line = null;

const fn counted() bool {
    return PLATFORM == Platform::MacOS || PLATFORM == Platform::IOS || PLATFORM == Platform::Linux || PLATFORM == Platform::Windows;
}

/// Return `1` if malloc-family allocation accounting is supported on this target, else `0`.
///
/// Safety: pure compile-time platform query.
pub unsafe const fn sc_bs_alloc_supported() i32 {
    return counted() as i32;
}

/// Enable (`on != 0`) or disable malloc-family allocation accounting and runtime freelist hold.
///
/// Safety: toggles global relaxed atomic switch and runtime allocator cache hold.
pub unsafe fn sc_bs_alloc_enable(on: i32) {
    atomic::store_i32(&mut ACCT_ON, (on != 0 && counted()) as i32, RELAXED);
    sc_lk_cache_hold(on);
}

extern "C" {
    fn sc_lk_cache_hold(on: i32);
}

/// Return `1` if allocation accounting is currently enabled, else `0`.
///
/// Safety: relaxed atomic read of global accounting flag.
pub unsafe fn sc_bs_alloc_enabled() i32 {
    return atomic::load_i32(&ACCT_ON, RELAXED);
}

/// Write `[calls, bytes, threads, overflowed]` into `out[0..4]` from per-thread accounting lines.
///
/// Safety: `out` must point to at least 4 writable `i64` elements.
pub unsafe fn sc_bs_alloc_snapshot(out: *mut i64) {
    let n = atomic::load_u32(&LINE_N, RELAXED);
    let mut calls = atomic::load_u64(&OVER.calls, RELAXED);
    let mut bytes = atomic::load_u64(&OVER.bytes, RELAXED);
    for i in 0..n.min(ACCT_THREADS) {
        calls = calls.wrapping_add(atomic::load_u64(&LINES[i as usize].calls, RELAXED));
        bytes = bytes.wrapping_add(atomic::load_u64(&LINES[i as usize].bytes, RELAXED));
    }
    {
        out[0] = calls as i64;
        out[1] = bytes as i64;
        out[2] = n;
        out[3] = (n > ACCT_THREADS) as i64;
    }
}

/// Return cumulative counted allocation call count across all threads.
///
/// Safety: reads per-thread relaxed atomic counters via [`sc_bs_alloc_snapshot`].
pub unsafe fn sc_bs_alloc_calls() i64 {
    let mut v: [i64; 4] = [0; 4];
    sc_bs_alloc_snapshot(&mut v[0]);
    return v[0];
}

/// Return cumulative bytes requested by counted allocations across all threads.
///
/// Safety: reads per-thread relaxed atomic counters via [`sc_bs_alloc_snapshot`].
pub unsafe fn sc_bs_alloc_bytes() i64 {
    let mut v: [i64; 4] = [0; 4];
    sc_bs_alloc_snapshot(&mut v[0]);
    return v[1];
}

@platform(macos | ios | linux | windows)
fn note(n: usize) {
    if unsafe atomic::load_i32(&ACCT_ON, RELAXED) == 0 {
        return;
    }
    let over = (unsafe &mut OVER) as *mut Line;
    let mut a = unsafe MINE;
    if a == null {
        let i = unsafe atomic::add_u32(&mut LINE_N, 1, RELAXED);
        a = if i < ACCT_THREADS {
            unsafe &mut LINES[i as usize]
        } else {
            over
        };
        unsafe MINE = a;
    }
    unsafe {
        if a == over {
            atomic::add_u64(&mut (*a).calls, 1, RELAXED);
            atomic::add_u64(&mut (*a).bytes, n as u64, RELAXED);
            return;
        }
        // Update bytes before calls so a concurrent snapshot observing a call sees its bytes.
        let b = atomic::load_u64(&(*a).bytes, RELAXED);
        atomic::store_u64(&mut (*a).bytes, b.wrapping_add(n as u64), RELAXED);
        let c = atomic::load_u64(&(*a).calls, RELAXED);
        atomic::store_u64(&mut (*a).calls, c.wrapping_add(1), RELAXED);
    }
}

// Prefix of Darwin's `malloc_zone_t` ABI exposing direct allocation/free function pointers
// so `std::testing::bench_sys` can forward intercepted calls without re-entering zone lookup.
@platform(macos | ios)
struct Zone {
    pub reserved1: *mut void,
    pub reserved2: *mut void,
    pub size: fn(*mut Zone, *const void) usize,
    pub malloc: fn(*mut Zone, usize) *mut void,
    pub calloc: fn(*mut Zone, usize, usize) *mut void,
    pub valloc: fn(*mut Zone, usize) *mut void,
    pub free: fn(*mut Zone, *mut void),
    pub realloc: fn(*mut Zone, *mut void, usize) *mut void,
}

@platform(macos | ios)
extern "C" {
    fn malloc_default_zone() *mut Zone;
    fn malloc_zone_from_ptr(p: *const void) *mut Zone;
    fn malloc_zone_memalign(z: *mut Zone, align: usize, size: usize) *mut void;
}

// Call default zone hooks directly to avoid ~3 ns wrapper/lookup overhead; zone0 is immutable after init.
@platform(macos | ios)
static mut ZONE0: usize = 0;

@platform(macos | ios)
fn zone0() *mut Zone {
    let mut z = ptr::from_addr_mut::<Zone>(unsafe atomic::load_usize(&ZONE0, RELAXED));
    if z == null {
        z = unsafe malloc_default_zone();
        unsafe atomic::store_usize(&mut ZONE0, z as usize, RELAXED);
    }
    return z;
}

@platform(macos | ios)
@export("malloc")
unsafe fn counted_malloc(n: usize) *mut void {
    note(n);
    let z = zone0();
    return (*z).malloc(z, n);
}

@platform(macos | ios)
@export("calloc")
unsafe fn counted_calloc(c: usize, n: usize) *mut void {
    note(c.wrapping_mul(n));
    let z = zone0();
    return (*z).calloc(z, c, n);
}

@platform(macos | ios)
@export("realloc")
unsafe fn counted_realloc(p: *mut void, n: usize) *mut void {
    note(n);
    let mut z: *mut Zone = null;
    if p != null {
        z = malloc_zone_from_ptr(p);
    }
    if z == null {
        z = zone0();
    }
    return (*z).realloc(z, p, n);
}

@platform(macos | ios)
@export("aligned_alloc")
unsafe fn counted_aligned_alloc(align: usize, n: usize) *mut void {
    note(n);
    let a = if align < sizeof(usize) {
        sizeof(usize)
    } else {
        align
    };
    return malloc_zone_memalign(zone0(), a, n);
}

@platform(macos | ios)
@export("free")
unsafe fn counted_free(p: *mut void) {
    if p == null {
        return;
    }
    let z = malloc_zone_from_ptr(p);
    if z != null {
        (*z).free(z, p);
    }
}

@platform(linux)
extern "C" {
    fn __libc_malloc(n: usize) *mut void;
    fn __libc_calloc(c: usize, n: usize) *mut void;
    fn __libc_realloc(p: *mut void, n: usize) *mut void;
    fn __libc_memalign(align: usize, n: usize) *mut void;
    fn __libc_free(p: *mut void);
}

@platform(linux)
@export("malloc")
unsafe fn counted_malloc(n: usize) *mut void {
    note(n);
    return __libc_malloc(n);
}

@platform(linux)
@export("calloc")
unsafe fn counted_calloc(c: usize, n: usize) *mut void {
    note(c.wrapping_mul(n));
    return __libc_calloc(c, n);
}

@platform(linux)
@export("realloc")
unsafe fn counted_realloc(p: *mut void, n: usize) *mut void {
    note(n);
    return __libc_realloc(p, n);
}

@platform(linux)
@export("aligned_alloc")
unsafe fn counted_aligned_alloc(align: usize, n: usize) *mut void {
    note(n);
    return __libc_memalign(align, n);
}

@platform(linux)
@export("free")
unsafe fn counted_free(p: *mut void) {
    __libc_free(p);
}

@platform(windows)
extern "C" {
    fn _malloc_base(n: usize) *mut void;
    fn _calloc_base(c: usize, n: usize) *mut void;
    fn _realloc_base(p: *mut void, n: usize) *mut void;
    fn _aligned_offset_malloc(n: usize, align: usize, offset: usize) *mut void;
    fn _free_base(p: *mut void);
}

@platform(windows)
@export("malloc")
unsafe fn counted_malloc(n: usize) *mut void {
    note(n);
    return _malloc_base(n);
}

@platform(windows)
@export("calloc")
unsafe fn counted_calloc(c: usize, n: usize) *mut void {
    note(c.wrapping_mul(n));
    return _calloc_base(c, n);
}

@platform(windows)
@export("realloc")
unsafe fn counted_realloc(p: *mut void, n: usize) *mut void {
    note(n);
    return _realloc_base(p, n);
}

@platform(windows)
@export("_aligned_malloc")
unsafe fn counted_aligned_malloc(n: usize, align: usize) *mut void {
    note(n);
    return _aligned_offset_malloc(n, align, 0);
}

@platform(windows)
@export("free")
unsafe fn counted_free(p: *mut void) {
    _free_base(p);
}

/// Return peak resident set size of this process in bytes, or `-1` when unavailable.
///
/// Safety: delegates to platform `process::peak_rss`.
pub unsafe fn sc_bs_rss_peak() i64 {
    return switch process::peak_rss() {
        Ok(bytes) => bytes as i64,
        Err(_) => -1,
    };
}

/// Return current resident working-set size in bytes, or `-1` on failure.
///
/// Safety: FFI call into `K32GetProcessMemoryInfo`.
@platform(windows)
pub unsafe fn sc_bs_rss_now() i64 {
    let mut pmc = zeroed::<ProcessMemoryCounters>();
    if !memory_counters(GetCurrentProcess(), &mut pmc) {
        return -1;
    }
    return pmc.working_set_size as i64;
}

/// Return current resident set size (`-1` on WebAssembly).
///
/// Safety: always returns `-1` on `wasm`.
@platform(wasm)
pub unsafe fn sc_bs_rss_now() i64 {
    return -1;
}

/// Return current resident set size in bytes via `proc_pid_rusage`, or `-1` on failure.
///
/// Safety: FFI call into Darwin process accounting.
@platform(macos | ios)
pub unsafe fn sc_bs_rss_now() i64 {
    let mut ri = zeroed::<RusageInfoV4>();
    if !rusage_info(unistd::getpid(), &mut ri) {
        return -1;
    }
    return ri.ri_resident_size as i64;
}

@platform(linux | android)
extern "C" "unistd.h" {
    fn sysconf(name: i32) stdlib::c_long;
    const _SC_PAGESIZE: i32;
}

/// Return current resident set size in bytes from `/proc/self/statm`, or `-1` on failure.
///
/// Safety: FFI file and `sysconf` calls.
@platform(linux | android)
pub unsafe fn sc_bs_rss_now() i64 {
    let fd = fcntl::open("/proc/self/statm".ptr() as *const char, fcntl::O_RDONLY);
    if fd < 0 {
        return -1;
    }
    let mut buf: [u8; 128] = [0; 128];
    let got = unistd::read(fd, (&mut buf[0]) as *mut u8, 128);
    unistd::close(fd);
    if got <= 0 {
        return -1;
    }
    let text: []u8 = buf;
    let mut at: usize = 0;
    let size = decimal_at(text, got as usize, &mut at);
    let resident = decimal_at(text, got as usize, &mut at);
    if size < 0 || resident < 0 {
        return -1;
    }
    return resident * sysconf(_SC_PAGESIZE) as i64;
}

@platform(linux | android)
fn decimal_at(s: []u8, n: usize, at: &mut usize) i64 {
    while *at < n && (s[*at] == b' ' || s[*at] == b'\t' || s[*at] == b'\n') {
        *at += 1;
    }
    let start = *at;
    let mut v: i64 = 0;
    while *at < n && s[*at] >= b'0' && s[*at] <= b'9' {
        v = v.wrapping_mul(10).wrapping_add(s[*at] - b'0');
        *at += 1;
    }
    return if *at == start {
        -1
    } else {
        v
    };
}

/// Write the NUL-terminated CPU brand string into `buf[0..cap]`, returning `0` on success or `-1`.
///
/// Safety: `buf` must point to at least `cap` writable bytes.
@platform(windows)
pub unsafe fn sc_bs_cpu_model(buf: *mut char, cap: usize) i32 {
    let mut len = cap as stdlib::c_ulong;
    let rc = RegGetValueA(
        ptr::from_addr_mut::<void>(HKEY_LOCAL_MACHINE as usize),
        "HARDWARE\\DESCRIPTION\\System\\CentralProcessor\\0".ptr() as *const char,
        "ProcessorNameString".ptr() as *const char,
        RRF_RT_REG_SZ,
        null,
        buf,
        &mut len,
    );
    return if rc == ERROR_SUCCESS {
        0
    } else {
        -1
    };
}

/// Write CPU brand string into `buf` (always returns `-1` on WebAssembly).
///
/// Safety: does not dereference `_buf`.
@platform(wasm)
pub unsafe fn sc_bs_cpu_model(_buf: *mut char, _cap: usize) i32 {
    return -1;
}

/// Write the NUL-terminated CPU brand string into `buf[0..cap]` via `sysctlbyname`, returning `0` or `-1`.
///
/// Safety: `buf` must point to at least `cap` writable bytes.
@platform(macos | ios)
pub unsafe fn sc_bs_cpu_model(buf: *mut char, cap: usize) i32 {
    let mut l = cap;
    if sysctlbyname("machdep.cpu.brand_string".ptr() as *const char, buf, &mut l, null, 0) != 0 {
        return -1;
    }
    return 0;
}

@platform(linux | android)
const CPUINFO_LINE: usize = 511;

/// Write the NUL-terminated `"model name"` from `/proc/cpuinfo` into `buf[0..cap]`, returning `0` or `-1`.
///
/// Safety: `buf` must point to at least `cap` writable bytes when `cap > 0`.
@platform(linux | android)
pub unsafe fn sc_bs_cpu_model(buf: *mut char, cap: usize) i32 {
    if cap == 0 {
        return -1;
    }
    let fd = fcntl::open("/proc/cpuinfo".ptr() as *const char, fcntl::O_RDONLY);
    if fd < 0 {
        return -1;
    }
    let mut chunk: [u8; 4096] = [0; 4096];
    let mut line: [u8; 512] = [0; 512];
    let mut n: usize = 0;
    let mut rc: i32 = -2;
    while rc == -2 {
        let got = unistd::read(fd, (&mut chunk[0]) as *mut u8, 4096);
        if got <= 0 {
            if n != 0 {
                rc = cpu_model_line(line, n, buf, cap);
            }
            break;
        }
        let n_got = (got as usize).min(4096);
        for i in 0..n_got {
            let c = chunk[i];
            line[n] = c;
            n += 1;
            if c == b'\n' || n == CPUINFO_LINE {
                rc = cpu_model_line(line, n, buf, cap);
                n = 0;
                if rc != -2 {
                    break;
                }
            }
        }
    }
    unistd::close(fd);
    return if rc == 0 {
        0
    } else {
        -1
    };
}

@platform(linux | android)
unsafe fn cpu_model_line(line: []u8, n: usize, buf: *mut char, cap: usize) i32 {
    let key = "model name";
    for i in 0..key.len() {
        if i >= n || line[i] != key.byte_at(i) {
            return -2;
        }
    }
    let mut a = key.len();
    while a < n && line[a] != b':' {
        a += 1;
    }
    if a == n {
        return -1;
    }
    a += 1;
    while a < n && (line[a] == b' ' || line[a] == b'\t') {
        a += 1;
    }
    let mut e = n;
    while e > a && (line[e - 1] == b'\n' || line[e - 1] == b'\r') {
        e -= 1;
    }
    let k = (e - a).min(cap - 1);
    for i in 0..k {
        buf[i] = line[a + i] as char;
    }
    buf[k] = 0 as char;
    return 0;
}

/// Return a static C string naming the OS family (`"macos"`, `"linux"`, `"windows"`, or `"wasm"`).
///
/// Safety: returned pointer is valid for the lifetime of the program.
pub unsafe const fn sc_bs_os() *const char {
    if PLATFORM == Platform::Windows {
        return "windows".ptr() as *const char;
    } else if PLATFORM == Platform::MacOS || PLATFORM == Platform::IOS {
        return "macos".ptr() as *const char;
    } else if PLATFORM == Platform::Linux || PLATFORM == Platform::Android {
        return "linux".ptr() as *const char;
    }
    return "wasm".ptr() as *const char;
}

/// Return a static C string naming the target architecture (`"aarch64"`, `"x86_64"`, or `"wasm32"`).
///
/// Safety: returned pointer is valid for the lifetime of the program.
pub unsafe const fn sc_bs_arch() *const char {
    if ARCH == Arch::AArch64 {
        return "aarch64".ptr() as *const char;
    } else if ARCH == Arch::X86_64 {
        return "x86_64".ptr() as *const char;
    }
    return "wasm32".ptr() as *const char;
}

/// Fork the current process (always returns `-1` on Windows and WebAssembly).
///
/// Safety: no-op returning `-1` on this target.
@platform(windows | wasm)
pub unsafe fn sc_bs_fork() i64 {
    return -1;
}

/// Wait for child `pid` (always returns `-1` on Windows and WebAssembly).
///
/// Safety: no-op returning `-1` on this target.
@platform(windows | wasm)
pub unsafe fn sc_bs_wait(_pid: i64) i32 {
    return -1;
}

/// Wait for Windows child `pid`, writing peak working-set bytes into `peak` (`-1` if unavailable) and returning exit code.
///
/// Safety: `pid` must be a valid child process ID not waited on elsewhere.
@platform(windows)
pub unsafe fn sc_bs_wait_peak(pid: i64, peak: &mut i64) i32 {
    *peak = -1;
    let h = OpenProcess(SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, 0, pid as stdlib::c_ulong);
    if h == null {
        return -1;
    }
    let mut code: i32 = -1;
    if WaitForSingleObject(h, INFINITE) == WAIT_OBJECT_0 {
        let mut pmc = zeroed::<ProcessMemoryCounters>();
        if memory_counters(h, &mut pmc) {
            *peak = pmc.peak_working_set_size as i64;
        }
        let mut ec: stdlib::c_ulong = 0;
        if GetExitCodeProcess(h, &mut ec) != 0 {
            code = ec as i32;
        }
    }
    let _ = CloseHandle(h);
    return code;
}

/// Wait for child `pid` and read peak memory (always sets `*peak = -1` and returns `-1` on WebAssembly).
///
/// Safety: no-op on `wasm`.
@platform(wasm)
pub unsafe fn sc_bs_wait_peak(_pid: i64, peak: &mut i64) i32 {
    *peak = -1;
    return -1;
}

/// Fork the current process (`0` in child, child PID in parent, `-1` on failure), resetting Linux perf state in the child.
///
/// Safety: caller must be single-threaded and flush buffered stdio before forking.
@platform(macos | ios | linux | android)
pub unsafe fn sc_bs_fork() i64 {
    let pid = unistd::fork();
    if PLATFORM == Platform::Linux || PLATFORM == Platform::Android {
        if pid == 0 {
            perf_close_all();
            PERF_SCOPE = -1;
            PERF_INSN_STATE = -1;
        }
    }
    return pid;
}

@platform(macos | ios | linux | android)
extern "C" "sys/wait.h" {
    fn waitpid(pid: i32, status: *mut i32, options: i32) i32;
}

@platform(macos | ios)
extern "C" "sys/wait.h" {
    @import("idtype_t")
    enum IdType {
        P_ALL = 0,
        P_PID = 1,
        P_PGID = 2,
    }
    @layout(104, 8)
    type siginfo_t;
    fn waitid(idtype: IdType, id: u32, info: *mut siginfo_t, options: i32) i32;
    const WEXITED: i32;
    const WNOWAIT: i32;
}

/// Wait for child `pid`, returning exit code, `128 + signal`, or `-1` on wait failure.
///
/// Safety: `pid` must be a valid unreaped child process ID.
@platform(macos | ios | linux | android)
pub unsafe fn sc_bs_wait(pid: i64) i32 {
    let mut st: i32 = 0;
    if waitpid(pid as i32, &mut st, 0) as i64 != pid {
        return -1;
    }
    let sig = st & 0x7f;
    if sig == 0 {
        return st >> 8 & 0xff;
    }
    if sig != 0x7f {
        return 128 + sig;
    }
    return -1;
}

/// Wait for Darwin child `pid`, writing peak physical footprint bytes into `peak` (`-1` if unavailable) and returning exit status.
///
/// Safety: `pid` must be a valid unreaped child process ID.
@platform(macos | ios)
pub unsafe fn sc_bs_wait_peak(pid: i64, peak: &mut i64) i32 {
    *peak = -1;
    let mut si = zeroed::<siginfo_t>();
    let mut ri = zeroed::<RusageInfoV4>();
    if waitid(IdType::P_PID, pid as u32, &mut si, WEXITED | WNOWAIT) == 0 && rusage_info(pid as i32, &mut ri) {
        *peak = ri.ri_lifetime_max_phys_footprint as i64;
    }
    return sc_bs_wait(pid);
}

/// Wait for Linux/Android child `pid` (always writes `-1` to `peak` because `wait4` mixes parent RSS).
///
/// Safety: `pid` must be a valid unreaped child process ID.
@platform(linux | android)
pub unsafe fn sc_bs_wait_peak(pid: i64, peak: &mut i64) i32 {
    *peak = -1;
    return sc_bs_wait(pid);
}

/// Flush all buffered C stdio streams (call before [`sc_bs_fork`] to prevent duplicate output).
///
/// Safety: FFI call into `fflush(NULL)`.
pub unsafe fn sc_bs_flush() {
    stdio::fflush(null);
}

static mut SINK_CELL: u64 = 0;

extern "C" {
    fn sc_sys_barrier();
}

/// Store `v` into an opaque sink behind a compiler memory barrier so producers cannot be optimized away.
///
/// Safety: uses relaxed atomic store and compiler barrier; safe for concurrent benchmark threads.
pub unsafe fn sc_bs_sink(v: u64) {
    {
        atomic::store_u64(&mut SINK_CELL, v, RELAXED);
        sc_sys_barrier();
    }
}

/// Load the last value written by [`sc_bs_sink`] across a compiler memory barrier.
///
/// Safety: uses relaxed atomic load after compiler barrier.
pub unsafe fn sc_bs_sunk() u64 {
    sc_sys_barrier();
    return atomic::load_u64(&SINK_CELL, RELAXED);
}

@platform(windows)
extend FileTime {
    fn ticks(self: &Self) u64 {
        return self.high as u64 << 32 | self.low as u64;
    }
}
