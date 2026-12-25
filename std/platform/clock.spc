// Platform clocks and OS-thread sleep: monotonic nanoseconds for durations and deadlines,
// UTC wall-clock nanoseconds for timestamps, and signal-restarting thread sleep.
// Coroutines should sleep through `std::time::sleep` so their worker thread is not blocked.

import sc_runtime;

@platform(wasm)
type clockid = usize;
@platform(macos | ios | linux | android)
type clockid = i32;

@platform(!windows)
extern "C" "time.h" {
    struct timespec {
        pub tv_sec: i64,
        pub tv_nsec: isize,
    }
    fn clock_gettime(clock: clockid, ts: *mut timespec) i32;
}

@platform(macos | ios | linux | android)
extern "C" "time.h" {
    const CLOCK_REALTIME: i32;
}

@platform(wasm)
const CLOCK_REALTIME: clockid = 1;

@platform(windows)
extern "C" "windows.h" {
    @import("FILETIME")
    struct FILETIME {
        pub dwLowDateTime: u32,
        pub dwHighDateTime: u32,
    }
    fn GetSystemTimePreciseAsFileTime(ft: *mut FILETIME);
}

/// Returns monotonic nanoseconds since an unspecified epoch; never runs backwards.
pub fn monotonic_ns() u64 {
    return sc_runtime::sc_rt_now_ns();
}

/// Returns nanoseconds since `1970-01-01T00:00:00Z` (negative before epoch); may step on clock adjustments.
@platform(!windows)
pub fn wall_ns() i64 {
    let mut ts = timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe clock_gettime(CLOCK_REALTIME, &mut ts);
    return ts.tv_sec * 1000000000 + ts.tv_nsec as i64;
}
/// Returns nanoseconds since `1970-01-01T00:00:00Z` (negative before epoch); may step on clock adjustments.
@platform(windows)
pub fn wall_ns() i64 {
    let mut ft = FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };
    unsafe GetSystemTimePreciseAsFileTime(&mut ft);
    return filetime_unix_ns(ft.dwHighDateTime as u64 << 32 | ft.dwLowDateTime as u64);
}

/// Converts a Windows `FILETIME` (100 ns ticks since `1601-01-01T00:00:00Z`) to Unix epoch nanoseconds.
pub const fn filetime_unix_ns(t: u64) i64 {
    return (t as i64 - 116444736000000000) * 100;
}

/// Blocks the calling OS thread for at least `ns` nanoseconds, retrying across signal interrupts.
pub fn sleep_ns(ns: u64) {
    sc_runtime::sc_rt_sleep_ns(ns.min(9223372036854775807) as i64);
}
