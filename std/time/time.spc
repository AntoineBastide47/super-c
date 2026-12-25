// Monotonic durations, deadlines, and task-aware suspension (`Duration`, `sleep`).
// Inside a coroutine, `sleep` parks on the scheduler's timer heap so worker threads continue
// running other tasks; on plain OS threads it sleeps directly. Deadlines are monotonic
// nanosecond timestamps compatible with timed `sync` and `channel` waits.
import std::parallel::runtime as runtime;
import std::parallel::platform as platform;

/// Elapsed time or timeout represented in whole nanoseconds.
pub type Duration = u64;

extend Duration {
    /// Construct a [`Duration`] of `n` nanoseconds.
    pub const fn from_nanos(n: u64) Duration {
        return n;
    }
    /// Construct a [`Duration`] of `n` microseconds, saturating at `u64::MAX`.
    pub const fn from_micros(n: u64) Duration {
        return Duration::scaled(n, 1000);
    }
    /// Construct a [`Duration`] of `n` milliseconds, saturating at `u64::MAX`.
    pub const fn from_millis(n: u64) Duration {
        return Duration::scaled(n, 1000000);
    }
    /// Construct a [`Duration`] of `n` seconds, saturating at `u64::MAX`.
    pub const fn from_secs(n: u64) Duration {
        return Duration::scaled(n, 1000000000);
    }
    // Saturate instead of wrapping so an overflowed duration never becomes a short wait.
    const fn scaled(n: u64, unit: u64) Duration {
        if n > 18446744073709551615u64 / unit {
            return 18446744073709551615u64;
        }
        return n * unit;
    }
    /// Return the total length in whole nanoseconds.
    pub const fn as_nanos(self: &Duration) u64 {
        return *self;
    }
    /// Return the length truncated to whole milliseconds.
    pub const fn as_millis(self: &Duration) u64 {
        return *self / 1000000;
    }
    /// Return the length truncated to whole seconds.
    pub const fn as_secs(self: &Duration) u64 {
        return *self / 1000000000;
    }
}

/// Return a monotonic deadline timestamp `d` nanoseconds from now for timed waits.
pub fn deadline_in(d: Duration) u64 {
    return runtime::deadline_after(d);
}

/// Return nanoseconds remaining until monotonic `deadline`, or `0` once expired.
pub fn remaining_ns(deadline: u64) u64 {
    let now = platform::now_ns();
    if deadline <= now {
        return 0;
    }
    return deadline - now;
}

/// Suspend the current coroutine or thread for `d`.
///
/// Note: parks on the coroutine timer heap without blocking the worker thread when called
/// inside a coroutine; clamps values above `i64::MAX` to `i64::MAX`.
pub fn sleep(d: Duration) {
    // Clamp before casting so huge u64 values do not wrap negative and skip sleeping.
    let ns = if d > 9223372036854775807u64 {
        9223372036854775807i64
    } else {
        d as i64
    };
    runtime::sleep_ns(ns);
}
