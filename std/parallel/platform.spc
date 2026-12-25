// Safe platform queries over the scheduler substrate (`ffi/sc_runtime.spc`): logical CPU count,
// monotonic nanosecond clock, mapped coroutine stack bytes, and host page size.
import sc_runtime;

/// Return the number of logical CPUs available (always at least `1`).
pub fn ncpu() usize {
    return sc_runtime::sc_rt_ncpu();
}

/// Return monotonic elapsed nanoseconds from an unspecified epoch; never moves backward.
pub fn now_ns() u64 {
    return sc_runtime::sc_rt_now_ns();
}

/// Return total virtual bytes currently mapped for live and pooled coroutine stacks, including guard pages.
pub fn stack_bytes() usize {
    return sc_runtime::sc_rt_stack_bytes();
}

/// Return the host virtual memory page size in bytes.
pub fn page_size() usize {
    return sc_runtime::sc_rt_page_size();
}
