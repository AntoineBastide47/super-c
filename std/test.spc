// Test assertion builtins and heap allocation counters (`alloc_count`, `alloc_delta`).
// Calls to `assert`, `assert_eq`, `assert_ne`, `assert_no_alloc`, and `assert_allocs` are lowered
// by the compiler at each call site with source location and value printing; arguments are borrowed,
// not moved. Fallback `abort()` bodies ensure CTFE rejects failed or unlowered assertions.

extern "C" {
    fn abort() void;
    fn sc_lk_stats_enable() i32;
    fn sc_lk_counts(out: *mut u64) void;
}

/// Enable runtime allocation tracking if disabled and return the cumulative heap allocation count.
pub fn alloc_count() u64 {
    let _ = unsafe sc_lk_stats_enable();
    let mut w = [0u64; 2];
    unsafe sc_lk_counts(&mut w[0]);
    return w[0];
}

/// Return the number of heap allocations performed since `before` (obtained from [`alloc_count`]).
pub fn alloc_delta(before: u64) u64 {
    let after = alloc_count();
    return after.wrapping_sub(before);
}

/// Abort the process when `condition` is false, optionally printing a message `str`.
///
/// Panics: `condition` is false.
/// Ownership: borrows its arguments without moving owned values.
pub fn assert(condition: bool, ...) {
    if !condition {
        unsafe abort();
    }
}

/// Abort the process when `left != right`, printing both values on failure.
///
/// Panics: the two arguments are not equal (per builtin equality or [`Eq`]).
/// Ownership: borrows both arguments without moving owned values.
pub fn assert_eq(_condition: bool, ...) {
    unsafe abort();
}

/// Abort the process when `left == right`, printing both values on failure.
///
/// Panics: the two arguments are equal (per builtin equality or [`Eq`]).
/// Ownership: borrows both arguments without moving owned values.
pub fn assert_ne(_condition: bool, ...) {
    unsafe abort();
}

/// Evaluate `expr` and abort if it performs any heap allocation, returning `expr`'s value.
///
/// Panics: heap allocation count increases while evaluating `expr`.
pub fn assert_no_alloc(_expr: bool, ...) {
    unsafe abort();
}

/// Evaluate `expr` and abort if it performs more than `max` heap allocations, returning `expr`'s value.
///
/// Panics: heap allocation count increases by more than `max` while evaluating `expr`.
pub fn assert_allocs(_max: u64, ...) {
    unsafe abort();
}
