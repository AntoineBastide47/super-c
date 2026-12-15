// Test assertions: COMPILER BUILTINS. Every call is desugared at its call site (the typechecker
// checks the arguments specially; codegen bakes in the failing expression's source text and its
// file:line, prints the left/right values where the type is directly printable, and aborts), so the
// bodies below are never emitted. The `unsafe abort()` bodies also keep CTFE honest: an interpreted
// caller bails to runtime instead of silently skipping an assertion.
//
//   assert(cond)              assert(cond, "message")  : the message must be a `str`
//   assert_eq(left, right)    assert_ne(left, right)   : one type; builtin/str/String/enum or Eq
//   assert_no_alloc(expr)     assert_allocs(max, expr) : returns `expr`'s value after checking
//                                                        the heap allocations performed during it
//
// Arguments are READ, not moved: asserting on an owned String/Vector leaves it usable afterwards.

extern "C" {
    fn abort() void;
    fn sc_lk_stats_enable() i32;
    fn sc_lk_counts(out: *mut u64) void;
}

/// Enable runtime allocation tracking if off and return the cumulative heap allocation count.
pub fn alloc_count() u64 {
    let _ = unsafe sc_lk_stats_enable();
    let mut w = [0u64; 2];
    unsafe sc_lk_counts(&mut w[0]);
    return w[0];
}

/// Return the number of heap allocations performed since `before` (from `alloc_count`).
pub fn alloc_delta(before: u64) u64 {
    let after = alloc_count();
    return after.wrapping_sub(before);
}

/// Abort the test process when `condition` is false; the compiler lowers calls to a message-carrying
/// trap, this body is the fallback.
pub fn assert(condition: bool, ...) {
    if !condition {
        unsafe abort();
    }
}

/// Placeholder: the compiler lowers `assert_eq(a, b)` to a comparing trap; calls never reach this body.
pub fn assert_eq(_condition: bool, ...) {
    // Placeholder body (calls never reach it; see the header comment).
    unsafe abort();
}

/// Placeholder: the compiler lowers `assert_ne(a, b)` to a comparing trap; calls never reach this body.
pub fn assert_ne(_condition: bool, ...) {
    // Placeholder body (calls never reach it; see the header comment).
    unsafe abort();
}

/// Placeholder: the compiler lowers `assert_no_alloc(expr)` to a zero-allocation check returning `expr`.
pub fn assert_no_alloc(_expr: bool, ...) {
    unsafe abort();
}

/// Placeholder: the compiler lowers `assert_allocs(max, expr)` to a bounded-allocation check returning `expr`.
pub fn assert_allocs(_max: u64, ...) {
    unsafe abort();
}
