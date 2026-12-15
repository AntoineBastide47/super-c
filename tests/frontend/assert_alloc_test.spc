// End-to-end tests for compiler-builtin allocation assertions:
//   assert_no_alloc(expr)
//   assert_allocs(max, expr)
// plus std::test::alloc_count() / alloc_delta().

@noinline
fn heap_box(v: u64) Box<u64> {
    return Box::<u64>::new(v);
}

@noinline
fn heap_vec(n: usize) Vector<i32> {
    let mut v = Vector::<i32>::with_capacity(n);
    v.push(1);
    return v;
}

@test
fn no_alloc_block_and_value() {
    // Plain expression without closure syntax; returns the expression's value.
    let x = assert_no_alloc(20 + 22);
    assert_eq(x, 42);

    // Block expression with stack-only work and a value expression at the end.
    let sum = assert_no_alloc(
        {
            let mut acc: i64 = 0;
            for i in 1i64..11i64 {
                acc += i;
            }
            acc
        },
    );
    assert_eq(sum, 55);

    // Void block expression (statement-only).
    let mut flag = 0;
    assert_no_alloc(
        {
            flag = 7;
        },
    );
    assert_eq(flag, 7);
}

@test
fn allocs_bounded_and_owned_return() {
    // Returns an owned heap value while checking the exact allocation budget.
    let s = assert_allocs(
        2,
        {
            let mut out = String::new();
            out.push_str("ship-inspired");
            out
        },
    );
    assert_eq(s.as_str(), "ship-inspired");

    // Pre-allocated vector with enough capacity: pushing inside does 0 allocations.
    let mut v = Vector::<i32>::with_capacity(8);
    let n = assert_no_alloc(
        {
            v.push(10);
            v.push(20);
            v.push(30);
            v.len()
        },
    );
    assert_eq(n, 3);
}

@test(should_panic)
fn no_alloc_catches_heap_alloc() {
    let v = assert_no_alloc(heap_vec(16));
    assert_eq(v.len(), 1);
}

@test(should_panic)
fn allocs_catches_exceeding_limit() {
    assert_allocs(
        1,
        {
            let a = heap_box(1);
            let b = heap_box(2);
            assert_eq(*a + *b, 3);
        },
    );
}

@test
fn alloc_count_monotonic() {
    let c0 = alloc_count();
    let b = heap_box(99);
    let d = alloc_delta(c0);
    assert_eq(*b, 99);
    assert(d >= 1);
}
