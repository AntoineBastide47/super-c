# Data Parallelism: parallel for and Disjoint Writes

Spawning coroutines and juggling `WaitGroup`s by hand is great for concurrent services. When you just want to crunch a million-element array across all your CPU cores, however, writing manual worker boilerplate feels like assembling IKEA furniture just to sit down.

Super-C makes data parallelism a single keyword: **`parallel for`**, backed by `std::parallel::data` and a compiler pass that **proves disjoint writes at compile time**.

## `parallel for` with Provably Disjoint Writes

Normally, mutating a captured `Vector` from multiple parallel iterations would be a textbook data race, and the borrow checker would rightly forbid capturing `&mut out` across threads.

Super-C's `lower_parallel_for` pass analyzes your indexing expressions! When it sees every iteration `i` writes to a **provably disjoint index** (like `out[i]`, affine `out[a * i + b]`, reversed `out[n - 1 - i]`, or tiled `out[i * S + j]`), it hoists a race-free `DisjointWrite<T>` handle so you write natural, safe parallel loops with **zero locks and zero `unsafe`**:

```superc
import std::parallel::disjoint;

pub fn main() i32 {
    let mut out = Vector::<i64>::with_capacity(16);
    for _ in 0..16 {
        out.push(0);
    }

    parallel for i in 0..16 {
        let v = i as i64;
        out[i] = v * v;
    }

    println("out[0]={}, out[5]={}, out[15]={}", out[0], out[5], out[15]);
    assert_eq(out[5], 25);
    assert_eq(out[15], 225);
    return 0;
}
```

And if you try to write a race (say `out[0] += i;` or `out[i / 2] = i;` where two iterations could collide on the same element), the compiler **rejects it at compile time**!

```superc,compile_fail
pub fn main() i32 {
    let mut out = Vector::<i64>::with_capacity(8);
    for _ in 0..8 { out.push(0); }

    parallel for i in 0..8 {
        // Compile error! Not provably disjoint: multiple iterations collide on index 0.
        out[0] = i as i64;
    }
    return 0;
}
```

What if your scatter indices come from runtime data (like a graph or permutation)? Wrap them in `std::parallel::disjoint::Distinct::<usize>::check(indices)`. It validates uniqueness once in O(n log n) and acts as a compile-time witness so `out[idx[i]] = ...;` compiles safely in `parallel for`!

## Parallel Map and Reduce (`std::parallel::data`)

When you want to fold a slice down to a single summary value (like a sum, histogram, or bounding box), use `parallel::reduce`:

```superc
import std::parallel::data as parallel;

pub fn main() i32 {
    let mut v = Vector::<i64>::with_capacity(100);
    for i in 1i64..=100 {
        v.push(i);
    }

    let total = parallel::reduce(
        v[0..100],
        fn() i64 { return 0; },
        fn(acc: i64, x: &i64) i64 { return acc + *x; },
        fn(a: i64, b: i64) i64 { return a + b; },
    );

    println("Parallel sum 1..=100 = {}", total);
    assert_eq(total, 5050);
    return 0;
}
```

Notice why the identity (`fn() i64 { return 0; }`) is a closure instead of a value: if you reduce into an owning accumulator like a `Map` or `String`, each worker constructs its own fresh accumulator cleanly without double-frees!

Need deterministic left-to-right order for a **non-commutative** associative operation (like matrix multiplication or floating-point prefix summaries)? Use `parallel::reduce_monoid`, which forces `Schedule::Static` so the result matches a sequential fold bit-for-bit!

## Bonus: Compile-Time Unrolling with `inline for`

While `parallel for` splits work across CPU cores at runtime, its cousin **`inline for`** unrolls a constant range **at compile time**:

```superc
pub fn main() i32 {
    let mut sum: i64 = 0;
    inline for k in 1..5 {
        sum += k * k;
    }
    println("Unrolled sum of squares 1..5 = {}", sum);
    assert_eq(sum, 30);
    return 0;
}
```

## Summary

- `parallel for i in 0..n` distributes iterations across worker cores and proves disjoint mutations (`out[i]`, affine, tiled, `Distinct<usize>`) at compile time with zero locks.
- `parallel::each`, `parallel::each_mut`, `parallel::reduce`, and `parallel::reduce_monoid` cover slice traversals and deterministic folds.
- `inline for` unrolls constant ranges completely at compile time.
