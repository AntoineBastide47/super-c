# requires, ensures, and Loop Invariants

Unit tests are wonderful, and you should write plenty of them. That said, a unit test can only prove that your function worked on the *five inputs you happened to think of*. A **compile-time proof** proves that your function works on **all 2⁶⁴ possible inputs**, including the weird edge case that would otherwise page you at 3:14 AM on a Sunday.

And here is the punchline that makes systems programmers sit up straight: **proved contracts emit zero runtime code** (unless you opt into `-fcontract-checks`), AND the compiler feeds your proved facts directly into the optimizer to **delete bounds checks and dead branches**!

## Preconditions (`requires`) and Postconditions (`ensures`)

Attach `requires` (what callers must guarantee) and `ensures` (what the function guarantees to callers) right between a function's signature and its opening `{`:

```superc,inspect
@noinline
pub fn clamp(x: i64, lo: i64, hi: i64) i64
    requires lo <= hi
    ensures |r| r >= lo && r <= hi
{
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    return x;
}

pub fn main() i32 {
    let v = clamp(42, 0, 10);
    println("clamp(42, 0, 10) = {}", v);
    assert_eq(v, 10);
    return 0;
}
```

When you compile this file, Super-C's built-in SMT/symbolic prover checks two things automatically on **every build**:

1. **Inside `clamp`:** Assuming `lo <= hi`, does every `return` satisfy `r >= lo && r <= hi`, with zero integer overflows or panics? **Proved!**
2. **At every call site:** Does `clamp(42, 0, 10)` satisfy `0 <= 10`? **Proved!**

Now watch what happens if a caller violates `requires`, or if a bug in the implementation breaks `ensures`. The compiler rejects the program *before it ever runs*, and prints a concrete counterexample:

```superc,compile_fail
fn clamp(x: i64, lo: i64, hi: i64) i64
    requires lo <= hi
    ensures |r| r >= lo && r <= hi
{
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}

pub fn main() i32 {
    // 20 <= 10 is false! The prover catches this at compile time.
    let _ = clamp(15, 20, 10);
    return 0;
}
```

## Proving Loops with `invariant`

Loops can run an arbitrary number of times, so the prover can't just unroll them to infinity. Instead, you give the loop an **`invariant`**, a truth that holds:

1. Right before the loop starts, and
2. At the end of every iteration (assuming it held at the start of that iteration).

Once the prover verifies those two inductive steps, it knows the invariant holds when the loop exits, no matter how many times it ran!

```superc,inspect
@noinline
pub fn triangle(n: i64) i64
    requires n >= 0 && n <= 1000
    ensures |r| r >= 0
{
    let mut acc: i64 = 0;
    let mut i: i64 = 0;
    while i <= n
        invariant i >= 0 && i <= n + 1 && acc >= 0 && acc <= i * 1000
    {
        acc += i;
        i += 1;
    }
    return acc;
}

pub fn main() i32 {
    println("triangle(100) = {}", triangle(100));
    assert_eq(triangle(100), 5050);
    return 0;
}
```

Look at why `acc <= i * 1000` is in that invariant: Super-C checks for **signed integer overflow** inside contracted functions! Because `n <= 1000`, `i <= 1001`, and `acc <= 1001 * 1000 = 1,001,000` (miles below `i64::MAX`), the prover mathematically proves that `acc += i` and `i += 1` can **never overflow**.

## Eliminating Bounds Checks for Real

Because slice indexing `xs[i]` requires `i < xs.len()`, proving a loop invariant over `i` doesn't just prove your code cannot panic; it lets the compiler drop the runtime bounds check inside the loop completely:

```superc,inspect
@noinline
pub fn first_nonzero(xs: []i64) Option<usize>
    ensures |r| match_ok(r, xs.len())
{
    let mut i: usize = 0;
    while i < xs.len()
        invariant i <= xs.len()
    {
        if xs[i] != 0 {
            return Some(i);
        }
        i += 1;
    }
    return None;
}

spec fn match_ok(r: Option<usize>, len: usize) bool {
    return switch r {
        Some(idx) => idx < len,
        None => true,
    };
}

pub fn main() i32 {
    let data: [i64; 4] = [0, 0, 7, 9];
    let idx = first_nonzero(data[0..4]).unwrap();
    println("first nonzero at index {}", idx);
    assert_eq(idx, 2usize);
    return 0;
}
```

## Summary

- `requires` states caller preconditions; `ensures |r| ...` states return postconditions.
- `invariant` lets the prover verify loops of arbitrary length, proving absence of overflows, panics, and out-of-bounds indexing.
- Contract clauses must be pure (no writes, no drops) and emit **zero** runtime instructions by default.
