# Ghost Code, spec fn, Lemmas, and calc

Sometimes a contract needs helper math (*"the slice is sorted"*, *"the output is a permutation of the input"*, *"the sum of the first `n` integers equals `n * (n + 1) / 2`"*) that you would **never** want to run at runtime. Computing an O(n²) permutation check on every function call would turn your blazing-fast binary into molasses.

Enter **ghost code**: `spec fn`, `lemma`, `ghost` locals/fields, `int`/`nat` arbitrary-precision integers, `forall`/`exists` quantifiers, `old(...)`, `Seq<T>`, and `calc` equational proof chains. The prover verifies every single line of ghost code at compile time, and **the code generator erases 100% of it**; not even `-fcontract-checks` emits ghost code.

## `spec fn`, `int`, and `nat`

A `spec fn` is a pure, terminating mathematical function that only exists for proofs. Inside ghost code, you also get `int` (arbitrary-precision mathematical integers that never overflow!) and `nat` (non-negative mathematical integers `>= 0`):

```superc
spec fn tri_spec(n: nat) nat
    decreases n
{
    if n == 0 {
        return 0;
    }
    return n + tri_spec(n - 1);
}

lemma tri_closed_form(n: nat)
    decreases n
    ensures 2 * tri_spec(n) == n * (n + 1)
{
    if n > 0 {
        tri_closed_form(n - 1);
    }
}

fn triangle_fast(n: u64) u64
    requires n <= 1_000_000
    ensures |r| r as nat == tri_spec(n as nat)
{
    tri_closed_form(n as nat);
    return n * (n + 1) / 2;
}

pub fn main() i32 {
    let ans = triangle_fast(100);
    println("triangle_fast(100) = {}", ans);
    assert_eq(ans, 5050u64);
    return 0;
}
```

Pause and admire that ten-line proof:

1. `tri_spec(n)` defines the mathematical triangle sum recursively over `nat`.
2. `lemma tri_closed_form(n)` proves Gauss's famous identity `2 * tri_spec(n) == n * (n + 1)` by **induction** (calling itself on `n - 1` with `decreases n`).
3. Inside `triangle_fast(n)`, calling the lemma `tri_closed_form(n as nat);` puts that identity into the prover's knowledge base, so the prover verifies the O(1) formula `n * (n + 1) / 2` equals the O(n) mathematical definition, and then the lemma call **completely disappears from the compiled binary**!

## Quantifiers (`forall`), `old(...)`, and `Seq<T>`

Want to specify what a function does to every element of a slice or `Vector`? Use `std::spec::seq::Seq<T>` via `.view()`, `forall i in a..b { ... }`, and `old(...)` to compare the post-state against the entry state:

```superc
import std::spec::seq;

fn fill_zero(xs: []mut i64)
    ensures xs.view().len() == old(xs.view().len())
    ensures forall i in 0..xs.view().len() { xs.view()[i] == 0 }
{
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs.len()
        invariant forall i in 0..k as int { xs.view()[i] == 0 }
        decreases xs.len() - k
    {
        xs[k] = 0;
        k += 1;
    }
}

pub fn main() i32 {
    let mut buf: [i64; 4] = [9, 8, 7, 6];
    fill_zero(buf[0..4]);
    println("buf = [{}, {}, {}, {}]", buf[0], buf[1], buf[2], buf[3]);
    assert_eq(buf[3], 0);
    return 0;
}
```

## Readable Step-by-Step Proofs with `calc`

When a mathematical step is a little too clever for an SMT solver to jump across in one leap, or when you want a human reader to see the algebra clearly, write a `calc` block. Each line links the previous expression to the next with `==`, `<=`, `<`, `>=`, or `>`, optionally explaining why with `by unfold(...)`, `by rewrite(...)`, or `by { ... }`:

```superc
spec fn sq(x: int) int {
    return x * x;
}

lemma square_of_sum(a: int, b: int)
    ensures sq(a + b) == sq(a) + 2 * a * b + sq(b)
{
    calc {
        sq(a + b) == (a + b) * (a + b) by unfold(sq);
        == a * a + 2 * a * b + b * b;
        == sq(a) + 2 * a * b + sq(b);
    }
}

pub fn main() i32 {
    square_of_sum(3, 4);
    println("Algebra still works: (3 + 4)^2 = 49");
    return 0;
}
```

## `ghost` Fields and `@refines`

Two more jewels in the ghost toolbox:

- **`ghost` fields:** Add `ghost log_len: nat` inside a struct to track proof-only metadata (like an abstract model state). It occupies **0 bytes** in memory!
- **`@refines(spec_fn)`:** Tag an optimized `@arch` or SIMD implementation with `@refines(scalar_spec)` and the prover checks that your clever vectorized code returns the exact same answer as the clean mathematical specification!

## Summary

- `spec fn`, `lemma`, `int`/`nat`, `forall`/`exists`, `old(...)`, and `calc` live entirely in the compile-time proof layer and emit **zero** machine instructions.
- `lemma` recursion with `decreases` gives you mathematical induction; `if`/`switch` gives you case splits.
- `xs.view()` lifts slices, `Vector`, `String`, and `str` into functional `Seq<T>` sequences for full element-wise specifications.
