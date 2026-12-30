# Profiling Workflow: hotspot, inspect, and bench

Optimization without measurement is just creative fiction. You think the bottleneck is your hash function; the profiler gently informs you that you're spending 78% of your runtime in an accidental `O(n^3)` loop or reallocating a `Vector` on every iteration.

Chapter 9 gave you three tools (`bench` in 9.1, `hotspot` in 9.3, and `inspect` in 9.4). Put them together and you get a tight, scientific three-step loop: **Find it with `hotspot` -> Verify the codegen with `inspect` -> Lock in the win with `assert_no_alloc` and `super-c bench`.**

## Step 1: Catch Algorithmic Traps with `super-c hotspot`

Before you even run a microbenchmark, ask the compiler's static analyzer what looks expensive in release IR:

```sh
super-c hotspot --static my_app.spc
```

It prints every user function ranked by post-optimization Big-O complexity, flags `[alloc-in-loop]` calls, and emits concrete rewrite suggestions. Then run live sampling on real data:

```sh
super-c hotspot --sample my_app.spc -- input.dat
```

Super-C builds an isolated unstripped binary, samples it at 999 Hz in-process (zero `perf` permissions, zero macOS Instruments setup), and shows you the exact hot functions (including libc/external time). For short workloads under 30 ms, pass `--block-counts` for exact basic-block execution counts instead of sampling.

## Step 2: Collapse `O(n^3)` to `O(n)` and Verify with `super-c inspect`

Look at the classic maximum-subarray problem written two ways: a naive `O(n^3)` triple loop (`max_subarray_cubic`) next to an `O(n)` single-pass Kadane loop (`max_subarray_linear`). Click **Hotspot** to see the static complexity ranking and rewrite suggestion, then click **Inspect** to read the real release assembly of both exported functions:

```superc,hotspot,inspect
@noinline
pub fn max_subarray_cubic(xs: []i64) i64 {
    let n = xs.len();
    let mut best: i64 = 0;
    for i in 0..n {
        for j in (i + 1)..(n + 1) {
            let mut sum: i64 = 0;
            for k in i..j {
                sum += xs[k];
            }
            if sum > best {
                best = sum;
            }
        }
    }
    return best;
}

@noinline
pub fn max_subarray_linear(xs: []i64) i64 {
    let mut best: i64 = 0;
    let mut cur: i64 = 0;
    for i in 0..xs.len() {
        let next = cur + xs[i];
        cur = if next > 0 { next } else { 0 };
        if cur > best {
            best = cur;
        }
    }
    return best;
}

pub fn main() i32 {
    let nums: [i64; 8] = [-2, 1, -3, 4, -1, 2, 1, -5];
    let slow = assert_no_alloc(max_subarray_cubic(nums[0..8]));
    let fast = assert_no_alloc(max_subarray_linear(nums[0..8]));
    println("cubic = {}, linear = {}", slow, fast);
    assert_eq(slow, fast);
    assert_eq(fast, 6);
    return 0;
}
```

Watch what happens across both tools:

1. **Click Hotspot:** `max_subarray_cubic` jumps straight to `#1` at `O(n^3) [loop(d=3)]`, and `hotspot` emits an exact `warning[prefix-sum]` rewrite suggestion (`O(n^3) -> O(n^2)`) pointing directly at `for k in i..j` and telling you to precompute `pref[k + 1] = pref[k] + xs[k]`. Taking that prefix-sum insight one step further (tracking the running best suffix instead of every `(i, j)` pair) collapses the algorithm all the way from `O(n^3)` to `O(n)` in `max_subarray_linear`.
2. **Click Inspect:** Because both kernels are `pub fn`, the optimizer keeps their standalone bodies instead of constant-folding them away into `main`. Compare `max_subarray_cubic` (three nested loops) against `max_subarray_linear` (a 4x-unrolled, branchless `csel`/`cmov` linear loop with zero slice bounds checks inside the loop).

You can also inspect one function at a time from the CLI:

```sh
super-c inspect my_app.spc -O3 --fn=max_subarray_linear
```

Want to see whether a flag like `-fno-vectorize` or `-fno-inline` changes the emitted instructions? Pass it directly to `super-c inspect` and compare the assembly side by side.

## Step 3: Lock In the Gain with `super-c bench` and `assert_no_alloc`

Once you replace the `O(n^3)` loop with the `O(n)` version, write a `@bench` function and save a JSONL baseline so future refactors can never silently regress it (click **Bench** to run it live):

```superc,no_run
import std::testing::bench as bench;

pub fn max_subarray_linear(xs: []i64) i64 {
    let mut best: i64 = 0;
    let mut cur: i64 = 0;
    for i in 0..xs.len() {
        let next = cur.wrapping_add(xs[i]);
        cur = if next > 0 { next } else { 0 };
        if cur > best {
            best = cur;
        }
    }
    return best;
}

@bench
pub fn bench_max_subarray(b: &mut bench::Bencher) {
    let mut data = Vector::<i64>::with_capacity(4096);
    for i in 0..4096i64 {
        data.push((i % 97) - 48);
    }
    let reps: i64 = 64;
    b.each(data.len() as i64 * reps);
    b.unit("elem");
    while b.running() {
        let mut acc: u64 = 0;
        for _ in 0..reps {
            acc ^= max_subarray_linear(&data) as u64;
        }
        bench::black_box(acc);
    }
}
# pub fn main() i32 { return 0; }
```

Run benchmarks and record a baseline:

```sh
SC_BENCH_LOG=baseline.jsonl super-c bench --filter=max_subarray
```

Later, after refactoring, compare against the saved baseline:

```sh
super-c bench --filter=max_subarray --against=baseline.jsonl
```

And wrap your hot path in `assert_no_alloc(...)` inside a `@test`: that turns *"this must never allocate"* from a sticky note on your monitor into a CI-enforced contract.

## Summary

- Start with `super-c hotspot --static` (Big-O ranking, `[alloc-in-loop]`, and exact rewrite suggestions) and `--sample` (999 Hz native profiler).
- Mark kernels `pub fn` (or pass `--fn=...`) when inspecting with `super-c inspect -O3` so you see their real standalone loop assembly instead of a constant-folded `main`.
- Guard hot paths permanently with `assert_no_alloc(...)` and `super-c bench --against=baseline.jsonl`.

---

That wraps up **Part II**. You now know ownership, modules, error handling, collections, generics, interfaces, closures, testing, docs, linting, auditing, profiling, and disassembly.

Ready for **Part III**? That's where Super-C takes off its mild-mannered glasses and starts showing off: compile-time execution, mathematical proofs, M:N coroutines, portable SIMD, constant-time cryptography, and zero-friction C FFI.
