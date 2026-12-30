# Verifying and Measuring SIMD Performance

Writing `Simd<T, N>` code feels heroic until you discover that one subtle lane conversion silently fell back to a scalar loop, or that the auto-vectorizer already vectorized your plain `for` loop better than a hand-unrolled mess.

Super-C gives you direct compiler diagnostics to prove that your SIMD code actually emits vector instructions and actually beats scalar code on real hardware.

## Auto-Vectorization vs Explicit `Simd<T, N>`

Before reaching for explicit vectors everywhere, check what the optimizer already does with a plain loop, and compare it directly against an explicit `Simd<f32, 4>` kernel (click **Inspect** to compare both functions across x86-64 AVX2, ARM64 NEON, and Wasm SIMD128 right here):

```superc,inspect
import std::simd as simd;

@noinline
pub fn dot_scalar(a: []f32, b: []f32) f32
    requires a.len() == b.len()
{
    let mut sum: f32 = 0.0;
    for i in 0..a.len() {
        sum += a[i] * b[i];
    }
    return sum;
}

@noinline
pub fn dot_simd(a: []f32, b: []f32) f32
    requires a.len() == b.len()
{
    let mut acc = f32x4::splat(0.0);
    let mut i: usize = 0;
    while a.len() - i >= 4
        invariant i <= a.len()
    {
        let va = simd::load::<f32, 4>(a, i);
        let vb = simd::load::<f32, 4>(b, i);
        acc = va.fma(vb, acc);
        i += 4;
    }
    let mut sum = simd::reduce_add_tree(acc);
    while i < a.len()
        invariant i <= a.len()
    {
        sum += a[i] * b[i];
        i += 1;
    }
    return sum;
}

pub fn main() i32 {
    let a: [f32; 8] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
    let b: [f32; 8] = [8.0, 7.0, 6.0, 5.0, 4.0, 3.0, 2.0, 1.0];
    let s1 = dot_scalar(a[0..8], b[0..8]);
    let s2 = dot_simd(a[0..8], b[0..8]);
    println("scalar = {}, simd = {}", s1, s2);
    assert_eq(s1, 120.0);
    assert_eq(s2, 120.0);
    return 0;
}
```

Notice why `dot_simd` can be faster than `dot_scalar` on floats: IEEE-754 floating-point addition is not associative, so the auto-vectorizer will not silently re-associate `sum += a[i] * b[i]` in `dot_scalar` and change your rounding. With explicit `Simd<f32, 4>`, `fma`, and `reduce_add_tree`, you explicitly opt into 4-wide parallel accumulation while still keeping deterministic, cross-ISA results!

Inspect the generated x86-64 AVX2+FMA instructions for `dot_simd`:

```sh
super-c inspect kernel.spc --target=linux --arch=x86_64 --target-cpu=x86-64-v3 -O3 --fn=dot_simd
```

Inspect ARM64 NEON instructions for the exact same function from any machine:

```sh
super-c inspect kernel.spc --target=macos --arch=aarch64 -O3 --fn=dot_simd
```

Compare against auto-vectorization disabled:

```sh
super-c inspect kernel.spc -O3 -fno-vectorize --fn=dot_scalar
```

## Asking the Optimizer What Vectorized (`--opt-report`)

If a loop you expected to auto-vectorize didn't, don't guess why. Emit the deterministic JSONL optimization report during a release build (it does not alter a single compiled byte):

```sh
super-c release --opt-report=opt.jsonl
```

`opt.jsonl` records every vectorization, inlining, and bounds-check-elimination decision alongside its source location and reason, so you immediately see whether a loop was vectorized or rejected (for example, due to a loop-carried dependency or potential aliasing).

## Catching Silent Scalar Fallbacks (`SC_SIMD_TRACE`, `SC_SIMD_SCALAR`, `SC_SIMD_LEVEL`)

Super-C ships four environment switches built specifically for auditing and benchmarking SIMD lowering:

| Variable | Effect |
|---|---|
| `SC_SIMD_TRACE=1` | Reports SIMD operations that fell back to scalar during lowering. |
| `SC_SIMD_SCALAR=1` | Forces all vector operations onto their scalar lane loops at compile time so you can measure true SIMD speedup on identical source code. |
| `SC_SIMD_LEVEL=K` | Forces runtime x86-64 dispatch tier `K` (`0` = baseline SSE2, `1` = `x86-64-v2`, `2` = `x86-64-v3`, `3` = `x86-64-v4+`) at startup without changing binaries. |
| `SC_CPU_OFF=MASK` | Masks out specific CPU feature bits at runtime to test fallback paths on modern hardware. |

Benchmark your SIMD kernel head-to-head against a scalar baseline (click **Bench** to run it live):

```superc,no_run
import std::simd as simd;
import std::testing::bench as bench;

pub fn dot_simd(a: []f32, b: []f32) f32
    requires a.len() == b.len()
{
    let mut acc = f32x4::splat(0.0);
    let mut i: usize = 0;
    while a.len() - i >= 4
        invariant i <= a.len()
    {
        acc = simd::load::<f32, 4>(a, i).fma(simd::load::<f32, 4>(b, i), acc);
        i += 4;
    }
    let mut sum = simd::reduce_add_tree(acc);
    while i < a.len()
        invariant i <= a.len()
    {
        sum += a[i] * b[i];
        i += 1;
    }
    return sum;
}

@bench
pub fn bench_dot_simd(b: &mut bench::Bencher) {
    let mut xs = Vector::<f32>::with_capacity(4096);
    let mut ys = Vector::<f32>::with_capacity(4096);
    for i in 0..4096 {
        xs.push((i % 31) as f32 * 0.25);
        ys.push((i % 17) as f32 * 0.5);
    }
    assert_eq(xs.len(), ys.len());
    let reps: i64 = 64;
    b.each(xs.len() as i64 * reps);
    b.unit("elem");
    while b.running() {
        let mut acc: u64 = 0;
        for _ in 0..reps {
            acc ^= dot_simd(&xs, &ys).to_bits();
        }
        bench::black_box(acc);
    }
}
# pub fn main() i32 { return 0; }
```

Measure baseline SSE2 vs AVX2 on the exact same x86-64 binary:

```sh
SC_SIMD_LEVEL=0 SC_BENCH_LOG=sse2.jsonl super-c bench --filter=bench_dot_simd
SC_SIMD_LEVEL=2 super-c bench --filter=bench_dot_simd --against=sse2.jsonl
```

Or measure full SIMD vs forced scalar lowering on any architecture:

```sh
SC_SIMD_SCALAR=1 SC_BENCH_LOG=scalar.jsonl super-c bench --filter=bench_dot_simd
super-c bench --filter=bench_dot_simd --against=scalar.jsonl
```

## Summary

- Use `super-c inspect --target=... --arch=... -O3 --fn=...` to verify that your vector kernels emit real AVX2/AVX-512/NEON/Wasm SIMD128 instructions without bounds-check panics.
- Use `--opt-report=opt.jsonl` to inspect auto-vectorization, inlining, and BCE decisions in release builds.
- Use `SC_SIMD_TRACE=1` to spot scalar fallbacks, and compare `SC_SIMD_SCALAR=1` or `SC_SIMD_LEVEL=0` against full SIMD with `super-c bench --against=...`.
