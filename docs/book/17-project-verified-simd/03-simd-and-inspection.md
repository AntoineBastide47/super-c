# 17.3 Vectorizing the Hot Loop and Inspecting Assembly

Our final step: turn the clamping + accumulation hot loop into branchless portable SIMD (`Simd<i32, 4>` / `i32x4`), verify it allocates **zero** bytes with `assert_no_alloc`, and inspect its generated machine code!

```superc,hotspot,inspect
import std::simd as simd;

@noinline
pub fn clamped_sum_simd(xs: []i32, lo: i32, hi: i32) i64
    requires lo <= hi
{
    let vlo = i32x4::splat(lo);
    let vhi = i32x4::splat(hi);
    let mut acc = i64x4::splat(0);
    let mut i: usize = 0;

    while xs.len() - i >= 4
        invariant i <= xs.len()
    {
        let v = simd::load::<i32, 4>(xs, i);
        // Branchless lane-wise clamping!
        let c = v.max(vlo).min(vhi);
        // Widen i32x4 -> i64x4 before adding so large sums never overflow i32!
        acc = acc.wrapping_add(c.widen::<i64>());
        i += 4;
    }

    let mut total = simd::reduce_add(acc);
    while i < xs.len()
        invariant i <= xs.len()
    {
        let mut x = xs[i];
        if x < lo { x = lo; }
        if x > hi { x = hi; }
        total = total.wrapping_add(x);
        i += 1;
    }
    return total;
}

pub fn main() i32 {
    let raw: [i32; 10] = [-500, 10, 20, 30, 40, 50, 60, 70, 80, 9999];
    let total = assert_no_alloc(clamped_sum_simd(raw[0..10], 0, 100));
    // 0 + 10 + 20 + 30 + 40 + 50 + 60 + 70 + 80 + 100 = 460
    println("SIMD clamped sum = {}", total);
    assert_eq(total, 460);
    return 0;
}
```

## Verify Your Work Like a Systems Engineer

Before shipping Pulse, run the four built-in Super-C quality gates:

1. Run every test with leak checking turned up to fatal:

```sh
SC_LEAK_CHECK=fatal super-c test --quiet
```

2. Check static Big-O complexity and confirm zero allocations entered loops:

```sh
super-c hotspot --static
```

3. Verify your Trusted Computing Base (zero `unsafe` in the entire app):

```sh
super-c audit
```

4. Inspect the ARM64 or x86-64 AVX2 instructions of your SIMD loop:

```sh
super-c inspect -O3 --fn=clamped_sum_simd
```

```sh
super-c inspect -O3 --target=linux --arch=x86_64 --target-feature=+avx2 --fn=clamped_sum_simd
```

Look at what you just built in under 100 lines of readable, dependency-free Super-C:

- **Zero `unsafe` blocks** (confirmed by `super-c audit`)
- **Zero heap allocations in the hot loop** (enforced by `assert_no_alloc` and `hotspot`)
- **Mathematically proved invariants** (`lo <= hi`, `min <= max`, no overflow, no div-by-zero)
- **True multi-core parallelism** (`launch` + lock-free `Channel` + `parallel::reduce`)
- **Portable native SIMD** compiling to NEON, AVX2, or Wasm `v128` from one single binary

---

**Congratulations, you've finished The Super-C Book!** Keep the three quick-reference appendices below handy whenever you need a syntax refresher, an attribute lookup, or a translation table from C, C++, or Rust.
