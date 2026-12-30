# Portable Simd<T, N> and Mask<N>

Auto-vectorization is a bit like asking a cat to fetch your slippers: occasionally it works brilliantly and you feel like a genius, and the other six days of the week you change one unrelated `if` statement and your 8× speedup quietly evaporates.

Super-C gives you **first-class portable SIMD** right in the prelude: **`Simd<T, N>`** and **`Mask<N>`**. You write clean, type-checked vector code once, and the compiler lowers it straight to NEON on ARM64, SSE/AVX2/AVX-512 on x86-64, or `v128` SIMD on WebAssembly, with **identical lane semantics on every target**.

## Creating, Combining, and Reducing Vectors

The prelude includes convenient aliases (`f32x4`, `f64x4`, `i32x4`, `u8x16`, `mask4`, etc.) for `Simd<T, N>` (any power-of-2 lane count `N` in `2..=64` up to 512 bits wide) and `Mask<N>`:

```superc
import std::simd as simd;

pub fn main() i32 {
    let a: f32x4 = [1.0, 2.0, 3.0, 4.0];
    let b: f32x4 = [10.0, 20.0, 30.0, 40.0];

    // Lane-wise arithmetic + scalar broadcast on either side!
    let c = a * b + 1.0f32;
    let sum = simd::reduce_add_ordered(c);

    println("c = [{}, {}, {}, {}], sum = {}", c[0], c[1], c[2], c[3], sum);
    assert_eq(sum, 304.0f32);
    return 0;
}
```

Notice `simd::reduce_add_ordered(c)`: in floating-point arithmetic, addition isn't associative (`(a + b) + c != a + (b + c)`). Super-C refuses to make horizontal float reductions silently depend on your CPU vendor:

- `reduce_add_ordered()` sums left-to-right deterministically.
- `reduce_add_tree()` sums pairwise in a balanced tree (faster, still deterministic across targets!).

## Fast Contiguous Loops with `simd::load` and `simd::store`

Loading four (or eight, or sixteen) elements from a slice checks the bounds **once per vector**, and Super-C's bounds-check elimination (BCE) erases even that check in a clean counted loop:

```superc,inspect
import std::simd as simd;

@noinline
pub fn dot_product(xs: []f32, ys: []f32) f32
    requires xs.len() == ys.len()
{
    let n = xs.len();
    let mut acc = f32x4::splat(0.0);
    let mut i: usize = 0;

    while n - i >= 4
        invariant i <= n
    {
        let vx = simd::load::<f32, 4>(xs, i);
        let vy = simd::load::<f32, 4>(ys, i);
        acc = vx.fma(vy, acc);
        i += 4;
    }

    let mut total = simd::reduce_add_tree(acc);
    while i < n
        invariant i <= n
    {
        total += xs[i] * ys[i];
        i += 1;
    }
    return total;
}

pub fn main() i32 {
    let a: [f32; 6] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    let b: [f32; 6] = [2.0, 2.0, 2.0, 2.0, 2.0, 2.0];
    let d = dot_product(a[0..6], b[0..6]);
    println("dot = {}", d);
    assert_eq(d, 42.0f32);
    return 0;
}
```

Look at `vx.fma(vy, acc)`: fused multiply-add with a single rounding, lowered directly to `fmla` on ARM64 or `vfmadd231ps` on x86-64 FMA!

## Branchless Selection with `Mask<N>`

Vectors don't have a single `bool` result for `a > b`: comparing four lanes gives you four booleans packed into a **`Mask<4>`** (`mask4`). Feed that mask to `mask.choose(when_true, when_false)` for branchless SIMD selection:

```superc,inspect
@noinline
pub fn clamp_nonneg(temps: i32x4) i32x4 {
    let zero = i32x4::splat(0);
    let is_neg: mask4 = temps.less_than(zero);
    // Replace negative readings with 0 without a single branch!
    return is_neg.choose(zero, temps);
}

pub fn main() i32 {
    let temps: i32x4 = [-5, 18, 42, 0];
    let is_neg: mask4 = temps.less_than(i32x4::splat(0));
    let clamped = clamp_nonneg(temps);

    println("clamped = [{}, {}, {}, {}], neg count = {}", clamped[0], clamped[1], clamped[2], clamped[3], is_neg.count());
    assert_eq(is_neg.count(), 1usize);
    assert_eq(clamped[0], 0);
    assert_eq(clamped[2], 42);
    return 0;
}
```

## Summary

- `Simd<T, N>` (aliased as `f32x4`, `i32x4`, `u8x16`, etc.) and `Mask<N>` are portable prelude types lowered directly to native vector instructions.
- `simd::load` / `simd::store` check all `N` lanes at once and optimize away checks inside loops.
- Use `mask.choose(t, f)` for branchless lane-wise conditionals and `reduce_add_ordered` / `reduce_add_tree` for deterministic reductions.
