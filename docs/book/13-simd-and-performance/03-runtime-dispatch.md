# Runtime CPU Dispatch (@target_feature and detect::dispatch)

You want your shipped binary to run cleanly on your user's 2016 laptop *and* scream at 512-bit AVX-512 or ARM DotProd speeds on their shiny 2026 workstation.

If you compile the whole binary with `--target-feature=+avx512f`, the 2016 laptop crashes with `SIGILL` (Illegal Instruction) on line 1. If you compile for baseline SSE2, the 2026 workstation runs with one hand tied behind its back.

Super-C solves this at two levels: **automatic portable multi-tier compilation** out of the box, and explicit **`@target_feature`** kernels with **`std::cpu::detect`** when you want full manual control.

## Portable Single-Binary SIMD on x86-64

You do not need an AVX-512 server to build an AVX-512-capable binary, and building on an AVX-512 server will not accidentally break older laptops. On x86-64, Super-C always keeps the default baseline at portable SSE2 unless you explicitly opt in to host-only codegen with `--target-cpu=native`. Because the native backend encodes SSE2, SSE4.2 (`x86-64-v2`), AVX2/FMA (`x86-64-v3`), and AVX-512 (`x86-64-v4+`) directly in software, compiling on a decade-old laptop, a cloud CI runner, or even an Apple Silicon Mac cross-compiling with `--target=linux --arch=x86_64` produces the exact same portable x86-64 binary.

In release builds (`super-c release`, or `-O2`/`-O3`/`-Os`), Super-C automatically multiversions SIMD functions across `x86-64-v2`, `x86-64-v3`, and `x86-64-v4+` on top of the baseline SSE2 fallback. At startup, the binary probes the running CPU once and dispatches each SIMD function (and `simd::dispatch_width` width selector) to the highest tier the user's machine supports, so an older CPU runs SSE4.2, a modern laptop runs AVX2, and a workstation runs AVX-512 from the exact same executable. Post-optimization function merging automatically deduplicates any tier clones whose generated instructions turn out identical, keeping binary size tight without sacrificing portability. You can override the emitted tiers with `--simd-dispatch=x86-64-v2,x86-64-v3` (or `--simd-dispatch=off` in CLI / `simd-dispatch` in `build.toml`), and raise the preferred AVX-512 register width from the default 256 bits to 512 bits with `--simd-width=512`.

## Detecting CPU Features at Runtime

`std::cpu::detect` probes the host CPU once at startup (lock-free, zero allocations, using `cpuid`/`xgetbv` on x86-64, `sysctlbyname` on Apple Silicon, `getauxval` on Linux/Android) and caches the bitmask in a single atomic word:

```superc
import std::cpu as cpu;
import std::cpu::detect as detect;

pub fn main() i32 {
    println("Host has AVX2?   {}", detect::has(cpu::Feature::Avx2));
    println("Host has NEON?   {}", detect::has(cpu::Feature::Neon));
    println("Host has Dotprod? {}", detect::has(cpu::Feature::Dotprod));
    return 0;
}
```

You can also query cache and core geometry without allocating a byte via `std::cpu::topology` (`logical_cores()`, `physical_cores()`, `cache_line_size()`, `llc_bytes()`).

## Writing Specialized Kernels with `@target_feature`

Tag a function with `@target_feature([cpu::Feature::Avx2, cpu::Feature::Fma])` (or a preset level like `cpu::X86_64_V3`), and the compiler compiles **just that function** with those instructions enabled!

Calling a `@target_feature` function from a baseline function requires `unsafe` (because you are promising the compiler you checked `detect::has(...)` first!). Calling it from another function that already requires the same features is completely safe, and `super-c lint` even flags redundant `unsafe` blocks when the caller already guarantees the feature!

```superc,inspect
import std::cpu as cpu;
import std::cpu::detect as detect;
import std::simd as simd;

@noinline
pub fn sum_scalar(xs: []i32) i64 {
    let mut total: i64 = 0;
    for x in xs {
        total += x;
    }
    return total;
}

@arch(x86_64)
@noinline
@target_feature([cpu::Feature::Avx2])
pub fn sum_avx2(xs: []i32) i64 {
    let mut acc = i64x4::splat(0);
    let mut i: usize = 0;
    while i + 4 <= xs.len() {
        let v = simd::load::<i32, 4>(xs, i).widen::<i64>();
        acc = acc + v;
        i += 4;
    }
    let mut total = simd::reduce_add(acc);
    while i < xs.len() {
        total += xs[i];
        i += 1;
    }
    return total;
}

@noinline
pub fn sum_best(xs: []i32) i64 {
    if ARCH == Arch::X86_64 {
        if detect::has(cpu::Feature::Avx2) {
            return unsafe sum_avx2(xs);
        }
    }
    return sum_scalar(xs);
}

pub fn main() i32 {
    let data: [i32; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
    let s = sum_best(data[0..8]);
    println("sum_best = {}", s);
    assert_eq(s, 36);
    return 0;
}
```

## Zero-Overhead Cached Dispatch (`detect::dispatch`)

If `sum_best` is called millions of times in a loop, you don't even want to check `detect::has(...)` on every call. `detect::dispatch(&mut CACHE, &table, fallback)` resolves the fastest supported function pointer **once**, caches it in a `static mut` with release/acquire atomics, and turns every subsequent call into one cheap indirect jump. Better yet, `super-c lint` verifies that every row in your dispatch table actually implies all the `@target_feature` requirements of its target function!

And when testing your fallback paths on a modern CPU? Set `SC_CPU_OFF` or `SC_SIMD_LEVEL` in your environment to simulate older hardware without hunting down a decade-old laptop on eBay!

## Summary

- Release builds on x86-64 default to a portable SSE2 baseline and automatically emit runtime-dispatched `x86-64-v2`, `x86-64-v3`, and `x86-64-v4+` SIMD clones (`--simd-dispatch`), independent of what CPU compiles the binary.
- `std::cpu::detect::has(...)` checks host ISA features lock-free with zero allocations.
- `@target_feature([...])` enables ISA extensions per function; calling from baseline code requires `unsafe` after a runtime feature check.
- `detect::dispatch` caches the best kernel once; `SC_CPU_OFF` / `SC_SIMD_LEVEL` let you test fallback paths on any machine.
