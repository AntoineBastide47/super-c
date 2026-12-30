# Vector Math, Masked Memory, and Matrix Ops

Adding and multiplying vectors is the appetizer. Real numerical workloads (audio DSP, physics, ML inference, image pipelines, compression) need **transcendental math (`exp`, `sin`, `log`)**, **tail-safe masked loads**, **lane shuffles**, and **matrix multiplies**. Super-C ships all four in `std::simd`, portable and tested across every architecture.

## Portable Vector Math (`std::simd::math`)

Calling scalar `libm`'s `expf()` four times in a loop destroys your vectorization pipeline. `std::simd::math` gives you **branch-free, bit-identical** vectorized elementary functions (`exp`, `log`, `sin`, `cos`, `tan`, `sincos`, `pow`, `atan2`, `tanh`, `erf`, and more) in three explicit accuracy tiers so you never have to guess the speed/precision trade-off:

| Tier | Module | Accuracy | Best for |
|---|---|---|---|
| **Precise** | `std::simd::math` | ≤ 1.0 ULP (C Annex F) | Scientific & financial kernels |
| **Balanced** | `std::simd::math::balanced` | ≤ 3.5 ULP | General audio / graphics / ML |
| **Fast** | `std::simd::math::fast` | rel 2⁻¹¹ (`f32`) / 2⁻²² (`f64`) | Real-time shaders & activations |

```superc
import std::simd::math as vmath;

pub fn main() i32 {
    let x: f32x4 = [0.0, 1.0, 2.0, 3.0];
    let e = vmath::exp(x);
    let back = vmath::log(e);

    println("exp([0,1,2,3]) = [{}, {}, {}, {}]", e[0], e[1], e[2], e[3]);
    assert(back[2] > 1.9999f32 && back[2] < 2.0001f32);
    return 0;
}
```

## Handling Tails Without Ugly Scalar Loops: `load_or` and Masked Memory

Every SIMD loop eventually reaches the last 1, 2, or 3 elements at the end of a slice. Instead of writing a duplicated scalar tail loop, you can use **`simd::load_or`** (which safely fills out-of-bounds lanes with a fallback value and **never traps**!) or **`simd::load_masked` / `simd::store_masked`** (where inactive lanes never even touch memory):

```superc,inspect
import std::simd as simd;

@noinline
pub fn sum_tail4(tail: []i32) i32 {
    // Reads available elements safely and fills out-of-bounds lanes with 0!
    let v = simd::load_or::<i32, 4>(tail, 0, i32x4::splat(0));
    return simd::reduce_add(v);
}

pub fn main() i32 {
    let tail: [i32; 3] = [10, 20, 30];
    let total = sum_tail4(tail[0..3]);
    println("load_or sum = {}", total);
    assert_eq(total, 60);
    return 0;
}
```

## Rearrangement: Swizzles, Shuffles, and Interleaved Loads

Need to process RGBA pixels (`r0, g0, b0, a0, r1, g1, b1, a1...`) without crying over AoS-to-SoA conversions?

- `simd::load_interleaved4` / `store_interleaved4` de-interleave 4 channels straight into 4 separate SIMD registers (`r`, `g`, `b`, `a`) in one shot.
- `simd::reverse(v)`, `simd::slide::<K>(a, b)`, `simd::interleave_low`/`high`, `simd::zip`/`unzip`, and dynamic `swizzle_or_zero` let you permute lanes cleanly.

## Cross-ISA Determinism by Default

Floating-point SIMD has a notorious trap in other languages: run the same physics engine, audio synthesizer, or simulation on an Apple Silicon laptop, an x86 server, and a browser in WebAssembly, and tiny hardware differences quietly snowball into totally different outcomes:

- x86 `minps` returns the second operand on NaN or `-0.0` vs `+0.0`, while ARM NEON `fminnm` and Wasm `pmin` each make different choices.
- Silent FMA contraction turns `a * b + c` into a single-rounded operation on FMA-capable CPUs and a double-rounded operation on older chips.
- Out-of-range float-to-integer casts return `0x80000000` on x86, saturate on ARM, and trap in Wasm.
- Hardware reciprocal estimates (`rcpps` vs `frecpe`) disagree in the low mantissa bits across vendors.

Super-C's default **`std::simd`**, **`std::simd::math`**, and **`std::simd::matrix`** eliminate this entire class of bugs by guaranteeing **bit-for-bit identical results across x86_64, aarch64, wasm32, and C11** (NaN payloads aside):

- **Explicit IEEE-754 min/max:** `min_num` / `max_num` follow IEEE minimumNumber/maximumNumber (including `-0.0` vs `+0.0`), while `minimum` / `maximum` propagate NaN identically everywhere.
- **No surprise FMA contraction:** `a * b + c` always rounds twice; call `a.fma(b, c)` explicitly when you want a single-rounded fused multiply-add.
- **Fixed reduction order:** `reduce_add_ordered` folds left-to-right; `reduce_add_tree` folds pairwise in a fixed balanced tree so parallel sums never drift between CPUs.
- **Defined edge cases:** `cast` / `narrow_saturating` and `swizzle_or_zero` behave identically on out-of-range lanes across every architecture, and `std::simd::matrix` float products match ordered FMA chains bit-for-bit.

## Opt-In Hardware Speed: `std::simd::approx`

Sometimes you genuinely do not care whether a particle shader or neural-net activation differs by 1 ULP between AVX2 and NEON: you just want raw silicon instructions with zero NaN-normalization or saturation glue.

That is what **`std::simd::approx`** (and **`std::math::approx`** for `Vec`, `Quat`, and `Mat4`) is for. Every function in `approx` is still **100% memory-safe, trap-free, and UB-free** (including under C emission), and it is **rejected in `const fn` / compile-time evaluation** so compile-time constants stay strictly deterministic across build machines.

| Behavior | Standard `std::simd` | Opt-in `std::simd::approx` |
|---|---|---|
| Cross-ISA bit identity | **Guaranteed** (x86_64, aarch64, wasm32, C11) | Target ISA and CPU-feature dependent |
| NaN / `-0.0` in `min`, `max`, `clamp` | Exact IEEE-754 (`min_num` / `minimum`) | Raw hardware `min` / `max` / `clamp` |
| Multiply-add (`a * b + c`) | Explicit `fma` vs two roundings | `mul_add` / `mul_sub` (contracts when FMA exists) |
| Reciprocal / inverse sqrt | Exact `1.0 / v`, `1.0 / v.sqrt()` | `rcp`, `rsqrt` (~8 to 14 bits) and `rcp_nr`, `rsqrt_nr`, `div` (~22 to 23 bits on `f32`) |
| Float-to-int truncation & swizzle | Checked / saturating / `swizzle_or_zero` | `trunc_to_i32`..`u64`, `narrow`, `swizzle` (no clamping glue) |
| Horizontal float reductions | Fixed `reduce_*_ordered` / `reduce_*_tree` | `reduce_add`, `reduce_mul`, `reduce_min`, `reduce_max` (hardware tree order) |
| Allowed in `const fn`? | Yes | **No** (keeps CTFE 100% deterministic) |

```superc,inspect
import std::simd::approx as approx;

@noinline
pub fn fast_scale_sum(v: f32x4) f32 {
    // Fast hardware 1/sqrt(v) refined with one Newton-Raphson step (~22-23 bits on f32).
    let inv_sqrt = approx::rsqrt_nr(v);
    let scaled = approx::mul_add(inv_sqrt, f32x4::splat(10.0), f32x4::splat(1.0));
    let clamped = approx::clamp(scaled, f32x4::splat(0.0), f32x4::splat(5.0));
    return approx::reduce_add(clamped);
}

pub fn main() i32 {
    let v: f32x4 = [4.0, 9.0, 16.0, 25.0];
    let inv_sqrt = approx::rsqrt_nr(v);
    let total = fast_scale_sum(v);

    println("rsqrt_nr([4,9,16,25]) = [{}, {}, {}, {}]", inv_sqrt[0], inv_sqrt[1], inv_sqrt[2], inv_sqrt[3]);
    println("clamped sum = {}", total);
    assert(inv_sqrt[0] > 0.499f32 && inv_sqrt[0] < 0.501f32);
    return 0;
}
```

For linear algebra and 3D graphics, **`std::math::approx`** builds the same opt-in contract on top of `std::simd::approx` and `std::simd::math::fast` (giving you fast `normalize`, `inversesqrt`, `dot`, `mix`, `reflect`, matrix multiplies, and quintic `slerp`).

## Linear Algebra and 3D Math (`std::math` and `std::math::approx`)

When you are writing a renderer, physics engine, or robotics controller, raw `f32x4` registers are the wrong level of abstraction. **`std::math::all`** provides SIMD-accelerated vectors (`vec2`/`vec3`/`vec4`, `dvec2`..`dvec4`), matrices (`mat2`/`mat3`/`mat4`), quaternions (`quat`), dual quaternions (`dualquat`), transforms, projections, splines, easing, color spaces, and intersection tests with the same bit-exact cross-ISA determinism by default.

When an inner graphics or animation loop wants hardware-speed FMA contraction, fast `rsqrt_nr` normalization, or quintic `slerp`, opt in per call with **`std::math::approx`** (deliberately excluded from `std::math::all` so you never drop determinism by accident):

```superc
import std::math::all as m;
import std::math::approx as mapprox;

pub fn main() i32 {
    // Deterministic 3D vectors, quaternions, and 4x4 transforms from std::math::all.
    let axis = m::normalize(m::vec3::new(0.0, 1.0, 0.0));
    let rot = m::angle_axis(1.5707963f32, axis); // 90 deg around Y
    let p = m::vec3::new(1.0, 0.0, 0.0);
    let rotated = rot * p;

    let xf = m::translate_matrix(m::vec3::new(10.0, 0.0, 0.0)) * m::mat4_cast(rot);
    let world = xf * m::vec4::new(p.x(), p.y(), p.z(), 1.0);

    // Opt-in hardware speed via std::math::approx (fast normalize, FMA mul, quintic slerp).
    let half_rot = mapprox::slerp(m::quat::identity(), rot, 0.5f32);
    let fast_world = mapprox::mul(xf, m::vec4::new(p.x(), p.y(), p.z(), 1.0));
    let fast_dir = mapprox::normalize(m::vec3::new(3.0, 4.0, 0.0));

    println("rotated = ({}, {}, {})", rotated.x(), rotated.y(), rotated.z());
    println("world = ({}, {}, {}), half_rot.w = {}", world.x(), world.y(), world.z(), half_rot.w);
    println("fast_world.x = {}, fast_dir = ({}, {})", fast_world.x(), fast_dir.x(), fast_dir.y());
    assert(fast_world.x() > 9.999f32 && fast_world.x() < 10.001f32);
    assert(fast_dir.x() > 0.599f32 && fast_dir.x() < 0.601f32);
    return 0;
}
```

## Built-In Matrix Products (`std::simd::matrix`)

Need dense matrix multiplication? `std::simd::matrix` (`mul_f32`, `mul_f64`, `mul_add_f32`, `mul_i8`, `transpose_f32`) automatically dispatches from portable SIMD all the way up to Apple/ARM **SME2** and Linux x86 **AMX** matrix tiles when your CPU has them, while keeping float results bit-identical to ordered FMA chains!

## Summary

- Default `std::simd`, `std::simd::math` (`precise`, `balanced`, `fast`), and `std::simd::matrix` are **bit-for-bit deterministic** across x86_64, aarch64, wasm32, and C11.
- `simd::load_or`, `load_masked`, `store_masked`, `gather`, and `scatter` handle partial tails and sparse indexing safely.
- Opt into `std::simd::approx` (and `std::math::approx`) when you want raw hardware estimates, hardware min/max, or fast reductions without sacrificing memory safety or trap-freedom.
