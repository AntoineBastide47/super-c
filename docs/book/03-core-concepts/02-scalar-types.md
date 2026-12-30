# 3.2 Scalar Types, Literals, and Conversions

C has `short`, `int`, `long`, `long long`, and the eternal trivia question *"how many bits is `long` on Windows vs Linux?"* (Spoiler: 32 on Windows, 64 on Linux, and responsible for roughly four million gray hairs.)

Super-C refuses to play guessing games with bit widths. Every integer type wears its exact size and sign right on its nametag.

## Integers

| Signed | Unsigned | Bit width |
|---|---|---|
| `i8` | `u8` | 8 |
| `i16` | `u16` | 16 |
| `i32` | `u32` | 32 |
| `i64` | `u64` | 64 |
| `i128` | `u128` | 128 |
| `isize` | `usize` | Pointer width (64-bit native, 32-bit on `wasm32`) |

You can write literals in decimal, hex (`0xFF`), binary (`0b1010_0101`), octal (`0o755`), or byte form (`b'A'`), with `_` separators anywhere for readability, and optional type suffixes (`42u64`, `7i8`):

```superc
pub fn main() i32 {
    let population: u64 = 8_000_000_000;
    let mask: u32 = 0xDEAD_BEEF;
    let flags: u8 = 0b1011_0001;
    let letter: u8 = b'S';

    println("pop={} mask={} flags={} letter={}", population, mask, flags, letter);
    return 0;
}
```

### Overflow Is Not a Magic Trick

By default, **in both debug and release builds**, arithmetic overflow panics instead of silently wrapping around or triggering C's signed-overflow undefined behavior. When you *want* modular arithmetic (hashes, ring buffers, checksums), say so explicitly:

```superc
pub fn main() i32 {
    let x: u8 = 250;
    let wrapped = x.wrapping_add(10);
    let clamped = x.saturating_add(10);
    let checked = x.checked_add(10);

    println("wrapping={} saturating={} checked_is_none={}", wrapped, clamped, checked.is_none());
    return 0;
}
```

## Floating-Point Numbers, `bool`, and `char`

- **`f32` and `f64`**: IEEE-754 single and double precision (`f64` is the default for unsuffixed float literals like `3.14`).
- **`bool`**: `true` or `false` (1 byte). No implicit `if 1`; conditions must actually be `bool`.
- **`char`**: a 1-byte ASCII character (`'A'`, `'S'`, `'\n'`), matching C's `char`; multi-byte Unicode text lives in UTF-8 `str` and `String`.

```superc
pub fn main() i32 {
    let ratio: f64 = 22.0 / 7.0;
    let ready: bool = true;
    let glyph: char = 'S';

    println("ratio={} ready={} glyph={}", ratio, ready, glyph);
    return 0;
}
```

## Arbitrary-Width Numbers: `Int<N>`, `UInt<N>`, and `Float<E, F>`

Need 24-bit audio samples, 256-bit cryptographic scalars, 16-bit ML weights (`f16` / `bf16`), or 128-bit quadruple-precision math? Super-C ships generic arbitrary-width numeric types in the standard library:

- **Arbitrary-width integers (`Int<N>` and `UInt<N>`):** support any bit width `N` from **1 to 1024**. Common power-of-two aliases (`i128`, `i256`, `i512`, `i1024` and `u128`, `u256`, `u512`, `u1024`) are already in the prelude, and you can alias any custom width yourself (`type u24 = UInt<24>;`, `type i48 = Int<48>;`).
- **Custom numeric literal suffixes (`i<N>` and `u<N>`):** the lexer and typechecker recognize **any** `i<N>` or `u<N>` suffix with `1 <= N <= 1024` (such as `192u256`, `42u24`, or `-7i48`) and resolve it straight to `Int<N>` or `UInt<N>`, range-checking the literal at compile time even past 64 bits. Because `type u24 = UInt<24>;` is a transparent alias, naming your alias `u<N>` or `i<N>` lets literals with that suffix work natively with zero boilerplate.
- **Arbitrary-width floats (`Float<E, F>` and `Float<E, F, FAMILY>`):** parameterize exponent (`E`) and significand (`F`) bits directly. The prelude provides `f16` (`Float<5, 10>`), `bf16` (`Float<8, 7>`), `f128` (`Float<15, 112>`), `f256` (`Float<19, 236>`), `f8e5m2` (`Float<5, 2>`), and finite-only `f8e4m3fn` (`Float<4, 3, FINITE_ONLY>`), and you can define custom formats like `type f24 = Float<7, 16>;`.

```superc
type u24 = UInt<24>;
type i48 = Int<48>;

fn make_key() u256 {
    return 192u256;
}

fn add_sample(a: u24, b: u24) u24 {
    return a + b;
}

pub fn main() i32 {
    let key = make_key();
    let sample = add_sample(100u24, 92u24);
    let offset: i48 = -42i48;
    let half = f16::from_f32(1.5);
    let quad = f128::from_f64(2.25) + f128::from_f64(0.75);

    println("key={} sample={} offset={} half={} quad={}", key, sample, offset, half.to_f32(), quad.to_f64());
    assert_eq(key.to_u64(), 192u64);
    assert_eq(sample.to_u64(), 192u64);
    assert_eq(quad.to_f64(), 3.0);
    return 0;
}
```

Just like built-in integers, `Int<N>` and `UInt<N>` panic on overflow by default (with `wrapping_*`, `saturating_*`, and `checked_*` methods), support lossless widening (`u128` -> `u256`), and work inside `const fn` and `static_assert`.

## Lossless Widening vs Explicit `as` Casts

Super-C draws a sharp, sensible line between conversions that can never lose data and conversions that can:

- **Lossless widening is implicit** (`u8` -> `u16` -> `u32` -> `u64`, `i16` -> `i32` -> `i64`, `f32` -> `f64`, `u8` -> `i16`). You do *not* need `as` to widen a small integer; in fact, `super-c lint` flags redundant casts.
- **Narrowing or sign-changing requires `as`** (`big as u16`, `signed as usize`, `float_val as i32`). Writing `as` tells the reader *"I know bits may be truncated or reinterpreted here."*

```superc
pub fn main() i32 {
    let small: u8 = 200;
    let wide: u64 = small;          // lossless: no cast needed
    let signed_wide: i32 = small;   // u8 fits completely in i32: lossless!
    let truncated: u8 = 300u32 as u8; // narrowing: explicit `as` -> 44

    println("wide={} signed_wide={} truncated={}", wide, signed_wide, truncated);
    return 0;
}
```

## Break It on Purpose

Try sneaking a `u32` into a `u8` without `as`, or sticking an integer directly into an `if`:

```superc,compile_fail
pub fn main() i32 {
    let big: u32 = 300;
    let tiny: u8 = big;
    println("{}", tiny);
    return 0;
}
```

The compiler stops you cold: `mismatched types: expected 'u8', found 'u32'`.

## Summary

- Every integer type names its exact bit width (`i8`..`i128`, `u8`..`u128`, `isize`, `usize`), and `Int<N>` / `UInt<N>` (`1..=1024`) plus `Float<E, F>` extend that to arbitrary widths with native `i<N>` / `u<N>` literal suffixes (`192u256`, `42u24`).
- Overflow panics by default; use `wrapping_*`, `saturating_*`, or `checked_*` when you want modular or saturating math.
- Lossless widenings are implicit; narrowing and sign changes require `as`.
