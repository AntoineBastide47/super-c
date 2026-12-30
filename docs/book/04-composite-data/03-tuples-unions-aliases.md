# 4.3 Tuples, Unions, Pattern Types, and Aliases

Not every piece of data deserves a grand ceremonial `struct` declaration. Sometimes you just want a quick pair of values, a type alias for sanity, a C-style untagged union for bit-twiddling, or a numeric type whose range is baked directly into the type system.

## Tuples

Tuples group up to 8 values of any types: `(A, B)`, `(i32, str, bool)`, and so on. Access elements by position (`.0`, `.1`, `.2`) or destructure with `let (a, b) = ...`:

```superc
pub fn main() i32 {
    let entry: (str, i32, bool) = ("oxygen", 8, true);
    let (name, atomic_num, breathable) = entry;

    println("{} (#{}) breathable={} (via .1: {})", name, atomic_num, breathable, entry.1);
    return 0;
}
```

Tuples automatically support `Eq`, `Ord` (lexicographic), `Hash`, `Clone`, `Default`, and `Format` whenever their element types do.

## Type Aliases (`type`)

`type` gives a shorter, clearer name to an existing type. It is a transparent alias (not a distinct newtype):

```superc
type Millis = u64;
type ScoreRow = (str, Vector<u32>);

fn elapsed(start: Millis, end: Millis) Millis {
    return end - start;
}

pub fn main() i32 {
    let dt: Millis = elapsed(1000, 1450);
    let mut row: ScoreRow = ("team-a", Vector::new());
    row.1.push(10);
    println("dt={}ms team={} scores={}", dt, row.0, row.1.len());
    return 0;
}
```

## Untagged Unions (`union`)

When you need raw bit reinterpretation or C-compatible overlapping storage, Super-C provides `union`. Because the compiler stores no tag to track which member is active, an owning field (like `String`) inside a union requires an explicit `Free` conformance so Super-C never guesses which destructor to run:

```superc
union FloatBits {
    pub f: f32,
    pub u: u32,
}

pub fn main() i32 {
    let fb = FloatBits { f: 1.0f32 };
    println("1.0f32 in bits = {}", fb.u);
    return 0;
}
```

(In everyday code, prefer `1.0f32.to_bits()` or `std::mem::ptr::bit_cast` over manual unions; save `union` for C interop and low-level data structures.)

## Pattern Types (Range-Constrained Scalars)

Ever wished you could tell the type system *"this number is a percentage between 0 and 100, and I never want to check `<= 100` again"*? Super-C supports **pattern types** (`T is pat`):

```superc
type Percent = u8 is 0..=100;

fn describe(p: Percent) str<'static> {
    let v: u8 = p;
    return switch v {
        0 => "empty",
        1..=99 => "charging",
        100 => "full",
        _ => "unreachable",
    };
}

pub fn main() i32 {
    let battery: Percent = 85;
    println("Battery: {} ({}%)", describe(battery), battery as u8);
    return 0;
}
```

Assigning an out-of-range constant like `let bad: Percent = 150;` fails at compile time!

## Break It on Purpose

Putting an out-of-range value into a pattern type is rejected before the binary is even built:

```superc,compile_fail
type Percent = u8 is 0..=100;

pub fn main() i32 {
    let too_much: Percent = 150;
    println("{}", too_much as u8);
    return 0;
}
```

## Summary

- Tuples `(A, B, ...)` hold up to 8 values with `.0`/`.1` access and destructuring.
- `type Alias = Target;` creates transparent aliases.
- `union` provides C-compatible overlapping storage; `T is range` constrains scalar values in the type system.
