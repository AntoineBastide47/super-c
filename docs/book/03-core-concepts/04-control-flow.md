# 3.4 Control Flow

Control flow in Super-C looks familiar enough that you can read it immediately, minus the classic C traps (no dangling-else without braces, no accidental `switch` fallthrough, no `if (x = 5)` disasters).

## `if` / `else`: Statement and Expression

Braces are mandatory, parentheses around conditions are unnecessary (and `super-c fmt` removes them), and `if` works both as a statement and as a value expression:

```superc
pub fn main() i32 {
    let score = 88;
    let grade = if score >= 90 {
        "A"
    } else if score >= 80 {
        "B"
    } else {
        "C"
    };
    println("Score {} -> Grade {}", score, grade);
    return 0;
}
```

## `while`, `loop`, and `for`

Super-C gives you three loops, each with a clear job:

- **`while cond { ... }`**: repeat while a condition holds.
- **`loop { ... }`**: infinite loop until `break` (and `loop` can return a value via `break value;`!).
- **`for x in iter { ... }`**: iterate over a range (`0..n`, `0..=n`), a slice, an array, a `Vector`, or any `Iterator`.

```superc
pub fn main() i32 {
    // Exclusive range: 0, 1, 2, 3, 4
    let mut exclusive_sum = 0;
    for i in 0..5 {
        exclusive_sum += i;
    }

    // Inclusive range: 1, 2, 3, 4, 5
    let mut inclusive_sum = 0;
    for i in 1..=5 {
        inclusive_sum += i;
    }

    // `loop` as an expression with `break value;`
    let mut n = 1;
    let first_pow2_over_100 = loop {
        if n > 100 {
            break n;
        }
        n *= 2;
    };

    println("excl={} incl={} pow2={}", exclusive_sum, inclusive_sum, first_pow2_over_100);
    return 0;
}
```

### Labeled Loops

When you are two loops deep and need to bail out of the outer loop without inventing `let mut found_it_really_stop_now = false;` label the outer loop:

```superc
pub fn main() i32 {
    let mut pair = (-1, -1);
    'outer: for i in 0..5 {
        for j in 0..5 {
            if i * j == 12 {
                pair = (i, j);
                break 'outer;
            }
        }
    }
    println("First product of 12: ({}, {})", pair.0, pair.1);
    return 0;
}
```

## `switch`, `if let`, and `while let`

`switch` is Super-C's pattern-matching workhorse. It never falls through, requires exhaustiveness, supports ranges (`0..=9`), alternatives (`|`), guards (`if cond`), and works on integers, enums, tuples, slices, and references:

```superc
fn classify_http(code: u16) str<'static> {
    return switch code {
        200..=299 => "success",
        300..=399 => "redirect",
        404 => "not found",
        400..=499 => "client error",
        500..=599 => "server error",
        _ => "unusual",
    };
}

pub fn main() i32 {
    println("200: {}", classify_http(200));
    println("404: {}", classify_http(404));
    println("503: {}", classify_http(503));

    // `if let` for when you only care about one pattern
    let parsed = "123".parse_u64();
    if let Some(v) = parsed {
        println("Parsed value: {}", v);
    }

    // `matches(val, pat)` returns a bool
    let is_ok = matches(204u16, 200..=299);
    println("204 is ok: {}", is_ok);
    return 0;
}
```

## Break It on Purpose

Unlike C, a `switch` statement ends at its closing `}`, with no trailing semicolon and no accidental fallthrough:

```superc,compile_fail
pub fn main() i32 {
    let x = 2;
    switch x {
        1 => println("one"),
        2 => println("two"),
    }
    return 0;
}
```

Because `x` is an `i32`, covering only `1` and `2` leaves roughly four billion unhandled integers, so the compiler demands a catch-all arm `_ => ...`.

## Summary

- `if` and `switch` work as both statements and value expressions.
- `for` iterates ranges (`0..n`, `0..=n`) and collections directly; `loop` can return a value via `break expr;`.
- Use `'label:` for multi-level `break`/`continue`, `if let`/`while let` for single-pattern checks, and `matches(v, pat)` for boolean tests.
