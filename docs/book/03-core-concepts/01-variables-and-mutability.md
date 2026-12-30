# 3.1 Variables, Mutability, and Shadowing

In C, every variable is mutable by default, which is a bit like leaving every door in your house unlocked and putting a sign on the lawn saying *"Feel free to rearrange the furniture."* In Super-C, variables are **immutable by default**. If you want to change a binding later, you have to say `mut` out loud in front of the compiler.

This is not bureaucracy; it is a reading superpower. When you see `let total = compute();` in a 200-line function, you know without scrolling down that nobody secretly overwrites `total` sixty lines later.

## `let` vs `let mut`

```superc
pub fn main() i32 {
    let gravity = 9.81;
    let mut altitude = 100.0;

    altitude -= gravity;
    println("Altitude after 1 second: {}", altitude);
    return 0;
}
```

## Break It on Purpose

Try modifying an immutable binding and watch the compiler immediately blow the whistle:

```superc,compile_fail
pub fn main() i32 {
    let max_retries = 3;
    max_retries = 4;
    println("{}", max_retries);
    return 0;
}
```

Mutability is a property of the **binding**, not the type. An immutable binding refuses reassignment, refuses `&mut` borrows, and refuses `&mut self` method calls.

## Split Initialization (Assign-Once)

Sometimes you know a variable should never change *after* you compute its initial value, even if computing it takes an `if` branch. Super-C lets you declare a non-`mut` binding without an initializer and assign it **exactly once** along every path:

```superc
pub fn main() i32 {
    let mode: str;
    let fast = true;
    if fast {
        mode = "turbo";
    } else {
        mode = "scenic";
    }
    println("Selected mode: {}", mode);
    return 0;
}
```

Try assigning `mode` a second time, or reading it on a path where it wasn't assigned, and the compiler rejects it statically.

## Constants (`const`)

Constants are not merely "variables you promised not to change." A `const` must have an explicit type, must be computable at compile time, and can live at module scope or inside a function:

```superc
const SECONDS_PER_MINUTE: u64 = 60;
const MINUTES_PER_HOUR: u64 = 60;
const SECONDS_PER_HOUR: u64 = SECONDS_PER_MINUTE * MINUTES_PER_HOUR;

pub fn main() i32 {
    println("One hour has {} seconds.", SECONDS_PER_HOUR);
    return 0;
}
```

## Destructuring Bindings

When a function hands back a tuple (or you build one yourself), unpack it in one clean `let`:

```superc
fn divmod(a: i64, b: i64) (i64, i64) {
    return a / b, a % b;
}

pub fn main() i32 {
    let (quotient, remainder) = divmod(47, 5);
    println("47 = 5 * {} + {}", quotient, remainder);
    return 0;
}
```

And if a binding is intentionally unused (say you only care about the remainder), prefix it with `_` (or use `_` itself) so neither the linter nor your future self wonders whether you forgot it:

```superc
pub fn main() i32 {
    let (_, remainder) = (47 / 5, 47 % 5);
    println("Remainder: {}", remainder);
    return 0;
}
```

## Summary

- Bindings are immutable by default; add `mut` when you intend to mutate.
- Split initialization (`let x: T; ... x = v;`) enforces assign-once without needing `mut`.
- `const` items require an explicit type and fold at compile time.
