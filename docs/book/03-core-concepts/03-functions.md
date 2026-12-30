# 3.3 Functions, Parameters, and Return Values

Functions in Super-C are refreshingly direct: parameters always declare their types, the return type sits right after the closing parenthesis (no `->`), and returning a value always uses `return`.

```superc
fn greet(name: str, times: u32) {
    for _ in 0..times {
        println("Hello, {}!", name);
    }
}

fn square(n: i64) i64 {
    return n * n;
}

pub fn main() i32 {
    greet("Systems Programmer", 2);
    println("9 squared = {}", square(9));
    return 0;
}
```

## Returning Multiple Values (Tuples)

Need to return two or three results without inventing a one-off `struct DivModResult`? Return a tuple directly, with `return a, b;` (sugar for `return (a, b);`):

```superc
fn min_max(xs: []i64) (i64, i64) {
    let mut lo = xs[0];
    let mut hi = xs[0];
    for i in 1..xs.len() {
        if xs[i] < lo {
            lo = xs[i];
        }
        if xs[i] > hi {
            hi = xs[i];
        }
    }
    return lo, hi;
}

pub fn main() i32 {
    let nums: [i64; 5] = [14, -3, 99, 7, 42];
    let (lo, hi) = min_max(nums);
    println("min={}, max={}", lo, hi);
    return 0;
}
```

You can also name return values in the signature (`fn split(n: i64) (half: i64, rem: i64)`) and write a bare `return;` once they are assigned.

## Value Blocks vs Function Bodies

Inside expressions (like an `if` branch, a `switch` arm, or a `{ ... }` block), the last expression without a semicolon is that block's value:

```superc
pub fn main() i32 {
    let temp_c = 28;
    let verdict = if temp_c > 30 {
        "melt"
    } else if temp_c > 20 {
        "pleasant"
    } else {
        "jacket weather"
    };
    println("Verdict: {}", verdict);
    return 0;
}
```

If you accidentally leave a trailing `;` in a value block where a value is expected, the compiler tells you straight: *"this block ends in ';', so it has no value: remove the ';'"*. Function bodies are the deliberate exception: they always use `return`.

## The Pipe Operator (`|>`)

Ever written `format_output(sort_items(filter_valid(parse(raw))))` and felt your eyes cross trying to read it inside-out? Super-C includes the left-associative pipe operator `|>`. It feeds the left side as the **first argument** of the call on the right (`a |> f(b)` desugars directly to `f(a, b)`, and `a |> f` desugars to `f(a)`):

```superc
fn add(x: i64, y: i64) i64 {
    return x + y;
}

fn double(x: i64) i64 {
    return x * 2;
}

fn clamp_max(x: i64, cap: i64) i64 {
    return if x > cap { cap } else { x };
}

pub fn main() i32 {
    let result = 10 |> add(7) |> double |> clamp_max(30);
    println("Pipeline result: {}", result);
    return 0;
}
```

Reads left-to-right, compiles with zero overhead.

## Guaranteed Tail Recursion (`@tail_recurse`)

Every self-tail-recursive call in Super-C automatically compiles to a constant-stack jump in *every* profile (even `debug`!). Want the compiler to **guarantee** you didn't accidentally break tail-call optimization with a hidden post-call operation? Slap `@tail_recurse` on the function:

```superc
@tail_recurse
fn sum_to(n: u64, acc: u64) u64 {
    if n == 0 {
        return acc;
    }
    return sum_to(n - 1, acc + n);
}

pub fn main() i32 {
    println("sum 1..=1_000_000 = {}", sum_to(1_000_000, 0));
    return 0;
}
```

A million recursive calls, one stack frame, zero stack overflow. (And `@tail_call` extends the same guarantee to mutual and indirect tail calls!)

## Break It on Purpose

Forgetting a `return` on one branch of a non-`void` function is always a compile error:

```superc,compile_fail
fn sign(x: i32) i32 {
    if x > 0 {
        return 1;
    }
    if x < 0 {
        return -1;
    }
}
```

## Summary

- Return types follow `(...)` with no `->`; omit for `void`; always return with `return`.
- Multi-value returns use tuples (`fn f() (A, B)` and `return a, b;`).
- `|>` chains calls left-to-right; `@tail_recurse` and `@tail_call` guarantee constant-stack jumps.
