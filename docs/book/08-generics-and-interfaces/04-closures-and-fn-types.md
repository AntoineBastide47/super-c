# 8.4 Closures and Function Types

Passing behavior around as data (callbacks, custom sort comparators, iterator predicates, coroutine bodies) shouldn't require inventing a new `struct MyComparator` every time you want to reverse a sort order. Super-C gives you lightweight closures and clean, structural function types.

## Closures and Captures

A closure is written `|params| expr` (or `|params| { ... return val; }` for multi-statement bodies):

```superc
pub fn main() i32 {
    let offset = 10;
    let add_offset = |x: i32| x + offset; // captures `offset` by value (Copy)

    let mut hits = 0;
    let record = |x: i32| {
        if x > 0 {
            hits += 1; // mutating a local captures it by `&mut` automatically
        }
    };

    record(add_offset(5));
    record(-3);
    record(add_offset(1));
    println("hits = {}", hits);
    return 0;
}
```

## Four Ways to Accept a Callable

Super-C makes the cost and ownership of every callable parameter crystal clear:

| Signature form | Can capture locals? | Owns captures? | Dispatch |
|---|---|---|---|
| `fn run(f: fn(i32) i32)` | No (plain function pointer) | No | Indirect call (1 word) |
| `fn run<F: fn(i32) i32>(f: F)` | Yes (borrows captures) | No (`Copy`) | Monomorphized (zero-cost, inlinable!) |
| `fn run<F: fn move(i32) i32>(f: F)` | Yes | Yes (moves owning captures) | Monomorphized (used by `launch`) |
| `fn run(f: &dyn fn(i32) i32)` / `Box<dyn fn(i32) i32>` | Yes | Borrowed / Owned | Virtual call (2-word fat pointer) |

Watch how `F: fn(i32) i32` lets you pass *either* a regular function *or* a capturing closure with zero overhead:

```superc
fn apply_twice<F: fn(i32) i32>(x: i32, f: F) i32 {
    return f(f(x));
}

fn triple(n: i32) i32 {
    return n * 3;
}

pub fn main() i32 {
    let step = 5;
    let a = apply_twice(2, triple);
    let b = apply_twice(2, |n: i32| n + step);
    println("triple twice = {}, +5 twice = {}", a, b);
    return 0;
}
```

## Function Pointers (`fn(A) B`)

When you want a table of functions (like a dispatch table or state machine) with no captures, `fn(i64, i64) i64` is a plain pointer:

```superc
fn op_add(a: i64, b: i64) i64 { return a + b; }
fn op_mul(a: i64, b: i64) i64 { return a * b; }

pub fn main() i32 {
    let ops: [fn(i64, i64) i64; 2] = [op_add, op_mul];
    println("add={} mul={}", ops[0](6, 7), ops[1](6, 7));
    return 0;
}
```

## Break It on Purpose

Trying to squeeze a capturing closure into a plain non-capturing `fn(i32) i32` pointer fails cleanly at compile time:

```superc,compile_fail
fn run_ptr(f: fn(i32) i32, x: i32) i32 {
    return f(x);
}

pub fn main() i32 {
    let k = 10;
    let _ = run_ptr(|x: i32| x + k, 5);
    return 0;
}
```

## Summary

- Write closures with `|x| expr` or `|x| { ... return y; }`.
- Prefer generic `F: fn(...)` for zero-overhead callbacks, `fn(...)` for capture-free function pointers, and `F: fn move(...)` when the closure owns moved state (such as `launch || { ... };` tasks).
