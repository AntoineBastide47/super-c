# 3.5 Local Type Inference and Numeric Rules

Type inference has two failure modes in programming languages. On one extreme (C89), you have to spell out `struct WidgetIterator *it = ...` until your wrists give out. On the other extreme (global Hindley-Milner), a typo in file A produces a mystifying type error in file Z.

Super-C sits squarely in the sweet spot: **local type inference inside function bodies, explicit signatures at every API boundary.** Function parameters, return types, struct fields, and `const` items always state their types; inside a function, the compiler figures out the rest.

## Deferred Generic Inference

Watch how naturally empty containers and `Option`s get their types from how you use them a few lines later:

```superc
pub fn main() i32 {
    let mut scores = Vector::new();   // element type not known yet!
    scores.push(10u32);               // now scores is Vector<u32>
    scores.push(25);                  // unsuffixed literal 25 becomes u32

    let mut winner = None;            // Option<?>
    if scores.len() > 0 {
        winner = Some("Ada");         // now Option<str>
    }

    let bump = |x| x + 1;             // closure parameter inferred from first call
    println("scores={} winner={} bump={}", scores.len(), winner.unwrap_or(""), bump(41));
    return 0;
}
```

Unsuffixed integer literals (like `25`) wait patiently for context. If a later use nails down `u32`, `25` becomes `u32`; if nothing constrains it, an unsuffixed integer defaults to `i32` and an unsuffixed float defaults to `f64`.

## Partial Annotations with `_`

Sometimes you want to lock down the outer container type while letting the compiler fill in one inner type. Use `_` as a placeholder in local annotations or turbofish calls:

```superc
fn pair_second<A, B>(a: A, b: B) B {
    let _ = a;
    return b;
}

pub fn main() i32 {
    let mut items: Vector<_> = Vector::new();
    items.push("hello");

    let x = pair_second::<_, u64>("ignored", 99);
    println("items[0]={} x={}", items[0], x);
    return 0;
}
```

## Break It on Purpose

If two later uses disagree on what `T` should be, the compiler points straight at the contradiction instead of silently casting:

```superc,compile_fail
pub fn main() i32 {
    let mut v = Vector::new();
    v.push(1u8);
    v.push(2i64);
    return 0;
}
```

And if *nothing* ever reveals the type of an empty container, the compiler refuses to guess:

```superc,compile_fail
pub fn main() i32 {
    let v = Vector::new();
    println("{}", v.len());
    return 0;
}
```

## Summary

- Signatures (parameters, returns, fields, `const`) are always explicit; locals infer from initializers and later uses in the same body.
- Unsuffixed numeric literals adapt to context (`u8`, `i64`, `usize`, etc.) and default to `i32` / `f64` when unconstrained.
- Use `_` for partial local or turbofish type arguments.
