# 4.2 Enums, Payloads, and Exhaustive switch

In C, an `enum` is just a polite disguise for an `int` that anyone can cheerfully assign `99999` to. If you want a tagged union, you have to hand-roll a `struct { enum Tag tag; union { ... } data; }` and pray nobody ever reads the wrong union field.

Super-C's `enum` is a true **algebraic sum type**: each variant can carry no data, tuple data, or named struct fields, and the compiler makes it impossible to read the wrong payload or forget a variant.

## Enums with Payloads

```superc
enum Shape {
    Point,
    Circle(f64),
    Rect { w: f64, h: f64 },
}

extend Shape {
    pub fn area(self: &Self) f64 {
        return switch self {
            Point => 0.0,
            Circle(r) => 3.14159265 * (*r) * (*r),
            Rect { w, h } => (*w) * (*h),
        };
    }
}

pub fn main() i32 {
    let shapes = [
        Shape::Point,
        Shape::Circle(3.0),
        Shape::Rect { w: 4.0, h: 5.0 },
    ];
    for i in 0..3usize {
        println("shape[{}] area = {}", i, shapes[i].area());
    }
    return 0;
}
```

Look closely at `switch self`:

- You can write variants **bare** (`Circle(r)`) inside `switch` because the compiler already knows the matched type is `Shape`.
- When you match against a reference (`self: &Self`), payload bindings (`r`, `w`, `h`) automatically bind by reference (`&f64`), so matching never moves owning data out of `self`!

## Explicit Discriminants and Niche Optimization

Payload-less enums can assign explicit `i32` discriminants and cast to integers:

```superc
enum HttpMethod {
    Get = 1,
    Post = 2,
    Delete = 4,
}

pub fn main() i32 {
    let m = HttpMethod::Post;
    println("method code = {}", m as i32);
    return 0;
}
```

And for payload-bearing enums with non-null fields like `Box<T>` or `&T`, Super-C performs **niche optimization** automatically: `Option<Box<i64>>` is the exact same size as a single raw pointer (`8` bytes on 64-bit targets), with zero extra tag byte!

```superc
pub fn main() i32 {
    println("sizeof(Box<i64>)         = {}", sizeof(Box<i64>));
    println("sizeof(Option<Box<i64>>) = {}", sizeof(Option<Box<i64>>));
    return 0;
}
```

## Break It on Purpose

Add a new variant to an enum and forget to update a `switch` somewhere in your codebase:

```superc,compile_fail
enum TrafficLight { Red, Yellow, Green }

fn action(t: TrafficLight) str {
    return switch t {
        Red => "stop",
        Green => "go",
    };
}

pub fn main() i32 {
    println("{}", action(TrafficLight::Yellow));
    return 0;
}
```

The compiler refuses to build until `Yellow` is handled. Refactoring state machines becomes fearless.

## Summary

- `enum` variants can be unit, tuple-style, or struct-style, and carry full `extend` methods.
- `switch` checks exhaustiveness and borrows payloads cleanly when matching `&T`.
- Niche optimization makes `Option<Box<T>>` and `Option<&T>` pointer-sized with zero tag overhead.
