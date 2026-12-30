# 8.3 Keyed Extends, Blanket Conformances, and Operators

Once you know basic `extend` and `interface`, Super-C gives you three power tools that make library APIs feel native to the language: **operator overloading**, **keyed extends** (methods that only exist for specific generic instantiations), and **blanket conformances** (one implementation that covers every type meeting a bound).

## Operator Overloading via Interfaces

Operators in Super-C aren't magic compiler hacks; they dispatch cleanly through standard prelude interfaces (`Add`, `Sub`, `Mul`, `Div`, `Neg`, `Eq`, `Ord`, `Index`, `IndexMut`):

```superc
@derive(Copy, Eq)
struct Vec2 {
    pub x: f64,
    pub y: f64,
}

extend Vec2 as Add<Vec2> {
    type Output = Vec2;
    pub fn add(self: &Self, other: &Vec2) Vec2 {
        return Vec2 { x: self.x + other.x, y: self.y + other.y };
    }
}

extend Vec2 as Mul<f64> {
    type Output = Vec2;
    pub fn mul(self: &Self, other: &f64) Vec2 {
        return Vec2 { x: self.x * (*other), y: self.y * (*other) };
    }
}

pub fn main() i32 {
    let a = Vec2 { x: 1.0, y: 2.0 };
    let b = Vec2 { x: 3.0, y: 4.0 };
    let c = (a + b) * 2.0;
    println("c = ({}, {})", c.x, c.y);
    return 0;
}
```

Notice `type Output = Vec2;`, an **associated type** on `Add` and `Mul`! You can even implement `extend f64 as Mul<Vec2>` so `2.0 * v` works just as smoothly as `v * 2.0`.

## Keyed Extends (Specialized Methods)

Sometimes a method only makes sense on a *specific* instantiation of a generic struct: say, `Boxed<i64>` gets a `.is_even()` method while `Boxed<str>` does not. Write a keyed `extend`:

```superc
struct Wrapper<T> {
    pub val: T,
}

extend Wrapper<i64> {
    pub fn is_even(self: &Self) bool {
        return self.val % 2 == 0;
    }
}

pub fn main() i32 {
    let n = Wrapper { val: 42i64 };
    println("42 is even: {}", n.is_even());
    return 0;
}
```

## Blanket Conformances

Want to give *every* type implementing `Summarize` a free `Banner` interface without repeating `extend` fifty times? Write a blanket conformance `extend<T: Summarize> T as Banner`:

```superc
interface Summarize {
    fn summary(self: &Self) str<'static>;
}

interface Banner {
    fn print_banner(self: &Self);
}

extend<T: Summarize> T as Banner {
    pub fn print_banner(self: &T) {
        println(">>> {} <<<", self.summary());
    }
}

struct Alert { pub code: i32 }

extend Alert as Summarize {
    pub fn summary(self: &Alert) str<'static> {
        return "all systems nominal";
    }
}

pub fn main() i32 {
    let a = Alert { code: 200 };
    a.print_banner();
    return 0;
}
```

Super-C enforces coherence: two conformances whose arguments and bounds could overlap on a common type are rejected at compile time, so method dispatch is never ambiguous.

## Summary

- Overload `+`, `-`, `*`, `/`, `==`, `<`, and `[]` by conforming to prelude interfaces (`Add`, `Mul`, `Eq`, `Ord`, `Index`).
- Use keyed extends (`extend Wrapper<i64>`) to add methods only for specific type arguments.
- Use blanket conformances (`extend<T: A> T as B`) to provide universal extensions cleanly without overlap.
