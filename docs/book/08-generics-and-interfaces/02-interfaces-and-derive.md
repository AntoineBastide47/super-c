# 8.2 Interfaces, Bounds, and @derive

An unconstrained generic `<T>` is polite, but it doesn't know how to do much with `T` except move it around and drop it. To write generic code that compares, hashes, prints, or measures values, you tell the compiler what **capabilities** `T` must have using an `interface`.

## Defining and Conforming to an Interface

An `interface` lists required methods (and optional default implementations). A type conforms to it via `extend Type as Interface`:

```superc
interface Measurable {
    fn area(self: &Self) f64;

    fn is_large(self: &Self) bool {
        return self.area() > 50.0;
    }
}

struct Disk {
    pub radius: f64,
}

struct Box2D {
    pub w: f64,
    pub h: f64,
}

extend Disk as Measurable {
    pub fn area(self: &Disk) f64 {
        return 3.14159265 * self.radius * self.radius;
    }
}

extend Box2D as Measurable {
    pub fn area(self: &Box2D) f64 {
        return self.w * self.h;
    }
}

fn describe<T: Measurable>(item: &T) {
    println("area={} large={}", item.area(), item.is_large());
}

pub fn main() i32 {
    let d = Disk { radius: 5.0 };
    let b = Box2D { w: 4.0, h: 6.0 };
    describe(&d);
    describe(&b);
    return 0;
}
```

## Bounds, `where` Clauses, and Superinterfaces

Combine multiple bounds with `+` (`T: Clone + Eq`), or move complex constraints into a `where` clause so the signature stays readable:

```superc
fn max_copy<T>(a: T, b: T) T
    where T: Copy + Ord
{
    if a.cmp(&b) >= 0 {
        return a;
    }
    return b;
}

pub fn main() i32 {
    println("max = {}", max_copy(17, 42));
    return 0;
}
```

You can also declare **sealed interfaces** (`pub sealed interface TokenKind { ... }`) when you want other modules to use the interface in bounds and `dyn`, while restricting who is allowed to add new conformances to the defining file only.

## `@derive`: Skip the Boilerplate

Nobody wakes up excited to hand-write `eq`, `cmp`, `clone`, `hash_into`, and `format` for a 9-field struct. Tag the struct or enum with `@derive(...)` instead:

```superc
@derive(Clone, Eq, Ord, Hash, Format)
struct Point {
    pub x: i32,
    pub y: i32,
}

pub fn main() i32 {
    let a = Point { x: 1, y: 2 };
    let b = a.clone();
    let c = Point { x: 2, y: 0 };

    println("a == b: {}, a < c: {}", a == b, a < c);
    println("formatted: {}", a);
    return 0;
}
```

Super-C's prelude supports `@derive(Clone, Default, Eq, Ord, Format, Hash, Copy)`. If you write a custom `Eq` implementation, Super-C even refuses to let you derive a mismatched `Hash` so hash tables never silently break!

## Break It on Purpose

Passing a type that does *not* conform to an interface bound is caught at the call site:

```superc,compile_fail
interface Greet {
    fn hi(self: &Self) str<'static>;
}

struct Rock { pub weight: i32 }

fn say_hi<T: Greet>(x: &T) {
    println("{}", x.hi());
}

pub fn main() i32 {
    let r = Rock { weight: 5 };
    say_hi(&r);
    return 0;
}
```

## Summary

- Declare shared capabilities with `interface` and implement them with `extend Type as Interface`.
- Constrain generics inline (`<T: A + B>`) or with `where` clauses.
- Use `@derive(Clone, Default, Eq, Ord, Format, Hash)` instead of writing mechanical boilerplate.
