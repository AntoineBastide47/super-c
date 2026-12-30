# 8.1 Generics and Const Generics

Copy-pasting `min_i32`, `min_i64`, `min_u64`, and `min_f64` into the same file is a cry for help. Generics let you write an algorithm or data structure once over placeholder types (`<T>`) and compile-time values (`<const N: usize>`), and Super-C **monomorphizes** each concrete instantiation into specialized native machine code with zero boxing and zero virtual-call tax.

## Generic Functions and Structs

```superc
struct Pair<A, B> {
    pub first: A,
    pub second: B,
}

extend<A: Copy, B: Copy> Pair<A, B> {
    pub fn swap(self: Self) Pair<B, A> {
        return Pair { first: self.second, second: self.first };
    }
}

fn identity<T>(x: T) T {
    return x;
}

pub fn main() i32 {
    let p = Pair { first: "pi", second: 3.14 };
    let q = p.swap();
    let n = identity::<i64>(42);
    println("q=({}, {}), n={}", q.first, q.second, n);
    return 0;
}
```

Notice the **turbofish** syntax `identity::<i64>(42)` when you want to specify a type argument explicitly on a call (otherwise Super-C infers it from the argument!).

### Ownership of Generic `T`

An unbounded type parameter `T` is assumed to **own** resources:

- Passing or assigning a `T` **moves** it and automatically runs `T::free` when it leaves scope.
- When instantiated with a scalar like `i64`, Super-C emits **zero** destructor code.
- If your generic function needs to copy `T` freely, add a `T: Copy` bound: `fn duplicate<T: Copy>(x: T) (T, T) { return x, x; }`.

## Const Generics (`const N: usize`)

In C, parameterizing a struct by buffer size meant ugly `#define RING_BUF(NAME, N)` macros that exploded into unreadable compiler errors. In Super-C, compile-time constants are first-class generic parameters:

```superc
struct FixedBuf<T: Copy, const N: usize> {
    data: [T; N],
    len: usize,
}

extend<T: Copy, const N: usize> FixedBuf<T, N> {
    pub fn new(fill: T) FixedBuf<T, N> {
        return FixedBuf { data: [fill; N], len: 0 };
    }

    pub fn capacity(self: &Self) usize {
        return N;
    }

    pub fn push(self: &mut Self, val: T) bool {
        if self.len >= N {
            return false;
        }
        self.data[self.len] = val;
        self.len += 1;
        return true;
    }

    pub fn get(self: &Self, i: usize) T {
        return self.data[i];
    }
}

pub fn main() i32 {
    let mut b = FixedBuf::<i32, 4>::new(0);
    let _ = b.push(10);
    let _ = b.push(20);
    println("cap={} b[0]={} b[1]={}", b.capacity(), b.get(0), b.get(1));
    return 0;
}
```

Const expressions even support braced arithmetic like `FixedBuf<u8, {N * 2}>`, checked for overflow at instantiation!

## Break It on Purpose

Trying to use an unbounded `T` twice without `T: Copy` fails at compile time, because `T` might be a `String` or `Box`:

```superc,compile_fail
fn dup<T>(x: T) (T, T) {
    return x, x;
}

pub fn main() i32 {
    let _ = dup(10);
    return 0;
}
```

## Summary

- Generics (`<T>`) and const generics (`<const N: usize>`) monomorphize to zero-overhead native code.
- Unbounded `T` moves and auto-drops; add `T: Copy` when you need value copying.
- Use turbofish (`f::<u64>(x)`, `Vector::<i32>::new()`) when you want to specify type arguments explicitly.
