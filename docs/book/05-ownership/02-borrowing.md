# 5.2 Shared and Mutable Borrows

If moving ownership were the only way to pass data to a function, writing code would feel like donating your car every time you asked a mechanic to check the oil. You would have to beg the mechanic to return the car as a tuple alongside the oil reading.

Instead, Super-C lets you **borrow** values with references:

- **`&T` (shared borrow):** read-only access. As many readers as you want at the same time.
- **`&mut T` (exclusive mutable borrow):** read-write access. **One writer, zero other readers or writers**, while it is alive.

That single rule (*"many readers OR one writer, never both simultaneously"*) eliminates data races, iterator invalidation, and aliasing bugs at compile time, *and* lets the optimizer assume `&mut` parameters never alias (`restrict` in C terms) for faster machine code.

## Borrowing in Action

```superc
fn word_count(s: &String) usize {
    let mut n: usize = 0;
    let mut in_w = false;
    for b in s.bytes() {
        if b == b' ' {
            in_w = false;
        } else if !in_w {
            in_w = true;
            n += 1;
        }
    }
    return n;
}

fn append_tag(s: &mut String, tag: str) {
    s.push_str(" [");
    s.push_str(tag);
    s.push_byte(b']');
}

pub fn main() i32 {
    let mut title = String::from_str("Systems Programming");
    let before = word_count(&title); // shared borrow ends right after this call
    append_tag(&mut title, "v1");    // exclusive mutable borrow
    let after = word_count(&title);

    println("'{}' ({} -> {} words)", title, before, after);
    return 0;
}
```

## Non-Lexical Lifetimes (NLL)

Super-C's borrow checker is smart enough to end a borrow at its **last use**, not at the closing `}` of the enclosing block:

```superc
pub fn main() i32 {
    let mut msg = String::from_str("draft");
    let r1 = &msg;
    let r2 = &msg;
    println("Readers see: '{}' and '{}'", r1, r2);
    // `r1` and `r2` are never used again, so their borrows end RIGHT HERE.

    msg.push_str(" (final)");
    println("After mutation: '{}'", msg);
    return 0;
}
```

## Field-Precise Borrowing

Borrowing two *different* fields of the same struct mutably at the same time is completely legal; the borrow checker tracks individual fields, not just the whole struct:

```superc
struct Pair {
    pub left: i32,
    pub right: i32,
}

fn bump_both(a: &mut i32, b: &mut i32) {
    *a += 10;
    *b += 20;
}

pub fn main() i32 {
    let mut p = Pair { left: 1, right: 2 };
    bump_both(&mut p.left, &mut p.right);
    println("left={}, right={}", p.left, p.right);
    return 0;
}
```

## Break It on Purpose

Try holding a shared borrow while mutating the same string, or passing the same string mutably and immutably to one call:

```superc,compile_fail
pub fn main() i32 {
    let mut s = String::from_str("hello");
    let view = &s;
    s.push_str(" world");
    println("{}", view);
    return 0;
}
```

And the classic self-aliasing trap (`s.push_str(s.as_str())`) is also caught at compile time, because `push_str` might reallocate the buffer while reading from it!

```superc,compile_fail
pub fn main() i32 {
    let mut s = String::from_str("oops");
    s.push_str(s.as_str());
    return 0;
}
```

## Summary

- `&T` allows unlimited concurrent readers; `&mut T` grants exclusive write access.
- Non-lexical lifetimes end borrows at their last use, and field-precise tracking lets disjoint fields be borrowed mutably together.
- Exclusive `&mut` guarantees both memory safety and aliasing freedom for the optimizer.
