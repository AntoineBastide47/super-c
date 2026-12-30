# 5.1 RAII, Moves, and Copy

Memory management in systems languages has historically offered you two charming extremes:

1. **Manual `malloc`/`free` (C):** You are completely free to forget `free`, call `free` twice, or read memory after `free`, and your bug will politely wait until Friday at 4:58 PM to corrupt a customer database.
2. **Garbage Collection:** A helpful butler periodically pauses your program to rummage through all your objects, costing latency, memory overhead, and predictability.

Super-C chooses option three: **ownership and deterministic RAII**, verified at compile time with zero runtime overhead.

## One Owner at a Time

Think of an owning value (like a `String`, `Vector<T>`, or `Box<T>`) as a **single hotel keycard that refuses to be photocopied**. If you hand your keycard to a friend (`let b = a;`), your friend now owns the room and you don't. Try swiping your old card (`a`) and security (the compiler) immediately stops you.

```superc
pub fn main() i32 {
    let a = String::from_str("Room 404");
    let b = a; // ownership moves from `a` to `b`
    println("Current owner holds: {}", b);
    // `b` is automatically freed here at scope exit!
    return 0;
}
```

When `b` leaves scope, Super-C automatically calls `b.free()`. You **never** call `.free()` manually on a local variable; doing so would risk freeing it twice, and Super-C tracks destruction automatically.

## Break It on Purpose

Try using `a` after moving it to `b`:

```superc,compile_fail
pub fn main() i32 {
    let a = String::from_str("Room 404");
    let b = a;
    println("Old owner: {}", a);
    println("New owner: {}", b);
    return 0;
}
```

The compiler rejects it immediately (`use of moved value`). No use-after-free, no double-free, no runtime reference-count tax.

## `Copy` vs `Clone`

Why did `let y = x;` work earlier when `x` was an `i32`? Because cheap, self-contained types that own no heap resources implement the marker interface **`Copy`**:

- All scalars (`i8`..`i128`, `u8`..`u128`, `f32`, `f64`, `bool`, `char`)
- `str`, raw pointers (`*const T`, `*mut T`), shared references (`&T`), function pointers
- Fixed arrays and structs whose fields are all `Copy` (and have no custom `Free` destructor)

For owning types (`String`, `Vector`, `Box`, or structs holding them), duplicating heap data is an explicit `.clone()` call so an expensive deep copy never hides behind a harmless-looking `=` sign:

```superc
@derive(Clone)
struct Note {
    pub title: String,
    pub pages: u32,
}

pub fn main() i32 {
    let original = Note { title: String::from_str("Memoirs"), pages: 12 };
    let copy = original.clone(); // explicit deep copy
    println("orig='{}', copy='{}'", original.title, copy.title);
    return 0;
}
```

## Derived Ownership (`Free`)

If your struct contains a `String` or `Vector`, Super-C **automatically synthesizes** its `Free` destructor to free every owning field in order. You only write `extend MyType as Free` manually when wrapping a raw resource (like an OS file descriptor or a C pointer).

And assigning a new value to an existing owning binding frees the old value first, so `s = String::from_str("new");` never leaks the old string!

## Summary

- Owning values move on assignment and auto-free deterministically at scope exit (RAII).
- Plain data types are `Copy`; heap-owning types require an explicit `.clone()` to duplicate.
- Never call `.free()` on a local binding; let scope exit (or `std::mem::drop` / reassignment) handle it.
