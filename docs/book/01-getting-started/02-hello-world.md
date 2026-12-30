# 1.2 Hello, World!

It is an unwritten law of computer science that every programming book must begin by making a billion-transistor silicon marvel print twelve bytes of polite English. Who are we to fight tradition?

Create a file named `hello.spc` and type this in:

```superc
pub fn main() i32 {
    println("Hello, World!");
    return 0;
}
```

Run it directly without even creating a project file:

```sh
super-c run hello.spc
```

Out pops:

```text
Hello, World!
```

Now pause and stare at those four lines. Even in a tiny program, Super-C is already showing its personality and saving you from a few habits you might have picked up elsewhere.

## Anatomy of Four Lines

1. **`pub fn main() i32`**
   - `fn` introduces a function.
   - There is **no arrow** (`->`) before the return type. Super-C puts the return type straight after the parameter list: `fn add(a: i32, b: i32) i32`. If a function returns nothing (`void`), you simply omit the return type.
   - `main` returns an `i32` exit code (`0` means *"everything went great, please don't wake the on-call engineer"*). It can also take command-line arguments as `fn main(args: Vector<str>) i32`, which we will use in Chapter 2.
2. **`println("Hello, World!");`**
   - Notice there is **no `!`** after `println`. Super-C has no macro system pretending to be functions; `println` and `print` are built-in formatting calls checked directly by the compiler.
   - Format placeholders use `{}` just like modern languages, and the compiler folds constant format strings at compile time. In release builds, `println("Hello, World!")` compiles down to a single direct write of `"Hello, World!\n"` with zero heap allocation.
3. **`return 0;`**
   - Function bodies always return their value explicitly with `return`. There is no implicit *"forgot the semicolon on the last line so I guess that's the return value"* syntax for functions.
   - Why? Because reading code top-to-bottom is easier when every exit from a function says `return` in plain daylight.

Let's prove that last point by deliberately breaking it!

## Break It on Purpose

Try omitting `return` and leaving a bare `0` at the end of `main`:

```superc,compile_fail
pub fn main() i32 {
    println("Almost!");
    0
}
```

The compiler politely refuses:

```text
error: a function body gives its result with 'return': write 'return 0;'
```

No cryptic parser panic, no twenty-line cascade: it tells you the exact rule and the exact fix. You will see that attitude throughout Super-C: strict when it matters, blunt when you slip, and allergic to guessing what you meant.

## Formatting Values with `println`

Let's make `hello.spc` do slightly more than greet the void:

```superc
pub fn main() i32 {
    let language = "Super-C";
    let version = 1;
    let pi = 3.14159;

    println("Welcome to {} (edition {})!", language, version);
    println("Approximate pie: {}", pi);
    println("Math inside format args: 2 + 2 = {}", 2 + 2);
    return 0;
}
```

Every `{}` slot is type-checked against its argument at compile time. Pass too many arguments, too few arguments, or a type that doesn't know how to format itself, and the build fails before a single instruction runs. No `printf("%s", 42)` segfaults at 2:00 AM.

## What Happened Under the Hood?

When you ran `super-c run hello.spc`, the compiler didn't invoke GCC or Clang behind a curtain. By default, Super-C compiles straight from `.spc` source through its own typed IR, borrow checker, proof solver, optimizing LIR backend, native machine-code generator, and built-in linker. (And if you ever want portable C11 output for an exotic target or an audit, `super-c build --emit-c` is one flag away.)

## Summary

- Functions declare their return type directly after `(...)` with no `->`.
- Function bodies always return values explicitly with `return expr;`.
- `println` is a compile-time-checked formatting call (no `!` macro bang), and constant prints fold away completely in release builds.
