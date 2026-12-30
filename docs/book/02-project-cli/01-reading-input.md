# 2.1 Reading Input and Arguments

Most programming books kick off Chapter 2 with a number-guessing game. We could do that, or we could build something you might actually keep in your toolkit: a tiny, speedy **word and line frequency inspector** called `wordstat` that reads command-line arguments, parses text, tallies statistics, handles bad input gracefully, and comes with its own tests.

Along the way, you'll touch real Super-C idioms (`Vector<str>`, `Option`, `Result`, `switch`, `for` loops, slices, and `@test`) without waiting until Chapter 8 to write something useful.

## Accepting Command-Line Arguments

Super-C's `main` function comes in two flavors:

- `pub fn main() i32` when you don't care about arguments.
- `pub fn main(args: Vector<str>) i32` when you do.

`args[0]` is the program path (just like `argv[0]` in C), and `args[1..]` are the arguments the user passed. Notice the element type is `str`, a lightweight, read-only UTF-8 string view `(ptr, len)` that does not allocate a single byte on the heap.

```superc
pub fn main(args: Vector<str>) i32 {
    println("Program: {}", args[0]);
    println("Argument count: {}", args.len() - 1);

    for i in 1..args.len() {
        println("  arg[{}] = {}", i, args[i]);
    }
    return 0;
}
```

Try running that (or hitting **Run** right on the snippet, or **Edit** to tweak it in the playground). Even with zero extra arguments, `args.len()` is at least `1`, so `1..args.len()` is an empty range and loops zero times without complaining.

## Parsing Numbers Safely

Suppose our CLI lets the user pass `--min=3` to only count words of length at least 3. In C, `atoi("banana")` cheerily returns `0` and pretends everything is fine. In Super-C, `str::parse_u64()` returns an `Option<u64>`: either `Some(n)` if the text is a valid unsigned integer, or `None` if someone typed `banana`.

Let's test parsing a flag value:

```superc
fn parse_min_flag(arg: str) Option<usize> {
    if !arg.starts_with("--min=") {
        return None;
    }
    let raw = arg.slice(6, arg.len());
    return switch raw.parse_u64() {
        Some(n) => Some(n as usize),
        None => None,
    };
}

pub fn main() i32 {
    let good = parse_min_flag("--min=4");
    let bad = parse_min_flag("--min=oops");
    let other = parse_min_flag("--verbose");

    println("good = {}, bad = {}, other = {}", good.unwrap_or(0), bad.unwrap_or(0), other.unwrap_or(0));
    return 0;
}
```

Look at two neat details in that snippet:

- `arg.slice(6, arg.len())` takes a zero-copy view of the bytes after `"--min="`. No `malloc`, no `free`, and bounds-checked so you can't slice off the end of memory.
- `switch` is an expression! Every arm produces a value of the same type (`Option<usize>`), and the compiler guarantees you handled both `Some` and `None`.

## Break It on Purpose

What happens if you forget to handle `None` in a `switch`?

```superc,compile_fail
pub fn main() i32 {
    let maybe = "42".parse_u64();
    let value = switch maybe {
        Some(n) => n,
    };
    println("{}", value);
    return 0;
}
```

The compiler catches the missing arm immediately (`non-exhaustive switch: missing 'None'`). In Super-C, forgetting the failure case is a compile error, not a surprise crash in production.

## Summary

- Declare `pub fn main(args: Vector<str>) i32` to receive command-line arguments as zero-copy `str` views.
- String parsing (`parse_u64`, `parse_i64`) returns `Option`, forcing you to handle invalid input explicitly.
- `switch` is exhaustive and works as an expression.
