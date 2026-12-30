# 2.2 Loops, switch, and Error Handling

Now that we can read flags, let's teach `wordstat` to walk through input text, classify characters, count lines and words, and report errors cleanly using `Result<T, E>` instead of magic `-1` return codes.

## Scanning Text with a Loop and `switch`

A `str` is a view of UTF-8 bytes. You can inspect its length with `.len()`, read byte `i` with `.byte_at(i)` (or `s[i]`), or iterate lines with `.lines()`.

Let's count lines, words, and bytes in a chunk of text: the classic Unix `wc` core, written in clean, bounds-checked Super-C:

```superc
struct Counts {
    pub lines: usize,
    pub words: usize,
    pub bytes: usize,
}

fn is_space(b: u8) bool {
    return switch b {
        b' ' | b'\t' | b'\n' | b'\r' => true,
        _ => false,
    };
}

fn count_text(text: str) Counts {
    let mut lines: usize = 0;
    let mut words: usize = 0;
    let mut in_word = false;

    for i in 0..text.len() {
        let b = text.byte_at(i);
        if b == b'\n' {
            lines += 1;
        }
        if is_space(b) {
            in_word = false;
        } else if !in_word {
            in_word = true;
            words += 1;
        }
    }
    return Counts { lines: lines, words: words, bytes: text.len() };
}

pub fn main() i32 {
    let sample = "Super-C compiles fast\nand proves its loops.\n";
    let c = count_text(sample);
    println("lines={} words={} bytes={}", c.lines, c.words, c.bytes);
    return 0;
}
```

Look how readable that is:

- `b' '` is a `u8` byte literal (just like a `char` literal in C, except explicitly unsigned 8-bit so nobody argues about whether `char` is signed on ARM vs x86).
- `switch` arms combine multiple patterns with `|`, and `_` is the catch-all wildcard.
- Even better: the compiler's bounds-check eliminator sees `for i in 0..text.len()` and proves `i < text.len()` statically, removing the per-byte bounds check in release builds!

## Handling Errors with `Result` and `?`

Real CLI tools have to reject bogus flags instead of silently shrugging. For that, Super-C's prelude gives you `Result<T, E>` with two variants: `Ok(value)` and `Err(error)`.

When a function returns `Result<T, E>`, you can append `?` to any `Result`-producing call to either unwrap the `Ok` value or return the `Err` immediately:

```superc
struct Config {
    pub min_len: usize,
    pub show_top: usize,
}

fn parse_positive(raw: str, flag_name: str) Result<usize, String> {
    return switch raw.parse_u64() {
        Some(n) => {
            if n == 0 {
                Err(format("{} must be greater than zero", flag_name))
            } else {
                Ok(n as usize)
            }
        },
        None => Err(format("{} expects a positive integer, got '{}'", flag_name, raw)),
    };
}

fn parse_config(args: []str) Result<Config, String> {
    let mut cfg = Config { min_len: 1, show_top: 5 };
    for i in 0..args.len() {
        let a = args[i];
        if a.starts_with("--min=") {
            cfg.min_len = parse_positive(a.slice(6, a.len()), "--min")?;
        } else if a.starts_with("--top=") {
            cfg.show_top = parse_positive(a.slice(6, a.len()), "--top")?;
        } else {
            return Err(format("unknown flag '{}'", a));
        }
    }
    return Ok(cfg);
}

pub fn main() i32 {
    let ok_args = ["--min=3", "--top=10"];
    switch parse_config(ok_args) {
        Ok(cfg) => println("Config OK: min_len={}, show_top={}", cfg.min_len, cfg.show_top),
        Err(msg) => println("Error: {}", msg),
    }

    let bad_args = ["--min=zero"];
    switch parse_config(bad_args) {
        Ok(cfg) => println("Unexpected: {}", cfg.min_len),
        Err(msg) => println("Rejected as expected: {}", msg),
    }
    return 0;
}
```

Notice two subtle gifts in that code:

1. `parse_config` takes `[]str` (a read-only slice of `str`), and we passed the fixed array `ok_args` directly (`parse_config(ok_args)`) with no `.as_slice()` ceremony.
2. In the `switch` arm for `Some(n)`, `{ if n == 0 { Err(...) } else { Ok(...) } }` is a **value block**: because it's inside an expression (not a function body), omitting the trailing `;` yields its value cleanly.

## Summary

- Use `b'x'` byte literals and `|`-combined `switch` arms for crisp text scanning.
- Use `Result<T, E>` for recoverable errors and `?` to propagate `Err` up the call stack without `if err != nil` clutter.
- Fixed arrays coerce directly to slices (`[]T`) when passed to functions.
