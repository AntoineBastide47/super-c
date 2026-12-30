# 2.4 Testing and Formatting the Program

Untested code is just a rumor you're spreading to your CPU. Fortunately, Super-C makes writing tests so painless that you have no excuse left.

## Writing `@test` Functions

Mark any zero-argument `fn` with `@test` and assert with `assert`, `assert_eq`, or `assert_ne`:

```superc,no_run
fn count_words(text: str) usize {
    let mut words: usize = 0;
    let mut in_word = false;
    for i in 0..text.len() {
        let b = text.byte_at(i);
        let space = b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
        if space {
            in_word = false;
        } else if !in_word {
            in_word = true;
            words += 1;
        }
    }
    return words;
}

@test
fn counts_basic_sentence() {
    assert_eq(count_words("hello world from super-c"), 4usize);
}

@test
fn handles_empty_and_whitespace() {
    assert_eq(count_words(""), 0usize);
    assert_eq(count_words("   \t\n  "), 0usize);
}

@test
fn collapses_repeated_spaces() {
    assert_eq(count_words("one   two\n\nthree"), 3usize);
}
# pub fn main() i32 { return 0; }
```

Run your test suite from the command line:

```sh
super-c test
```

Filter to tests whose name contains `"counts"`:

```sh
super-c test --filter=counts
```

Every test runs in its own isolated execution (with optional `SC_LEAK_CHECK=fatal` to fail immediately if even a single byte of heap memory leaks; we'll see how that works in Chapter 5).

## Putting `wordstat` Together

Here is the complete, runnable mini-program combining argument parsing, error handling, counting, and formatting in one file:

```superc
struct Summary {
    pub lines: usize,
    pub words: usize,
    pub bytes: usize,
}

fn summarize(text: str) Summary {
    let mut lines: usize = 0;
    let mut words: usize = 0;
    let mut in_word = false;
    for i in 0..text.len() {
        let b = text.byte_at(i);
        if b == b'\n' {
            lines += 1;
        }
        let space = b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
        if space {
            in_word = false;
        } else if !in_word {
            in_word = true;
            words += 1;
        }
    }
    return Summary { lines: lines, words: words, bytes: text.len() };
}

pub fn main() i32 {
    let input = "Fast as C.\nSafe by default.\nProved at compile time.\n";
    let s = summarize(input);
    println("Summary -> {} lines, {} words, {} bytes", s.lines, s.words, s.bytes);
    assert_eq(s.lines, 3usize);
    assert_eq(s.words, 10usize);
    return 0;
}
```

## Format and Lint Before You Ship

Before calling any file finished, run the two hygiene commands:

```sh
super-c fmt
super-c lint
```

`super-c fmt` applies canonical formatting, and `super-c lint` runs static checks for style, unused code, and subtle pitfalls.

With a working CLI program under our belt, we are ready to slow down slightly and master the exact rules of Super-C's core concepts in Chapter 3.
