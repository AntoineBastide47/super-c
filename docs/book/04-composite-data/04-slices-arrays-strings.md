# 4.4 Slices, Arrays, Strings, and Matchertext

In C, an array decays into a bare pointer at the first sign of trouble, forgetting its own length like a goldfish forgetting the other side of the bowl. That single design decision gave humanity the buffer overflow.

Super-C never forgets how long anything is. Arrays carry their compile-time length, slices carry their runtime length right beside their pointer, and strings distinguish sharply between borrowed views (`str`) and owned heap buffers (`String`).

## Fixed Arrays (`[T; N]`)

An array `[T; N]` stores `N` elements inline on the stack (or inside a struct). Initialize by listing elements or repeating one value with `[val; N]`:

```superc
pub fn main() i32 {
    let primes: [i32; 5] = [2, 3, 5, 7, 11];
    let zeros = [0u8; 4];

    println("third prime = {}, zeros[0] = {}", primes[2], zeros[0]);
    return 0;
}
```

Constant indices are checked **at compile time** (`primes[9]` refuses to compile); dynamic indices are bounds-checked at run time (and eliminated when the compiler can prove them safe).

## Slices (`[]T` and `[]mut T`)

A slice `[]T` is a two-word fat view `{ ptr, len }` into *any* contiguous memory: a fixed array, a `Vector`, or a subrange of another slice. Passing a fixed array to a `[]T` parameter or `&v` for a `Vector<T>` converts automatically:

```superc
fn sum(xs: []i64) i64 {
    let mut total: i64 = 0;
    for x in xs {
        total += x;
    }
    return total;
}

fn double_in_place(xs: []mut i64) {
    for i in 0..xs.len() {
        xs[i] *= 2;
    }
}

pub fn main() i32 {
    let mut arr: [i64; 4] = [1, 2, 3, 4];
    double_in_place(arr);
    println("sum of doubled array = {}", sum(arr));

    let mid = arr[1..3];
    println("middle slice len={}, sum={}", mid.len(), sum(mid));
    return 0;
}
```

### Slice Patterns in `switch`

You can even match directly against slices and arrays in `switch`:

```superc
fn describe_slice(xs: []i32) str {
    return switch xs {
        [] => "empty",
        [only] => if only == 0 { "single zero" } else { "single item" },
        [first, .., last] => if first == last { "bookended" } else { "many" },
    };
}

pub fn main() i32 {
    let a: [i32; 0] = [];
    let b = [42];
    let c = [7, 1, 2, 7];
    println("{}, {}, {}", describe_slice(a), describe_slice(b), describe_slice(c));
    return 0;
}
```

## `str` vs `String`

This pair is one of the most important distinctions in Super-C:

| Type | Ownership | Allocation | Use it when... |
|---|---|---|---|
| `str` | Borrowed view (`Copy`) | Zero heap allocation | Reading, slicing, parsing, function parameters |
| `String` | Owned, growable (`Free`) | SSO inline up to 23 bytes, heap beyond | Building, mutating, storing, returning new text |

```superc
fn shout(text: str) String {
    let mut out = String::with_capacity(text.len() + 1);
    out.push_str(text);
    out.push_byte(b'!');
    return out;
}

pub fn main() i32 {
    let lit: str = "hello";
    let owned = shout(lit);
    let view: str = owned.as_str();

    println("owned='{}' len={} starts_with_he={}", view, view.len(), view.starts_with("he"));
    return 0;
}
```

Remember: `str` is **not** guaranteed NUL-terminated (because slicing `"hello".slice(0, 2)` produces `"he"` in-place!). When calling a C function that wants `const char *`, use `owned.cstr()` on a `String`; we will cover C strings in Chapter 15.

## Matchertext: Escapeless Raw Strings

Every programmer eventually has to embed one language inside another: a regular expression, a JSON payload, a SQL query, a chunk of HTML, or a snippet of source code for a compiler test. In conventional strings, every embedded quote or backslash has to be escaped. Two layers deep, backslashes multiply into "leaning toothpick syndrome": matching a double-backslash prefix like `\\` in a regex inside a C string literal turns into `"\\\\\\\\"`.

Classic raw strings (Go backticks, Python triple quotes, Rust `r#"..."#`, C++ `R"delim(...)delim"`) help at one level, yet every one of them still forbids its own closing delimiter inside the payload. Paste one raw string inside another and you are right back to inventing ever-longer custom delimiters or gluing fragments together with `+`.

Super-C adopts **matchertext** (proposed in the [matchertext preprint](https://arxiv.org/abs/2212.14129)), a simple cross-language syntactic discipline with a single rule: the three ASCII matcher pairs `()`, `[]`, and `{}` must always balance in properly nested pairs. Why those three and not `<>`? Because `()`, `[]`, and `{}` are the only ASCII open/close punctuation pairs, whereas `<` and `>` appear unmatched everywhere in comparisons like `a < b`.

Because every valid matchertext payload has balanced matchers, a host literal delimited by `M"(...)"`, `M"[...]"`, or `M"{...}"` needs **no escape sequences and forbids no characters**. The lexer counts nested matchers left-to-right, ignoring quotes, backslashes, and newlines, and stops only at the closing matcher that matches the opener. Better yet, every matchertext literal is itself valid matchertext, so you can paste `M"(...)"` verbatim inside another `M"(...)"` to any depth with zero escaping and zero text expansion:

```superc
pub fn main() i32 {
    // Quotes, backslashes, and nested parentheses stay 100% verbatim.
    let regex: str = M"("[^"]*" or \\host\share)";
    let nested: str = M"(let s = M"(print("(x)"))";)";
    let json: str = M"[{"id": 1, "tags": ["fast", "safe"]}]";
    let braced: str = M"{a * (b + c[0])}";

    println("regex:  {}", regex);
    println("nested: {}", nested);
    println("json:   {}", json);
    println("braced: {}", braced);
    return 0;
}
```

A plain matchertext literal has type `str`, requires zero heap allocation, and works in `const` items and `format()` templates just like any other string literal.

### Matchertext Interpolation and Structural Safety

Put a nested chain of matcher pairs between `M` and `"` to turn on string interpolation. The literal becomes an owned `String`, and any expression wrapped in that delimiter chain is formatted right into the output. Pick a chain that does not appear in your verbatim text:

- `M{}"(Hi {name})"` uses `{...}` holes when the text has no braces.
- `M[]"(json: {"user": "[name]", "score": [pts]})"` uses `[...]` holes so `{` and `}` stay literal.
- `M{{}}"(template: {keep_me} -> {{value}})"` uses doubled `{{...}}` holes so single braces stay literal.

Expressions inside a hole can use their own balanced matchers (like function calls or indexing) without ending the hole early:

```superc
pub fn main() i32 {
    let user = "ada";
    let pts: i64 = 21;

    let greeting: String = M{}"(Welcome, {user}!)";
    let payload: String = M[]"({"user": "[user]", "chars": [user.len()], "doubled": [pts * 2]})";
    let tmpl: String = M{{}}"(literal {braces} and computed {{pts + 1}})";

    println("{}", greeting.as_str());
    println("{}", payload.as_str());
    println("{}", tmpl.as_str());
    return 0;
}
```

There is a subtle security bonus here too. Whenever you splice a runtime string, `char`, or `Format` value into a matchertext hole, Super-C checks in linear time that the spliced value is itself balanced matchertext (and panics if it contains an unmatched `(`, `)`, `[`, `]`, `{`, or `}`). That guarantees an interpolated value can never break the structural boundary of the enclosing matchertext string. (Plain `format()` and `println()` remain unchecked so they can still print arbitrary unbalanced text.)

What if you genuinely need a lone unmatched bracket like `")"` or `"{"`? Just write an ordinary quoted string literal (`")"` or `"\x7B"`). Inside `M"(...)"`, the compiler enforces balanced matchers at compile time so structural mistakes cannot slip past you.

## Break It on Purpose

Indexing past the end of a fixed array with a constant index fails before your program ever runs:

```superc,compile_fail
pub fn main() i32 {
    let a = [10, 20, 30];
    println("{}", a[5]);
    return 0;
}
```

Mismatched matchers inside a matchertext literal are caught by the lexer at compile time too:

```superc,compile_fail
pub fn main() i32 {
    let bad = M"(oops ] mismatch)";
    println("{}", bad);
    return 0;
}
```

## Summary

- `[T; N]` is a fixed-size inline array; `[]T` and `[]mut T` are bounds-checked views into arrays, `Vector`s, or sub-slices (`a[lo..hi]`).
- Accept `[]T` and `str` in read-only function parameters so callers can pass arrays, vectors, literals, or `String`s without copying.
- Use `String` when you own or build text; it uses Small String Optimization (SSO) automatically for short strings.
- Use matchertext literals (`M"(...)"`, `M"[...]"`, `M"{...}"`) for escapeless raw strings and delimiter-chain interpolation (`M{}"(...)"`, `M[]"(...)"`, `M{{}}"(...)"`) for structurally safe `String` templates.
