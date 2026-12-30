# 5.4 Lifetimes in Functions and Structs

Ah, lifetimes: the topic that has made grown systems programmers stare wistfully at a career in organic woodworking. Let's demystify them in thirty seconds:

**A lifetime annotation (`'a`) never changes how long any value lives.** It simply tells the compiler *which input reference a returned reference (or struct field) came from*, so the compiler can verify that the referent stays alive long enough without reading every function body in your program.

Ninety percent of the time, **lifetime elision** handles this automatically and you write zero `'a` ticks. You only spell `'a` when a function has multiple reference inputs and returns a reference, or when a struct stores a reference or slice inside a field.

## Lifetimes in Functions

If a function takes two `&String` references and returns one of them, the compiler asks: *"Should the caller keep `a` alive, `b` alive, or both while holding the return value?"*

Tie them together with `<'a>`:

```superc
fn longer<'a>(a: str<'a>, b: str<'a>) str<'a> {
    if a.len() >= b.len() {
        return a;
    }
    return b;
}

pub fn main() i32 {
    let s1 = "short";
    let s2 = "considerably longer";
    let win = longer(s1, s2);
    println("Winner: {}", win);
    return 0;
}
```

Remember the ordering rule: **lifetime parameters always come before type parameters** (`fn pick<'a, T>(...)`, never `<T, 'a>`).

And for `str` sub-views specifically, `str` carries a lifetime parameter `str<'a>`:

```superc
fn first_word<'a>(line: str<'a>) str<'a> {
    let sp = line.find_byte(b' ');
    if sp < 0 {
        return line;
    }
    return line.slice(0, sp as usize);
}

pub fn main() i32 {
    let sentence = String::from_str("super-c compiles natively");
    let head = first_word(&sentence);
    println("First word: {}", head);
    return 0;
}
```

## Lifetimes in Structs

When a struct stores a reference or a `str` / `[]T` view, declare the lifetime on the struct and on its `extend` block so the struct can never outlive the data it points to:

```superc
struct Token<'a> {
    pub kind: str<'static>,
    pub text: str<'a>,
}

extend<'a> Token<'a> {
    pub fn len(self: &Self) usize {
        return self.text.len();
    }
}

pub fn main() i32 {
    let src = String::from_str("let answer = 42;");
    let tok = Token { kind: "ident", text: src.as_str().slice(4, 10) };
    println("{}: '{}' ({} bytes)", tok.kind, tok.text, tok.len());
    return 0;
}
```

Notice `'static` on `kind`: string literals live in read-only program memory for the entire execution of the process, so they satisfy `str<'static>`.

## Break It on Purpose

Returning a reference to a local variable that dies at the end of the function is caught immediately:

```superc,compile_fail
fn dangling() &i32 {
    let local = 42;
    return &local;
}

pub fn main() i32 {
    println("{}", *dangling());
    return 0;
}
```

And if a function takes two references and returns a reference without naming `'a`, the compiler refuses to guess which input it borrows from:

```superc,compile_fail
fn ambiguous(a: &i32, b: &i32) &i32 {
    if *a > *b { return a; }
    return b;
}
```

## Summary

- Lifetimes (`'a`) relate input and output borrow scopes; they add zero runtime cost.
- Lifetime parameters come first in generic lists: `<'a, T>`.
- Structs holding references or views (`&'a T`, `[]'a T`, `str<'a>`) declare `'a` on both `struct` and `extend<'a>`.
- `'static` denotes data valid for the entire program (such as string literals).
