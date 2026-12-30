# 7.1 Option<T> and Result<T, E>

Tony Hoare famously called the null reference his *"billion-dollar mistake."* Half a century later, C and Java are still faithfully paying off the interest.

Super-C refuses to hand you a pointer that might secretly be `NULL` in safe code, and it has no hidden exceptions leaping out of random expressions. Instead, absence and failure are ordinary, compiler-checked enums in the prelude:

- **`Option<T>`**: `Some(value)` or `None`, when a value might legitimately not exist.
- **`Result<T, E>`**: `Ok(value)` or `Err(error)`, when an operation can fail with a reason.

## Working with `Option<T>`

```superc
fn find_first_even(xs: []i32) Option<i32> {
    for x in xs {
        if x % 2 == 0 {
            return Some(x);
        }
    }
    return None;
}

pub fn main() i32 {
    let a = [1, 3, 7, 8, 11];
    let b = [1, 3, 5];

    let found = find_first_even(a).unwrap_or(-1);
    let missing = find_first_even(b).unwrap_or(-1);

    println("found={} missing={}", found, missing);

    if let Some(n) = find_first_even(a) {
        println("Double the first even: {}", n * 2);
    }
    return 0;
}
```

## Working with `Result<T, E>` and the `?` Operator

When an error needs to bubble up to a caller, appending `?` to a `Result` expression unwraps `Ok(v)` or returns `Err(e)` immediately:

```superc
fn parse_port(raw: str) Result<u16, String> {
    let parsed = raw.parse_u64();
    if parsed.is_none() {
        return Err(format("'{}' is not an integer", raw));
    }
    let n = parsed.unwrap();
    if n == 0 || n > 65535 {
        return Err(format("port {} out of range 1..=65535", n));
    }
    return Ok(n as u16);
}

fn parse_endpoint(host: str, port_text: str) Result<String, String> {
    let port = parse_port(port_text)?;
    return Ok(format("{}:{}", host, port));
}

pub fn main() i32 {
    switch parse_endpoint("api.local", "8080") {
        Ok(ep) => println("Endpoint: {}", ep),
        Err(e) => println("Failed: {}", e),
    }
    switch parse_endpoint("api.local", "99999") {
        Ok(ep) => println("Endpoint: {}", ep),
        Err(e) => println("Rejected: {}", e),
    }
    return 0;
}
```

`?` also works inside functions returning `Option<T>`: on `None`, it returns `None` immediately.

## `TryFrom` and `TryInto`

For fallible conversions between types, Super-C provides `TryFrom<T>` / `TryInto<T>` with an associated `type Error`, which is great for validated domain types like ports, identifiers, or bounded integers.

## Break It on Purpose

Using `?` on a `Result` inside a function that returns a plain `i32` (like `main`) is a compile error; you must handle the error before returning:

```superc,compile_fail
fn might_fail() Result<i32, str<'static>> {
    return Err("nope");
}

pub fn main() i32 {
    let x = might_fail()?;
    return x;
}
```

## Summary

- Use `Option<T>` for optional values and `Result<T, E>` for recoverable errors.
- Handle them with `switch`, `if let`, `.unwrap_or(default)`, or propagate cleanly with `?`.
- Reserve `panic` / `.unwrap()` for genuine programmer bugs or impossible states (and prove them away in Chapter 11!).
