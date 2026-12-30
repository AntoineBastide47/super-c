# 5.5 Drop Semantics, defer, and Leak Checking

Good houseguests clean up when they leave. Super-C values are impeccable houseguests: every owning binding runs its `Free::free` destructor deterministically in reverse declaration order (LIFO) when its scope ends, whether by reaching `}`, hitting `return`, propagating `?`, or unwinding a panic.

## Writing a Custom `Free` Destructor

Most structs get their destructor synthesized automatically from their fields. When you wrap an external resource, or want to trace cleanup order, implement `Free`:

```superc
struct Trace {
    pub label: str<'static>,
}

extend Trace as Free {
    pub fn free(self: &mut Self) {
        println("dropping {}", self.label);
    }
}

pub fn main() i32 {
    let _first = Trace { label: "first" };
    {
        let _inner = Trace { label: "inner" };
        println("inside inner block");
    }
    let _second = Trace { label: "second" };
    println("leaving main");
    return 0;
}
```

Watch the output order: `inner` drops at the inner `}`, then `second` drops before `first` (LIFO).

## `defer`, `defer(ok)`, and `defer(err)`

Sometimes you want cleanup attached to a *scope* rather than a dedicated wrapper struct, for example releasing an ad-hoc lock, closing a raw C handle, or logging a failure path.

Super-C supports three `defer` forms, all executing in LIFO order when the enclosing scope exits (and **before** that scope's locals drop):

- **`defer { ... }`:** always runs on scope exit.
- **`defer(ok) { ... }`:** runs only on normal exit or `Ok(...)`/`Some(...)` return.
- **`defer(err) { ... }`:** runs only on `Err(...)`/`None` return, `?` propagation, or cancellation.

```superc
fn transact(should_fail: bool) Result<i32, str<'static>> {
    defer println("  [cleanup] closing transaction handle");
    defer(ok) println("  [commit] transaction succeeded");
    defer(err) println("  [rollback] reverting changes");

    if should_fail {
        return Err("disk full");
    }
    return Ok(200);
}

pub fn main() i32 {
    println("Run 1:");
    let _ = transact(false);
    println("Run 2:");
    let _ = transact(true);
    return 0;
}
```

`defer(err)` is a dream for transactional code: no more duplicated rollback blocks before every `?`!

## Deliberate Leaks (`forget`) and Leak Checking (`SC_LEAK_CHECK`)

Every once in a blue moon (handing a buffer off to a C callback that will own it forever, or keeping a process-lifetime singleton), you intentionally want to skip running a destructor. `forget(x)` consumes `x` without calling `free`.

For everything else, Super-C includes a built-in heap leak detector driven by an environment variable, with no Valgrind required:

```sh
SC_LEAK_CHECK=fatal ./build/debug/my-app
SC_LEAK_CHECK=fatal super-c test
```

If even a single allocation is left unfreed when `main` exits (or when a `@test` finishes), the runtime prints the allocation site and exits non-zero.

## Summary

- Owning locals drop deterministically in LIFO order on every exit path.
- Use `defer`, `defer(ok)`, and `defer(err)` for scoped cleanup and automatic rollback on `?`/`Err`/`None`.
- Run binaries and tests with `SC_LEAK_CHECK=fatal` to catch leaks immediately.
