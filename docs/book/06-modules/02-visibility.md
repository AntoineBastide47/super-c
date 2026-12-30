# 6.2 Visibility: pub, pub(package), pub(module)

Encapsulation is how you stop tomorrow's feature request from turning your codebase into a bowl of tangled headphones. In Super-C, **everything is private to its declaring file by default**: functions, structs, struct fields, methods, constants, and type aliases.

When you *do* want to share something, you choose the exact blast radius you want to support:

| Visibility | Who can read or call it |
|---|---|
| *(none)* | Only the declaring `.spc` file |
| `pub(module)` | Files inside the same directory subtree |
| `pub(package)` | Any file inside the current package (not external library consumers) |
| `pub(read)` *(fields)* | Everyone can **read** the field; only the declaring file can **write** or construct it |
| `pub` | Everyone (part of your public API) |

## Field Encapsulation and `pub(read)`

Look how handy `pub(read)` is for types that maintain an invariant: callers can inspect `buf.len` directly without needing a trivial getter method, while still being forbidden from mutating `buf.len = 9999` behind your back!

```superc
struct BoundedCounter {
    pub(read) value: i32,
    pub(read) max: i32,
}

extend BoundedCounter {
    pub fn new(max: i32) BoundedCounter {
        return BoundedCounter { value: 0, max: if max < 0 { 0 } else { max } };
    }

    pub fn inc(self: &mut Self) bool {
        if self.value >= self.max {
            return false;
        }
        self.value += 1;
        return true;
    }
}

pub fn main() i32 {
    let mut c = BoundedCounter::new(2);
    println("inc1={} val={}", c.inc(), c.value);
    println("inc2={} val={}", c.inc(), c.value);
    println("inc3={} val={}", c.inc(), c.value);
    return 0;
}
```

## Why Private Functions Matter for Optimization Too

Visibility isn't just clean architecture; it directly helps the optimizer! When a helper function is private (not `pub`) in a closed module, the LIR optimizer knows no external caller can ever jump into it. Once all internal calls are inlined, Super-C prunes the dead function completely before codegen even runs.

## Summary

- Items and fields are file-private by default.
- Use `pub(package)` for internal cross-file helpers, `pub(module)` for directory-local helpers, and `pub` only for stable external APIs.
- Use `pub(read)` on fields that callers should read directly without being allowed to corrupt.
