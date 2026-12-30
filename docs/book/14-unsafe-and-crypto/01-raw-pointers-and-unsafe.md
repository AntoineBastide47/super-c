# Raw Pointers, unsafe, and @unsafe

Safe Super-C handles 98% of systems programming with zero compromises. The other 2% is where the metal lives: writing a custom allocator, talking to a memory-mapped hardware register, calling a C library, or squeezing a bit-packed tree into cache lines.

Super-C doesn't pretend `unsafe` doesn't exist: it puts **bright yellow caution tape** around it, keeps the blast radius tiny, and lets `super-c audit` inventory every square inch of it in one second.

## What Requires `unsafe`

Creating a raw pointer (`*const T` or `*mut T`) is harmless; it's just an address. **Using** it in ways the borrow checker cannot verify requires `unsafe`:

1. Dereferencing or indexing a raw pointer (`*p`, `p[i]`)
2. Pointer arithmetic (`p + n`, `p - n`)
3. Calling an `unsafe fn` or an `extern "C"` function
4. Calling a `@target_feature` function without holding that feature
5. Writing to a `static mut` or calling `va_arg`
6. Writing inline `asm`

Notice Super-C supports **both** block form (`unsafe { ... }`) and super-clean prefix expression form (`unsafe (*p)` or `unsafe c_call()`):

```superc
pub fn main() i32 {
    let mut vals: [i32; 4] = [10, 20, 30, 40];
    let base: *mut i32 = &mut vals[0];

    // Prefix expression form keeps unsafe blocks razor-thin!
    let second = unsafe (*(base + 1));
    unsafe {
        *(base + 2) = 99;
    }

    println("second={}, vals[2]={}", second, vals[2]);
    assert_eq(second, 20);
    assert_eq(vals[2], 99);
    return 0;
}
```

**Important myth-buster:** `unsafe` does **NOT** turn off the borrow checker, type checker, or heap-proof verifier! References inside an `unsafe` block are still borrow-checked, and `Global::owns` heap proofs still run. `unsafe` only unlocks the specific low-level operations listed above.

## Writing an `unsafe fn` (and Wrapping It Safely)

When a function has preconditions the type system cannot express (like *"caller guarantees `p` points to at least `len` initialized bytes"*), mark it `unsafe fn` and document the exact safety contract in its `///` comment:

```superc
/// Reads element `idx` from `base` without bounds checking.
///
/// Safety: `base` must point to at least `idx + 1` initialized `i64` values.
unsafe fn read_unchecked(base: *const i64, idx: usize) i64 {
    return *(base + idx);
}

fn safe_read(xs: []i64, idx: usize) Option<i64> {
    if idx >= xs.len() {
        return None;
    }
    return Some(unsafe read_unchecked(xs.ptr, idx));
}

pub fn main() i32 {
    let a: [i64; 3] = [7, 14, 21];
    println("safe_read(1) = {}", safe_read(a[0..3], 1).unwrap());
    assert(safe_read(a[0..3], 9).is_none());
    return 0;
}
```

This is the golden rule of `unsafe`: **keep `unsafe` tiny, prove the invariants around it, and expose a 100% safe wrapper.**

## Volatile Accesses (`std::mem::volatile`)

Talking to a memory-mapped hardware register (MMIO) or scrubbing a buffer so the optimizer doesn't delete your write as a "dead store"? Use `std::mem::volatile::read` and `std::mem::volatile::write`, never plain pointer reads/writes that the optimizer is allowed to cache in a register or delete.

## Auditing Your TCB with `super-c audit`

Every `unsafe` block, `unsafe fn`, `extern "C"` block, `@trusted`, `@unsafe`, `asm`, and `volatile` call is tracked automatically by `super-c audit`. And if you leave an unnecessary `unsafe` around completely safe code, `super-c lint` flags it immediately so your TCB never bloats by accident.

## Summary

- `unsafe` unlocks raw pointer deref/arithmetic, `extern "C"`, `unsafe fn`, `static mut`, and `asm`, without disabling the borrow checker or prover.
- Keep `unsafe` blocks tiny (prefix `unsafe expr` helps!) and wrap them behind safe APIs.
- Audit your entire project's `unsafe` surface in one command with `super-c audit`.
