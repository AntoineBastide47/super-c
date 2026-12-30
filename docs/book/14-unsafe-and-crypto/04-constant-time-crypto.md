# Constant-Time Cryptography (Secret<T> and @constant_time)

Here is a horror story that keeps security engineers awake at night.

You write a beautifully careful constant-time MAC comparison in C using bitwise XOR and OR so an attacker can't measure timing differences and recover your authentication key one byte at a time. You compile with `-O3`. The optimizer looks at your clever bitwise mask, smiles proudly, says *"Hey! I can replace this with an early-exit branch!"*, and **silently reintroduces the timing side channel into your machine code**.

Super-C refuses to let the optimizer betray your cryptography. It combines a **type-level taint barrier (`Secret<T>`)** with a **post-optimization machine-code verifier (`@constant_time`)**.

## Wrappers That Refuse to Leak: `Secret<T>`

`std::crypto::secret::Secret<T>` wraps secret scalars (`u8`, `u16`, `u32`, `u64`, `usize`, `bool`). You can **only** manipulate a `Secret<T>` through its branchless constant-time operations (`new`, `declassify`, wrapping `+ - *`, bitwise `& | ^`, public-count shifts/rotates, `eq`/`ne`/`lt`/`le`/`gt`/`ge` returning `Secret<bool>`, and `Secret::pick` for constant-time selection):

```superc,inspect
import std::crypto::secret as secret;

@constant_time
@noinline
pub fn ct_eq_bytes(a: []secret::Secret<u8>, b: []secret::Secret<u8>) secret::Secret<bool> {
    if a.len() != b.len() {
        return secret::Secret::<bool>::new(false);
    }
    let mut diff = secret::Secret::<u8>::new(0);
    for i in 0..a.len() {
        diff = diff | (a[i] ^ b[i]);
    }
    return diff.eq(secret::Secret::<u8>::new(0));
}

pub fn main() i32 {
    let k1: [secret::Secret<u8>; 4] = [
        secret::Secret::<u8>::new(0xde),
        secret::Secret::<u8>::new(0xad),
        secret::Secret::<u8>::new(0xbe),
        secret::Secret::<u8>::new(0xef),
    ];
    let k2: [secret::Secret<u8>; 4] = [
        secret::Secret::<u8>::new(0xde),
        secret::Secret::<u8>::new(0xad),
        secret::Secret::<u8>::new(0xbe),
        secret::Secret::<u8>::new(0xef),
    ];

    // Explicit declassification boundary ONLY for the final boolean verdict!
    let matched = ct_eq_bytes(k1[0..4], k2[0..4]).declassify();
    println("MAC tags match? {}", matched);
    assert(matched);
    return 0;
}
```

## What `@constant_time` Verifies *After* Optimization

Marking a function `@constant_time` runs a dedicated **post-optimization codegen verifier** on the actual lowered instructions (even if the function isn't called yet!). It rejects:

- Any branch whose condition depends on a secret
- Any memory address or array index derived from a secret (blocking cache-timing attacks!)
- Variable-latency instructions (`div`, `rem`, floating-point ops, atomics, syscalls, indirect calls) on secrets
- Passing a `Secret` into any non-`@constant_time` function or returning a secret un-wrapped

And on **ARM64**, `@constant_time` functions automatically enable and restore **`PSTATE.DIT` (Data Independent Timing)** on entry and return so the CPU hardware itself does not shortcut arithmetic on secret operands!

## Break It on Purpose

Try branching on a `Secret<u8>` or using it as an array index: the compiler shuts it down immediately!

```superc,compile_fail
import std::crypto::secret as secret;

@constant_time
fn leaky_lookup(table: [u8; 4], idx: secret::Secret<u8>) u8 {
    // Compile error! Cannot index memory with a Secret<u8>.
    return table[idx as usize];
}

pub fn main() i32 {
    return 0;
}
```

And if you need production-ready cryptography without rolling your own primitives, `std::crypto` ships constant-time, hardware-accelerated SHA-256, SHA-512, SHA-3, AES-GCM, ChaCha20-Poly1305, HMAC, HKDF, and Ed25519, all checked under `@constant_time`!

## Summary

- Wrap keys, plaintexts, and MACs in `std::crypto::secret::Secret<T>` so branching, indexing, and division on secrets fail at typecheck time.
- Tag crypto functions `@constant_time` to verify the **post-optimization machine code** (and automatically manage ARM64 `PSTATE.DIT`).
- Exit the secret domain only at explicit, auditable `.declassify()` boundaries.
