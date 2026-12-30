# Termination (decreases), panics if, and @prove_exhaustive

Proving that a function returns the right answer *if* it finishes is great, right up until it gets stuck in an infinite loop and warms your laptop like a space heater. Super-C lets you prove **termination**, document exact **panic conditions**, and even **exhaustively verify** tricky bit-twiddling functions over every single input!

## Proving Termination with `decreases`

Attach `decreases <expr>` to a loop or recursive function. The prover checks two properties:

1. The measure is always `>= 0` before each iteration or recursive call.
2. Every iteration or recursive call strictly reduces the measure (`next < current`).

Since a non-negative integer cannot decrease forever, termination is mathematically guaranteed!

```superc
fn gcd(a: u64, b: u64) u64
    requires a > 0 || b > 0
    decreases b
{
    if b == 0 {
        return a;
    }
    return gcd(b, a % b);
}

fn binary_search(xs: []i64, target: i64) Option<usize> {
    let mut lo: usize = 0;
    let mut hi: usize = xs.len();
    while lo < hi
        invariant lo <= hi && hi <= xs.len()
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2;
        if xs[mid] == target {
            return Some(mid);
        } else if xs[mid] < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return None;
}

pub fn main() i32 {
    println("gcd(48, 18) = {}", gcd(48, 18));
    let sorted: [i64; 5] = [2, 5, 9, 14, 21];
    println("found 14 at {}", binary_search(sorted[0..5], 14).unwrap());
    return 0;
}
```

Look at `binary_search`: not only did the prover verify that `mid` never overflows (thanks to `lo + (hi - lo) / 2`) and `xs[mid]` is always in bounds, it also proved `hi - lo` strictly shrinks on every branch, so the classic off-by-one infinite loop (`lo = mid` instead of `lo = mid + 1`) is **impossible to compile**!

## Documenting Exact Panic Conditions with `panics if`

Normally, once a function has a `requires` or `ensures` contract, the prover requires it to be **100% panic-free** (no division by zero, no out-of-bounds index, no overflow, no `panic()`).

What if a function *intentionally* panics on invalid input (like an unchecked lookup or a checked parser)? Declare `panics if <condition>`. The prover then verifies that **every panic path implies your condition**, and callers who satisfy `!<condition>` know the call cannot panic:

```superc
fn divide_or_panic(a: i64, b: i64) i64
    panics if b == 0 || (a == i64::MIN && b == -1)
    ensures |r| r == a / b
{
    if b == 0 {
        panic("division by zero");
    }
    if a == i64::MIN && b == -1 {
        panic("signed division overflow");
    }
    return a / b;
}

pub fn main() i32 {
    println("100 / 4 = {}", divide_or_panic(100, 4));
    return 0;
}
```

## Brute-Force Certainty: `@prove_exhaustive`

Some functions are notoriously painful for symbolic solvers (popcount bit-hacks, UTF-8 byte classification tables, nibble swaps, CRC lookup steps), yet their input domain is tiny (for example, all 256 values of a `u8` or all 65,536 values of a `u16`).

Slap `@prove_exhaustive` on the function, and the compiler literally **runs CTFE over every single input satisfying `requires`** (up to 65,536 inputs) and checks `ensures` on every one of them:

```superc
@prove_exhaustive
const fn is_ascii_hex(b: u8) bool
    ensures |r| r == ((b >= b'0' && b <= b'9') || (b >= b'a' && b <= b'f') || (b >= b'A' && b <= b'F'))
{
    let lo = b | 0x20u8;
    return (b >= b'0' && b <= b'9') || (lo >= b'a' && lo <= b'f');
}

pub fn main() i32 {
    println("is_ascii_hex('F') = {}, is_ascii_hex('G') = {}", is_ascii_hex(b'F'), is_ascii_hex(b'G'));
    return 0;
}
```

That bit-mask trick `b | 0x20u8` just got mathematically verified on all 256 possible bytes in milliseconds at compile time. Zero fuzzing needed, zero blind spots left.

## Summary

- `decreases E` proves loops and recursive functions always terminate.
- `panics if C` documents exact panic boundaries while keeping the rest of the function panic-free.
- `@prove_exhaustive` tests every legal input via CTFE (up to 65,536 inputs) to verify bit-level tricks with 100% certainty.
