# Struct Invariants: Illegal States Made Uncompileable

Everyone loves quoting *"make illegal states unrepresentable,"* right up until they have to model a ring buffer where `head < cap && len <= cap`, or a date range where `start <= end`, or a non-empty bounded gauge where `value <= max`.

Usually you end up sprinkling `debug_assert!(self.len <= self.cap)` across nineteen methods and hoping nobody mutates a field directly. Super-C lets you write the **`invariant` once, right on the `struct` header**, and enforces it automatically across your entire program.

## Declaring a Struct `invariant`

Place `invariant <condition>` between the struct's name and its opening `{`. The invariant may read private or `pub(read)` fields (so outside code can never sneak in and break it behind your back!):

```superc
struct BoundedCounter
    invariant self.max > 0 && self.val <= self.max
{
    pub(read) val: u32,
    pub(read) max: u32,
}

extend BoundedCounter {
    pub fn new(max: u32) BoundedCounter
        requires max > 0
    {
        return BoundedCounter { val: 0, max: max };
    }

    pub fn inc(self: &mut Self) {
        if self.val < self.max {
            self.val += 1;
        }
    }

    pub fn reset(self: &mut Self) {
        self.val = 0;
    }

    pub fn remaining(self: &Self) u32
        ensures |r| r <= self.max
    {
        // The prover already knows `self.val <= self.max`, so subtraction never underflows!
        return self.max - self.val;
    }

    pub fn bucket_width(self: &Self) u32 {
        // Notice: NO division-by-zero check needed!
        // The prover already knows `self.max > 0` from the struct invariant.
        return 100u32 / self.max;
    }
}

pub fn main() i32 {
    let mut c = BoundedCounter::new(4);
    c.inc();
    c.inc();
    println("val={}/{}, remaining={}, bucket_width={}", c.val, c.max, c.remaining(), c.bucket_width());
    assert_eq(c.remaining(), 2u32);
    assert_eq(c.bucket_width(), 25u32);
    c.reset();
    assert_eq(c.val, 0u32);
    return 0;
}
```

Look closely at `remaining` and `bucket_width`:

- There is no `if self.max == 0` guard in `bucket_width`, yet the prover **proves** `100u32 / self.max` can never divide by zero, because `self.max > 0` is guaranteed by `BoundedCounter`'s invariant!
- And in `remaining`, the prover **proves** `self.max - self.val` can never underflow, because `self.val <= self.max` is guaranteed too!

## How the Compiler Enforces It

Inside the file that defines `BoundedCounter`:

- Every constructor and method **assumes** the invariant on entry (for any `&Self` / `&mut Self` / `Self` parameter).
- Every constructor and method must **prove** the invariant before returning, dropping, calling another function, or hitting a potential panic point.

Outside that file:

- Code can read `c.val` and `c.max` freely (they are `pub(read)`), cannot mutate them directly, and **assumes** the invariant automatically whenever it holds a `BoundedCounter`.

## Break It on Purpose

Watch what happens if a method forgets to clamp `self.val` before incrementing:

```superc,compile_fail
struct BoundedCounter
    invariant self.max > 0 && self.val <= self.max
{
    val: u32,
    max: u32,
}

extend BoundedCounter {
    pub fn buggy_inc(self: &mut Self) {
        // Fails! If `self.val == self.max`, `self.val += 1` violates the struct invariant.
        self.val += 1;
    }
}

pub fn main() i32 {
    return 0;
}
```

The compiler rejects `buggy_inc` right at the definition; you don't even have to write a caller to catch the bug!

## Composition for Free

If `struct Dashboard` contains a field of type `BoundedCounter` (in the same file) and doesn't write its own invariant, `Dashboard` **automatically inherits** the conjunction of its invariant-bearing fields' invariants. Safety composes upward without extra typing.

## Summary

- Put `invariant ...` on a `struct` header over private or `pub(read)` fields to guarantee structural invariants everywhere.
- Methods inside the defining file prove the invariant at returns and calls; all other code gets the guarantee for free.
- Proved invariants eliminate defensive checks like `if self.max == 0` and feed directly into the optimizer.
