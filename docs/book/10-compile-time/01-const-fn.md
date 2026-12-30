# const fn, CTFE, and static_assert

The fastest code your CPU will ever run is code it **never runs at all**, because the compiler already computed the answer while you were sipping your coffee.

In C, compile-time programming meant wrestling the C preprocessor, an enthusiastic but blind text-substitution engine that would happily turn `SQUARE(x++)` into an incident report. Super-C throws the preprocessor into the ocean and replaces it with **real Compile-Time Function Evaluation (CTFE)** over the actual language.

## Writing `const fn`

Mark a pure function `const fn`, and Super-C verifies at declaration time that it can run inside the compiler's own evaluator:

```superc
const fn fib(n: u64) u64 {
    let mut a: u64 = 0;
    let mut b: u64 = 1;
    let mut i: u64 = 0;
    while i < n {
        let next = a + b;
        a = b;
        b = next;
        i += 1;
    }
    return a;
}

const FIB_20: u64 = fib(20);

const fn make_squares<const N: usize>() [u64; N] {
    let mut table: [u64; N] = [0; N];
    let mut i: usize = 0;
    while i < N {
        let v = i as u64;
        table[i] = v * v;
        i += 1;
    }
    return table;
}

const SQUARES: [u64; 8] = make_squares::<8>();

pub fn main() i32 {
    println("FIB_20 = {}", FIB_20);
    println("SQUARES[7] = {}", SQUARES[7]);
    assert_eq(FIB_20, 6765u64);
    assert_eq(SQUARES[7], 49u64);
    return 0;
}
```

Look closely at what just happened:

1. `FIB_20` and `SQUARES` are baked straight into read-only data at compile time, with zero runtime loops and zero initialization races.
2. You can call the **exact same `const fn`** with runtime variables too! When called with constants outside a `const` context, Super-C folds it automatically; when called with runtime inputs, it runs normally as native machine code.
3. Want to discover which functions in your existing codebase can already be marked `const fn`? Run `super-c lint --const` and let the compiler tell you.

## What Works at Compile Time (Hint: Way More Than You Expect)

Unlike languages where compile-time evaluation feels like coding in a straightjacket, Super-C's CTFE supports:

- Loops (`while`, `for`), recursion, structs, enums, arrays, slices, and unions
- Generic functions and const generics (`[u8; table_size(8)]`)
- Floating-point arithmetic (including arbitrary-width `Float<E, F>`)
- Heap-allocating data structures (`Vector`, `String`, and friends), both as scratch space inside `const fn` and as materialized `const` values

What *cannot* happen in a `const fn`? Anything tied to the outside world or variadic C ABI: `extern "C"` calls (without `@unsafe(const)`), reading or writing `static mut`, variadic functions (like `println` or `assert`), and `@no_const` OS-handle types.

## Materializing Owning Heap Data as `const` Items

You do not have to throw your `Vector` or `String` away before returning from a `const fn`. Super-C can materialize owning heap data structures directly into top-level or local `const` items:

```superc
const fn small_primes(limit: u32) Vector<u32> {
    let mut out = Vector::<u32>::new();
    let mut n: u32 = 2;
    while n <= limit {
        let mut is_prime = true;
        let mut d: u32 = 2;
        while d * d <= n {
            if n % d == 0 {
                is_prime = false;
                break;
            }
            d += 1;
        }
        if is_prime {
            out.push(n);
        }
        n += 1;
    }
    return out;
}

const PRIMES: Vector<u32> = small_primes(30);
const BANNER: String = String::from_str("Super-C static table");

fn sum_table(xs: &Vector<u32>) u32 {
    let mut total: u32 = 0;
    for i in 0..xs.len() {
        total += xs[i];
    }
    return total;
}

pub fn main() i32 {
    println("{}: {} primes, first={}, sum={}", BANNER.as_str(), PRIMES.len(), PRIMES[0], sum_table(&PRIMES));
    assert_eq(PRIMES.len(), 10usize);
    assert_eq(PRIMES[0], 2u32);
    assert_eq(sum_table(&PRIMES), 129u32);
    return 0;
}
```

Three rules keep materialized owning constants completely safe and zero-cost:

1. **Baked into static storage at compile time.** The compiler evaluates `small_primes(30)` and `String::from_str(...)` during compilation and places the backing bytes and headers directly into read-only static memory. At runtime, there is zero heap allocation and zero startup initialization cost.
2. **Borrow-only: you cannot move out or mutate them.** Because the backing buffer lives in static storage, moving `PRIMES` into an owning variable or function parameter would cause runtime RAII to call `free` on static memory. The compiler forbids moving or mutating materialized `const` values, so callers always borrow from them (`&PRIMES`, `PRIMES[i]`, `BANNER.as_str()`).
3. **Stateless allocators only.** The container's allocator must be stateless (such as the default `Global` allocator), since a runtime allocator instance like a stack pool or arena does not exist in static storage.

Try moving a materialized `const Vector` by value and the compiler stops you before a single instruction runs:

```superc,compile_fail
const ITEMS: Vector<u32> = [1u32, 2u32, 3u32].into();

pub fn main() i32 {
    let stolen = ITEMS;
    println("{}", stolen.len());
    return 0;
}
```

## `static_assert`: Fail the Build, Not Production

Sometimes an invariant isn't worth checking at runtime: you want compilation itself to slam on the brakes if someone breaks a struct's size, a lookup table's length, or a generic parameter's assumption:

```superc
struct PacketHeader {
    pub magic: u32,
    pub length: u16,
    pub flags: u16,
}

static_assert(sizeof(PacketHeader) == 8, "PacketHeader wire format must stay 8 bytes");
static_assert(alignof(PacketHeader) <= 8, "PacketHeader alignment exceeded 8 bytes");

fn require_wide_int<T>(x: T) usize {
    static_assert(sizeof(T) >= 4, "require_wide_int needs at least a 32-bit type");
    let _ = x;
    return sizeof(T);
}

pub fn main() i32 {
    println("header={} bytes, i64={} bytes", sizeof(PacketHeader), require_wide_int(10i64));
    return 0;
}
```

Notice `static_assert` inside `require_wide_int<T>`: it is evaluated **per concrete instantiation**! Call `require_wide_int(10i64)` and it passes; call `require_wide_int(10u8)` and the build fails immediately with a note naming `T = u8`:

```superc,compile_fail
fn require_wide_int<T>(x: T) usize {
    static_assert(sizeof(T) >= 4, "require_wide_int needs at least a 32-bit type");
    let _ = x;
    return sizeof(T);
}

pub fn main() i32 {
    let _ = require_wide_int(10u8);
    return 0;
}
```

## Summary

- `const fn` runs the exact same function at compile time (in `const`, `static`, array lengths, and constant calls) or at runtime.
- Owning heap types (`Vector`, `String`) can be materialized into `const` items in read-only static storage (zero runtime allocation, borrow-only, stateless allocator required).
- `static_assert(cond, "msg")` checks compile-time invariants at top level, in functions, and per instantiation of generic functions.
- Run `super-c lint --const` to spot pure functions ready to graduate to `const fn`.
