# Lint, Audit, and Hotspot: Three Built-In Second Opinions

Most languages give you a compiler and tell you to go shopping on GitHub for a formatter, a linter, a security auditor, and a profiler. Super-C puts them all in the same binary, reading the same typed IR, so they never disagree about syntax or macros.

## `super-c fmt`: Zero Bike-Shedding

Format the whole project in place, verify formatting in CI, or strip redundant type annotations and turbofish with `-s` (`--simplify`):

```sh
super-c fmt
```

```sh
super-c fmt --check
```

```sh
super-c fmt -s
```

`super-c fmt` uses a Wadler-Lindig pretty-printer targeting 120 columns. Put `@fmt.skip` above a hand-aligned lookup table or bitmask matrix if you want the formatter to respect your carefully curated whitespace.

## `super-c lint`: Your Pedantic (Yet Helpful) Co-Worker

Run standard lints, auto-fix mechanical issues, or enable focused lint passes:

```sh
super-c lint
```

- `super-c lint --fix`: auto-fix safe mechanical issues
- `super-c lint --const`: suggest functions that could be `const fn`
- `super-c lint --proofs`: flag runtime asserts that the prover can discharge
- `super-c lint --docs`: enforce `///` doc comments and link hygiene

`super-c lint` catches dead imports, unused `mut`, unnecessary `unsafe`, unreachable branches, constant conditions, dead stores, discarded pure results, missing `Free` implementations (`missing-free` is an error!), and even concurrency hazards like unbounded blocking waits inside `Free::free`.

## `super-c audit`: Know Your Trusted Computing Base

Security reviews shouldn't start with `grep -rn unsafe src/` and a prayer. `super-c audit` inventories every piece of your Trusted Computing Base (TCB) per package:

- `unsafe` blocks and `unsafe fn` declarations
- `extern` FFI blocks
- `@trusted` and `@unsafe` annotations
- inline `asm` blocks
- `volatile` memory accesses

```sh
super-c audit
```

Pass `--std` to include `std/` and `ffi/`, or `--json` for a machine-readable CI report:

```sh
super-c audit --std --json
```

If a dependency quietly slips an `asm` block or an `extern "C"` call into a minor update, `super-c audit --json` makes it light up like a Christmas tree in code review.

## `super-c api`: Contract-Aware Semver Diffing

Building a library? Capture a snapshot of your public API (including types, fields, `@attribute` schemas, `sealed` interfaces, and `requires`/`ensures` contracts) and diff releases automatically:

Capture a baseline snapshot before editing:

```sh
super-c api dump -o v1.json
```

After making edits, capture the new snapshot and fail on any breaking change:

```sh
super-c api dump -o v2.json
super-c api diff v1.json v2.json --fail-on-breaking
```

Tightening a `requires` precondition or loosening an `ensures` postcondition is flagged as a `BREAKING` change automatically. You don't need a human reviewer to spot a subtle contract regression at 4:55 PM on a Friday.

## `super-c hotspot`: Static Big-O + Built-In Profiler

Here is a feature you rarely see baked directly into a compiler. `super-c hotspot` analyzes your program's **post-optimization release LIR** to compute symbolic Big-O complexity, detect hidden allocations inside loops, and (in live mode) sample your running binary at 999 Hz with zero external tools.

Try picturing this classic performance trap (click **Hotspot** to inspect it right here):

```superc,hotspot
fn has_duplicate(xs: []i64) bool {
    let n = xs.len();
    for i in 0..n {
        for j in (i + 1)..n {
            if xs[i] == xs[j] {
                return true;
            }
        }
    }
    return false;
}

pub fn main() i32 {
    let nums: [i64; 5] = [3, 1, 4, 1, 5];
    println("duplicate? {}", has_duplicate(nums[0..5]));
    return 0;
}
```

Run `super-c hotspot --static` on that file and it immediately reports `O(n^2)` for `has_duplicate`, complete with loop nesting depth `[loop(d=2)]`. If you accidentally call `vec.push(...)` inside a loop without `with_capacity`, it emits an `[alloc-in-loop]` alert pointing straight at the line.

And because `hotspot` runs **after** the optimizer (`-O3` by default), it never wastes your time complaining about bounds checks the prover already deleted, helper functions the inliner already flattened, or loop-invariant divisions LICM already hoisted out of the loop.

Instant static Big-O and `alloc-in-loop` report:

```sh
super-c hotspot --static
```

Live 999 Hz native CPU sampling:

```sh
super-c hotspot --sample -- my-args
```

Exact basic-block execution counts:

```sh
super-c hotspot --block-counts -- my-args
```

Concrete rewrite suggestions only:

```sh
super-c hotspot --suggest
```

Between `lint`, `audit`, `api diff`, and `hotspot`, you catch correctness bugs, security creep, semver breaks, and quadratic blowups before your code ever leaves your laptop.
