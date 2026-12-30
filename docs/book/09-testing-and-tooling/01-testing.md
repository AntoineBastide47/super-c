# Testing and Benchmarking That Actually Isolate Your Bugs

Testing in some languages feels like hosting a dinner party where all the guests share one fork and one napkin. One test mutates a global, another test triggers a segfault, and suddenly your entire suite burns down and you don't even know which guest brought the matches.

Super-C's built-in test runner takes the opposite stance: **fork isolation by default**, value-based fixtures, automatic memory leak detection, and zero third-party test frameworks required.

## Your First `@test`

Mark any zero-argument function (or fixture-taking function) with `@test`:

```superc,no_run
fn add(a: i64, b: i64) i64 {
    return a + b;
}

@test
fn addition_works() {
    assert_eq(add(2, 2), 4);
    assert_ne(add(2, 2), 5);
    assert(add(10, -3) > 0, "ten minus three should still be positive");
}
# pub fn main() i32 { return 0; }
```

In a normal `super-c build`, `@test` functions are not even emitted into your binary. Your production executable doesn't carry a single byte of test baggage. When you run `super-c test`, the compiler compiles them, links the test runner, and forks a separate process for every test.

## Built-in Assertions (Including Heap Budgets!)

You get the usual suspects, plus two allocation assertions that systems programmers quietly weep tears of joy over:

| Builtin | What it checks |
|---|---|
| `assert(cond)` / `assert(cond, "msg")` | Fails with source text and `file:line` |
| `assert_eq(a, b)` / `assert_ne(a, b)` | Prints left and right values on mismatch |
| `assert_no_alloc(expr)` | Evaluates `expr`, returns its value, and aborts if it did *any* heap allocation |
| `assert_allocs(max, expr)` | Evaluates `expr`, returns its value, and aborts if heap allocations exceed `max` |

Imagine writing a hot parser loop and sealing its contract in a test:

```superc
fn sum_slice(xs: []i64) i64 {
    let mut total: i64 = 0;
    for x in xs {
        total += x;
    }
    return total;
}

pub fn main() i32 {
    let data: [i64; 4] = [10, 20, 30, 40];
    let total = assert_no_alloc(sum_slice(data[0..4]));
    assert_eq(total, 100);
    println("zero allocations, total = {}", total);
    return 0;
}
```

If someone later sneaks an accidental `String::from_str` or temporary `Vector` inside `sum_slice`, `assert_no_alloc` catches them red-handed.

## Fixtures: `@test_init` and `@test_free`

Tests that need fresh setup data use `@test_init` to return a **value**: a plain struct or enum built fresh for every test that takes it as a parameter:

```superc,no_run
struct Ledger {
    pub entries: Vector<i64>,
}

@test_init
fn make_ledger() Ledger {
    let mut v = Vector::<i64>::new();
    v.push(100);
    v.push(250);
    return Ledger { entries: v };
}

@test_free
fn teardown_ledger(fx: &mut Ledger) {
    // Only needed for out-of-band side effects like temp files or sockets.
    // Owned memory (fx.entries) is RAII-freed automatically after @test_free.
    let _ = fx;
}

@test
fn ledger_sums_cleanly(fx: &mut Ledger) {
    let mut total: i64 = 0;
    while let Some(x) = fx.entries.pop() {
        total += x;
    }
    assert_eq(total, 350);
}
# pub fn main() i32 { return 0; }
```

Need a heavy read-only fixture built **once** for the entire test suite (like an initialized database or preloaded corpus)? Use `@test_init(global)` and `@test_free(global)`. Each test receives the global fixture as a shared `&GlobalEnv` reference, and because every test runs in a forked child process, POSIX copy-on-write guarantees one test cannot corrupt the global fixture for another. Just remember the parameter order: per-test fixture first, `&GlobalEnv` second.

## Method Suites

You can also group tests directly inside an inherent `extend` block on a type. The receiver *is* the fixture:

```superc,no_run
struct Counter {
    pub n: i64,
}

extend Counter {
    pub fn bump(self: &mut Counter) {
        self.n += 1;
    }

    @test_init
    fn setup() Counter {
        return Counter { n: 0 };
    }

    @test
    fn starts_at_zero(self: &Counter) {
        assert_eq(self.n, 0);
    }

    @test
    fn bump_increments(self: &mut Counter) {
        self.bump();
        assert_eq(self.n, 1);
    }
}
# pub fn main() i32 { return 0; }
```

## Expected Panics and Timeouts

Want to verify that your function actually panics on garbage input, or that a stress test doesn't hang until the heat death of the universe?

```superc,no_run
@test(should_panic)
fn rejects_negative_budget() {
    panic("budget cannot be negative");
}

@test(timeout = 10)
fn finishes_fast() {
    assert_eq(6 * 7, 42);
}

@test(should_panic, timeout = 5)
fn fails_fast_and_loud() {
    panic("kaboom");
}
# pub fn main() i32 { return 0; }
```

If a forked test times out on POSIX, the runner doesn't just shrug and print `TIMEOUT`. It sends `SIGURG` across the test's entire process tree, dumps stack traces for every thread (plus the async reactor state if running), and prints them right in your terminal before terminating the stuck tree.

## Leak Detection and Running Tests Fast

Every test binary understands `SC_LEAK_CHECK`:

Quiet output (only failed tests and summary), parallel jobs, fatal on leaks:

```sh
SC_LEAK_CHECK=fatal super-c test --quiet
```

Filter to matching test names:

```sh
super-c test --quiet --filter=ledger
```

Split a large CI suite into 4 shards:

```sh
super-c test --quiet --test-shard=1/4
```

Run in-process when attaching `lldb` or `gdb` (skips `should_panic` and timeouts):

```sh
super-c test --test-no-fork --filter=ledger
```

If any test leaks a single heap allocation under `SC_LEAK_CHECK=fatal`, the child exits with status 23 and prints the leaking allocation site. You don't have to install Valgrind, wait 10× longer, and squint through twenty screens of glibc suppression files. It's already built in.

## Benchmarking with `@bench`

Unit tests tell you that your code gets the right answer. Benchmarks tell you whether it gets the right answer before the user closes the tab.

Just like `@test`, benchmarking ships inside the compiler and standard library (`std::testing::bench`). Put `@bench` on any top-level `pub fn` taking `&mut bench::Bencher`:

```superc,no_run
import std::testing::bench as bench;

@bench
pub fn fnv1a_mix(b: &mut bench::Bencher) {
    let n: i64 = 262144;
    b.each(n);
    b.unit("step");
    while b.running() {
        let mut h: u64 = 0xcbf29ce484222325u64;
        for i in 0..n {
            h ^= (i as u64).wrapping_mul(0x9e3779b97f4a7c15u64);
            h = h.wrapping_mul(0x100000001b3u64);
        }
        bench::black_box(h);
    }
}
# pub fn main() i32 { return 0; }
```

Click **Bench** above to compile it with full optimizations and run all 100 timed rounds right in your browser!

Here is what each `Bencher` method does:

- **`while b.running()`**: drives the benchmark state machine (warmup round recorded as cold, 100 throughput rounds for `median`, `min`, `p95`, `p99`, and `sd`, plus diagnostic allocation-counting rounds on native targets).
- **`bench::black_box(value)`**: an opaque compiler barrier so the optimizer cannot delete your work or fold the entire loop into a single constant.
- **`b.each(n)` and `b.unit("step")`**: tell the report how many items each round processed so it prints nanoseconds per item.
- **`b.pause()` and `b.resume()`**: exclude per-round setup (like cloning a buffer) from the timed interval.
- **`b.tally(done, ok)`**: verifies correctness inside the benchmark; if `ok != done`, the benchmark fails instead of proudly reporting a fast wrong answer.
- **`@bench(log_results = false)`**: marks a benchmark that prints its own custom table and suppresses the default report.

In a project, place benchmark files under `bench/` (or run a standalone file directly):

Run every `@bench` in `bench/` (compiled with the `bench` profile):

```sh
super-c bench
```

Run a single standalone benchmark file or filter by name:

```sh
super-c bench my_bench.spc
super-c bench --filter=fnv1a
```

Save a JSONL baseline and check a later refactor for regressions:

```sh
SC_BENCH_LOG=baseline.jsonl super-c bench --filter=fnv1a
super-c bench --filter=fnv1a --against=baseline.jsonl
```
