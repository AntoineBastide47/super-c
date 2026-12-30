# 1.3 Projects with build.toml

Running a lone `.spc` file is great for quick experiments and winning arguments in group chats, but sooner or later your program grows past one file. You want a library module, a test suite, a release profile that turns the optimizer up to eleven, and a build system that doesn't require a PhD in esoteric tab-indentation folklore.

Enter `build.toml`.

## Your First Project Layout

A typical Super-C project looks refreshingly dull, and in software engineering, dull directory layouts are a love letter to your future self:

```text
my-app/
├── build.toml
└── src/
    ├── main.spc
    └── greet.spc
```

Here is the minimal `build.toml`:

```toml
bin = "my-app"
root = "src/main.spc"
```

That's the entire manifest. No boilerplate UUIDs, no boilerplate edition boilerplate, no XML.

Drop a helper module into `src/greet.spc`:

```superc,ignore
pub fn banner(name: str) String {
    return format("=== Welcome aboard, {}! ===", name);
}
```

And call it from `src/main.spc`:

```superc,ignore
import greet;

pub fn main() i32 {
    let msg = greet::banner("Captain");
    println("{}", msg);
    return 0;
}
```

Now run the project from the `my-app/` directory:

```sh
super-c run
```

Super-C reads `build.toml`, discovers `src/greet.spc` from the `import greet;` statement, compiles both modules, caches per-module artifacts in `build/debug/`, links `build/debug/my-app`, and runs it.

## Debug vs Release Profiles

Out of the box, Super-C comes with two built-in profiles:

| Profile | Command | What you get |
|---|---|---|
| `debug` (default) | `super-c build` / `super-c run` | Fast incremental compiles, debug info, full bounds & overflow checks |
| `release` | `super-c release` | Full `-O3` LIR optimization, inlining, SIMD vectorization, dead-code pruning |

Notice one refreshing quirk of Super-C: **integer overflow checks stay ON even in `release` by default** (`overflow-checks = true`). If you have a hot inner loop where you *want* wrapping arithmetic, Super-C gives you explicit wrapping ops or compile-time proofs that eliminate the check with zero runtime cost, rather than silently turning integer overflow into an ancient curse. You can still opt out per profile with `overflow-checks = false` if you truly want to live on the edge.

You can also define custom profiles directly in `build.toml`:

```toml
bin = "my-app"
root = "src/main.spc"

[profile.fast-dev]
opt = 1
debug = true

[profile.tiny]
opt = 3
overflow-checks = false
```

Then build with `super-c build --profile=tiny`.

## Formatting Without Debates

Every team eventually wastes an afternoon arguing over brace placement and line width. Super-C ends the war by decree:

```sh
super-c fmt
```

To verify formatting in CI (exiting with status `1` if any file needs formatting):

```sh
super-c fmt --check
```

One canonical style: 4-space indentation, 120-column line width, no configuration file to bikeshed.

## Checking the Build Without Running It

During development, you often want the compiler to type-check, borrow-check, and prove contracts without spending time linking a binary:

```sh
super-c check
```

And remember: incremental builds are backed by `.tu_cache` and `.opt_cache`, so editing one module only recompiles what actually changed.

Let's put `build.toml`, modules, and the standard library to work right now by building our first real program in Chapter 2.
