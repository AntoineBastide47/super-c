# 6.1 Files, Directory Modules, and import

In C, sharing code between files means copy-pasting declarations into `.h` headers, remembering `#pragma once`, and praying the linker finds the `.c` file you forgot to add to your build script. In Rust, you have to remember to write `mod foo;` in `lib.rs` *and* `use crate::foo;` in every consumer.

Super-C follows a wonderfully boring rule: **one `.spc` file is one module, and its directory path *is* its module path.** No header files, no `mod` boilerplate, no duplicate declarations.

## How File Paths Map to Module Paths

Suppose your project has this layout:

```text
my-app/
├── build.toml
└── src/
    ├── main.spc
    ├── math/
    │   ├── vec2.spc
    │   └── matrix.spc
    └── net/
        └── http.spc
```

From `src/main.spc`, you import those files directly by their relative path from `src/` using `::`:

```superc,ignore
import math::vec2;               // brings `vec2` in scope: call `vec2::dot(...)`
import math::matrix as mat;      // alias: call `mat::mul(...)`
import net::http as *;           // glob import: brings public items directly into scope
```

Inside `src/math/matrix.spc`, you can import your sibling the exact same way (`import math::vec2;`).

## Importing From `std`

The standard library lives under `std::`. Core prelude types (`String`, `Vector`, `Map`, `Set`, `Box`, `Option`, `Result`, `Simd`, `Mask`, `println`, `format`, `assert_eq`) are already in scope everywhere. Everything else is one `import` away:

```superc
import std::math as math;
import std::collections::deque as dq;

pub fn main() i32 {
    let mut q = dq::Deque::<i32>::new();
    q.push_back(10);
    q.push_back(20);
    q.push_front(5);

    let root = math::sqrt(144.0);
    println("front={} len={} sqrt(144)={}", q.pop_front().unwrap(), q.len(), root);
    return 0;
}
```

## Importing Specific Items vs Qualified Names

Super-C favors qualified module prefixes (`fs::read_file`, `dq::Deque::new`) because they keep call sites self-documenting when reading a 1,000-line file cold. When a module name is long, alias it cleanly (`import std::parallel::channel as chan;`). Reserve `import foo as *;` for tight internal pairs or test helpers where everything in the module belongs together.

## Circular Imports? Not a Problem for Types!

Unlike C's fragile top-to-bottom header order, Super-C resolves module graphs cleanly across your package. Better yet, incremental `.tu_cache` tracks exact item-level dependencies between modules, so editing an internal helper in `math/vec2.spc` does **not** force `net/http.spc` to recompile!

## Summary

- Every `.spc` file is a module whose path matches its directory structure under `src/`.
- Use `import path::mod;`, `import path::mod as alias;`, or `import path::mod as *;`, with no header files or `mod` declarations needed.
- Core prelude types need no import; stdlib submodules live under `std::`.
