# 6.3 Structuring Multi-Module Projects and Libraries

A single-file prototype is easy to love. A fifty-file codebase stays lovable only if its boundaries are crisp and its build manifest tells the whole story in ten lines.

## Executable vs Library Layouts

In `build.toml`, you declare either a binary (`bin`), a library (`lib`), or a library plus examples/tests:

```toml
# An executable project
bin = "server"
root = "src/main.spc"
```

```toml
# A static or shared library project
lib = "mylib"
root = "src/lib.spc"
```

A clean directory layout separates public entry points, internal implementation modules, optional C bindings (`ffi/`), and integration tests (`tests/`):

```text
my-project/
├── build.toml
├── src/
│   ├── main.spc          # thin CLI / entry point
│   ├── core/
│   │   ├── model.spc     # core data structures (`pub` API)
│   │   └── engine.spc    # internal algorithms (`pub(package)`)
│   └── io/
│       └── parser.spc    # input/output boundary
├── ffi/
│   └── zlib.spc          # C library bindings (Chapter 15)
├── docs/
│   └── overview.md       # auto-discovered by `super-c doc`
└── tests/
    └── engine_test.spc   # `@test` integration tests
```

## Exporting a C ABI from a Super-C Library

Building a library that C, Python, or Swift can link against? Mark the exported functions with `@export("exact_c_symbol")` (and use C-compatible scalars, pointers, or `@ordered` structs) and build with `super-c build --lib`:

```superc,no_run
@export("my_add_i64")
pub fn add(a: i64, b: i64) i64 {
    return a + b;
}
# pub fn main() i32 { return 0; }
```

`@export` pins the exact symbol name in the object file and tells the dead-code eliminator never to strip it, even when no Super-C function calls it.

## Keeping Compile Times Fast

Because Super-C caches each module's compiled representation in `.tu_cache`, a few simple architectural habits keep rebuilds sub-second even on huge projects:

1. **Keep `main.spc` thin:** put core logic in submodules so changing CLI flags doesn't re-optimize the engine.
2. **Keep interfaces small and types focused:** modules that don't use a changed function replay straight from `.tu_cache` without re-lowering a single line of LIR.
3. **Separate C bindings into `ffi/`:** keep `extern "C"` declarations in one place with `@link`, and wrap them in safe Super-C functions in `src/`.

Now that you can organize real projects cleanly, let's master Super-C's error handling, collections, iterators, and custom allocators in Chapter 7.
