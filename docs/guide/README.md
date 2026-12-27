# Super-C Guides

These guides cover the Super-C language, standard library, CLI, build system, and environment
variables.

## Guides

| Guide | Contents |
| --- | --- |
| [Language Tour](language-tour.md) | Bindings, types, structs, enums, pattern matching, loops, generics, reflection, closures, `dyn`, memory, ownership, slices, modules, C FFI, attributes, testing, leak detection, and compile-time evaluation. |
| [Standard Library, SIMD, Math, Crypto, and Concurrency](stdlib-and-concurrency.md) | Prelude types, custom allocators, lazy iterators, proved constant-time `std::crypto`, `Simd<T, N>` and vector math, `std::math`, and `std::parallel` concurrency. |
| [CLI, Build System, Targets, and Emitted C](cli-and-build.md) | Installation, `build.toml`, profiles, optimization flags, targets and CPU features, full CLI subcommand reference, and `--emit-c` output layout. |
| [Environment Variables](env-vars.md) | Complete reference for toolchain, cache, compiler-check, debug, LSP, test-harness, and runtime environment variables. |

## SDK Documentation

- [Super-C Compiler API](../compiler-api/README.md) - native SDK, compiled-in analyzers and build hooks, C ABI (`libsuperc.h`), and JSON protocol (`super-c tool-server`).

## Generating Documentation and Running Doc-Tests

`super-c doc` builds a static HTML documentation site from `///` doc comments, tier-1 module
headers, auto-discovered `docs/` Markdown guides, `search-index.js` (so client-side search works
directly over `file://`), `search-index.json`, and `llms.txt` by default:

```sh
super-c doc --open                      # build docs into build/doc and open index.html in your browser
super-c doc --include=std --markdown    # add extra source dirs and emit Markdown mirrors
super-c doc --check                     # verify doc structure and intra-doc links without writing files
super-c doc --test docs/guide/*.md      # compile and run fenced Super-C doc-tests in Markdown guides
super-c lint --docs                     # enforce module headers, `///` placement, and intra-doc links
```

See [CLI, Build System, Targets, and Emitted C](cli-and-build.md#documentation-doc) for all
`super-c doc` flags and fenced code-block modifiers.
