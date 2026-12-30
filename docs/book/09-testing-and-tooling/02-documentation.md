# Documentation That Compiles (Or Refuses to Ship)

Nothing erodes a developer's trust faster than reading a documentation example, copying it into their project, and watching the compiler laugh at it because the API changed three months ago.

Super-C treats documentation as a first-class compiler artifact. One subcommand (`super-c doc`) generates a complete static HTML website, builds a full-text search index that works straight off `file://`, writes an `llms.txt` index for AI assistants, verifies every cross-reference link, and **compiles and executes every code block in your docs**.

## Writing `///` Doc Comments

Attach `///` comments to any `pub` item (functions, structs, enums, interfaces, methods, constants), and put a `//!` module header at the top of a file:

```superc,no_run
//! Fast temperature conversions for people who refuse to do mental arithmetic.

/// Converts degrees Celsius to Fahrenheit.
///
/// # Examples
///
/// ```superc
/// let f = c_to_f(100.0);
/// assert(f > 211.9 && f < 212.1);
/// ```
pub fn c_to_f(c: f64) f64 {
    return c * 9.0 / 5.0 + 32.0;
}
# pub fn main() i32 { return 0; }
```

Notice two conventions that keep codebases readable:

1. **Document the `pub` surface with `///`.** Private helpers use plain `//` comments so you never accidentally generate API docs for internal scaffolding.
2. **Link to other symbols with `` [`SymbolName`] ``.** Intra-doc links are resolved against the real symbol table. If you rename `c_to_f` to `celsius_to_fahrenheit` and forget a doc link, `super-c doc --check` catches the broken reference.

## Code Fence Modifiers in Doc Tests

Inside both `///` doc comments and Markdown guides under `docs/`, `super-c doc --test` extracts every `superc` (or `spc`) fenced block and checks it according to its modifier:

| Fence tag | What `super-c doc --test` does |
|---|---|
| ```` ```superc ```` | Compiles **and runs** the snippet. Must exit with code 0. |
| ```` ```superc,no_run ```` | Compiles and type-checks the snippet, but does not execute it (great for network/file/server examples or `@test` blocks). |
| ```` ```superc,compile_fail ```` | Compiles the snippet and **requires it to fail** (great for proving that the borrow checker or prover rejects bad code!). |
| ```` ```superc,ignore ```` | Skips compilation (reserve this for pseudocode or platform-only fragments). |

Any line inside a snippet that begins with `# ` (a hash followed by a space) is **compiled by `doc --test` but hidden from the rendered HTML**. Use it to hide boring boilerplate like helper structs or a dummy `main()` without cluttering what the reader sees.

Even better: if a snippet doesn't declare `fn main`, `super-c doc --test` automatically wraps the body in `pub fn main() i32 { ... return 0; }` (hoisting any `import` statements to the top) so short examples stay punchy.

## Generating, Browsing, and Testing Docs

Run `super-c doc` from your project root:

Generate HTML, search index, and `llms.txt` into `build/doc/` and open in your browser:

```sh
super-c doc --open
```

Run every doc test in your source files and `docs/` guides:

```sh
super-c doc --test
```

Check for broken intra-doc links without ignoring errors:

```sh
super-c doc --check
```

Enforce doc comment standards across the project:

```sh
super-c lint --docs
```

Every runnable `superc` code block on the generated HTML site gets a **Run** button (executing the snippet inline via WebAssembly and displaying the output right underneath without leaving the page), a **Lint** button (running `super-c lint --const --proofs` inline), an **Edit** button (opening the snippet in the full browser Playground), and a **Copy** button.

## Configuring `[doc]` in `build.toml`

If your project keeps extra directories you want documented alongside `src/` (for example, a workspace library or `std/`), declare defaults in `build.toml`:

```toml
[doc]
name = "My Project"
out = "build/doc"
include = ["docs"]
llms_txt = true
```

Now anyone on your team (or your CI pipeline) just runs `super-c doc`, `super-c doc --check`, and `super-c doc --test`. Documentation stops rotting the day the compiler starts grading it.
