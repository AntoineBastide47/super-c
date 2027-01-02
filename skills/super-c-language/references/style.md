# Super-C Style Guide

## Naming

| Element | Convention | Example |
|---|---|---|
| Functions, variables, files | `snake_case` | `parse_size`, `token_count` |
| Types, enum variants | `PascalCase` | `Counter`, `Shape::Circle` |
| Constants | `UPPER_SNAKE_CASE` | `SOURCE_PAD`, `ERRORS_MAX` |

- `super-c lint` enforces these naming conventions (parameters included) and a 5,000-line file cap
  (`src/driver/lint_style.spc`), skipping `extern "C"`, `@export`/`@import`, and `_`-prefixed names.
- Units and qualifiers go last, most significant to least (`latency_ms_max`).
- Prefix helpers with their parent operation (`resolve_call_args()` for `resolve_call()`).
- Name the concurrency feature "coroutines" (spawned with `launch`), never "goroutines" or `go`.

## File Organization

Top-down order:
1. Module-level comment (if needed; see `super-c-documentation`)
2. Imports
3. Constants (must be declared above first use)
4. Types (structs, enums, unions, aliases)
5. Main entry point or constructor
6. Methods and helpers
7. One `extend` block per type at file end
8. Interface conformance blocks (`extend T as I { .. }`) separate

Use `@derive(I, ..)` on struct/enum declarations for empty conformances; write empty
`extend T as I {}` only for builtins, foreign types, unions, concrete instances
(`extend W<bool> as D {}`), custom bounds, or conformance tests.

## Methods

- Free functions whose first parameter is `&T` or `&mut T` of a same-file type belong in that
  type's `extend` block (keep helpers on std or foreign receivers and function-pointer comparators
  free).
- Drop prefixes repeating the type name (`lexer_error` -> `error`); keep semantic prefixes
  (`b_*`, `ex_*`).
- Never move a module-level constant into an `extend` block (it becomes an associated constant
  and breaks bare references). `super-c fmt` parses only; verify renames with `super-c build`.

## Formatting and Comments

- `super-c fmt` (Wadler, width 120, 4-space indent) is authoritative. `@fmt.skip` exempts an
  item. Parameter groups (`a, b: T`) stay grouped; `fmt` aborts if its output comment count
  differs from the lexer's.
- For comment tiers, delete-test, and formatting rules, see `super-c-documentation`.

## Loops Over Buffers

Write multi-buffer loops over slice views (`[]mut T` destination, `[]T` sources) or use
`copy_from_slice` / `fill` so the language proves non-overlap and the vectorizer needs no
run-time alias check (raw pointers and `Vector` fields may alias). Reserve `@owned` for
container buffer fields (`Vector.ptr`, `Box.ptr`).

```superc
fn copy_words(dst: []mut u64, src: []u64) {
    for k in 0..dst.len() { dst[k] = src[k]; }
}
tus.as_mut_slice().fill(1);
```

## Imports and Platform Code

- Import only what you use (`super-c lint` flags unused imports); prefer qualified access
  (`mod::name`) when names overlap.
- Use `@platform(windows|macos|linux|wasm|ios|android)` and `@arch(x86_64|aarch64|wasm32)` on
  items; never use `#ifdef`.
