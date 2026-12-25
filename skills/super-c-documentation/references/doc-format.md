# Canonical `///` Documentation Format

This reference specifies the documentation syntax parsed by `src/doc/extract.spc` and shared by
`super-c doc`, `super-c lsp`, `super-c lint --docs`, and executable doc-tests. See
[rules-and-examples.md](rules-and-examples.md) for when to write a comment and which tier to use.

## Attachment and Attribute Skipping

- **Module headers (`extract_module_header`):** contiguous `//` lines starting at line 1 of the
  file, ending at the first blank line or non-comment item. The extractor strips `//` (or `///`)
  and one optional leading space. Module headers must use plain `//` (never `///` or mixed
  `//`/`///`).
- **Declaration docs (`extract_decl_doc`):** contiguous comment lines directly above a
  declaration. Single-line `@attr` and balanced multi-line `@attr(...)` blocks sitting between
  the comment block and the declaration are skipped automatically, as are inline `@attr(...)`
  attributes on the declaration line before item keywords (`pub`, `pub(package)`, `pub(module)`,
  `pub(read)`, `fn`, `const`, `unsafe`, `extern`, `struct`, `union`, `enum`, `interface`,
  `sealed`, `type`, `static`, `mut`, `extend`, `spec`, `lemma`, `ghost`).
- **Blank lines detach:** an empty line between a comment block and a declaration stops upward
  scanning; that comment does not attach to the declaration.
- **No mixing:** do not mix `///` and `//` in one attached block (`DOC_MIXED`). Keep public API
  docs strictly `///` and internal notes strictly `//`.

```superc
/// Return the capacity of the vector without allocating.
@inline
@deprecated("use cap()")
pub fn capacity(self: &Self) usize { .. }
```

## Summary Paragraph

The summary paragraph is every non-empty line at the start of the stripped doc body up to the
first blank line, recognized lead-in section, or fenced code block. Multiple lines in the summary
are joined with a single space.

- Write in present tense, information-first ("Return the byte length...", "Sort elements in
  place...").
- Never open with "This function...", "This struct...", or "Method that...".
- Keep the summary self-contained: `super-c doc` indexes and `super-c lsp` completion items display
  it on its own.

## Terse Lead-In Sections

Use capitalized lead-in labels at the start of a trimmed line instead of Markdown `#`/`##`
headings. `src/doc/extract.spc` recognizes exactly these seven labels:

| Lead-in | Purpose |
|---|---|
| `Panics:` | Conditions that abort or panic. Required on panicking `pub` APIs. |
| `Safety:` | Preconditions the caller must uphold. Required on `pub unsafe fn` and unsafe items. |
| `Ownership:` | Move, borrow, aliasing, or lifetime obligations not obvious from the signature. |
| `Errors:` | Failure variants or error returns and the conditions that trigger them. |
| `Complexity:` | Non-obvious time, space, or allocation bounds. |
| `Examples:` | Optional label introducing fenced examples (a fence may also follow a blank line directly). |
| `Note:` | Concise behavioral caveat or platform constraint. |

Continuation lines immediately following a lead-in join into that section's body with a single
space until the next blank line, another lead-in label, or a fenced code block.

```superc
/// Split the slice into two disjoint mutable slices at `mid`.
///
/// Panics: `mid > self.len()`.
/// Complexity: O(1) time and space; does not allocate.
pub fn split_at_mut(self: &mut [T], mid: usize) (&mut [T], &mut [T]) { .. }
```

## Intra-Doc Symbol Links

The link scanner (`src/doc/extract.spc`) parses intra-doc symbol links on every non-fenced line
outside inline backtick code spans (`` `...` ``). Allowed target characters are ASCII letters,
digits, `_`, `:`, `.`, and `@`.

Two forms are recognized:

- **Direct link:** `` [`Symbol`] ``, `` [`mod::Item`] ``, `` [`Type::method`] ``, or `` [`@attr`] ``.
  Rendered text equals the symbol path.
- **Aliased link:** `[label]` immediately followed by `` (`Target`) `` with no space between `]`
  and `(`. Rendered text is `label`; resolved symbol is `Target`. Both `label` and `Target` must
  be non-empty.

```superc
/// Reserve room for at least `additional` more elements. See [`Vector::push`] and
/// [`Vector::with_capacity`].
pub fn reserve(self: &mut Self, additional: usize) { .. }
```

- Every intra-doc link must resolve to a visible symbol; broken targets trigger `doc_broken_link`
  (`E0591`).
- Links inside inline backticks or fenced code blocks are ignored by the scanner.

## Fenced Super-C Code Blocks and Doc-Tests

Fenced code blocks open and close with ```` ``` ```` at the start of a trimmed line. Info string
tokens are separated by commas, spaces, or tabs. A block is classified as Super-C when its info
string contains `superc` or `spc`; any other info string (`c`, `sh`, `text`, or empty) is treated
as non-executable verbatim code (`FENCE_OTHER`).

| Fence header | Mode | Doc-test behavior |
|---|---|---|
| ```` ```superc ```` | Run | Compile and execute. Use as the default for public API examples. |
| ```` ```superc,no_run ```` | Compile-only | Compile to verify syntax and types; do not execute (I/O, network, process exit). |
| ```` ```superc,compile_fail ```` | Compile-fail | Must fail to compile (demonstrates borrowck, ownership, or type rejection). |
| ```` ```superc,ignore ```` | Ignored | Skip compilation and execution. Use only when a snippet is intentionally incomplete. |

If multiple modifiers appear in one info string, the last recognized modifier wins.

### Hidden Setup Lines (`# `)

Inside any Super-C fence, a line equal to `#` or starting with `# ` has the `# ` prefix stripped
before doc-test compilation (`code`) and is omitted from rendered documentation (`display_code`).
Use `# ` for boilerplate imports or setup so the rendered snippet stays short and runnable.
Non-Super-C fences keep `#` lines verbatim.

````superc
/// Append an element to the back of the vector.
///
/// ```superc
/// # import std::collections::Vector;
/// # fn main() {
/// let mut v = Vector::<i32>::new();
/// v.push(42);
/// assert(v.len() == 1);
/// # }
/// ```
pub fn push(self: &mut Self, value: T) { .. }
````

### Standalone Markdown Guides

`extract_markdown_fences` in `src/doc/extract.spc` parses fenced code blocks from standalone
Markdown files (`README.md`, guides) using the same `superc` / `spc` info strings, modifiers, and
`# ` hidden-line rules.

## Trailing Single-Line Docs

`extract_decl_doc` captures a trailing `///` or `//` comment on the declaration's own line for
struct fields, constants, and enum variants. Use a short phrase with no terminal period:

```superc
pub struct Span {
    pub start: u32, /// inclusive byte offset into source
    pub len: u32,   /// byte length of the span
}
```

- Use trailing `///` on `pub` fields, constants, and enum variants when a short phrase suffices.
- Use trailing `//` on private or internal fields and constants only when the meaning is
  non-obvious.
- Place `///` on lines above the item instead of trailing whenever the doc needs a full sentence
  or a lead-in section.

## Enforcement Rules and Commands

### Diagnostic Codes (`src/utils/diag_codes.spc`)

| Code | Name | Meaning |
|---|---|---|
| `E0589` | `doc_missing_pub` | Missing `///` doc comment on a `pub` item. |
| `E0590` | `doc_private_item` | `///` doc comment placed on a private item (use `//` or delete). |
| `E0591` | `doc_broken_link` | Intra-doc link target does not resolve. |
| `E0592` | `doc_missing_module_header` | Missing Tier 1 `//` module header at top of file. |

### CLI Commands

- `super-c lint --docs [<path>...]` — enforce module headers, `///` placement on `pub` vs private
  items, and intra-doc link resolution.
- `super-c doc --check [<path>...]` — validate doc extraction, structure, and intra-doc links
  without generating output files.
- `super-c doc --test [<path>...]` — compile and run fenced Super-C doc-tests in `.spc` doc
  comments and Markdown files.
- `super-c doc --strip [<path>...]` — inspect comment inventory or strip comments during
  documentation audits.

### `std` vs Compiler Policy

- **`std`:** every `pub` module, type, function, method, constant, and enum variant requires
  `///` with a clear summary and applicable `Panics:`/`Safety:`/`Ownership:`/`Errors:` lead-ins.
  Non-trivial public APIs include runnable ```` ```superc ```` doc-tests.
- **Compiler (`src`):** every `.spc` file starts with a Tier 1 `//` module header. `pub` items
  require `///`. `pub(package)` and `pub(module)` items stay silent unless they expose a
  non-obvious internal contract. Private items never use `///`.
