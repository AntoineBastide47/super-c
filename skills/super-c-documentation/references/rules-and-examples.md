# Comment Tiers, Triage Taxonomy, and Style Rules

Default is **silence**. Every comment must survive the **delete-test**: remove it and read the
surrounding code and signature; if a careful reader loses no contract, invariant, or rejected
alternative, leave it deleted. Facts already expressed by types, parameter names, `assert`
conditions, or git history do not belong in comments.

## Three Documentation Tiers

### Tier 1: Module Header (`//` before imports)

2–6 lines at the top of the file before the first blank line or `import`. Present tense.
Information-first (the first three words carry the payload). States what the module consumes,
produces, and 1–2 caller invariants. Use plain `//` only (never `///` or mixed `//`/`///`).

```superc
// Byte-driven scanner: a NUL-padded source String in (see SOURCE_PAD), a Vector<Token>
// out. Tokens carry only (kind, start, len) spans indexing the source -- no text is
// copied. Every error is recovered from, so the scan always completes; keep_trivia
// additionally emits comment tokens for the formatter path (the parser never sees trivia).
import string as cstring;
```

### Tier 2: API Documentation (`///`)

- **Scope:** Every `pub` item, every `pub` field of a `pub struct`/`pub union`, and every variant
  of a `pub enum` (enforced by `super-c lint --docs`). Never place `///` on private items or
  private fields (rejected by `DOC_PRIVATE_ITEM`). For `pub(package)` and `pub(module)` items,
  add `///` (or Tier 3 `//`) when the internal contract, ownership, layout, or cross-pass protocol
  is non-obvious.
- **Contract first:** the first paragraph states what the caller gets, gives up, or guarantees.
  Never start with "This function...", "This struct...", or "Helper that...".
- **Structured clauses:** use terse capitalized lead-ins (`Panics:`, `Safety:`, `Ownership:`,
  `Errors:`, `Complexity:`, `Examples:`, `Note:`) instead of Markdown headings; see
  [doc-format.md](doc-format.md).
- **Mandatory clauses:** every `pub unsafe fn` carries a `Safety:` clause listing all
  caller-upheld preconditions; every panicking public API carries a `Panics:` clause stating the
  exact trigger.

```superc
/// Resolve a call expression's argument list against the callee's parameter types.
/// Panics: callee has no parameter list.
/// Ownership: each argument is consumed; the caller must not reuse the AST nodes.
pub fn resolve_call_args(self: &mut Resolver, call: NodeId) { .. }
```

### Tier 3: Internal Notes (`//`, maintainers)

Place inside modules and function bodies for facts a maintainer cannot infer from the code:
non-obvious invariants, `unsafe` block safety proofs, why-nots, bootstrap/fixpoint constraints,
cross-pass protocols, and error recovery semantics.

```superc
// Lexer scan loops terminate on trailing NUL: every module source is padded by
// String::pad_nul so per-byte bounds checks are eliminated.
pub const SOURCE_PAD: usize = 8;
```

```superc
// Safety: caller guarantees `len <= cap` and `ptr` is non-null, aligned, and valid for `len` reads.
unsafe { ptr::copy_nonoverlapping(src, dst, len); }
```

## Four-Bucket Comment Triage Taxonomy

When auditing or rewriting existing comments in compiler or `std` files, classify every comment
into one of four buckets and apply its rule without exception:

| Bucket | How to recognize it | Action |
|---|---|---|
| **Tautology** | Repeats the item name, type signature, literal value, or immediate control flow. | Delete. |
| **Stale** | Contradicts current code, cites removed symbols, or narrates past edits. | Delete. |
| **Excuse** | Justifies a hack, workaround, missing check, or temporary bypass ("workaround for...", "hack because...", "for now..."). | Delete the comment **and** fix the underlying defect (or record a concrete defect if outside current scope). Never preserve excuse prose. |
| **Decision Record / Invariant** | Captures a load-bearing invariant, safety precondition, why-not, or cross-module architectural constraint. | Keep concise single-site invariants as Tier 3 `//`. Move multi-module rationale to `docs/adr/NNNN-slug.md` (see [docs/adr/README.md](../../../docs/adr/README.md)) and cite the ADR ID briefly only where a maintainer would otherwise break it. |

### Triage Examples

- **Tautology (delete):** `// Increment count` above `count += 1;`, or `/// Return the length.`
  above `pub fn len(self: &Self) usize` when nothing beyond the return value needs stating.
- **Stale (delete):** `// Returns -1 on failure` on a function that now returns `Option<u32>`.
- **Excuse (delete + fix defect):** `// Hack: skip drop here because borrowck rejects the move`
  -> delete the comment, trace and fix the borrowck root cause, and restore natural code.
- **Decision Record / Invariant (keep or promote to ADR):**
  - Local invariant -> keep as Tier 3 `//`:
    `// Sort imports before emission so gen-1 and gen-2 object bytes stay identical.`
  - Multi-module architecture (e.g., Core IR freeze contract shared by lower, borrowck, and emit)
    -> write `docs/adr/NNNN-slug.md` and keep only the one-line local invariant where enforced.

## Valid Comment Reasons

| Reason | Example |
|---|---|
| **Ownership transfer** | "Consumes the token vector; caller must not reuse." |
| **Safety precondition** | "Caller must hold the lock. Raw pointer must be non-null and aligned." |
| **Sentinel convention** | "Returns `UINT32_MAX` on miss." |
| **Panic / abort behavior** | "Panics if the index is out of bounds." |
| **Cross-pass protocol** | "The resolver fills this field; the typechecker reads it." |
| **Deliberate performance shape** | "Bucketed by length then first byte: a miss costs 1–2 comparisons." |
| **Invariant** | "The token vector is never empty after a successful scan." |
| **Why-not** | "Linear scan, not hash: N < 8 in all measured cases." |
| **Bootstrap / fixpoint constraint** | "This ordering preserves the gen-1 == gen-2 invariant." |
| **Recovery semantics** | "On error, the partial result is valid up to the last complete item." |

## What Must Never Appear

| Category | Delete |
|---|---|
| **Restating name / signature** | "Parses a token" on `fn parse_token()` |
| **Narrating control flow** | "Loop through each element and check..." |
| **History / process notes** | "Fixed in PR #42", "Rewritten for new backend", "Old approach" |
| **Hedging filler** | "simply", "just", "basically", "helper for", "used to" |
| **Echoing diagnostics** | Repeating the error message string next to `panic()` |
| **Commented-out code** | Belongs in git history |
| **Unowned TODOs** | `TODO` without a concrete defect or decision |
| **Plan / milestone references** | "Next milestone will handle this" |
| **Obvious mechanism** | "Increment the counter" next to `count += 1` |
| **Hack / workaround excuses** | "Workaround for bug in X", "Temporary hack" |

## Structs and Long Functions

- **Internal structs and enums:** Non-trivial internal state structs/enums/unions carry a concise
  1–3 line header (`//` if private, `///` or `//` if `pub(package)`) stating what they own or
  model, arena/lifetime/locking invariants, and terse `//` notes on non-obvious fields (bit-packed
  layouts, units, sentinel values, indexing domains).
- **Short functions:** Healthy density is **0–3 body comments**. Prefer renaming a variable,
  extracting a named predicate, or adding an `assert` over trivial body notes.
- **Long multi-phase functions (`>= 150` lines):** Add a 2–5 line pre-function contract comment
  (`///` if `pub`/`pub(package)`, `//` if private) covering algorithm, preconditions, mutated state,
  and ordering/termination invariants, plus concise phase/invariant landmark `//` comments at major
  algorithmic boundaries. Never narrate obvious line-by-line control flow.

Five reasons earn a body comment:

1. **Load-bearing invariant** not obvious from surrounding lines.
2. **State-variable contract** at declaration (meaning or units, not type).
3. **Landmark** in a long function (concise topic line, not line-by-line narration).
4. **Why-not:** rejected obvious alternative in one line.
5. **Recovery semantics** on an error path.

Every non-trivial `unsafe` block carries a concise `// Safety: ...` comment tying the operation
to the invariant that makes it sound.

## Formatting and Style Rules

- **Full-line (`//`):** complete sentences, one space after `//`, initial capital, terminal
  punctuation.
- **Trailing end-of-line (`//` or `///`):** short phrase, no terminal punctuation, declarations
  only (struct fields, constants, enum variants).
- **Doc comments (`///`):** `pub` items (and non-obvious `pub(package)`/`pub(module)` contracts).
  Present tense, information-first, one line preferred, multi-line with terse lead-ins when the
  contract has multiple dimensions.
- **Review check:** accurate, right tier, passes the delete-test, no excuse prose or banned
  filler, formatted with `super-c fmt`.
