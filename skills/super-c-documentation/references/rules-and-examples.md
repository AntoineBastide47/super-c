# Comment Tiers, Tables, and Formatting Rules

## Three Documentation Tiers

### Tier 1: Module Header (`//` before imports)

2–6 lines. Present tense. Information-first (first three words carry the payload). States what
the module consumes, produces, and 1–2 caller invariants.

```superc
// Byte-driven scanner: a NUL-padded source String in (see SOURCE_PAD), a Vector<Token>
// out. Tokens carry only (kind, start, len) spans indexing the source -- no text is
// copied. Every error is recovered from, so the scan always completes; keep_trivia
// additionally emits comment tokens for the formatter path (the parser never sees trivia).
import string as cstring;
```

### Tier 2: API Documentation (`///`, `pub` items only)

Caller's view: first sentence = contract ("what you get and what it costs"). Never start with
"This function/struct/method...". Use terse capitalized lead-ins instead of markdown sections:

```superc
/// Resolve a call expression's argument list against the callee's parameter types.
/// Panics: callee has no parameter list (assert).
/// Ownership: each argument is consumed; the caller must not reuse the AST nodes.
pub fn resolve_call_args(self: &mut Resolver, call: NodeId) { .. }
```

### Tier 3: Internal Notes (`//`, maintainers)

```superc
// The lexer relies on trailing NUL to terminate scan loops: every module source is
// padded by String::pad_nul so per-byte bounds checks are eliminated.
pub const SOURCE_PAD: usize = 8;
```

## Valid Comment Reasons

| Reason | Example |
|---|---|
| **Ownership transfer** | "Consumes the token vector; caller must not reuse." |
| **Safety precondition** | "Caller must hold the lock. Raw pointer must be non-null and aligned." |
| **Sentinel convention** | "Returns UINT32_MAX on miss." |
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
| **History / process notes** | "Added in Phase 3", "Fixed in PR #42", "New approach" |
| **Hedging filler** | "simply", "just", "basically", "helper for", "used to" |
| **Echoing diagnostics** | Repeating the error string next to `panic()` |
| **Commented-out code** | Belongs in git history |
| **Unowned TODOs** | TODO without decision or owner |
| **Plan / phase references** | "Phase 2 will handle this" |
| **Obvious mechanism** | "Increment the counter" next to `count += 1` |

## Body Comments

Five reasons that earn a body comment (healthy density: 0–3 per function):

1. **Load-bearing invariant** not obvious from surrounding lines.
2. **State-variable contract** at declaration (meaning, not type).
3. **Phase landmark** in a long function (topic sentence, not narration).
4. **Why-not:** rejected obvious alternative in one line.
5. **Recovery semantics** on an error path.

## Formatting and Style Rules

- **Full-line (`//`):** sentences, space after `//`, initial capital, terminal punctuation.
- **Trailing end-of-line (`//`):** short phrase, no terminal punctuation, declarations only
  (fields, constants).
- **Doc comments (`///`):** `pub` items only (never private items). Present tense,
  information-first, one line preferred, multi-line when contract has multiple dimensions.
- **Review check:** accurate, right tier, no banned filler, not replaceable by a rename.
