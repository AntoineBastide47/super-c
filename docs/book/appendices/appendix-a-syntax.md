# Appendix A: Keywords, Operators, and Grammar

A compact desk reference for Super-C's keywords, operators, and core syntax forms.

## Keywords

| Category | Keywords |
|---|---|
| **Declarations** | `fn`, `const`, `let`, `mut`, `static`, `struct`, `enum`, `union`, `interface`, `extend`, `type`, `import`, `as`, `pub`, `extern` |
| **Control Flow** | `if`, `else`, `switch`, `while`, `for`, `in`, `loop`, `do`, `break`, `continue`, `return`, `defer` |
| **Concurrency** | `launch`, `select`, `parallel`, `inline` |
| **Contracts & Proofs** | `requires`, `ensures`, `invariant`, `decreases`, `panics`, `spec`, `lemma`, `ghost`, `forall`, `exists`, `old`, `calc`, `static_assert` |
| **Low-Level** | `unsafe`, `asm`, `sizeof`, `alignof`, `null`, `void` |
| **Literals & Self** | `true`, `false`, `self`, `Self`, `dyn` |

## Operator Precedence (Highest to Lowest)

| Level | Operators | Notes |
|---|---|---|
| 1 | `()` `[]` `.` `::` `?` | Calls, indexing, field/method access, path, error propagation |
| 2 | `!` `~` `-` `*` `&` `&mut` `unsafe` | Unary prefix operators |
| 3 | `as` | Explicit numeric / pointer cast |
| 4 | `*` `/` `%` | Multiplicative (left-associative) |
| 5 | `+` `-` | Additive |
| 6 | `<<` `>>` | Bit shifts |
| 7 | `&` | Bitwise AND |
| 8 | `^` | Bitwise XOR |
| 9 | `\|` | Bitwise OR |
| 10 | `==` `!=` `<` `<=` `>` `>=` | Comparisons |
| 11 | `&&` | Short-circuit logical AND |
| 12 | `\|\|` | Short-circuit logical OR |
| 13 | `\|>` | Left-associative pipe (`a \|> f(b)` -> `f(a, b)`) |
| 14 | `..` `..=` | Exclusive and inclusive ranges |
| 15 | `==>` | Logical implication (ghost/contract code only, right-associative) |
| 16 | `=` `+=` `-=` `*=` `/=` `%=` `&=` `\|=` `^=` `<<=` `>>=` | Assignments |

## Core Syntax Forms at a Glance

```superc,ignore
// Function with explicit return type (no `->`), explicit `return expr;`
pub fn add(a: i64, b: i64) i64 {
    return a + b;
}

// Generic function with lifetime before type parameter and const generic
fn head<'a, T: Copy, const N: usize>(buf: &'a [T; N]) &'a T {
    return &buf[0];
}

// Multi-return function
fn divmod(a: i64, b: i64) (i64, i64) {
    return a / b, a % b;
}

// Struct + inherent methods + interface conformance
struct Boxed<T> { pub val: T }
extend<T> Boxed<T> { pub fn get(self: &Self) &T { return &self.val; } }
extend<T: Eq> Boxed<T> as Eq { ... }

// Value block (last expression omits `;`) vs statement block (ends with `;`)
let label = if ok { "yes" } else { "no" };

// Matchertext raw string (`str`) and delimiter-chain interpolation (`String`)
let raw: str = M"(quotes "and" \backslashes\ stay verbatim)";
let msg: String = M[]"({"user": "[name]", "count": [n]})";
```
