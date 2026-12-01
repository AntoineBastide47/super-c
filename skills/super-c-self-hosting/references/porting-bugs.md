# Self-Hosting Porting Gotchas

Compiler-specific patterns that recurred while writing compiler passes in Super-C. For general
ownership and borrow rules, see `super-c-language` (`references/ownership.md`).

## Re-deriving Module AST Access

An owning (`Free`) field cannot be moved out through `&mut self`: taking a module's `Ast` out
of `Package` leaves an empty placeholder behind and breaks re-entrant lookups. Re-derive access
per use (`self.mod_ast(module_id)`) or borrow in place instead of moving `Ast` out of its slot.

## Enum-Shift Precedence

Casts on enum values combined with shift operators need explicit parentheses; precedence
differs from C.

## Accessors Returning Data Behind Raw Pointers

A method result whose lifetime elides to `&self` or `&mut self` keeps `*self` borrowed across
subsequent `&mut self` calls. Copy needed scalar fields before the next `&mut self` call, or
give an accessor returning data behind a raw-pointer field an explicit unbounded lifetime
(`fn p<'a>(self: &Self) &'a Package`) so its result does not hold `self`.

## Bare `char` as C String

A single `char` passed via `&sent` to a `strlen`-based API reads past the byte. Always pass a
NUL-terminated buffer.
