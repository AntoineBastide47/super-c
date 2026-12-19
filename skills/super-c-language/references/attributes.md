# Attributes

| Attribute | Effect |
|-----------|--------|
| `@inline` | Suggest inlining |
| `@always_inline` | Force inlining |
| `@noinline` | Prevent inlining |
| `@cold` | Mark rarely called: under `--emit-c` C `cold`, which implies `noinline`, and the C compiler lays out the branches that call it as unlikely. The native build marks each block that calls it unlikely (laid out after the warm code, as `unlikely` does), inlines it only when it is no bigger than its call, and puts its code in a cold section (ELF `.text.unlikely`, Mach-O `__text_cold`, COFF `.text$u`) |
| `@noreturn` | Mark non-returning |
| `@align(N)` | Set alignment of a struct or a union (a header type of an `extern "C"` block too), or of a `static mut` outside an `extern "C"` block (an error on any other item): a power of two from 1 to 4096 (a page: a larger one is misaligned on some hosts and could move a task's frame past its guard page); `N` is an integer literal or a constant expression of type `u32`. An emitted struct or union definition takes `__attribute__((aligned(N)))`; a static whose `N` is above its type's own alignment takes `_Alignas(N)` on its definition and every declaration (C rejects a weaker specifier) |
| `@packed` | Pack a struct or a union, a header type of an `extern "C"` block too (an error on any other item). A reference or autoref to a field whose alignment exceeds 1 is "cannot borrow a field of a '@packed' struct" (copy it into a local first), and such a field cannot need a `free` |
| `@ordered` | On a struct, keeps fields in their declared memory order; on a field, keeps it and every preceding field (each `@ordered`) in the first positions |
| `@associative_math` | Lets the optimizer reassociate float sums and products inside this function so they vectorize while the rest of the build keeps strict float rules |
| `@export("sym")` | Pin exact C symbol; a constant or `static mut` is defined also when no code names it |
| `@import("sym")` | Import exact C symbol; on an extern type, its C spelling; on a header type's field, its C member |
| `@link("lib")` | On an `extern "C"` block: link `-l<lib>` or the flag verbatim when starting with `-` (see `super-c-ffi`) |
| `@used` | Prevent dead-code elimination: the function, constant or `static mut` is emitted also when no code names it, with C `used`. Without it (or `@export`), a function a program with `main` never reaches, or whose every call is inlined, has no C definition |
| `@unused` | Suppress unused warnings |
| `@emit_macro` | Export generic as reusable C macro |
| `@fmt.skip` | Exempt from formatter |
| `@platform(P)` | Platform gate |
| `@arch(A)` | Instruction-set gate: `x86_64`, `aarch64`, `wasm32` (see Build Constants and Platform Gating) |
| `@when(C)` | Build-condition gate over `TEST`, `LOCKDEP`, `OVERFLOW_CHECKS` (see Build Constants and Platform Gating) |
| `@target_feature([cpu::Feature::X, ..])` | The function needs CPU features (a list, or a level such as `cpu::X86_64_V3`): safe to call where the build or the caller holds them, else inside `unsafe` after a run-time check (an error on wasm32); its vector code uses them (references/simd.md) |
| `@simd_impl(simd::Op::X, [cpu::Feature::Y, ..])` | `std` only: a backend entry of vector operation `X` (references/simd.md) |
| `@value(size, align)` | An opaque `extern "C"` type is a C register type of that layout (see `super-c-ffi`) |
| `@layout(size, align)` | An opaque `extern "C"` type is a C value of that exact layout, checked in C (see `super-c-ffi`) |
| `@thread_local` | A `static mut` (an extern one too) has one object per OS thread. Every access calls a non-inlined accessor, so a coroutine that moves to another thread reads that thread's object. A constant or a `static mut` initializer cannot read one ("a thread-local has one object per thread: ...") |
| `@owned` | On a raw pointer field (`*mut T`, `*const T`; an error elsewhere): the user promises that while a reference to the struct lives, the buffer the field points to is reached only through the field. Through a `&mut` the buffer is then apart from other memory, through a `&` read-only, so loops over such buffers need no run-time overlap check. Breaking the promise is undefined behavior. The proofs read the buffer as `std::spec::seq::block(field)` (contracts-and-specs.md, Struct Invariants and `@owned` Blocks). `std` marks its containers' buffers (`Vector.ptr`, `Box.ptr`) |
| `@counter("guard")` | On an integer field: a reference counter of the block that holds the struct, whose units the proofs count (`rc_share(p, k, 1)` for the field's index `k` among the struct's counters). `guard` names a spec function of the same file, `fn guard<struct's generics>(p: *mut S) bool`: what the live counter holds. The field changes only by a start, an increase or a decrease by one, or atomic operations given its address (heap-proofs.md, Counted Shares; error 564 otherwise). A string argument is required (error 563) |
| `@counter_lock` | On an `@counter` field: its all-ones value locks the counter, and counts as one (`Arc`'s weak count) |
| `@reads(p, bytes)` / `@writes(p, bytes)` / `@lane_access` | The memory an extern function reads or writes through pointer parameter `p` (see `super-c-ffi`) |
| `@test` / `@test_init` / `@test_free` | Test harness; `@test(should_panic, timeout = N)` takes either argument or both |
| `@bench(log_results = false)` | Marks a benchmark run by `super-c bench`; `log_results = false` suppresses the runner's printed line |
| `@reflect(key, key = value, ..)` | Attaches compile-time metadata to a type's or field's reflection descriptor (`key` alone defaults to `true`) |
| `@attribute(targets = [...], repeatable = bool)` | Marks a `Copy`, non-union, non-extern, PascalCase struct as a typed custom attribute schema (Typed Custom Attributes below) |
| `@caller_location` | On a trailing `Caller` parameter (`std/error.spc`): omitted calls receive the call site's `Caller { file, line, col }`; nested `@caller_location` callers forward their own parameter |
| `@blocking` | Run extern on blocking pool |
| `@tail_recurse` | Every call of the function to itself must become a jump (see Functions); a function with a body only |
| `@tail_call` | Every direct, mutual, or indirect returning tail call in the function must lower to a guaranteed sibling jump in every profile (see Functions); a function with a body only |
| `@opaque` | A `spec fn` with a body is an unknown function of its arguments in proofs, but in the proof of a lemma whose `requires` or `ensures` call it; it may not name blocks (`owns`) (contracts-and-specs.md) |
| `@trusted` | Marks an extern `ensures`, bodiless `spec fn`/`lemma` axiom, or intrinsic wrapper as assumed without proof (contracts-and-specs.md) |
| `@prove_exhaustive` | Prove the function by running it at compile time on every value of its parameters, in place of the symbolic proof (contracts-and-specs.md, Contracts); a function with a body only |
| `@refines(target)` | Bind a non-ghost function with a body to a canonical contracted `fn` or `spec fn` with a body of matching signature and generics so the prover checks it against the target's contract or `spec fn` result (contracts-and-specs.md, Contracts; error 582 on invalid target) |
| `@constant_time` | The build checks the function's generated code, also when nothing calls it: no branch, memory address or variable-time operation depends on a `Secret`, and a secret leaves it only inside a `Secret`; only such a function reads a secret (basics.md, Constant-Time Code); a function with a body, not a spec function or a lemma |
| `@no_const` | Struct, union or enum whose values never exist at compile time; a function that is never a `const fn` (an error on one; `lint --const` skips it) |
| `@intrinsic("<name>")` | `std` only: a function without a body whose call is the operation the name gives: a vector operation `simd.<name>` (references/simd.md), `float.to_int_unchecked` (references/operations.md), the branch hints `hint.likely` and `hint.unlikely` (Branch Hints below), `secret.declassify` (a value unchanged that the constant-time check counts as public), `frame.return_address` (the running function's return address, null on wasm; the leak tracker's allocation sites), `reflect.type_id` (canonical `u64` type identity hash backing `Reflect::type_id::<T>()`), or `mem.volatile_load` / `mem.volatile_store` (one access the C compiler keeps, orders and never merges: `std::mem::volatile` wraps them as `read_volatile`, `write_volatile` and `zeroize`) |
| `@unsafe(safe, const)` | Unverified claims on an extern function, any order, at least one: `safe` = callable without `unsafe`, `const` = its body models it at compile time (see `super-c-ffi`) |
| `@unsafe(link_section = "s")` | Place a function with a body or a `static mut` in object-file section `s`; a `static mut` in a section is defined also when no code names it (Unsafe Placement below) |
| `@unsafe(naked)` | The function's `asm` statements are its whole machine code: no prologue or epilogue (Unsafe Placement below) |

A constant-expression attribute argument (`@align(LINE * 2)`) is an ordinary expression: names
resolve at module scope (in the `extend` scope for a member; `@reads`/`@writes` also see the
function's parameters), the argument checks against the type the attribute declares and folds at
compile time like a `const` initializer. An attribute with several arguments checks each against
its own type and arity ("attribute '@reads' takes 2 arguments"). A misspelled name, a
type mismatch or an argument that does not fold is an error at the argument. The formatter prints
the argument as an expression, and the language server completes, hovers, renames and finds names
inside it. A lone integer literal keeps the literal form and emits the same C.

`@no_const` does not pass through fields: the type author tags each type. std tags its OS and
runtime handles (`Atomic`, `Arc`, locks, channels, threads, sockets, the scheduler); value
helpers (`Duration`, `IoError`) stay untagged.

A built-in attribute appears at most once on one declaration (item, method, field, variant,
extern item), whatever its arguments: a second `@align`, `@platform`, `@derive`, `@reflect`,
`@link`, or any other built-in is the parse error `duplicate attribute '@NAME'`. Put several
values in one occurrence (`@derive(Format, Hash)`, `@reflect(a, b = 1)`, `@platform(linux | macos)`).
A typed custom attribute repeats only when its `@attribute` schema sets `repeatable = true`.

### Typed Custom Attributes

Mark a `Copy`, non-union, non-extern, PascalCase struct with `@attribute` (optional
`targets = [Struct, Enum, Union, Field, Variant, Fn, Method, Extend, Interface, Const, Static]`
and `repeatable = true|false`; omitted `targets` allows all targets, omitted `repeatable` defaults
to `false`). Apply it as `@Attr`, `@Attr(field = expr, flag)`, `@mod::Attr(...)`, or
`@Attr::<T>(...)`:

- Bare identifiers inside `@Attr(...)` are shorthand for `flag = true`; omitted fields are
  zero-filled when zero is valid for their type.
- Arguments are typechecked and evaluated at compile time as constant expressions (`@no_const`
  attribute types are rejected).
- Items dropped by `@platform`, `@arch`, or `@when` also drop their custom attributes before
  reflection and discovery.
- Query attributes through `Reflect::has_attr` / `attr` / `attrs`, `Reflect::fn_has_attr` /
  `fn_attr` / `fn_attrs`, `AttrInfo` methods on `TypeInfo` / `FieldInfo` / `VariantInfo` /
  `MethodInfo`, `inline for` binders (`f.has_attr` / `attr` / `attrs`), or package-wide discovery
  (`Reflect::annotated` / `annotated_fns`; see `compile-time.md`).

### Branch Hints

`likely(c)` and `unlikely(c)` (prelude, `std/core.spc`) return `c`, also in a constant. The `if`
or loop condition that tests the call tells the C compiler of an `--emit-c` tree which way the
branch usually goes: `if (__builtin_expect(c, 1))` or `(c, 0)`. The native build marks the rare
side unlikely: its blocks go after the warm code, the branch stays a branch (no select), the warm
code gets the registers first, and a body whose calls are all on rare sides sets its frame up only
there (shrink-wrapping). The rare side is the other side of the test: the `else` of
`if likely(c)`, the code after `if likely(c) { return ...; }` or after a likely `continue`, the
`if` side of `if !likely(c)`; with no code of its own (`if likely(c) { ... }` with no `else`) it is
the path that skips the `if` side. A hint on a loop's only exit (`while likely(c)`) marks nothing:
the code after the loop runs once per run of the loop, however many times the loop turns. Wrap
the WHOLE condition: a hint on one operand of `||` or `&&` stays inside the lowered short circuit
and the final branch has none.

```superc
for x in xs {
    if unlikely(x < lo || x == lo && x.is_sign_negative()) {
        lo = x;
    }
}
```

Use a hint where the branch is predictable and its taken side is rare: an error or slow path, a
new minimum in a scan. There it also stops the compiler from turning the branch into selects,
which chain each iteration to the previous one. A wrong hint costs the mispredicted
side; leave unpredictable branches unhinted.

### Unsafe Placement

`@unsafe(...)` lists claims the compiler cannot check, in any order, each once, in one
attribute per declaration (`@unsafe(link_section = "__TEXT,__boot,regular,pure_instructions", naked)`).
A section is written only as `@unsafe(link_section = ...)`: it changes what the linker and the loader
assume about the symbol. The C definition carries `__attribute__((used, section("s")))`: `used`
keeps link-time optimization from inlining or dropping the symbol, and its section with it.

- `link_section = "s"`: on a function with a body or a `static mut`, neither in an extern block. The
  name holds letters, digits, `_`, `.` and `$`. On macOS and iOS (Mach-O) it is
  `segment,section[,type[,attributes[,stub size]]]`, segment and section 1 to 16 bytes each, `+`
  between attributes; on the other targets one name. On wasm32 only a `static mut` takes one (a data
  segment name): every function is in the code section.
- `naked`: on a function with a body outside an extern block; the C definition is
  `__attribute__((naked, noinline))`. The body holds only `asm("...");` statements without operands
  or clobbers (basic assembly, at least one), which need no `unsafe` block; the assembly reads the
  parameters where the C calling convention puts them and returns itself. Every parameter and the
  result is an integer, float, `bool`, `char` or raw pointer (one result at most, or `!`). Not generic,
  not in a generic extend, not a `const fn`, not `@inline` or `@always_inline`. A call needs no
  `unsafe`. wasm32 is an error. The native generators emit the templates alone (`Body.naked`); the
  `--emit-c` tree stops with `#error` unless its C compiler is Clang, or GCC 8 or later on x86-64
  (GCC has no naked functions on aarch64).
  The unused-parameter lint skips a naked function.

### Module-Level Assembly

`asm("...");` at module level is file-scope basic assembly: the template alone, a string or a
matchertext literal (`asm(M"(...)");`), in the module's unit ("a module-level 'asm' takes only its
template: no operands or clobbers"). Gate it with `@platform` and `@arch`. It defines symbols that
only an `extern "C"` declaration names, so a module that holds one is always emitted, also when no
Super-C item of it is used. Spell each symbol as the target's object format does (a leading `_`
on Apple targets). `.alt_entry name` declares a second entry into the code before it (one function of
the object, a branch between them allowed, on every format).
