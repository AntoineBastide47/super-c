# C Types

## Opaque, `@layout`, and `@value` Types

- **Opaque (`extern "C" "h.h" { pub type DIR; }`):** lowers to `TYPE_OPAQUE` and renders as its
  bare C name (requires the declaring header). No layout: valid only behind a pointer/ref, as an
  `extend` target, or in an alias. Extern types never implement `Free` (wrap in a Super-C struct).
- **`@layout(size, align)`:** gives an opaque header type exact C layout (`size` nonzero multiple
  of power-of-two `align`, checked by `_Static_assert` against the required header). Usable by
  value, in fields/arrays/statics, and in `sizeof`. Native ABI passes scalar typedefs and scalar
  aggregates directly (bitfields/packed aggregates by value fail except on Windows x64).
- **`@value(size, align)`:** C vector register type (`v128_t`), `Copy`, checked against header.
  Valid only as local/param/result, never in fields, arrays, slices, variants, statics, pointers,
  captures, or generic args (store via `Simd<T, N>`).

## Header Types (`struct` / `union` / `enum` in `extern "C" "h.h"`)

Header defines the type; Super-C emits no definition and checks size, alignment, field offsets,
field kinds/sizes, and enumerator values against the header (`check_agg` in `src/driver/emit.spc`;
inspect real target layouts with `clang -Xclang -fdump-record-layouts`).

- **Spelling:** `struct X`/`union X`/`enum X` emit the C tag; add `@import("name")` for typedefs
  (`div_t`, `pthread_attr_t`) or renamed tags (`struct _stat`), and on fields matching Super-C
  keywords (`@import("select") pub select_: i32`) or C macros (`errno`).
- **Fields:** declare EVERY member in header order (including padding like `__pad0`), using C
  scalars, raw/fn pointers, header types, `@layout` types, or arrays (length 0 = flexible array
  member). Gate platform-specific layouts with `@platform`/`@arch`.
- **Usage:** `Copy`, known `sizeof`/`alignof` at compile time, supports `@packed`/`@align(N)`,
  designated literals, `unsafe Reflect::zeroed::<T>()`, arrays, generics; cannot implement `Free`.

## Field Order

Super-C reorders struct/tuple/enum-payload fields by alignment (`super-c-language`, `types.md`).
Types that keep declared field order:
1. Header types, unions, `@packed` structs, and `@ordered` structs.
2. Structs/enums reachable from `extern "C"` or `@export` signatures (by value, pointer, ref,
   slice, array, fn type, tuple, alias, or generic arg).
3. Structs/enums passed directly as pointer or variadic arguments to an `extern "C"` call
   (looking through casts/`unsafe`, not through untyped `*void` variables, Super-C wrappers, or
   generic `T` params: tag those `@ordered` or declare as header types).

Prelude types keep prelude layout. If CTFE already read a reordered layout before a call marks
the type ordered, the build fails and instructs tagging `@ordered`.

## Header Constants and `-fno-plt`

- `extern "C" "fcntl.h" { pub const O_CREAT: i32 = 0x200; }`: folds at compile time and checks
  against the header (`check_const`; integer/`bool` only, header required; `@import("NAME")`
  aliases C name). Without a value, reads the C macro/object (native builds evaluate macros via
  the compiler preprocessor; `static` header functions cannot be called).
- Headerless `extern static mut` emits `extern T name;` per using unit.
- On ELF, `-fno-plt` calls extern functions via GOT (x86-64 linker relaxes locally defined targets).

## C Integer Widths and `bool`

- `long` is 32-bit on Windows (LLP64) and wasm32, 64-bit elsewhere: bind as `stdlib::c_long` /
  `c_ulong`, never `i64`. Clamp Windows `int`-counted APIs (`read`/`write`/`getcwd`).
- Top-level `i128`/`u128` pass by value as C `__int128` / `unsigned __int128` in native builds
  and `--emit-c` (where `__SIZEOF_INT128__` exists), but keep 8-byte alignment in memory (so
  aggregates containing them pass as limb structs).
- C `bool` (`_Bool`) must be 0 or 1 (compiler tests only the low bit); bind C `int`-returning
  truth functions (`isalpha`) as `i32` and compare with `0`.

## Macro Objects, Wasm Libc, `@thread_local`, and Array Pointers

- **Macro objects:** bind per target (`ffi/errno.spc`, `ffi/stdio.spc`): `errno` (`__error`,
  `__errno_location`, `_errno`, or wasm `@thread_local`); `stdin`/`stdout`/`stderr` (`__stdinp`,
  `stdin`, `__acrt_iob_func`, wasm `sc_stdio_stream`); `CLOCK_REALTIME`/`MONOTONIC` (WASI clock
  ids on wasm). Wasm links `std::rt::libc`/`libm` (C99/POSIX subset over WASI).
- **`@thread_local` extern `static mut`:** binds C `_Thread_local` via non-inlined per-unit
  accessors (`sym__tls()`) so migrating coroutines read their current thread's slot.
- **Pointers to arrays:** `*const [S; 2]` for a Super-C aggregate `S` emits as wrapper struct
  pointer `const S__a2 *` (same ABI as `const S (*)[2]`, converted via `void *` at `extern "C"`
  calls); scalar arrays emit directly as `int32_t (*)[2]`.
