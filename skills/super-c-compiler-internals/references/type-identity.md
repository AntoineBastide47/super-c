# Type Identity: The Package Type Table

One `TypePool` per package (`Package.tt`, `src/ast/ast.spc`) interns every type, instance, and
const-expression form. Structurally equal types share one `TypeId` across all modules, making
cross-module identity an integer compare.

## Ids and Canonical Forms

| Range | Meaning |
|---|---|
| `0` | `TYPE_NONE` (no type recorded) |
| `1 .. 18` | Builtins in `BuiltinType` order (`TypePool::seed`) |
| `19` | `TYPE_ERROR` (propagates through composite types so one root error reports once) |
| final `< TYPE_MAX` | Published record in `Package.tt` (`TYPE_MAX = 0x1FFFFFF0`, bit 29 reserved) |
| `TYPE_PROV` set (bit 29) | Provisional record in module `Ast.pool` (`id & TYPE_PROV_MASK`) |

Key representations:
- **Canonical bytes (`Ast::ty_canon`)**: `Ty::eq` uses `memcmp` on the 16-byte record and
  `Ty::hash` hashes raw words; every interned `Ty` must pass through `ty_canon` (zeroed union
  with only the active arm populated).
- **Function signatures (`TYPE_FUNCTION` with `FN_SIG`)**: structural; `TyFn.sig` indexes an
  instance record holding results, parameters, and lifetime class slots (`TyInstance.lts`, or
  extended `LTS_EXT` slots). `dyn fn(..)` is `TYPE_DYN` with `decl == NODE_NONE` and the
  signature in `args[0]`.
- **Const values and forms**: `TYPE_CONST` carries `BuiltinType` + 64-bit bits; `TYPE_CONST_EXPR`
  carries a canonical `ConstLin` form with exact i128 coefficients, while `Ast::csteps` checks
  intermediate overflow steps per instantiation.
- **Symbolic arrays, vectors, masks**: `TYPE_ARRAY` with `ARR_SYM`, `TYPE_SIMD`, and `TYPE_MASK`
  store length as a child `TypeId` (`Ty::arr_like`); `Vec`/`Mask` canonicalize via `vec_of`.
- **Pattern types (`TQ_PAT`)**: keep base kind/payload so downstream stages read them as the
  base; `as_data.pat.slot` references a `TYPE_PATTERN` record (`PK_RANGE`/`PK_VARIANT`).
- **Associated types (`TYPE_ASSOC`)**: non-concrete projection resolved per instance via
  `Package::assoc_norm`.
- **Walker rule**: every type substitution, remap, publication, or TU-cache walker must map
  array element + symbolic length AND every `Ty::rec()` record (instances, `dyn`, fn
  signatures) plus pattern bounds (`TQ_PAT`).

## Publication (`Package::publish_types`)

`publish_checkpoint` (`src/driver/emit/core.spc`) runs at three points: the prelude gate in
typecheck, the start of `borrowck_all`, and the start of `cemit_package`. Each checkpoint:
1. Collects all provisional records across modules (children before parents), deduplicating
   equal records.
2. Classifies records as **signature-reachable** (class 0) vs **body-only** and sorts
   class-major, depth-major, then by structural `PubKey` (const forms sorted by `clin_less`).
   Final ids depend only on source, never on worker count or hash collisions.
3. Remaps all module tables (`Ast::publish_remap`), `Interp::remap_types`, and
   `Keep::remap_types`, then frees the module provisional pools.

`InstGraph` runs after the final checkpoint and interns directly into `Package.tt`.

## Hard Rules

- **Dense indexing:** index type-keyed arrays with `ty_dense(t)` (final on even slots,
  provisional on odd), never raw `TypeId` (provisional ids exceed `TYPE_PROV`).
- **Borrow passes outside driver:** call `publish_checkpoint` first (`tests/harness.spc`), and
  keep `Package` alive beside any returned `Ast`.
- **Foreign declaration types:** read a foreign declaration's recorded type only when
  `gitems::visible` holds and the id is final (`decl_type_in`); otherwise lower privately or
  read through the owner's `type_at` and `reintern`.
- **Late modules:** any module added after `bind_types` must bind its `Ast.gt` in `add_module`
  so it never interns module-local ids into a bound package.

## Validation

- `SC_TYPE_VALIDATE=1`: exits 1 if any provisional id survives a publication checkpoint.
- `SC_TYPE_COLLIDE=1`: forces all type hashes into one bucket to test hash-order independence.
- `SC_TYPE_TABLE=<path>`: dumps the final type table (`ci/gate.sh` compares 1-worker vs
  all-cores under `SC_TASK_DELAY`).
- `SC_TYPE_STATS=1`: prints interning, publication, and layout cache counters.
