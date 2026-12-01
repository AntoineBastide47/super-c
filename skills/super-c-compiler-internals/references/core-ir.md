# Core IR Reference

Source of truth: `src/ir/core.spc`. The Core IR is the typed, control-flow, **non-SSA**
executable form every body lowers to: one `CoreBody` per function, method, closure, or
constant initializer. Storage is dense append-only vectors of u32-indexed records with
**body-local pools**: no per-node heap allocation, no pointers into other stages. Types
are the owning module's TypeIds; syntax is referenced only through spans and the
optional origin NodeId kept for diagnostics.

## CoreBody

```superc
pub struct CoreBody {
    pub owner: DefId,          // the function/const decl this body lowers
    pub module: ModuleId,
    pub args: u32,
    pub returns: u32,
    pub is_generic: bool,      // may carry symbolic types
    pub has_reflect: bool,     // unexpanded reflection binder: instances must RE-LOWER
    pub has_lists: bool,       // a vector index list names a generic parameter: instances re-lower
    pub has_unchecked: bool,   // a float's `to_int_unchecked`: the prover proves its precondition
    pub has_zst_cond: bool,    // unfolded sizeof-vs-const branch: instances re-lower
    pub has_uninit_decl: bool, // some `let x: T;` had no value: init dataflow needed
    pub locals: Vector<LocalDecl>,
    pub blocks: Vector<BasicBlock>,
    pub statements: Vector<Statement>,
    pub places: Vector<Place>,
    pub projections: Vector<Projection>,
    pub operands: Vector<Operand>,
    pub rvalues: Vector<Rvalue>,
    pub constants: Vector<Constant>,
    pub oper_pool: Vector<OperandId>,  // argument/aggregate operand ranges
    pub dest_pool: Vector<PlaceId>,    // call destination ranges (multi-return)
    pub switch_pool: Vector<u64>,      // TM_SWITCH pairs: value<<32 | target
    pub targ_pool: Vector<TypeId>,     // generic-argument ranges
    pub user_moves: Vector<u64>,       // bit per operand: OP_MOVE is a USER consumption
    pub bytes: Vector<u8>,             // CK_BYTES contents
    pub simd_aux: Vector<u32>,         // RV_SIMD index lists: the length, then u8 lanes four to a word
    pub demands: Vector<Terminator>,   // inlined calls whose instance the emitter still demands
    pub contracts: Vector<ContractSite>, // one per contract clause the body checks
    pub ranges: Vector<RangeLoop>,     // the counted loops the prover knows the bounds of
    pub contract_blocks: u32,          // what the contract sites add: the inliner's size gate
    pub contract_stmts: u32,           // subtracts it
    pub contract_locals: u32,
    pub entry: BlockId,
}
```

`CoreBody::clear` re-seeds for a fresh body keeping every pool's capacity: one Lowerer
is reused across bodies.

### Contract sites

Each clause (`Ast.contracts`) lowers to a chain of its own blocks: `pred` jumps to `chain`, the
chain computes the condition, `check` ends in a `TM_ASSERT` of it whose span is the whole clause,
and `cont` continues. `ContractSite { pred, chain, check, cont, clause, kind, value }`: `clause`
indexes `Ast.contracts`, `kind` is `CT_REQUIRES`, `CT_ENSURES`, `CT_DECREASES`, `CT_INVARIANT`,
`CT_ASSERT` or `CT_GHOST`, and a `decreases` site asserts `true` and records its measure in `value`.
Ghost code in a normal body is a site too (`lower_ghost_site`): an `assert P by { B };` is
`CT_ASSERT` (B, then the check of P), a lemma call statement `CT_GHOST` (the call, then `true`,
`clause` = `u32::MAX`). A conversion into a pattern type that the checker records (a `CoerceUse` with
no method, `lower_pat_check`) is one `CT_PATTERN` site per bound of a range, or the variant's test
(`clause` = `u32::MAX`); `x op= y` into one checks the result before the store. `requires` and the
function's `decreases` follow the entry; `ensures` precede each return, after the defers and
before the storage deaths; a loop's clauses follow its header. `RangeLoop { head, ind, end_pl,
end_k }`: a range `for` with an immutable binding, or an indexed collection loop, whose induction
local `ind` runs from its start up to the end place or constant.

The prover (`src/prove/prove.spc`) reads the sites of the kept bodies. Then `skip_contracts`
(`skip_site` per site) empties each chain to `TM_UNREACHABLE` and makes `pred` jump to `cont`,
unless `-fcontract-checks` keeps them in a program module (`Package::contract_checks_run`; a ghost
site is skipped in every build, `is_ghost_site`; the evaluator jumps past a site it does not run,
`past_site`; a `CT_PATTERN` site runs under `-fcontract-checks` and `-fno-prove`,
`Package::pat_checks_run`). A site's blocks are those its chain reaches before `cont` (`site_mark`):
the drop elaboration appends some at the body's end, outside `[chain, cont)`; a skipped `requires` that compares a parameter with an integer
constant, of a function every call of which the build proves (not `@export`, not the program's `main`, not
`-fno-prove`: `driver::emit::req_ast`), notes the parameter's range (`CoreBody.entry_ranges`), which the LIR's entry
ranges take; `skip_tail_ensures` drops a proved `ensures` that follows a
self tail call. With the chains empty and the size counters subtracted, a body with contracts
emits the same code as without them. The lowering of an interface's method without a body
(`lower_fn`) gives the parameters and the sites only; the prover alone reads it, as it reads a
bodiless `@trusted` spec function's or lemma's. A spec function's and a lemma's bodies are kept for
the prover and never emitted (`reach_root`, `seed_emits`, the instance seeds skip them). A bounds
check the prover proves on every path of a kept body is its PROVEN twin before the inliner, the
instances and the emitters copy the body, with `item.module` = `CHECK_PROVER`, which BCE's
re-verification (`SC_CORE_IR`) accepts without its own proof.

Specifications add three forms. An `old(e)` is a `CT_OLD` site after the `requires` (`lower_olds`):
its chain computes `e` and `value` is a copy of the temporary it writes, which the clauses read; a
`-fcontract-checks` clause that reads it makes it `CT_OLD_RUN`, which runs, while `CT_OLD` is a ghost
site. A `ghost let` is a `CT_GHOST` site whose locals have `dkind` `LK_GHOST` and no storage
deaths; a `ghost x = e;` is a `CT_GHOST` site too. A `forall` or `exists` lowers to a loop over its
range (`lower_quantifier`) recorded as a `QuantSite { entry, body, check, exit, var, lo, hi, result,
flags }` in `CoreBody.quants` (`QF_EXISTS`, `QF_INCLUSIVE`): the prover reads it as one formula and
never walks the loop; `-fcontract-checks` runs it.

## Locals

`LocalDecl { ty, storage, is_mutable, dkind, span, decl, name_off, name_len, item }`
(32 bytes; the analyses copy it by value) with storage classes. `dkind` is an `LK_*`
declaration kind, and `name()` is the binding's
name text (an offset and length inside `span`): what the emitter reads of a user local after
the body syntax is released.

| Constant | Meaning |
|----------|---------|
| `LS_ARG` | Argument |
| `LS_RET` | Return slot |
| `LS_USER` | User variable (`decl` = its binding node) |
| `LS_TEMP` | Compiler temporary |
| `LS_STATIC_REF` | Reference to an item (global/static); `item` names it |

## Places and Projections

A `Place` is a base local plus a projection **range** into `projections`
(`{ base: LocalId, proj_start, proj_len, ty }`), applied left to right:

| Kind | Meaning |
|------|---------|
| `PJ_DEREF` | Dereference |
| `PJ_FIELD` | `data` = stable field index, `sub` = field decl NodeId (`data == PJ_UNION_FIELD` marks a union member; fields alias) |
| `PJ_INDEX_CONST` | `data` = constant index |
| `PJ_INDEX_OP` | `data` = OperandId of the dynamic index |
| `PJ_DOWNCAST` | `data` = variant index, `sub` = variant decl NodeId |

Pattern lowering dereferences a place (`PJ_DEREF` through every reference and pointer
layer) before a downcast or a value test, and types each sub-place from its member
declaration. A by-reference binding is `RV_REF` of the matched place.

A guard-free match lowers through the decision tree of the pattern compiler
(`src/pattern/pattern.spc`). An integer column reads each value and range from the checker's
record (`TypedFacts::pat_value`, in the matched type) and tests the pieces its bounds split the
type's domain into: every edge keeps each row that holds its piece, and a piece equal to a written
pattern keeps that pattern's spelling. A test node of a type of at most 32 bits whose pieces
give two or more cases is one `TM_SWITCH` on the value (`Lowerer::int_switch_plan`): each value
of a piece of at most `SW_PIECE_MAX` (256) values is a case while the switch holds at most
`SW_CASES_MAX` (1024); a wider piece keeps its comparison on the default edge, and with no
catch-all the widest piece is the default edge itself. Case values are the pool's 32 bits, so
the emitter spells them, never the pattern. A `str` column of at least `STR_DISPATCH_MIN` (4)
plain literals (no escape) tests the length per length, then among the literals of one length
switches on the byte where they take the most values (`RV_LEN`, `PJ_INDEX_CONST`), then compares
the one literal left (`Lowerer::str_dispatch`, `str_group`: Roslyn's length-based string switch).
A column whose literals may spell one value (a float, an escaped string, an integer with no record)
keeps the arm-order chain. A lowered integer
literal's `Constant.val` is its exact value in every spelling (`0x41`, `0b1`, `7u8`: lowering reads
it through `Constant::int_value`), so `CFlow` folds a constant switch by `val`, and
`inline::switch_on_const` forwards only a constant whose `val` is its value. A builtin limit that
literal-only arithmetic or a pattern reads in another integer type lowers to that type's literal
of its value (`Lowerer::retyped_int_const`): the constant's C object has its own type.

Each `Projection` carries the type **after** it applies.

## Operands and Constants

`Operand { kind, data, ty }`:

| Kind | Meaning |
|------|---------|
| `OP_COPY` | Read a place (`data` = PlaceId) |
| `OP_MOVE` | Read and consume (`user_moves` marks user-visible consumptions) |
| `OP_CONST` | `data` = ConstId |

`Constant` kinds: `CK_INT`, `CK_FLOAT` (raw span keeps the literal spelling), `CK_BOOL`,
`CK_STR`, `CK_UNIT`, `CK_ITEM` (resolved DefId + bound generic args in `targ_pool`; the range is packed into
`val`, read with `targ_start()`/`targ_len()`),
`CK_WIDE` (wide-literal record index), `CK_ERROR` (error recovery), `CK_FBITS` (a float's IEEE
bits in `val`, an `f32`'s in the low 32) and `CK_BYTES` (a `str`: `val` = start << 32 | length in
`bytes`). The last two come only from a folded `const fn` call.

A call of a `const fn` in a non-generic body whose arguments pass `maybe_const` lowers to its
value (`fold_call`): `Interp::eval_leaves` runs it and flattens the result into scalar leaves in
member order, and `fold_value` rebuilds them along the result type as constants, unit variants
and `RV_AGGREGATE`s (`foldable_ty`: integers, `bool`, `char`, floats, `str`, bare enums, and
non-union structs, tuple structs and arrays of them, at most `FOLD_LEAVES` = 256 leaves). A
failed evaluation records no error (`pause_folds`) and leaves the call. The fold runs only where
`record_folds` is set and never inside the evaluator's own lowering (`folding_self`).

## Rvalues

`Rvalue { a, b, target, item, kind, c }`: packed to 24 bytes; one record per expression:

| Kind | Meaning |
|------|---------|
| `RV_USE` | `a` = OperandId; `b` = 1 (shared) or 2 (mutable) for an array's slice view, which borrows the array |
| `RV_REF` | `&place`; `b` = 1 when mutable |
| `RV_ADDR` | Raw address of place; `b` = 1 when `*mut` |
| `RV_UNARY` / `RV_BINARY` | Operand(s) + token op (a comparison of structs or enums with `eq`/`cmp` lowers to that call and an `RV_BINARY` of its `i32` against 0, or the `bool`, negated for `!=`) (never `unsafe` or `move`: the lowering peels both, over a place and over a value); over vector types the operator applies its scalar rule to each lane (a `<<`/`>>` count may be a scalar of the lane type; the lowering gives every other operator a lane scalar right operand, `Mul<T>` and the rest, as `RV_REPEAT` then `CAST_SIMD_ARRAY`) |
| `RV_CAST` | `b` = CastKind: `CAST_NUMERIC` (every `as` cast and every coercion with no library method: numeric, pointer, reference), `CAST_COERCE_FROM` (library `from`; `item` = selected method), `CAST_SIMD_ARRAY` (`[T; N]` to `Simd<T, N>` or back, the same lanes: an array literal with an expected vector type, and `std`'s casts; the emitter spells a statement, a compound literal or a lane loop, never an expression), `CAST_MASK_BITS` (`Mask<N>` to `u64` or back, an integer conversion that truncates to the lane bits) or `CAST_UNCHECKED` (float to integer by truncation without saturation, made only by the `float.to_int_unchecked` intrinsic: `simd_intrinsic` gives `SI_CAST << 8 \| CAST_UNCHECKED`, whose low byte the lowering stores in `b`, as for `cast`'s `CAST_NUMERIC`; the emitter spells a plain C cast, the interpreter traps `IT_TRAP_UB_OVERFLOW` on NaN or a truncation outside the target) |
| `RV_AGGREGATE` | Operand range; `c` = `AGG_STRUCT`/`AGG_TUPLE`/`AGG_ARRAY`/`AGG_VARIANT` |
| `RV_REPEAT` | `[elem; count]`: `a` = element OperandId, `b` = count OperandId |
| `RV_LEN` / `RV_DISCRIMINANT` | Of a place |
| `RV_DYN` | Dynamic-interface construction |
| `RV_CLOSURE` | Capture operand range; `item` = closure body owner |
| `RV_INTRINSIC` | `c` = IntrinsicKind: `IN_SIZEOF`, `IN_ALIGNOF`, `IN_VA_START/ARG/END`, `IN_TYPE_INFO`, `IN_ZEROED`, `IN_REFLECT`, `IN_ASM` (the rvalue's `item.node` indexes the body's `asms` text record), `IN_SAFEPOINT` / `IN_SAFEPOINT_C` (loop preemption tick, plain or with the cancellation check), `IN_CHUNK` (a strip-mined counted loop's chunk end: operands `(i, end)`, result `lim` with `i < lim <= end`; BCE reads `lim <= end`), `IN_DANGLING`, `IN_BOUNDS_GROUP` / `IN_BOUNDS_GROUP_PROVEN` (index, length, width: BCE coalescing's check of a run of element accesses, and a vector load's or store's, see `RV_SIMD`), `IN_BOUNDS` (an element check; on a vector lane index `item.node` is `CHECK_LANES` and the length operand is the lane count, a constant when known: the trap names the index and the count, through `__sc_lane`, which the vector's definition header carries, and BCE never groups it), `IN_GROUP_FITS` (index, length, width: the bool `index <= len && width <= len - index` of a widened panic guard), `IN_TYPE_NAME` (`type_info::<T>().qualified_name` read alone, where std's `TypeInfo` has that field, `T` in `b`: a `str` constant the emitter and the interpreter spell with `typechecker::render`, so no descriptor is built), `IN_DYN_TID`/`IN_DYN_DATA` (dyn_cast), `IN_LIKELY` / `IN_UNLIKELY` (the success test of `?`, and the `likely` / `unlikely` calls through `@intrinsic("hint.likely")` / `("hint.unlikely")`, `SI_HINT`: returns its one bool operand; the emitter spells `__builtin_expect(x, 1)` or `(x, 0)` and folds it into its branch, because clang drops a hint read through a variable), `IN_RETURN_ADDRESS` (no operand: `@intrinsic("frame.return_address")`, also `SI_HINT`; `__builtin_extract_return_addr(__builtin_return_address(0))`, null on wasm; no compile-time value), `IN_VOLATILE_LOAD` / `IN_VOLATILE_STORE` (`@intrinsic("mem.volatile_load")` / `("mem.volatile_store")`, also `SI_HINT`: operands `(p)` and `(p, v)`; the emitter spells `(*(T const volatile *)(p))` and `*(T volatile *)(p) = v;`, never drops, folds or moves them; the store's effect is `EF_PTR` on `p` and its address escapes for `tailcall`; the evaluator runs them as a plain load and store) |
| `RV_SLICE` | Structural `base[lo..hi]` view of a fixed array (range-validated by `IN_RANGE_BOUNDS`) or a raw pointer, kept structural so end-openness survives; a view or container slices through its `index_range` |
| `RV_SIMD` | A named vector operation: `a`, `b` = operand range in `oper_pool`, `c` = the `SIMD_*` code, `target` = result type; `item.node` = the start of its index list in `simd_aux` (`SIMD_SWIZZLE`, `SIMD_SHUFFLE`), else `IR_NONE` |

`RV_SIMD` codes are indexes of `SIMD_OPS` (`core.spc`, append-only), one row per code: the
intrinsic name (`@intrinsic("simd.<name>")`), the operand count, the type rule (`SR_*`: the vector
operands and result alike, a mask result, `choose`, other lanes, a bitcast, halves, `concat`,
`iota`, a load, a store), the lane class (`SE_*`), the memory effect through operand 0 (`SM_NONE`,
`SM_READ`, `SM_WRITE`). One code covers every lane kind, as `RV_BINARY` does:
`SIMD_MIN`/`SIMD_MAX` are IEEE minimumNumber/maximumNumber on float lanes, `SIMD_ABS` clears a
float lane's sign bit. Lane-wise `as` (`cast`, `widen`, `narrow_wrapping`) is `RV_CAST`
`CAST_NUMERIC` over vectors; `checked_*` and `cast_checked` are std compositions of the wrapping
operation (or the cast) and `SIMD_OVF_*` (or `SIMD_CAST_CHANGED`, whose operands are the source and
the cast result). `SIMD_LOAD`/`SIMD_STORE` take the slice, then a start that is the result of an
`IN_BOUNDS_GROUP(start, len, N)` with `item.node` = `CHECK_VEC` (the verifier requires that kind;
`N` is the lane count, the const-generic parameter in a generic body): the second producer of group
checks, whose trap names the lanes, the start and the length (`__sc_bounds_vec`, whose helpers the
emitter requests with the check, `Mangler::lane_check_use`, since a target without vector registers
copies the lanes without spelling a vector type) and which BCE
proves like an element check of the last lane (`IN_BOUNDS_GROUP_PROVEN`) when `N` is a constant. A
proven or kept check records the fact of its last lane (of each lane up to 8), and a slice built by
a struct literal (`Slice { ptr, len: n }`) matches the facts of `n` (`ir::facts::Facts::view_len`). `SIMD_LOAD_RAW`/`SIMD_STORE_RAW` take a raw pointer; the aligned std
forms are the unaligned ones after a `static_assert`, so no record carries an alignment. The
effect query (`ir::facts::stmt_effect`) gives a store `EF_PTR` through operand 0; a load writes
only its result. The interpreter runs the lane loop over the scalar rules; the emitter calls the
backend entries `simd_plan` selects ([simd-backends.md](simd-backends.md)), else writes a lane
loop with a constant trip count, or `memcpy`/`memmove` for the byte-moving codes. A trapping
operation writes a scratch result and ORs each lane's failure predicate into a flag (a form C
compilers vectorize, so no `__builtin_*_overflow` below 64-bit products); only a set flag runs a
second loop that collects the failure bit per lane and traps once at the lowest (`__sc_panic_lane`,
`lane <i>: <message>`, `ir::lane_trap_msg`), from the unchanged operands. The vector type's
definition header carries the lane runtime, so a program without vectors emits none of it. A call of an `@intrinsic`
function lowers to its operation (`Lowerer::lower_intrinsic`); its declaration's empty body lowers
to the same operation over the arguments, for a bound call or a function value. An argument of a
reference parameter (an operator's `&Self`) is read through; a reference passed to a pointer
parameter stays the address.

The rearranging, reducing and masked memory codes (rules `SR_INDEX` and up):

| Codes | Operands | Result |
|-------|----------|--------|
| `SIMD_SWIZZLE`, `SIMD_SHUFFLE` | `(v)`, `(a, b)` and the index list | `M` lanes of the element |
| `SIMD_SWIZZLE_ZERO`, `SIMD_SWIZZLE_OOB` | `(v, idx)`, `idx` `M` unsigned lanes | `M` lanes, or `Mask<M>` of the indexes past `N` |
| `SIMD_COMPRESS`, `SIMD_EXPAND` | `(m, v, fill)` | the vector |
| `SIMD_REDUCE_*`, `SIMD_ARG_*` | `(v)` | the element; `bool` for `SIMD_REDUCE_ADD_OVF`/`_MUL_OVF` (the exact result does not fit); `usize` for the `ARG` codes (`N` when every lane is NaN) |
| `SIMD_DOT` | `(a, b)` | a scalar of the lanes' kind at least as wide |
| `SIMD_LOAD_OR`, `SIMD_LOAD_MASKED`, `SIMD_GATHER`, `SIMD_GATHER_UNCHECKED` | `(slice, start or idx, [m,] fallback)` | the vector |
| `SIMD_STORE_MASKED`, `SIMD_SCATTER`, `SIMD_COMPRESS_STORE` | `(slice, start or idx, m, v)` | unit; `usize` count for `COMPRESS_STORE` |
| `SIMD_GATHER_PTR`, `SIMD_SCATTER_PTR` | `([*const T; N] or [*mut T; N], m, fallback or v)` | the vector, unit |
| `SIMD_LOAD_MASKED_PTR`, `SIMD_STORE_MASKED_PTR` | `(pointer, m, fallback or v)` | the vector, unit |

An index list is `simd_aux[start]` = its length `M`, then its lanes four `u8` to a word, low byte
first (`ir::aux_lane`); the lowering evaluates the list (`Interp::eval_lanes`) under the instance
env, holding the engine lock, and keeps each list per substitution. A shared generic lowering
whose list or lane count names a parameter keeps no list (`item.node` = `IR_NONE`) and sets
`CoreBody.has_lists`: every instance re-lowers where both are known, as for `has_reflect`, and the
inliner re-lowers such a callee under each call shape's bindings (`InlineCtx::relowered`, when the
kept body drops nothing). An instance's list that does not evaluate or names a lane past the
operands is `Lowerer::user_err` with `user_msg`: the lowering goes on (the lanes read lane 0), the
emitter reports it with the bindings (`cemit_inst_error`), and the evaluator traps with it. The inliner appends the callee's
`simd_aux` and shifts `item.node`; the printer prints the list after the operands. The verifier
checks the list against the result's lanes and the operands' lanes, the mask widths, unsigned
index lanes (`u32`/`u64` for a gather or scatter), and the pointer array's length.

The memory column: `SM_READ_LANES` (the masked loads and gathers) and `SM_WRITE_LANES` (the masked
stores, scatters and `compress_store`) touch one element per active lane at a lane-dependent
address; `ir::simd_writes` covers `SM_WRITE` and `SM_WRITE_LANES`, and the effect query gives every
writing code `EF_PTR` through operand 0. Their range checks are part of the operation (they depend
on the mask), not `IN_*` intrinsics: the interpreter and the emitter check every active lane first
and trap once at the lowest (`__sc_mem_oob`, or `__sc_bounds_vec` for `compress_store`), then access
each active lane's element alone, in lane order. Reductions fold in the order their definition
fixes; `SIMD_REDUCE_*_OVF` tests the exact result (a 128-bit sum; a product with no zero lane only
grows past 64 bits).
## Statements

`Statement { kind, place, rvalue, a, span }`:

| Kind | Meaning |
|------|---------|
| `ST_ASSIGN` | place = rvalue |
| `ST_STORAGE_LIVE` / `ST_STORAGE_DEAD` | `a` = LocalId; the DEAD markers at scope exits are the lexical drop points drop elaboration classifies |

## Terminators and Blocks

`BasicBlock { stmt_start, stmt_len, term, sealed }`: a statement range plus exactly one
terminator; the verifier rejects unsealed blocks. `Terminator` is 68 bytes and `BasicBlock` 80
(`static_assert`s in `core.spc`):

| Kind | Meaning |
|------|---------|
| `TM_GOTO` | `t0` = successor |
| `TM_SWITCH` | `a` = discriminant OperandId; (value, target) pairs in `switch_pool`; `t0` = otherwise |
| `TM_CALL` | `callee` DefId (node `NODE_NONE` for fn-value calls); args in `oper_pool`, destinations in `dest_pool` (multi-return), bound generic args in `targ_pool` (for a method of a keyed extend, `ext_keyed`, a generic extend or one with parameters only its interface's arguments name, every argument of the extend in declaration order, then the method's own; an operator call carries them too); `iface` = `dyn I<args>` for a call of a generic interface's method through a bound, an operator through a bound, or an inherited default of a generic interface on a concrete receiver (the conformance each instance and the evaluator dispatch to), else `TYPE_NONE`; `recv` = the type parameter an interface's associated function is called through (`T::count()`: the implementor, whatever the result or first argument), the type an interface member path names (`P::twice()`), or the qualifying instance of `Type::<Args>::f(..)` when `f` is an associated function of a generic extend (with or without its own turbofish) or has parameters of its own (the call's bound args are then `f`'s), else `TYPE_NONE`; `t0` = normal continuation |
| `TM_RETURN` | Return |
| `TM_DROP` | Drop a place; `t0` = successor (inserted by drop elaboration) |
| `TM_ASSERT` | `a` = condition OperandId; `t0` = success; args: the message, or for `assert_eq`/`assert_ne` the two values (operands of their own, not the comparison's: the emitter counts reads per operand) and their two spellings; `sw_len` = the flavor |
| `TM_UNREACHABLE` | Unreachable |

`Terminator.intr` (in the tail padding) tags a `TM_CALL` of a verified intrinsic: the lowering
(`Lowerer::call_intr`) sets it when the callee is an extern function `ir::ci_of_name` names, the
argument count is `ir::ci_arity` of the kind, and the first argument is a pointer (`CI_FENCE` has
no pointer). The kinds are append-only: `CI_NONE`, `CI_MEMCPY`, `CI_MEMMOVE`, `CI_MEMSET`,
`CI_ATOMIC_LOAD`, `CI_ATOMIC_STORE`, `CI_ATOMIC_RMW` (swap, add, sub, and, or, xor),
`CI_ATOMIC_CAS`, `CI_FENCE`. The call stays an ordinary call for the borrow replay, the inliner and
the C renderer. CTFE dispatches `memcpy`, `memmove` (overlap-safe) and `memset` on the tag (a call
through a function value names the routine); atomics are not evaluable. The verifier rejects a
tag on an unresolved call, with another arity, of an unknown kind, or on another terminator. The
printer writes ` intrinsic <kind>` after the call's arguments.

## Self Tail Calls (`src/ir/tailcall.spc`)

`convert` runs on an elaborated function body (not a closure, a constant or an interface
default). A `TM_CALL` of the body's own owner converts when all of these hold, else it is a
`TailMiss` with its `TR_*` reason:

- The path from the call to `TM_RETURN` holds only whole-local moves of the result into the
  return slot (for a tuple result also the tuple rebuilt from the result's members in order,
  `tailcall::rebuilds`; with several slots, whole copies of the destination temporary and member
  reads that move member `k` into slot `k`), storage markers and constant stores into frame locals (drop flags): no
  `TM_DROP` (`TR_DROP`), no other statement or call (`TR_AFTER`, `TR_CANCEL` for the
  cancellation probe), no other use of the result (`TR_NOT_TAIL`).
- No interface dispatch, no named receiver type, and every generic argument is the function's
  own parameter (the extend's first for a keyed extend); an associated function of a generic
  extend never converts (`TR_INSTANCE`).
- Each argument has its parameter's type, or a function item for a function-pointer
  parameter, a safe numeric widening (`RV_CAST`), an implicit borrow (`RV_REF`) or an
  implicit dereference of its place, as `CEmit::emit_call_arg` spells the call
  (`TR_ADJUST` otherwise).
- No new parameter value may hold a borrow of frame storage (`TR_BORROW`): a flow-insensitive
  taint over the body marks the locals that may hold one (borrows of places outside a
  dereference, a fixed array's views, implicit borrows at calls, results of calls given one,
  everything borrowed once a call is given two or a borrow is stored through a reference). A
  frame borrow made a raw pointer or an integer, stored into a static or given to inline
  assembly refuses every call of the body (`TR_ADDRESS`). A call with a never-typed argument
  never runs and is skipped.

The rewrite adds an empty entry block that jumps to the old entry (the loop head), stores each
argument into its parameter in order (an argument that reads a parameter an earlier store
overwrote, a part of its own parameter, or memory through a frame borrow is first copied into a
temporary), copies the path's storage deaths of non-argument locals, and jumps to the head. A
stored parameter becomes `is_mutable`, so a `&mut` parameter loses `restrict` (every fixed-array
parameter gets an entry copy, stored or not). Path blocks left unreachable are emptied
(`TM_UNREACHABLE`) and the operands of their moves become a unit constant, so no read of the
dead result temp keeps it declared; the statement pool is rebuilt in block order.

A body with contract sites does not convert in the borrow pass: emission (`apply_drops_i`) skips
its chains first (`skip_contracts`), then converts. `@tail_recurse` checks a copy with the chains
skipped. Under `-fcontract-checks` a kept `ensures` after the call makes it `TR_AFTER`, unless the
build proved the clause (`skip_tail_ensures`).

## Effects and Facts (`src/ir/facts.spc`)

The fact service over one final elaborated body; bounds-check elimination (`ir/bce.spc`) is its
first client and keeps only its proof rules (affine index facts, length identities, coalescing,
panic-guard folding and widening).

- **Panic guards.** A branch whose one edge only panics (`doomed_panic`: a `@noreturn` call or an
  unreachable trap after copies and qualified type names) is a guard: BCE folds it when the facts prove
  its condition, the same way for std's inlined `index` methods and for code a program writes. A
  length is identified as the value of a prelude view's `len` field, or of any integer field read
  (`oper_len_lp`), so a program's own container proves its guards as std's do. A guard reads its
  length in place (`s.len`): the comparison's recorded length place (`CmpBind.a_lp`/`b_lp`) is the
  proof's length identity while the guard is proved (`Bce.glp`, read by `len_matches` and
  `lop_place`). The proofs are the element check's (`prove_elem`: facts, aligned strides, solved
  intervals; an unsigned value of `w` bits cast up stays below a constant length of at least `2^w`,
  `narrow_below`, so a byte indexes a 256-element array unguarded) and `fold_proved`'s (a value is at
  most itself; zero is at most any unsigned value). The
  interval solver runs for a body with a guard too (`want_ints`): it tracks the operands of a
  comparison with a field read in place (`field_read`) beside the checks' operands, and a guard
  against a constant of 2 or more (an inlined `Array::index`) seeds it (`Facts::gmark`). A switch on a
  constant takes one edge (`ir::const_switch_edge`, shared with `CFlow`), so facts flow only there.
  Only a branch with a panic on one side is proved (`doomed_panic`, found once per body for the
  targets of two-way branches); an equality guard folds where one side is below the other
  (`eq_always`).
- **Fact flow.** A block with one forward predecessor takes its predecessor's facts; a join takes the
  facts its immediate dominator holds on exit (`out_start`; every local written on the way has a
  fresh version there, so each still holds), with no meet. A branch adds its condition on each edge
  (`cond_facts`): an order and its negation, `a == b` as two `<=` facts, a disequality as a strict
  bound (`0 < x` for an unsigned `x != 0`, `a < b` where `a <= b` holds), `!c` as `c` with the other
  value; an assertion gives its condition on success, and a short-circuit join (`and_join`) the right
  side's on its `&&` true edge or `||` false edge. A side read in place, with no local, makes a fact
  over the place (`Fact.ip`, `pvals`) that a later read of it at the same generations takes on
  (`place_read`). A length side may be a constant (`lconst`). At a join of a branch on `a < b`, a
  local each side copies, `a` on the true side and `b` on the false one, is their minimum
  (`phi_facts`: `l <= a`, `l <= b`; swapped, their maximum), by the copies' source keys the walk
  recorded (`cp1`, `cp2`).
- **Values.** Besides copies and usize affine steps, a key resolves a constant assignment
  (`constof`), an in-place usize step `x = x + c` to the version before plus `c` (such a key may
  name an older version), an unsigned cast into an unsigned type at least as wide as its source
  (`widen_cast`), an integer field read of a place an earlier read took at the same generations
  (`reads`, following the value through copies and moves), and a numeric cast of a value an earlier
  cast to the same type took (`casts`; where that local died, its facts carry over,
  `rename_facts`).
- **Bounded values and proofs.** Over unsigned values, `a % n < n`, `a / c <= a` and `a >> c <= a`
  (strict for `a >= 1`), `a & m <= a, m`. A fact proves a check over the same two values at other
  offsets where no sum wraps (`offset_lt`, `nowrap`: a lower bound of at least `-off` for a negative
  offset, a strict upper fact for `+1`; `lower_of` takes constant lower bounds, by value or place,
  `0 < x` for a strict bound by an unsigned value, and the solved interval), so `xs[len - 1]` after
  `len > 0` and `xs[i - 1]` after `1 <= i` prove in every profile. Constants bridge an index bound and
  a length bound (`const_lt`: `i < 10`, `20 < len`), and `c <= len` proves a constant index below `c`. The solved intervals prove `x < y` (`int_le`) over
  unsigned values and over signed ones whose interval is not negative (an `i32` counter from 0 indexes as
  its unsigned value).
- **Wrapping sums.** Where overflow traps (opt-level 0 and 1), every `+` and `-` the body computed
  stayed in range, so its sum is exact (`sum_ok`). Where it wraps, a sum is exact only when a bound
  keeps it in range: the length of a prelude view of elements of a nonzero size is at most
  `isize::MAX` (`sized_view`), so `i + d < len` cannot wrap; a view of zero-sized elements may be
  `usize::MAX` long and proves nothing. A fact `x <= a - y` with an exact difference (`diffof`) bounds
  `x + y` by `a` (`window_fact`). A midpoint `lo + (x - lo) / c` or `(lo + x) >> c` of a loop's `x`
  stays at most `x` where `lo <= x` holds (`mid_shape`, `mid_try`: a binary search's `hi`).
- **Loop counters** (`iv_scan`, `iv_facts`). At a loop header, before its writes are bumped, an
  unsigned local whose one write in the loop is `l = l + 1` (or `l - 1`, directly or through a
  temporary) outside every nested loop, with an exit test outside them that compares it with a
  constant, a local the loop leaves, or a place it reads each iteration and leaves, keeps at the
  header: `entry <= l` and, where the entry value meets it, `l <= y` (a test after the step: `l < y`)
  for a step up; `l <= entry` for a step down. The test's staying edge, of one predecessor, keeps the
  counter below the bound (`stay_rel`); before the step it dominates the step and the step every back
  edge, after it the step dominates the test and the staying edge every back edge. A local every
  write in the loop bounds by one value the loop leaves (`x % n`, `x & m`) keeps `l < n` (`l <= m`)
  where its entry value does (a ring index). No candidate is assumed: each fact follows from the
  loop's shape and the entry facts in the one walk.
- **Guard widening** (`try_widen`). An unproven guard `index < len` whose survivor leads, through
  single-predecessor blocks of statements that write no memory and cannot panic (`widen_step`, the
  arithmetic `try_coalesce` crosses too), to guards `root + k < len` over the same root, the same length
  (one value, or one place read again: `same_read` writes a read through a bound reference from its
  referent) and the same panic (`same_panic`: one callee, equal constants, one literal text) becomes
  `IN_GROUP_FITS(index, len, width)`, a bool the emitter spells `__sc_fits`: the guard keeps its panic,
  its true edge proves every member offset, and the members fold. A member that would fail panics with
  the same panic, before the pure statements between. The guard's comparison must have one reader, counted once
  per body (`local_reads`: the run adds no operand that reads a local). A member past `root + 1` joins only
  where the members index elements of a nonzero size (`reach_ok`, `elem_step`): otherwise `root + d`
  could wrap. Where overflow traps, a member's `+` or `-` joins only when it cannot panic before the
  first check (`quiet_step`), so the overflow panic keeps its order. A vector access of `w` lanes
  proves its last lane only where `last < len` holds without a wrap (`lane_fact`).

- **Memory effects.** `stmt_effect` and `term_effect` are pure functions of the body:
  `EF_WRITE` (a place, through a deref or not), `EF_PTR` (a write through a pointer operand: a
  memory intrinsic, an atomic store, read-modify-write or compare-exchange), `EF_SYNC` (an atomic
  load or fence with a non-relaxed order: other threads' writes become visible), `EF_CALL` (an
  unknown call, with the locals it receives by mutable reference), `EF_DROP` (a drop whose type
  has glue), `EF_ASM` (inline assembly: an unknown heap write plus its output places), `EF_NONE`
  (a relaxed atomic load or fence, the prelude `len(&self)`, a drop without glue).
- **Versions and generations.** A value fact keys on (local, version); a length identity on
  (place, heap generation, base generation, path generation, buffer generation). A write of a
  whole local (`x = y`) kills its root, so a length identity of `x` dies with it. A write into one
  subtree of a base logs a path kill; a place survives the logged kills that do not overlap it
  (different fields, different constant indexes). A write into a prelude view's element buffer
  (`ptr` field then index or deref) bumps only the buffer generation, which only places heap
  memory may hold compare. An unknown write cannot reach the deref-free storage of a local whose
  address never escaped (`reachable`). Versions and generations come from one clock that runs
  across bodies; each body and each `kill_all` raises a floor every older value reads as, so no
  per-local table is cleared. Entering a block gives a fresh version to every local written since
  its immediate dominator was left (a log of writes; the dominators come from the forward
  predecessors in the same pass as the predecessor lists); entering a loop header does the same
  for everything the loop's blocks can write (a summary per block, made once per body from single
  definitions and the same transparency rules), so one version names one value on every path.
- **Escapes.** The escape set (raw addresses, mutable borrows stored or used past derefs, copies
  and calls, references cast to raw pointers, a closure's captures) comes from one scan of the body
  before the walk; a call or drop through a raw pointer is never transparent (`raw_target`). It is
  resolved through single definitions; an unresolved one disables call transparency for the body.
  A raw pointer cast from another, or `p + k` and `p - k`, is a copy of it for the escape walk
  (`ptr_derive`). A `&mut` or a raw pointer stored in an aggregate or handed to a call that returns
  more than scalars escapes its target (`escape_target`). A call that returns no reference escapes
  the storage of a `&mut` argument, and the target of a raw pointer argument, unless the callee's
  capture summary keeps that parameter in the call (`callee_keeps`; a call with other results also
  needs `callee_returns_none`). The summary (`ir/capture.spc`, `CaptureStore`, built once per
  emission from the borrow checker's kept lowerings into `Package.cap_store`) marks a parameter that
  a body stores outside its locals and result, turns into an integer, captures in a closure, or
  hands to a call that may keep it; a call of an interface member reaches every kept body of its
  name. Without a summary every such argument escapes.
  BCE walks each body once, in reverse postorder up to the last block with a check or a
  fold candidate: no fact flows backward, so the blocks after it change no result.
- **Integer facts.** Per tracked integer local: an interval in exact sign-magnitude arithmetic
  at the target width (a possible wrap gives the type's range), a stride and phase (the value is
  `phase + k * stride`), known-zero and known-one bits. Transfer functions cover `+ - * / %`,
  masks, shifts by a constant, numeric casts, lengths of fixed arrays, the checks and `IN_CHUNK`;
  a comparison refines both operands on each branch edge. One worklist in reverse postorder solves
  block-entry states (sparse, sorted lists of tracked locals) with a dense scratch per visit, joins
  keep the hull, a loop header widens a bound that grows after two back-edge changes, and one
  narrowing pass follows the fixed point. The facts solve on demand: only in a body with a fixed
  array checked, a length compared with a constant of 2 or more, or a remainder by a constant
  (`want_ints`), at the first check the earlier rules leave unproven whose length is such a length
  (or an alignment is bound); the walk then replays the current block. The tracked locals are the
  checks' operands, what their definitions read, and the sides of comparisons with a tracked side.
- **Limits.** Every table is bounded (64 exposed scalars, 16 escaped roots, 256 path kills, 64
  facts per block-entry state, a pool of 65536 entries, 8 visits per block plus 64, the loop-scan
  work); past a bound the fact becomes unknown, `ilimited` is set and BCE records
  `BR_RESOURCE_LIMIT`. A body with no check, or none that needs them, allocates no solver state.

## The Borrowck Replay Tape (`TP_*`)

Recorded by the Lowerer at the walk's AST sites (synthetic/desugared lowering never
records); consumed by `bc_replay`. Entry encoding: `kind << 56 | aux << 32 | node`.

Events: `TP_SCOPE_PUSH/POP`, `TP_NLL` (non-lexical borrow end point), `TP_MARK_PUSH/POP`,
`TP_LET`, `TP_LET_TUPLE`, `TP_ASSIGN_PRE/POST`, `TP_RET_VAL`, `TP_RET_POST`,
`TP_CALL_MARK`, `TP_CALL`, `TP_REF`, `TP_CAST_ERASE`, `TP_SLICE`, `TP_CLOSURE`,
`TP_FLOW_SAVE/ELSE/JOIN`, `TP_LOOP_PUSH/POP`, `TP_BODY_START/END`, `TP_MATCH_PRE`,
`TP_ARM`, `TP_ARM_END`, `TP_MATCH_POST` and `TP_CONST_MOVE` (an argument a folded call takes by
value: the replay applies the const-move rule, since no `OP_MOVE` remains).

There are no `TP_BORROW`/`TP_MOVE`/`TP_DROP` events: borrows and moves are ordinary IR
operands (`RV_REF`, `OP_MOVE`); the tape carries the *walk structure* the flow helpers
need, and `TP_CONST_MOVE` only the move a fold erased.

## Lowering Contract (`src/ir/lower.spc`)

- Consumes ONLY the typed-facts boundary (`ast::facts`) plus syntax and spans: every
  semantic decision is read from recorded facts, never re-derived.
- Documented evaluation order: receiver before arguments, arguments left to right (a
  call operand reads its place at the call, so `pin_read` copies or moves an argument's
  value out of its place into a temp where it is written when a later argument may write
  the place's root binding, `may_write`; an owning temp is registered for the scope-exit
  drop, and an implicit autoref, a `&mut` and a `[]mut` view stay at the call, where they
  are reborrowed); short-circuit `&&`/`||` evaluate the right operand only on the deciding path;
  assignment evaluates the target place FIRST, then the value; aggregate fields in
  source order; match scrutinee once, arm tests in order, guard after bindings; `defer`
  bodies run LIFO at every scope exit; multi-return destinations written in declaration
  order.
- A method call passes its receiver as the value the call site wrote; a reference `self`
  parameter makes the implicit borrow: the emitter spells `&x` (`emit_call_arg`), the
  evaluator passes a pointer to the operand's place, or to a new cell for a temporary
  (`autoref_args`), so `x.get()` on a builtin runs at compile time as it runs in C.
- A call whose result type is `never` continues in a block no edge reaches (its successor is
  `TM_UNREACHABLE`): a `never` value exists nowhere, so no consumer, the emitter included, sees
  a reachable read of one.
- A body that reaches a construct the lowering cannot handle fails with a reason string.
- **One lowering per body:** `irl::Keep` caches `KeptBody` records (body plus closures) keyed by body; borrowck
  fills it, emission's InstGraph walks it. Bodies with `has_reflect` / `has_zst_cond`
  re-lower per instance.
- Deterministic: two serial runs produce identical vectors; borrowck facts are integers
  in Core IR order.

## Consumers

| Consumer | What it reads |
|----------|---------------|
| Borrow checker | The tape (replay) + the lowered bodies (loan analysis via `borrowck/facts.spc`) |
| Drop elaboration | Storage markers + move/init dataflow → `TM_DROP` rewrite |
| CTFE (`ir/interp.spc`) | Executes bodies directly (the only evaluator) |
| Instance graph | Walks bodies from concrete roots to discover instantiations |
| C emitter | Renders bodies to readable C |
| Verifier (`ir/verify.spc`) | Structural rules (sealed blocks, type agreement, intrinsic tags) |
| Fact service (`ir/facts.spc`) and BCE (`ir/bce.spc`) | Effects, versions, integer facts; check proofs |
| Printer (`ir/print.spc`) | The IR expected-output tests |

The checked inventory (every consumer, the fields it reads, what it still reads outside the
record and under which condition that read could go), the measured decision that keeps
lowering at the start of borrow checking instead of publishing inside the typecheck frontier,
and the tape categories with their counts are in
[core-ir-publication.md](core-ir-publication.md).
