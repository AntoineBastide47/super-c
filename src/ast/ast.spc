// The per-module AST and type arena. Nodes live in one flat Vector indexed by NodeId (0 = NODE_NONE);
// child lists are (start, len) windows into `children`, built through `scratch` via mark/push/commit.
// Types are interned: TypeIds number the type pool (`pool`, or the package table `gt`) in INSERTION
// order, so interned identity (and every downstream emission) is independent of hashing. Analysis results for later passes hang off NodeIds
// in side tables (resolutions, types, mono/dyn/deref uses, attrs, lifetime_decls, call_info).
import atomic;
import sc_runtime;
import std::mem::cell;
import std::parallel::sync as psy;
import std::spec::seq as *;
import std::parallel::runtime as prt;
import lexer::token as tok;
import lexer::token_type as tt;
import target::table as tgt;
import utils::persist as *;

pub(package) type NodeId = u32;
pub(package) const NODE_NONE: NodeId = 0;
/// Bit 30 of a NodeId (and of a NodeList start) names the module's body arena (`Ast.b`): the
/// syntax of releasable bodies. Every other id indexes the module arena (`Ast.nodes`).
pub(package) const NODE_BODY: u32 = 0x40000000;
pub(package) const NODE_BODY_MASK: u32 = 0x3FFFFFFF;

pub(package) struct NodeList {
    pub(package) start: u32,
    pub(package) len: u32,
}
pub(package) type ModuleId = u16;

/// The emission facts of a function type's declaration node (`Ast::closure_fact`): a closure
/// (`is_closure`) or a `fn(..)` type written in a body. From `cap_start` in `cap_facts`: its
/// `ncaps` captures in capture order, then its `nparams` parameter types, then its `nrets` return
/// types (one entry, possibly TYPE_NONE, for an expression-bodied closure); and the closure's
/// mutable-capture and borrowed-capture masks.
pub(package) struct ClosureFact {
    pub(package) node: NodeId,
    pub(package) is_closure: bool,
    pub(package) nparams: u32,
    pub(package) nrets: u32,
    pub(package) ncaps: u32,
    pub(package) cap_start: u32,
    pub(package) mut_caps: u64,
    pub(package) ref_caps: u64,
}

/// One capture (the captured binding's name text and its type) or one signature type (empty name).
pub(package) struct CapFact {
    pub(package) name: tok::Span,
    pub(package) ty: TypeId,
}

/// One seeded resolution (`Ast::seed_resolution`).
pub(package) struct Seed {
    pub(package) at: NodeId,
    pub(package) def: DefId,
}

/// One field reference resolved against a concrete generative struct instance during typecheck:
/// `node` is the member-name / field-initializer / pattern-field node whose resolution will be set
/// to the synthesized `NODE_FIELD` at `field_idx` of `inst_ty` during `gen_struct::desugar_package`.
@derive(Copy, Persist)
pub(package) struct GenFieldRef {
    pub(package) node: NodeId,
    pub(package) inst_ty: TypeId,
    pub(package) field_idx: u32,
}

/// One method call/reference resolved against a generative `extend` block during typecheck:
/// `node` is the member-name identifier (`u.id`) and `call_node` is the enclosing `NODE_CALL`
/// (if any); rewritten to the synthesized concrete `NODE_FUNCTION` by `gen_struct::desugar_package`.
@derive(Copy, Persist)
pub(package) struct GenMethodRef {
    pub(package) node: NodeId,
    pub(package) call_node: NodeId,
    pub(package) inst_ty: TypeId,
    pub(package) ext_mod: ModuleId,
    pub(package) ext_node: NodeId,
    pub(package) tmpl_fn: NodeId,
}

/// One `Reflect::annotated::<A>()` or `Reflect::annotated_fns::<A, F>()` discovery query recorded
/// during typechecking: drives post-typecheck signature checks, unused-item lint roots, and TU/proof
/// cache invalidation.
@derive(Copy, Persist)
pub(package) struct AnnQuery {
    pub(package) node: NodeId,
    pub(package) attr_ty: TypeId,
    pub(package) fn_ty: TypeId,
    pub(package) is_fns: bool,
}

/// One `s.field` column slice projection on `SoA` / `SoASlice` / `SoASliceMut` outside `std::collections::soa`.
@derive(Copy, Persist)
pub(package) struct SoaColProj {
    pub(package) node: NodeId,
    pub(package) kind: u8,
    pub(package) is_mut: bool,
    pub(package) is_tuple: bool,
    pub(package) field_idx: u32,
    pub(package) elem_ty: TypeId,
    pub(package) field_ty: TypeId,
}

/// One `s[i]` virtual element index on an `SoA` / `SoASlice` / `SoASliceMut` / `SoAArray` / `AoSoA`.
@derive(Copy, Persist)
pub(package) struct SoaElemUse {
    pub(package) node: NodeId,
    pub(package) kind: u8,
    pub(package) is_mut: bool,
    pub(package) elem_ty: TypeId,
    pub(package) w_ty: TypeId,
    pub(package) recv_ty: TypeId,
}

/// One `for p in s` / `&s` / `&mut s` virtual element loop over an SoA/AoSoA container.
@derive(Copy, Persist)
pub(package) struct SoaForLoop {
    pub(package) node: NodeId,
    pub(package) kind: u8,
    pub(package) is_mut: bool,
    pub(package) by_ref: bool,
    pub(package) elem_ty: TypeId,
    pub(package) w_ty: TypeId,
    pub(package) recv_ty: TypeId,
}

// The `@derive(Copy)` tags of this file restate the derivation for the bootstrap compiler, which checks a
// `Copy` bound against written conformances only.
@derive(Copy)
pub(package) struct DefId {
    pub(package) module: ModuleId,
    pub(package) node: NodeId,
}

extend DefId as Default {
    /// The unresolved entry: NODE_NONE in module 0.
    pub fn default() DefId {
        return DefId { module: 0, node: NODE_NONE };
    }
}

pub(package) enum AttrKind {
    ATTR_INLINE,
    ATTR_ALWAYS_INLINE,
    ATTR_NOINLINE,
    ATTR_NORETURN,
    ATTR_ALIGN,
    ATTR_PACKED,
    ATTR_EXPORT,
    ATTR_IMPORT,
    ATTR_USED,
    ATTR_UNUSED,
    ATTR_EMIT_MACRO,
    ATTR_TEST,
    ATTR_TEST_INIT,
    ATTR_TEST_FREE,
    ATTR_C_LINK,
    ATTR_COLD,
    ATTR_PLATFORM,
    ATTR_ARCH,
    ATTR_FMT_SKIP,
    ATTR_BLOCKING,
    // Appended, never inserted: attribute kinds are mirrored by position elsewhere, so adding one in
    // the middle silently renumbers the rest.
    ATTR_BENCH,
    ATTR_NO_CONST,
    ATTR_UNSAFE, // `@unsafe(safe, const, naked, link_section = "s")`: unverified claims, in `arg`
    ATTR_INTRINSIC, // `@intrinsic("name")` (std only): a bodiless function the compiler implements
    ATTR_TARGET_FEATURE, // `@target_feature([cpu::Feature; K])`: callable only where the build has them
    ATTR_SIMD_IMPL, // `@simd_impl(simd::Op, [cpu::Feature; K])` (std only): a hardware vector operation
    ATTR_C_VALUE, // `@value(size, align)` on an extern opaque type: a register value of that layout
    ATTR_C_READS, // `@reads(param, bytes)` on an extern function: it reads that range through `param`
    ATTR_C_WRITES, // `@writes(param, bytes)`: it writes that range through `param`
    ATTR_C_LANE_ACCESS, // `@lane_access`: it touches memory in active lanes at lane-dependent addresses
    ATTR_TAIL_RECURSE, // `@tail_recurse`: every call of the function to itself converts to a jump (`ir::tailcall`)
    ATTR_TAIL_CALL, // `@tail_call`: every returning call must lower to a constant-stack tail jump (`ir::tailcall`, LIR)
    ATTR_THREAD_LOCAL, // `@thread_local` on a `static mut`: one object per OS thread
    ATTR_LAYOUT, // `@layout(size, align)` on an extern opaque type: a C value of that layout
    ATTR_WHEN, // `@when(c)`: the item exists only where build condition `c` holds; `arg` is its truth table
    // `@ordered`: on a struct, its fields keep their declared order in memory; on a field, it and the
    // fields before it (each `@ordered` too) keep the first positions (`layout::Svc::ordered_prefix`).
    ATTR_ORDERED,
    // `@owned` on a raw pointer field: while a reference to the struct lives, the buffer the field
    // points to is reached only through the field (`lir::ir::Body.owned`).
    ATTR_OWNED,
    // `@associative_math` on a function with a body: its float sums and products may reassociate
    // (`lir::ir::Body.fmath`), as the build's `associative-math` allows for every function.
    ATTR_ASSOCIATIVE_MATH,
    // `@prove_exhaustive` on a function with a body: its obligations are proved by evaluating it on
    // every value of its parameters (`prove::exhaustive`), not by the symbolic walk.
    ATTR_PROVE_EXHAUSTIVE,
    // `@trusted` on a spec function or a lemma without a body: its contracts are axioms, which no proof
    // checks (an explicit, searchable trust point).
    ATTR_TRUSTED,
    // `@constant_time` on a function with a body: no branch, memory address or variable-time operation
    // of its final LIR depends on a secret (`lir::ct`).
    ATTR_CONSTANT_TIME,
    // `@counter("guard")` on an integer field: the field counts the units (`rc_share`) of its block's
    // counter, its index among the struct's counter fields; spec function `guard` of the block pointer
    // states what the live counter holds (`str_span`: the name). The prover takes and gives units at
    // its steps (`prove::count_step`).
    ATTR_COUNTER,
    // `@counter_lock` on a counter field: its all-ones value locks the counter, which counts 1 then.
    ATTR_COUNTER_LOCK,
    // `@opaque` on a spec function with a body: its body is its meaning only in the proof of a lemma whose
    // `requires` or `ensures` call it; elsewhere a call is the same value for the same arguments.
    ATTR_OPAQUE,
    // `@caller_location` on a function whose last parameter is `Caller`: callers may omit the trailing
    // `Caller` argument and receive the call site's file, line, and column (or propagate an enclosing
    // `@caller_location` parameter).
    ATTR_CALLER_LOCATION,
    // `@refines(target)` on a function with a body: proves the body refines `target`'s contracts (or
    // matches `target`'s return value when `target` is a spec function with a body).
    ATTR_REFINES,
    // `@attribute(...)` on a non-union, non-extern struct: marks it as a typed custom attribute schema.
    // `arg` holds target bitmask (`ATTR_TGT_*`) and flags (`ATTR_FLAG_REPEATABLE`).
    ATTR_ATTRIBUTE,
}

/// Target bitmask and flags for `@attribute(targets = [...], repeatable = ...)` stored in `Attr.arg`.
pub(package) const ATTR_TGT_STRUCT: u32 = 1;
pub(package) const ATTR_TGT_ENUM: u32 = 2;
pub(package) const ATTR_TGT_UNION: u32 = 4;
pub(package) const ATTR_TGT_FIELD: u32 = 8;
pub(package) const ATTR_TGT_VARIANT: u32 = 16;
pub(package) const ATTR_TGT_FN: u32 = 32;
pub(package) const ATTR_TGT_METHOD: u32 = 64;
pub(package) const ATTR_TGT_EXTEND: u32 = 128;
pub(package) const ATTR_TGT_INTERFACE: u32 = 256;
pub(package) const ATTR_TGT_CONST: u32 = 512;
pub(package) const ATTR_TGT_STATIC: u32 = 1024;
pub(package) const ATTR_TGT_ALL: u32 = 2047;
pub(package) const ATTR_FLAG_REPEATABLE: u32 = 32768;

/// Target bit index (0..10) stored in `CustomAttr.owner_kind`, matching `1 << owner_kind == ATTR_TGT_*`.
pub(package) const ATTR_OK_STRUCT: u8 = 0;
pub(package) const ATTR_OK_ENUM: u8 = 1;
pub(package) const ATTR_OK_UNION: u8 = 2;
pub(package) const ATTR_OK_FIELD: u8 = 3;
pub(package) const ATTR_OK_VARIANT: u8 = 4;
pub(package) const ATTR_OK_FN: u8 = 5;
pub(package) const ATTR_OK_METHOD: u8 = 6;
pub(package) const ATTR_OK_EXTEND: u8 = 7;
pub(package) const ATTR_OK_INTERFACE: u8 = 8;
pub(package) const ATTR_OK_CONST: u8 = 9;
pub(package) const ATTR_OK_STATIC: u8 = 10;

pub(package) const fn attr_target_name(ok: u8) str<'static> {
    return switch ok {
        0 => "struct",
        1 => "enum",
        2 => "union",
        3 => "field",
        4 => "variant",
        5 => "function",
        6 => "method",
        7 => "extend block",
        8 => "interface",
        9 => "const",
        10 => "static",
        _ => "declaration",
    };
}

/// `@unsafe` claims (`Attr.arg` bits): `safe` makes an extern function callable without `unsafe`;
/// `const` gives it a body that models it at compile time; `naked` makes a function's body its whole
/// machine code, no prologue or epilogue; `link_section` places a function or `static mut` in the
/// object-file section `Attr.str_span` names.
pub(package) const UNSAFE_SAFE: u32 = 1;
pub(package) const UNSAFE_CONST: u32 = 2;
pub(package) const UNSAFE_NAKED: u32 = 4;
pub(package) const UNSAFE_LINK_SECTION: u32 = 8;

/// `Ast.sugar_marks` bits: the module holds a `launch`, `select` or `parallel for` marker.
pub(package) const SUGAR_LAUNCH: u32 = 1;
pub(package) const SUGAR_SELECT: u32 = 2;
pub(package) const SUGAR_PARFOR: u32 = 4;

/// A call to a `@caller_location` function with an omitted trailing `Caller` argument, materialized
/// post-typecheck by `gen_struct::materialize_caller_locations`.
@derive(Persist)
pub(package) struct CallerLocCall {
    pub(package) call_id: NodeId,
    pub(package) enclosing_fn: NodeId,
    pub(package) caller_ty: TypeId,
}

// A decl's lifetime generic params (`fn f<'a>`, `struct S<'a>`). Held in an Ast SIDE TABLE rather
// than inline on the decl data, so `Node` keeps its tuned size: lifetimes are erased, rare, and only
// read by the formatter and the region checker.
pub(package) struct LifetimeDecl {
    pub(package) owner: NodeId,
    pub(package) list: NodeList,
}

// A contract clause: `requires`, `ensures` and `decreases` after a function's signature, `invariant`
// after a loop's header or a struct's name and generics. Held in an Ast SIDE TABLE (`Ast::contracts`), as `LifetimeDecl` is: contracts
// are rare, and `FunctionData` keeps its size.
pub(package) struct Contract {
    pub(package) owner: NodeId, // the function, the loop or the struct
    pub(package) binder: NodeId, // the `ensures |r|` binder, NODE_NONE without one
    pub(package) expr: NodeId,
    pub(package) kind: u32, // CT_*; four bytes leave no padding in the persisted record
    pub(package) at: u32, // the source offset of the clause's keyword
}
pub(package) const CT_REQUIRES: u32 = 0;
pub(package) const CT_ENSURES: u32 = 1;
pub(package) const CT_DECREASES: u32 = 2;
pub(package) const CT_INVARIANT: u32 = 3;
// `assert P by { B }`: the record's owner is block B, its expression P.
pub(package) const CT_ASSERT: u32 = 4;
// Ghost code in a normal body: a lemma call statement (a Core site only, no record: the call then
// `true`), or a `ghost` statement (the record's owner is the `let` or the assignment's statement, its
// expression NODE_NONE).
pub(package) const CT_GHOST: u32 = 5;
// A conversion into a pattern type the checker could not decide: a Core site only (no record), the
// test of one bound or of the variant.
pub(package) const CT_PATTERN: u32 = 6;
// An `old(e)` of a function: the record's owner is the function, its expression the `old` node. Its
// Core site computes `e` at the entry into a local the `old` node reads; no build runs it (ghost code).
pub(package) const CT_OLD: u32 = 7;
// An `old(e)` a clause `-fcontract-checks` runs reads (the checker sets it): the build runs its site
// with the checks.
pub(package) const CT_OLD_RUN: u32 = 8;
// A struct's `invariant`: the record's owner is the struct, its expression reads `self`, the value. The
// first record's binder is the struct's `invariant` method (`Parser::expand_invariants`), NODE_NONE where
// the parser built none (the formatter's parse).
pub(package) const CT_TYPE_INVARIANT: u32 = 9;
// A function's `panics if E`: the function may panic only where `E` holds at its entry, and its other
// clauses state its normal returns. No build runs it: a caller with contracts proves `!E`.
pub(package) const CT_PANICS: u32 = 10;
// A `static_assert(c, ..)` statement of a body: a Core site only (no record), the test of `c`. Every
// instance that builds meets it, so the prover assumes it there.
pub(package) const CT_STATIC: u32 = 11;
// `calc { e0 op1 e1 [by ...]; ... }`: the outer `NODE_BLOCK` owns a `CT_CALC` record whose `expr`
// is `e0` and whose statements are per-step `NODE_BLOCK`s. Each step block owns a `CT_CALC_STEP`
// record (`CT_CALC_STEP | op << 8 | hint << 16`): `expr` is `e_i`, `binder` is the `unfold(f)`
// target node (or `NODE_NONE`), and the block holds `rewrite(...)` call statements or `by { ... }`.
pub(package) const CT_CALC: u32 = 12;
pub(package) const CT_CALC_STEP: u32 = 13;
pub(package) const CALC_OP_EQ: u32 = 0;
pub(package) const CALC_OP_LE: u32 = 1;
pub(package) const CALC_OP_LT: u32 = 2;
pub(package) const CALC_OP_GE: u32 = 3;
pub(package) const CALC_OP_GT: u32 = 4;
pub(package) const CALC_HINT_NONE: u32 = 0;
pub(package) const CALC_HINT_UNFOLD: u32 = 1;
pub(package) const CALC_HINT_REWRITE: u32 = 2;
pub(package) const CALC_HINT_BLOCK: u32 = 3;

pub(package) const fn ct_calc_step(op: u32, hint: u32) u32 {
    return CT_CALC_STEP | op << 8 | hint << 16;
}

pub(package) const fn is_calc_step(k: u32) bool {
    return (k & 0xFF) == CT_CALC_STEP;
}

pub(package) const fn calc_step_op(k: u32) u32 {
    return k >> 8 & 0xFF;
}

pub(package) const fn calc_step_hint(k: u32) u32 {
    return k >> 16 & 0xFF;
}

/// The keyword of a contract clause of kind `k` (`CT_*`).
pub(package) const fn contract_word(k: u32) str<'static> {
    if k == CT_PANICS {
        return "panics if";
    }
    if k == CT_CALC || is_calc_step(k) {
        return "calc";
    }
    let words: []str<'static> = ["requires", "ensures", "decreases", "invariant", "assert"];
    return words[pick(k as usize < words.len(), k as usize, 3usize)];
}

/// How a `where` predicate bounds a type parameter for a code point: `Ast::where_scope` answers.
pub(package) const WHERE_NONE: u8 = 0;
pub(package) const WHERE_OWN: u8 = 1;
pub(package) const WHERE_IN: u8 = 2;
pub(package) const WHERE_OUT: u8 = 3;

/// A call (at `span`) of function `callee`, which needs CPU features, from function `caller` of the
/// module (NODE_NONE outside a function and in a closure), or a value use of it, inside `unsafe`
/// (`in_unsafe`): its innermost `unsafe` marker starts at `marker - 1` (0: none, an `unsafe fn`).
pub(package) struct FeatureCall {
    pub(package) span: tok::Span,
    pub(package) callee: DefId,
    pub(package) caller: NodeId,
    pub(package) marker: u32,
    pub(package) in_unsafe: bool,
}

/// A row `(feature, f)` of a tuple literal whose function `callee` needs CPU features (a
/// `detect::dispatch` table): `f` runs where the machine has `feature` (a `cpu::Feature`
/// discriminant), so that feature with the build's must imply every feature `f` needs. `span`: `f`.
pub(package) struct FeatureRow {
    pub(package) span: tok::Span,
    pub(package) feature: u32,
    pub(package) callee: DefId,
}

/// An `unsafe` marker at `start` whose only reason is a call of a function that needs CPU features:
/// the lint reports it when no such call needs it (`fix_end`: the end of the keyword's removal for
/// the prefix form, 0 for a block).
pub(package) struct UnsafeLint {
    pub(package) start: u32,
    pub(package) fix_end: u32,
    pub(package) nested: bool,
}

/// A `where` predicate (`pred`) of the function `func`, recorded at parse time. `Ast::where_scope`
/// matches it to a type parameter through the resolver's binding of its type.
pub(package) struct WhereBound {
    pub(package) func: NodeId,
    pub(package) pred: NodeId,
}

/// The build-setting constants the compiler defines in every package, by index (`BC_*`). The names
/// are reserved: no item or binding may take one, so a bare use always means the constant, and the
/// platform filter decides a condition over them before name resolution.
const BC_NAMES: [str; 8] = [
    "PLATFORM",
    "ARCH",
    "TEST",
    "POINTER_WIDTH",
    "ENDIAN",
    "PROFILE",
    "LOCKDEP",
    "OVERFLOW_CHECKS",
];
pub(package) const BC_PLATFORM: i32 = 0;
pub(package) const BC_ARCH: i32 = 1;
pub(package) const BC_TEST: i32 = 2;
pub(package) const BC_POINTER_WIDTH: i32 = 3;
pub(package) const BC_ENDIAN: i32 = 4;
pub(package) const BC_PROFILE: i32 = 5;
/// The `bool` constants of the build's configuration, from its profile (`build_cfg`): lock-order tracking
/// (the profile's `lockdep`) and integer overflow checks (false where the profile wraps). Bit
/// `k - BC_LOCKDEP` of `Package.build_cfg`.
pub(package) const BC_LOCKDEP: i32 = 6;
pub(package) const BC_OVERFLOW_CHECKS: i32 = 7;

/// Whether build constant `k` is a `bool`: TEST, or one of the configuration constants.
pub(package) const fn bc_is_bool(k: i32) bool {
    return k == BC_TEST || k >= BC_LOCKDEP;
}

/// The variable of boolean build constant `k` (`bc_is_bool`) in a `@when` truth table: bit
/// `when_var(k)` of the table's index is the constant's value. TEST is 0, the configuration constants
/// follow in `BC_*` order.
pub(package) const fn when_var(k: i32) u32 {
    return if k == BC_TEST {
        0u32
    } else {
        (k - BC_LOCKDEP + 1) as u32
    };
}

/// The variants of std's `Endian`, in declaration order. `Platform` and `Arch` take theirs from the
/// target table, where the index of a variant is its bit in the `@platform` or `@arch` mask.
const ENDIAN_VARIANTS: [str<'static>; 2] = ["Little", "Big"];

/// The build constant `s` names (a `BC_*` index), -1 for any other text.
pub(package) const fn bc_index(s: str) i32 {
    let names: Slice<'static, str<'static>> = BC_NAMES;
    for i in 0..names.len() {
        if names[i] == s {
            return i as i32;
        }
    }
    return -1;
}

/// Whether `s` names one of std's build-constant enums (`Platform`, `Arch`, `Endian`): reserved like
/// the constants, so the platform filter reads `Platform::X` as std's variant before resolution.
pub(package) const fn bc_type_name(s: str) bool {
    return s == "Platform" || s == "Arch" || s == "Endian";
}

/// The std enum build constant `k` holds (`Platform`, `Arch`, `Endian`), "" for the others.
pub(package) const fn bc_enum(k: i32) str<'static> {
    return pick(k == BC_PLATFORM, "Platform", pick(k == BC_ARCH, "Arch", pick(k == BC_ENDIAN, "Endian", "")));
}

/// The variants of the enum build constant `k` (PLATFORM, ARCH or ENDIAN) holds.
pub(package) const fn bc_variants(k: i32) Slice<'static, str<'static>> {
    if k == BC_PLATFORM || k == BC_ARCH {
        return tgt::axis_variants(k == BC_ARCH);
    }
    return ENDIAN_VARIANTS;
}

/// The index of variant `s` of the enum build constant `k` (PLATFORM, ARCH or ENDIAN) holds, -1
/// when it names none.
pub(package) const fn bc_variant(k: i32, s: str) i32 {
    let vs = bc_variants(k);
    for i in 0..vs.len() {
        if vs[i] == s {
            return i as i32;
        }
    }
    return -1;
}

/// A reference to an unknown variant in a build-constant comparison or `switch` arm, found at
/// parse time and reported by the resolver (the platform filter may remove the code before then).
@derive(Persist)
pub(package) struct BcErr {
    pub(package) span: tok::Span,
    pub(package) msg: String,
}

/// A site the platform filter replaced: its node (now the taken branch) and its source span.
pub(package) struct BcCut {
    pub(package) node: NodeId,
    pub(package) span: tok::Span,
}

/// `expr`: the arguments are constant expressions (`attr_expr_args`): `arg` is the node of the one
/// argument, or of a NODE_TUPLE of several, in the module arena; `str_span` is the source text
/// between the parentheses; the value is in `Ast.attr_vals`.
pub(package) struct Attr {
    pub(package) owner: NodeId,
    pub(package) kind: u8,
    pub(package) expr: bool,
    pub(package) arg: u32,
    pub(package) str_span: tok::Span,
}

/// `@test` arguments in `Attr.arg`: the `should_panic` bit, and the `timeout = N` seconds above
/// TEST_TIMEOUT_SHIFT (0: the run's global timeout).
pub(package) const TEST_SHOULD_PANIC: u32 = 1;
pub(package) const TEST_TIMEOUT_SHIFT: u32 = 1;

/// The kinds of a constant-expression attribute argument (`attr_expr_args`): a `u32`, a `usize`, a
/// `[cpu::Feature; K]` (any K), a `simd::Op`, a parameter of the function, or a byte count: a
/// `usize` constant or an expression over `usize` parameters of the function.
pub(package) const AA_U32: u32 = 1;
pub(package) const AA_USIZE: u32 = 2;
pub(package) const AA_FEATURES: u32 = 3;
pub(package) const AA_OP: u32 = 4;
pub(package) const AA_PARAM: u32 = 5;
pub(package) const AA_BYTES: u32 = 6;
pub(package) const AA_FUNC: u32 = 7;

/// The attribute kinds whose arguments are constant expressions, and the argument kinds of each, the
/// first in the low four bits. The resolver resolves `@reads` and `@writes` among the function's
/// parameters, the others in the declaration's scope.
pub(package) const ATTR_EXPR_KINDS: [AttrKind; 8] = [
    AttrKind::ATTR_ALIGN,
    AttrKind::ATTR_TARGET_FEATURE,
    AttrKind::ATTR_SIMD_IMPL,
    AttrKind::ATTR_C_VALUE,
    AttrKind::ATTR_C_READS,
    AttrKind::ATTR_C_WRITES,
    AttrKind::ATTR_LAYOUT,
    AttrKind::ATTR_REFINES,
];
const ATTR_EXPR_ARGS: [u32; 8] = [
    AA_U32,
    AA_FEATURES,
    AA_OP | AA_FEATURES << 4,
    AA_USIZE | AA_USIZE << 4,
    AA_PARAM | AA_BYTES << 4,
    AA_PARAM | AA_BYTES << 4,
    AA_USIZE | AA_USIZE << 4,
    AA_FUNC,
];

/// The argument kinds of attribute `kind` (`AA_*`, four bits each, the first lowest); 0 when its
/// arguments are not constant expressions.
pub(package) const fn attr_expr_args(kind: u8) u32 {
    let ks: Slice<'static, AttrKind> = ATTR_EXPR_KINDS;
    let ts: Slice<'static, u32> = ATTR_EXPR_ARGS;
    for i in 0..ks.len() {
        if ks[i] as u8 == kind {
            return ts[i];
        }
    }
    return 0;
}

/// The number of arguments of argument kinds `args`.
pub(package) const fn attr_arity(args: u32) u32 {
    let mut n: u32 = 0;
    while args >> 4 * n != 0 {
        n += 1;
    }
    return n;
}

/// Whether the resolver resolves attribute `kind`'s arguments among its function's parameters.
pub(package) const fn attr_in_params(kind: u8) bool {
    return (attr_expr_args(kind) & 15) == AA_PARAM;
}

/// The largest `@align` value: the smallest page size of the targets. A larger one is reduced in a
/// static's section (Mach-O caps it at 16 KiB), and a frame realigned to it can step past a task
/// stack's guard page.
pub(package) const C_ALIGN_MAX: u64 = 4096;

/// Whether `v` is a valid `@align` value: a power of two, at most `C_ALIGN_MAX`.
pub(package) const fn c_align_ok(v: u64) bool {
    return v != 0 && (v & v - 1) == 0 && v <= C_ALIGN_MAX;
}

/// The error for an invalid `@align` value `v`, literal or evaluated.
pub(package) fn c_align_error(v: u64) String {
    return format("'@align' needs a power of two from 1 to {}, found {}", C_ALIGN_MAX, v);
}

/// The value of the constant-expression attribute `attrs[attr]`. The parser adds the record; the
/// owner's type check evaluates the arguments and sets `ok`. `v` is the `@align` value, the
/// `@simd_impl` operation (a `simd::Op` discriminant), the `@value` size, or the `@reads` and
/// `@writes` parameter index; `w` the feature set of `@target_feature` and `@simd_impl` (bit `i`
/// is `cpu::Feature` discriminant `i`), `w[0]` the `@value` alignment, and for `@reads` and
/// `@writes` `w[0]` the byte count, or `w[1] = 1` when the count is an expression over parameters.
pub(package) struct AttrVal {
    pub(package) attr: u32,
    pub(package) ok: bool,
    pub(package) v: u64,
    pub(package) w: [u64; 2],
}

/// One `@reflect(key = value)` entry, in its own side table: the key/value payload does not fit
/// Attr, and the consumers (the type_info graph builder, the binder members) read it by OWNER.
/// `vkind`: 0 = bool (a bare key is `true`), 1 = int, 2 = string (`vspan` is the content, no
/// quotes; spans index the owning module's source).
pub(package) struct MetaAttr {
    pub(package) owner: NodeId,
    pub(package) vkind: u8,
    pub(package) ival: i64,
    pub(package) key: tok::Span,
    pub(package) vspan: tok::Span,
}

/// One typed custom attribute (`@Validate(required, max_length = 255)`) attached to a declaration.
/// `expr` is a `NODE_STRUCT_INITIALIZER` in the module arena that constructs the attribute struct.
pub(package) struct CustomAttr {
    pub(package) owner: NodeId,
    pub(package) expr: NodeId,
    pub(package) span: tok::Span,
    pub(package) path_span: tok::Span,
    pub(package) arg_span: tok::Span,
    pub(package) owner_kind: u8,
    pub(package) owner_ty: TypeId,
}

pub(package) enum TypeQualifier {
    TYPE_QUAL_NONE,
    TYPE_QUAL_CONST,
    TYPE_QUAL_MUT,
}

/// Which operation a `select` arm waits on. Classified by the parser from the arm's expression shape, so
/// no later pass has to re-read the source text.
pub(package) enum SelectArmKind {
    SELECT_RECV, // `ch.recv()`
    SELECT_SEND, // `ch.send(v)`
    SELECT_TIMEOUT, // `timeout(d)`
    SELECT_DEFAULT, // `default`
}

pub(package) enum NodeKind {
    NODE_NONE_KIND,
    NODE_PROGRAM,
    NODE_IDENTIFIER,
    NODE_LITERAL,
    NODE_FUNCTION,
    NODE_PARAMETER,
    NODE_STRUCT,
    NODE_FIELD,
    NODE_ENUM,
    NODE_VARIANT,
    NODE_INTERFACE,
    NODE_EXTEND,
    NODE_TYPE_ALIAS,
    NODE_CONST,
    NODE_STATIC_ASSERT,
    NODE_EXTERN_BLOCK,
    NODE_IMPORT,
    NODE_GENERIC_PARAM,
    NODE_WHERE_PREDICATE,
    NODE_TYPE_PATH,
    NODE_POINTER_TYPE,
    NODE_REFERENCE_TYPE,
    NODE_SLICE_TYPE,
    NODE_ARRAY_TYPE,
    NODE_FUNCTION_TYPE,
    NODE_DYN_TYPE,
    NODE_BLOCK,
    NODE_LET,
    NODE_RETURN,
    NODE_BREAK,
    NODE_CONTINUE,
    NODE_DEFER,
    NODE_ASM,
    NODE_IF,
    NODE_WHILE,
    NODE_FOR,
    NODE_EXPRESSION_STATEMENT,
    NODE_UNARY,
    NODE_BINARY,
    NODE_ASSIGNMENT,
    NODE_CALL,
    NODE_CLOSURE,
    NODE_INDEX,
    NODE_MEMBER,
    NODE_CAST,
    NODE_GENERIC_SPECIALIZATION,
    NODE_MATCH,
    NODE_MATCH_ARM,
    NODE_SIZEOF,
    NODE_ALIGNOF,
    NODE_VA_EXPR,
    NODE_ARRAY_LITERAL,
    NODE_STRUCT_INITIALIZER,
    NODE_FIELD_INITIALIZER,
    NODE_PATTERN_WILDCARD,
    NODE_PATTERN_LITERAL,
    NODE_PATTERN_NAME,
    NODE_PATTERN_TUPLE,
    NODE_PATTERN_STRUCT,
    NODE_PATTERN_FIELD,
    NODE_PATTERN_RANGE,
    NODE_PATTERN_OR,
    NODE_RANGE,
    NODE_TUPLE,
    NODE_TUPLE_TYPE,
    // A lifetime name: `'a` as a generic param's name, a lifetime argument, or an outlives bound.
    // Appended at the END so an older bootstrap compiler keeps the established numeric values.
    NODE_LIFETIME,
    // Sugar-keyword marker: produced by the parser, printed by the formatter, and lowered to a core node by
    // the HIR lowering (src/hir) before typecheck -- no other pass sees it. NODE_LAUNCH carries SingleData
    // wrapping a NODE_CALL with a placeholder callee; the lowering seeds the callee's resolution to the
    // runtime shim and flips the kind to NODE_EXPRESSION_STATEMENT.
    NODE_LAUNCH,
    // `select { .. }`: a NODE_SELECT holding NODE_SELECT_ARM children (BlockData). Desugar rewrites the
    // whole thing into a block that builds a `std::parallel::selector::Selector`, arms it, waits, and runs
    // the winning arm's body -- see src/hir.
    NODE_SELECT,
    NODE_SELECT_ARM,
    // `inline for i in a..b { .. }` (ForData): unrolled at emission -- the bounds must fold to
    // compile-time constants; the body is emitted once per value with `i` a const binding. Checked
    // like NODE_FOR everywhere; break/continue inside are rejected at typecheck.
    NODE_INLINE_FOR,
    // `parallel for i in a..b { .. }` (ForData): sugar for std::parallel::data::range(a..b, body as
    // closure); desugared post-resolve (src/hir), so later passes never see it.
    NODE_PARALLEL_FOR,
    // An interpolating matchertext literal `M{}"(a {hole} b)"` (BlockData): children alternate
    // verbatim segment literals (seg=true, MatchertextLiteral) and hole expressions. Typecheck
    // rewrites it in place into the same `sugar_fmt_*` value block `format()` desugars to, so
    // borrowck/const-eval/codegen never see this kind.
    NODE_INTERP,
    // A pattern type `B is P` (PatternTypeData): base type node `base`, pattern node `pattern` (a
    // range pattern, or a variant pattern whose payload is only wildcards).
    NODE_PATTERN_TYPE,
    // `forall i in a..b { E }` and `exists i in a..b { E }` (ForData: the binding's name, the range, the
    // block): a `bool` of ghost code.
    NODE_FORALL,
    NODE_EXISTS,
    // `old(e)` (SingleData): the value `e` has at the function's entry, in ghost code.
    NODE_OLD,
    // The type `bool` with no source text: the result of a struct's `invariant` method, which the parser
    // builds (`Parser::expand_invariants`). Its span is the first clause's keyword.
    NODE_BOOL_TYPE,
    // `inline for f in Reflect::fields_of::<T>() { .. }` inside a struct body or struct initializer
    // (ForData in NodeExt; body is a NODE_BLOCK of fields/initializers/NODE_FIELD_IF/nested loops).
    NODE_FIELD_FOR,
    // `if cond { .. } [else ..]` inside a NODE_FIELD_FOR (IfData in NodeAs).
    NODE_FIELD_IF,
    // `f.type` in type position inside a struct-body NODE_FIELD_FOR (SingleData: binder ident).
    NODE_FIELD_TYPE,
    // `f.name` in field declaration or struct-literal field name position (SingleData: binder ident).
    NODE_FIELD_NAME,
    // Slice/array destructuring pattern `[p0, p1, ..rest, pn]` (PatternData: children).
    NODE_PATTERN_SLICE,
    // Rest element inside a slice pattern: `..` or `..rest` / `..mut rest` (PatternData: optional name).
    NODE_PATTERN_REST,
    // Pattern predicate expression `matches(val, pat [if guard])` (MatchArmData: body=val, pattern, guard).
    // Desugared to NODE_MATCH in HIR before typecheck.
    NODE_MATCHES,
}

pub(package) const VA_START: u8 = 0;
pub(package) const VA_ARG: u8 = 1;
pub(package) const VA_END: u8 = 2;

pub(package) struct ProgramData {
    pub(package) items: NodeList,
}
pub(package) struct NameData {
    pub(package) text: tok::Span,
    pub(package) is_mutable: bool,
}
pub(package) struct LiteralData {
    pub(package) raw: tok::Span,
    pub(package) token_type: tt::TokenType,
    // `format` desugar segment: `raw` is BARE content (no quotes) inside a template literal, and
    // doubled braces in it collapse to one on emission/evaluation. Parser-built literals never set this.
    pub(package) seg: bool,
}
pub(package) struct FunctionData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) params: NodeList,
    pub(package) returns: NodeList,
    /// The named results as written (`(a: i64, b: i64)`, NODE_PARAMETER entries; empty when unnamed):
    /// the body binds them, and `returns` holds their types.
    pub(package) named_returns: NodeList,
    pub(package) where_clause: NodeList,
    pub(package) body: NodeId,
    pub(package) flags: u8, // FN_* bits; one byte keeps Node at 56 bytes
    pub(package) vis: u8,
}
/// Visibility levels, narrowest first (the `vis` of items and fields). An item or field without a modifier is
/// visible to its file.
pub(package) const VIS_PRIVATE: u8 = 0;
pub(package) const VIS_MODULE: u8 = 2; // `pub(module)`: the files of the declaring file's directory and its subdirectories
pub(package) const VIS_PACKAGE: u8 = 3; // `pub(package)`: the files of the declaring package
pub(package) const VIS_PUB: u8 = 4; // `pub`
pub(package) const VIS_PUB_READ: u8 = 5; // `pub(read)`: readable anywhere, writable/constructible only in declaring file

/// Whether an item of visibility `vis` is visible outside its file (C linkage, cross-module lookup).
pub(package) const fn vis_exported(vis: u8) bool {
    return vis >= VIS_MODULE;
}

/// The `VIS_*` of declaration `id` of `a`; VIS_PUB for a kind without one.
pub(package) const fn node_vis(a: &Ast, id: NodeId) u8 {
    let n = a.at_const(id);
    return switch n.kind {
        NODE_STRUCT | NODE_ENUM => a.ext(id).aggregate.vis,
        NODE_TYPE_ALIAS => n.as_data.type_alias.vis,
        NODE_INTERFACE => a.ext(id).interface_def.vis,
        NODE_FUNCTION => a.ext(id).function.vis,
        NODE_CONST => n.as_data.const_def.vis,
        _ => VIS_PUB,
    };
}

/// The modifier that spells visibility `vis`, with its trailing space; empty for none.
pub(package) const fn vis_text(vis: u8) str<'static> {
    return if vis == VIS_PUB {
        "pub "
    } else if vis == VIS_PUB_READ {
        "pub(read) "
    } else if vis == VIS_PACKAGE {
        "pub(package) "
    } else if vis == VIS_MODULE {
        "pub(module) "
    } else {
        ""
    };
}

static_assert(sizeof(Node) == 32, "Node must stay 32 bytes");
pub(package) const FN_SPEC: u8 = 1; // `spec fn`: a function of specifications, never emitted
pub(package) const FN_EXTERN: u8 = 2;
pub(package) const FN_VARIADIC: u8 = 4;
pub(package) const FN_CONST: u8 = 8; // `const fn`: must evaluate at compile time when its arguments are known
pub(package) const FN_UNSAFE: u8 = 16; // `unsafe fn`: calls require an unsafe context (like extern "C" fns)
pub(package) const FN_INTRINSIC: u8 = 32; // `@intrinsic("name")`: a call lowers to the operation it names; the body is an empty block in its place
pub(package) const FN_FEATURES: u8 = 64; // `@target_feature` or `@simd_impl`: a call needs the build to have the features
pub(package) const FN_LEMMA: u8 = 128; // `lemma`: a proof, never emitted; a call applies its contract

extend FunctionData {
    pub(package) const fn is_extern(self: &Self) bool {
        return (self.flags & FN_EXTERN) != 0;
    }

    pub(package) const fn needs_features(self: &Self) bool {
        return (self.flags & FN_FEATURES) != 0;
    }

    pub(package) const fn is_variadic(self: &Self) bool {
        return (self.flags & FN_VARIADIC) != 0;
    }

    pub(package) const fn is_const(self: &Self) bool {
        return (self.flags & FN_CONST) != 0;
    }

    pub(package) const fn is_unsafe(self: &Self) bool {
        return (self.flags & FN_UNSAFE) != 0;
    }

    pub(package) const fn is_intrinsic(self: &Self) bool {
        return (self.flags & FN_INTRINSIC) != 0;
    }

    pub(package) const fn is_spec(self: &Self) bool {
        return (self.flags & FN_SPEC) != 0;
    }

    pub(package) const fn is_lemma(self: &Self) bool {
        return (self.flags & FN_LEMMA) != 0;
    }

    /// A spec function or a lemma: ghost code, which no build emits.
    pub(package) const fn is_ghost(self: &Self) bool {
        return (self.flags & (FN_SPEC | FN_LEMMA)) != 0;
    }

    /// Set or clear the FN_* bit `bit`.
    pub(package) const fn set(self: &mut Self, bit: u8, on: bool) {
        if on {
            self.flags = self.flags | bit;
        } else {
            self.flags = self.flags & ~bit;
        }
    }
}
pub(package) struct ParameterData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) is_mutable: bool,
}
pub(package) struct AggregateData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) members: NodeList,
    pub(package) vis: u8,
    pub(package) is_union: bool,
    pub(package) is_tuple: bool,
    pub(package) is_extern: bool,
    /// True when the struct body contains at least one `NODE_FIELD_FOR` (`inline for` field generator).
    pub(package) is_generative: bool,
    /// An enum with an explicit discriminant: `Ast::enum_int` of its discriminants, which its check
    /// (`tc_enum_tags`) records; 0 before.
    pub(package) discr_int: u8,
}
/// `Ast::enum_int`: the integer's sign bit, set when a discriminant is negative.
pub(package) const ENUM_INT_SIGNED: u8 = 0x80;

// An integer literal's exact magnitude (dec/hex, `_` separators, [iu]NN suffix stripped);
// false when the spelling is not a plain integer or passes 2^63 (the magnitude of i64's minimum).
pub(package) const fn lit_int_value(src: str, sp: tok::Span, out: &mut u64) bool {
    let mut i = sp.start as usize;
    let mut e = sp.end as usize;
    if e > src.len() || e <= i {
        return false;
    }
    // strip a type suffix: trailing [iu] digits
    let mut k = i;
    while k < e {
        let b = src[k];
        if b == b'i' || b == b'u' {
            let mut j = k + 1;
            let mut dig = true;
            while j < e {
                if src[j] < b'0' || src[j] > b'9' {
                    dig = false;
                    break;
                }
                j += 1;
            }
            if dig && j == e && k > i {
                e = k;
                break;
            }
        }
        k += 1;
    }
    let hex = e - i > 2 && src[i] == b'0' && (src[i + 1] | 32) == b'x';
    if hex {
        i += 2;
    }
    let base: u64 = pick(hex, 16, 10);
    let mut v: u64 = 0;
    let mut any = false;
    while i < e {
        let b = src[i];
        if b == b'_' {
            i += 1;
            continue;
        }
        let mut dv: i64 = -1;
        if b >= b'0' && b <= b'9' {
            dv = b - b'0';
        } else if hex && (b | 32) >= b'a' && (b | 32) <= b'f' {
            dv = (b | 32) - b'a' + 10;
        }
        // At most 2^63: the magnitude of i64's minimum.
        if dv < 0 || v > ((1u64 << 63) - dv as u64) / base {
            return false;
        }
        v = v * base + dv as u64;
        any = true;
        i += 1;
    }
    if !any {
        return false;
    }
    *out = v;
    return true;
}

/// `Ast::enum_int` of discriminants from `lo` to `hi`, which fit i32.
pub(package) const fn discr_int(lo: i64, hi: i64) u8 {
    if lo < 0 {
        let b: u8 = if lo >= -128 && hi <= 127 {
            1
        } else if lo >= -32768 && hi <= 32767 {
            2
        } else {
            4
        };
        return b | ENUM_INT_SIGNED;
    }
    if hi <= 255 {
        return 1;
    }
    if hi <= 65535 {
        return 2;
    }
    return 4 | ENUM_INT_SIGNED;
}
pub(package) struct FieldData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) value: NodeId,
    pub(package) vis: u8,
}
pub(package) struct VariantData {
    pub(package) name: NodeId,
    pub(package) payload: NodeList,
    pub(package) struct_payload: bool,
    pub(package) value: NodeId,
}
pub(package) struct InterfaceData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) bounds: NodeList,
    pub(package) items: NodeList,
    pub(package) vis: u8,
    pub(package) is_sealed: u8,
}
pub(package) struct ExtendData {
    pub(package) generics: NodeList,
    pub(package) interface_type: NodeId,
    pub(package) target_type: NodeId,
    pub(package) items: NodeList,
    pub(package) is_unsafe: bool,
    /// True when the `extend` body contains at least one `NODE_FIELD_FOR` (`inline for` method generator).
    pub(package) is_generative: bool,
}
pub(package) struct TypeAliasData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) ty: NodeId,
    pub(package) vis: u8,
}
pub(package) struct ConstData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) value: NodeId,
    pub(package) vis: u8,
    pub(package) is_extern: bool,
    pub(package) is_static_mut: bool,
    pub(package) is_local: bool,
    pub(package) c_macro: bool,
}
pub(package) struct ExternBlockData {
    pub(package) abi: NodeId,
    pub(package) header: NodeId,
    pub(package) items: NodeList,
}
pub(package) struct ImportData {
    pub(package) path: NodeList,
    pub(package) alias: NodeId,
    pub(package) glob: bool,
}
pub(package) struct GenericParamData {
    pub(package) name: NodeId,
    pub(package) bounds: NodeList,
    pub(package) default_type: NodeId,
    pub(package) is_const: bool,
    pub(package) const_type: NodeId,
    // A LIFETIME param (`<'a>`): `bounds` holds its outlives bounds (`'a: 'b`), `const_type` and
    // `default_type` are NODE_NONE. Lifetimes are ERASED before monomorphization: the parser keeps
    // them in the declaration's separate lifetime list, never among the mono-relevant generics.
    pub(package) is_lifetime: bool,
}
pub(package) struct WherePredicateData {
    pub(package) ty: NodeId,
    pub(package) bounds: NodeList,
}
/// `a` when `c`, else `b`. Both are evaluated.
pub(package) const fn pick<T: Copy>(c: bool, a: T, b: T) T {
    if c {
        return a;
    }
    return b;
}

/// View the raw bytes of `s` as an immutable byte slice.
@always_inline
pub(package) const fn str_bytes<'a>(s: str<'a>) Slice<'a, u8> {
    return unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() };
}

/// The builtin types' surface names. BuiltinType is declared in this module, so the shared name
/// table lives here too: the typechecker's renderer/lookup delegates to it, and const-eval uses it to
/// fold builtin-targeted casts demanded before their module is typechecked.
pub(package) const fn bt_name(b: BuiltinType) str<'static> {
    return switch b {
        BT_BOOL => "bool",
        BT_CHAR => "char",
        BT_I8 => "i8",
        BT_I16 => "i16",
        BT_I32 => "i32",
        BT_I64 => "i64",
        BT_ISIZE => "isize",
        BT_U8 => "u8",
        BT_U16 => "u16",
        BT_U32 => "u32",
        BT_U64 => "u64",
        BT_USIZE => "usize",
        BT_F32 => "f32",
        BT_F64 => "f64",
        BT_C32 => "c32",
        BT_C64 => "c64",
        BT_INT => "int",
        BT_NAT => "nat",
        BT_VALIST => "va_list",
        _ => "void",
    };
}

/// The BuiltinType whose name the span spells, -1 if none.
pub(package) const fn bt_of_name(src: str, s: tok::Span) i32 {
    let n = (s.end - s.start) as usize;
    for i in 0..BuiltinType::BT_COUNT as i32 {
        let lit = bt_name(i as BuiltinType);
        if lit.len() == n && src.slice(s.start as usize, s.end as usize) == lit {
            return i;
        }
    }
    return -1;
}

pub(package) struct TypePathData {
    pub(package) parts: NodeList,
    pub(package) args: NodeList,
    // The associated type bindings after the arguments (`Add<i32, Output = T>`) are rare: they live in
    // the module's `path_bindings` (`Ast::type_bindings`).
    // The index of the segment that names the path's declaration, written by the resolver: the
    // segments before it are a module path (`m::T`) or `Self` (`Self::Assoc`), the segments after
    // it name a member of it (`E::V` as a literal's target), which a type position rejects.
    pub(package) head: u32,
}
pub(package) struct IndirectTypeData {
    pub(package) ty: NodeId,
    pub(package) qualifier: TypeQualifier,
    // The source lifetime annotation on a NODE_REFERENCE_TYPE (`&'a T`) or NODE_SLICE_TYPE (`[]'a T`):
    // a NODE_LIFETIME node, or NODE_NONE when elided. Never set for pointers. Erased from the interned `Ty` -- the region
    // checker reads it from here.
    pub(package) lifetime: NodeId,
}
pub(package) struct ArrayTypeData {
    pub(package) element: NodeId,
    pub(package) length: NodeId,
}
pub(package) struct FunctionTypeData {
    pub(package) params: NodeList,
    pub(package) returns: NodeList,
    pub(package) is_move: bool,
}
/// `asm("tpl" : outs : ins : clobbers)`, GCC extended assembly passed through to the C compiler.
/// `outputs`/`inputs` hold FLAT PAIRS -- constraint literal, then its expression -- so an operand needs
/// no node kind of its own; `clobbers` holds bare string literals.
pub(package) struct AsmData {
    pub(package) template: NodeId,
    pub(package) outputs: NodeList,
    pub(package) inputs: NodeList,
    pub(package) clobbers: NodeList,
}
pub(package) struct BlockData {
    pub(package) statements: NodeList,
}
pub(package) struct LetData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) value: NodeId,
    pub(package) is_mutable: bool,
}
pub(package) const DEFER_ALWAYS: u8 = 0;
pub(package) const DEFER_OK: u8 = 1;
pub(package) const DEFER_ERR: u8 = 2;

pub(package) struct SingleData {
    pub(package) value: NodeId,
    /// NODE_EXPRESSION_STATEMENT: it ends in a written `;`, so it is no block's value.
    pub(package) semi: bool,
    /// NODE_DEFER: DEFER_ALWAYS (0), DEFER_OK (1), or DEFER_ERR (2).
    pub(package) mode: u8,
}
pub(package) struct VaOpData {
    pub(package) op: u8,
    pub(package) ap: NodeId,
    pub(package) extra: NodeId,
}
pub(package) struct ReturnData {
    pub(package) values: NodeList,
}
pub(package) struct IfData {
    pub(package) condition: NodeId,
    pub(package) then_branch: NodeId,
    pub(package) else_branch: NodeId,
}
pub(package) struct WhileData {
    pub(package) condition: NodeId,
    pub(package) body: NodeId,
    pub(package) is_do: bool,
    pub(package) label: tok::Span,
}
pub(package) struct ForData {
    pub(package) binding: NodeId,
    pub(package) iterable: NodeId,
    pub(package) body: NodeId,
    pub(package) label: tok::Span,
    // Set by the checker: the loop iterates an array by value and its elements own (the loop
    // consumes the array, see Lowerer::lower_for_indexed).
    pub(package) consumes: bool,
}
pub(package) struct FlowData {
    pub(package) value: NodeId,
    pub(package) label: tok::Span,
}
pub(package) struct UnaryData {
    pub(package) op: tt::TokenType,
    pub(package) operand: NodeId,
    pub(package) qualifier: TypeQualifier,
}
pub(package) struct BinaryData {
    pub(package) op: tt::TokenType,
    pub(package) left: NodeId,
    pub(package) right: NodeId,
}
pub(package) struct CallData {
    pub(package) callee: NodeId,
    pub(package) args: NodeList,
}
// mut_caps is a u32 mutated-capture bitmask (≤32 captures). u32 (not u64) is deliberate: it leaves
// ClosureData with no 8-aligned member, so NodeExt stays 4-aligned and needs no 8-byte padding.
// own_mut marks the OWNING captures the body mutates: the env owns them and the body mutates its own
// copy, unless the closure meets a plain `fn(..)` bound, which requires a closure that owns nothing.
// Then its owning captures are borrowed instead: the mutated ones join mut_caps (an implicit
// `&mut`), the others ref_caps (an implicit `&`).
pub(package) struct ClosureData {
    pub(package) params: NodeList,
    pub(package) returns: NodeList,
    pub(package) body: NodeId,
    pub(package) expr_body: bool,
    /// A block body without written results returns a value: its type is the body node's
    /// (`closure_body_ret`).
    pub(package) ret_infer: bool,
    pub(package) captures: NodeList,
    pub(package) mut_caps: u32,
    pub(package) ref_caps: u32,
    pub(package) own_mut: u32,
}
pub(package) struct IndexData {
    pub(package) object: NodeId,
    pub(package) index: NodeId,
}
// `targs`: the turbofish of a method call (`x.m::<T>(..)`), empty otherwise; a path keeps its
// turbofish in a NODE_GENERIC_SPECIALIZATION around the member.
pub(package) struct MemberData {
    pub(package) object: NodeId,
    pub(package) member: NodeId,
    pub(package) path: bool,
    pub(package) targs: NodeList,
}
pub(package) struct CastData {
    pub(package) expression: NodeId,
    pub(package) ty: NodeId,
    /// `x as? T`: the value as `Option<T>`, `None` when it does not match pattern type `T`.
    pub(package) checked: bool,
}
pub(package) struct SpecializationData {
    pub(package) expression: NodeId,
    pub(package) types: NodeList,
}
pub(package) struct MatchData {
    pub(package) value: NodeId,
    pub(package) arms: NodeList,
}
pub(package) struct MatchArmData {
    pub(package) pattern: NodeId,
    pub(package) guard: NodeId,
    pub(package) body: NodeId,
}
// One `select` arm, pre-desugar. `binding` is a value-less NODE_LET the parser builds for `v = ch.recv()`
// (NODE_NONE when the arm binds nothing) -- it exists at RESOLVE time so the body's uses of `v` bind to it,
// and desugar fills in its value. The operation is stored TAKEN APART (the `.recv()`/`.send()`/`timeout()`
// call node is dropped at parse time), so no pass has to re-derive it and no synthetic callee ever reaches
// the resolver; the formatter reprints the surface syntax from the pieces.
pub(package) struct SelectArmData {
    pub(package) binding: NodeId,
    pub(package) op: NodeId, // the channel (recv/send), the duration (timeout), NODE_NONE (default)
    pub(package) value: NodeId, // the sent expression (send), else NODE_NONE
    pub(package) body: NodeId,
    pub(package) kind: SelectArmKind,
}
pub(package) struct ArrayLiteralData {
    pub(package) elements: NodeList,
    // `[v; N]`: `elements` holds exactly the value and the count, rather than the elements themselves.
    // A flag rather than a node kind of its own, so every pass that just walks `elements` (the resolver,
    // const-eval) keeps working on both forms unchanged.
    pub(package) repeat: bool,
}
pub(package) struct StructInitializerData {
    pub(package) ty: NodeId,
    pub(package) fields: NodeList,
    pub(package) base: NodeId,
}
pub(package) struct FieldInitializerData {
    pub(package) name: NodeId,
    pub(package) value: NodeId,
}
pub(package) struct PatternData {
    pub(package) name: NodeId,
    pub(package) children: NodeList,
    /// A qualified variant's path (`Shape::Circle` in `Shape::Circle(r)`; `name` is its last
    /// segment), NODE_NONE for a bare one.
    pub(package) qual: NodeId,
}
pub(package) struct PatternRangeData {
    pub(package) start: NodeId,
    pub(package) end: NodeId,
    pub(package) inclusive: bool,
}

pub(package) struct PatternTypeData {
    pub(package) base: NodeId,
    pub(package) pattern: NodeId,
}

/// The payload of a node, by kind. A kind whose payload is larger than 20 bytes keeps it out of the
/// node, in the `ext` table of the node's arena (`NodeExt`), and the node holds its index.
pub(package) union NodeAs {
    pub(package) program: ProgramData,
    pub(package) name: NameData,
    pub(package) literal: LiteralData,
    pub(package) parameter: ParameterData,
    pub(package) field: FieldData,
    pub(package) variant: VariantData,
    pub(package) type_alias: TypeAliasData,
    pub(package) const_def: ConstData,
    pub(package) extern_block: ExternBlockData,
    pub(package) import_decl: ImportData,
    pub(package) where_predicate: WherePredicateData,
    pub(package) indirect_type: IndirectTypeData,
    pub(package) array_type: ArrayTypeData,
    pub(package) function_type: FunctionTypeData,
    pub(package) block: BlockData,
    pub(package) let_stmt: LetData,
    pub(package) single: SingleData,
    pub(package) va_op: VaOpData,
    pub(package) return_stmt: ReturnData,
    pub(package) if_stmt: IfData,
    pub(package) while_stmt: WhileData,
    pub(package) flow: FlowData,
    pub(package) unary: UnaryData,
    pub(package) binary: BinaryData,
    pub(package) call: CallData,
    pub(package) index: IndexData,
    pub(package) member: MemberData,
    pub(package) cast: CastData,
    pub(package) specialization: SpecializationData,
    pub(package) match_expr: MatchData,
    pub(package) match_arm: MatchArmData,
    pub(package) select_arm: SelectArmData,
    pub(package) array_literal: ArrayLiteralData,
    pub(package) struct_initializer: StructInitializerData,
    pub(package) field_initializer: FieldInitializerData,
    pub(package) pattern: PatternData,
    pub(package) pattern_range: PatternRangeData,
    pub(package) pattern_type: PatternTypeData,
    pub(package) type_path: TypePathData,
    pub(package) ext: ExtRef,
}

/// The inline part of a node whose payload lives in the arena's `ext` table: the payload's index,
/// and the declaration's name for a function, struct, enum, interface or generic parameter (a copy:
/// a scan by name reads the node alone). NODE_NONE for the kinds without a name.
@derive(Copy)
pub(package) struct ExtRef {
    pub(package) name: NodeId,
    pub(package) at: u32,
}

/// The payloads of the node kinds that keep them outside the node (`Ast::ext`): asm, function,
/// struct and enum, interface, extend, generic parameter, `for` and closure. Moving them
/// out keeps a node at 32 bytes; together they are about 1% of the nodes.
pub(package) union NodeExt {
    pub(package) asm_stmt: AsmData,
    pub(package) function: FunctionData,
    pub(package) aggregate: AggregateData,
    pub(package) interface_def: InterfaceData,
    pub(package) extend_def: ExtendData,
    pub(package) generic_param: GenericParamData,
    pub(package) for_stmt: ForData,
    pub(package) closure: ClosureData,
}

// The node kinds that keep their payload outside the node, as a table by kind: `Ast::ext` tests it on
// every read.
const EXT_KINDS: [bool; 128] = [
    [NodeKind::NODE_ASM as usize] = true,
    [NodeKind::NODE_FUNCTION as usize] = true,
    [NodeKind::NODE_STRUCT as usize] = true,
    [NodeKind::NODE_ENUM as usize] = true,
    [NodeKind::NODE_INTERFACE as usize] = true,
    [NodeKind::NODE_EXTEND as usize] = true,
    [NodeKind::NODE_GENERIC_PARAM as usize] = true,
    [NodeKind::NODE_FOR as usize] = true,
    [NodeKind::NODE_INLINE_FOR as usize] = true,
    [NodeKind::NODE_PARALLEL_FOR as usize] = true,
    [NodeKind::NODE_CLOSURE as usize] = true,
    [NodeKind::NODE_FORALL as usize] = true,
    [NodeKind::NODE_EXISTS as usize] = true,
    [NodeKind::NODE_FIELD_FOR as usize] = true,
];

/// Whether `name` is a compiler intrinsic no declaration defines (`dyn_cast`, `type_info`, `fields`,
/// `fields_of`, `variants`, `payloads`, `zeroed`, `dangling`): the type checker recognizes the unresolved name.
pub(package) const fn intrinsic_value_name(name: str) bool {
    return name == "dyn_cast" || name == "type_info" || name == "fields" || name == "fields_of" || name == "variants" || name == "payloads" || name == "zeroed" || name == "dangling";
}

/// The value a block whose last statement is `n` (node `id`) yields in value position: the
/// expression of an expression statement without `;`, a block, or an `if` with an `else`; NODE_NONE
/// for any other.
pub(package) const fn tail_value(n: &Node, id: NodeId) NodeId {
    if n.kind == NodeKind::NODE_EXPRESSION_STATEMENT {
        return pick(n.as_single().semi, NODE_NONE, n.as_data.single.value);
    }
    if n.kind == NodeKind::NODE_BLOCK || n.kind == NodeKind::NODE_IF && n.as_data.if_stmt.else_branch != NODE_NONE {
        return id;
    }
    return NODE_NONE;
}

/// `fmt -s`: a text of a function body: a `let` annotation (`SIMP_LET`, `node` the let), or a turbofish
/// list on a path's object (`SIMP_OBJECT`, `node` the member), on a callee (`SIMP_CALLEE`, `node` the
/// call) or on a member (`SIMP_TARGS`, `node` the member); [start, end) in the source. `old` holds the
/// field a check without the text replaced; `ok` is set when the body checks with every node typed as
/// before without it.
@derive(Copy, Persist)
pub(package) struct SimpCand {
    pub(package) kind: u8,
    pub(package) node: NodeId,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) old: u32,
    pub(package) ok: bool,
}
pub(package) const SIMP_LET: u8 = 0;
pub(package) const SIMP_OBJECT: u8 = 1;
pub(package) const SIMP_CALLEE: u8 = 2;
pub(package) const SIMP_TARGS: u8 = 3;

/// Whether a node of kind `k` keeps its payload outside itself (`NodeExt`).
@always_inline
pub(package) const fn ext_kind(k: NodeKind) bool {
    return EXT_KINDS[k as usize];
}

@derive(Copy)
pub(package) struct Node {
    pub(package) kind: NodeKind,
    pub(package) span: tok::Span,
    pub(package) as_data: NodeAs,
}

extend Node {
    /// A reference type node or a borrowed `dyn` (`&'a dyn I`, whose object holds only borrows that
    /// outlive `'a`): its lifetime is `indirect_type.lifetime`, its pointee `indirect_type.ty`.
    pub(package) const fn is_ref_type(self: &Self) bool {
        return self.kind == NodeKind::NODE_REFERENCE_TYPE || self.kind == NodeKind::NODE_DYN_TYPE && self.as_indirect_type().qualifier != TypeQualifier::TYPE_QUAL_NONE;
    }

    /// A type node with a lifetime position in `indirect_type.lifetime`: a reference, a borrowed
    /// `dyn` or a slice.
    pub(package) const fn has_lt_slot(self: &Self) bool {
        return self.is_ref_type() || self.kind == NodeKind::NODE_SLICE_TYPE;
    }

    @always_inline
    pub(package) const fn as_member(self: &Self) MemberData {
        if self.kind != NodeKind::NODE_MEMBER {
            panic("Node::as_member: wrong node kind");
        }
        return unsafe self.as_data.member;
    }

    @always_inline
    pub(package) const fn as_name(self: &Self) NameData {
        if self.kind != NodeKind::NODE_IDENTIFIER && self.kind != NodeKind::NODE_LIFETIME && self.kind != NodeKind::NODE_BOOL_TYPE {
            panic("Node::as_name: wrong node kind");
        }
        return unsafe self.as_data.name;
    }

    @always_inline
    pub(package) const fn as_unary(self: &Self) UnaryData {
        if self.kind != NodeKind::NODE_UNARY {
            panic("Node::as_unary: wrong node kind");
        }
        return unsafe self.as_data.unary;
    }

    @always_inline
    pub(package) const fn as_binary(self: &Self) BinaryData {
        if self.kind != NodeKind::NODE_BINARY && self.kind != NodeKind::NODE_ASSIGNMENT && self.kind != NodeKind::NODE_STATIC_ASSERT {
            panic("Node::as_binary: wrong node kind");
        }
        return unsafe self.as_data.binary;
    }

    @always_inline
    pub(package) const fn as_literal(self: &Self) LiteralData {
        if self.kind != NodeKind::NODE_LITERAL {
            panic("Node::as_literal: wrong node kind");
        }
        return unsafe self.as_data.literal;
    }

    @always_inline
    pub(package) const fn as_const_def(self: &Self) ConstData {
        if self.kind != NodeKind::NODE_CONST {
            panic("Node::as_const_def: wrong node kind");
        }
        return unsafe self.as_data.const_def;
    }

    @always_inline
    pub(package) const fn as_indirect_type(self: &Self) IndirectTypeData {
        if self.kind != NodeKind::NODE_POINTER_TYPE && self.kind != NodeKind::NODE_REFERENCE_TYPE && self.kind != NodeKind::NODE_SLICE_TYPE && self.kind != NodeKind::NODE_DYN_TYPE {
            panic("Node::as_indirect_type: wrong node kind");
        }
        return unsafe self.as_data.indirect_type;
    }

    @always_inline
    pub(package) const fn as_pattern_range(self: &Self) PatternRangeData {
        if self.kind != NodeKind::NODE_RANGE && self.kind != NodeKind::NODE_PATTERN_RANGE {
            panic("Node::as_pattern_range: wrong node kind");
        }
        return unsafe self.as_data.pattern_range;
    }

    @always_inline
    pub(package) const fn as_fn_type(self: &Self) FunctionTypeData {
        if self.kind != NodeKind::NODE_FUNCTION_TYPE {
            panic("Node::as_fn_type: wrong node kind");
        }
        return unsafe self.as_data.function_type;
    }

    @always_inline
    pub(package) const fn as_let(self: &Self) LetData {
        if self.kind != NodeKind::NODE_LET {
            panic("Node::as_let: wrong node kind");
        }
        return unsafe self.as_data.let_stmt;
    }

    @always_inline
    pub(package) const fn as_variant(self: &Self) VariantData {
        if self.kind != NodeKind::NODE_VARIANT {
            panic("Node::as_variant: wrong node kind");
        }
        return unsafe self.as_data.variant;
    }

    @always_inline
    pub(package) const fn as_while(self: &Self) WhileData {
        if self.kind != NodeKind::NODE_WHILE {
            panic("Node::as_while: wrong node kind");
        }
        return unsafe self.as_data.while_stmt;
    }

    @always_inline
    pub(package) const fn as_array_literal(self: &Self) ArrayLiteralData {
        if self.kind != NodeKind::NODE_ARRAY_LITERAL && self.kind != NodeKind::NODE_TUPLE && self.kind != NodeKind::NODE_TUPLE_TYPE {
            panic("Node::as_array_literal: wrong node kind");
        }
        return unsafe self.as_data.array_literal;
    }

    @always_inline
    pub(package) const fn as_parameter(self: &Self) ParameterData {
        if self.kind != NodeKind::NODE_PARAMETER {
            panic("Node::as_parameter: wrong node kind");
        }
        return unsafe self.as_data.parameter;
    }

    @always_inline
    pub(package) const fn as_single(self: &Self) SingleData {
        if self.kind != NodeKind::NODE_DEFER && self.kind != NodeKind::NODE_EXPRESSION_STATEMENT && self.kind != NodeKind::NODE_FIELD_NAME && self.kind != NodeKind::NODE_FIELD_TYPE && self.kind != NodeKind::NODE_LAUNCH && self.kind != NodeKind::NODE_OLD && self.kind != NodeKind::NODE_PATTERN_LITERAL {
            panic("Node::as_single: wrong node kind");
        }
        return unsafe self.as_data.single;
    }

    @always_inline
    pub(package) const fn as_import(self: &Self) ImportData {
        if self.kind != NodeKind::NODE_IMPORT {
            panic("Node::as_import: wrong node kind");
        }
        return unsafe self.as_data.import_decl;
    }

    @always_inline
    pub(package) const fn as_cast(self: &Self) CastData {
        if self.kind != NodeKind::NODE_CAST {
            panic("Node::as_cast: wrong node kind");
        }
        return unsafe self.as_data.cast;
    }

    @always_inline
    pub(package) const fn as_select_arm(self: &Self) SelectArmData {
        if self.kind != NodeKind::NODE_SELECT_ARM {
            panic("Node::as_select_arm: wrong node kind");
        }
        return unsafe self.as_data.select_arm;
    }
}

pub(package) type TypeId = u32;
pub(package) const TYPE_NONE: TypeId = 0;
/// The type of every construct the checker rejected: seeded right after the builtins, never
/// equal to TYPE_NONE ("no type yet", "no expectation"). Compatibility and inference accept it
/// silently, and a type built over it is itself TYPE_ERROR, so one diagnostic stands for one
/// root error. It exists only in a module whose check reported an error.
pub(package) const TYPE_ERROR: TypeId = BuiltinType::BT_COUNT as TypeId + 1;

/// Whether instance-table record `it` holds TYPE_ERROR (an instance, dyn or signature over a
/// rejected type is itself rejected).
pub(package) const fn rec_has_error(it: &TyInstance) bool {
    for j in 0..it.n {
        if it.args[j] == TYPE_ERROR {
            return true;
        }
    }
    return false;
}

pub(package) enum BuiltinType {
    BT_BOOL,
    BT_CHAR,
    BT_I8,
    BT_I16,
    BT_I32,
    BT_I64,
    BT_ISIZE,
    BT_U8,
    BT_U16,
    BT_U32,
    BT_U64,
    BT_USIZE,
    BT_F32,
    BT_F64,
    BT_C32,
    BT_C64,
    // The exact integers of specifications (`int`, and `nat` at least 0): only ghost code names them.
    BT_INT,
    BT_NAT,
    BT_VALIST,
    BT_VOID,
    BT_COUNT,
}

pub(package) enum TypeKind {
    TYPE_ERROR,
    TYPE_BUILTIN,
    TYPE_POINTER,
    TYPE_REFERENCE,
    TYPE_SLICE,
    TYPE_ARRAY,
    TYPE_FUNCTION,
    TYPE_STRUCT,
    TYPE_ENUM,
    TYPE_GENERIC,
    TYPE_INSTANCE,
    TYPE_OPAQUE,
    TYPE_DYN,
    TYPE_NEVER,
    /// A const-generic argument value: `as_data.value` of the integer type in `qualifier` (`Ty::cbt`),
    /// an enum-typed parameter's discriminant as i32.
    TYPE_CONST,
    /// A const-generic argument written as an EXPRESSION over the enclosing generic's own parameters
    /// (`UInt<{BITS * 2}>`). It cannot be a value yet -- those parameters are unbound where it is written --
    /// so it carries the expression (`module` + `as_data.decl`) until substitution folds it to a TYPE_CONST.
    /// Never concrete, so no instance is ever emitted while one is still in the arguments.
    TYPE_CONST_EXPR,
    /// `f.value` inside `inline for f in fields(&v)`: the I-th field of `owner`, where I is the
    /// iteration the emitted copy belongs to. Symbolic like TYPE_CONST_EXPR -- it names a type the
    /// enclosing generic cannot know yet; substitution plus the emitter's current-field state
    /// normalize it to the field's concrete type, one copy at a time. Never concrete.
    TYPE_FIELD_PROJECTION,
    /// An associated type of a type that is not known yet: `T::Output` for `T: Add<i32>`, or
    /// `Self::Output` in the interface declaring it. `as_data.inst` names an instance record whose
    /// `module`/`decl` are the interface's associated type declaration (`type Output;`) and whose
    /// arguments are the projected type (`Self`) and then the interface's arguments. Substitution
    /// resolves it to the conformance's `type Output = ..` once `Self` is known (`Package::assoc_of`).
    /// Never concrete.
    TYPE_ASSOC,
    /// `Simd<T, N>`, the prelude vector (`std/simd.spc`): `as_data.arr` holds the lane type and the
    /// lane count's type (a `usize` TYPE_CONST once known), qualifier ARR_SYM (`Ty::arr_like`).
    TYPE_SIMD,
    /// `Mask<N>`, the prelude lane mask: as TYPE_SIMD with lane type `bool`.
    TYPE_MASK,
    /// The pattern of a pattern type (`TQ_PAT`), never the type of a value: `qualifier` PK_RANGE or
    /// PK_VARIANT. A range's `as_data.arr.elem` is its low bound and `len` its high bound, inclusive
    /// unless PK_HI_EXCL: a TYPE_CONST of the base, a const parameter or a const expression, TYPE_NONE
    /// when open. A variant's `elem` is its index as an i32 TYPE_CONST.
    TYPE_PATTERN,
}

/// A const-generic expression in canonical form: `k + sum(c_i * P_i)`. Linear is exactly the closed set
/// for widths -- `+`, `-` and scaling by a constant stay inside it, `N * N` does not -- and comparing
/// these instead of the expressions as WRITTEN is what makes two spellings of one width the same type.
/// The constant and the coefficients are exact (i128), so a form over a u64 parameter holds u64
/// constants (`{u64::MAX - N}`); its value is computed exactly and must fit `ty` and then `to`.
pub(package) struct ConstLin {
    pub(package) k: i128,
    pub(package) n: i32,
    pub(package) p: [DefId; 4],
    pub(package) c: [i128; 4],
    /// Floor divisor applied to the WHOLE form, last: value = (k + sum) / div. 0 or 1 = none. What
    /// admits `{(BITS + 7) / 8}` -- the byte count every serialization API is generic over -- into
    /// canonical form; a divided form composes with nothing further (scaling or adding to it would
    /// need distribution floor division does not grant), so every combinator below refuses one.
    pub(package) div: i128,
    /// The integer type the form computes in: its parameters' and named constants' types joined by
    /// widening (a literal takes it). Composing a bound form's terms in takes that form's type.
    pub(package) ty: BuiltinType,
    /// The type of the value where the form stands: the declared type of the parameter it is an
    /// argument of (`ty`, a type `ty` widens to, or, where inference binds a parameter through a
    /// form, a narrower one), `ty` for an array length.
    pub(package) to: BuiltinType,
}

extend ConstLin {
    /// The empty form (the constant 0) computing in `ty`.
    pub(package) const fn new(ty: BuiltinType) ConstLin {
        return ConstLin { k: i128::zero(), n: 0, div: i128::zero(), ty: ty, to: ty };
    }

    pub(package) const fn div_of(self: &Self) i128 {
        let one = i128::one();
        if self.div <= one {
            return one;
        }
        return self.div;
    }

    pub(package) const fn is_concrete(self: &Self) bool {
        for i in 0..self.n {
            if !self.c[i as usize].is_zero() {
                return false;
            }
        }
        return true;
    }

    /// The exact value of a parameter-free form: the constant term through the floor divisor.
    pub(package) fn value(self: &Self) i128 {
        return self.floor_of(self.k);
    }

    /// `sum` (the constant plus every term at its value) through the floor divisor.
    pub(package) fn floor_of(self: &Self, sum: i128) i128 {
        let d = self.div_of();
        if d == i128::one() {
            return sum;
        }
        return sum.div_euclid(&d);
    }

    /// The value of the form whose constant and terms sum to `sum`, into `out`: false when it lies
    /// outside `ty` or `to` (usize and isize are 32-bit under `ptr32`).
    pub(package) fn finish(self: &Self, sum: i128, ptr32: bool, out: &mut i128) bool {
        let v = self.floor_of(sum);
        if !bt_holds(self.ty, v, ptr32) || !bt_holds(self.to, v, ptr32) {
            return false;
        }
        *out = v;
        return true;
    }

    pub(package) fn add_term(self: &mut Self, d: DefId, coeff: i128) bool {
        if coeff.is_zero() {
            return true;
        }
        if self.div_of() != i128::one() {
            return false; // a term added AFTER the floor divisor would be divided; it was not written so
        }
        for i in 0..self.n {
            if self.p[i as usize].module == d.module && self.p[i as usize].node == d.node {
                let mut sum = self.c[i as usize];
                if !lin_acc(&mut sum, i128::one(), coeff) {
                    return false;
                }
                self.c[i as usize] = sum;
                return true;
            }
        }
        if self.n >= 4 {
            return false;
        }
        self.p[self.n as usize] = d;
        self.c[self.n as usize] = coeff;
        self.n = self.n + 1;
        return true;
    }

    /// Add `f` times this form to `out`; false when a coefficient leaves i128 or a divisor is involved.
    pub(package) fn scale(self: &Self, f: i128, out: &mut ConstLin) bool {
        if self.div_of() != i128::one() || out.div_of() != i128::one() {
            return false; // scaling does not distribute over the floor divisor
        }
        if !lin_acc(&mut out.k, self.k, f) {
            return false;
        }
        for i in 0..self.n {
            let mut cf = i128::zero();
            if !lin_acc(&mut cf, self.c[i as usize], f) || !out.add_term(self.p[i as usize], cf) {
                return false;
            }
        }
        return true;
    }
}

/// A step a written const-generic expression computes over generic parameters that its canonical
/// form drops: `{N * 2 - N}` is the form `N`, and its `N * 2` still has to fit the expression's type
/// under every instantiation, as it does at run time. `div` 0: the value of `lin` must fit `lin.ty`
/// and `lin.to`. Else `lin` is the dividend of a `/` by `div`, which the form floors: the quotient
/// the written `/` truncates is that floor only for a dividend that is not negative or that `div`
/// divides. `root` marks the whole expression (the type that holds it is checked too), `canon` a
/// step that has no written text of its own (an alias argument), spelled from `lin`. `key` is the
/// node the step was recorded for, the deduplication key, and `owner` the declaration node of the
/// item whose instantiations bind its parameters. `idx` marks a constant index into an array whose
/// length is symbolic: `lin` is the length and `div` the index, which must be below it.
pub(package) struct ConstStep {
    pub(package) lin: ConstLin,
    pub(package) div: i128,
    pub(package) key: NodeId,
    pub(package) owner: NodeId,
    pub(package) module: ModuleId, // the module `span` indexes
    pub(package) span: tok::Span,
    pub(package) root: bool,
    pub(package) canon: bool,
    pub(package) idx: bool,
}

extend ConstStep {
    /// Whether the step holds when its constant and terms sum to `sum` (usize and isize are 32-bit
    /// under `ptr32`).
    pub(package) fn holds(self: &Self, sum: i128, ptr32: bool) bool {
        if self.idx {
            // A length outside its types is the length's own step.
            let mut n = i128::zero();
            return !self.lin.finish(sum, ptr32, &mut n) || self.div < n;
        }
        if self.div.is_zero() {
            let mut v = i128::zero();
            return self.lin.finish(sum, ptr32, &mut v);
        }
        return !sum.is_negative() || sum.rem_euclid(&self.div).is_zero();
    }

    pub(package) const fn same(self: &Self, o: &ConstStep) bool {
        return self.key == o.key && self.owner == o.owner && self.div == o.div && self.module == o.module && self.span.start == o.span.start && self.span.end == o.span.end && self.root == o.root && self.canon == o.canon && self.idx == o.idx && const_lin_eq(
            &self.lin,
            &o.lin,
        );
    }
}

/// `*acc + c * x` into `acc`; false when a step leaves i128 (no 64-bit value is that far out).
pub(package) fn lin_acc(acc: &mut i128, c: i128, x: i128) bool {
    if let Some(p) = c.checked_mul(&x) {
        if let Some(s) = acc.checked_add(&p) {
            *acc = s;
            return true;
        }
    }
    return false;
}

/// The constant bounds of range pattern `p` of `a` (a TYPE_PATTERN), inclusive; `has_lo` and `has_hi`
/// false at an open end. False for a variant or a symbolic bound.
pub(package) fn pat_range(a: &Ast, p: TypeId, lo: &mut i128, hi: &mut i128, has_lo: &mut bool, has_hi: &mut bool) bool {
    let y = *a.type_at(p);
    if y.kind != TypeKind::TYPE_PATTERN || (y.qualifier & PK_VARIANT) != 0 {
        return false;
    }
    *has_lo = y.as_data.arr.elem != TYPE_NONE;
    *has_hi = y.as_data.arr.len != TYPE_NONE;
    if *has_lo {
        let l = *a.type_at(y.as_data.arr.elem);
        if l.kind != TypeKind::TYPE_CONST {
            return false;
        }
        *lo = l.cval();
    }
    if *has_hi {
        let h = *a.type_at(y.as_data.arr.len);
        if h.kind != TypeKind::TYPE_CONST {
            return false;
        }
        *hi = h.cval();
        if (y.qualifier & PK_HI_EXCL) != 0 {
            *hi = *hi - i128::one();
        }
    }
    return true;
}

/// The inclusive greatest value of range pattern record `p` whose greatest bound substitution made
/// constant `hy` while it was exclusive (`0..N` with `N` 4): the bound to intern in its place, then the
/// record without PK_HI_EXCL. None when `p` keeps it (another bound, or `0..0`, which has no value).
pub(package) const fn pat_hi_incl(p: &Ty, hy: &Ty, ptr32: bool) Option<i128> {
    if (p.qualifier & (PK_HI_EXCL | PK_VARIANT)) != PK_HI_EXCL || hy.kind != TypeKind::TYPE_CONST {
        return None;
    }
    let v = hy.cval() - i128::one();
    return if bt_holds(hy.cbt(), v, ptr32) {
        Some(v)
    } else {
        None
    };
}

/// A value of integer type `bt` outside range pattern `p` of `a`, a niche's `none` (usize and isize
/// 32-bit under `ptr32`): 0, else the value above the range, else the one below. False when the range
/// covers the type or a bound is symbolic.
pub(package) fn pat_free(a: &Ast, p: TypeId, bt: BuiltinType, ptr32: bool, out: &mut i128) bool {
    let mut lo = i128::zero();
    let mut hi = i128::zero();
    let mut has_lo = false;
    let mut has_hi = false;
    if !pat_range(a, p, &mut lo, &mut hi, &mut has_lo, &mut has_hi) {
        return false;
    }
    return range_free(lo, hi, has_lo, has_hi, bt, ptr32, out);
}

/// `pat_free` of the inclusive range `lo..=hi` (each end open unless `has_lo`, `has_hi`).
pub(package) const fn range_free(
    lo: i128,
    hi: i128,
    has_lo: bool,
    has_hi: bool,
    bt: BuiltinType,
    ptr32: bool,
    out: &mut i128,
) bool {
    let zero = i128::zero();
    if (has_lo && zero < lo || has_hi && hi < zero) && bt_holds(bt, zero, ptr32) {
        *out = zero;
        return true;
    }
    if has_hi && bt_holds(bt, hi + i128::one(), ptr32) {
        *out = hi + i128::one();
        return true;
    }
    if has_lo && bt_holds(bt, lo - i128::one(), ptr32) {
        *out = lo - i128::one();
        return true;
    }
    return false;
}

/// The exact value of two's complement pattern `bits` read as integer type `bt`: zero-extended for an unsigned
/// type, sign-extended for any other.
pub(package) const fn cval_exact(bits: i64, bt: BuiltinType) i128 {
    if bt_is_unsigned(bt) {
        let mut r = i128::zero();
        r.set_limb(0, bits as u64);
        return r;
    }
    return i128::from_i64(bits);
}

/// The 64-bit two's complement pattern of `v` (a value some 64-bit integer type holds).
pub(package) const fn cval_bits(v: i128) i64 {
    return v.limb(0) as i64;
}

/// Array length `v` as an element count; -1 outside 0..=4294967295.
pub(package) const fn len_count(v: i128) i64 {
    if v.is_negative() || v.limb(1) != 0 || v.limb(0) > 0xFFFFFFFFu64 {
        return -1;
    }
    return v.limb(0) as i64;
}

/// Whether `bt` is an unsigned integer type (`u8` to `usize`).
pub(package) const fn bt_is_unsigned(bt: BuiltinType) bool {
    return bt as u8 >= BuiltinType::BT_U8 as u8 && bt as u8 <= BuiltinType::BT_USIZE as u8;
}

/// The width of integer type `bt` in bits (usize and isize 32 under `ptr32`); 0 for any other type.
pub(package) const fn bt_int_width(bt: BuiltinType, ptr32: bool) u32 {
    return switch bt {
        BT_I8 | BT_U8 => 8,
        BT_I16 | BT_U16 => 16,
        BT_I32 | BT_U32 => 32,
        BT_I64 | BT_U64 => 64,
        BT_ISIZE | BT_USIZE => pick(ptr32, 32u32, 64u32),
        _ => 0,
    };
}

/// The width in bits of SIMD lane type `bt` (`i8` to `u64` without `isize`/`usize`, `f32`, `f64`);
/// 0 for any other type.
pub(package) const fn bt_lane_bits(bt: BuiltinType) u32 {
    return switch bt {
        BT_ISIZE | BT_USIZE => 0,
        BT_F32 => 32,
        BT_F64 => 64,
        _ => bt_int_width(bt, false),
    };
}

/// The error for vector type `Simd<T, n>` whose lane type is builtin `bt` (BT_COUNT: not a builtin)
/// spelled `tname`, or for `Mask<n>` (`mask`), with a suggestion after a line break; empty when the
/// type is valid: a lane type of `bt_lane_bits`, a power-of-two count from 2 to 64, 512 bits at most.
pub(package) fn vec_err(mask: bool, bt: BuiltinType, tname: str, n: u64) String {
    let lb = pick(bt == BuiltinType::BT_COUNT, 0u32, bt_lane_bits(bt));
    let pow2 = n >= 2 && n <= 64 && (n & n - 1) == 0;
    if pow2 && (mask || lb != 0 && n * lb as u64 <= 512) {
        return String::new();
    }
    if !mask && lb == 0 {
        let help = switch bt {
            BT_USIZE => "; use `u32` or `u64`",
            BT_ISIZE => "; use `i32` or `i64`",
            BT_CHAR => "; use `u8`",
            BT_BOOL => "; use `Mask<N>`",
            _ => "",
        };
        return format("`{}` cannot be a SIMD lane type{}", tname, help);
    }
    let ty = if mask {
        format("Mask<{}>", n)
    } else {
        format("Simd<{}, {}>", tname, n)
    };
    if !pow2 {
        return format("`{}` needs a power-of-two lane count (2, 4, 8, 16, 32, or 64)", ty.as_str());
    }
    return format(
        "`{}` is {} bits wide; the limit is 512 bits\nuse `Simd<{}, {}>`",
        ty.as_str(),
        n * lb as u64,
        tname,
        512 / lb,
    );
}

/// Whether `bt` is `int` or `nat`: the ghost integers, which have no bounds.
pub(package) const fn bt_unbounded(bt: BuiltinType) bool {
    return bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT;
}

/// Whether integer type `bt` holds `v` (usize and isize are 32-bit under `ptr32`); false for any
/// other type.
pub(package) const fn bt_holds(bt: BuiltinType, v: i128, ptr32: bool) bool {
    if bt_unbounded(bt) {
        return bt == BuiltinType::BT_INT || !v.is_negative();
    }
    let w = bt_int_width(bt, ptr32);
    if w == 0 {
        return false;
    }
    if bt_is_unsigned(bt) {
        return !v.is_negative() && v.limb(1) == 0 && (w == 64 || v.limb(0) >> w as u64 == 0);
    }
    // Signed: the high limb is the low limb's sign extension (the value fits i64), and below 64
    // bits the low limb sign-extends from bit w - 1.
    let lo = v.limb(0) as i64;
    if v.limb(1) != (lo >> 63) as u64 {
        return false;
    }
    let sh = (64 - w) as i64;
    return lo << sh >> sh == lo;
}

/// The least and the greatest value of integer type `bt` (usize and isize are 32-bit under `ptr32`);
/// for `int` and `nat`, which have no bounds, those of `i128` (`nat` from 0).
pub(package) const fn bt_range(bt: BuiltinType, ptr32: bool, lo: &mut i128, hi: &mut i128) {
    if bt_unbounded(bt) {
        *hi = i128::max();
        *lo = if bt == BuiltinType::BT_INT {
            i128::min()
        } else {
            i128::zero()
        };
        return;
    }
    let w = bt_int_width(bt, ptr32) as u64;
    if bt_is_unsigned(bt) {
        let mut m = i128::zero();
        if w == 64 {
            m.set_limb(0, 0xFFFFFFFFFFFFFFFFu64);
        } else {
            m.set_limb(0, (1u64 << w) - 1);
        }
        *lo = i128::zero();
        *hi = m;
        return;
    }
    let top = if w == 64 {
        0x7FFFFFFFFFFFFFFFi64
    } else {
        (1i64 << (w - 1) as i64) - 1
    };
    *lo = i128::from_i64(-top - 1);
    *hi = i128::from_i64(top);
}

/// How one argument that an extend's target writes binds the extend's generic parameters.
pub(package) const XA_FIXED: u8 = 0; // names none of them: the instance's argument must be this type
pub(package) const XA_PARAM: u8 = 1; // a bare parameter: it takes the instance's argument
pub(package) const XA_FORM: u8 = 2; // `{c * N + k}` of one const parameter N: N = (argument - k) / c, exactly
pub(package) const XA_BAD: u8 = 3; // anything else: a parameter inside another type, or a form of several

/// One argument of an extend's target: `kind` is an XA_* value, `par` the position of the parameter
/// a PARAM or FORM argument names among the extend's generics, and `c * par + k` a FORM's value.
pub(package) struct XArg {
    pub(package) c: i128,
    pub(package) k: i128,
    pub(package) par: u32,
    pub(package) kind: u8,
}

/// Classify argument type `t` (read through `a`) of the target of an extend whose generic parameters
/// are the nodes `gens` of module `m` (listed through `ea`).
pub(package) fn xarg_of(a: &Ast, t: TypeId, ea: &Ast, m: ModuleId, gens: NodeList) XArg {
    let mut x = XArg { c: i128::one(), k: i128::zero(), par: 0, kind: XA_BAD };
    if a.type_concrete(t) {
        x.kind = XA_FIXED;
        return x;
    }
    let y = *a.type_at(t);
    let mut d = DefId { module: y.module, node: y.as_data.decl };
    if y.kind == TypeKind::TYPE_CONST_EXPR {
        let l = a.const_lin_at(y.as_data.inst);
        if l.div_of() != i128::one() {
            return x;
        }
        let mut hit: i32 = -1;
        for i in 0..l.n {
            if !l.c[i as usize].is_zero() {
                if hit >= 0 {
                    return x;
                }
                hit = i;
            }
        }
        if hit < 0 {
            return x;
        }
        d = l.p[hit as usize];
        x.c = l.c[hit as usize];
        x.k = l.k;
    } else if y.kind != TypeKind::TYPE_GENERIC {
        return x;
    }
    for i in 0..gens.len {
        if d.module == m && ea.list(gens)[i as usize] == d.node {
            x.par = i;
            x.kind = pick(y.kind == TypeKind::TYPE_GENERIC, XA_PARAM, XA_FORM);
            return x;
        }
    }
    return x;
}

/// The value of FORM argument `x`'s parameter that makes the form equal `v`, into `out`: false when
/// no integer does, or when type `bt` does not hold it (usize and isize are 32-bit under `ptr32`).
pub(package) fn xarg_solve(x: &XArg, v: i128, bt: BuiltinType, ptr32: bool, out: &mut i128) bool {
    let mut d = v;
    if !lin_acc(&mut d, i128::from_i64(-1), x.k) {
        return false;
    }
    let mut r = i128::zero();
    let q = d.divmod(&x.c, &mut r);
    if !r.is_zero() || !bt_holds(bt, q, ptr32) {
        return false;
    }
    *out = q;
    return true;
}

// `n / d` rounded toward negative infinity (`d` nonzero).
fn w_floor_div(n: Int<256>, d: Int<256>) Int<256> {
    let mut r = Int::<256>::zero();
    let q = n.divmod(&d, &mut r);
    if !r.is_zero() && r.is_negative() != d.is_negative() {
        return q - Int::<256>::one();
    }
    return q;
}

// `n / d` rounded toward positive infinity (`d` nonzero).
fn w_ceil_div(n: Int<256>, d: Int<256>) Int<256> {
    return w_floor_div(n.wrapping_neg(), d).wrapping_neg();
}

// `n` modulo positive `m`, in `[0, m)`.
fn w_mod(n: Int<256>, m: Int<256>) Int<256> {
    return n - m * w_floor_div(n, m);
}

// The greatest common divisor of nonnegative `a` and `b`. Euclid's remainders at least halve every two
// steps, so 512 steps cover every 256-bit pair.
fn w_gcd(a: Int<256>, b: Int<256>) Int<256> {
    let mut x = a;
    let mut y = b;
    for _ in 0..512 {
        if y.is_zero() {
            return x;
        }
        let r = w_mod(x, y);
        x = y;
        y = r;
    }
    panic("w_gcd: Euclid's algorithm did not end");
}

// The inverse of `a` modulo `m` (`a` and `m` coprime, `m` > 1): extended Euclid, bounded as `w_gcd`.
fn w_inv(a: Int<256>, m: Int<256>) Int<256> {
    let mut r0 = m;
    let mut r1 = w_mod(a, m);
    let mut t0 = Int::<256>::zero();
    let mut t1 = Int::<256>::one();
    for _ in 0..512 {
        if r1.is_zero() {
            return w_mod(t0, m);
        }
        let q = w_floor_div(r0, r1);
        let r2 = r0 - q * r1;
        let t2 = t0 - q * t1;
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    panic("w_inv: extended Euclid did not end");
}

// The least and the greatest value in `[vlo, vhi]` that FORM argument `x` takes over every value of its
// parameter's type `bt`, into `lo` and `hi`: false when it takes none there.
fn xarg_image(
    x: &XArg,
    bt: BuiltinType,
    ptr32: bool,
    vlo: Int<256>,
    vhi: Int<256>,
    lo: &mut Int<256>,
    hi: &mut Int<256>,
) bool {
    let mut al = i128::zero();
    let mut ah = i128::zero();
    bt_range(bt, ptr32, &mut al, &mut ah);
    let c = Int::<256>::widen(&x.c);
    let k = Int::<256>::widen(&x.k);
    // `c * a + k` in `[vlo, vhi]` bounds `a` by the quotients of the range ends, swapped for a
    // negative `c`.
    let neg = c.is_negative();
    let mut amin = Int::<256>::widen(&al);
    let mut amax = Int::<256>::widen(&ah);
    let bmin = w_ceil_div(pick(neg, vhi, vlo) - k, c);
    let bmax = w_floor_div(pick(neg, vlo, vhi) - k, c);
    if bmin > amin {
        amin = bmin;
    }
    if bmax < amax {
        amax = bmax;
    }
    if amin > amax {
        return false;
    }
    let e1 = c * amin + k;
    let e2 = c * amax + k;
    *lo = pick(neg, e2, e1);
    *hi = pick(neg, e1, e2);
    return true;
}

/// Whether FORM arguments `x1` (its parameter of type `bt1`) and `x2` (`bt2`) of one argument
/// position take a common value of the position's type `vbt`: `c1 * a + k1 == c2 * b + k2` for an `a`
/// of `bt1` and a `b` of `bt2`. Each form takes, in the range it covers, exactly the values congruent
/// to its `k` modulo `|c|`; two such progressions meet in their common range when the Chinese
/// remainder theorem's least solution there exists.
pub(package) fn xarg_forms_meet(x1: &XArg, bt1: BuiltinType, x2: &XArg, bt2: BuiltinType, vbt: BuiltinType, ptr32: bool) bool {
    let mut vl = i128::zero();
    let mut vh = i128::zero();
    bt_range(vbt, ptr32, &mut vl, &mut vh);
    let vlo = Int::<256>::widen(&vl);
    let vhi = Int::<256>::widen(&vh);
    let mut l1 = Int::<256>::zero();
    let mut h1 = Int::<256>::zero();
    let mut l2 = Int::<256>::zero();
    let mut h2 = Int::<256>::zero();
    if !xarg_image(x1, bt1, ptr32, vlo, vhi, &mut l1, &mut h1) {
        return false;
    }
    if !xarg_image(x2, bt2, ptr32, vlo, vhi, &mut l2, &mut h2) {
        return false;
    }
    let lo = pick(l1 > l2, l1, l2);
    let hi = pick(h1 < h2, h1, h2);
    if lo > hi {
        return false;
    }
    let s1 = Int::<256>::widen(&x1.c).abs();
    let s2 = Int::<256>::widen(&x2.c).abs();
    let k1 = Int::<256>::widen(&x1.k);
    let d = Int::<256>::widen(&x2.k) - k1;
    let g = w_gcd(s1, s2);
    if !w_mod(d, g).is_zero() {
        return false;
    }
    // The common values are `v + l * t`: `v` solves `(s1 / g) * t == d / g` modulo `m2`.
    let m2 = s2 / g;
    let mut t = Int::<256>::zero();
    if m2 > Int::<256>::one() {
        t = w_mod(w_mod(d / g, m2) * w_inv(s1 / g, m2), m2);
    }
    let v = k1 + s1 * t;
    let l = s1 * m2;
    return v + l * w_ceil_div(lo - v, l) <= hi;
}

/// The form of FORM argument `x`'s parameter (of type `bt`) that makes `x` equal the form `r` of
/// other parameters, `(r - k) / c`, into `out`: false when `r` has a divisor or a coefficient or its
/// constant does not divide exactly.
pub(package) fn xarg_solve_lin(x: &XArg, r: &ConstLin, bt: BuiltinType, out: &mut ConstLin) bool {
    *out = ConstLin::new(bt);
    let mut k = r.k;
    if r.div_of() != i128::one() || !lin_acc(&mut k, i128::from_i64(-1), x.k) {
        return false;
    }
    let mut rem = i128::zero();
    out.k = k.divmod(&x.c, &mut rem);
    if !rem.is_zero() {
        return false;
    }
    for i in 0..r.n {
        let q = r.c[i as usize].divmod(&x.c, &mut rem);
        if !rem.is_zero() || !out.add_term(r.p[i as usize], q) {
            return false;
        }
    }
    return true;
}

/// The interface of `a` whose items include `member` (an associated type or a method), or NODE_NONE.
pub(package) fn iface_of_member(a: &Ast, member: NodeId) NodeId {
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind != NodeKind::NODE_INTERFACE {
            continue;
        }
        let ms = a.ext(iid).interface_def.items;
        for j in 0..ms.len {
            if a.list(ms)[j as usize] == member {
                return iid;
            }
        }
    }
    return NODE_NONE;
}

/// How many leading arguments of its target's instance type (`n` arguments) extend `ext` constrains
/// (syntax in `ea`): the ones its target path writes, lifetimes aside, or all `n` when it writes none
/// (an alias that names an instance).
pub(package) fn ext_arity(ea: &Ast, ext: NodeId, n: u32) u32 {
    let tt = ea.ext(ext).extend_def.target_type;
    if tt == NODE_NONE || ea.at_const(tt).kind != NodeKind::NODE_TYPE_PATH {
        return 0;
    }
    let targs = ea.at_const(tt).as_data.type_path.args;
    let mut w: u32 = 0;
    for j in 0..targs.len {
        if ea.at_const(ea.list(targs)[j as usize]).kind != NodeKind::NODE_LIFETIME {
            w += 1;
        }
    }
    if w == 0 || w > n {
        return n;
    }
    return w;
}

/// Whether extend `ext` of module `m` (syntax in `ea`) applies to every instance of its target and
/// binds its generic parameters positionally: its target type `pat` (read through `a`) is not an
/// instance, or the arguments it constrains are its parameters, bare and in order. A generic extend
/// (`ext_blanket`) is not one: its target binds as a whole.
pub(package) fn ext_is_identity(a: &Ast, pat: TypeId, ea: &Ast, m: ModuleId, ext: NodeId) bool {
    let mut it = TyInstance {};
    if pat == TYPE_NONE || ext_blanket(a, pat, ea, m, ext) >= 0 {
        return pat == TYPE_NONE;
    }
    if !a.targs_of(pat, &mut it) {
        return true;
    }
    let gens = ea.ext(ext).extend_def.generics;
    if ext_arity(ea, ext, it.n) != gens.len {
        return false;
    }
    for j in 0..gens.len {
        let y = *a.type_at(it.args[j as usize]);
        if y.kind != TypeKind::TYPE_GENERIC || y.module != m || y.as_data.decl != ea.list(gens)[j as usize] {
            return false;
        }
    }
    return true;
}

/// The position among extend `ext`'s generic parameters (module `m`, syntax in `ea`) of the one its
/// target type `pat` (read through `a`) is: a generic extend (`extend<T: B> T as I`), the conformance
/// of every type that satisfies the parameter's bounds. -1 for any other target.
pub(package) fn ext_blanket(a: &Ast, pat: TypeId, ea: &Ast, m: ModuleId, ext: NodeId) i32 {
    if pat == TYPE_NONE {
        return -1;
    }
    let y = *a.type_at(pat);
    if y.kind != TypeKind::TYPE_GENERIC || y.module != m {
        return -1;
    }
    let gens = ea.ext(ext).extend_def.generics;
    for i in 0..gens.len {
        if ea.list(gens)[i as usize] == y.as_data.decl {
            return i as i32;
        }
    }
    return -1;
}

/// `ext_blanket` from the syntax alone: the position of the generic parameter extend `ext` (module
/// `m`) names as its whole target, read through the resolution (resolve-final), so a reader may ask
/// before the extend is checked. -1 for any other target.
pub(package) const fn ext_blanket_syn(ea: &Ast, m: ModuleId, ext: NodeId) i32 {
    let ed = ea.ext_extend(ext);
    let r = ea.resolution_def(ed.target_type);
    if r.module != m || r.node == NODE_NONE {
        return -1;
    }
    for i in 0..ed.generics.len {
        if ea.list(ed.generics)[i as usize] == r.node {
            return i as i32;
        }
    }
    return -1;
}

/// The generic parameters of extend `ext` (module `m`, syntax in `ea`) that its target type `pat`
/// (read through `a`) does not name, as bits by position: the parameters a conformance's interface
/// arguments solve (`N` of `extend<const N: usize> f32 as Mul<V<N>>`), and every parameter but the
/// target of a generic extend. At most 64 parameters.
pub(package) fn ext_free_params(a: &Ast, pat: TypeId, ea: &Ast, m: ModuleId, ext: NodeId) u64 {
    let gens = ea.ext(ext).extend_def.generics;
    let all = pick(gens.len >= 64, ~0u64, (1u64 << gens.len as u64) - 1);
    let b = ext_blanket(a, pat, ea, m, ext);
    if b >= 0 {
        return all & ~(1u64 << b as u64);
    }
    let mut it = TyInstance {};
    if pat == TYPE_NONE || !a.targs_of(pat, &mut it) {
        return all;
    }
    if ext_is_identity(a, pat, ea, m, ext) {
        return 0;
    }
    let mut named: u64 = 0;
    for j in 0..ext_arity(ea, ext, it.n) {
        let x = xarg_of(a, it.args[j as usize], ea, m, gens);
        if (x.kind == XA_PARAM || x.kind == XA_FORM) && x.par < 64 {
            named = named | 1u64 << x.par as u64;
        }
    }
    return all & ~named;
}

/// Whether every use of a member of extend `ext` (syntax and types in `ea`) names all of the
/// extend's arguments, in declaration order, ahead of the member's own: a generic extend
/// (`ext_blanket`), or one whose target does not name every parameter (`ext_free_params`). Any other
/// extend's arguments are its receiver instance's.
pub(package) fn ext_keyed(ea: &Ast, ext: NodeId) bool {
    let pat = ea.type_of(ea.ext(ext).extend_def.target_type);
    return pat != TYPE_NONE && (ext_blanket(ea, pat, ea, ea.module, ext) >= 0 || ext_free_params(
        ea,
        pat,
        ea,
        ea.module,
        ext,
    ) != 0);
}

/// Substitute a const-expression form's parameters and accumulate the result into `out`. `src` holds
/// form `idx`; `params` are bound to `args`, which are types of `dst`. False when the result leaves the
/// linear set (a parameter bound to something that is not a width) or a bound form's value leaves its
/// types -- the caller then keeps the form unfolded rather than inventing a value for it.
pub(package) fn lin_subst(
    dst: &Ast,
    src: &Ast,
    idx: u32,
    params: *const DefId,
    args: *const TypeId,
    n: i32,
    out: &mut ConstLin,
    ptr32: bool,
    depth: i32,
) bool {
    return lin_subst_form(dst, src.const_lin_at(idx), params, args, n, out, ptr32, depth);
}

/// `lin_subst` of form value `form`.
pub(package) fn lin_subst_form(
    dst: &Ast,
    form: &ConstLin,
    params: *const DefId,
    args: *const TypeId,
    n: i32,
    out: &mut ConstLin,
    ptr32: bool,
    depth: i32,
) bool {
    if depth > 12 {
        return false;
    }
    // The divisor covers the WHOLE form, so it transfers only onto an empty accumulator, and only
    // once the terms are in: a term added to a divided form would be divided.
    let divided = form.div_of() != i128::one();
    if divided && (!out.k.is_zero() || out.n != 0 || out.div_of() != i128::one()) {
        return false;
    }
    if !lin_subst_terms(dst, form, params, args, n, out, ptr32, depth) {
        return false;
    }
    if divided {
        out.div = form.div;
    }
    return true;
}

// `lin_subst_form` of `form`'s constant and terms, without its divisor.
fn lin_subst_terms(
    dst: &Ast,
    form: &ConstLin,
    params: *const DefId,
    args: *const TypeId,
    n: i32,
    out: &mut ConstLin,
    ptr32: bool,
    depth: i32,
) bool {
    if !lin_acc(&mut out.k, i128::one(), form.k) {
        return false;
    }
    for i in 0..form.n {
        let coeff = form.c[i as usize];
        if coeff.is_zero() {
            continue;
        }
        let d = form.p[i as usize];
        let mut bound = TYPE_NONE;
        for j in 0..n {
            if unsafe params[j as usize].module == d.module && unsafe params[j as usize].node == d.node {
                bound = unsafe args[j as usize];
            }
        }
        if bound == TYPE_NONE {
            if !out.add_term(d, coeff) {
                return false;
            }
            continue;
        }
        let by = *dst.type_at(bound);
        if by.kind == TypeKind::TYPE_CONST {
            if !lin_acc(&mut out.k, coeff, by.cval()) {
                return false;
            }
            continue;
        }
        if by.kind == TypeKind::TYPE_CONST_EXPR {
            // Occurs-check: the payload is spelled in the OUTER scope, where `d` names the
            // caller's own parameter -- substituting d inside its own binding compounds the
            // width once per recursion (`F -> {F+96}` must widen exactly once). Only the payload's own
            // terms (at most 4) can bind, so the reduced binding list fits in fixed arrays.
            let pf = *dst.const_lin_at(by.as_data.inst);
            let mut fp: [DefId; 4] = [[0] = DefId { module: 0, node: NODE_NONE }];
            let mut fa: [TypeId; 4] = [[0] = TYPE_NONE];
            let mut nbind: i32 = 0;
            for t in 0..pf.n {
                let q = pf.p[t as usize];
                if q.module == d.module && q.node == d.node {
                    continue;
                }
                let mut qa = TYPE_NONE;
                for j in 0..n {
                    if unsafe params[j as usize].module == q.module && unsafe params[j as usize].node == q.node {
                        qa = unsafe args[j as usize];
                    }
                }
                if qa != TYPE_NONE {
                    fp[nbind as usize] = q;
                    fa[nbind as usize] = qa;
                    nbind = nbind + 1;
                }
            }
            let mut inner = ConstLin::new(pf.ty);
            inner.to = pf.to;
            if !lin_subst(dst, dst, by.as_data.inst, &fp[0], &fa[0], nbind, &mut inner, ptr32, depth + 1) {
                return false;
            }
            if inner.is_concrete() {
                let mut iv = i128::zero();
                if !inner.finish(inner.k, ptr32, &mut iv) || !lin_acc(&mut out.k, coeff, iv) {
                    return false;
                }
                continue;
            }
            // The terms now name the binding's own parameters, which compute in its type.
            out.ty = inner.ty;
            if !inner.scale(coeff, out) {
                return false;
            }
            continue;
        }
        // Bound to ANOTHER parameter -- one generic passing its width to the next -- so the term
        // simply changes which parameter it names.
        if by.kind == TypeKind::TYPE_GENERIC {
            if !out.add_term(DefId { module: by.module, node: by.as_data.decl }, coeff) {
                return false;
            }
            continue;
        }
        return false;
    }
    return true;
}

/// Type identity counters (SC_TYPE_STATS=1): calls, hits, probe steps and root-call nanoseconds of
/// the interning, structural-key, cross-pool translation, instance-key and layout paths, reported by
/// the driver at the end of emission. Off, every instrumented path pays one load and one predictable
/// branch; on, the timed paths add one clock read per outermost call.
pub(package) static mut TS_ON: bool = false;
/// SC_TYPE_COLLIDE=1: every type and instance has one home bucket in the type tables (`ix_home`), so the
/// tables run on full equality alone (the validation configuration for the collision path). Off, one
/// predictable branch.
pub(package) static mut TS_COLLIDE: bool = false;
// The counters: worker threads add to them at once (`ts_add`), the driver reads them between phases.
pub(package) static mut TS: [u64; TS_COUNT] = [[0] = 0u64];
pub(package) static mut TS_LAST: [u64; TS_COUNT] = [[0] = 0u64];
@thread_local
pub(package) static mut TS_DEPTH: u32 = 0; // the calling thread's reentry depth of the timed translation paths
pub(package) const TS_INTERN: usize = 0; // intern_type calls
pub(package) const TS_INTERN_HIT: usize = 1;
pub(package) const TS_INTERN_PROBE: usize = 2; // extra probe steps (hash collisions)
pub(package) const TS_INTERN_REBUILD: usize = 3;
pub(package) const TS_INST: usize = 4; // intern_instance calls
pub(package) const TS_INST_HIT: usize = 5;
pub(package) const TS_INST_PROBE: usize = 6;
pub(package) const TS_REINTERN: usize = 14; // reintern calls (every level)
pub(package) const TS_REINTERN_NS: usize = 15;
pub(package) const TS_XTY: usize = 16; // inliner xty calls (every level)
pub(package) const TS_XTY_NS: usize = 17;
pub(package) const TS_XTY_HIT: usize = 18; // inliner translation-map hits
pub(package) const TS_LOWER: usize = 19; // foreign lower_type_in calls (every level)
pub(package) const TS_LOWER_HIT: usize = 20; // lower_memo hits
pub(package) const TS_LOWER_NS: usize = 21;
pub(package) const TS_LOWER_MEMO_N: usize = 22; // lower_memo entries summed over modules
pub(package) const TS_IGADD: usize = 23; // instance graph record interns
pub(package) const TS_IGADD_HIT: usize = 24;
pub(package) const TS_IGADD_NS: usize = 25;
pub(package) const TS_IG_BYTES: usize = 26; // instance graph keys, records and index bytes
pub(package) const TS_LAY: usize = 27; // cacheable layout queries
pub(package) const TS_LAY_HIT: usize = 28;
pub(package) const TS_LAY_SVC: usize = 29; // layout services (caches) created
pub(package) const TS_XM_BYTES: usize = 30; // inliner translation-map bytes
pub(package) const TS_FNSIG: usize = 31; // typechecker fn_sig calls (call-site signature lowering)
pub(package) const TS_LAY_RAW: usize = 32; // layouts computed (cache misses and uncacheable queries)
pub(package) const TS_LAY_NS: usize = 33;
pub(package) const TS_DECLIN: usize = 34; // foreign decl_type_in calls (field, parameter and const types of other modules)
pub(package) const TS_REBUILD_N: usize = 35; // pool entries re-hashed by index rebuilds
pub(package) const TS_LOWER_SIG: usize = 36; // foreign lowerings made at item level (signature work, no enclosing body)
pub(package) const TS_LAY_INS: usize = 37; // layout cache entries inserted (bytes: entries times the map slot)
pub(package) const TS_COUNT: usize = 40;

/// Read SC_TYPE_STATS (idempotent).
pub(package) fn ts_init() {
    unsafe TS_ON = stdlib::getenv("SC_TYPE_STATS") != null;
    unsafe TS_COLLIDE = stdlib::getenv("SC_TYPE_COLLIDE") != null;
}

pub(package) fn ts_add(i: usize, v: u64) {
    let _ = unsafe atomic::add_u64(&mut TS[i], v, 0);
}

pub(package) fn ts_get(i: usize) u64 {
    return unsafe TS[i];
}

pub(package) fn ts_now() u64 {
    return sc_runtime::sc_rt_now_ns();
}

/// Print the counters' change since the previous phase line (SC_TYPE_STATS): the identity work each
/// pipeline phase did.
pub(package) fn ts_phase(label: str) {
    if !unsafe TS_ON {
        return;
    }
    eprintln(
        "type-stats[{}]: intern {} inst {} | reintern {} ({} us) xty {} ({} us) lower {} ({} us) | ig-add {} ({} us) layout {}",
        label,
        ts_delta(TS_INTERN),
        ts_delta(TS_INST),
        ts_delta(TS_REINTERN),
        ts_delta(TS_REINTERN_NS) / 1000,
        ts_delta(TS_XTY),
        ts_delta(TS_XTY_NS) / 1000,
        ts_delta(TS_LOWER),
        ts_delta(TS_LOWER_NS) / 1000,
        ts_delta(TS_IGADD),
        ts_delta(TS_IGADD_NS) / 1000,
        ts_delta(TS_LAY),
    );
    eprintln(
        "type-stats[{}]: fn_sig {} foreign decl types {} foreign lowerings in signatures {} | layouts computed {} ({} us) cached {} | index rebuild entries {}",
        label,
        ts_delta(TS_FNSIG),
        ts_delta(TS_DECLIN),
        ts_delta(TS_LOWER_SIG),
        ts_delta(TS_LAY_RAW),
        ts_delta(TS_LAY_NS) / 1000,
        ts_delta(TS_LAY_INS),
        ts_delta(TS_REBUILD_N),
    );
    for i in 0..TS_COUNT {
        unsafe TS_LAST[i] = unsafe TS[i];
    }
}

fn ts_delta(i: usize) u64 {
    return unsafe TS[i] - unsafe TS_LAST[i];
}

/// 64-bit FNV-1a of `s`: the compiler's name key. Byte-serial on purpose: the emitter's text scans hash
/// an identifier byte by byte as they read it, and must meet the keys that whole names hash to.
pub(package) const fn fnv(s: str) u64 {
    let mut h: u64 = 0xcbf29ce484222325u64;
    for k in 0..s.len() {
        h = (h ^ s.byte_at(k) as u64).wrapping_mul(0x100000001b3u64);
    }
    return h;
}

/// One mixing round, the mixer behind the type, instance and body-cache keys. A plain FNV-1a round is NOT
/// enough here: its output has no avalanche, so the small structured inputs these keys are built from
/// (node ids, const widths) land clustered, and two live (method, instance) pairs have collided in
/// practice -- silently dropping a demand seed. The splitmix64 finalizer after the FNV step makes
/// every input bit reach every output bit, which puts collisions at the 64-bit birthday bound.
/// `h` is multiplied by an odd constant before `v` joins it, so the round is not symmetric: two small
/// structured pairs (a module and a type id, a tag and a bit set) collide only at that bound too.
pub(package) const fn skey_mix(h: u64, v: u64) u64 {
    let mut x = (h.wrapping_mul(0x9E3779B97F4A7C15u64) ^ v).wrapping_mul(1099511628211u64);
    x = (x ^ x >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    x = (x ^ x >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return x ^ x >> 31;
}

pub(package) const fn const_lin_eq(a: &ConstLin, b: &ConstLin) bool {
    if a.k != b.k || a.div_of() != b.div_of() || a.ty != b.ty || a.to != b.to {
        return false;
    }
    let mut na: i32 = 0;
    for i in 0..a.n {
        if a.c[i as usize].is_zero() {
            continue;
        }
        na = na + 1;
        let mut found = false;
        for j in 0..b.n {
            if b.p[j as usize].module == a.p[i as usize].module && b.p[j as usize].node == a.p[i as usize].node && b.c[j as usize] == a.c[i as usize] {
                found = true;
            }
        }
        if !found {
            return false;
        }
    }
    let mut nb: i32 = 0;
    for j in 0..b.n {
        if !b.c[j as usize].is_zero() {
            nb = nb + 1;
        }
    }
    return na == nb;
}

pub(package) struct TyArr {
    pub(package) elem: TypeId,
    /// The element count, or with `Ty.qualifier == ARR_SYM` the TypeId (in `elem`'s pool) of a
    /// symbolic length: a const generic parameter or a const expression over them.
    pub(package) len: u32,
}
/// The `Ty.qualifier` of a TYPE_ARRAY whose `arr.len` names a symbolic length type, not a count.
pub(package) const ARR_SYM: u8 = 1;
/// The `Ty.qualifier` bit of a pattern type: a TYPE_BUILTIN, TYPE_ENUM or TYPE_INSTANCE whose values
/// all match the pattern in `as_data.pat.slot` (a TYPE_PATTERN). Every reader of the kind and the first
/// payload word reads it as its base.
pub(package) const TQ_PAT: u8 = 0x40;
/// TYPE_PATTERN qualifiers: a range of integers, or one variant of an enum; PK_HI_EXCL marks a range
/// whose high bound is exclusive (a symbolic one: `0..N`).
pub(package) const PK_RANGE: u8 = 0;
pub(package) const PK_VARIANT: u8 = 1;
pub(package) const PK_HI_EXCL: u8 = 2;
/// The payload of a pattern type (`TQ_PAT`): the base's own word, then the pattern.
pub(package) struct TyPat {
    pub(package) head: u32,
    pub(package) slot: TypeId,
}
pub(package) struct TyProj {
    pub(package) owner: TypeId, // the reflected type (may be a generic param); Ty.module is the binder's module
    pub(package) binder: NodeId, // the NODE_INLINE_FOR the projection belongs to
}
/// The `Ty.qualifier` bits of a TYPE_FUNCTION. FN_SIG marks a function-pointer type (`fn(A) R`): its
/// payload is a signature record (`TyFn.sig`), not a declaration, so two spellings of one signature
/// are one type and substitution reaches its parameters and result. FN_MOVE marks `move fn(..)`.
/// FN_INST marks a closure declared inside a generic function: `TyFn.decl` is the closure node and
/// `TyFn.sig` indexes an instance-table record holding `(module, owner_fn, enclosing_args)`.
pub(package) const FN_SIG: u8 = 1;
pub(package) const FN_MOVE: u8 = 2;
pub(package) const FN_INST: u8 = 4;
/// The lifetime classes of a function-pointer type (`TyInstance.lts`), one per lifetime position
/// of its results then its parameters (`Package::lt_walk`; `Ast::sig_lt_class`). 0: every position
/// has its own lifetime, which an elided result takes from the only input position (Rust's
/// elision). Packed when they fit: bits 0..3 hold the position count (at most LTS_MAX) and position
/// k's class bits 4 + 4k.., a group g as LC_GROUP + g and an outer one g as LP_OUTER + g, at most
/// LP_GROUPS of each. Else LTS_EXT | count << 8: the signature record holds the canonical classes
/// after its results and parameters, eight per TYPE_CONST slot (`lts_slots`), position k in byte
/// k % 8 of slot k / 8, so they take part in the type's identity like its slots.
pub(package) const LTS_MAX: u32 = 15;
/// The classes of a function type substitution gave a lifetime past the last class (LC_TOO_MANY):
/// a value of it can be neither called nor converted.
pub(package) const LTS_WIDE: u64 = 0x10;
pub(package) const LTS_EXT: u64 = 0x20;
/// A position's lifetime class, canonical: LC_FREE (its own lifetime, chosen at each call),
/// LC_STATIC, LC_GROUP + g (the positions of group g share one lifetime chosen at each call: elided
/// or bound by the type's `for<..>`; at least two positions), or LC_OUTER + g (a lifetime fixed
/// outside the type: the enclosing item's, or a type argument's). Groups number in first-use order;
/// LC_TOO_MANY marks a group past the last class.
pub(package) const LC_FREE: u8 = 0;
pub(package) const LC_STATIC: u8 = 1;
pub(package) const LC_GROUP: u8 = 2;
pub(package) const LC_OUTER: u8 = 128;
pub(package) const LC_TOO_MANY: u8 = 255;
/// The packed base of the outer classes, and the groups of each kind a packed type holds.
pub(package) const LP_OUTER: u8 = 9;
pub(package) const LP_GROUPS: u8 = 7;
/// The flags of a lifetime position (`Package::lt_walk`): invariant; under a reference (or raw
/// pointer) of the walked type; behind a reference of it, or a lifetime its declaration holds;
/// contravariant (unless invariant).
pub(package) const LTF_INV: u8 = 1;
pub(package) const LTF_REF: u8 = 2;
pub(package) const LTF_BEHIND: u8 = 4;
pub(package) const LTF_CONTRA: u8 = 8;

/// Variance of a type/lifetime parameter in an aggregate, 2 bits, packed LSB-first per parameter
/// (lifetime params first, then type params). Drives subtyping: `C<'a> <: C<'b>` requires 'a and 'b
/// related per C's variance in that slot. BIVARIANT is the lattice bottom (unconstrained); INVARIANT
/// the top. Bit 0 marks a covariant use and bit 1 a contravariant one, so the join (v_join) is a bitwise
/// or; composition is v_transform.
pub(package) const V_BIVARIANT: u32 = 0;
pub(package) const V_COVARIANT: u32 = 1;
pub(package) const V_CONTRAVARIANT: u32 = 2;
pub(package) const V_INVARIANT: u32 = 3;

/// The class slots a signature record with lifetime classes `lts` holds after its results and
/// parameters.
pub(package) const fn lts_slots(lts: u64) u32 {
    if (lts & 255u64) != LTS_EXT {
        return 0;
    }
    return ((lts >> 8) as u32 + 7) / 8;
}

/// The slots of signature record `it`: its results, its parameters and its class slots.
pub(package) const fn rec_len(it: &TyInstance) u32 {
    return it.module as u32 + it.decl + lts_slots(it.lts);
}

/// Whether lifetime classes `cls` (`nres` result positions first, canonical) are the default ones:
/// no `'static`, and the results, if any, share the lifetime of the only input position.
pub(package) const fn lt_default(cls: &Vector<u8>, nres: u32) bool {
    for k in 0..cls.len() {
        if cls[k] == LC_STATIC || cls[k] >= LC_OUTER || nres == 0 && cls[k] != LC_FREE || nres != 0 && cls[k] != LC_GROUP {
            return false;
        }
    }
    return nres == 0 || cls.len() as u32 == nres + 1;
}

/// Position `k`'s canonical class in packed lifetime classes `lts`.
pub(package) const fn lts_class(lts: u64, k: u32) u8 {
    if k >= (lts & 15u64) as u32 {
        return LC_FREE;
    }
    let c = (lts >> (4 + 4 * k) as u64 & 15u64) as u8;
    if c >= LP_OUTER {
        return c - LP_OUTER + LC_OUTER;
    }
    return c;
}
/// No instance-table record (`Ty::rec`).
pub(package) const NO_REC: u32 = 0xFFFFFFFF;
/// A function-pointer type's payload. `decl` overlays `TyAs.decl` and is NODE_NONE, so a reader of
/// a TYPE_FUNCTION's declaration sees no closure and no function. `sig` is an instance-table record
/// whose `module` is the result count, `decl` the parameter count and `args` the results then the
/// parameters; when they are more than eight, the record holds the first seven and its last slot is
/// the function-pointer type of the rest (no results, the remaining count as parameters).
pub(package) struct TyFn {
    pub(package) decl: NodeId,
    pub(package) sig: u32,
}
pub(package) union TyAs {
    pub(package) builtin: BuiltinType,
    pub(package) elem: TypeId,
    pub(package) decl: NodeId,
    pub(package) inst: u32,
    pub(package) arr: TyArr,
    /// TYPE_CONST: a const-generic value, the two's complement bits of a value of the integer type
    /// in `Ty.qualifier` (`cval_exact`): the declared type of the parameter it is an argument of.
    pub(package) value: i64,
    pub(package) proj: TyProj, // TYPE_FIELD_PROJECTION
    pub(package) fnp: TyFn, // TYPE_FUNCTION with FN_SIG
    pub(package) pat: TyPat, // a pattern type (`TQ_PAT`)
    /// Every byte of the payload, which `hash_into` and `eq` read whole.
    pub(package) word: u64,
}
@derive(Copy)
pub(package) struct Ty {
    pub(package) kind: TypeKind,
    pub(package) qualifier: u8,
    pub(package) concrete: bool,
    pub(package) module: ModuleId,
    pub(package) as_data: TyAs,
}

extend Ty {
    /// A TYPE_BUILTIN's builtin tag.
    @always_inline
    pub(package) const fn builtin(self: &Self) BuiltinType {
        if self.kind != TypeKind::TYPE_BUILTIN {
            panic("Ty::builtin: non-builtin type");
        }
        return unsafe self.as_data.builtin;
    }

    /// A TYPE_CONST's integer type.
    pub(package) const fn cbt(self: &Self) BuiltinType {
        return self.qualifier as BuiltinType;
    }

    /// A TYPE_CONST's exact value.
    pub(package) const fn cval(self: &Self) i128 {
        return cval_exact(self.as_data.value, self.cbt());
    }

    /// A TYPE_ARRAY whose length is symbolic (`[T; N]` inside the generic that declares `N`), or a
    /// TYPE_SIMD or TYPE_MASK, whose length is always a type.
    pub(package) const fn arr_sym(self: &Self) bool {
        return self.qualifier == ARR_SYM && self.arr_like();
    }

    /// A TYPE_ARRAY, TYPE_SIMD or TYPE_MASK: an element and a length in `as_data.arr`.
    pub(package) const fn arr_like(self: &Self) bool {
        return self.kind == TypeKind::TYPE_ARRAY || self.is_vec();
    }

    /// A TYPE_SIMD or TYPE_MASK.
    pub(package) const fn is_vec(self: &Self) bool {
        return self.kind == TypeKind::TYPE_SIMD || self.kind == TypeKind::TYPE_MASK;
    }

    /// A pattern type (`TQ_PAT`): its pattern is `pat()`.
    pub(package) const fn has_pat(self: &Self) bool {
        return (self.qualifier & TQ_PAT) != 0 && (self.kind == TypeKind::TYPE_BUILTIN || self.kind == TypeKind::TYPE_ENUM || self.kind == TypeKind::TYPE_INSTANCE);
    }

    /// A pattern type's TYPE_PATTERN, TYPE_NONE for any other type.
    pub(package) const fn pat(self: &Self) TypeId {
        return pick(self.has_pat(), self.as_data.pat.slot, TYPE_NONE);
    }

    /// A TYPE_DYN that owns its payload (`Box<dyn I>`): drops free it. `&dyn I` and `&mut dyn I`
    /// borrow theirs. Every ownership predicate asks this.
    pub(package) const fn dyn_owns(self: &Self) bool {
        return self.kind == TypeKind::TYPE_DYN && self.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8;
    }

    /// A function-pointer type: a signature record, no declaration.
    pub(package) const fn fn_sig(self: &Self) bool {
        return self.kind == TypeKind::TYPE_FUNCTION && (self.qualifier & FN_SIG) != 0;
    }

    /// A closure declared inside a generic function: declaration plus enclosing generic args.
    pub(package) const fn fn_inst(self: &Self) bool {
        return self.kind == TypeKind::TYPE_FUNCTION && (self.qualifier & FN_INST) != 0;
    }

    /// The instance-table record this type's payload names, whose `args` are its child types: an
    /// instance's, a dyn's, a function-pointer type's signature, or a parameterized closure's args.
    /// NO_REC for any other type.
    pub(package) const fn rec(self: &Self) u32 {
        if self.kind == TypeKind::TYPE_INSTANCE || self.kind == TypeKind::TYPE_DYN || self.kind == TypeKind::TYPE_ASSOC {
            return self.as_data.inst;
        }
        if self.fn_sig() || self.fn_inst() {
            return self.as_data.fnp.sig;
        }
        return NO_REC;
    }

    /// Point the payload at record `r` (the type must have one: see `rec`).
    pub(package) const fn set_rec(self: &mut Self, r: u32) {
        if self.fn_sig() || self.fn_inst() {
            self.as_data.fnp.sig = r;
        } else {
            self.as_data.inst = r;
        }
    }
}

// The word a `Ty` hashes to: FNV over the header fields as one word, then the payload word.
spec fn ty_mix(t: &Ty) u64 {
    return skey_mix(skey_mix(0xcbf29ce484222325u64, t.head()), t.as_data.word);
}

extend Ty as Hash {
    // The header fields as one word, then `as_data`'s storage (`word`), which every constructor writes in
    // full. Not Ty's own storage: the header's padding bytes hold whatever the memory held. Each word is
    // mixed down into the low bits the index masks: a multiply-only chain leaves the index a function of
    // the payload's low bits alone, and records that differ only above them (an array's length, a
    // projection's binder) then probe in one chain. The hash only selects a probe bucket: intern_type
    // numbers TypeIds in insertion order, so the hash function never affects interned identity or emitted
    // output.
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(ty_mix(self)));
    }

    lemma hash_equiv(a: &Self, b: &Self) {}

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        let x = skey_mix(skey_mix(0xcbf29ce484222325u64, self.head()), self.as_data.word);
        after_one(&*h, le_u64(x));
        h.write_u64(x);
    }
}

extend Ty as Eq {
    /// The same header fields and payload word.
    spec fn equiv(self: &Self, other: &Self) bool {
        return self.head() == other.head() && self.as_data.word == other.as_data.word;
    }

    pub fn eq(self: &Self, other: &Self) bool {
        return self.head() == other.head() && self.as_data.word == other.as_data.word;
    }

    lemma equiv_refl(a: &Self) {}

    lemma equiv_sym(a: &Self, b: &Self) {}

    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {}
}

extend Ty {
    // The fields but `as_data` as one word (`hash_into`, `eq`).
    const fn head(self: &Self) u64 {
        return self.kind as u64 | self.qualifier as u64 << 8 | self.concrete as u64 << 16 | self.module as u64 << 32;
    }
}

static_assert(sizeof(TyAs) == 8, "TyAs must be one word: `word` holds every byte");

/// The record of kind `k` (an `arr_like` kind) over `elem` and length type `lt` (`ly`): an array with
/// a constant length in the u32 range holds the count, every other length stays a type.
pub(package) const fn array_ty(k: TypeKind, elem: TypeId, lt: TypeId, ly: &Ty) Ty {
    if k != TypeKind::TYPE_ARRAY {
        return Ty { kind: k, qualifier: ARR_SYM, as_data: TyAs { arr: TyArr { elem: elem, len: lt } } };
    }
    if ly.kind == TypeKind::TYPE_CONST && ly.as_data.value >= 0 && ly.as_data.value <= 0xFFFFFFFFi64 {
        return Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: elem, len: ly.as_data.value as u32 } } };
    }
    return Ty { kind: TYPE_ARRAY, qualifier: ARR_SYM, as_data: TyAs { arr: TyArr { elem: elem, len: lt } } };
}

/// The largest tuple arity: a tuple is the prelude instance `TupleN<..>`, and an instance records
/// at most 8 arguments.
pub(package) const TUPLE_MAX: u32 = 8;

@derive(Copy)
pub(package) struct TyInstance {
    pub(package) module: ModuleId,
    pub(package) decl: NodeId,
    pub(package) n: u8,
    pub(package) args: [TypeId; 8],
    /// A function-pointer type's lifetime classes (`LTS_*`); 0 on every other record.
    pub(package) lts: u64,
}
/// One method reference the type checker resolved, with the receiver type it resolved it ON. The
/// receiver may still mention the enclosing generic's parameters. The unused-item lint reads these
/// records (`lint_unused_items`). Recorded in the referring module's own Ast so modules can be
/// checked in parallel.
pub(package) struct MethodRef {
    pub(package) owner: NodeId, // the function or method the reference sits in; NODE_NONE at item level
    pub(package) recv: TypeId,
    pub(package) callee: DefId,
}

/// A wide integer literal: one whose value does not fit 64 bits, admitted where the expected type is
/// the prelude's UInt<N>/Int<N>. The typechecker parses the digits into STORED limbs here (already
/// two's-complemented and top-masked for a negative or partial width); codegen emits them as the
/// storage's compound literal. 16 limbs (1024 bits) is the cap -- a wider constant is built from parts.
pub(package) struct WideLit {
    pub(package) node: NodeId,
    pub(package) ty: TypeId,
    pub(package) limbs: [u64; 16],
}

/// A conversion the type checker inserted at an expression: `target::from(expr)`. What lets a library
/// integer stand where a built-in one is expected -- at an assignment, an argument, an operand or a cast.
/// `node` names the expression, so the loader can walk these records: a superseded entry (the node was
/// re-checked) is recognized by `coerce_at` no longer pointing at it.
pub(package) struct CoerceUse {
    pub(package) node: NodeId,
    pub(package) target: TypeId,
    pub(package) method: DefId,
}

/// A call of a generic interface's method through a generic bound or an interface's `Self`: `iface`
/// is `dyn I<args>` over the arguments the bound gives the interface, which name the conformance
/// every instance of the call dispatches to.
pub(package) struct BoundCall {
    pub(package) node: NodeId,
    pub(package) iface: TypeId,
}

/// Resolved `SeqIndex<T, S>` dispatch recorded on a non-array `NODE_PATTERN_SLICE` node.
pub(package) struct SeqPatUse {
    pub(package) node: NodeId,
    pub(package) recv_ty: TypeId,
    pub(package) elem_ty: TypeId,
    pub(package) rest_ty: TypeId,
    pub(package) range_ty: TypeId,
    pub(package) index_bc: TypeId,
    pub(package) len_md: DefId,
    pub(package) index_md: DefId,
    pub(package) range_md: DefId,
}

/// Resolved `MatchView` dispatch recorded on a `NODE_MATCH` or nested pattern node.
pub(package) struct MatchViewUse {
    pub(package) node: NodeId,
    pub(package) recv_ty: TypeId,
    pub(package) view_ty: TypeId,
    pub(package) view_md: DefId,
}

// One deferred field-projection bound: prove `iface` for every member of `owner` the reflection loop
// of `mode` visits (0 `fields`: a struct's fields; 1 `variants`: each variant's single payload; 2
// `payloads`: every payload of every variant) once a call binds the owner; owned by fn decl `fnd` in
// this module. A demand (`demand`) is instead an instance of the
// generic interface default method `iface` under `args[0..n]`, in `TypeChecker::dmd_params` order
// (`Self` first): its own obligations hold only when `Self`'s conformance inherits the default, so
// they run once `args` are concrete (`Ast.dmd_uses`, where `fnd` is the call that made them so).
pub(package) struct ProjOb {
    pub(package) fnd: NodeId,
    pub(package) owner: TypeId,
    pub(package) iface: DefId,
    pub(package) demand: bool,
    pub(package) n: u8,
    pub(package) args: [TypeId; 16],
    pub(package) guard: ObGuard,
    pub(package) mode: u8,
}

/// The per-copy `if` conditions around a reflection loop's bound check (`chain`, an index plus one
/// into module `m`'s `Ast.ob_guards`; 0 for none), over loop `binder`. A field whose copy folds one
/// of them against its branch is never emitted, so it owes the bound nothing.
pub(package) struct ObGuard {
    pub(package) m: ModuleId,
    pub(package) binder: NodeId,
    pub(package) chain: u32,
}

/// One guard condition: the branch the check sits in (`taken`: the then branch) and the enclosing
/// condition's entry (index plus one; 0 at the loop body).
pub(package) struct GuardEnt {
    pub(package) cond: NodeId,
    pub(package) taken: bool,
    pub(package) parent: u32,
}

/// A call of a method whose generic parameters its receiver binds (a generic interface default's
/// `Self` and the interface's parameters, or a generic extend's parameters): those arguments, in
/// `TypeChecker::frame_params` order (TYPE_NONE where the call binds none). The obligation discharge
/// substitutes them with the call's own type arguments (`mono`).
pub(package) struct FrameUse {
    pub(package) node: NodeId,
    pub(package) n: u8,
    pub(package) args: [TypeId; 8],
}

pub(package) struct MonoUse {
    pub(package) node: NodeId,
    pub(package) n: u8,
    pub(package) args: [TypeId; 8],
}

/// A frozen table the batch driver frees at its last reader: `on` from the release, with the
/// table's length just before (`pre`) and just after (`post`) it. The SC_FACTS_CHECK watermarks
/// compare `pre` with their snapshot and `post` with the table, so a change on either side of the
/// release still shows; every later read or write of the freed part is an assertion failure.
@derive(Persist)
pub(package) struct Released {
    pub(package) on: bool,
    pub(package) pre: u32,
    pub(package) post: u32,
}
pub(package) struct DynUse {
    pub(package) node: NodeId,
    pub(package) src: TypeId,
    pub(package) dyn_ty: TypeId,
    pub(package) alloc: TypeId, // Box-erase allocator (TYPE_NONE = Global); its free glue calls A::default()
}
pub(package) struct DerefUse {
    pub(package) node: NodeId,
    pub(package) target: TypeId,
    pub(package) n: u8,
    pub(package) recv: [TypeId; 8],
    pub(package) method: [DefId; 8],
}

// Field-wise Hash/Eq over the SIGNIFICANT fields (module/decl/n + args[0..n], and lts when set) — deliberately NOT a
// sizeof-memcmp, so the unused args[n..8] tail (left uninitialized by the `{module,decl,n}` literal) can
// never affect identity. This exactly mirrors intern_instance's linear comparison, keeping the interned
// index numbering byte-identical.
// The mix of instance `t`'s header and its first `i` arguments.
spec fn inst_mix(t: &TyInstance, i: u8) u64
    decreases i
{
    return if i == 0 {
        skey_mix(skey_mix(0xcbf29ce484222325u64, t.module as u64 << 32 | t.decl as u64), t.n)
    } else {
        skey_mix(inst_mix(t, i - 1), unsafe t.args[i - 1])
    };
}

// Instances with one header and equal first `i` arguments mix alike.
lemma inst_mix_equiv(a: &TyInstance, b: &TyInstance, i: u8)
    requires a.module == b.module && a.decl == b.decl && a.n == b.n && forall k in 0..i {
        unsafe a.args[k] == unsafe b.args[k]
    }
    ensures inst_mix(a, i) == inst_mix(b, i)
    decreases i
{
    if i > 0 {
        inst_mix_equiv(a, b, i - 1);
    }
}

extend TyInstance as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        let x = inst_mix(self, self.n);
        return Seq::<Seq<u8>>::empty().push(
            le_u64(
                if self.lts != 0 {
                    skey_mix(x, self.lts)
                } else {
                    x
                },
            ),
        );
    }

    lemma hash_equiv(a: &Self, b: &Self) {
        inst_mix_equiv(a, b, a.n);
    }

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        let mut x = skey_mix(0xcbf29ce484222325u64, self.module as u64 << 32 | self.decl as u64);
        x = skey_mix(x, self.n);
        for i in 0..self.n
            invariant x == inst_mix(self, i)
        {
            x = skey_mix(x, unsafe self.args[i]);
        }
        if self.lts != 0 {
            x = skey_mix(x, self.lts);
        }
        after_one(&*h, le_u64(x));
        h.write_u64(x);
    }
}
extend TyInstance as Eq {
    // The arguments past `n` are no part of the instance.
    spec fn equiv(self: &Self, other: &Self) bool {
        return self.module == other.module && self.decl == other.decl && self.n == other.n && self.lts == other.lts && forall k in 0..self.n {
            unsafe self.args[k] == unsafe other.args[k]
        };
    }

    pub fn eq(self: &Self, other: &Self) bool {
        if self.module != other.module || self.decl != other.decl || self.n != other.n || self.lts != other.lts {
            return false;
        }
        for i in 0..self.n
            invariant forall k in 0..i { unsafe self.args[k] == unsafe other.args[k] }
        {
            if unsafe self.args[i] != unsafe other.args[i] {
                return false;
            }
        }
        return true;
    }

    lemma equiv_refl(a: &Self) {}

    lemma equiv_sym(a: &Self, b: &Self) {}

    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {}
}

/// Realloc-stable append-only arena behind the intern pools. Entries NEVER move once pushed, so a
/// `&Ty`/`&TyInstance` handed out stays valid while another task appends -- the memory-safety half
/// of the freeze contract's "growth changes no existing answer". Writers must already hold the
/// owning module's intern serialization; readers are lock-free: an entry's bytes land before the
/// length's Release store, and `len()` reads Acquire. Capacity is fixed at POOL_SLOTS chunks;
/// exceeding it aborts (a pool that large indicates runaway interning, not a real program). Entries are
/// plain values (`T: Copy`): the pool copies them in as padding and never drops one.
pub(package) const POOL_SHIFT: usize = 12;
pub(package) const POOL_CHUNK: usize = 1usize << 12;
pub(package) const POOL_SLOTS: usize = 512;

pub(package) struct ChunkPool<T: Copy> {
    // POOL_SLOTS chunks reserved at the first push, each chunk POOL_CHUNK entries: neither moves. Readers
    // reach a chunk through the table's pointer (`chunk`), never its length, which a push writes.
    tab: Vector<Vector<T>>,
    nchunks: u32,
    n: usize,
}

extend<T: Copy> ChunkPool<T> {
    pub(package) const fn new() ChunkPool<T> {
        return ChunkPool::<T> { tab: Vector::<Vector<T>>::new(), nchunks: 0, n: 0 };
    }

    // Concurrent readers index `tab`'s fixed-capacity buffer directly (bounded by atomic `n`) without
    // reading `tab.len()`, which `push` mutates on another thread.
    @always_inline
    const fn tab_ptr(self: &Self) *const Vector<T> {
        return self.tab.as_ptr();
    }

    @always_inline
    const fn tab_mut_ptr(self: &mut Self) *mut Vector<T> {
        return self.tab.as_mut_ptr();
    }

    // The entries of chunk `c` (below `nchunks`).
    const fn chunk(self: &Self, c: usize) *const T {
        return unsafe (*(self.tab_ptr() + c)).as_ptr();
    }

    const fn chunk_mut(self: &mut Self, c: usize) *mut T {
        return unsafe (*(self.tab_mut_ptr() + c)).as_mut_ptr();
    }

    pub(package) fn len(self: &Self) usize {
        return unsafe atomic::load_usize(&self.n, 1);
    }

    pub(package) const fn at(self: &Self, i: usize) &T {
        return unsafe &*(self.chunk(i >> POOL_SHIFT) + (i & POOL_CHUNK - 1));
    }

    pub(package) fn push(self: &mut Self, v: T) {
        let i = self.n;
        if i >> POOL_SHIFT >= self.nchunks as usize {
            if self.tab.capacity() == 0 {
                self.tab = Vector::<Vector<T>>::with_capacity(POOL_SLOTS);
            }
            if self.nchunks as usize >= POOL_SLOTS {
                panic("intern pool exceeded its fixed capacity");
            }
            self.tab.push(Vector::<T>::with_capacity(POOL_CHUNK));
            self.nchunks += 1;
        }
        unsafe self.chunk_mut(i >> POOL_SHIFT)[i & POOL_CHUNK - 1] = v;
        unsafe atomic::store_usize(&mut self.n, i + 1, 2);
    }

    pub(package) const fn index_mut(self: &mut Self, i: usize) &mut T {
        return unsafe &mut *(self.chunk_mut(i >> POOL_SHIFT) + (i & POOL_CHUNK - 1));
    }

    pub(package) const fn set(self: &mut Self, i: usize, v: T) {
        unsafe self.chunk_mut(i >> POOL_SHIFT)[i & POOL_CHUNK - 1] = v;
    }

    /// Pad with copies of `v` until a run of `need` entries fits inside ONE chunk, then return its
    /// start: `list()` hands out raw pointers into a run, so a run must never straddle a chunk boundary.
    pub(package) fn run_start(self: &mut Self, need: usize, v: T) usize {
        if need > POOL_CHUNK {
            panic("node list exceeds one arena chunk");
        }
        while (self.n & POOL_CHUNK - 1) + need > POOL_CHUNK {
            self.push(v);
        }
        return self.n;
    }

    /// Raw pointer to entry `i` (valid through the end of its chunk; entries never move). An
    /// index one past the end of the last chunk answers a stable dummy -- an empty run's start is
    /// never dereferenced.
    pub(package) const fn ptr_at(self: &Self, i: usize) *const T {
        if i >> POOL_SHIFT >= self.nchunks as usize {
            return self.tab.as_ptr() as *const T;
        }
        return unsafe (self.chunk(i >> POOL_SHIFT) + (i & POOL_CHUNK - 1));
    }

    /// Safe contiguous slice for a run of `len` entries placed inside one chunk by `run_start`.
    pub(package) const fn slice_at(self: &Self, start: usize, len: usize) []T {
        if len == 0 {
            return unsafe Slice::<T> { ptr: self.tab.as_ptr() as *const T, len: 0 };
        }
        let c = start >> POOL_SHIFT;
        let off = start & POOL_CHUNK - 1;
        let total = unsafe atomic::load_usize(&self.n, 1);
        if c >= self.nchunks as usize || off + len > POOL_CHUNK || start + len > total {
            panic("ChunkPool::slice_at: range out of bounds");
        }
        return unsafe Slice::<T> { ptr: self.chunk(c) + off, len: len };
    }

    /// Reset the length; chunks stay allocated for reuse.
    pub(package) fn clear(self: &mut Self) {
        unsafe atomic::store_usize(&mut self.n, 0, 2);
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.nchunks as usize * POOL_CHUNK * sizeof(T);
    }
}

// usize MAX on every target width: the cast wraps the u64 value at the target's pointer width, so
// a 32-bit target gets 0xFFFFFFFF instead of a truncated always-false 64-bit literal.
fn repack_small_vec<T: Copy>(v: &mut Vector<T>) {
    let n = v.len();
    if n == 0 {
        if v.capacity() != 0 {
            *v = Vector::<T>::new();
        }
        return;
    }
    if n * sizeof(T) > 32640 {
        return;
    }
    let mut nv = Vector::<T>::with_capacity(n);
    for i in 0..n {
        nv.push(*v.at(i));
    }
    *v = nv;
}

fn repack_small_map<K: Copy + Hash + Eq, V: Copy>(m: &mut Map<K, V>) {
    let n = m.len();
    if n == 0 {
        if m.capacity() != 0 {
            *m = Map::<K, V>::new();
        }
        return;
    }
    let mut nm = Map::<K, V>::new();
    nm.reserve(n);
    for k in m.keys() {
        nm.insert(*k, *m.get(k).unwrap());
    }
    *m = nm;
}

const SV_UNFROZEN: usize = 0xFFFFFFFFFFFFFFFFu64 as usize;

/// Flat storage with a frontier-only overflow arena. Serial (unfrozen): a plain Vector -- one
/// predicted compare of overhead. `freeze()` pins the base allocation (its capacity is the split
/// point) so concurrent readers of PRE-EXISTING entries never see a realloc; growth past the pinned
/// capacity lands in realloc-stable chunks. `thaw()` folds the overflow back into the base once the
/// frontier joins, so every later stage reads a flat array again.
pub(package) struct SplitVec<T: Copy> {
    base: Vector<T>,
    split: usize, // usize MAX when unfrozen
    ovf: ChunkPool<T>,
    // Frozen: the base's length, published to readers on other tasks (atomic); they never read the
    // base vector's own length, which the writer's push updates.
    blen: usize,
    // Frozen: immutable base length captured at `freeze()` before worker spawn. Every index below
    // `fast_len` is readable without an atomic acquire barrier.
    fast_len: usize,
}

extend<T: Copy> SplitVec<T> {
    pub(package) fn new() SplitVec<T> {
        return SplitVec::<T> {
            base: Vector::<T>::new(),
            split: SV_UNFROZEN,
            ovf: ChunkPool::<T>::new(),
            blen: 0,
            fast_len: 0,
        };
    }

    pub(package) fn len(self: &Self) usize {
        if self.split == SV_UNFROZEN {
            return self.base.len();
        }
        return unsafe atomic::load_usize(&self.blen, 1) + self.ovf.len();
    }

    // Base entries inline. Unfrozen reads `base.len()`, frozen reads immutable `fast_len` (captured
    // single-threaded at `freeze()`), avoiding acquire barriers on all pre-existing entries.
    @always_inline
    pub(package) const fn at(self: &Self, i: usize) &T {
        let n = if self.split == SV_UNFROZEN {
            self.base.len()
        } else {
            self.fast_len
        };
        if i < n {
            return unsafe &*(self.base_ptr() + i);
        }
        return self.at_slow(i);
    }

    // Read entry `i` or return `def` when out of bounds, in one split/length check.
    @always_inline
    pub(package) const fn get_or(self: &Self, i: usize, def: T) T {
        let n = if self.split == SV_UNFROZEN {
            self.base.len()
        } else {
            self.fast_len
        };
        if i < n {
            return unsafe *(self.base_ptr() + i);
        }
        return self.get_or_slow(i, def);
    }

    // The overflow chunks and the bounds failure. `@cold` implies `noinline`.
    @cold
    const fn at_slow(self: &Self, i: usize) &T {
        if self.split == SV_UNFROZEN {
            return self.base.at(i);
        }
        if i < self.split {
            if i >= unsafe atomic::load_usize(&self.blen, 1) {
                panic("SplitVec::at: index out of bounds");
            }
            return unsafe &*(self.base_ptr() + i);
        }
        return self.ovf.at(i - self.split);
    }

    @cold
    const fn get_or_slow(self: &Self, i: usize, def: T) T {
        if self.split == SV_UNFROZEN {
            return def;
        }
        if i < self.split {
            if i < unsafe atomic::load_usize(&self.blen, 1) {
                return unsafe *(self.base_ptr() + i);
            }
            return def;
        }
        if i - self.split < self.ovf.len() {
            return *self.ovf.at(i - self.split);
        }
        return def;
    }

    pub(package) const fn index_mut(self: &mut Self, i: usize) &mut T {
        if i < self.split {
            return self.base.index_mut(i);
        }
        return self.ovf.index_mut(i - self.split);
    }

    pub(package) const fn set(self: &mut Self, i: usize, v: T) {
        if i < self.split {
            self.base.set(i, v);
        } else {
            self.ovf.set(i - self.split, v);
        }
    }

    /// Free excess vector slack capacity in place when unfrozen (used by LSP closed-module compaction).
    pub(package) fn shrink_to_fit(self: &mut Self) {
        if self.split != SV_UNFROZEN {
            return;
        }
        if self.ovf.len() == 0 && self.ovf.retained() != 0 {
            self.ovf = ChunkPool::<T>::new();
        }
        let n = self.base.len();
        if self.base.capacity() > n + 16 {
            self.base.shrink_to_fit();
        }
    }

    /// Reallocate small unfrozen storage (<= 32640 B) onto the calling thread's slabs to evacuate
    /// abandoned worker slabs and fragmented active slabs after initial LSP compilation.
    pub(package) fn repack_small(self: &mut Self) {
        if self.split != SV_UNFROZEN {
            return;
        }
        if self.ovf.len() == 0 && self.ovf.retained() != 0 {
            self.ovf = ChunkPool::<T>::new();
        }
        repack_small_vec(&mut self.base);
    }

    @always_inline
    pub(package) fn push(self: &mut Self, v: T) {
        if self.split == SV_UNFROZEN {
            self.base.push(v);
        } else if self.base.len() < self.split {
            self.base.push(v);
            unsafe atomic::store_usize(&mut self.blen, self.base.len(), 2);
        } else {
            self.ovf.push(v);
        }
    }

    @always_inline
    pub(package) fn push_idx(self: &mut Self, v: T) usize {
        if self.split == SV_UNFROZEN {
            let idx = self.base.len();
            self.base.push(v);
            return idx;
        }
        if self.base.len() < self.split {
            let idx = self.base.len();
            self.base.push(v);
            unsafe atomic::store_usize(&mut self.blen, idx + 1, 2);
            return idx;
        }
        let idx = self.split + self.ovf.len();
        self.ovf.push(v);
        return idx;
    }

    pub(package) fn reserve(self: &mut Self, n: usize) {
        if self.split == SV_UNFROZEN {
            self.base.reserve(n);
        }
    }

    /// The contiguous prefix: entries below `base_len` sit at `base_ptr() + i` (the rest, a frozen
    /// array's spill, through `ptr_at`). A scan reads the prefix without the per-entry split test.
    pub(package) const fn base_len(self: &Self) usize {
        return self.base.len();
    }
    pub(package) const fn base_ptr(self: &Self) *const T {
        return self.base.as_ptr();
    }
    pub(package) const fn base_slice(self: &Self) []T {
        return self.base.as_slice();
    }

    /// Raw pointer to entry `i`: valid for the base region for the array's life while frozen, and
    /// within one overflow chunk otherwise. UNCHECKED like the flat array it replaces: an empty
    /// list's start sits one past the end and is never dereferenced.
    pub(package) const fn ptr_at(self: &Self, i: usize) *const T {
        if i < self.split {
            return unsafe (self.base.as_ptr() + i);
        }
        return self.ovf.ptr_at(i - self.split);
    }

    /// Safe contiguous slice for a run of `len` entries placed by `run_start`.
    @always_inline
    pub(package) const fn slice_at(self: &Self, start: usize, len: usize) []T {
        let p = if len == 0 {
            self.base.as_ptr()
        } else {
            let n = if self.split == SV_UNFROZEN {
                self.base.len()
            } else {
                self.fast_len
            };
            if start < n && len <= n - start {
                unsafe (self.base.as_ptr() + start)
            } else {
                self.slice_at_slow(start, len).as_ptr()
            }
        };
        return unsafe Slice::<T> { ptr: p, len: len };
    }

    @cold
    const fn slice_at_slow(self: &Self, start: usize, len: usize) []T {
        if self.split == SV_UNFROZEN {
            return self.base.as_slice()[start..start + len];
        }
        if start < self.split {
            let bl = unsafe atomic::load_usize(&self.blen, 1);
            if start > bl || len > bl - start {
                panic("SplitVec::slice_at: range out of bounds");
            }
            return unsafe Slice::<T> { ptr: self.base.as_ptr() + start, len: len };
        }
        return self.ovf.slice_at(start - self.split, len);
    }

    /// Pad with copies of `v` so a run of `need` fits contiguously (base region: reserve exactly;
    /// frozen spill: keep the run inside one chunk) and return its start.
    pub(package) fn run_start(self: &mut Self, need: usize, v: T) usize {
        if self.split == SV_UNFROZEN || self.base.len() + need <= self.split {
            return self.base.len();
        }
        // straddling the split: pad the base to the pin, then place the run in the overflow
        while self.base.len() < self.split {
            self.base.push(v);
        }
        unsafe atomic::store_usize(&mut self.blen, self.base.len(), 2);
        return self.split + self.ovf.run_start(need, v);
    }

    /// Whether the array is pinned (`freeze`).
    pub(package) const fn frozen(self: &Self) bool {
        return self.split != SV_UNFROZEN;
    }

    /// Pin the base allocation at its CURRENT capacity and route later growth to stable chunks.
    pub(package) const fn freeze(self: &mut Self) {
        // Re-pinning a frozen array would move the split under the entries already spilled past it.
        if self.split != SV_UNFROZEN {
            panic("SplitVec::freeze: the array is frozen already");
        }
        self.split = self.base.capacity();
        self.blen = self.base.len();
        self.fast_len = self.base.len();
    }

    /// Fold the overflow back into the flat base (single-threaded; frontier pointers are dead).
    pub(package) fn thaw(self: &mut Self) {
        if self.split == SV_UNFROZEN {
            return;
        }
        // the frozen push path filled base exactly to the pin before spilling
        if self.ovf.len() != 0 {
            self.base.reserve_exact(self.ovf.len());
        }
        for i in 0..self.ovf.len() {
            self.base.push(*self.ovf.at(i));
        }
        self.ovf.clear();
        self.split = SV_UNFROZEN;
        self.fast_len = 0;
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.base.capacity() * sizeof(T) + self.ovf.retained();
    }

    pub(package) fn clear(self: &mut Self) {
        self.base.clear();
        self.ovf.clear();
        self.split = SV_UNFROZEN;
        self.fast_len = 0;
    }
}

extend<T: Copy + Default> SplitVec<T> {
    /// Unfrozen only: resize the flat base to `n` entries, new ones `T::default()`, in one fill.
    pub(package) fn resize_default(self: &mut Self, n: usize) {
        self.base.resize_default(n);
    }

    /// Clear, then hold `n` default entries, unfrozen. One fill of the flat base.
    pub(package) fn reset_default(self: &mut Self, n: usize) {
        self.clear();
        self.base.resize_default(n);
    }
}

/// `t` after a publication with `map` (final ids and TYPE_NONE pass through).
pub(package) const fn pub_map1(map: &Vector<TypeId>, t: TypeId) TypeId {
    if (t & TYPE_PROV) == 0 {
        return t;
    }
    return map[(t & TYPE_PROV_MASK) as usize];
}

// An obligation's types under publication map `map`.
const fn pub_map_ob(map: &Vector<TypeId>, o: &mut ProjOb) {
    o.owner = pub_map1(map, o.owner);
    for k in 0..o.n {
        o.args[k] = pub_map1(map, o.args[k]);
    }
}

/// Provisional ids: a type interned into a module's pool while the package table is closed carries
/// this bit over its pool index until a publication maps it to a final package id. Final ids stay
/// below TYPE_MAX; the publication aborts the compile past it. Bit 29: the inference solver packs a
/// TypeId into a 30-bit term payload under two tag bits (`infer::it_pub`).
pub(package) const TYPE_PROV: TypeId = 0x20000000;
pub(package) const TYPE_PROV_MASK: TypeId = 0x1FFFFFFF;

/// A dense array index for any id: final ids take the even slots, provisional ids the odd ones, so
/// a memo indexed by type id stays proportional to the ids in use and never grows to `TYPE_PROV`.
pub(package) const fn ty_dense(t: TypeId) usize {
    return (t & TYPE_PROV_MASK) as usize << 1 | (t >> 29 & 1) as usize;
}

/// A memo of three-state answers (unknown, false, true) packed two bits per slot: the slot index
/// is a dense type index, so a per-checker memo over the package id range costs a few kilobytes.
pub(package) const fn memo2_get(v: &Vector<u64>, i: usize) i32 {
    let w = i >> 5;
    if w >= v.len() {
        return -1;
    }
    return (v[w] >> (i & 31) as u64 * 2 & 3) as i32 - 1;
}

pub(package) fn memo2_set(v: &mut Vector<u64>, i: usize, r: bool) {
    let w = i >> 5;
    if v.len() <= w {
        v.resize_default(w + 1);
    }
    let sh = (i & 31) as u64 * 2;
    let val: u64 = pick(r, 2u64, 1u64);
    v[w] = v[w] & ~(3u64 << sh) | val << sh;
}
// The home bucket of `v` in an index of `mask + 1` slots: under TS_COLLIDE one bucket for every value.
@always_inline
const fn ix_home<T: Hash>(v: &T, mask: usize) usize {
    if unsafe TS_COLLIDE {
        return 0;
    }
    return hash(v) as usize & mask;
}

// Rebuild index `ix` over `pool` when it is empty or at the 0.75 load trigger; true when it did.
// The sizing keeps the load after a rebuild strictly under the trigger, so the next call cannot
// rebuild again (an equal load rebuilt on every intern, hits included, until the pool grew past the
// boundary: about 2,000 rebuilds per transpile of the compiler).
fn ix_ready<T: Copy + Hash>(ix: &mut Vector<u32>, used: &mut u32, pool: &ChunkPool<T>) bool {
    if ix.len() != 0 && ((*used) as usize + 1) * 4 < ix.len() * 3 {
        return false;
    }
    let mut cap: usize = 16;
    while cap * 3 <= (pool.len() + 1) * 4 {
        cap = cap * 2;
    }
    ix.clear();
    ix.reserve(cap);
    for _ in 0..cap {
        ix.push(0xFFFFFFFFu32);
    }
    *used = pool.len() as u32;
    let mask = cap - 1;
    for id in 0..pool.len() {
        let mut i = ix_home(pool.at(id), mask);
        while ix[i] != 0xFFFFFFFFu32 {
            i = i + 1 & mask;
        }
        ix.set(i, id as u32);
    }
    return true;
}

// The slot of `v` in index `ix` over `pool` (`*hit`), or the empty slot where it belongs. Under
// TS_ON, counts a hit at `stat` and each extra probe step at `stat + 1`. Requires a ready index.
@always_inline
fn ix_slot<T: Copy + Hash + Eq>(ix: &Vector<u32>, pool: &ChunkPool<T>, v: &T, hit: &mut bool, stat: usize) usize {
    let ts = unsafe TS_ON;
    let mask = ix.len() - 1;
    let ixp = ix.as_slice();
    let pn = pool.len();
    let mut i = ix_home(v, mask);
    loop {
        let idx = ixp[i];
        if idx == 0xFFFFFFFFu32 {
            *hit = false;
            return i;
        }
        if idx as usize < pn && *pool.at(idx as usize) == *v {
            if ts {
                ts_add(stat, 1);
            }
            *hit = true;
            return i;
        }
        if ts {
            ts_add(stat + 1, 1);
        }
        i = i + 1 & mask;
    }
}

// The pool id of `v` through index `ix`, or -1. Read-only: safe on a frozen table.
const fn ix_find<T: Copy + Hash + Eq>(ix: &Vector<u32>, pool: &ChunkPool<T>, v: &T) i64 {
    if ix.len() == 0 {
        return -1;
    }
    let mask = ix.len() - 1;
    let ixp = ix.as_slice();
    let pn = pool.len();
    let mut i = ix_home(v, mask);
    loop {
        let idx = ixp[i];
        if idx == 0xFFFFFFFFu32 {
            return -1;
        }
        if idx as usize < pn && *pool.at(idx as usize) == *v {
            return idx;
        }
        i = i + 1 & mask;
    }
}

pub(package) const TYPE_MAX: TypeId = 0x1FFFFFF0;

/// A type pool: the Ty records, the instance and const-expression side tables, and the
/// open-addressing indexes over them (0xFFFFFFFF = empty slot; the pool entry is the key, so nothing
/// is stored twice, and every hit verifies the entry). Ids are dense insertion-order indices, so
/// identity never depends on the hash. One per module holds provisional types; the package's
/// (`Package.tt`) holds the published ones, `open` while a serial phase may append to it directly.
@derive(Persist)
pub(package) struct TypePool {
    pub(package) tys: ChunkPool<Ty>,
    tix: Vector<u32>,
    tix_used: u32,
    pub(package) insts: ChunkPool<TyInstance>,
    iix: Vector<u32>,
    iix_used: u32,
    /// Canonical forms of const-generic expressions (`{BITS * 2}`), interned by VALUE so two spellings of
    /// the same width are one id -- which is what makes `{(N * 2) * 2}` and `{N * 4}` the same type.
    pub(package) clins: Vector<ConstLin>,
    pub(package) open: bool,
    /// The prelude `Simd` and `Mask` declarations (`std/simd.spc`): an instance of either interns as
    /// its TYPE_SIMD or TYPE_MASK (`vec_of`). Zero before the prelude loads.
    pub(package) simd: DefId,
    pub(package) mask: DefId,
    /// The prelude `simd::Op` and `cpu::Feature` enums: the argument types of `@simd_impl` and
    /// `@target_feature` (`ATTR_EXPR_KINDS`). Node NODE_NONE before the prelude loads.
    pub(package) simd_op: DefId,
    pub(package) cpu_feature: DefId,
}

extend TypePool {
    pub(package) const fn new() TypePool {
        return TypePool { tys: ChunkPool::<Ty>::new(), insts: ChunkPool::<TyInstance>::new() };
    }

    pub(package) fn free(self: &mut Self) {
        self.tys.free();
        self.tix.free();
        self.insts.free();
        self.iix.free();
        self.clins.free();
    }

    pub(package) fn clear(self: &mut Self) {
        self.tys.clear();
        self.tix.clear();
        self.tix_used = 0;
        self.insts.clear();
        self.iix.clear();
        self.iix_used = 0;
        self.clins.clear();
    }

    /// The fixed prefix: slot 0 is TYPE_NONE (kind TYPE_ERROR, qualifier 0), then one TYPE_BUILTIN
    /// per builtin (`Ast::builtin`), then TYPE_ERROR (kind TYPE_ERROR, qualifier 1). Seeds pass
    /// through ty_canon like every interned entry, or their union tail bytes would be whatever the
    /// C compiler left there and byte-identity dedup would miss them.
    pub(package) fn seed(self: &mut Self) {
        let _ = self.insert_ty(Ast::ty_canon(&Ty { kind: TypeKind::TYPE_ERROR, concrete: true }));
        for b in 0..BuiltinType::BT_COUNT as u8 {
            let _ = self.insert_ty(
                Ast::ty_canon(&Ty { kind: TYPE_BUILTIN, concrete: true, as_data: TyAs { builtin: b as BuiltinType } }),
            );
        }
        let e = self.insert_ty(Ast::ty_canon(&Ty { kind: TypeKind::TYPE_ERROR, qualifier: 1, concrete: true }));
        assert(e == TYPE_ERROR, "TYPE_ERROR follows the builtins");
    }

    pub(package) const fn len(self: &Self) usize {
        return self.tys.len();
    }

    pub(package) const fn at(self: &Self, i: usize) &Ty {
        return self.tys.at(i);
    }

    pub(package) const fn ninst(self: &Self) usize {
        return self.insts.len();
    }

    pub(package) const fn instance(self: &Self, i: usize) &TyInstance {
        return self.insts.at(i);
    }

    pub(package) const fn nclin(self: &Self) usize {
        return self.clins.len();
    }

    pub(package) const fn const_lin_at(self: &Self, i: usize) &ConstLin {
        return self.clins.at(i);
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.tys.retained() + self.tix.capacity() * 4 + self.insts.retained() + self.iix.capacity() * 4 + self.clins.capacity() * sizeof(ConstLin);
    }

    fn tix_ready(self: &mut Self) {
        if ix_ready(&mut self.tix, &mut self.tix_used, &self.tys) && unsafe TS_ON {
            ts_add(TS_INTERN_REBUILD, 1);
            ts_add(TS_REBUILD_N, self.tys.len() as u64);
        }
    }

    /// The TYPE_SIMD or TYPE_MASK record an instance of `(module, decl)` over `args` stands for, or a
    /// TYPE_ERROR record when the declaration is neither prelude anchor.
    pub(package) const fn vec_of(self: &Self, module: ModuleId, decl: NodeId, args: []TypeId) Ty {
        if decl == NODE_NONE {
            return Ty { kind: TypeKind::TYPE_ERROR };
        }
        if decl == self.simd.node && module == self.simd.module && args.len() >= 2 {
            return array_ty(TypeKind::TYPE_SIMD, args[0], args[1], self.at(0));
        }
        if decl == self.mask.node && module == self.mask.module && args.len() >= 1 {
            return array_ty(TypeKind::TYPE_MASK, Ast::builtin(BuiltinType::BT_BOOL), args[0], self.at(0));
        }
        return Ty { kind: TypeKind::TYPE_ERROR };
    }

    /// The id of canonical `nt` (`concrete` set), or -1. Read-only: safe on a frozen table.
    pub(package) const fn find_ty(self: &Self, nt: &Ty) i64 {
        return ix_find(&self.tix, &self.tys, nt);
    }

    /// Find or append canonical `nt`.
    pub(package) fn insert_ty(self: &mut Self, nt: Ty) TypeId {
        self.tix_ready();
        let mut hit = false;
        let i = ix_slot(&self.tix, &self.tys, &nt, &mut hit, TS_INTERN_HIT);
        if hit {
            return self.tix[i];
        }
        let id = self.tys.len() as TypeId;
        self.tys.push(nt);
        self.tix.set(i, id);
        self.tix_used = self.tix_used + 1;
        return id;
    }

    /// The index of instance record `it`, or -1. Read-only.
    pub(package) const fn find_inst(self: &Self, it: &TyInstance) i64 {
        return ix_find(&self.iix, &self.insts, it);
    }

    /// Find or append instance record `it`; its index.
    pub(package) fn insert_inst(self: &mut Self, it: &TyInstance) u32 {
        let _ = ix_ready(&mut self.iix, &mut self.iix_used, &self.insts);
        let mut hit = false;
        let i = ix_slot(&self.iix, &self.insts, it, &mut hit, TS_INST_HIT);
        if hit {
            return self.iix[i];
        }
        let idx = self.insts.len() as u32;
        self.insts.push(*it);
        self.iix.set(i, idx);
        self.iix_used = self.iix_used + 1;
        return idx;
    }

    /// The index of const-expression form `l`, or -1 (linear: these are rare).
    pub(package) const fn find_clin(self: &Self, l: &ConstLin) i64 {
        for i in 0..self.clins.len() {
            if const_lin_eq(self.clins.at(i), l) {
                return i as i64;
            }
        }
        return -1;
    }

    pub(package) fn insert_clin(self: &mut Self, l: &ConstLin) u32 {
        let hit = self.find_clin(l);
        if hit >= 0 {
            return hit as u32;
        }
        self.clins.push(*l);
        return self.clins.len() as u32 - 1;
    }

    // Concreteness of a record whose children are this table's ids (one level, reading the
    // children's recorded answer).
    const fn decide_g(self: &Self, ty: &Ty) bool {
        if ty.has_pat() && !self.at(ty.pat() as usize).concrete {
            return false;
        }
        return switch ty.kind {
            TYPE_GENERIC | TYPE_CONST_EXPR | TYPE_FIELD_PROJECTION | TYPE_ASSOC => false,
            TYPE_PATTERN => (ty.as_data.arr.elem == TYPE_NONE || self.at(ty.as_data.arr.elem as usize).concrete) && (ty.as_data.arr.len == TYPE_NONE || self.at(
                ty.as_data.arr.len as usize,
            ).concrete),
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => self.at(ty.as_data.elem as usize).concrete,
            TYPE_ARRAY => !ty.arr_sym() && self.at(ty.as_data.arr.elem as usize).concrete,
            TYPE_SIMD | TYPE_MASK => self.at(ty.as_data.arr.elem as usize).concrete && self.at(
                ty.as_data.arr.len as usize,
            ).concrete,
            TYPE_INSTANCE | TYPE_FUNCTION | TYPE_DYN => {
                let r = ty.rec();
                let mut ok = true;
                if r != NO_REC {
                    let it = self.instance(r as usize);
                    for i in 0..it.n {
                        if !self.at(it.args[i as usize] as usize).concrete {
                            ok = false;
                        }
                    }
                }
                ok
            },
            _ => true,
        };
    }

    /// Intern `t` directly into this table (every child of `t` must already be one of its ids):
    /// the serial stages append final ids this way. Returns the final id.
    pub(package) fn intern_g(self: &mut Self, t: Ty) TypeId {
        let mut nt = Ast::ty_canon(&t);
        nt.concrete = self.decide_g(&t);
        return self.insert_ty(nt);
    }

    pub(package) fn intern_instance_g(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        let v = self.vec_of(module, decl, args);
        if v.kind != TypeKind::TYPE_ERROR {
            return self.intern_g(v);
        }
        let idx = self.insert_inst(&it);
        return self.intern_g(Ty { kind: TYPE_INSTANCE, module: module, as_data: TyAs { inst: idx } });
    }

    pub(package) fn intern_dyn_g(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId, qual: u8) TypeId {
        if decl == NODE_NONE {
            // A `dyn fn` names its signature only: no instance type stands beside it.
            let mut m = args.len();
            if m > 8 {
                m = 8;
            }
            let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
            for j in 0..m {
                it.args[j] = args[j];
            }
            let di = self.insert_inst(&it);
            return self.intern_g(Ty { kind: TYPE_DYN, qualifier: qual, module: module, as_data: TyAs { inst: di } });
        }
        let ii = self.intern_instance_g(module, decl, args);
        let idx = self.at(ii as usize).as_data.inst;
        return self.intern_g(Ty { kind: TYPE_DYN, qualifier: qual, module: module, as_data: TyAs { inst: idx } });
    }

    /// `Ast::intern_assoc` for this table.
    pub(package) fn intern_assoc_g(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        let idx = self.insert_inst(&it);
        return self.intern_g(Ty { kind: TYPE_ASSOC, module: module, as_data: TyAs { inst: idx } });
    }

    /// `Ast::intern_closure_inst` for this table.
    pub(package) fn intern_closure_inst_g(
        self: &mut Self,
        module: ModuleId,
        decl: NodeId,
        owner: NodeId,
        args: []TypeId,
    ) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: owner, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        let idx = self.insert_inst(&it);
        return self.intern_g(
            Ty {
                kind: TYPE_FUNCTION,
                qualifier: FN_INST,
                module: module,
                as_data: TyAs { fnp: TyFn { decl: decl, sig: idx } },
            },
        );
    }

    /// The function-pointer type `qual` of signature record `it` (children already this table's),
    /// canonical as `Ast::intern_sig_rec` makes it.
    pub(package) fn intern_sig_g(self: &mut Self, it: &TyInstance, qual: u8) TypeId {
        let r0 = *self.at(it.args[0] as usize);
        if it.module == 1 && r0.kind == TypeKind::TYPE_BUILTIN && r0.builtin() == BuiltinType::BT_VOID {
            let mut ps = Vector::<TypeId>::with_capacity((rec_len(it) - 1) as usize);
            for i in 0..rec_len(it) - 1 {
                let mut c = *it;
                let mut k = i + 1;
                while k >= 7 && rec_len(&c) > 8 {
                    c = *self.instance(self.at(c.args[7] as usize).as_data.fnp.sig as usize);
                    k = k - 7;
                }
                ps.push(c.args[k as usize]);
            }
            return self.intern_sig_slots_g(&ps, 0, it.decl, qual, it.lts);
        }
        let idx = self.insert_inst(it);
        return self.intern_g(
            Ty { kind: TYPE_FUNCTION, qualifier: qual, as_data: TyAs { fnp: TyFn { decl: NODE_NONE, sig: idx } } },
        );
    }

    // `Ast::intern_sig_i` for this table.
    fn intern_sig_slots_g(self: &mut Self, slots: []TypeId, nret: u32, np: u32, q: u8, lts: u64) TypeId {
        let total = nret + np + lts_slots(lts);
        let mut it = TyInstance { module: nret as ModuleId, decl: np, n: 0, lts: lts };
        if total <= 8 {
            it.n = total as u8;
            for j in 0..total as usize {
                it.args[j] = slots[j];
            }
        } else {
            it.n = 8;
            for j in 0..7usize {
                it.args[j] = slots[j];
            }
            it.args[7] = self.intern_sig_slots_g(slots[7..slots.len()], 0, total - 7, FN_SIG, 0);
        }
        return self.intern_sig_g(&it, q);
    }

    /// `Ast::intern_array` for this table.
    pub(package) fn intern_array_g(self: &mut Self, k: TypeKind, elem: TypeId, lt: TypeId) TypeId {
        let ly = *self.at(lt as usize);
        return self.intern_g(array_ty(k, elem, lt, &ly));
    }

    /// `Ast::const_value` for this table.
    pub(package) fn const_value_g(self: &mut Self, bits: i64, bt: BuiltinType) TypeId {
        return self.intern_g(Ty { kind: TYPE_CONST, qualifier: bt as u8, module: 0, as_data: TyAs { value: bits } });
    }

    pub(package) fn intern_clin_g(self: &mut Self, l: &ConstLin) TypeId {
        let ci = self.insert_clin(l);
        return self.intern_g(Ty { kind: TYPE_CONST_EXPR, module: 0, as_data: TyAs { inst: ci } });
    }
}

/// The syntax of a module's releasable bodies (the block of every function that is not generic,
/// not `const fn`, not an interface member and not a member of a generic `extend`, with the nodes
/// a desugar appends to such a body) and the per-node side tables of those nodes. Ids carry
/// NODE_BODY. The driver frees the arena once the last consumer of body syntax has run
/// (`Ast::release_bodies`); an access after that is a bounds abort.
@derive(Persist)
pub(package) struct BodyArena {
    pub(package) nodes: SplitVec<Node>,
    pub(package) ext: SplitVec<NodeExt>,
    pub(package) children: SplitVec<u32>,
    pub(package) types: SplitVec<u32>,
    pub(package) resolutions: SplitVec<DefId>,
    pub(package) mono_at: Vector<u32>,
    pub(package) dyn_at: Vector<u32>,
    pub(package) deref_at: Vector<u32>,
    /// True once `release_bodies` freed the arena: the module's function nodes still name body
    /// ids, which `valid` rejects; the LSP parses the bodies back from the module's source.
    pub(package) released: bool,
}

extend BodyArena as Free {
    pub fn free(self: &mut Self) {
        self.nodes.free();
        self.ext.free();
        self.children.free();
        self.types.free();
        self.resolutions.free();
        self.mono_at.free();
        self.dyn_at.free();
        self.deref_at.free();
    }
}

extend BodyArena {
    pub(package) fn new() BodyArena {
        return BodyArena {
            nodes: SplitVec::<Node>::new(),
            ext: SplitVec::<NodeExt>::new(),
            children: SplitVec::<u32>::new(),
            types: SplitVec::<u32>::new(),
            resolutions: SplitVec::<DefId>::new(),
        };
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.nodes.retained() + self.ext.retained() + self.children.retained() + self.types.retained() + self.resolutions.retained() + self.mono_at.capacity() * 4 + self.dyn_at.capacity() * 4 + self.deref_at.capacity() * 4;
    }
}

// The bound of a write-lock hand-over's wait for the engine to take the lock (`Ast::wl_yield`).
const WL_SPIN: u32 = 4096;

@derive(Persist)
pub(package) struct Ast {
    pub(package) nodes: SplitVec<Node>,
    /// The payloads the module arena's nodes keep outside themselves (`NodeExt`).
    pub(package) ext: SplitVec<NodeExt>,
    /// An identifier of the module names a vector type or the vector module (the lexer's
    /// `vector_name`): the build loads the vector backend file only then.
    pub(package) names_vectors: bool,
    pub(package) children: SplitVec<u32>,
    /// The body arena (ids tagged NODE_BODY) and the sink `add`/`commit` write to: the parser
    /// turns it on for a releasable body, and a later stage that appends nodes sets it to the
    /// arena of the body it works in (`sink_body`).
    pub(package) b: BodyArena,
    pub(package) sink_body: bool,
    pub(package) scratch: Vector<u32>,
    // Intern serialization for parallel stages: off = single-threaded (no locking). Task-aware
    // (waiters PARK -- a raw mutex here deadlocks under safepoint preemption) and reentrant by
    // task token, because intern_dyn/intern_const_lin nest into intern_type/intern_instance. A reader
    // through a shared `&` takes it too (`closure_env`): the owner and depth are cells.
    pub(package) ilock_on: bool,
    pub(package) ilock_sem: psy::Semaphore,
    pub(package) ilock_state: UnsafeCell<u64>,
    pub(package) ilock_owner: UnsafeCell<usize>,
    pub(package) ilock_depth: cell::Cell<u32>,
    // The module's write lock in the parallel type check (not reentrant): the module's checker
    // holds it while it checks an item, except inside the constant engine, and the engine takes it
    // before it reads the module (`Package::module_ast_const`), so no read meets a table that grows.
    // `wl_want` counts the engine's waits: the checker hands the lock over at its next statement.
    pub(package) wl_sem: psy::Semaphore,
    pub(package) wl_state: UnsafeCell<u64>,
    pub(package) wl_owner: usize,
    pub(package) wl_want: i32,
    // NOTE: a node/module parallel-array split (6 B/entry vs padded 8) was tried and reverted:
    // resolution_def is the compiler's hottest lookup and the second cache line cost ~8 Mcyc of
    // typecheck for a 0.78 MiB saving. Access goes through the accessors below regardless.
    pub(package) resolutions: SplitVec<DefId>,
    /// The module's type pool: every type under module-local identity (`gt` null: the LSP and
    /// standalone checks), or only the provisional types not yet published to the package table.
    pub(package) pool: TypePool,
    /// The package type table (`Package.tt`), null under module-local identity. See `intern_type_i`.
    pub(package) gt: PoolPtr,
    /// Package identity: every distinct type this module touched, in first-touch order, final ids
    /// once published (provisional TYPE_PROV ids until then); the instance records among them; and
    /// the membership bits of the final ids. What the pool enumeration meant before.
    pub(package) used: Vector<TypeId>,
    pub(package) used_inst: Vector<u32>,
    pub(package) used_bits: Vector<u64>,
    /// The provisional types a rolled-back stage created (`used_rollback`), a bit per pool index: the
    /// next intern of one records it as a first touch.
    pub(package) used_spec: Vector<u64>,
    pub(package) types: SplitVec<u32>,
    pub(package) mono: Vector<MonoUse>,
    // Deferred field-projection bound proofs recorded while this module's bodies were checked
    // (owner still symbolic); discharged by callers -- same-module inline, cross-module in the
    // driver's post-typecheck obligation pass.
    pub(package) proj_obs: Vector<ProjOb>,
    // Per call node of a same-module callee: the `proj_obs` length when the inline discharge ran
    // the callee's obligations. A callee checked after its caller (one dependency cycle) records
    // more later; the driver's pass runs those.
    pub(package) ob_seen: Map<u32, u32>,
    pub(package) frame_uses: Vector<FrameUse>,
    // Per call node: its `frame_uses` index plus one (a re-checked call records again in place).
    pub(package) frame_at: Map<u32, u32>,
    // The concrete default-method instances this module's calls demand (`ProjOb.demand`), run once
    // every obligation list is complete.
    pub(package) dmd_uses: Vector<ProjOb>,
    pub(package) ob_guards: Vector<GuardEnt>,
    pub(package) mono_at: Vector<u32>,
    pub(package) method_refs: Vector<MethodRef>,
    pub(package) wide_lits: Vector<WideLit>,
    pub(package) coerces: Vector<CoerceUse>,
    pub(package) coerce_at: Map<u32, u32>,
    pub(package) bound_calls: Vector<BoundCall>,
    pub(package) bound_call_at: Map<u32, u32>,
    pub(package) seq_pats: Vector<SeqPatUse>,
    pub(package) seq_pat_at: Map<u32, u32>,
    pub(package) match_views: Vector<MatchViewUse>,
    pub(package) match_view_at: Map<u32, u32>,
    pub(package) dyn_uses: Vector<DynUse>,
    pub(package) dyn_at: Vector<u32>,
    pub(package) deref_uses: Vector<DerefUse>,
    pub(package) deref_at: Vector<u32>,
    pub(package) attrs: Vector<Attr>,
    attr_ix: Map<u64, u32>, // owner << 8 | kind -> its first `attrs` index
    attr_vals: Vector<AttrVal>, // one per constant-expression attribute, by ascending `attr`
    pub(package) metas: Vector<MetaAttr>,
    pub(package) custom_attrs: Vector<CustomAttr>,
    pub(package) lifetime_decls: Vector<LifetimeDecl>,
    pub(package) lifetime_at: Map<u32, u32>, // owner -> its first `lifetime_decls` index
    pub(package) member_of: Map<NodeId, NodeId>, // extend or interface member -> its top-level container
    pub(package) ghost_at: Map<NodeId, NodeList>, // a struct -> its ghost fields (`ghosts_of`)
    pub(package) ghost_field: Map<NodeId, bool>, // the ghost fields (`is_ghost_field`)
    pub(package) where_bounds: Vector<WhereBound>,
    /// The contract clauses, each owner's contiguous in source order (`contracts_of`).
    pub(package) contracts: Vector<Contract>,
    contract_at: Map<NodeId, u64>, // owner -> start << 32 | end in `contracts`
    /// The functions with type parameters (their own or their extend's) whose bodies hold a
    /// static_assert (the resolver records them): each is evaluated per instance, for a concrete
    /// call (`Interp::defer_inst_assert`) and for every instance the instance graph finds.
    pub(package) assert_fns: Vector<NodeId>,
    /// The calls of a function that needs CPU features (`FN_FEATURES`), checked against the build's
    /// features once every module is typed.
    pub(package) feature_calls: Vector<FeatureCall>,
    /// The `(feature, f)` tuple rows of functions that need CPU features (`FeatureRow`).
    pub(package) feature_rows: Vector<FeatureRow>,
    /// The `unsafe` markers whose necessity depends on CPU features or borrowck E0507 moves.
    pub(package) unsafe_lints: Vector<UnsafeLint>,
    /// Start offsets of `unsafe` markers that borrowck actually used to exempt an E0507 move.
    pub(package) unsafe_e0507_used: Vector<u32>,
    /// The module declares a register type (`@value`).
    pub(package) has_c_value: bool,
    /// A field of the module pins its C member name (`@import` on a header type's field).
    pub(package) has_member_pins: bool,
    /// The module contains at least one struct-body or struct-literal `inline for` (`NODE_FIELD_FOR`).
    pub(package) has_gen_syntax: bool,
    // Per call node: the (fmod<<40 | fdecl<<8 | skip) the borrow-check pass replays from typechecking.
    pub(package) call_info: Map<u32, u64>,
    /// The associated type bindings of each type path that has some (`Add<i32, Output = T>`), by
    /// node: few paths have one.
    pub(package) path_bindings: Map<u32, NodeList>,
    /// What a call's arguments make the callee's lifetimes outlive (`TypeChecker::tc_lt_call_export`):
    /// `(span key, sup token, sub token, next)` quadruples, `next` the index + 1 of the call's next
    /// one (0: none); `call_lt_at` maps a call's span key (`start << 32 | end`) to its first + 1.
    pub(package) call_lts: Vector<u64>,
    pub(package) call_lt_at: Map<u64, u32>,
    /// Per operator node: the method the type checker chose, as (module << 32 | node). Two conformances
    /// may provide one operator for different right operands, so the NAME no longer identifies it and
    /// codegen must not resolve it a second time.
    pub(package) op_method: Map<u32, u64>,
    /// The `[T; N]` index nodes outside `unsafe` whose index is not a constant: lowering checks the
    /// index at run time, and an index out of bounds panics, as a view's does.
    pub(package) checked_index: Set<u32>,
    /// The `E::V` value paths whose bare `V` names another binding in scope (a local, an item, an
    /// import): the lint that writes `V` for `E::V` skips them.
    pub(package) bare_taken: Set<u32>,
    /// While set, `set_type` logs each write in `tlog` as `node << 32 | its type before`: a second
    /// check of one body reads the nodes it typed (deferred inference, `fmt -s`).
    pub(package) tlog_on: bool,
    pub(package) tlog: Vector<u64>,
    /// `fmt -s`: the texts of function bodies the checker tries without (`SimpCand`), by start.
    pub(package) simp_cands: Vector<SimpCand>,
    /// `fmt -s` (`tc::SIMP_CONFIRM`): the span start of each function whose body check reported an error.
    pub(package) simp_errs: Vector<u32>,
    /// Per integer constant pattern (a literal-pattern value or a range bound): its value in the
    /// matched type, as two's complement bits. The pattern matrix reads values here, so a named or
    /// associated constant, a limit and every literal spelling take part in coverage.
    pub(package) pat_vals: Map<u32, u64>,
    /// Resolutions a later stage seeded on identifiers it synthesized (a desugar names its callee
    /// and locals by resolution, never by text); `init_resolutions` re-applies them so a re-resolve
    /// of the retained arena keeps them.
    pub(package) seeds: Vector<Seed>,
    /// Field accesses, struct-literal fields, and struct-pattern fields resolved against a concrete
    /// generative struct instance during typecheck; rewritten to real synthesized `NODE_FIELD` DefIds
    /// by `gen_struct::desugar_package` before borrowck.
    pub(package) gen_field_refs: Vector<GenFieldRef>,
    /// Method references resolved against a generative `extend` block during typecheck; rewritten to
    /// synthesized concrete `NODE_FUNCTION` DefIds by `gen_struct::desugar_package` before borrowck.
    pub(package) gen_method_refs: Vector<GenMethodRef>,
    /// `Reflect::annotated::<A>()` / `Reflect::annotated_fns::<A, F>()` discovery queries in this module.
    pub(package) annotated_queries: Vector<AnnQuery>,
    /// `s.field` column slice projections recorded during typecheck and lowered by `gen_struct::desugar_package`.
    pub(package) soa_col_projs: Vector<SoaColProj>,
    /// `s[i]` virtual element index uses recorded during typecheck and lowered by `gen_struct::desugar_package`.
    pub(package) soa_elems: Vector<SoaElemUse>,
    /// `for p in s` virtual element loops recorded during typecheck and lowered by `gen_struct::desugar_package`.
    pub(package) soa_fors: Vector<SoaForLoop>,
    /// Calls to `@caller_location` functions omitting the trailing `Caller` arg; materialized post-typecheck.
    pub(package) caller_loc_calls: Vector<CallerLocCall>,
    /// The tables freed at their last reader in a batch build: the body-arena entries of
    /// `call_info` and `mono` with the bodies (`release_body_facts`), `method_refs` and `seeds`
    /// after the checks (`release_checked_tables`).
    pub(package) call_info_rel: Released,
    pub(package) mono_rel: Released,
    pub(package) method_refs_rel: Released,
    pub(package) seeds_rel: Released,
    /// The distinct type arguments of the body-arena `mono` entries `release_body_facts` freed:
    /// what the emission liveness reads of them.
    pub(package) mono_live: Vector<TypeId>,
    /// Saved `(start << 32 | end)` spans of released body-arena nodes needed after `release_bodies()`
    /// (`function.body` for `tuc::shapes`, `contracts` expr/owner spans, closure owner spans).
    pub(package) body_spans: Map<u32, u64>,
    /// What the emitter reads of a closure after its body syntax is released: recorded by the
    /// checker (`record_closure`), the mutable-capture mask finalized by the borrow checker.
    pub(package) closure_facts: Vector<ClosureFact>,
    pub(package) cap_facts: Vector<CapFact>,
    /// `closure << 32 | lifetime param` for each enclosing function's lifetime a closure's body names
    /// (recorded by the resolver): the closure value holds that region.
    pub(package) closure_lts: Vector<u64>,
    pub(package) closure_at: Map<u32, u32>,
    /// `free` methods' touched declarations, `fn << 32 | decl` for every module declaration a
    /// node inside the method's body resolves to (`record_free_touch`): the free-glue emission
    /// completes a `free` that leaves an owning field untouched, after the body syntax is gone.
    pub(package) free_touched: Vector<u64>,
    /// `call << 32 | ref` for each ghost variable (`ghost_refs`) and specification type (`ghost_types`)
    /// an argument of a call names whose callee the resolver cannot name (a method, a path): ghost
    /// code when the type check finds a lemma, else an error (`TypeChecker::tc_ghost_call`).
    pub(package) ghost_refs: Vector<u64>,
    pub(package) ghost_types: Vector<u64>,
    /// Per declaration (`dense` index): the last node that resolves to it, built once when the
    /// module's type check closes (`TypeChecker::tc_build_last_use`) for every later checker of
    /// the module (the borrow jobs share it; a checker without it builds its own).
    pub(package) last_use: Vector<NodeId>,
    pub(package) root: NodeId,
    /// The module arena's first node past the declarations: the pinned bodies parse after the root
    /// (`Parser::parse_deferred`), so an edit inside one keeps every declaration's id.
    pub(package) decl_end: u32,
    pub(package) module: ModuleId,
    /// The sugar-keyword marker kinds the parser built (`SUGAR_*` bits). The loader pulls in each
    /// kind's runtime module from it; zero lets the HIR lowering skip its whole-arena marker scan.
    pub(package) sugar_marks: u32,
    /// The module arena's length when the HIR lowering started: every node at or past it was
    /// appended by a desugar or a checker rewrite inside the body it extends, so it belongs to
    /// the item under check (the parse-time item ranges do not cover it).
    pub(package) hir_base: u32,
    /// The body arena's length when the HIR lowering started: `hir_base` for the bodies.
    pub(package) hir_body: u32,
    /// LSP: fingerprint of the module arena's declaration shape right after platform filtering
    /// (node kinds + child ids), so incremental edits check shape stability without reparsing the old source.
    pub(package) shape_hash: u64,
    pub(package) shape_nodes: u32,
    pub(package) shape_children: u32,
    /// In parse order: every `if` whose condition the build constants alone decide, and every
    /// `switch` over PLATFORM, ARCH or ENDIAN whose arms they decide. The platform filter replaces
    /// each by its taken branch (`Package::prune_build_sites`).
    pub(package) bc_sites: Vector<NodeId>,
    pub(package) bc_errs: Vector<BcErr>,
    /// Every site the platform filter replaced, in prune order.
    pub(package) bc_cuts: Vector<BcCut>,
    /// The source the build settings remove, sorted, none inside another: each gated-out item or member and
    /// each branch of a decided site that is not taken. The language server shows it as inactive.
    pub(package) bc_dead: Vector<tok::Span>,
    /// The sorted distinct `str::hash` of every identifier in the removed source text: the removed
    /// code is never resolved, so the lints that count uses treat these names as used.
    pub(package) bc_names: Vector<u64>,
    /// The steps of this module's written const-generic expressions over generic parameters
    /// (`ConstStep`), each item's published by its check before its Checked state, and their
    /// count: the constant evaluator reads them from other workers (`steps_of`).
    pub(package) csteps: Vector<ConstStep>,
    csteps_n: usize,
}

// Bootstrap constraint: the release compiler skips fields it never typed when it synthesizes a
// destructor, and leaks `call_info`, `op_method` and `pat_vals`.
extend Ast as Free {
    pub fn free(self: &mut Self) {
        self.nodes.free();
        self.ext.free();
        self.children.free();
        self.b.free();
        self.scratch.free();
        self.ilock_sem.free();
        self.wl_sem.free();
        self.resolutions.free();
        self.pool.free();
        self.used.free();
        self.used_inst.free();
        self.used_bits.free();
        self.used_spec.free();
        self.types.free();
        self.mono.free();
        self.proj_obs.free();
        self.frame_uses.free();
        self.frame_at.free();
        self.dmd_uses.free();
        self.ob_guards.free();
        self.mono_at.free();
        self.method_refs.free();
        self.wide_lits.free();
        self.coerces.free();
        self.coerce_at.free();
        self.bound_calls.free();
        self.bound_call_at.free();
        self.seq_pats.free();
        self.seq_pat_at.free();
        self.match_views.free();
        self.match_view_at.free();
        self.dyn_uses.free();
        self.dyn_at.free();
        self.deref_uses.free();
        self.deref_at.free();
        self.attrs.free();
        self.metas.free();
        self.custom_attrs.free();
        self.lifetime_decls.free();
        self.lifetime_at.free();
        self.attr_ix.free();
        self.attr_vals.free();
        self.member_of.free();
        self.ghost_at.free();
        self.ghost_field.free();
        self.where_bounds.free();
        self.contracts.free();
        self.contract_at.free();
        self.assert_fns.free();
        self.feature_calls.free();
        self.unsafe_lints.free();
        self.unsafe_e0507_used.free();
        self.call_info.free();
        self.path_bindings.free();
        self.call_lts.free();
        self.call_lt_at.free();
        self.op_method.free();
        self.checked_index.free();
        self.bare_taken.free();
        self.tlog.free();
        self.simp_cands.free();
        self.simp_errs.free();
        self.pat_vals.free();
        self.seeds.free();
        self.closure_facts.free();
        self.closure_lts.free();
        self.cap_facts.free();
        self.closure_at.free();
        self.free_touched.free();
        self.ghost_refs.free();
        self.ghost_types.free();
        self.bc_sites.free();
        self.bc_errs.free();
        self.bc_cuts.free();
        self.bc_dead.free();
        self.bc_names.free();
        self.body_spans.free();
        self.csteps.free();
    }
}

extend Ast {
    /// Whether identifier text `name` occurs in code the platform filter removed.
    pub(package) const fn bc_removed_name(self: &Self, name: str) bool {
        return self.bc_names.len() != 0 && self.bc_names.binary_search(&fnv(name)).is_ok();
    }

    /// The span branch `b` was written with: a decided site's cut keeps it after the site took its branch's.
    pub(package) fn written_span(self: &Self, b: NodeId) tok::Span {
        for i in 0..self.bc_cuts.len() {
            if self.bc_cuts[i].node == b {
                return self.bc_cuts[i].span;
            }
        }
        return self.at_const(b).span;
    }

    /// Sort `bc_dead` and drop each span inside an earlier one.
    pub(package) fn settle_dead(self: &mut Self) {
        self.bc_dead.sort_by(
            |x: &tok::Span, y: &tok::Span| if x.start != y.start {
                x.start.cmp(&y.start)
            } else {
                y.end.cmp(&x.end)
            },
        );
        let mut w: usize = 0;
        for i in 0..self.bc_dead.len() {
            let s = self.bc_dead[i];
            if w == 0 || s.end > self.bc_dead[w - 1].end {
                self.bc_dead.set(w, s);
                w += 1;
            }
        }
        self.bc_dead.truncate(w);
    }

    /// Whether node `id` (source span `sp`) is or holds a site the platform filter replaced.
    pub(package) const fn bc_cut_at(self: &Self, id: NodeId, sp: tok::Span) bool {
        for i in 0..self.bc_cuts.len() {
            let c = self.bc_cuts[i];
            if c.node == id || c.span.start >= sp.start && c.span.end <= sp.end {
                return true;
            }
        }
        return false;
    }

    pub(package) fn new(token_count: usize) Ast {
        let mut a = Ast {
            nodes: SplitVec::<Node>::new(),
            ext: SplitVec::<NodeExt>::new(),
            children: SplitVec::<u32>::new(),
            b: BodyArena::new(),
            ilock_sem: psy::Semaphore::new(0),
            ilock_state: UnsafeCell::<u64>::new(0),
            ilock_owner: UnsafeCell::<usize>::new(0),
            ilock_depth: cell::Cell::<u32>::new(0),
            wl_sem: psy::Semaphore::new(0),
            wl_state: UnsafeCell::<u64>::new(0),
            resolutions: SplitVec::<DefId>::new(),
            types: SplitVec::<u32>::new(),
            pool: TypePool::new(),
        };
        // Keep node reserves near the upper end of real corpora so large modules (prove, opt,
        // typechecker) avoid multi-megabyte doubling reallocations in `Ast::add`.
        a.nodes.reserve(token_count * 3 / 16);
        a.b.nodes.reserve(token_count * 3 / 4);
        a.children.reserve(token_count / 12);
        a.b.children.reserve(token_count / 6);
        a.nodes.push(Node { kind: NODE_NONE_KIND });
        return a;
    }

    pub(package) fn add(self: &mut Self, node: Node) NodeId {
        if self.sink_body {
            return self.b.nodes.push_idx(node) as NodeId | NODE_BODY;
        }
        return self.nodes.push_idx(node) as NodeId;
    }

    /// Add a node of `kind` whose payload `data` it keeps outside itself (`NodeExt`), in the arena
    /// `add` writes to.
    pub(package) fn add_ext(self: &mut Self, kind: NodeKind, span: tok::Span, data: NodeExt) NodeId {
        let sv = if self.sink_body {
            &mut self.b.ext
        } else {
            &mut self.ext
        };
        let x = sv.len() as u32;
        let name = switch kind {
            NODE_FUNCTION => data.function.name,
            NODE_STRUCT | NODE_ENUM => data.aggregate.name,
            NODE_INTERFACE => data.interface_def.name,
            NODE_GENERIC_PARAM => data.generic_param.name,
            _ => NODE_NONE,
        };
        sv.push(data);
        return self.add(Node { kind: kind, span: span, as_data: NodeAs { ext: ExtRef { name: name, at: x } } });
    }

    /// True when `id` names the body arena.
    @always_inline
    pub(package) const fn in_body(id: NodeId) bool {
        return (id & NODE_BODY) != 0;
    }

    /// True when module-arena node `id` lies past the declarations (`decl_end`): in a pinned body, or
    /// appended later.
    pub(package) const fn past_decls(self: &Self, id: NodeId) bool {
        return self.decl_end != 0 && !Ast::in_body(id) && id >= self.decl_end;
    }

    /// Node count over both arenas; `nth_id` enumerates them (module arena first).
    @always_inline
    pub(package) const fn nnodes(self: &Self) usize {
        return self.nodes.len() + self.b.nodes.len();
    }
    @always_inline
    pub(package) const fn nth_id(self: &Self, k: usize) NodeId {
        return Ast::nth_id_n(self.nodes.len(), k);
    }
    /// `nth_id` over a hoisted module-arena count `nb` (a hot scan keeps it in a register).
    @always_inline
    pub(package) const fn nth_id_n(nb: usize, k: usize) NodeId {
        if k < nb {
            return k as NodeId;
        }
        return (k - nb) as NodeId | NODE_BODY;
    }
    /// The dense index of `id` in the `nth_id` order, for a scan's per-node scratch table.
    @always_inline
    pub(package) const fn dense(self: &Self, id: NodeId) usize {
        if (id & NODE_BODY) != 0 {
            return self.nodes.len() + (id & NODE_BODY_MASK) as usize;
        }
        return id as usize;
    }
    /// How `where_bounds[w]` bounds the type parameter `gp` for code at `at` (NODE_NONE: no body):
    /// WHERE_NONE when its type is not `gp`; WHERE_OWN for the function's own parameter, which holds
    /// wherever that parameter is visible; WHERE_IN / WHERE_OUT for an enclosing extend's or
    /// interface's parameter, which holds only inside the function (closures included), so the answer
    /// depends on `at`.
    pub(package) fn where_scope(self: &Self, w: usize, gp: NodeId, at: NodeId) u8 {
        let wb = *self.where_bounds.at(w);
        if self.resolution(self.at_const(wb.pred).as_data.where_predicate.ty) != gp {
            return WHERE_NONE;
        }
        let fd = self.at_const(wb.func);
        let gens = self.ext(wb.func).function.generics;
        for i in 0..gens.len {
            if self.list(gens)[i as usize] == gp {
                return WHERE_OWN;
            }
        }
        if at == NODE_NONE || !self.valid(at) {
            return WHERE_OUT;
        }
        let s = self.at_const(at).span.start;
        if fd.span.start <= s && s < fd.span.end {
            return WHERE_IN;
        }
        return WHERE_OUT;
    }

    /// True when `id` names a node of this module (either arena).
    @always_inline
    pub(package) const fn valid(self: &Self, id: NodeId) bool {
        if (id & NODE_BODY) != 0 {
            return (id & NODE_BODY_MASK) as usize < self.b.nodes.len();
        }
        return id as usize < self.nodes.len();
    }

    /// Pin both arenas' allocations before a parallel stage appends (see SplitVec::freeze).
    pub(package) const fn freeze_nodes(self: &mut Self) {
        self.nodes.freeze();
        self.ext.freeze();
        self.children.freeze();
        self.b.nodes.freeze();
        self.b.ext.freeze();
        self.b.children.freeze();
    }
    pub(package) fn thaw_nodes(self: &mut Self) {
        self.nodes.thaw();
        self.ext.thaw();
        self.children.thaw();
        self.b.nodes.thaw();
        self.b.ext.thaw();
        self.b.children.thaw();
    }
    pub(package) const fn freeze_resolutions(self: &mut Self) {
        self.resolutions.freeze();
        self.b.resolutions.freeze();
        self.types.freeze();
        self.b.types.freeze();
    }
    pub(package) fn thaw_resolutions(self: &mut Self) {
        self.resolutions.thaw();
        self.b.resolutions.thaw();
        self.types.thaw();
        self.b.types.thaw();
    }

    /// Free the body arena: the checked release point of body syntax. Every later read of a
    /// NODE_BODY id aborts on bounds. The seeds aimed at body nodes go with it: a parse-back
    /// (`lsp::analysis`) lowers and checks those bodies again, which seeds them again.
    /// Return the source span of `id`, falling back to `body_spans` after `release_bodies()`.
    pub(package) fn span_of_node(self: &Self, id: NodeId) tok::Span {
        if self.valid(id) {
            return self.at_const(id).span;
        }
        if let Some(sp) = self.body_spans.get(&id) {
            return tok::Span::new((*sp >> 32) as u32, (*sp & 0xFFFFFFFFu64) as u32);
        }
        return tok::Span::new(0, 0);
    }

    pub(package) fn release_bodies(self: &mut Self) {
        if !self.b.released && self.b.nodes.len() != 0 {
            let nb = pick(self.decl_end != 0, self.decl_end as usize, self.nodes.len());
            for id in 0..nb {
                if self.at_const(id as NodeId).kind == NodeKind::NODE_FUNCTION {
                    let b = self.ext(id as NodeId).function.body;
                    if b != NODE_NONE && Ast::in_body(b) && self.valid(b) {
                        let bs = self.at_const(b).span;
                        self.body_spans.insert(b, bs.start as u64 << 32 | bs.end as u64);
                    }
                }
            }
            for i in 0..self.contracts.len() {
                let c = *self.contracts.at(i);
                if c.expr != NODE_NONE && Ast::in_body(c.expr) && self.valid(c.expr) {
                    let sp = self.at_const(c.expr).span;
                    self.body_spans.insert(c.expr, sp.start as u64 << 32 | sp.end as u64);
                }
                if c.owner != NODE_NONE && Ast::in_body(c.owner) && self.valid(c.owner) {
                    let sp = self.at_const(c.owner).span;
                    self.body_spans.insert(c.owner, sp.start as u64 << 32 | sp.end as u64);
                }
            }
            for i in 0..self.closure_facts.len() {
                let cid = self.closure_facts.at(i).node;
                if cid != NODE_NONE && Ast::in_body(cid) && self.valid(cid) {
                    let sp = self.at_const(cid).span;
                    self.body_spans.insert(cid, sp.start as u64 << 32 | sp.end as u64);
                }
            }
        }
        self.b.free();
        self.b = BodyArena::new();
        self.b.released = true;
        let mut w: usize = 0;
        for i in 0..self.seeds.len() {
            let sd = *self.seeds.at(i);
            if !Ast::in_body(sd.at) {
                self.seeds.set(w, sd);
                w += 1;
            }
        }
        self.seeds.truncate(w);
    }

    /// LSP closed-module compaction: drop codegen-only / transient tables and dead body-arena
    /// side-table entries that no LSP query or cross-module check reads once a module's bodies
    /// are released, and trim excess capacity from retained module-arena SplitVecs and vectors.
    pub(package) fn compact_closed(self: &mut Self) {
        self.scratch = Vector::<u32>::new();
        self.tlog = Vector::<u64>::new();
        self.simp_cands = Vector::<SimpCand>::new();
        self.simp_errs = Vector::<u32>::new();
        self.last_use = Vector::<NodeId>::new();
        self.closure_facts = Vector::<ClosureFact>::new();
        self.cap_facts = Vector::<CapFact>::new();
        self.closure_lts = Vector::<u64>::new();
        self.closure_at = Map::<u32, u32>::new();
        self.free_touched = Vector::<u64>::new();
        self.used = Vector::<TypeId>::new();
        self.used_inst = Vector::<u32>::new();
        self.used_bits = Vector::<u64>::new();
        self.used_spec = Vector::<u64>::new();
        self.checked_index = Set::<u32>::new();
        self.bare_taken = Set::<u32>::new();
        self.feature_calls = Vector::<FeatureCall>::new();
        self.feature_rows = Vector::<FeatureRow>::new();
        self.unsafe_lints = Vector::<UnsafeLint>::new();
        self.unsafe_e0507_used = Vector::<u32>::new();
        self.proj_obs = Vector::<ProjOb>::new();
        self.ob_seen = Map::<u32, u32>::new();
        self.frame_uses = Vector::<FrameUse>::new();
        self.frame_at = Map::<u32, u32>::new();
        self.dmd_uses = Vector::<ProjOb>::new();
        self.ob_guards = Vector::<GuardEnt>::new();
        self.call_lts = Vector::<u64>::new();
        self.call_lt_at = Map::<u64, u32>::new();
        self.ghost_refs = Vector::<u64>::new();
        self.ghost_types = Vector::<u64>::new();
        if self.b.released {
            if self.contracts.len() == 0 {
                self.body_spans = Map::<u32, u64>::new();
            } else if self.body_spans.len() != 0 {
                let mut bs = Map::<u32, u64>::new();
                for i in 0..self.contracts.len() {
                    let c = *self.contracts.at(i);
                    if c.expr != NODE_NONE && Ast::in_body(c.expr) {
                        if let Some(v) = self.body_spans.get(&c.expr) {
                            bs.insert(c.expr, *v);
                        }
                    }
                    if c.owner != NODE_NONE && Ast::in_body(c.owner) {
                        if let Some(v) = self.body_spans.get(&c.owner) {
                            bs.insert(c.owner, *v);
                        }
                    }
                }
                self.body_spans = bs;
            }
            let mut ci = Map::<u32, u64>::new();
            for k in self.call_info.keys() {
                if !Ast::in_body(*k) {
                    ci.insert(*k, *self.call_info.get(k).unwrap());
                }
            }
            self.call_info = ci;
            let mut om = Map::<u32, u64>::new();
            for k in self.op_method.keys() {
                if !Ast::in_body(*k) {
                    om.insert(*k, *self.op_method.get(k).unwrap());
                }
            }
            self.op_method = om;
            let mut pv = Map::<u32, u64>::new();
            for k in self.pat_vals.keys() {
                if !Ast::in_body(*k) {
                    pv.insert(*k, *self.pat_vals.get(k).unwrap());
                }
            }
            self.pat_vals = pv;
            let mut mk = Vector::<MonoUse>::new();
            let mut m_max: usize = 0;
            for i in 0..self.mono.len() {
                let u = *self.mono.at(i);
                if !Ast::in_body(u.node) && u.node as usize < self.mono_at.len() && self.mono_at[u.node as usize] == i as u32 + 1 {
                    self.mono_at[u.node as usize] = mk.len() as u32 + 1;
                    if u.node as usize + 1 > m_max {
                        m_max = u.node as usize + 1;
                    }
                    mk.push(u);
                }
            }
            self.mono = mk;
            if self.mono.len() == 0 {
                self.mono_at = Vector::<u32>::new();
            } else {
                self.mono.shrink_to_fit();
                self.mono_at.truncate(m_max);
                self.mono_at.shrink_to_fit();
            }
            let mut dk = Vector::<DynUse>::new();
            let mut d_max: usize = 0;
            for i in 0..self.dyn_uses.len() {
                let u = *self.dyn_uses.at(i);
                if !Ast::in_body(u.node) && u.node as usize < self.dyn_at.len() && self.dyn_at[u.node as usize] == i as u32 + 1 {
                    self.dyn_at[u.node as usize] = dk.len() as u32 + 1;
                    if u.node as usize + 1 > d_max {
                        d_max = u.node as usize + 1;
                    }
                    dk.push(u);
                }
            }
            self.dyn_uses = dk;
            if self.dyn_uses.len() == 0 {
                self.dyn_at = Vector::<u32>::new();
            } else {
                self.dyn_uses.shrink_to_fit();
                self.dyn_at.truncate(d_max);
                self.dyn_at.shrink_to_fit();
            }
            let mut rk = Vector::<DerefUse>::new();
            let mut r_max: usize = 0;
            for i in 0..self.deref_uses.len() {
                let u = *self.deref_uses.at(i);
                if !Ast::in_body(u.node) && u.node as usize < self.deref_at.len() && self.deref_at[u.node as usize] == i as u32 + 1 {
                    self.deref_at[u.node as usize] = rk.len() as u32 + 1;
                    if u.node as usize + 1 > r_max {
                        r_max = u.node as usize + 1;
                    }
                    rk.push(u);
                }
            }
            self.deref_uses = rk;
            if self.deref_uses.len() == 0 {
                self.deref_at = Vector::<u32>::new();
            } else {
                self.deref_uses.shrink_to_fit();
                self.deref_at.truncate(r_max);
                self.deref_at.shrink_to_fit();
            }
            let mut ck = Vector::<CoerceUse>::new();
            let mut cm = Map::<u32, u32>::new();
            for i in 0..self.coerces.len() {
                let u = *self.coerces.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.coerce_at.get(&u.node) {
                        if *p == i as u32 {
                            cm.insert(u.node, ck.len() as u32);
                            ck.push(u);
                        }
                    }
                }
            }
            self.coerces = ck;
            self.coerce_at = cm;
            let mut bk = Vector::<BoundCall>::new();
            let mut bm = Map::<u32, u32>::new();
            for i in 0..self.bound_calls.len() {
                let u = *self.bound_calls.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.bound_call_at.get(&u.node) {
                        if *p == i as u32 {
                            bm.insert(u.node, bk.len() as u32);
                            bk.push(u);
                        }
                    }
                }
            }
            self.bound_calls = bk;
            self.bound_call_at = bm;
            let mut sk = Vector::<SeqPatUse>::new();
            let mut sm = Map::<u32, u32>::new();
            for i in 0..self.seq_pats.len() {
                let u = *self.seq_pats.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.seq_pat_at.get(&u.node) {
                        if *p == i as u32 {
                            sm.insert(u.node, sk.len() as u32);
                            sk.push(u);
                        }
                    }
                }
            }
            self.seq_pats = sk;
            self.seq_pat_at = sm;
            let mut mvk = Vector::<MatchViewUse>::new();
            let mut mvm = Map::<u32, u32>::new();
            for i in 0..self.match_views.len() {
                let u = *self.match_views.at(i);
                if !Ast::in_body(u.node) {
                    if let Some(p) = self.match_view_at.get(&u.node) {
                        if *p == i as u32 {
                            mvm.insert(u.node, mvk.len() as u32);
                            mvk.push(u);
                        }
                    }
                }
            }
            self.match_views = mvk;
            self.match_view_at = mvm;
            let mut wk = Vector::<WideLit>::new();
            for i in 0..self.wide_lits.len() {
                let u = *self.wide_lits.at(i);
                if !Ast::in_body(u.node) {
                    wk.push(u);
                }
            }
            self.wide_lits = wk;
            self.coerces.shrink_to_fit();
            self.bound_calls.shrink_to_fit();
            self.seq_pats.shrink_to_fit();
            self.match_views.shrink_to_fit();
            self.wide_lits.shrink_to_fit();
        }
        self.attrs.shrink_to_fit();
        self.attr_vals.shrink_to_fit();
        self.metas.shrink_to_fit();
        self.custom_attrs.shrink_to_fit();
        self.lifetime_decls.shrink_to_fit();
        self.where_bounds.shrink_to_fit();
        self.contracts.shrink_to_fit();
        self.seeds.shrink_to_fit();
        if self.method_refs.len() > 1 {
            self.method_refs.sort_by(
                |a: &MethodRef, b: &MethodRef| {
                    if a.owner != b.owner {
                        return pick(a.owner < b.owner, -1, 1);
                    }
                    if a.callee.module != b.callee.module {
                        return pick(a.callee.module < b.callee.module, -1, 1);
                    }
                    if a.callee.node != b.callee.node {
                        return pick(a.callee.node < b.callee.node, -1, 1);
                    }
                    return 0;
                },
            );
            let mut mw: usize = 1;
            for i in 1..self.method_refs.len() {
                let prev = *self.method_refs.at(mw - 1);
                let cur = *self.method_refs.at(i);
                if cur.owner != prev.owner || cur.callee.module != prev.callee.module || cur.callee.node != prev.callee.node {
                    self.method_refs.set(mw, cur);
                    mw += 1;
                }
            }
            self.method_refs.truncate(mw);
        }
        self.method_refs.shrink_to_fit();
        self.nodes.shrink_to_fit();
        self.ext.shrink_to_fit();
        self.children.shrink_to_fit();
        self.resolutions.shrink_to_fit();
        self.types.shrink_to_fit();
    }

    /// Evacuate small (<= 32640 B) retained buffers and maps from abandoned worker slabs and
    /// fragmented compile-time slabs onto densely packed main-thread slabs.
    pub(package) fn repack_small(self: &mut Self) {
        self.nodes.repack_small();
        self.ext.repack_small();
        self.children.repack_small();
        self.resolutions.repack_small();
        self.types.repack_small();
        repack_small_vec(&mut self.mono);
        repack_small_vec(&mut self.mono_at);
        repack_small_vec(&mut self.method_refs);
        repack_small_vec(&mut self.wide_lits);
        repack_small_vec(&mut self.coerces);
        repack_small_vec(&mut self.bound_calls);
        repack_small_vec(&mut self.seq_pats);
        repack_small_vec(&mut self.match_views);
        repack_small_vec(&mut self.dyn_uses);
        repack_small_vec(&mut self.dyn_at);
        repack_small_vec(&mut self.deref_uses);
        repack_small_vec(&mut self.deref_at);
        repack_small_vec(&mut self.attrs);
        repack_small_vec(&mut self.attr_vals);
        repack_small_vec(&mut self.metas);
        repack_small_vec(&mut self.custom_attrs);
        repack_small_vec(&mut self.lifetime_decls);
        repack_small_vec(&mut self.where_bounds);
        repack_small_vec(&mut self.contracts);
        repack_small_vec(&mut self.assert_fns);
        repack_small_vec(&mut self.seeds);
        repack_small_vec(&mut self.gen_field_refs);
        repack_small_vec(&mut self.gen_method_refs);
        repack_small_vec(&mut self.annotated_queries);
        repack_small_vec(&mut self.soa_col_projs);
        repack_small_vec(&mut self.soa_elems);
        repack_small_vec(&mut self.soa_fors);
        repack_small_vec(&mut self.caller_loc_calls);
        repack_small_vec(&mut self.mono_live);
        repack_small_map(&mut self.coerce_at);
        repack_small_map(&mut self.bound_call_at);
        repack_small_map(&mut self.seq_pat_at);
        repack_small_map(&mut self.match_view_at);
        repack_small_map(&mut self.attr_ix);
        repack_small_map(&mut self.lifetime_at);
        repack_small_map(&mut self.member_of);
        repack_small_map(&mut self.ghost_at);
        repack_small_map(&mut self.ghost_field);
        repack_small_map(&mut self.contract_at);
        repack_small_map(&mut self.call_info);
        repack_small_map(&mut self.path_bindings);
        repack_small_map(&mut self.op_method);
        repack_small_map(&mut self.pat_vals);
        repack_small_map(&mut self.body_spans);
    }

    /// Free the whole module's syntax (`Package::release_syntax`): its arenas, side tables and type pool. The
    /// module's own facts stay (`names_vectors`, ...: the backend reads them). A later read of one of its
    /// nodes aborts on bounds.
    pub(package) fn release_all(self: &mut Self) {
        let old = replace(self, Ast::new(0));
        self.nodes.clear();
        self.b.released = true;
        self.module = old.module;
        self.root = old.root;
        self.decl_end = old.decl_end;
        self.names_vectors = old.names_vectors;
        self.sink_body = old.sink_body;
        self.has_c_value = old.has_c_value;
        self.has_member_pins = old.has_member_pins;
        self.has_gen_syntax = old.has_gen_syntax;
        self.sugar_marks = old.sugar_marks;
        self.hir_base = old.hir_base;
        self.hir_body = old.hir_body;
    }

    /// Free the `call_info` and `mono` entries of body-arena nodes once the body arena is released
    /// (batch builds): no later pass reads a body node. The freed entries' distinct type arguments
    /// stay in `mono_live`, which the emission liveness reads.
    pub(package) fn release_body_facts(self: &mut Self) {
        assert(
            self.b.released && !self.call_info_rel.on && !self.mono_rel.on,
            "body facts release once, after the bodies",
        );
        let mut ci = Map::<u32, u64>::new();
        for k in self.call_info.keys() {
            if !Ast::in_body(*k) {
                ci.insert(*k, *self.call_info.get(k).unwrap());
            }
        }
        self.call_info_rel = Released { on: true, pre: self.call_info.len() as u32, post: ci.len() as u32 };
        self.call_info = ci;
        let mut kept = Vector::<MonoUse>::new();
        for i in 0..self.mono.len() {
            let u = *self.mono.at(i);
            if Ast::in_body(u.node) {
                for k in 0..u.n {
                    self.mono_live.push(u.args[k as usize]);
                }
                continue;
            }
            // A module entry keeps its slot; a superseded one (the node recorded again) stays
            // unindexed, as before.
            if self.mono_at[u.node as usize] == i as u32 + 1 {
                self.mono_at[u.node as usize] = kept.len() as u32 + 1;
            }
            kept.push(u);
        }
        self.mono_live.sort();
        let mut w: usize = 0;
        for i in 0..self.mono_live.len() {
            if w == 0 || self.mono_live[w - 1] != self.mono_live[i] {
                self.mono_live.set(w, self.mono_live[i]);
                w += 1;
            }
        }
        self.mono_live.truncate(w);
        self.mono_rel = Released { on: true, pre: self.mono.len() as u32, post: kept.len() as u32 };
        self.mono = kept;
    }

    /// Free `method_refs` (read by the unused-item lint), `seeds` (read by a re-resolve, which a
    /// batch build never runs after its type check), and all typecheck/borrowck/lint-only transient
    /// tables once the batch driver's checks are done, then trim SplitVec arena slack.
    pub(package) fn release_checked_tables(self: &mut Self) {
        assert(!self.method_refs_rel.on && !self.seeds_rel.on, "the checked tables release once");
        self.method_refs_rel = Released { on: true, pre: self.method_refs.len() as u32, post: 0 };
        self.method_refs = Vector::<MethodRef>::new();
        self.seeds_rel = Released { on: true, pre: self.seeds.len() as u32, post: 0 };
        self.seeds = Vector::<Seed>::new();
        self.scratch = Vector::<u32>::new();
        self.tlog = Vector::<u64>::new();
        self.simp_cands = Vector::<SimpCand>::new();
        self.simp_errs = Vector::<u32>::new();
        self.last_use = Vector::<NodeId>::new();
        self.checked_index = Set::<u32>::new();
        self.bare_taken = Set::<u32>::new();
        self.feature_calls = Vector::<FeatureCall>::new();
        self.feature_rows = Vector::<FeatureRow>::new();
        self.unsafe_lints = Vector::<UnsafeLint>::new();
        self.unsafe_e0507_used = Vector::<u32>::new();
        self.proj_obs = Vector::<ProjOb>::new();
        self.ob_seen = Map::<u32, u32>::new();
        self.frame_uses = Vector::<FrameUse>::new();
        self.frame_at = Map::<u32, u32>::new();
        self.dmd_uses = Vector::<ProjOb>::new();
        self.ob_guards = Vector::<GuardEnt>::new();
        self.call_lts = Vector::<u64>::new();
        self.call_lt_at = Map::<u64, u32>::new();
        self.bc_sites = Vector::<NodeId>::new();
        self.bc_errs = Vector::<BcErr>::new();
        self.bc_cuts = Vector::<BcCut>::new();
        self.bc_names = Vector::<u64>::new();
    }

    /// The call target the type checker recorded at call node `n` ((fmod << 40 | fdecl << 8 | skip)).
    pub(package) fn call_info_of(self: &Self, n: NodeId) Option<u64> {
        assert(!self.call_info_rel.on || !Ast::in_body(n), "call_info of a released body node");
        return switch self.call_info.get(&n) {
            Some(v) => Some(*v),
            None => Option::<u64>::None,
        };
    }

    pub(package) fn set_call_info(self: &mut Self, n: NodeId, v: u64) {
        assert(!self.call_info_rel.on, "call_info is released");
        self.call_info.insert(n, v);
    }

    /// The method references the type checker recorded (the unused-item lint's input).
    pub(package) fn method_refs_live(self: &Self) &Vector<MethodRef> {
        assert(!self.method_refs_rel.on, "method_refs is released");
        return &self.method_refs;
    }

    pub(package) fn push_method_ref(self: &mut Self, r: MethodRef) {
        assert(!self.method_refs_rel.on, "method_refs is released");
        self.method_refs.push(r);
    }

    pub(package) const fn mark(self: &Self) u32 {
        return self.scratch.len() as u32;
    }
    pub(package) fn push(self: &mut Self, id: NodeId) {
        self.scratch.push(id);
    }

    /// Moves the scratch entries pushed since `mark` into `children` and returns their NodeList.
    /// Nested lists work because an inner list commits (draining its scratch tail) first.
    @always_inline
    pub(package) fn commit(self: &mut Self, mark: u32) NodeList {
        let need = self.scratch.len() - mark as usize;
        let list = if self.sink_body {
            let start = self.b.children.run_start(need, 0);
            for i in mark as usize..self.scratch.len() {
                self.b.children.push(self.scratch[i]);
            }
            NodeList { start: start as u32 | NODE_BODY, len: need as u32 }
        } else {
            let start = self.children.run_start(need, 0);
            for i in mark as usize..self.scratch.len() {
                self.children.push(self.scratch[i]);
            }
            NodeList { start: start as u32, len: need as u32 }
        };
        self.scratch.truncate(mark as usize);
        return list;
    }

    pub(package) fn init_resolutions(self: &mut Self) {
        self.resolutions.reset_default(self.nodes.len());
        self.b.resolutions.reset_default(self.b.nodes.len());
        assert(!self.seeds_rel.on, "seeds is released");
        for i in 0..self.seeds.len() {
            let sd = *self.seeds.at(i);
            self.set_resolution_def(sd.at, sd.def);
        }
        self.closure_lts.clear();
        self.ghost_refs.clear();
        self.ghost_types.clear();
    }

    /// Extend the resolution table to cover nodes added since `init_resolutions`. The HIR lowering builds
    /// nodes after resolve and seeds their resolutions by hand, so it grows the table as it goes.
    pub(package) fn grow_resolutions(self: &mut Self) {
        while self.resolutions.len() < self.nodes.len() {
            self.resolutions.push(DefId { module: 0, node: NODE_NONE });
        }
        while self.b.resolutions.len() < self.b.nodes.len() {
            self.b.resolutions.push(DefId { module: 0, node: NODE_NONE });
        }
    }

    /// Like grow_resolutions, but for nodes built DURING typecheck (the `format` rewrite): the type
    /// side table was sized by init_types, so it must grow in lockstep too.
    pub(package) fn grow_sidetables(self: &mut Self) {
        self.grow_resolutions();
        while self.types.len() < self.nodes.len() {
            self.types.push(TYPE_NONE);
        }
        while self.b.types.len() < self.b.nodes.len() {
            self.b.types.push(TYPE_NONE);
        }
    }

    pub(package) fn init_types(self: &mut Self) {
        // A parallel stage pinned the arrays: they stay pinned, so the stage's later growth never
        // moves them under a reader on another task.
        let pinned = self.types.frozen();
        self.types.clear();
        self.b.types.clear();
        // One fill each: TYPE_NONE is 0, the u32 default.
        self.types.resize_default(self.nodes.len());
        self.b.types.resize_default(self.b.nodes.len());
        if pinned {
            self.types.freeze();
            self.b.types.freeze();
        }
        self.closure_facts.clear();
        self.cap_facts.clear();
        self.closure_at.clear();
        self.free_touched.clear();
        self.pool.clear();
        self.used.clear();
        self.used_inst.clear();
        self.used_bits.clear();
        self.used_spec.clear();
        // The records a check appends name types of the pool it cleared: a check of a module checked
        // before (a body parsed back) records them again.
        self.proj_obs.clear();
        self.ob_seen.clear();
        self.dmd_uses.clear();
        self.method_refs.clear();
        self.wide_lits.clear();
        if self.gt.p == null {
            // Module-local identity: seeds go to the pool (the package table carries them otherwise).
            self.pool.seed();
        }
    }

    // Rewrite a Ty through a zeroed union with only the kind's live arm copied, so equal types are
    // equal BYTES no matter how they were built (the memcmp equality and word-wise hash need it).
    pub(package) const fn ty_canon(t: &Ty) Ty {
        let mut c = Ty {
            kind: t.kind,
            qualifier: t.qualifier,
            concrete: t.concrete,
            module: t.module,
            as_data: TyAs { value: 0 },
        };
        if t.kind == TypeKind::TYPE_CONST {
            c.as_data.value = t.as_data.value;
        } else if t.has_pat() {
            c.as_data.pat = t.as_data.pat;
        } else if t.arr_like() || t.kind == TypeKind::TYPE_PATTERN {
            c.as_data.arr = t.as_data.arr;
        } else if t.kind == TypeKind::TYPE_FIELD_PROJECTION {
            c.as_data.proj = t.as_data.proj; // both words are significant: owner AND binder
        } else if t.fn_sig() || t.fn_inst() {
            c.as_data.fnp = t.as_data.fnp;
        } else if t.kind != TypeKind::TYPE_ERROR && t.kind != TypeKind::TYPE_NEVER {
            c.as_data.decl = t.as_data.decl; // every 4-byte arm (decl/elem/inst/builtin) overlays these bytes
        }
        return c;
    }

    // The task token for the reentrant intern lock: the running coroutine, or 1 on a plain thread.
    pub(package) fn itok() usize {
        let c = (unsafe sc_runtime::sc_rt_tls_get()) as usize;
        if c == 0 {
            return 1;
        }
        return c;
    }

    @noinline
    fn lock_state_enter_slow(state: *mut u64, sem: &psy::Semaphore) {
        // State = (waiters << 1) | locked. Every waiter increment requires locked == 1,
        // so some unlock observes waiters >= 1, decrements waiters, and posts once.
        loop {
            let s = unsafe atomic::load_u64(state, 0);
            if (s & 1) == 0 {
                if unsafe atomic::cas_u64(state, s, s | 1, true, 1, 0) {
                    return;
                }
                continue;
            }
            if unsafe atomic::cas_u64(state, s, s + 2, true, 0, 0) {
                sem.acquire_masked();
            }
        }
    }

    @noinline
    fn lock_state_leave_slow(state: *mut u64, sem: &psy::Semaphore) {
        loop {
            let s = unsafe atomic::load_u64(state, 0);
            if s == 1 {
                if unsafe atomic::cas_u64(state, 1, 0, true, 2, 0) {
                    return;
                }
                continue;
            }
            if unsafe atomic::cas_u64(state, s, s - 3, true, 2, 0) {
                sem.release();
                return;
            }
        }
    }

    fn ilock_enter(self: &Self) {
        if !self.ilock_on {
            return;
        }
        let tok = Ast::itok();
        // atomic fast path: the owner read can only equal `tok` when THIS task stored it
        if unsafe atomic::load_usize(self.ilock_owner.get(), 0) == tok {
            self.ilock_depth.set(self.ilock_depth.get() + 1);
            return;
        }
        if !unsafe atomic::cas_u64(self.ilock_state.get(), 0, 1, false, 1, 0) {
            Ast::lock_state_enter_slow(self.ilock_state.get(), &self.ilock_sem);
        }
        unsafe atomic::store_usize(self.ilock_owner.get(), tok, 0);
        self.ilock_depth.set(1);
    }

    fn ilock_leave(self: &Self) {
        if !self.ilock_on {
            return;
        }
        self.ilock_depth.set(self.ilock_depth.get() - 1);
        if self.ilock_depth.get() == 0 {
            unsafe atomic::store_usize(self.ilock_owner.get(), 0, 0);
            if !unsafe atomic::cas_u64(self.ilock_state.get(), 1, 0, false, 2, 0) {
                Ast::lock_state_leave_slow(self.ilock_state.get(), &self.ilock_sem);
            }
        }
    }

    /// Take the module's write lock (`wl_sem`) for the running task.
    pub(package) fn wl_enter(self: &mut Self) {
        if !unsafe atomic::cas_u64(self.wl_state.get(), 0, 1, false, 1, 0) {
            Ast::lock_state_enter_slow(self.wl_state.get(), &self.wl_sem);
        }
        unsafe atomic::store_usize(&mut self.wl_owner, Ast::itok(), 0);
    }

    pub(package) fn wl_leave(self: &mut Self) {
        unsafe atomic::store_usize(&mut self.wl_owner, 0, 0);
        if !unsafe atomic::cas_u64(self.wl_state.get(), 1, 0, false, 2, 0) {
            Ast::lock_state_leave_slow(self.wl_state.get(), &self.wl_sem);
        }
    }

    /// The engine's take of the write lock: the checker that holds it hands it over (`wl_yield`).
    pub(package) fn wl_wait(self: &mut Self) {
        unsafe atomic::add_i32(&mut self.wl_want, 1, 3);
        self.wl_enter();
        unsafe atomic::sub_i32(&mut self.wl_want, 1, 3);
    }

    /// At a statement of the module's checker: when the engine waits for the write lock, let it take
    /// the lock, then wait for it back. Without the pause the checker would take the lock back before
    /// the woken waiter does.
    pub(package) fn wl_yield(self: &mut Self) {
        if unsafe atomic::load_i32(&self.wl_want, 1) == 0 || !self.wl_held() {
            return;
        }
        self.wl_leave();
        for _ in 0..WL_SPIN {
            if unsafe atomic::load_i32(&self.wl_want, 1) == 0 || unsafe atomic::load_usize(&self.wl_owner, 1) != 0 {
                break;
            }
            prt::yield_now();
        }
        self.wl_enter();
    }

    /// Whether the running task holds the module's write lock.
    pub(package) fn wl_held(self: &Self) bool {
        return unsafe atomic::load_usize(&self.wl_owner, 0) == Ast::itok();
    }

    /// Publish step `s` (the module's checker only; readers on other workers take the intern lock).
    pub(package) fn publish_step(self: &mut Self, s: ConstStep) {
        self.ilock_enter();
        self.csteps.push(s);
        unsafe atomic::store_usize(&mut self.csteps_n, self.csteps.len(), 2);
        self.ilock_leave();
    }

    /// Drop every published step (a module's check starts over).
    pub(package) fn clear_steps(self: &mut Self) {
        self.ilock_enter();
        self.csteps.clear();
        unsafe atomic::store_usize(&mut self.csteps_n, 0, 2);
        self.ilock_leave();
    }

    /// The published steps of the item declared at `owner`, into `out` (cleared first).
    pub(package) fn steps_of(self: &mut Self, owner: NodeId, out: &mut Vector<ConstStep>) {
        out.clear();
        if unsafe atomic::load_usize(&self.csteps_n, 1) == 0 {
            return;
        }
        self.ilock_enter();
        for i in 0..self.csteps.len() {
            if self.csteps.at(i).owner == owner {
                out.push(*self.csteps.at(i));
            }
        }
        self.ilock_leave();
    }

    @always_inline
    pub(package) const fn gt_ref(self: &Self) Option<&TypePool> {
        if self.gt.p == null {
            return None;
        }
        return Some(unsafe &*self.gt.p);
    }

    @always_inline
    pub(package) const fn gt_mut(self: &mut Self) Option<&mut TypePool> {
        if self.gt.p == null {
            return None;
        }
        return Some(unsafe &mut *self.gt.p);
    }

    // Whether `t` references any module-local provisional TypeId/record (cannot be resolved in `gt` alone).
    const fn ty_has_prov(t: &Ty) bool {
        if t.has_pat() && (t.pat() & TYPE_PROV) != 0 {
            return true;
        }
        let k = t.kind;
        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            return (t.as_data.elem & TYPE_PROV) != 0;
        }
        if t.arr_like() || k == TypeKind::TYPE_PATTERN {
            if (t.as_data.arr.elem & TYPE_PROV) != 0 {
                return true;
            }
            if (t.arr_sym() || k == TypeKind::TYPE_SIMD || k == TypeKind::TYPE_MASK || k == TypeKind::TYPE_PATTERN) && (t.as_data.arr.len & TYPE_PROV) != 0 {
                return true;
            }
            return false;
        }
        if k == TypeKind::TYPE_INSTANCE || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_DYN {
            let r = t.rec();
            return r != NO_REC && (r & TYPE_PROV) != 0;
        }
        if k == TypeKind::TYPE_CONST_EXPR {
            return (t.as_data.inst & TYPE_PROV) != 0;
        }
        return false;
    }

    // Lock-free lookup of `t` in the immutable package type table (`!g.open`) when `self.used_bits`
    // already records the hit (pre-sized by `set_stage_locks`, monotonic `0 -> 1` while locked).
    fn try_find_global_ty(self: &Self, t: &Ty) i64 {
        let go = self.gt_ref();
        if go.is_none() {
            return -1;
        }
        let g = go.unwrap();
        if g.open || Ast::ty_has_prov(t) {
            return -1;
        }
        let mut nt = Ast::ty_canon(t);
        nt.concrete = self.tc_decide(*t);
        let hit = g.find_ty(&nt);
        if hit < 0 {
            return -1;
        }
        let w = hit as usize >> 6;
        if w >= self.used_bits.len() {
            return -1;
        }
        let word = unsafe atomic::load_u64(self.used_bits.as_ptr() + w, 0);
        if (word & 1u64 << (hit & 63) as u64) == 0 {
            return -1;
        }
        return hit;
    }

    pub(package) fn intern_type(self: &mut Self, t: Ty) TypeId {
        if self.ilock_on {
            let k = t.kind;
            if (k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE) && t.as_data.elem == TYPE_ERROR || t.arr_like() && (t.as_data.arr.elem == TYPE_ERROR || t.arr_sym() && t.as_data.arr.len == TYPE_ERROR) {
                return TYPE_ERROR;
            }
            let hit = self.try_find_global_ty(&t);
            if hit >= 0 {
                if unsafe TS_ON {
                    ts_add(TS_INTERN, 1);
                }
                return hit as TypeId;
            }
        }
        self.ilock_enter();
        let r = self.intern_type_i(t);
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_const_lin(self: &mut Self, l: &ConstLin) TypeId {
        self.ilock_enter();
        let r = self.intern_const_lin_i(l);
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_instance(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        if self.ilock_on {
            if let Some(g) = self.gt_ref() {
                if !g.open {
                    let mut m = args.len();
                    if m > 8 {
                        m = 8;
                    }
                    let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
                    let mut prov = false;
                    for j in 0..m {
                        let a = args[j];
                        if a == TYPE_ERROR {
                            return TYPE_ERROR;
                        }
                        if (a & TYPE_PROV) != 0 {
                            prov = true;
                        }
                        it.args[j] = a;
                    }
                    if !prov {
                        let v = g.vec_of(module, decl, args);
                        if v.kind != TypeKind::TYPE_ERROR {
                            let hit = self.try_find_global_ty(&v);
                            if hit >= 0 {
                                if unsafe TS_ON {
                                    ts_add(TS_INTERN, 1);
                                }
                                return hit as TypeId;
                            }
                        } else {
                            let idx = g.find_inst(&it);
                            if idx >= 0 {
                                let ty = Ty { kind: TYPE_INSTANCE, module: module, as_data: TyAs { inst: idx as u32 } };
                                let hit = self.try_find_global_ty(&ty);
                                if hit >= 0 {
                                    if unsafe TS_ON {
                                        ts_add(TS_INST, 1);
                                        ts_add(TS_INTERN, 1);
                                    }
                                    return hit as TypeId;
                                }
                            }
                        }
                    }
                }
            }
        }
        self.ilock_enter();
        let r = self.intern_instance_i(module, decl, args);
        self.ilock_leave();
        return r;
    }

    pub(package) fn intern_dyn(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId, qual: u8) TypeId {
        if self.ilock_on && decl != NODE_NONE {
            if let Some(g) = self.gt_ref() {
                if !g.open {
                    let mut m = args.len();
                    if m > 8 {
                        m = 8;
                    }
                    let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
                    let mut prov = false;
                    for j in 0..m {
                        let a = args[j];
                        if a == TYPE_ERROR {
                            return TYPE_ERROR;
                        }
                        if (a & TYPE_PROV) != 0 {
                            prov = true;
                        }
                        it.args[j] = a;
                    }
                    if !prov {
                        let idx = g.find_inst(&it);
                        if idx >= 0 {
                            let ty = Ty {
                                kind: TYPE_DYN,
                                qualifier: qual,
                                module: module,
                                as_data: TyAs { inst: idx as u32 },
                            };
                            let hit = self.try_find_global_ty(&ty);
                            if hit >= 0 {
                                if unsafe TS_ON {
                                    ts_add(TS_INST, 1);
                                    ts_add(TS_INTERN, 1);
                                }
                                return hit as TypeId;
                            }
                        }
                    }
                }
            }
        }
        self.ilock_enter();
        let r = self.intern_dyn_i(module, decl, args, qual);
        self.ilock_leave();
        return r;
    }

    /// The extent of the `used` records now (`used_rollback`).
    pub(package) const fn used_mark(self: &Self) u64 {
        return self.used.len() as u64 << 32 | self.used_inst.len() as u64;
    }

    /// Drop the `used` records added since `mark`: what a speculative stage touched is no use by the
    /// program. A final id leaves the membership bits; a provisional one stays in the pool, and its
    /// next intern records it (`used_spec`).
    pub(package) fn used_rollback(self: &mut Self, mark: u64) {
        let n0 = (mark >> 32) as usize;
        for i in n0..self.used.len() {
            let id = self.used[i];
            let k = (id & TYPE_PROV_MASK) as usize;
            if (id & TYPE_PROV) == 0 {
                self.used_bits[k / 64] = self.used_bits[k / 64] & ~(1u64 << (k % 64) as u64);
                continue;
            }
            while k / 64 >= self.used_spec.len() {
                self.used_spec.push(0);
            }
            self.used_spec[k / 64] = self.used_spec[k / 64] | 1u64 << (k % 64) as u64;
        }
        self.used.truncate(n0);
        self.used_inst.truncate((mark & 0xFFFFFFFF) as usize);
    }

    // Whether provisional type `id` is one a rolled-back stage created; clears its bit.
    const fn spec_take(self: &mut Self, id: TypeId) bool {
        let k = (id & TYPE_PROV_MASK) as usize;
        if k / 64 >= self.used_spec.len() || (self.used_spec[k / 64] >> (k % 64) as u64 & 1) == 0 {
            return false;
        }
        self.used_spec[k / 64] = self.used_spec[k / 64] & ~(1u64 << (k % 64) as u64);
        return true;
    }

    /// Record a package-table id this module touched (first touch appends to `used`).
    fn mark_used(self: &mut Self, id: TypeId) {
        let w = (id >> 6) as usize;
        if w >= self.used_bits.len() {
            self.used_bits.resize_default(w + 1);
        }
        let bit = 1u64 << (id & 63) as u64;
        if (self.used_bits[w] & bit) != 0 {
            return;
        }
        unsafe atomic::store_u64(self.used_bits.as_mut_ptr() + w, self.used_bits[w] | bit, 0);
        self.used.push(id);
        if let Some(g) = self.gt_ref() {
            let y = *g.at(id as usize);
            if y.kind == TypeKind::TYPE_INSTANCE {
                self.used_inst.push(y.as_data.inst);
            }
        }
    }

    /// Interns `t`, returning the existing TypeId on a hit. Module-local identity: ids are dense
    /// insertion-order indices into the pool. Package identity (`gt` set): a type the package table
    /// holds answers with its final id; a new type joins the package table while it is open (the
    /// serial phases), else this module's provisional pool under a TYPE_PROV-tagged id that the
    /// next publication maps to a final one. Either way the module notes the type in `used`.
    // Byte identity (the memcmp eq / word-wise hash) is only sound over CANONICAL bytes: a
    // construction site initializes one union arm and leaves the rest of TyAs to the C compiler,
    // which owes us nothing there. ty_canon rewrites the value through a zeroed union with only the
    // kind's live arm copied, so equal types are equal BYTES no matter how they were built.
    fn intern_type_i(self: &mut Self, t: Ty) TypeId {
        // A type built over a rejected one is rejected: TYPE_ERROR absorbs its parents.
        let k = t.kind;
        if (k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE) && t.as_data.elem == TYPE_ERROR || t.arr_like() && (t.as_data.arr.elem == TYPE_ERROR || t.arr_sym() && t.as_data.arr.len == TYPE_ERROR) {
            return TYPE_ERROR;
        }
        let mut nt = Ast::ty_canon(&t);
        nt.concrete = self.tc_decide(t);
        if unsafe TS_ON {
            ts_add(TS_INTERN, 1);
        }
        let mut hit: i64 = -1;
        let mut opened: i64 = -1;
        if let Some(g) = self.gt_mut() {
            hit = g.find_ty(&nt);
            if hit < 0 && g.open {
                opened = g.insert_ty(nt);
            }
        } else {
            return self.pool.insert_ty(nt);
        }
        if hit >= 0 {
            self.mark_used(hit as TypeId);
            return hit as TypeId;
        }
        if opened >= 0 {
            self.mark_used(opened as TypeId);
            return opened as TypeId;
        }
        let before = self.pool.len();
        let id = self.pool.insert_ty(nt) | TYPE_PROV;
        if self.pool.len() != before || self.used_spec.len() != 0 && self.spec_take(id) {
            self.used.push(id);
            if nt.kind == TypeKind::TYPE_INSTANCE {
                self.used_inst.push(nt.as_data.inst);
            }
        }
        return id;
    }

    /// Intern a const-expression form, returning the TYPE that stands for it -- a plain TYPE_CONST once
    /// nothing symbolic is left, so a fully substituted width is an ordinary value again.
    fn intern_const_lin_i(self: &mut Self, l: &ConstLin) TypeId {
        let mut nz: i32 = 0;
        for i in 0..l.n {
            if !l.c[i as usize].is_zero() {
                nz = nz + 1;
            }
        }
        if nz == 0 {
            // The caller checked that the value fits (`ConstLin::finish`).
            return self.const_value(cval_bits(l.value()), l.to);
        }
        let mut ci: u32 = 0;
        let mut prov = false;
        if let Some(g) = self.gt_mut() {
            let hit = g.find_clin(l);
            if hit >= 0 {
                ci = hit as u32;
            } else if g.open {
                ci = g.insert_clin(l);
            } else {
                prov = true;
            }
        } else {
            ci = self.pool.insert_clin(l);
        }
        if prov {
            ci = self.pool.insert_clin(l) | TYPE_PROV;
        }
        return self.intern_type(Ty { kind: TYPE_CONST_EXPR, module: 0, as_data: TyAs { inst: ci } });
    }

    pub(package) const fn const_lin_at(self: &Self, i: u32) &ConstLin {
        if (i & TYPE_PROV) == 0 {
            if let Some(g) = self.gt_ref() {
                return g.const_lin_at(i as usize);
            }
        }
        return self.pool.const_lin_at((i & TYPE_PROV_MASK) as usize);
    }

    /// Index of the wide-literal record for `id`, -1 when it has none. Linear: wide literals are rare.
    pub(package) const fn wide_lit_of(self: &Self, id: NodeId) i64 {
        for i in 0..self.wide_lits.len() {
            if self.wide_lits.at(i).node == id {
                return i as i64;
            }
        }
        return 0 - 1;
    }

    fn intern_instance_i(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        if rec_has_error(&it) {
            return TYPE_ERROR;
        }
        if let Some(g) = self.gt_ref() {
            let v = g.vec_of(module, decl, args);
            if v.kind != TypeKind::TYPE_ERROR {
                return self.intern_type(v);
            }
        }
        if unsafe TS_ON {
            ts_add(TS_INST, 1);
        }
        let idx = self.intern_rec(&it);
        return self.intern_type(Ty { kind: TYPE_INSTANCE, module: module, as_data: TyAs { inst: idx } });
    }

    // The index of instance-table record `it`: the package table's when it holds it (or is open),
    // else this module's provisional one.
    fn intern_rec(self: &mut Self, it: &TyInstance) u32 {
        if let Some(g) = self.gt_mut() {
            let hit = g.find_inst(it);
            if hit >= 0 {
                return hit as u32;
            }
            if g.open {
                return g.insert_inst(it);
            }
        } else {
            return self.pool.insert_inst(it);
        }
        return self.pool.insert_inst(it) | TYPE_PROV;
    }

    /// The function-pointer type with results `slots[0..nret]`, parameters `slots[nret..nret + np]`
    /// (`move fn(..)` with `is_move`) and lifetime classes `lts`, whose class slots follow
    /// (`lts_encode`). `slots` must hold at least `nret + np + lts_slots(lts)` TypeIds.
    pub(package) fn intern_fn_sig(self: &mut Self, slots: []TypeId, nret: u32, np: u32, is_move: bool, lts: u64) TypeId {
        let q = pick(is_move, FN_SIG | FN_MOVE, FN_SIG);
        self.ilock_enter();
        let r = self.intern_sig_i(slots, nret, np, q, lts);
        self.ilock_leave();
        return r;
    }

    fn intern_sig_i(self: &mut Self, slots: []TypeId, nret: u32, np: u32, q: u8, lts: u64) TypeId {
        let total = nret + np + lts_slots(lts);
        let mut it = TyInstance { module: nret as ModuleId, decl: np, n: 0, lts: lts };
        if total <= 8 {
            it.n = total as u8;
            for j in 0..total as usize {
                it.args[j] = slots[j];
            }
        } else {
            it.n = 8;
            for j in 0..7usize {
                it.args[j] = slots[j];
            }
            it.args[7] = self.intern_sig_i(slots[7..slots.len()], 0, total - 7, FN_SIG, 0);
        }
        return self.intern_sig_rec(&it, q);
    }

    /// A closure declared inside generic function `owner` of `module`, parameterized by `args`.
    pub(package) fn intern_closure_inst(self: &mut Self, module: ModuleId, decl: NodeId, owner: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: owner, n: m as u8 };
        for j in 0..m {
            let a = args[j];
            if a == TYPE_ERROR {
                return TYPE_ERROR;
            }
            it.args[j] = a;
        }
        self.ilock_enter();
        let idx = self.intern_rec(&it);
        let r = self.intern_type(
            Ty {
                kind: TYPE_FUNCTION,
                qualifier: FN_INST,
                module: module,
                as_data: TyAs { fnp: TyFn { decl: decl, sig: idx } },
            },
        );
        self.ilock_leave();
        return r;
    }

    /// The function-pointer type `q` (FN_SIG, maybe FN_MOVE) of signature record `it`. A single
    /// `void` result is no result: `fn(..) void` and `fn(..)` are one type.
    pub(package) fn intern_sig_rec(self: &mut Self, it: &TyInstance, q: u8) TypeId {
        if rec_has_error(it) {
            return TYPE_ERROR;
        }
        let r0 = *self.type_at(it.args[0]);
        if it.module == 1 && r0.kind == TypeKind::TYPE_BUILTIN && r0.builtin() == BuiltinType::BT_VOID {
            let mut ps = Vector::<TypeId>::with_capacity((rec_len(it) - 1) as usize);
            for i in 1..rec_len(it) {
                ps.push(self.rec_slot(it, i));
            }
            self.ilock_enter();
            let r = self.intern_sig_i(&ps, 0, it.decl, q, it.lts);
            self.ilock_leave();
            return r;
        }
        self.ilock_enter();
        let idx = self.intern_rec(it);
        let r = self.intern_type(
            Ty { kind: TYPE_FUNCTION, qualifier: q, as_data: TyAs { fnp: TyFn { decl: NODE_NONE, sig: idx } } },
        );
        self.ilock_leave();
        return r;
    }

    /// The `dyn fn` type `qual` of function-pointer type `sig`.
    pub(package) fn intern_dyn_fn(self: &mut Self, sig: TypeId, qual: u8) TypeId {
        if sig == TYPE_ERROR {
            return TYPE_ERROR;
        }
        self.ilock_enter();
        let mut it = TyInstance { module: 0, decl: NODE_NONE, n: 1 };
        it.args[0] = sig;
        let idx = self.intern_rec(&it);
        let r = self.intern_type(Ty { kind: TYPE_DYN, qualifier: qual, as_data: TyAs { inst: idx } });
        self.ilock_leave();
        return r;
    }

    /// The function-pointer type of `dyn fn` type `dy`, TYPE_NONE for an interface's `dyn`.
    pub(package) const fn dyn_fn_sig(self: &Self, dy: &Ty) TypeId {
        let it = self.instance(dy.as_data.inst);
        if it.decl != NODE_NONE {
            return TYPE_NONE;
        }
        return it.args[0];
    }

    /// The result count (`ret`) or parameter count of function-pointer type `y`.
    pub(package) const fn sig_len(self: &Self, y: &Ty, ret: bool) u32 {
        let it = self.instance(y.as_data.fnp.sig);
        if ret {
            return it.module;
        }
        return it.decl;
    }

    /// Result `i` (`ret`) or parameter `i` of function-pointer type `y`.
    pub(package) const fn sig_at(self: &Self, y: &Ty, ret: bool, i: u32) TypeId {
        let it = self.instance(y.as_data.fnp.sig);
        if ret {
            return self.rec_slot(it, i);
        }
        return self.rec_slot(it, i + it.module as u32);
    }

    /// The lifetime positions function-pointer type `y`'s classes record; 0 for the default ones.
    pub(package) const fn sig_lt_len(self: &Self, y: &Ty) u32 {
        let lts = self.instance(y.as_data.fnp.sig).lts;
        if (lts & 15u64) != 0 {
            return (lts & 15u64) as u32;
        }
        if (lts & 255u64) == LTS_EXT {
            return (lts >> 8) as u32;
        }
        return 0;
    }

    /// Position `k`'s canonical class in function-pointer type `y`'s classes (`k < sig_lt_len`).
    pub(package) const fn sig_lt_class(self: &Self, y: &Ty, k: u32) u8 {
        let it = self.instance(y.as_data.fnp.sig);
        if (it.lts & 255u64) != LTS_EXT {
            return lts_class(it.lts, k);
        }
        let w = self.type_at(self.rec_slot(it, it.module as u32 + it.decl + k / 8)).as_data.value as u64;
        return (w >> (8 * (k % 8)) as u64 & 255u64) as u8;
    }

    /// Lifetime classes `cls` (canonical, `nres` result positions first) as `TyInstance.lts`; the
    /// class slots an LTS_EXT value needs are appended to `slots`.
    pub(package) fn lts_encode(self: &mut Self, cls: &Vector<u8>, nres: u32, slots: &mut Vector<TypeId>) u64 {
        if lt_default(cls, nres) {
            return 0;
        }
        if cls.contains(&LC_TOO_MANY) {
            return LTS_WIDE;
        }
        let n = cls.len() as u32;
        let mut packs = n <= LTS_MAX;
        for k in 0..cls.len() {
            let c = cls[k];
            packs = packs && (c < LC_GROUP + LP_GROUPS || c >= LC_OUTER && c < LC_OUTER + LP_GROUPS);
        }
        let mut lts: u64 = n;
        if packs {
            for k in 0..n {
                let mut c = cls[k as usize];
                if c >= LC_OUTER {
                    c = c - LC_OUTER + LP_OUTER;
                }
                lts = lts | c as u64 << (4 + 4 * k) as u64;
            }
            return lts;
        }
        let mut w: u64 = 0;
        for k in 0..n {
            w = w | cls[k as usize] as u64 << (8 * (k % 8)) as u64;
            if k % 8 == 7 || k + 1 == n {
                slots.push(self.const_value(w as i64, BuiltinType::BT_U64));
                w = 0;
            }
        }
        return LTS_EXT | n as u64 << 8;
    }

    /// Slot `i` of signature record `it` (results first, then parameters).
    pub(package) const fn rec_slot(self: &Self, it0: &TyInstance, i: u32) TypeId {
        let mut it = *it0;
        let mut k = i;
        // A record of more than eight slots continues in its last one, seven slots further on.
        while k >= 7 && rec_len(&it) > 8 {
            it = *self.instance(self.type_at(it.args[7]).as_data.fnp.sig);
            k = k - 7;
        }
        return it.args[k as usize];
    }

    /// Intern a `dyn` type: the payload is an instance-table index carrying the interface decl
    /// and its (possibly empty) type arguments; `module` mirrors the interface's module so
    /// existing `dy.module` reads stay valid.
    fn intern_dyn_i(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId, qual: u8) TypeId {
        if decl == NODE_NONE {
            return self.intern_dyn_fn(args[0], qual);
        }
        let ii = self.intern_instance(module, decl, args);
        if ii == TYPE_ERROR {
            return TYPE_ERROR;
        }
        let idx = self.type_at(ii).as_data.inst;
        return self.intern_type(Ty { kind: TYPE_DYN, qualifier: qual, module: module, as_data: TyAs { inst: idx } });
    }

    /// The associated type `decl` (an interface's `type Name;`, module `module`) of `args[0]` under the
    /// interface arguments `args[1..]`: a TYPE_ASSOC.
    pub(package) fn intern_assoc(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        if rec_has_error(&it) {
            return TYPE_ERROR;
        }
        self.ilock_enter();
        let idx = self.intern_rec(&it);
        let r = self.intern_type(Ty { kind: TYPE_ASSOC, module: module, as_data: TyAs { inst: idx } });
        self.ilock_leave();
        return r;
    }

    /// The interface behind a TYPE_DYN payload (NODE_NONE for a `dyn fn`, see `dyn_fn_sig`).
    pub(package) const fn dyn_decl_of(self: &Self, dy: &Ty) NodeId {
        return self.instance(dy.as_data.inst).decl;
    }

    pub(package) const fn instance(self: &Self, index: u32) &TyInstance {
        if (index & TYPE_PROV) == 0 {
            if let Some(g) = self.gt_ref() {
                return g.instance(index as usize);
            }
        }
        let k = (index & TYPE_PROV_MASK) as usize;
        assert(
            k < self.pool.ninst(),
            "provisional instance id outside this module's pool (another module's, or published)",
        );
        return self.pool.instance(k);
    }

    /// Apply a publication: every provisional id this module's tables hold becomes its final id
    /// (`map` by pool index, `imap` for instance records), the `used` list is rewritten and its
    /// membership bits rebuilt, and the pool is cleared.
    pub(package) fn publish_remap(self: &mut Self, map: &Vector<TypeId>, imap: &Vector<u32>) {
        remap_types_vec(&mut self.types, map);
        remap_types_vec(&mut self.b.types, map);
        for i in 0..self.cap_facts.len() {
            let c = self.cap_facts.index_mut(i);
            c.ty = pub_map1(map, c.ty);
        }
        for i in 0..self.mono.len() {
            let u = self.mono.index_mut(i);
            for k in 0..u.n {
                u.args[k as usize] = pub_map1(map, u.args[k as usize]);
            }
        }
        for i in 0..self.method_refs.len() {
            let r = self.method_refs.index_mut(i);
            r.recv = pub_map1(map, r.recv);
        }
        for i in 0..self.wide_lits.len() {
            let w = self.wide_lits.index_mut(i);
            w.ty = pub_map1(map, w.ty);
        }
        for i in 0..self.coerces.len() {
            let c = self.coerces.index_mut(i);
            c.target = pub_map1(map, c.target);
        }
        for i in 0..self.proj_obs.len() {
            pub_map_ob(map, self.proj_obs.index_mut(i));
        }
        for i in 0..self.dmd_uses.len() {
            pub_map_ob(map, self.dmd_uses.index_mut(i));
        }
        for i in 0..self.frame_uses.len() {
            let f = self.frame_uses.index_mut(i);
            for k in 0..f.n {
                f.args[k] = pub_map1(map, f.args[k]);
            }
        }
        for i in 0..self.bound_calls.len() {
            let c = self.bound_calls.index_mut(i);
            c.iface = pub_map1(map, c.iface);
        }
        for i in 0..self.seq_pats.len() {
            let s = self.seq_pats.index_mut(i);
            s.recv_ty = pub_map1(map, s.recv_ty);
            s.elem_ty = pub_map1(map, s.elem_ty);
            s.rest_ty = pub_map1(map, s.rest_ty);
            s.range_ty = pub_map1(map, s.range_ty);
            s.index_bc = pub_map1(map, s.index_bc);
        }
        for i in 0..self.match_views.len() {
            let mv = self.match_views.index_mut(i);
            mv.recv_ty = pub_map1(map, mv.recv_ty);
            mv.view_ty = pub_map1(map, mv.view_ty);
        }
        for i in 0..self.dyn_uses.len() {
            let d = self.dyn_uses.index_mut(i);
            d.src = pub_map1(map, d.src);
            d.dyn_ty = pub_map1(map, d.dyn_ty);
            d.alloc = pub_map1(map, d.alloc);
        }
        for i in 0..self.deref_uses.len() {
            let d = self.deref_uses.index_mut(i);
            d.target = pub_map1(map, d.target);
            for k in 0..d.n {
                d.recv[k as usize] = pub_map1(map, d.recv[k as usize]);
            }
        }
        for i in 0..self.used.len() {
            self.used[i] = pub_map1(map, self.used[i]);
        }
        for i in 0..self.gen_field_refs.len() {
            let g = self.gen_field_refs.index_mut(i);
            g.inst_ty = pub_map1(map, g.inst_ty);
        }
        for i in 0..self.gen_method_refs.len() {
            let g = self.gen_method_refs.index_mut(i);
            g.inst_ty = pub_map1(map, g.inst_ty);
        }
        for i in 0..self.custom_attrs.len() {
            let ca = self.custom_attrs.index_mut(i);
            ca.owner_ty = pub_map1(map, ca.owner_ty);
        }
        for i in 0..self.annotated_queries.len() {
            let q = self.annotated_queries.index_mut(i);
            q.attr_ty = pub_map1(map, q.attr_ty);
            q.fn_ty = pub_map1(map, q.fn_ty);
        }
        for i in 0..self.soa_col_projs.len() {
            let s = self.soa_col_projs.index_mut(i);
            s.elem_ty = pub_map1(map, s.elem_ty);
            s.field_ty = pub_map1(map, s.field_ty);
        }
        for i in 0..self.soa_elems.len() {
            let e = self.soa_elems.index_mut(i);
            e.elem_ty = pub_map1(map, e.elem_ty);
            e.w_ty = pub_map1(map, e.w_ty);
            e.recv_ty = pub_map1(map, e.recv_ty);
        }
        for i in 0..self.soa_fors.len() {
            let f = self.soa_fors.index_mut(i);
            f.elem_ty = pub_map1(map, f.elem_ty);
            f.w_ty = pub_map1(map, f.w_ty);
            f.recv_ty = pub_map1(map, f.recv_ty);
        }
        for i in 0..self.used_inst.len() {
            let ii = self.used_inst[i];
            if (ii & TYPE_PROV) != 0 {
                self.used_inst[i] = imap[(ii & TYPE_PROV_MASK) as usize];
            }
        }
        self.used_bits.clear();
        let mut max_w: usize = 0;
        for i in 0..self.used.len() {
            let w = (self.used[i] >> 6) as usize;
            if w > max_w {
                max_w = w;
            }
        }
        if self.used.len() != 0 {
            self.used_bits.resize_default(max_w + 1);
            for i in 0..self.used.len() {
                let id = self.used[i];
                let w = (id >> 6) as usize;
                self.used_bits[w] = self.used_bits[w] | 1u64 << (id & 63) as u64;
            }
        }
        // Every provisional record is published: release the pool's chunks (a module that interns
        // again after the checkpoint allocates one fresh chunk). A published type a rolled-back stage
        // created has no membership bit: its next intern records it.
        self.used_spec.clear();
        self.pool.free();
        self.pool = TypePool::new();
    }

    /// Does any table of this module still hold a provisional id? (Validation after a publication.)
    pub(package) const fn has_provisional(self: &Self) bool {
        for i in 0..self.types.len() {
            if (*self.types.at(i) & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.b.types.len() {
            if (*self.b.types.at(i) & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.cap_facts.len() {
            if (self.cap_facts.at(i).ty & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.used.len() {
            if (self.used[i] & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.mono.len() {
            let u = self.mono.at(i);
            for k in 0..u.n {
                if (u.args[k as usize] & TYPE_PROV) != 0 {
                    return true;
                }
            }
        }
        for i in 0..self.method_refs.len() {
            if (self.method_refs.at(i).recv & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.dyn_uses.len() {
            if (self.dyn_uses.at(i).dyn_ty & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.bound_calls.len() {
            if (self.bound_calls.at(i).iface & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.seq_pats.len() {
            let s = self.seq_pats.at(i);
            if (s.recv_ty & TYPE_PROV) != 0 || (s.elem_ty & TYPE_PROV) != 0 || (s.rest_ty & TYPE_PROV) != 0 || (s.range_ty & TYPE_PROV) != 0 || (s.index_bc & TYPE_PROV) != 0 {
                return true;
            }
        }
        for i in 0..self.match_views.len() {
            let mv = self.match_views.at(i);
            if (mv.recv_ty & TYPE_PROV) != 0 || (mv.view_ty & TYPE_PROV) != 0 {
                return true;
            }
        }
        return false;
    }

    /// The number of types this module can enumerate: its pool (module-local identity) or its
    /// `used` list (package identity); `used_type(i)` names the i-th.
    pub(package) const fn ntypes(self: &Self) usize {
        if self.gt.p == null {
            return self.pool.len();
        }
        return self.used.len();
    }

    pub(package) const fn used_type(self: &Self, i: usize) TypeId {
        if self.gt.p == null {
            return i as TypeId;
        }
        return self.used[i];
    }

    /// The instance records this module can enumerate (same rule), by `used_instance(i)`.
    pub(package) const fn ninstances(self: &Self) usize {
        if self.gt.p == null {
            return self.pool.ninst();
        }
        return self.used_inst.len();
    }

    pub(package) const fn used_instance(self: &Self, i: usize) &TyInstance {
        if self.gt.p == null {
            return self.pool.instance(i);
        }
        return self.instance(self.used_inst[i]);
    }

    /// Is `t` an id this module can resolve (a foreign pool's id is not, under module-local identity)?
    pub(package) const fn type_valid(self: &Self, t: TypeId) bool {
        if let Some(g) = self.gt_ref() {
            if (t & TYPE_PROV) != 0 {
                return (t & TYPE_PROV_MASK) as usize < self.pool.len();
            }
            return t as usize < g.len();
        }
        return t as usize < self.pool.len();
    }

    /// The exclusive id bound the Core IR verifier checks against: the pool length under module-local
    /// identity; unbounded under package identity, where provisional ids carry the tag bit.
    pub(package) const fn type_bound(self: &Self) usize {
        if self.gt.p == null {
            return self.pool.len();
        }
        return 0xFFFFFFFF;
    }

    pub(package) const fn instance_valid(self: &Self, i: u32) bool {
        if let Some(g) = self.gt_ref() {
            if (i & TYPE_PROV) != 0 {
                return (i & TYPE_PROV_MASK) as usize < self.pool.ninst();
            }
            return i as usize < g.ninst();
        }
        return i as usize < self.pool.ninst();
    }

    /// A const-generic argument value of integer type `bt` (two's complement `bits`), interned as a
    /// module-independent TYPE_CONST.
    pub(package) fn const_value(self: &mut Self, bits: i64, bt: BuiltinType) TypeId {
        return self.intern_type(Ty { kind: TYPE_CONST, qualifier: bt as u8, module: 0, as_data: TyAs { value: bits } });
    }

    /// `[elem; lt]` for length type `lt` of this pool: a TYPE_CONST in the u32 range is a count,
    /// any other length stays symbolic.
    pub(package) fn intern_array(self: &mut Self, k: TypeKind, elem: TypeId, lt: TypeId) TypeId {
        let ly = *self.type_at(lt);
        return self.intern_type(array_ty(k, elem, lt, &ly));
    }

    /// Instance `t` as its record, or vector `t` (arguments `[T, N]`) or mask `t` (`[N]`) as the record
    /// of the prelude instance it stands for; false for any other type.
    pub(package) const fn targs_of(self: &Self, t: TypeId, out: &mut TyInstance) bool {
        let y = self.type_at(t);
        if y.kind == TypeKind::TYPE_INSTANCE {
            *out = *self.instance(y.as_data.inst);
            return true;
        }
        if !y.is_vec() {
            return false;
        }
        let simd = y.kind == TypeKind::TYPE_SIMD;
        let d = switch self.gt_ref() {
            Some(g) => pick(simd, g.simd, g.mask),
            None => DefId {},
        };
        *out = TyInstance { module: d.module, decl: d.node, n: pick(simd, 2, 1) as u8 };
        out.args[0] = pick(simd, y.as_data.arr.elem, y.as_data.arr.len);
        out.args[1] = pick(simd, y.as_data.arr.len, TYPE_NONE);
        return true;
    }

    /// The lane count of a TYPE_SIMD or TYPE_MASK `y` of this pool; 0 while it is symbolic.
    pub(package) const fn lanes(self: &Self, y: &Ty) u64 {
        let ly = self.type_at(y.as_data.arr.len);
        return pick(ly.kind == TypeKind::TYPE_CONST, ly.as_data.value as u64, 0);
    }

    /// Record a decl's lifetime params (no-op for the overwhelmingly common empty case).
    pub(package) fn set_lifetimes(self: &mut Self, owner: NodeId, list: NodeList) {
        if list.len == 0 {
            return;
        }
        if !self.lifetime_at.contains_key(&owner) {
            self.lifetime_at.insert(owner, self.lifetime_decls.len() as u32);
        }
        self.lifetime_decls.push(LifetimeDecl { owner: owner, list: list });
    }

    /// Record `owner`'s contract clauses, in source order.
    pub(package) fn set_contracts(self: &mut Self, owner: NodeId, cs: &Vector<Contract>) {
        if cs.len() == 0 {
            return;
        }
        let start = self.contracts.len() as u64;
        for i in 0..cs.len() {
            let mut c = *cs.at(i);
            c.owner = owner;
            self.contracts.push(c);
        }
        let end = self.contracts.len() as u64;
        self.contract_at.insert(owner, start << 32 | end);
    }

    /// The `[start, end)` range of `owner`'s clauses in `contracts`; empty without any.
    @always_inline
    pub(package) fn contracts_of(self: &Self, owner: NodeId) (u32, u32) {
        if self.contracts.len() == 0 {
            return 0, 0;
        }
        return self.contracts_of_slow(owner);
    }

    fn contracts_of_slow(self: &Self, owner: NodeId) (u32, u32) {
        return switch self.contract_at.get(&owner) {
            Some(r) => ((*r >> 32) as u32, (*r) as u32),
            None => (0, 0),
        };
    }

    /// Record struct `owner`'s ghost fields: proved, never stored (no layout, member walk or emission
    /// sees them).
    pub(package) fn set_ghosts(self: &mut Self, owner: NodeId, list: NodeList) {
        if list.len != 0 {
            self.ghost_at.insert(owner, list);
            for j in 0..list.len {
                self.ghost_field.insert(self.list(list)[j as usize], true);
            }
        }
    }

    /// Whether field node `n` is a ghost field (`set_ghosts`).
    pub(package) fn is_ghost_field(self: &Self, n: NodeId) bool {
        return self.ghost_field.contains_key(&n);
    }

    /// Struct `owner`'s ghost fields, in source order.
    pub(package) fn ghosts_of(self: &Self, owner: NodeId) NodeList {
        return switch self.ghost_at.get(&owner) {
            Some(l) => *l,
            None => NodeList { start: 0, len: 0 },
        };
    }

    pub(package) fn lifetimes_of(self: &Self, owner: NodeId) NodeList {
        return switch self.lifetime_at.get(&owner) {
            Some(i) => self.lifetime_decls.at((*i) as usize).list,
            None => NodeList { start: 0, len: 0 },
        };
    }

    pub(package) fn add_attr(self: &mut Self, attr: Attr) {
        let key = attr.owner as u64 << 8 | attr.kind as u64;
        if !self.attr_ix.contains_key(&key) {
            self.attr_ix.insert(key, self.attrs.len() as u32);
        }
        if attr.expr {
            self.attr_vals.push(AttrVal { attr: self.attrs.len() as u32 });
        }
        self.attrs.push(attr);
    }

    // The `attr_vals` index of attribute `attrs[i]` (a constant-expression one).
    const fn attr_val_ix(self: &Self, i: u32) usize {
        let mut lo: usize = 0;
        let mut hi = self.attr_vals.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.attr_vals[mid].attr < i {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        assert(
            lo < self.attr_vals.len() && self.attr_vals[lo].attr == i,
            "a constant-expression attribute has a value record",
        );
        return lo;
    }

    /// `owner`'s attribute of the `i`th constant-expression kind (`ATTR_EXPR_KINDS`) when its
    /// argument is an expression; None otherwise.
    pub(package) const fn attr_expr_at(self: &Self, owner: NodeId, i: usize) Option<&Attr> {
        let ks: Slice<'static, AttrKind> = ATTR_EXPR_KINDS;
        if let Some(at) = self.attr_ref(owner, ks[i]) {
            if at.expr {
                return Some(at);
            }
        }
        return None;
    }

    /// The value of `owner`'s constant-expression attribute `kind` (`Attr.expr`); `ok` false
    /// until the owner's type check evaluated it.
    pub(package) const fn attr_value(self: &Self, owner: NodeId, kind: AttrKind) AttrVal {
        return self.attr_value_of(*self.attr_ix.get(&(owner as u64 << 8 | kind as u64)).unwrap());
    }

    /// The value of the constant-expression attribute `attrs[i]`.
    pub(package) const fn attr_value_of(self: &Self, i: u32) AttrVal {
        return self.attr_vals[self.attr_val_ix(i)];
    }

    /// Record the evaluated value of `owner`'s constant-expression attribute `kind`.
    pub(package) fn set_attr_value(self: &mut Self, owner: NodeId, kind: AttrKind, ok: bool, v: u64, w: [u64; 2]) {
        let i = *self.attr_ix.get(&(owner as u64 << 8 | kind as u64)).unwrap();
        let k = self.attr_val_ix(i);
        self.attr_vals.set(k, AttrVal { attr: i, ok: ok, v: v, w: w });
    }

    pub(package) fn add_meta(self: &mut Self, m: MetaAttr) {
        self.metas.push(m);
    }

    pub(package) fn add_custom_attr(self: &mut Self, c: CustomAttr) {
        self.custom_attrs.push(c);
    }

    pub(package) const fn type_concrete(self: &Self, t: TypeId) bool {
        return self.type_at(t).concrete;
    }
    // One level, reading the recorded answer for the children, which are interned before their parent.
    // `concrete` occupies Ty's former padding byte, so the cached answer needs no parallel allocation.
    fn tc_decide(self: &Self, ty: Ty) bool {
        // A pattern type with a const parameter bound (`usize is 0..N`) is a value only once substitution
        // folds the bound: an instance's layout and name depend on it.
        if ty.has_pat() && !self.type_concrete(ty.pat()) {
            return false;
        }
        return switch ty.kind {
            // Not a value yet: an instance holding one must not be emitted until substitution folds it.
            TYPE_GENERIC | TYPE_CONST_EXPR | TYPE_FIELD_PROJECTION | TYPE_ASSOC => false,
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => self.type_concrete(ty.as_data.elem),
            TYPE_ARRAY => !ty.arr_sym() && self.type_concrete(ty.as_data.arr.elem),
            TYPE_SIMD | TYPE_MASK => self.type_concrete(ty.as_data.arr.elem) && self.type_concrete(ty.as_data.arr.len),
            TYPE_PATTERN => (ty.as_data.arr.elem == TYPE_NONE || self.type_concrete(ty.as_data.arr.elem)) && (ty.as_data.arr.len == TYPE_NONE || self.type_concrete(
                ty.as_data.arr.len,
            )),
            TYPE_INSTANCE | TYPE_FUNCTION | TYPE_DYN => {
                let r = ty.rec();
                if r != NO_REC {
                    let it = self.instance(r);
                    for i in 0..it.n {
                        if !self.type_concrete(it.args[i]) {
                            return false;
                        }
                    }
                }
                true
            },
            _ => true,
        };
    }

    /// Re-interns `src`'s type `t` into THIS Ast, rebuilding element and instance payloads
    /// recursively. A final (published) id names one package-wide record and passes through;
    /// only a provisional id of another module needs the rebuild.
    pub(package) fn reintern(self: &mut Self, src: &Ast, t: TypeId) TypeId {
        if t == TYPE_NONE || self.gt.p != null && (t & TYPE_PROV) == 0 {
            return t; // a published id is the same id in every module
        }
        let mut t0: u64 = 0;
        if unsafe TS_ON {
            ts_add(TS_REINTERN, 1);
            if unsafe TS_DEPTH == 0 {
                t0 = ts_now();
            }
            unsafe TS_DEPTH += 1;
        }
        let ty = *src.type_at(t);
        let mut r = switch ty.kind {
            TYPE_PATTERN => {
                let mut nt = ty;
                if ty.as_data.arr.elem != TYPE_NONE {
                    nt.as_data.arr.elem = self.reintern(src, ty.as_data.arr.elem);
                }
                if ty.as_data.arr.len != TYPE_NONE {
                    nt.as_data.arr.len = self.reintern(src, ty.as_data.arr.len);
                }
                self.intern_type(nt)
            },
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE | TYPE_ARRAY | TYPE_SIMD | TYPE_MASK => {
                let mut nt = ty;
                nt.as_data.elem = self.reintern(src, ty.as_data.elem);
                if ty.arr_sym() {
                    nt.as_data.arr.len = self.reintern(src, ty.as_data.arr.len);
                }
                self.intern_type(nt)
            },
            TYPE_INSTANCE => {
                let inst = *src.instance(ty.as_data.inst);
                let mut na: [TypeId; 8] = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
                for i in 0..inst.n {
                    na[i] = self.reintern(src, inst.args[i]);
                }
                self.intern_instance(inst.module, inst.decl, na[0..inst.n as usize])
            },
            TYPE_FIELD_PROJECTION => {
                let mut nt = ty;
                nt.as_data.proj.owner = self.reintern(src, ty.as_data.proj.owner);
                self.intern_type(nt)
            },
            TYPE_ASSOC => {
                let inst = *src.instance(ty.as_data.inst);
                let mut na: [TypeId; 8] = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
                for i in 0..inst.n {
                    na[i] = self.reintern(src, inst.args[i]);
                }
                self.intern_assoc(inst.module, inst.decl, na[0..inst.n as usize])
            },
            TYPE_DYN => {
                // dyn payload is an instance index (interface + optional type args): remap it
                // into this Ast's instance table, preserving kind/qualifier/module
                let inst = *src.instance(ty.as_data.inst);
                let mut na: [TypeId; 8] = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
                for i in 0..inst.n {
                    na[i] = self.reintern(src, inst.args[i]);
                }
                let r9 = if inst.decl == NODE_NONE {
                    self.intern_dyn_fn(na[0], ty.qualifier)
                } else {
                    let ii = self.intern_instance(inst.module, inst.decl, na[0..inst.n as usize]);
                    let mut nd = ty;
                    nd.as_data.inst = self.type_at(ii).as_data.inst;
                    self.intern_type(nd)
                };
                r9
            },
            TYPE_FUNCTION => {
                let mut it = TyInstance { module: 0, decl: NODE_NONE, n: 0 };
                if ty.fn_sig() || ty.fn_inst() {
                    it = *src.instance(ty.as_data.fnp.sig);
                    for i in 0..it.n {
                        it.args[i] = self.reintern(src, it.args[i]);
                    }
                }
                let r9 = if ty.fn_sig() {
                    self.intern_sig_rec(&it, ty.qualifier)
                } else if ty.fn_inst() {
                    self.intern_closure_inst(ty.module, ty.as_data.fnp.decl, it.decl, it.args[0..it.n as usize])
                } else {
                    self.intern_type(ty)
                };
                r9
            },
            _ => self.intern_type(ty),
        };
        if ty.has_pat() {
            r = self.with_pat(r, self.reintern(src, ty.pat()));
        }
        if unsafe TS_ON {
            unsafe TS_DEPTH -= 1;
            if t0 != 0 {
                ts_add(TS_REINTERN_NS, ts_now() - t0);
            }
        }
        return r;
    }

    /// Type `t` (a TYPE_BUILTIN, TYPE_ENUM or TYPE_INSTANCE) with pattern `p` (a TYPE_PATTERN), or with
    /// none when `p` is TYPE_NONE.
    pub(package) fn with_pat(self: &mut Self, t: TypeId, p: TypeId) TypeId {
        let mut y = *self.type_at(t);
        if p == TYPE_NONE {
            if !y.has_pat() {
                return t;
            }
            y.qualifier = y.qualifier & ~TQ_PAT;
            y.as_data.pat.slot = TYPE_NONE;
            return self.intern_type(y);
        }
        y.qualifier = y.qualifier | TQ_PAT;
        y.as_data.pat.slot = p;
        return self.intern_type(y);
    }

    /// The base of type `t`: `t` without its pattern.
    pub(package) fn pat_base(self: &mut Self, t: TypeId) TypeId {
        if t == TYPE_NONE || !self.type_at(t).has_pat() {
            return t;
        }
        return self.with_pat(t, TYPE_NONE);
    }

    /// Records the concrete type args a use site instantiates with (clamped to 8).
    pub(package) fn set_type_args(self: &mut Self, node: NodeId, args: []TypeId) {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        assert(!self.mono_rel.on, "mono is released");
        let mut u = MonoUse { node: node, n: m as u8 };
        for i in 0..m {
            u.args[i] = args[i];
        }
        self.mono.push(u);
        let v = self.mono.len() as u32;
        if (node & NODE_BODY) != 0 {
            let k = (node & NODE_BODY_MASK) as usize;
            ensure_u32_len(&mut self.b.mono_at, self.b.nodes.len(), k + 1);
            self.b.mono_at[k] = v;
        } else {
            ensure_u32_len(&mut self.mono_at, self.nodes.len(), node as usize + 1);
            self.mono_at[node as usize] = v;
        }
    }

    /// The `mono` slot recorded for `node` plus one, or 0 if none.
    pub(package) fn mono_slot(self: &Self, node: NodeId) u32 {
        assert(!self.mono_rel.on || !Ast::in_body(node), "mono of a released body node");
        return slot_of(&self.mono_at, &self.b.mono_at, node);
    }

    /// The type args recorded for `node`, or null if none.
    pub(package) fn type_args(self: &Self, node: NodeId) *const MonoUse {
        assert(!self.mono_rel.on || !Ast::in_body(node), "mono of a released body node");
        let idx = slot_of(&self.mono_at, &self.b.mono_at, node);
        if idx == 0 {
            return null;
        }
        return self.mono.at((idx - 1) as usize);
    }

    /// Borrow the type args recorded for `node`, if any.
    pub(package) fn type_args_ref(self: &Self, node: NodeId) Option<&MonoUse> {
        assert(!self.mono_rel.on || !Ast::in_body(node), "mono of a released body node");
        let idx = slot_of(&self.mono_at, &self.b.mono_at, node);
        if idx == 0 {
            return None;
        }
        return Some(self.mono.at((idx - 1) as usize));
    }

    /// Drop what a check recorded for node `n` (its conversion, bound call, `dyn` and deref uses, operator
    /// method, call info, index check, pattern value, and its instance's arguments) before a second check
    /// of its body: a record the second check does not make again must not stay.
    pub(package) fn forget_facts(self: &mut Self, n: NodeId) {
        let mi = slot_of(&self.mono_at, &self.b.mono_at, n);
        if mi != 0 {
            self.mono.index_mut(mi as usize - 1).n = 0;
        }
        let k = (n & NODE_BODY_MASK) as usize;
        let (ma, da, ya) = if (n & NODE_BODY) != 0 {
            (&mut self.b.mono_at, &mut self.b.deref_at, &mut self.b.dyn_at)
        } else {
            (&mut self.mono_at, &mut self.deref_at, &mut self.dyn_at)
        };
        if k < ma.len() {
            ma.set(k, 0);
        }
        if k < da.len() {
            da.set(k, 0);
        }
        if k < ya.len() {
            ya.set(k, 0);
        }
        let _ = self.coerce_at.remove(&n);
        let _ = self.bound_call_at.remove(&n);
        let _ = self.seq_pat_at.remove(&n);
        let _ = self.match_view_at.remove(&n);
        let _ = self.op_method.remove(&n);
        let _ = self.call_info.remove(&n);
        let _ = self.checked_index.remove(&n);
        let _ = self.pat_vals.remove(&n);
    }

    /// Record the conversion `node` needs. Last writer wins: a node re-checked against a new expected
    /// type converts to that one.
    pub(package) fn set_coerce(self: &mut Self, node: NodeId, target: TypeId, method: DefId) {
        self.coerces.push(CoerceUse { node: node, target: target, method: method });
        self.coerce_at.insert(node, self.coerces.len() as u32 - 1);
    }

    /// Record the conformance bound call `node` dispatches to (`BoundCall`). Last writer wins.
    pub(package) fn set_bound_call(self: &mut Self, node: NodeId, iface: TypeId) {
        self.bound_calls.push(BoundCall { node: node, iface: iface });
        self.bound_call_at.insert(node, self.bound_calls.len() as u32 - 1);
    }

    /// The `dyn I<args>` recorded for bound call `node`, or TYPE_NONE.
    pub(package) const fn bound_call_of(self: &Self, node: NodeId) TypeId {
        if let Some(i) = self.bound_call_at.get(&node) {
            return self.bound_calls.at((*i) as usize).iface;
        }
        return TYPE_NONE;
    }

    /// Record `SeqIndex<T, S>` dispatch on `NODE_PATTERN_SLICE` node `sp.node`. Last writer wins.
    pub(package) fn set_seq_pat(self: &mut Self, sp: SeqPatUse) {
        self.seq_pats.push(sp);
        self.seq_pat_at.insert(sp.node, self.seq_pats.len() as u32 - 1);
    }

    pub(package) const fn seq_pat_of(self: &Self, node: NodeId) *const SeqPatUse {
        if let Some(i) = self.seq_pat_at.get(&node) {
            return self.seq_pats.at((*i) as usize);
        }
        return null;
    }

    /// Record `MatchView` dispatch on `NODE_MATCH` or nested pattern node `mv.node`. Last writer wins.
    pub(package) fn set_match_view(self: &mut Self, mv: MatchViewUse) {
        self.match_views.push(mv);
        self.match_view_at.insert(mv.node, self.match_views.len() as u32 - 1);
    }

    pub(package) const fn match_view_of(self: &Self, node: NodeId) *const MatchViewUse {
        if let Some(i) = self.match_view_at.get(&node) {
            return self.match_views.at((*i) as usize);
        }
        return null;
    }

    pub(package) const fn coerce_of(self: &Self, node: NodeId) *const CoerceUse {
        if let Some(i) = self.coerce_at.get(&node) {
            return self.coerces.at((*i) as usize);
        }
        return null;
    }

    pub(package) fn add_dyn_use(self: &mut Self, node: NodeId, src: TypeId, dyn_ty: TypeId) {
        self.add_dyn_use_alloc(node, src, dyn_ty, TYPE_NONE);
    }
    pub(package) fn add_dyn_use_alloc(self: &mut Self, node: NodeId, src: TypeId, dyn_ty: TypeId, alloc: TypeId) {
        self.dyn_uses.push(DynUse { node: node, src: src, dyn_ty: dyn_ty, alloc: alloc });
        let v = self.dyn_uses.len() as u32;
        if (node & NODE_BODY) != 0 {
            let k = (node & NODE_BODY_MASK) as usize;
            ensure_u32_len(&mut self.b.dyn_at, self.b.nodes.len(), k + 1);
            self.b.dyn_at[k] = v;
        } else {
            ensure_u32_len(&mut self.dyn_at, self.nodes.len(), node as usize + 1);
            self.dyn_at[node as usize] = v;
        }
    }

    /// The dyn-erasure recorded at `node`, or null if none.
    pub(package) const fn dyn_use_at(self: &Self, node: NodeId) *const DynUse {
        let idx = slot_of(&self.dyn_at, &self.b.dyn_at, node);
        if idx == 0 {
            return null;
        }
        return self.dyn_uses.at((idx - 1) as usize);
    }

    pub(package) fn add_deref_use(self: &mut Self, du: &DerefUse) {
        self.deref_uses.push(*du);
        let v = self.deref_uses.len() as u32;
        let node = du.node;
        if (node & NODE_BODY) != 0 {
            let k = (node & NODE_BODY_MASK) as usize;
            ensure_u32_len(&mut self.b.deref_at, self.b.nodes.len(), k + 1);
            self.b.deref_at[k] = v;
        } else {
            ensure_u32_len(&mut self.deref_at, self.nodes.len(), node as usize + 1);
            self.deref_at[node as usize] = v;
        }
    }

    /// The auto-deref chain recorded at `node`, or null if none.
    pub(package) const fn deref_use_at(self: &Self, node: NodeId) *const DerefUse {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return null;
        }
        return self.deref_uses.at((idx - 1) as usize);
    }

    /// Borrow the auto-deref chain recorded at `node`, if any.
    pub(package) const fn deref_use_ref(self: &Self, node: NodeId) Option<&DerefUse> {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return None;
        }
        return Some(self.deref_uses.at((idx - 1) as usize));
    }

    /// The auto-deref chain recorded at `node`, writable (a mutable place use patches method hops
    /// to `deref_mut`), or null if none.
    pub(package) const fn deref_use_mut(self: &mut Self, node: NodeId) *mut DerefUse {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return null;
        }
        return self.deref_uses.index_mut((idx - 1) as usize);
    }

    /// Borrow the auto-deref chain recorded at `node` mutably, if any.
    pub(package) const fn deref_use_mut_ref(self: &mut Self, node: NodeId) Option<&mut DerefUse> {
        let idx = slot_of(&self.deref_at, &self.b.deref_at, node);
        if idx == 0 {
            return None;
        }
        return Some(self.deref_uses.index_mut((idx - 1) as usize));
    }

    // Each accessor selects the arena, then runs one indexed access: the select is a conditional
    // move, and the access inlines once.
    @always_inline
    pub(package) const fn at(self: &mut Self, id: NodeId) &mut Node {
        let sv = if (id & NODE_BODY) != 0 {
            &mut self.b.nodes
        } else {
            &mut self.nodes
        };
        return sv.index_mut((id & NODE_BODY_MASK) as usize);
    }
    @always_inline
    pub(package) const fn at_const(self: &Self, id: NodeId) &Node {
        let sv = if (id & NODE_BODY) != 0 {
            &self.b.nodes
        } else {
            &self.nodes
        };
        return sv.at((id & NODE_BODY_MASK) as usize);
    }
    /// The payload node `id` keeps outside itself (`NodeExt`); its kind must keep one (`ext_kind`):
    /// test the kind before reading the payload.
    @always_inline
    pub(package) const fn ext(self: &Self, id: NodeId) &NodeExt {
        let n = self.at_const(id);
        if !ext_kind(n.kind) {
            panic("Ast::ext: a node of this kind keeps its payload inline");
        }
        let sv = if (id & NODE_BODY) != 0 {
            &self.b.ext
        } else {
            &self.ext
        };
        return sv.at(n.as_data.ext.at as usize);
    }

    @always_inline
    pub(package) const fn ext_agg(self: &Self, id: NodeId) AggregateData {
        let k = self.at_const(id).kind;
        if k != NodeKind::NODE_STRUCT && k != NodeKind::NODE_ENUM {
            panic("Ast::ext_agg: wrong node kind");
        }
        return unsafe self.ext(id).aggregate;
    }

    @always_inline
    pub(package) const fn ext_extend(self: &Self, id: NodeId) ExtendData {
        if self.at_const(id).kind != NodeKind::NODE_EXTEND {
            panic("Ast::ext_extend: wrong node kind");
        }
        return unsafe self.ext(id).extend_def;
    }

    @always_inline
    pub(package) const fn ext_for(self: &Self, id: NodeId) ForData {
        let k = self.at_const(id).kind;
        if k != NodeKind::NODE_FOR && k != NodeKind::NODE_INLINE_FOR && k != NodeKind::NODE_PARALLEL_FOR && k != NodeKind::NODE_FORALL && k != NodeKind::NODE_EXISTS && k != NodeKind::NODE_FIELD_FOR {
            panic("Ast::ext_for: wrong node kind");
        }
        return unsafe self.ext(id).for_stmt;
    }

    @always_inline
    pub(package) const fn ext_gparam(self: &Self, id: NodeId) GenericParamData {
        if self.at_const(id).kind != NodeKind::NODE_GENERIC_PARAM {
            panic("Ast::ext_gparam: wrong node kind");
        }
        return unsafe self.ext(id).generic_param;
    }

    @always_inline
    pub(package) const fn ext_closure(self: &Self, id: NodeId) ClosureData {
        if self.at_const(id).kind != NodeKind::NODE_CLOSURE {
            panic("Ast::ext_closure: wrong node kind");
        }
        return unsafe self.ext(id).closure;
    }
    /// The associated type bindings of type path `id` (`Add<i32, Output = T>`): NODE_TYPE_ALIAS nodes,
    /// empty for most paths; only a generic bound's interface may carry them.
    pub(package) fn type_bindings(self: &Self, id: NodeId) NodeList {
        if self.path_bindings.len() == 0 {
            return NodeList { start: 0, len: 0 };
        }
        return switch self.path_bindings.get(&id) {
            Some(l) => *l,
            None => NodeList { start: 0, len: 0 },
        };
    }
    /// The name node of declaration `id`, a function, struct, enum, interface or generic parameter:
    /// its payload's `name`, read from the node.
    @always_inline
    pub(package) const fn ext_name(self: &Self, id: NodeId) NodeId {
        let n = self.at_const(id);
        let k = n.kind;
        if k != NodeKind::NODE_FUNCTION && k != NodeKind::NODE_STRUCT && k != NodeKind::NODE_ENUM && k != NodeKind::NODE_INTERFACE && k != NodeKind::NODE_GENERIC_PARAM {
            panic("Ast::ext_name: a node of this kind has no out-of-line name");
        }
        return n.as_data.ext.name;
    }
    /// The payload of node `id` to write; its kind keeps its payload outside the node (`ext_kind`).
    @always_inline
    pub(package) const fn ext_mut(self: &mut Self, id: NodeId) &mut NodeExt {
        if !ext_kind(self.at_const(id).kind) {
            panic("Ast::ext_mut: a node of this kind keeps its payload inline");
        }
        let x = self.at_const(id).as_data.ext.at as usize;
        let sv = if (id & NODE_BODY) != 0 {
            &mut self.b.ext
        } else {
            &mut self.ext
        };
        return sv.index_mut(x);
    }
    @always_inline
    pub(package) const fn list(self: &Self, list: NodeList) []NodeId {
        let sv = if (list.start & NODE_BODY) != 0 {
            &self.b.children
        } else {
            &self.children
        };
        return sv.slice_at((list.start & NODE_BODY_MASK) as usize, list.len as usize);
    }
    /// Whether the payload enum `decl` stores its tag in one byte: at most 256 variants and no explicit
    /// discriminant, so every tag is its variant's ordinal. Any other payload enum keeps the 4-byte C enum.
    /// The emitter's struct and the layout service both follow this.
    pub(package) const fn enum_tag_is_byte(self: &Self, decl: NodeId) bool {
        let ms = self.ext(decl).aggregate.members;
        let mut n: u32 = 0;
        for i in 0..ms.len {
            let vid = self.list(ms)[i as usize];
            if self.at_const(vid).kind != NodeKind::NODE_VARIANT {
                continue;
            }
            if self.at_const(vid).as_data.variant.value != NODE_NONE {
                return false;
            }
            n += 1;
        }
        return n <= 256;
    }
    /// Whether payload enum `decl` has the shape that can keep its discriminant in its payload (the
    /// niche; `ir::layout::niche_kind` decides on the payload's type): exactly two variants, no
    /// explicit discriminant, one variant without payload (`none`) and one with a single payload
    /// member (`some`). Never an `extern` enum.
    pub(package) const fn niche_shape(self: &Self, decl: NodeId, some: &mut NodeId, none: &mut NodeId) bool {
        if self.ext_agg(decl).is_extern {
            return false;
        }
        let ms = self.ext(decl).aggregate.members;
        *some = NODE_NONE;
        *none = NODE_NONE;
        let mut cnt: u32 = 0;
        for i in 0..ms.len {
            let vid = self.list(ms)[i as usize];
            let v = self.at_const(vid);
            if v.kind != NodeKind::NODE_VARIANT {
                continue;
            }
            cnt += 1;
            if v.as_data.variant.value != NODE_NONE {
                return false;
            }
            if v.as_data.variant.payload.len == 0 {
                *none = vid;
            } else if v.as_data.variant.payload.len == 1 {
                *some = vid;
            }
        }
        return cnt == 2 && *some != NODE_NONE && *none != NODE_NONE;
    }
    /// Resolves `ref_id` to a decl in THIS module (the DefId is stamped with `self.module`); use
    /// set_resolution_def for a foreign target.
    pub(package) const fn set_resolution(self: &mut Self, ref_id: NodeId, decl: NodeId) {
        self.set_resolution_def(ref_id, DefId { module: self.module, node: decl });
    }
    /// The resolved decl node with its module DROPPED -- use resolution_def when the target may
    /// live in another module.
    pub(package) const fn resolution(self: &Self, ref_id: NodeId) NodeId {
        return self.resolution_def(ref_id).node;
    }
    @always_inline
    pub(package) const fn resolution_def(self: &Self, ref_id: NodeId) DefId {
        // synthesized nodes (post-resolve desugars) have no slot: unresolved, not an abort
        let sv = if (ref_id & NODE_BODY) != 0 {
            &self.b.resolutions
        } else {
            &self.resolutions
        };
        return sv.get_or((ref_id & NODE_BODY_MASK) as usize, DefId { module: 0, node: NODE_NONE });
    }
    @always_inline
    pub(package) const fn set_resolution_def(self: &mut Self, ref_id: NodeId, decl: DefId) {
        let sv = if (ref_id & NODE_BODY) != 0 {
            &mut self.b.resolutions
        } else {
            &mut self.resolutions
        };
        sv.set((ref_id & NODE_BODY_MASK) as usize, decl);
    }
    /// Resolve the synthesized identifier `ref_id` for good: the resolver never looks its text up,
    /// and a re-resolve restores the binding (see `seeds`).
    pub(package) fn seed_resolution(self: &mut Self, ref_id: NodeId, decl: DefId) {
        assert(!self.seeds_rel.on, "seeds is released");
        self.set_resolution_def(ref_id, decl);
        self.seeds.push(Seed { at: ref_id, def: decl });
    }

    /// Record closure `node`'s emission facts: `entries` holds the captures, then `nparams`
    /// parameter types, then `nrets` return types. A later record replaces the earlier (a re-check).
    pub(package) fn record_closure(
        self: &mut Self,
        node: NodeId,
        is_closure: bool,
        nparams: u32,
        nrets: u32,
        mut_caps: u64,
        ref_caps: u64,
        entries: Vector<CapFact>,
    ) {
        // Under the intern lock: a layout on another task reads the facts (`closure_env`).
        self.ilock_enter();
        let start = self.cap_facts.len() as u32;
        let n = entries.len() as u32 - nparams - nrets;
        for i in 0..entries.len() {
            self.cap_facts.push(*entries.at(i));
        }
        let f = ClosureFact {
            node: node,
            is_closure: is_closure,
            nparams: nparams,
            nrets: nrets,
            ncaps: n,
            cap_start: start,
            mut_caps: mut_caps,
            ref_caps: ref_caps,
        };
        switch self.closure_at.get(&node) {
            Some(i) => {
                let k = *i;
                self.closure_facts.set(k as usize, f);
            },
            None => {
                self.closure_at.insert(node, self.closure_facts.len() as u32);
                self.closure_facts.push(f);
            },
        }
        self.ilock_leave();
    }

    /// Set closure `node`'s recorded by-`&mut` and by-reference capture bits (the intern lock, as
    /// `record_closure`); false when it records no facts.
    pub(package) fn set_closure_caps(self: &mut Self, node: NodeId, mut_caps: u64, ref_caps: u64) bool {
        self.ilock_enter();
        let mut ok = false;
        if let Some(cf) = self.closure_fact_mut_ref(node) {
            cf.mut_caps = mut_caps;
            cf.ref_caps = ref_caps;
            ok = true;
        }
        self.ilock_leave();
        return ok;
    }

    /// The capture types of closure `node` into `tys`, and the captures held by reference (`&mut`
    /// or `&`) as bits in `by_ref`, copied under the intern lock: the reader may run on another
    /// task than the module's checker. False when the closure records no capture.
    pub(package) fn closure_env(self: &Self, node: NodeId, tys: &mut Vector<TypeId>, by_ref: &mut u64) bool {
        self.ilock_enter();
        let mut ok = false;
        if let Some(cf) = self.closure_fact_ref(node) {
            if cf.ncaps != 0 {
                ok = true;
                let caps = self.caps_slice(cf);
                for k in 0..cf.ncaps as usize {
                    tys.push(caps[k].ty);
                }
                *by_ref = cf.mut_caps | cf.ref_caps;
            }
        }
        self.ilock_leave();
        return ok;
    }

    /// Record that `free` method `fnid`'s body resolves to module declaration `decl` (once).
    pub(package) fn record_free_touch(self: &mut Self, fnid: NodeId, decl: NodeId) {
        let key = fnid as u64 << 32 | decl as u64;
        let mut i = self.free_touched.len();
        while i > 0 && self.free_touched[i - 1] >> 32 == fnid as u64 {
            if self.free_touched[i - 1] == key {
                return;
            }
            i -= 1;
        }
        self.free_touched.push(key);
    }
    /// True when `free` method `fnid`'s body resolves to `decl`.
    pub(package) const fn free_touches(self: &Self, fnid: NodeId, decl: NodeId) bool {
        let key = fnid as u64 << 32 | decl as u64;
        for i in 0..self.free_touched.len() {
            if self.free_touched[i] == key {
                return true;
            }
        }
        return false;
    }

    /// The recorded facts of closure or function-type node `node`, if present.
    pub(package) const fn closure_fact_ref(self: &Self, node: NodeId) Option<&ClosureFact> {
        return switch self.closure_at.get(&node) {
            Some(i) => Some(self.closure_facts.at((*i) as usize)),
            None => None,
        };
    }
    pub(package) fn closure_fact_mut_ref(self: &mut Self, node: NodeId) Option<&mut ClosureFact> {
        return switch self.closure_at.get(&node) {
            Some(i) => {
                let k = *i;
                Some(self.closure_facts.index_mut(k as usize))
            },
            None => None,
        };
    }
    /// All cap-fact entries of closure `f` (captures, then params, then returns).
    pub(package) const fn caps_slice(self: &Self, f: &ClosureFact) []CapFact {
        let s = f.cap_start as usize;
        let n = (f.ncaps + f.nparams + f.nrets) as usize;
        return self.cap_facts.as_slice()[s..s + n];
    }

    /// `id` with its `move` and `unsafe` prefixes removed, and its `as` casts too when `casts`.
    pub(package) const fn peel(self: &Self, id: NodeId, casts: bool) NodeId {
        let mut e = id;
        loop {
            let n = self.at_const(e);
            if casts && n.kind == NodeKind::NODE_CAST {
                e = n.as_data.cast.expression;
            } else if n.kind == NodeKind::NODE_UNARY && (n.as_unary().op == tt::TokenType::Move || n.as_unary().op == tt::TokenType::Unsafe) {
                e = n.as_data.unary.operand;
            } else {
                return e;
            }
        }
    }

    /// The parameter and return lists of signature node `id` (a function, closure or function type) in
    /// `ps` and `rs`; false, leaving both untouched, for any other node.
    pub(package) const fn sig_lists(self: &Self, id: NodeId, ps: &mut NodeList, rs: &mut NodeList) bool {
        let n = self.at_const(id);
        if n.kind == NodeKind::NODE_FUNCTION {
            *ps = self.ext(id).function.params;
            *rs = self.ext(id).function.returns;
        } else if n.kind == NodeKind::NODE_CLOSURE {
            *ps = self.ext(id).closure.params;
            *rs = self.ext(id).closure.returns;
        } else if n.kind == NodeKind::NODE_FUNCTION_TYPE {
            *ps = n.as_data.function_type.params;
            *rs = n.as_data.function_type.returns;
        } else {
            return false;
        }
        return true;
    }

    /// Whether generic argument `id` is a braced const expression (`F<{N * 2}>`, `F<{E::A}>`,
    /// `F<{K}>`). The parser reads every other argument as a type, a lifetime or an integer literal.
    pub(package) const fn is_const_expr_arg(self: &Self, id: NodeId) bool {
        let k = self.at_const(id).kind;
        return k != NodeKind::NODE_TYPE_PATH && k != NodeKind::NODE_POINTER_TYPE && k != NodeKind::NODE_REFERENCE_TYPE && k != NodeKind::NODE_SLICE_TYPE && k != NodeKind::NODE_ARRAY_TYPE && k != NodeKind::NODE_FUNCTION_TYPE && k != NodeKind::NODE_DYN_TYPE && k != NodeKind::NODE_TUPLE_TYPE && k != NodeKind::NODE_PATTERN_TYPE && k != NodeKind::NODE_LIFETIME && k != NodeKind::NODE_LITERAL && k != NodeKind::NODE_BOOL_TYPE && k != NodeKind::NODE_FIELD_TYPE;
    }

    /// The type node of signature slot `slot`: a parameter's declared type (NODE_NONE when it has none),
    /// or `slot` itself (a bare type in a return list).
    pub(package) const fn slot_type_node(self: &Self, slot: NodeId) NodeId {
        let n = self.at_const(slot);
        if n.kind == NodeKind::NODE_PARAMETER {
            return n.as_data.parameter.ty;
        }
        return slot;
    }

    /// The declaration type-path node `tn` resolves to: its own resolution, else its last part's
    /// (node NODE_NONE when neither resolves).
    pub(package) const fn path_def(self: &Self, tn: NodeId) DefId {
        let d = self.resolution_def(tn);
        if d.node != NODE_NONE || self.at_const(tn).kind != NodeKind::NODE_TYPE_PATH {
            return d;
        }
        let parts = self.at_const(tn).as_data.type_path.parts;
        if parts.len == 0 {
            return d;
        }
        return self.resolution_def(self.list(parts)[(parts.len - 1) as usize]);
    }

    /// The top-level extend or interface whose item list holds `fnode`; NODE_NONE when none.
    pub(package) const fn container_of(self: &Self, fnode: NodeId) NodeId {
        return switch self.member_of.get(&fnode) {
            Some(c) => *c,
            None => NODE_NONE,
        };
    }

    /// The number of parameters of the extend that holds `fnode`; -1 when no extend holds it.
    pub(package) const fn extend_arity(self: &Self, fnode: NodeId) i32 {
        let c = self.container_of(fnode);
        if c == NODE_NONE || self.at_const(c).kind != NodeKind::NODE_EXTEND {
            return -1;
        }
        return self.ext(c).extend_def.generics.len as i32;
    }

    /// Enclosing non-lifetime generic parameter nodes of `fn_node` in canonical order:
    /// enclosing extend's generics (or interface's `Self` node then interface's generics),
    /// then `fn_node`'s own generics. Writes up to 8 nodes into `out` and returns total count.
    pub(package) fn fn_enclosing_generics(self: &Self, fn_node: NodeId, out: &mut [NodeId; 8]) u32 {
        if fn_node == NODE_NONE || self.at_const(fn_node).kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let mut n: u32 = 0;
        let cont = self.container_of(fn_node);
        if cont != NODE_NONE {
            let ck = self.at_const(cont).kind;
            if ck == NodeKind::NODE_EXTEND {
                let eg = self.ext(cont).extend_def.generics;
                for i in 0..eg.len {
                    let gp = self.list(eg)[i as usize];
                    if !self.ext_gparam(gp).is_lifetime {
                        if n < 8 {
                            out[n as usize] = gp;
                        }
                        n += 1;
                    }
                }
            } else if ck == NodeKind::NODE_INTERFACE {
                if n < 8 {
                    out[n as usize] = cont;
                }
                n += 1;
                let ig = self.ext(cont).interface_def.generics;
                for i in 0..ig.len {
                    let gp = self.list(ig)[i as usize];
                    if !self.ext_gparam(gp).is_lifetime {
                        if n < 8 {
                            out[n as usize] = gp;
                        }
                        n += 1;
                    }
                }
            }
        }
        let fg = self.ext(fn_node).function.generics;
        for i in 0..fg.len {
            let gp = self.list(fg)[i as usize];
            if !self.ext_gparam(gp).is_lifetime {
                if n < 8 {
                    out[n as usize] = gp;
                }
                n += 1;
            }
        }
        return n;
    }

    /// Record `container` as the extend or interface of every node in `items`, or forget it
    /// (NODE_NONE) when the platform filter drops the container.
    pub(package) fn set_members(self: &mut Self, container: NodeId, items: NodeList) {
        for i in 0..items.len {
            let m = self.list(items)[i as usize];
            if container == NODE_NONE {
                let _ = self.member_of.remove(&m);
            } else {
                self.member_of.insert(m, container);
            }
            let mk = self.at_const(m).kind;
            if mk == NodeKind::NODE_FIELD_FOR {
                let body = self.ext_for(m).body;
                if body != NODE_NONE {
                    let stmts = self.at_const(body).as_data.block.statements;
                    self.set_members(container, stmts);
                }
            } else if mk == NodeKind::NODE_FIELD_IF {
                let ifs = self.at_const(m).as_data.if_stmt;
                if ifs.then_branch != NODE_NONE {
                    let stmts = self.at_const(ifs.then_branch).as_data.block.statements;
                    self.set_members(container, stmts);
                }
                if ifs.else_branch != NODE_NONE {
                    if self.at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                        let tmp = self.at_const(ifs.else_branch).as_data.if_stmt;
                        if tmp.then_branch != NODE_NONE {
                            let stmts = self.at_const(tmp.then_branch).as_data.block.statements;
                            self.set_members(container, stmts);
                        }
                        if tmp.else_branch != NODE_NONE {
                            let one = NodeList { start: 0, len: 0 };
                            let _ = one;
                            self.set_member_if(container, ifs.else_branch);
                        }
                    } else {
                        let stmts = self.at_const(ifs.else_branch).as_data.block.statements;
                        self.set_members(container, stmts);
                    }
                }
            }
        }
    }

    fn set_member_if(self: &mut Self, container: NodeId, id: NodeId) {
        if container == NODE_NONE {
            let _ = self.member_of.remove(&id);
        } else {
            self.member_of.insert(id, container);
        }
        let ifs = self.at_const(id).as_data.if_stmt;
        if ifs.then_branch != NODE_NONE {
            let stmts = self.at_const(ifs.then_branch).as_data.block.statements;
            self.set_members(container, stmts);
        }
        if ifs.else_branch != NODE_NONE {
            if self.at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.set_member_if(container, ifs.else_branch);
            } else {
                let stmts = self.at_const(ifs.else_branch).as_data.block.statements;
                self.set_members(container, stmts);
            }
        }
    }

    /// The first attribute of `kind` on `owner`; null when none.
    pub(package) const fn attr_of(self: &Self, owner: NodeId, kind: AttrKind) *const Attr {
        return switch self.attr_ix.get(&(owner as u64 << 8 | kind as u64)) {
            Some(i) => self.attrs.at((*i) as usize),
            None => null,
        };
    }

    /// The first attribute of `kind` on `owner`, if present.
    pub(package) const fn attr_ref(self: &Self, owner: NodeId, kind: AttrKind) Option<&Attr> {
        return switch self.attr_ix.get(&(owner as u64 << 8 | kind as u64)) {
            Some(i) => Some(self.attrs.at((*i) as usize)),
            None => None,
        };
    }

    /// True when `item`, or the extend that holds it, is `@platform`-, `@arch`- or `@when`-gated: another
    /// build compiles another variant of it, or none.
    pub(package) const fn build_gated(self: &Self, item: NodeId) bool {
        let c = self.container_of(item);
        return self.gate_on(item) || c != NODE_NONE && self.gate_on(c);
    }

    const fn gate_on(self: &Self, id: NodeId) bool {
        return self.attr_of(id, AttrKind::ATTR_PLATFORM) != null || self.attr_of(id, AttrKind::ATTR_ARCH) != null || self.attr_of(
            id,
            AttrKind::ATTR_WHEN,
        ) != null;
    }

    /// The `@unsafe(...)` claims of `owner` (`UNSAFE_*` bits), 0 without one.
    pub(package) const fn unsafe_claims(self: &Self, owner: NodeId) u32 {
        return switch self.attr_ref(owner, AttrKind::ATTR_UNSAFE) {
            Some(at) => at.arg,
            None => 0u32,
        };
    }

    /// True when enum `decl` has a variant with a payload (it emits as a tagged struct, tagged by
    /// declaration ordinal).
    pub(package) const fn enum_has_payload(self: &Self, decl: NodeId) bool {
        let ms = self.ext(decl).aggregate.members;
        for i in 0..ms.len {
            if self.at_const(self.list(ms)[i as usize]).as_data.variant.payload.len != 0 {
                return true;
            }
        }
        return false;
    }

    /// The smallest integer that holds every discriminant of enum `decl`: its bytes (1, 2 or 4; 4 is
    /// the C enum, an `int`), with ENUM_INT_SIGNED when one is negative. 0 while an explicit
    /// discriminant is not checked yet.
    pub(package) const fn enum_int(self: &Self, decl: NodeId) u8 {
        let agg = self.ext_agg(decl);
        if self.enum_explicit(decl) {
            return agg.discr_int;
        }
        return discr_int(0, agg.members.len as i64 - 1);
    }

    /// Whether a variant of enum `decl` has an explicit discriminant.
    pub(package) const fn enum_explicit(self: &Self, decl: NodeId) bool {
        let ms = self.ext(decl).aggregate.members;
        for i in 0..ms.len {
            if self.at_const(self.list(ms)[i as usize]).as_data.variant.value != NODE_NONE {
                return true;
            }
        }
        return false;
    }

    /// The type node of aggregate member `mid`: a named member's (NODE_FIELD) declared type, a tuple
    /// member itself (tuple members are bare type nodes), NODE_NONE otherwise.
    pub(package) const fn member_type_node(self: &Self, mid: NodeId, is_tuple: bool) NodeId {
        let n = self.at_const(mid);
        if n.kind == NodeKind::NODE_FIELD {
            return n.as_data.field.ty;
        }
        return pick(is_tuple, mid, NODE_NONE);
    }

    /// The type of aggregate member `mid`: its recorded type, else a named member's declared type.
    @always_inline
    pub(package) const fn member_ty(self: &Self, mid: NodeId) TypeId {
        let t = self.type_of(mid);
        if t != TYPE_NONE {
            return t;
        }
        let n = self.at_const(mid);
        if n.kind == NodeKind::NODE_FIELD {
            return self.type_of(n.as_data.field.ty);
        }
        return TYPE_NONE;
    }

    /// The name node of item `decl` (a function, struct, enum, interface, type alias or constant);
    /// NODE_NONE for another kind.
    pub(package) const fn item_name(self: &Self, decl: NodeId) NodeId {
        let n = self.at_const(decl);
        return switch n.kind {
            NODE_FUNCTION => self.ext_name(decl),
            NODE_STRUCT | NODE_ENUM => self.ext_name(decl),
            NODE_INTERFACE => self.ext_name(decl),
            NODE_TYPE_ALIAS => n.as_data.type_alias.name,
            NODE_CONST => n.as_data.const_def.name,
            _ => NODE_NONE,
        };
    }

    /// The name text of binding declaration `decl` (a let, parameter, loop binding, pattern name
    /// or bare identifier); empty otherwise.
    pub(package) const fn decl_name_span(self: &Self, decl: NodeId) tok::Span {
        let n = self.at_const(decl);
        if n.kind == NodeKind::NODE_LET {
            return self.at_const(n.as_data.let_stmt.name).as_data.name.text;
        }
        if n.kind == NodeKind::NODE_PARAMETER {
            return self.at_const(n.as_data.parameter.name).as_data.name.text;
        }
        if n.kind == NodeKind::NODE_FOR || n.kind == NodeKind::NODE_INLINE_FOR {
            // A pattern binding's names declare themselves; a lone `mut x` names the loop's local.
            let b = self.at_const(self.ext(decl).for_stmt.binding);
            if b.kind == NodeKind::NODE_IDENTIFIER {
                return b.as_data.name.text;
            }
            if b.kind == NodeKind::NODE_PATTERN_NAME && b.as_data.pattern.children.len == 0 {
                return self.at_const(b.as_data.pattern.name).as_data.name.text;
            }
            return tok::Span { start: 0, end: 0 };
        }
        if n.kind == NodeKind::NODE_PATTERN_NAME {
            return self.at_const(n.as_data.pattern.name).as_data.name.text;
        }
        if n.kind == NodeKind::NODE_IDENTIFIER {
            return n.as_data.name.text;
        }
        return tok::Span { start: 0, end: 0 };
    }
    /// Is call `id` spelled `x.free()`: a member call with no path and no arguments whose member is
    /// named `free`? When no method resolves for it, the call is an explicit drop: destruction IS
    /// the call, and there is no callee declaration to run or to pin.
    pub(package) const fn is_free_call(self: &Self, id: NodeId, src: str) bool {
        let d = self.at_const(id).as_data.call;
        if d.args.len != 0 {
            return false;
        }
        let c = self.at_const(d.callee);
        if c.kind != NodeKind::NODE_MEMBER || c.as_member().path {
            return false;
        }
        let msp = self.at_const(c.as_data.member.member).as_data.name.text;
        if (msp.end - msp.start) as usize != 4 {
            return false;
        }
        return src.slice(msp.start as usize, msp.end as usize) == "free";
    }
    /// Builtin TypeIds are fixed by init_types' seeding: pool slot 0 is TYPE_ERROR, then the
    /// builtins in enum order -- hence b + 1.
    pub(package) const fn builtin(b: BuiltinType) TypeId {
        return b as TypeId + 1;
    }
    @always_inline
    pub(package) const fn set_type(self: &mut Self, n: NodeId, t: TypeId) {
        if self.tlog_on {
            self.tlog.push(n as u64 << 32 | self.type_of(n) as u64);
        }
        let tv = if (n & NODE_BODY) != 0 {
            &mut self.b.types
        } else {
            &mut self.types
        };
        tv.set((n & NODE_BODY_MASK) as usize, t);
    }
    @always_inline
    pub(package) const fn type_of(self: &Self, n: NodeId) TypeId {
        // nodes synthesized after init_types (typecheck-time desugars) have no slot yet; the
        // constant engine reads through partially-typed modules and must see "untyped", not a
        // bounds abort
        let tv = if (n & NODE_BODY) != 0 {
            &self.b.types
        } else {
            &self.types
        };
        return tv.get_or((n & NODE_BODY_MASK) as usize, TYPE_NONE);
    }
    pub(package) const fn type_at(self: &Self, t: TypeId) &Ty {
        if (t & TYPE_PROV) == 0 {
            if let Some(g) = self.gt_ref() {
                return g.at(t as usize);
            }
        }
        let k = (t & TYPE_PROV_MASK) as usize;
        assert(k < self.pool.len(), "provisional type id outside this module's pool (another module's, or published)");
        return self.pool.at(k);
    }

    /// Approximate owned bytes (vector CAPACITIES, not lengths): the LSP retention budget's
    /// accounting unit. The map tables are omitted -- small next to the arenas.
    pub(package) const fn retained_bytes(self: &Self) usize {
        return self.nodes.retained() + self.ext.retained() + self.children.retained() + self.b.retained() + self.scratch.capacity() * 4 + self.resolutions.retained() + self.pool.retained() + self.used.capacity() * 4 + self.used_inst.capacity() * 4 + self.used_bits.capacity() * 8 + self.types.retained() + self.mono.capacity() * sizeof(MonoUse) + self.mono_at.capacity() * 4 + self.dyn_uses.capacity() * sizeof(DynUse) + self.dyn_at.capacity() * 4 + self.deref_uses.capacity() * sizeof(DerefUse) + self.deref_at.capacity() * 4 + self.attrs.capacity() * sizeof(Attr) + self.attr_vals.capacity() * sizeof(AttrVal) + self.metas.capacity() * sizeof(MetaAttr) + self.custom_attrs.capacity() * sizeof(CustomAttr) + self.coerces.capacity() * sizeof(CoerceUse) + self.bound_calls.capacity() * sizeof(BoundCall) + self.method_refs.capacity() * sizeof(MethodRef) + self.wide_lits.capacity() * sizeof(WideLit) + self.proj_obs.capacity() * sizeof(ProjOb) + self.dmd_uses.capacity() * sizeof(ProjOb) + self.frame_uses.capacity() * sizeof(FrameUse) + self.ob_guards.capacity() * sizeof(GuardEnt) + self.lifetime_decls.capacity() * sizeof(LifetimeDecl) + self.where_bounds.capacity() * sizeof(WhereBound) + self.seeds.capacity() * sizeof(Seed) + self.closure_facts.capacity() * sizeof(ClosureFact) + self.cap_facts.capacity() * sizeof(CapFact) + self.closure_lts.capacity() * 8 + self.free_touched.capacity() * 8 + (self.ghost_refs.capacity() + self.ghost_types.capacity()) * 8;
    }

    /// Add this module's syntax accounting to `out` (SC_SYNTAX_STATS): the body arena holds the
    /// releasable body syntax; a pinned body (generic, `const fn`, interface default, generic
    /// extend member) and every constant initializer stay in the module arena.
    pub(package) fn syntax_stats(self: &Self, out: &mut SyntaxStats) {
        let nodes_cap = self.nodes.retained() + self.ext.retained() + self.b.nodes.retained() + self.b.ext.retained();
        let children_cap = self.children.retained() + self.b.children.retained();
        let resolutions = self.resolutions.retained() + self.b.resolutions.retained();
        let types = self.types.retained() + self.b.types.retained();
        out.nodes += self.nnodes();
        out.body_nodes += self.b.nodes.len();
        out.nodes_cap += nodes_cap;
        out.children += self.children.len() + self.b.children.len();
        out.body_children += self.b.children.len();
        out.children_cap += children_cap;
        out.resolutions += resolutions;
        out.types += types;
        out.pool += self.pool.retained();
        out.tables += self.retained_bytes() - nodes_cap - children_cap - resolutions - types - self.pool.retained();
        if self.nodes.len() == 0 {
            return;
        }
        let items = self.at_const(self.root).as_data.program.items;
        for i in 0..items.len {
            let id = self.list(items)[i as usize];
            let k = self.at_const(id).kind;
            if k == NodeKind::NODE_FUNCTION {
                if self.ext(id).function.body != NODE_NONE {
                    out.bodies += 1;
                }
            } else if k == NodeKind::NODE_EXTEND || k == NodeKind::NODE_INTERFACE {
                let members = if k == NodeKind::NODE_EXTEND {
                    self.ext(id).extend_def.items
                } else {
                    self.ext(id).interface_def.items
                };
                for j in 0..members.len {
                    let m = self.list(members)[j as usize];
                    if self.at_const(m).kind == NodeKind::NODE_FUNCTION && self.ext(m).function.body != NODE_NONE {
                        out.bodies += 1;
                    }
                }
            }
        }
    }

    /// True if this module recorded any SoA/AoSoA sugar nodes needing desugaring.
    @always_inline
    pub(package) const fn has_soa_syntax(self: &Self) bool {
        return self.soa_col_projs.len() != 0 || self.soa_elems.len() != 0 || self.soa_fors.len() != 0;
    }

    /// Index into `soa_col_projs` for `node`, or `-1`.
    pub(package) const fn soa_col_proj_idx(self: &Self, node: NodeId) i32 {
        let mut i = self.soa_col_projs.len();
        while i > 0 {
            i -= 1;
            if self.soa_col_projs[i].node == node {
                return i as i32;
            }
        }
        return -1;
    }

    /// Index into `soa_elems` for `node`, or `-1`.
    pub(package) const fn soa_elem_idx(self: &Self, node: NodeId) i32 {
        let mut i = self.soa_elems.len();
        while i > 0 {
            i -= 1;
            if self.soa_elems[i].node == node {
                return i as i32;
            }
        }
        return -1;
    }

    /// Index into `soa_fors` for `NODE_FOR` `node`, or `-1`.
    pub(package) const fn soa_for_idx(self: &Self, node: NodeId) i32 {
        let mut i = self.soa_fors.len();
        while i > 0 {
            i -= 1;
            if self.soa_fors[i].node == node {
                return i as i32;
            }
        }
        return -1;
    }
}

/// Syntax accounting over a package (`Ast::syntax_stats`), bytes are retained capacities.
pub(package) struct SyntaxStats {
    pub(package) nodes: usize,
    pub(package) body_nodes: usize,
    pub(package) bodies: usize,
    pub(package) children: usize,
    pub(package) body_children: usize,
    pub(package) nodes_cap: usize,
    pub(package) children_cap: usize,
    pub(package) resolutions: usize,
    pub(package) types: usize,
    pub(package) pool: usize,
    pub(package) tables: usize, // every other per-module side table
}

// The per-node index slot of `node` in the module (`v`) or body (`vb`) table, 0 when unrecorded.
@always_inline
const fn slot_of(v: &Vector<u32>, vb: &Vector<u32>, node: NodeId) u32 {
    let tv = pick((node & NODE_BODY) != 0, vb, v);
    let k = (node & NODE_BODY_MASK) as usize;
    if k >= tv.len() {
        return 0;
    }
    return tv[k];
}

fn ensure_u32_len(v: &mut Vector<u32>, nodes_len: usize, need: usize) {
    let want = need.max(nodes_len);
    if v.len() >= want {
        return;
    }
    if v.len() == 0 {
        v.reserve_exact(want + 64);
    }
    v.resize_default(want);
}

fn remap_types_vec(sv: &mut SplitVec<TypeId>, map: &Vector<TypeId>) {
    let mp = map.as_slice();
    let bl = sv.base.len();
    let bp = sv.base.as_mut_slice();
    for i in 0..bl {
        let t = bp[i];
        if (t & TYPE_PROV) != 0 {
            bp[i] = mp[(t & TYPE_PROV_MASK) as usize];
        }
    }
    if sv.split != SV_UNFROZEN {
        let ol = sv.ovf.len();
        for i in 0..ol {
            let p = sv.ovf.index_mut(i);
            let t = *p;
            if (t & TYPE_PROV) != 0 {
                *p = mp[(t & TYPE_PROV_MASK) as usize];
            }
        }
    }
}

/// The builtin type a numeric literal's suffix names, or BT_COUNT if it has none. On a match,
/// *sfx_start receives the suffix's start offset. In a hex literal, f32/f64 only
/// count as a suffix after a 'p' exponent -- otherwise those bytes are hex digits.
pub(package) const fn ast_numeric_suffix(src: str, start: u32, end: u32, sfx_start: &mut u32) BuiltinType {
    let len = end - start;
    if len <= 2 {
        return BT_COUNT;
    }
    let last = src[(end - 1) as usize];
    if last == b'8' {
        let c = src[(end - 2) as usize];
        if c == b'i' {
            *sfx_start = end - 2;
            return BT_I8;
        }
        if c == b'u' {
            *sfx_start = end - 2;
            return BT_U8;
        }
        return BT_COUNT;
    }
    if last == b'6' {
        if len > 3 && src[(end - 2) as usize] == b'1' {
            let c = src[(end - 3) as usize];
            if c == b'i' {
                *sfx_start = end - 3;
                return BT_I16;
            }
            if c == b'u' {
                *sfx_start = end - 3;
                return BT_U16;
            }
        }
        return BT_COUNT;
    }
    if last == b'2' || last == b'4' {
        let d2 = if last == b'2' {
            b'3'
        } else {
            b'6'
        };
        if len > 3 && src[(end - 2) as usize] == d2 {
            let c = src[(end - 3) as usize];
            if c == b'i' {
                *sfx_start = end - 3;
                return pick(last == b'2', BuiltinType::BT_I32, BuiltinType::BT_I64);
            }
            if c == b'u' {
                *sfx_start = end - 3;
                return pick(last == b'2', BuiltinType::BT_U32, BuiltinType::BT_U64);
            }
            if c == b'f' {
                let hex = src[start as usize] == b'0' && (src[(start + 1) as usize] | 0x20u8) == b'x';
                let mut ok = !hex;
                if hex {
                    let mut i = start + 2;
                    while i < end - 3 {
                        if (src[i as usize] | 0x20u8) == b'p' {
                            ok = true;
                            break;
                        }
                        i += 1;
                    }
                }
                if ok {
                    *sfx_start = end - 3;
                    return pick(last == b'2', BuiltinType::BT_F32, BuiltinType::BT_F64);
                }
            }
        }
        return BT_COUNT;
    }
    if last == b'e' && len > 5 && src[(end - 2) as usize] == b'z' && src[(end - 3) as usize] == b'i' && src[(end - 4) as usize] == b's' {
        let c = src[(end - 5) as usize];
        if c == b'i' {
            *sfx_start = end - 5;
            return BT_ISIZE;
        }
        if c == b'u' {
            *sfx_start = end - 5;
            return BT_USIZE;
        }
    }
    return BT_COUNT;
}

/// The value of float literal text `raw`, decimal or hex (`0x1.8p3`), with `_` separators and an
/// `f32`/`f64` suffix allowed, rounded once to f32 when `single` (the C compiler rounds an `f`-suffixed
/// literal once). None when the text is not a float literal.
pub(package) fn float_literal_value(src: str, raw: tok::Span, single: bool) Option<f64> {
    let mut end = raw.end;
    let _ = ast_numeric_suffix(src, raw.start, raw.end, &mut end);
    let mut txt = src.slice(raw.start as usize, end as usize);
    let mut clean = String::new();
    if txt.contains("_") {
        for i in 0..txt.len() {
            if txt[i] != b'_' {
                clean.push_byte(txt[i]);
            }
        }
        txt = clean.as_str();
    }
    if txt.len() > 2 && txt[0] == b'0' && (txt[1] | 0x20u8) == b'x' {
        return hex_float_value(txt.slice(2, txt.len()), single);
    }
    if single {
        return switch txt.parse_f32() {
            Some(v) => Some(v),
            None => Option::<f64>::None,
        };
    }
    return txt.parse_f64();
}

// The value of hex float digits `t` (after `0x`: hex digits, an optional fraction, a `p` exponent),
// rounded once, to nearest even, to f32 (`single`) or f64, subnormals included.
const fn hex_float_value(t: str, single: bool) Option<f64> {
    let mut mant: u64 = 0;
    let mut e: i64 = 0;
    let mut sticky = false;
    let mut dot = false;
    let mut any = false;
    let mut i: usize = 0;
    while i < t.len() && (t[i] | 0x20u8) != b'p' {
        let c = t[i];
        i += 1;
        if c == b'.' && !dot {
            dot = true;
            continue;
        }
        let lc = c | 0x20u8;
        let d: u64 = if c >= b'0' && c <= b'9' {
            c - b'0'
        } else if lc >= b'a' && lc <= b'f' {
            (lc - b'a') as u64 + 10
        } else {
            return None;
        };
        any = true;
        if mant < 1u64 << 60 {
            mant = mant * 16 + d;
            if dot {
                e -= 4;
            }
        } else {
            // Past 60 bits a digit only marks the bits below the rounding point.
            sticky = sticky || d != 0;
            if !dot {
                e += 4;
            }
        }
    }
    if !any || i + 1 >= t.len() {
        return None;
    }
    i += 1;
    let neg = t[i] == b'-';
    if t[i] == b'-' || t[i] == b'+' {
        i += 1;
    }
    if i >= t.len() {
        return None;
    }
    let mut pe: i64 = 0;
    while i < t.len() {
        if t[i] < b'0' || t[i] > b'9' {
            return None;
        }
        // Past 100000 the value is zero or infinite in every float format.
        if pe < 100000 {
            pe = pe * 10 + (t[i] - b'0') as i64;
        }
        i += 1;
    }
    e += if neg {
        0 - pe
    } else {
        pe
    };
    if mant == 0 {
        return Some(0.0);
    }
    if sticky {
        mant |= 1; // mant has 61 or more bits: bit 0 lies below every rounding point
    }
    let prec: i64 = pick(single, 24, 53);
    let emin: i64 = pick(single, -126, -1022);
    let emax: i64 = pick(single, 127, 1023);
    let bits = 64 - mant.leading_zeros() as i64;
    let lead = e + bits - 1; // the exponent of the leading bit
    let mut keep = prec;
    if lead < emin {
        keep = prec - (emin - lead); // a subnormal keeps fewer bits
    }
    let drop = bits - keep;
    if drop > 64 {
        return Some(0.0);
    }
    if drop > 0 {
        let q = if drop == 64 {
            0u64
        } else {
            mant >> drop as u64
        };
        let rem = mant - if drop == 64 {
            0u64
        } else {
            q << drop as u64
        };
        let half = 1u64 << (drop - 1) as u64;
        mant = q;
        if rem > half || rem == half && (q & 1) == 1 {
            mant += 1;
        }
        e += drop;
    }
    if mant == 0 {
        return Some(0.0);
    }
    if e + (64 - mant.leading_zeros() as i64) - 1 > emax {
        return Some(1.0 as f64 / 0.0 as f64);
    }
    // mant * 2^e is a value of the format, so every scaling step below is exact.
    let mut v = mant as f64;
    while e >= 60 {
        v = v * 1152921504606846976.0;
        e -= 60;
    }
    while e <= -60 {
        v = v / 1152921504606846976.0;
        e += 60;
    }
    if e < 0 {
        v = v / (1u64 << (0 - e) as u64) as f64;
    } else {
        v = v * (1u64 << e as u64) as f64;
    }
    return Some(v);
}

/// The value of a decimal integer literal (`_` separators and an integer suffix allowed), -1 for
/// any other literal text.
pub(package) const fn bc_decimal(src: str, raw: tok::Span) i64 {
    let mut end = raw.end;
    let sfx = ast_numeric_suffix(src, raw.start, raw.end, &mut end);
    if sfx == BuiltinType::BT_F32 || sfx == BuiltinType::BT_F64 || end <= raw.start {
        return -1;
    }
    let mut v: i64 = 0;
    for i in raw.start..end {
        let c = src[i as usize];
        if c == b'_' {
            continue;
        }
        if c < b'0' || c > b'9' || v > 0xFFFFFFFF {
            return -1;
        }
        v = v * 10 + (c - b'0') as i64;
    }
    return v;
}

// ---- Persist (the checked prelude image, `utils::persist`) ------------------------------------------

/// The package type table an `Ast` reads through (`Ast.gt`). The prelude image does not save the
/// pointer: the loader binds it again (`Package::bind_types`).
pub(package) struct PoolPtr {
    pub(package) p: *mut TypePool,
}

extend PoolPtr as Persist {
    fn save(self: &PoolPtr, w: &mut Writer) {}

    fn load(self: &mut PoolPtr, r: &mut Reader) {
        self.p = null;
    }
}

// The syntax lock is held by nobody outside a stage: a loaded module gets a fresh one. The value
// it replaces is all-zero bytes (`load_new`), which a semaphore cannot release.
extend psy::Semaphore as Persist {
    fn save(self: &psy::Semaphore, w: &mut Writer) {}

    fn load(self: &mut psy::Semaphore, r: &mut Reader) {
        forget(replace(self, psy::Semaphore::new(1)));
    }
}

extend<T: Copy + Persist> ChunkPool<T> as Persist {
    fn save(self: &ChunkPool<T>, w: &mut Writer) {
        w.u64(self.len() as u64);
        for i in 0..self.len() {
            self.at(i).save(w);
        }
    }

    fn load(self: &mut ChunkPool<T>, r: &mut Reader) {
        let n = r.u64() as usize;
        if n > r.left() {
            r.ok = false;
            return;
        }
        *self = ChunkPool::<T>::new();
        for _ in 0..n {
            self.push(load_new::<T>(r));
        }
    }
}

extend<T: Copy + Persist> SplitVec<T> as Persist {
    fn save(self: &SplitVec<T>, w: &mut Writer) {
        let n = self.len();
        w.u64(n as u64);
        if n == 0 {
            return;
        }
        if T::plain() && self.base_len() == n {
            w.align();
            w.bytes(self.base_ptr() as *const u8, n * sizeof(T));
            return;
        }
        for i in 0..n {
            self.at(i).save(w);
        }
    }

    fn load(self: &mut SplitVec<T>, r: &mut Reader) {
        let mut v = Vector::<T>::new();
        v.load(r);
        *self = SplitVec::<T> { base: v, split: SV_UNFROZEN, ovf: ChunkPool::<T>::new(), blen: 0 };
    }
}

extend NodeList as PlainPersist {}
extend NodeExt as PlainPersist {}
extend Node as PlainPersist {}
extend DefId as PlainPersist {}
extend MonoUse as PlainPersist {}
extend GuardEnt as PlainPersist {}
extend FrameUse as PlainPersist {}
extend ProjOb as PlainPersist {}
extend MethodRef as PlainPersist {}
extend WideLit as PlainPersist {}
extend CoerceUse as PlainPersist {}
extend BoundCall as PlainPersist {}
extend SeqPatUse as PlainPersist {}
extend MatchViewUse as PlainPersist {}
extend DynUse as PlainPersist {}
extend DerefUse as PlainPersist {}
extend Attr as PlainPersist {}
extend AttrVal as PlainPersist {}
extend MetaAttr as PlainPersist {}
extend CustomAttr as PlainPersist {}
extend LifetimeDecl as PlainPersist {}
extend Contract as PlainPersist {}
extend WhereBound as PlainPersist {}
extend FeatureCall as PlainPersist {}
extend FeatureRow as PlainPersist {}
extend UnsafeLint as PlainPersist {}
extend Seed as PlainPersist {}
extend ClosureFact as PlainPersist {}
extend CapFact as PlainPersist {}
extend BcCut as PlainPersist {}
extend ConstStep as PlainPersist {}
extend Ty as PlainPersist {}
extend TyInstance as PlainPersist {}
extend ConstLin as PlainPersist {}
