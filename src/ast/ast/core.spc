// AST node kinds, payloads, attributes, and syntax fact records.
import ast::ast::types as *;
import ast::ast::arena as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as tt;
import target::table as tgt;
import utils::persist as *;

pub(package) type NodeId = u32;
pub(package) const NODE_NONE: NodeId = 0;
/// Bit 30 tag on `NodeId` and `NodeList.start` selecting the releasable body arena (`Ast.b`);
/// untagged ids index the module arena (`Ast.nodes`).
pub(package) const NODE_BODY: u32 = 0x40000000;
pub(package) const NODE_BODY_MASK: u32 = 0x3FFFFFFF;

/// Contiguous slice of child `NodeId`s stored in `Ast.children` (or `Ast.b.children` when bit 30
/// `NODE_BODY` is set on `start`).
pub(package) struct NodeList {
    pub(package) start: u32,
    pub(package) len: u32,
}
pub(package) type ModuleId = u16;

/// Typechecker summary of one closure or function literal (`node`), indexing its captured
/// variables at `cap_start..cap_start+ncaps` in `Ast.cap_facts`.
pub(package) struct ClosureFact {
    pub(package) node: NodeId,
    pub(package) is_closure: bool,
    pub(package) nparams: u32,
    pub(package) nrets: u32,
    pub(package) ncaps: u32,
    pub(package) cap_start: u32,
    pub(package) mut_caps: u64, // Bitmask of captures mutated inside the closure body
    pub(package) ref_caps: u64, // Bitmask of captures taken by reference rather than moved/copied
}

/// One captured variable recorded for a `ClosureFact`: source name span and resolved type.
pub(package) struct CapFact {
    pub(package) name: tok::Span,
    pub(package) ty: TypeId,
}

/// Reachability seed recorded by the typechecker when expression/decl `at` references `def`.
pub(package) struct Seed {
    pub(package) at: NodeId,
    pub(package) def: DefId,
}

/// Resolved field access on a generative struct instance (`node`), storing the concrete instance
/// type and positional field index for Core IR lowering.
@derive(Copy, Persist)
pub(package) struct GenFieldRef {
    pub(package) node: NodeId,
    pub(package) inst_ty: TypeId,
    pub(package) field_idx: u32,
}

/// Resolved method call on a generative struct instance, linking member access `node` and enclosing
/// `call_node` to the template method `(ext_mod, ext_node, tmpl_fn)` under `inst_ty`.
@derive(Copy, Persist)
pub(package) struct GenMethodRef {
    pub(package) node: NodeId,
    pub(package) call_node: NodeId,
    pub(package) inst_ty: TypeId,
    pub(package) ext_mod: ModuleId,
    pub(package) ext_node: NodeId,
    pub(package) tmpl_fn: NodeId,
}

/// Compile-time `@attribute` reflection query (`annotated_types`/`annotated_fns`) recorded at
/// `node` for lowering into static metadata arrays.
@derive(Copy, Persist)
pub(package) struct AnnQuery {
    pub(package) node: NodeId,
    pub(package) attr_ty: TypeId,
    pub(package) fn_ty: TypeId,
    pub(package) is_fns: bool, // True for `annotated_fns`, false for `annotated_types`
}

/// Typechecker record of an SoA column projection (`xs.col` -> `Slice`/`SliceMut`) at `node`.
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

/// Typechecker record of an SoA/AoSoA element indexing operation (`xs[i]`) lowered by `gen_struct`.
@derive(Copy, Persist)
pub(package) struct SoaElemUse {
    pub(package) node: NodeId,
    pub(package) kind: u8,
    pub(package) is_mut: bool,
    pub(package) elem_ty: TypeId,
    pub(package) w_ty: TypeId, // AoSoA tile width type (`TYPE_NONE` for flat SoA)
    pub(package) recv_ty: TypeId,
}

/// Typechecker record of a `for` loop iterating over an SoA/AoSoA container, desugared into
/// indexed column access by `gen_struct::desugar_soa_syntax`.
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

// Bootstrap constraint: `@derive(Copy)` restates `Copy` for the release compiler's bound checks.
@derive(Copy)
pub(package) struct DefId {
    pub(package) module: ModuleId,
    pub(package) node: NodeId,
}

extend DefId as Default {
    pub fn default() DefId {
        return DefId { module: 0, node: NODE_NONE };
    }
}

// Append new attributes only at the end: numeric positions are mirrored across parser/tables.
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
    ATTR_BENCH,
    ATTR_NO_CONST,
    ATTR_UNSAFE,
    ATTR_INTRINSIC,
    ATTR_TARGET_FEATURE,
    ATTR_SIMD_IMPL,
    ATTR_C_VALUE,
    ATTR_C_READS,
    ATTR_C_WRITES,
    ATTR_C_LANE_ACCESS,
    ATTR_TAIL_RECURSE,
    ATTR_TAIL_CALL,
    ATTR_THREAD_LOCAL,
    ATTR_LAYOUT,
    ATTR_WHEN,
    ATTR_ORDERED,
    ATTR_OWNED,
    ATTR_ASSOCIATIVE_MATH,
    ATTR_PROVE_EXHAUSTIVE,
    ATTR_TRUSTED,
    ATTR_CONSTANT_TIME,
    ATTR_COUNTER,
    ATTR_COUNTER_LOCK,
    ATTR_OPAQUE,
    ATTR_CALLER_LOCATION,
    ATTR_REFINES,
    ATTR_ATTRIBUTE,
}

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

pub(package) const UNSAFE_SAFE: u32 = 1;
pub(package) const UNSAFE_CONST: u32 = 2;
pub(package) const UNSAFE_NAKED: u32 = 4;
pub(package) const UNSAFE_LINK_SECTION: u32 = 8;

pub(package) const SUGAR_LAUNCH: u32 = 1;
pub(package) const SUGAR_SELECT: u32 = 2;
pub(package) const SUGAR_PARFOR: u32 = 4;

/// Failure reason recorded by HIR lowering when a written buffer in `parallel for` cannot be
/// proven disjoint across iterations.
pub(package) const PF_FAIL_CONST: u8 = 1;
pub(package) const PF_FAIL_OVERLAP: u8 = 2;
pub(package) const PF_FAIL_TILE: u8 = 3;
pub(package) const PF_FAIL_NONLINEAR: u8 = 4;
pub(package) const PF_FAIL_MIXED: u8 = 5;

/// Failed disjoint-write proof on one captured buffer inside a `parallel for` loop.
/// Consumed by the typechecker when the lowered loop fails its `Sync` bound check.
@derive(Persist)
pub(package) struct ParforDisjointFail {
    pub(package) kw_start: u32,
    pub(package) kw_end: u32,
    pub(package) site_start: u32,
    pub(package) site_end: u32,
    pub(package) name_start: u32,
    pub(package) name_end: u32,
    pub(package) reason: u8,
}

/// Call site targeting a `@caller_location` function; records the enclosing function and the
/// `CallerLocation` struct type so lowering injects or forwards the implicit location argument.
@derive(Persist)
pub(package) struct CallerLocCall {
    pub(package) call_id: NodeId,
    pub(package) enclosing_fn: NodeId,
    pub(package) caller_ty: TypeId,
}

/// Lifetime parameter list (`'a, 'b`) attached to `owner` (function, struct, enum, or `extend`).
pub(package) struct LifetimeDecl {
    pub(package) owner: NodeId,
    pub(package) list: NodeList,
}

/// Specification or verification clause (`CT_*`) attached to `owner` (function, loop, type, or
/// proof block). For `CT_CALC_STEP`, `kind` packs `(CT_CALC_STEP | op << 8 | hint << 16)`.
pub(package) struct Contract {
    pub(package) owner: NodeId,
    pub(package) binder: NodeId, // Result binder (`|r|` in `ensures`) or calc-step justification expr
    pub(package) expr: NodeId,
    pub(package) kind: u32,
    pub(package) at: u32, // Source byte offset of the clause keyword
}
pub(package) const CT_REQUIRES: u32 = 0;
pub(package) const CT_ENSURES: u32 = 1;
pub(package) const CT_DECREASES: u32 = 2;
pub(package) const CT_INVARIANT: u32 = 3;
pub(package) const CT_ASSERT: u32 = 4;
pub(package) const CT_GHOST: u32 = 5;
pub(package) const CT_PATTERN: u32 = 6;
pub(package) const CT_OLD: u32 = 7;
pub(package) const CT_OLD_RUN: u32 = 8;
pub(package) const CT_TYPE_INVARIANT: u32 = 9;
pub(package) const CT_PANICS: u32 = 10;
pub(package) const CT_STATIC: u32 = 11;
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

pub(package) const WHERE_NONE: u8 = 0;
pub(package) const WHERE_OWN: u8 = 1;
pub(package) const WHERE_IN: u8 = 2;
pub(package) const WHERE_OUT: u8 = 3;

/// Call from `caller` to a `@target_feature`-gated `callee`, deferred to package-level feature
/// gate checking (`in_unsafe` records whether the call site sits inside an `unsafe` block).
pub(package) struct FeatureCall {
    pub(package) span: tok::Span,
    pub(package) callee: DefId,
    pub(package) caller: NodeId,
    pub(package) marker: u32, // Feature-guard dominance marker from borrow/CFG analysis
    pub(package) in_unsafe: bool,
}

/// Single CPU feature requirement row reported when a `FeatureCall` lacks an active feature gate.
pub(package) struct FeatureRow {
    pub(package) span: tok::Span,
    pub(package) feature: u32,
    pub(package) callee: DefId,
}

/// Candidate redundant or nested `unsafe` block span emitted by typecheck for `lint --unsafe`.
pub(package) struct UnsafeLint {
    pub(package) start: u32,
    pub(package) fix_end: u32,
    pub(package) nested: bool,
}

/// Association between a function declaration and one `where` predicate attached to it.
pub(package) struct WhereBound {
    pub(package) func: NodeId,
    pub(package) pred: NodeId,
}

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
pub(package) const BC_LOCKDEP: i32 = 6;
pub(package) const BC_OVERFLOW_CHECKS: i32 = 7;

pub(package) const fn bc_is_bool(k: i32) bool {
    return k == BC_TEST || k >= BC_LOCKDEP;
}

pub(package) const fn when_var(k: i32) u32 {
    return if k == BC_TEST {
        0u32
    } else {
        (k - BC_LOCKDEP + 1) as u32
    };
}

const ENDIAN_VARIANTS: [str<'static>; 2] = ["Little", "Big"];

pub(package) const fn bc_index(s: str) i32 {
    let names: Slice<'static, str<'static>> = BC_NAMES;
    for i in 0..names.len() {
        if names[i] == s {
            return i as i32;
        }
    }
    return -1;
}

pub(package) const fn bc_type_name(s: str) bool {
    return s == "Platform" || s == "Arch" || s == "Endian";
}

pub(package) const fn bc_enum(k: i32) str<'static> {
    return pick(k == BC_PLATFORM, "Platform", pick(k == BC_ARCH, "Arch", pick(k == BC_ENDIAN, "Endian", "")));
}

pub(package) const fn bc_variants(k: i32) Slice<'static, str<'static>> {
    if k == BC_PLATFORM || k == BC_ARCH {
        return tgt::axis_variants(k == BC_ARCH);
    }
    return ENDIAN_VARIANTS;
}

pub(package) const fn bc_variant(k: i32, s: str) i32 {
    let vs = bc_variants(k);
    for i in 0..vs.len() {
        if vs[i] == s {
            return i as i32;
        }
    }
    return -1;
}

/// Build-condition (`@platform`/`@arch`/`@when` or `if PLATFORM`) diagnostic deferred until
/// dead-branch pruning completes.
@derive(Persist)
pub(package) struct BcErr {
    pub(package) span: tok::Span,
    pub(package) msg: String,
}

/// Pruned AST branch recorded during build-condition evaluation so LSP/lint suppress warnings
/// inside inactive target branches.
pub(package) struct BcCut {
    pub(package) node: NodeId,
    pub(package) span: tok::Span,
}

/// Attached compiler attribute (`@inline`, `@align`, `@test`, `@platform`, etc.) on `owner`.
/// When `expr == true`, `arg` holds the expression `NodeId` evaluated in `Ast.attr_vals`.
pub(package) struct Attr {
    pub(package) owner: NodeId,
    pub(package) kind: u8, // `AttrKind` tag
    pub(package) expr: bool, // True when `arg` is a `NodeId` expression rather than an immediate value
    pub(package) arg: u32, // Encoded bitmask/integer argument or expression `NodeId`
    pub(package) str_span: tok::Span, // Unquoted string argument span (empty if none)
}

pub(package) const TEST_SHOULD_PANIC: u32 = 1;
pub(package) const TEST_TIMEOUT_SHIFT: u32 = 1;

pub(package) const AA_U32: u32 = 1;
pub(package) const AA_USIZE: u32 = 2;
pub(package) const AA_FEATURES: u32 = 3;
pub(package) const AA_OP: u32 = 4;
pub(package) const AA_PARAM: u32 = 5;
pub(package) const AA_BYTES: u32 = 6;
pub(package) const AA_FUNC: u32 = 7;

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

pub(package) const fn attr_arity(args: u32) u32 {
    let mut n: u32 = 0;
    while args >> 4 * n != 0 {
        n += 1;
    }
    return n;
}

pub(package) const fn attr_in_params(kind: u8) bool {
    return (attr_expr_args(kind) & 15) == AA_PARAM;
}

pub(package) const C_ALIGN_MAX: u64 = 4096;

pub(package) const fn c_align_ok(v: u64) bool {
    return v != 0 && (v & v - 1) == 0 && v <= C_ALIGN_MAX;
}

pub(package) fn c_align_error(v: u64) String {
    return format("'@align' needs a power of two from 1 to {}, found {}", C_ALIGN_MAX, v);
}

/// Evaluated compile-time value for an expression-bearing `Attr` (indexed by `attr` position in
/// `Ast.attrs`; `w` holds multi-word feature masks or `(size, align)` pairs).
pub(package) struct AttrVal {
    pub(package) attr: u32,
    pub(package) ok: bool,
    pub(package) v: u64,
    pub(package) w: [u64; 2],
}

/// Single key-value entry from `@reflect(...)` attached to `owner` (`vkind`: 0=bool, 1=int, 2=str).
pub(package) struct MetaAttr {
    pub(package) owner: NodeId,
    pub(package) vkind: u8,
    pub(package) ival: i64,
    pub(package) key: tok::Span,
    pub(package) vspan: tok::Span,
}

/// User-defined `@Attr(...)` invocation attached to `owner`, preserving its struct-initializer
/// expression `expr` and resolved owner metadata for reflection queries.
pub(package) struct CustomAttr {
    pub(package) owner: NodeId,
    pub(package) expr: NodeId,
    pub(package) span: tok::Span,
    pub(package) path_span: tok::Span,
    pub(package) arg_span: tok::Span,
    pub(package) owner_kind: u8, // `ATTR_OK_*` target kind
    pub(package) owner_ty: TypeId,
}

/// Mutability qualifier on pointer, reference, slice, `dyn`, and unary address-of AST nodes.
pub(package) enum TypeQualifier {
    TYPE_QUAL_NONE,
    TYPE_QUAL_CONST,
    TYPE_QUAL_MUT,
}

/// Operation kind of a `select` statement arm (`recv`, `send`, `timeout`, or `default`).
pub(package) enum SelectArmKind {
    SELECT_RECV,
    SELECT_SEND,
    SELECT_TIMEOUT,
    SELECT_DEFAULT,
}

/// Discriminant tag for every `Node` in `Ast.nodes` / `Ast.b.nodes`; selects the active `NodeAs`
/// payload (or `NodeAs.ext` into `NodeExt` for kinds listed in `EXT_KINDS`).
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
    // Bootstrap constraint: append new node kinds only at the end to preserve prior numeric tags.
    NODE_LIFETIME,
    NODE_LAUNCH,
    NODE_SELECT,
    NODE_SELECT_ARM,
    NODE_INLINE_FOR,
    NODE_PARALLEL_FOR,
    NODE_INTERP,
    NODE_PATTERN_TYPE,
    NODE_FORALL,
    NODE_EXISTS,
    NODE_OLD,
    NODE_BOOL_TYPE,
    NODE_FIELD_FOR,
    NODE_FIELD_IF,
    NODE_FIELD_TYPE,
    NODE_FIELD_NAME,
    NODE_PATTERN_SLICE,
    NODE_PATTERN_REST,
    NODE_MATCHES,
}

pub(package) const VA_START: u8 = 0;
pub(package) const VA_ARG: u8 = 1;
pub(package) const VA_END: u8 = 2;

/// Root module payload holding the top-level declaration list (`NODE_PROGRAM`).
pub(package) struct ProgramData {
    pub(package) items: NodeList,
}
/// Identifier or pattern-binding name payload (`NODE_IDENTIFIER`, `NODE_PATTERN_NAME`).
pub(package) struct NameData {
    pub(package) text: tok::Span,
    pub(package) is_mutable: bool,
}
/// Literal token payload (`NODE_LITERAL`, `NODE_PATTERN_LITERAL`); `seg` marks an interpolation segment.
pub(package) struct LiteralData {
    pub(package) raw: tok::Span,
    pub(package) token_type: tt::TokenType,
    pub(package) seg: bool,
}
/// Extended payload for `NODE_FUNCTION` stored in `NodeExt.function`; `flags` packs `FN_*` bits.
pub(package) struct FunctionData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) params: NodeList,
    pub(package) returns: NodeList,
    pub(package) named_returns: NodeList,
    pub(package) where_clause: NodeList,
    pub(package) body: NodeId, // `NODE_NONE` for prototypes, `BODY_DEFERRED` before `parse_deferred`
    pub(package) flags: u8,
    pub(package) vis: u8,
}
pub(package) const VIS_PRIVATE: u8 = 0;
pub(package) const VIS_MODULE: u8 = 2;
pub(package) const VIS_PACKAGE: u8 = 3;
pub(package) const VIS_PUB: u8 = 4;
pub(package) const VIS_PUB_READ: u8 = 5;

pub(package) const fn vis_exported(vis: u8) bool {
    return vis >= VIS_MODULE;
}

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
pub(package) const FN_SPEC: u8 = 1;
pub(package) const FN_EXTERN: u8 = 2;
pub(package) const FN_VARIADIC: u8 = 4;
pub(package) const FN_CONST: u8 = 8;
pub(package) const FN_UNSAFE: u8 = 16;
pub(package) const FN_INTRINSIC: u8 = 32;
pub(package) const FN_FEATURES: u8 = 64;
pub(package) const FN_LEMMA: u8 = 128;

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

    pub(package) const fn is_ghost(self: &Self) bool {
        return (self.flags & (FN_SPEC | FN_LEMMA)) != 0;
    }

    pub(package) const fn set(self: &mut Self, bit: u8, on: bool) {
        if on {
            self.flags = self.flags | bit;
        } else {
            self.flags = self.flags & ~bit;
        }
    }
}
/// Function or closure parameter payload (`NODE_PARAMETER`).
pub(package) struct ParameterData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) is_mutable: bool,
}
/// Extended payload for `NODE_STRUCT` (including unions) and `NODE_ENUM` in `NodeExt.aggregate`.
/// `discr_int` encodes enum discriminant byte width in bits 0..6 and `ENUM_INT_SIGNED` in bit 7.
pub(package) struct AggregateData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) members: NodeList,
    pub(package) vis: u8,
    pub(package) is_union: bool,
    pub(package) is_tuple: bool,
    pub(package) is_extern: bool,
    pub(package) is_generative: bool, // True when body contains `for`/`if` field-generation clauses
    pub(package) discr_int: u8,
}
pub(package) const ENUM_INT_SIGNED: u8 = 0x80;

pub(package) const fn lit_int_value(src: str, sp: tok::Span, out: &mut u64) bool {
    let mut i = sp.start as usize;
    let mut e = sp.end as usize;
    if e > src.len() || e <= i {
        return false;
    }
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
/// Struct/union field declaration (`NODE_FIELD`); `value` holds the optional default initializer.
pub(package) struct FieldData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) value: NodeId,
    pub(package) vis: u8,
}
/// Enum variant declaration (`NODE_VARIANT`); `value` holds an explicit integer discriminant if any.
pub(package) struct VariantData {
    pub(package) name: NodeId,
    pub(package) payload: NodeList,
    pub(package) struct_payload: bool, // True for named `{ f: T }` payload, false for tuple payload
    pub(package) value: NodeId,
}
/// Extended payload for `NODE_INTERFACE` (`is_sealed`: 0=open, 1=sealed, 2=package-sealed).
pub(package) struct InterfaceData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) bounds: NodeList,
    pub(package) items: NodeList,
    pub(package) vis: u8,
    pub(package) is_sealed: u8,
}
/// Extended payload for `NODE_EXTEND`; `interface_type == NODE_NONE` for inherent extensions.
pub(package) struct ExtendData {
    pub(package) generics: NodeList,
    pub(package) interface_type: NodeId,
    pub(package) target_type: NodeId,
    pub(package) items: NodeList,
    pub(package) is_unsafe: bool,
    pub(package) is_generative: bool,
}
/// Type alias or extern opaque type (`ty == NODE_NONE`) declaration (`NODE_TYPE_ALIAS`).
pub(package) struct TypeAliasData {
    pub(package) name: NodeId,
    pub(package) generics: NodeList,
    pub(package) ty: NodeId,
    pub(package) vis: u8,
}
/// `const` or `static mut` item payload (`NODE_CONST`); covers module, local, extern, and C-macro items.
pub(package) struct ConstData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) value: NodeId,
    pub(package) vis: u8,
    pub(package) is_extern: bool,
    pub(package) is_static_mut: bool,
    pub(package) is_local: bool,
    pub(package) c_macro: bool, // True for valued extern const verified against C header macro
}
/// `extern "<abi>" ["<header>"] { ... }` block payload (`NODE_EXTERN_BLOCK`).
pub(package) struct ExternBlockData {
    pub(package) abi: NodeId,
    pub(package) header: NodeId,
    pub(package) items: NodeList,
}
/// Module `import` declaration payload (`NODE_IMPORT`).
pub(package) struct ImportData {
    pub(package) path: NodeList,
    pub(package) alias: NodeId,
    pub(package) glob: bool,
}
/// Extended payload for a type, const, or lifetime generic parameter (`NODE_GENERIC_PARAM`).
pub(package) struct GenericParamData {
    pub(package) name: NodeId,
    pub(package) bounds: NodeList,
    pub(package) default_type: NodeId,
    pub(package) is_const: bool,
    pub(package) const_type: NodeId,
    pub(package) is_lifetime: bool,
}
/// Single `T: Bound1 + Bound2` predicate inside a `where` clause (`NODE_WHERE_PREDICATE`).
pub(package) struct WherePredicateData {
    pub(package) ty: NodeId,
    pub(package) bounds: NodeList,
}
pub(package) const fn pick<T: Copy>(c: bool, a: T, b: T) T {
    if c {
        return a;
    }
    return b;
}

@always_inline
pub(package) const fn str_bytes<'a>(s: str<'a>) Slice<'a, u8> {
    return unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() };
}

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

/// Qualified type path (`a::b::T<Args>`); `head` splits the module/owner prefix from the tail.
pub(package) struct TypePathData {
    pub(package) parts: NodeList,
    pub(package) args: NodeList,
    pub(package) head: u32,
}
/// Pointer, reference, slice, or `dyn` type wrapper (`*const T`, `&'a mut T`, `[]T`, `dyn I`).
pub(package) struct IndirectTypeData {
    pub(package) ty: NodeId,
    pub(package) qualifier: TypeQualifier,
    pub(package) lifetime: NodeId,
}
/// Fixed-size array type payload `[element; length]` (`NODE_ARRAY_TYPE`).
pub(package) struct ArrayTypeData {
    pub(package) element: NodeId,
    pub(package) length: NodeId,
}
/// Function or closure type payload `fn(params) returns` (`NODE_FUNCTION_TYPE`).
pub(package) struct FunctionTypeData {
    pub(package) params: NodeList,
    pub(package) returns: NodeList,
    pub(package) is_move: bool,
}
/// Extended payload for inline assembly (`NODE_ASM`) stored in `NodeExt.asm_stmt`.
pub(package) struct AsmData {
    pub(package) template: NodeId,
    pub(package) outputs: NodeList,
    pub(package) inputs: NodeList,
    pub(package) clobbers: NodeList,
}
/// Brace-delimited statement/item list payload (`NODE_BLOCK`, `NODE_SELECT`, `NODE_INTERP`).
pub(package) struct BlockData {
    pub(package) statements: NodeList,
}
/// Local variable binding payload (`NODE_LET`); `name` may be an identifier or tuple pattern.
pub(package) struct LetData {
    pub(package) name: NodeId,
    pub(package) ty: NodeId,
    pub(package) value: NodeId,
    pub(package) is_mutable: bool,
}
pub(package) const DEFER_ALWAYS: u8 = 0;
pub(package) const DEFER_OK: u8 = 1;
pub(package) const DEFER_ERR: u8 = 2;

/// Single-operand payload shared by expression statements, `defer`, `launch`, `sizeof`, `alignof`,
/// `old`, and field-name wrappers (`mode` encodes `DEFER_*` for `NODE_DEFER`).
pub(package) struct SingleData {
    pub(package) value: NodeId,
    pub(package) semi: bool, // True when an expression statement ended with `;` (suppresses tail value)
    pub(package) mode: u8,
}
/// C variadic intrinsic payload (`va_start`, `va_arg`, `va_end`; `op` is `VA_*`).
pub(package) struct VaOpData {
    pub(package) op: u8,
    pub(package) ap: NodeId,
    pub(package) extra: NodeId, // Last named param (`VA_START`) or target type (`VA_ARG`)
}
/// `return` statement payload (`NODE_RETURN`); multi-value returns pack into a single tuple node.
pub(package) struct ReturnData {
    pub(package) values: NodeList,
}
/// Conditional expression/statement payload (`NODE_IF`, `NODE_FIELD_IF`).
pub(package) struct IfData {
    pub(package) condition: NodeId,
    pub(package) then_branch: NodeId,
    pub(package) else_branch: NodeId,
}
/// `while`, `do .. while`, and `loop` (`condition == NODE_NONE`) payload (`NODE_WHILE`).
pub(package) struct WhileData {
    pub(package) condition: NodeId,
    pub(package) body: NodeId,
    pub(package) is_do: bool,
    pub(package) label: tok::Span,
}
/// Extended payload for `for`, `inline for`, `parallel for`, quantifiers, and generative field loops.
pub(package) struct ForData {
    pub(package) binding: NodeId,
    pub(package) iterable: NodeId,
    pub(package) body: NodeId,
    pub(package) label: tok::Span,
    pub(package) consumes: bool, // True when loop iterates by value rather than reference
}
/// `break` and `continue` payload (`NODE_BREAK`, `NODE_CONTINUE`).
pub(package) struct FlowData {
    pub(package) value: NodeId,
    pub(package) label: tok::Span,
}
/// Unary prefix/postfix operator payload (`NODE_UNARY`), including `&`/`&mut` and `unsafe`.
pub(package) struct UnaryData {
    pub(package) op: tt::TokenType,
    pub(package) operand: NodeId,
    pub(package) qualifier: TypeQualifier,
}
/// Binary operator or assignment payload (`NODE_BINARY`, `NODE_ASSIGNMENT`, `NODE_STATIC_ASSERT`).
pub(package) struct BinaryData {
    pub(package) op: tt::TokenType,
    pub(package) left: NodeId,
    pub(package) right: NodeId,
}
/// Function or method call payload (`NODE_CALL`).
pub(package) struct CallData {
    pub(package) callee: NodeId,
    pub(package) args: NodeList,
}
/// Extended payload for closures (`NODE_CLOSURE`), including resolver-collected capture bitmasks.
pub(package) struct ClosureData {
    pub(package) params: NodeList,
    pub(package) returns: NodeList,
    pub(package) body: NodeId,
    pub(package) expr_body: bool,
    pub(package) ret_infer: bool,
    pub(package) captures: NodeList, // Filled by resolver with outer binding `NodeId`s
    pub(package) mut_caps: u32, // Bitmask of captures mutated in the closure body
    pub(package) ref_caps: u32, // Bitmask of captures borrowed rather than moved/copied
    pub(package) own_mut: u32, // Bitmask of owned captures requiring mutable env slot
}
/// Subscript expression payload `object[index]` (`NODE_INDEX`).
pub(package) struct IndexData {
    pub(package) object: NodeId,
    pub(package) index: NodeId,
}
/// Member access (`object.member`) or path segment (`object::member::<targs>`) payload (`NODE_MEMBER`).
pub(package) struct MemberData {
    pub(package) object: NodeId,
    pub(package) member: NodeId,
    pub(package) path: bool, // True for `::` path access, false for `.` field/method access
    pub(package) targs: NodeList,
}
/// Type cast payload `expression as ty` (`NODE_CAST`); `checked` marks refined pattern-type casts.
pub(package) struct CastData {
    pub(package) expression: NodeId,
    pub(package) ty: NodeId,
    pub(package) checked: bool,
}
/// Explicit generic specialization `expression::<types>` payload (`NODE_GENERIC_SPECIALIZATION`).
pub(package) struct SpecializationData {
    pub(package) expression: NodeId,
    pub(package) types: NodeList,
}
/// `switch` / pattern-match expression payload (`NODE_MATCH`).
pub(package) struct MatchData {
    pub(package) value: NodeId,
    pub(package) arms: NodeList,
}
/// Single arm of a `switch` (`NODE_MATCH_ARM`) or `matches(body, pattern if guard)` (`NODE_MATCHES`).
pub(package) struct MatchArmData {
    pub(package) pattern: NodeId,
    pub(package) guard: NodeId,
    pub(package) body: NodeId,
}
/// Single arm of a concurrency `select` statement (`NODE_SELECT_ARM`).
pub(package) struct SelectArmData {
    pub(package) binding: NodeId,
    pub(package) op: NodeId,
    pub(package) value: NodeId,
    pub(package) body: NodeId,
    pub(package) kind: SelectArmKind,
}
/// Array literal `[a, b]` / `[v; n]` (`repeat == true`) or tuple literal/type payload.
pub(package) struct ArrayLiteralData {
    pub(package) elements: NodeList,
    pub(package) repeat: bool,
}
/// Struct literal `ty { fields.., ..base }` payload (`NODE_STRUCT_INITIALIZER`).
pub(package) struct StructInitializerData {
    pub(package) ty: NodeId,
    pub(package) fields: NodeList,
    pub(package) base: NodeId, // Functional update base (`..base`), or `NODE_NONE`
}
/// Named field entry `name: value` inside a struct initializer (`NODE_FIELD_INITIALIZER`).
pub(package) struct FieldInitializerData {
    pub(package) name: NodeId,
    pub(package) value: NodeId,
}
/// Composite pattern payload (tuple, struct, field, or-pattern, slice, rest).
pub(package) struct PatternData {
    pub(package) name: NodeId,
    pub(package) children: NodeList,
    pub(package) qual: NodeId,
}
/// Inclusive or half-open range payload used by both `NODE_RANGE` and `NODE_PATTERN_RANGE`.
pub(package) struct PatternRangeData {
    pub(package) start: NodeId,
    pub(package) end: NodeId,
    pub(package) inclusive: bool,
}

/// Refined pattern type `base is pattern` payload (`NODE_PATTERN_TYPE`).
pub(package) struct PatternTypeData {
    pub(package) base: NodeId,
    pub(package) pattern: NodeId,
}

/// Inline 20-byte union payload embedded in every 32-byte `Node`; active arm is selected by `Node.kind`.
/// Larger declarations and loops spill to `NodeExt` via the `ext` arm (`EXT_KINDS`).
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

/// Out-of-line handle stored in `NodeAs.ext` for `EXT_KINDS` nodes; duplicates `name` inline so
/// name lookup avoids touching the `NodeExt` table.
@derive(Copy)
pub(package) struct ExtRef {
    pub(package) name: NodeId,
    pub(package) at: u32, // Index into `Ast.ext` (or `Ast.b.ext` when node has `NODE_BODY`)
}

/// Out-of-line payload union for oversized AST nodes (`EXT_KINDS`), keeping `Node` fixed at 32 bytes.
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

pub(package) const fn intrinsic_value_name(name: str) bool {
    return name == "dyn_cast" || name == "type_info" || name == "fields" || name == "fields_of" || name == "variants" || name == "payloads" || name == "zeroed" || name == "dangling";
}

pub(package) const fn tail_value(n: &Node, id: NodeId) NodeId {
    if n.kind == NodeKind::NODE_EXPRESSION_STATEMENT {
        return pick(n.as_single().semi, NODE_NONE, n.as_data.single.value);
    }
    if n.kind == NodeKind::NODE_BLOCK || n.kind == NodeKind::NODE_IF && n.as_data.if_stmt.else_branch != NODE_NONE {
        return id;
    }
    return NODE_NONE;
}

/// Redundant type-annotation simplification candidate (`SIMP_*`) recorded by typecheck for lint/LSP.
@derive(Copy, Persist)
pub(package) struct SimpCand {
    pub(package) kind: u8,
    pub(package) node: NodeId,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) old: u32, // Diagnostic count before speculative check to detect type-inference reliance
    pub(package) ok: bool,
}
pub(package) const SIMP_LET: u8 = 0;
pub(package) const SIMP_OBJECT: u8 = 1;
pub(package) const SIMP_CALLEE: u8 = 2;
pub(package) const SIMP_TARGS: u8 = 3;

@always_inline
pub(package) const fn ext_kind(k: NodeKind) bool {
    return EXT_KINDS[k as usize];
}

/// Fixed 32-byte AST node stored in `Ast.nodes` (module arena) or `Ast.b.nodes` (`NODE_BODY` arena).
/// Size is enforced by `static_assert(sizeof(Node) == 32)` to keep arena cache density predictable.
@derive(Copy)
pub(package) struct Node {
    pub(package) kind: NodeKind,
    pub(package) span: tok::Span,
    pub(package) as_data: NodeAs,
}

extend Node {
    pub(package) const fn is_ref_type(self: &Self) bool {
        return self.kind == NodeKind::NODE_REFERENCE_TYPE || self.kind == NodeKind::NODE_DYN_TYPE && self.as_indirect_type().qualifier != TypeQualifier::TYPE_QUAL_NONE;
    }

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
