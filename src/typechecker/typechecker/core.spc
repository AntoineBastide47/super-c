// Core `TypeChecker<'a>` state, shared constants/records/caches, span/literal/type helpers,
// AST/attribute accessors, diagnostic utilities, and place/last-use substrate.
import std::mem::cell;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import graph::items as gitems;
import module::loader as loader;
import ir::interp as iri;
import ir::layout as lay;
import target::table as tgt;
import typechecker::infer as inf;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

pub(package) const TYPE_ALIAS_MAX_DEPTH: u32 = 64;
pub(package) type Lits8 = Array<u8, 8>;
pub(package) const TC_MAX_CANDIDATES: usize = 32;
pub(module) const DYN_CONF_OK: u8 = 0;
pub(module) const DYN_CONF_NONE: u8 = 1;
pub(module) const DYN_CONF_REPORTED: u8 = 2;

pub(package) const BOUND_MAX_DEPTH: i32 = 8;
pub(package) const PROJ_OBS_MAX: usize = 1024;
pub(package) const PLACE_MAX_STEPS: i32 = 16;
pub(package) const MATCH_MAX_VARIANTS: u32 = 256;
pub(package) const BYVAL_MAX_DEPTH: i32 = 64;
pub(package) const BORROW_ESCAPE_MAX_DEPTH: u32 = 64;
pub(module) const FREE_BUSY_NONE: i64 = 0x7FFFFFFFFFFFFFFFi64;
pub(module) const FREE_WALK_MAX: usize = 64;

pub(package) const BORROW_SHARED: u8 = 0;
pub(package) const BORROW_MUT: u8 = 1;
pub(package) const REGION_STATIC: u32 = 0;
pub(package) const REGION_NONE: u32 = 0xFFFFFFFF;
pub(package) const PS_FIELD: u8 = 0;
pub(package) const PS_INDEX: u8 = 1;
pub(package) const PS_DEREF: u8 = 2;

pub(package) type Defs8 = Array<DefId, 8>;
pub(package) type Tys8 = Array<TypeId, 8>;
pub(package) type Cands = Array<DefId, 32>;
pub(package) type CandTys = Array<TypeId, 32>;
pub(package) type BoundArr8 = Array<BoundIface, 8>;
pub(module) const FORMAT_HELPERS: [str<'static>; 16] = [
    "new",
    "print",
    "eprint",
    "push_i64",
    "push_u64",
    "push_f64",
    "push_hex_i64",
    "push_hex",
    "push_byte",
    "push_str",
    "as_str",
    "push_bin",
    "push_f64_prec",
    "push_padded",
    "pad_at",
    "len",
];
const SYNTH_METHODS: [str<'static>; 11] = [
    "free",
    "eq",
    "cmp",
    "index",
    "index_mut",
    "index_range",
    "index_range_mut",
    "next",
    "from",
    "try_from",
    "view",
];
pub(package) type Steps16 = Array<PStep, 16>;
pub(package) type Keep256 = Array<bool, 256>;
pub(package) type Regions32 = Array<u32, 32>;
pub(package) type Nodes8 = Array<NodeId, 8>;
pub(package) type Spans8 = Array<tok::Span, 8>;

/// Live lexical borrow record tracked by borrowck (`kind`: shared vs mutable; `region` is the
/// lexical block depth where `binding` expires).
pub(package) struct Borrow {
    pub(package) root: NodeId,
    pub(package) place: NodeId,
    pub(package) origin: NodeId,
    pub(package) binding: NodeId,
    pub(package) region: u16,
    pub(package) kind: u8,
}

/// Single projection step along a borrow-checked place path (field, deref, or array/slice index).
pub(package) struct PStep {
    pub(package) kind: u8,
    pub(package) index_const: bool,
    pub(package) index_val: i64,
    pub(package) name: tok::Span,
}

/// Normalized interface bound `iface<args[0..n]>` collected from a generic parameter or `where` clause.
pub(package) struct BoundIface {
    pub(package) iface: DefId,
    pub(package) n: u8,
    pub(package) args: Tys8,
}

pub(module) const EMPTY_TYS: Tys8 = Tys8 {};

/// Active enclosing loop frame on `TypeChecker.loop_stack`, tracking labeled `break` value types.
pub(package) struct LoopEntry {
    pub(package) label: tok::Span,
    pub(package) node: NodeId,
    pub(package) break_ty: TypeId,
    pub(package) value_loop: bool,
    pub(package) saw_value: bool,
    pub(package) saw_bare: bool,
    pub(package) depth: u32,
}

/// Snapshot of moved locals, late-initialized locals, and active borrows across control-flow joins.
pub(package) struct FlowState {
    pub(package) moved: Vector<NodeId>,
    pub(package) late: Vector<NodeId>,
    pub(package) borrows: Vector<Borrow>,
}

// Chained node in `TypeChecker.ext_hits` indexing an `extend` block for a target declaration.
pub(module) struct ExtHit {
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
    pub(package) next: u32, // Next index in `ext_hits`, or `EXT_END`
}

pub(module) const EXT_END: u32 = 0xFFFFFFFFu32;

// Head/tail slice into `ext_hits` for one target type's visible `extend` blocks (`own` splits
// defining-module extends from imported extends).
pub(module) struct ExtList {
    pub(package) head: u32,
    pub(package) own: u32,
    pub(package) last: u32,
}

// Iteration cursor walking an `ExtList` chain during method and conformance lookup.
pub(module) struct ExtCursor {
    pub(package) at: u32,
    pub(package) blk: u32,
}

/// Memoization key for method and field lookup on target `(m, decl)` with query `kind` and `name`.
pub(package) struct MQKey<'a> {
    pub(package) m: ModuleId,
    pub(package) decl: NodeId,
    pub(package) kind: u8,
    pub(package) name: str<'a>,
}

extend MQKey as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(self.m as u64 << 32 | self.decl as u64)).push(le_u64(self.kind)).concat(
            self.name.hash_chunks(),
        );
    }

    lemma hash_equiv(a: &Self, b: &Self) {
        str::hash_equiv(&a.name, &b.name);
    }

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.m as u64 << 32 | self.decl as u64));
        h.write_u64(self.m as u64 << 32 | self.decl as u64);
        after_push(h0, Seq::<Seq<u8>>::empty().push(le_u64(self.m as u64 << 32 | self.decl as u64)), le_u64(self.kind));
        h.write_u64(self.kind);
        ghost let m = &*h;
        self.name.hash_into(h);
        after_all_concat(
            h0,
            m,
            Seq::<Seq<u8>>::empty().push(le_u64(self.m as u64 << 32 | self.decl as u64)).push(le_u64(self.kind)),
            self.name.hash_chunks(),
        );
    }
}

extend MQKey as Eq {
    pub fn eq(self: &Self, other: &Self) bool {
        return self.m == other.m && self.decl == other.decl && self.kind == other.kind && self.name == other.name;
    }
}

// Memoization key for interface-satisfaction queries (`ty : iface<args>` at recursion `depth`).
pub(module) struct SatKey {
    pub(package) ty: TypeId,
    pub(package) depth: i32,
    pub(package) kind: u32,
    pub(package) iface: DefId,
    pub(package) args: TypeId,
}

spec fn sat_word(k: &SatKey) u64 {
    let x = (k.ty as u64 << 32 | k.iface.node as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
    return (x ^ k.args as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (k.iface.module as u64 << 8 | k.kind as u64 << 4 | k.depth as u64);
}

extend SatKey as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(sat_word(self)));
    }

    lemma hash_equiv(a: &Self, b: &Self) {}

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        let x = (self.ty as u64 << 32 | self.iface.node as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        let w = (x ^ self.args as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (self.iface.module as u64 << 8 | self.kind as u64 << 4 | self.depth as u64);
        after_one(&*h, le_u64(w));
        h.write_u64(w);
    }
}

extend SatKey as Eq {
    pub fn eq(self: &Self, other: &Self) bool {
        return self.ty == other.ty && self.depth == other.depth && self.kind == other.kind && self.iface.module == other.iface.module && self.iface.node == other.iface.node && self.args == other.args;
    }
}

// Rollback frame pushed during speculative satisfaction checks so failed probes discard marks.
pub(module) struct SatFrame {
    pub(package) fx: usize,
    pub(package) mark_n: u32,
    pub(package) on: bool,
}

/// Cache key mapping `(interface, target_decl)` to the matching `extend T as I` conformance block.
pub(package) struct ConfKey {
    pub(package) iface: DefId,
    pub(package) tgt: DefId,
}

extend ConfKey as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(self.iface.module as u64 << 32 | self.iface.node as u64)).push(
            le_u64(self.tgt.module as u64 << 32 | self.tgt.node as u64),
        );
    }

    lemma hash_equiv(a: &Self, b: &Self) {}

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.iface.module as u64 << 32 | self.iface.node as u64));
        h.write_u64(self.iface.module as u64 << 32 | self.iface.node as u64);
        after_push(
            h0,
            Seq::<Seq<u8>>::empty().push(le_u64(self.iface.module as u64 << 32 | self.iface.node as u64)),
            le_u64(self.tgt.module as u64 << 32 | self.tgt.node as u64),
        );
        h.write_u64(self.tgt.module as u64 << 32 | self.tgt.node as u64);
    }
}

extend ConfKey as Eq {
    pub fn eq(self: &Self, other: &Self) bool {
        return self.iface.module == other.iface.module && self.iface.node == other.iface.node && self.tgt.module == other.tgt.module && self.tgt.node == other.tgt.node;
    }
}

pub(module) fn dup_conf_key(a: &Ast, id: NodeId) ConfKey {
    let none = ConfKey { iface: DefId { module: 0, node: NODE_NONE }, tgt: DefId { module: 0, node: NODE_NONE } };
    if a.at_const(id).kind != NodeKind::NODE_EXTEND {
        return none;
    }
    let itype = a.ext(id).extend_def.interface_type;
    if itype == NODE_NONE {
        return none;
    }
    if a.at_const(itype).kind == NodeKind::NODE_TYPE_PATH && a.at_const(itype).as_data.type_path.args.len != 0 {
        return none;
    }
    let k = ConfKey { iface: a.resolution_def(itype), tgt: a.resolution_def(a.ext(id).extend_def.target_type) };
    if k.tgt.node == NODE_NONE {
        return none;
    }
    return k;
}

pub(package) fn dup_conformance_index(p: &loader::Package) Map<ConfKey, u64> {
    let mut idx = Map::<ConfKey, u64>::new();
    for j in 0..p.modules.len() {
        let a = p.modules[j].ast.get_ref();
        let items = a.at_const(a.root).as_data.program.items;
        for k in 0..items.len {
            let id = a.list(items)[k as usize];
            let key = dup_conf_key(a, id);
            if key.iface.node != NODE_NONE {
                idx.entry(key).or_insert(j as u64 << 32 | id as u64);
            }
        }
    }
    return idx;
}

/// Side-effect log recording conformance/method witnesses touched during speculative checks so
/// rollback can undo marks on failed overload or obligation probes.
pub(package) struct TcMarkLog {
    pub(package) kinds: Vector<u8>,
    pub(package) a: Vector<u64>,
    pub(package) used: Set<u64>,
}

extend TcMarkLog {
    pub(package) fn new() TcMarkLog {
        return TcMarkLog { kinds: Vector::<u8>::new(), a: Vector::<u64>::new(), used: Set::<u64>::new() };
    }
}

// Constant integer leaf discovered during linear const-generic normalization (`tc_lin_i`).
pub(module) struct LinLeaf {
    pub(package) node: NodeId,
    pub(package) v: i128,
}

// Intermediate linear form recorded for a subexpression in `tc_lin_i` to diagnose non-linear ops.
pub(module) struct LinStep {
    pub(package) node: NodeId,
    pub(package) lin: ConstLin,
    pub(package) div: i128,
}

// Deferred `ConstStep` queued under `owner` until the owning item publishes its const-eval records.
pub(module) struct PendStep {
    pub(package) owner: loader::ItemId,
    pub(package) s: ConstStep,
}

/// Active compile-time binder for a generative struct/extend `for` loop (`fields_of`/`variants`).
pub(package) struct GenBinder {
    pub(package) module: ModuleId,
    pub(package) for_node: NodeId,
    pub(package) name: String,
    pub(package) ty: TypeId,
    pub(package) vis: u8,
    pub(package) owner_mod: ModuleId,
    pub(package) src_node: NodeId,
    pub(package) index: u32,
}

/// Single materialized field descriptor produced by `tc_gen_expand` for a generative struct instance.
pub(package) struct GenFieldInfo {
    pub(package) name: String,
    pub(package) ty: TypeId,
    pub(package) vis: u8,
    pub(package) tmpl_mod: ModuleId,
    pub(package) tmpl_vis: u8,
    pub(package) src_mod: ModuleId,
    pub(package) src_vis: u8,
    pub(package) tmpl_node: NodeId,
    pub(package) src_node: NodeId,
    pub(package) src_ty: TypeId,
    pub(package) for_node: NodeId,
    pub(package) index: u32,
}

/// Cached field list expanded for one concrete generative struct instance (`ok == false` on error).
pub(package) struct GenStructInfo {
    pub(package) ok: bool,
    pub(package) fields: Vector<GenFieldInfo>,
}

/// Materialized method signature expanded from a generative `extend` block for one receiver type.
pub(package) struct GenMethodInfo {
    pub(package) name: String,
    pub(package) ext_mod: ModuleId,
    pub(package) ext_node: NodeId,
    pub(package) tmpl_fn: NodeId,
    pub(package) vis: u8,
    pub(package) has_self: bool,
    pub(package) self_kind: u8,
    pub(package) param_tys: Vector<TypeId>,
    pub(package) ret_ty: TypeId,
}

/// Cached method table expanded from a generative `extend` block (`ok == false` on error).
pub(package) struct GenExtInfo {
    pub(package) ok: bool,
    pub(package) methods: Vector<GenMethodInfo>,
}

/// Compile-time value produced by `tc_gen_eval` for generative `if`/field-name expressions
/// (`kind`: 0=error, 1=bool, 2=int, 3=string).
pub(package) struct GenVal {
    pub(package) kind: u8,
    pub(package) b: bool,
    pub(package) i: i64,
    pub(package) s: String,
}

extend GenVal {
    pub(module) fn bv(v: bool) GenVal {
        return GenVal { kind: 1, b: v, i: 0, s: String::new() };
    }
    pub(module) fn iv(v: i64) GenVal {
        return GenVal { kind: 2, b: false, i: v, s: String::new() };
    }
    pub(module) const fn sv(v: String) GenVal {
        return GenVal { kind: 3, b: false, i: 0, s: v };
    }
}

/// Per-module type checker and shared state substrate extended by `src/borrowck`.
/// Hot checking state, memo maps, and prelude hits sit at the start; cold state and large inline
/// borrowck stacks (`moved`, `late`, `borrows`, `loop_stack`) sit at the end.
pub(package) struct TypeChecker<'a> {
    pub(package) ast: *mut Ast, /// live module `Ast` mutated in place inside `Package.modules`
    pub(package) package: *mut loader::Package,
    pub(package) source: str<'a>,
    pub(package) current_self: NodeId,
    pub(package) current_extend: NodeId,
    pub(package) cur_item: loader::ItemId, /// item under check (`ITEM_NONE` outside `check_one`)
    pub(package) cur_top: NodeId, /// top-level node of `cur_item` (`NODE_NONE` outside `check_one`)
    pub(package) cur_lo: NodeId, /// exclusive start of `cur_item`'s module-arena range (`ItemSched.top_lo`)
    pub(package) scope_depth: u32,
    pub(package) loop_depth: u32,
    pub(module) tc_lay_cache: Map<TypeId, lay::Layout>,
    pub(module) ghost: u32,
    pub(module) stmt_call: NodeId,
    pub(module) stmt_unsafe_blk: NodeId,
    pub(module) unsafe_blk_id: NodeId,
    pub(module) unsafe_blk_total: u32,
    pub(module) unsafe_blk_used: u32,
    pub(module) ghost_blk: u32,
    pub(module) run_clause: u32,
    pub(module) old_ok: u32,
    pub(module) in_old: u32,
    pub(module) old_sp: tok::Span,
    pub(package) alias_depth: u32,
    pub(module) err_exprs: u32,
    pub(package) has_reg: bool,
    pub(package) opq_target: bool,
    pub(module) const_value: bool,
    pub(package) lint: bool,
    pub(module) in_extern: bool,
    pub(module) ev_err: bool,
    pub(package) fmt_marked: bool,
    pub(module) const_init: u64,
    pub(package) icx: inf::InferenceContext,
    pub(package) method_memo: Map<MQKey<'a>, u64>,
    pub(package) member_memo: Map<MQKey<'a>, NodeId>,
    pub(package) method_all_memo: Map<MQKey<'a>, u64>,
    pub(package) method_all_pool: Vector<DefId>,
    pub(package) fdecl_memo: Map<u64, u64>, /// `(m << 32 | decl) -> ((reader_item + 1) << 32 | TypeId)`; caches error-free private lowerings
    pub(package) lower_memo: Map<u64, TypeId>, /// foreign generic type-path cache; inserts only when lowering raised no error
    pub(package) peel_memo: Map<u64, u64>,
    pub(module) ext_heads: Map<u64, u32>,
    pub(module) ext_hits: Vector<ExtHit>,
    pub(module) ext_lists: Vector<ExtList>,
    pub(module) ext_blankets: Vector<ExtHit>,
    pub(module) ext_indexed: Vector<u8>,
    pub(package) ext_id_memo: Map<u64, bool>,
    pub(module) sat_memo: Map<SatKey, u64>,
    pub(module) sat_nest: u32,
    pub(package) mark_recv: cell::Cell<TypeId>, /// receiver type paired with the last decl-keyed method lookup
    pub(module) mark_n: cell::Cell<u32>,
    pub(module) subst_memo: Map<TypeId, TypeId>,
    pub(package) carries_memo: Map<u64, u8>,
    pub(package) type_free_memo: Vector<u64>,
    pub(package) carries_borrow_memo: Vector<u64>,
    pub(package) free_ext_memo: Map<u64, u64>,
    pub(package) free_derive_memo: Map<u64, u64>,
    pub(package) variance_of: Map<u64, u64>, /// `(m << 32 | decl) ->` 2-bit per-slot variance (lifetimes then type params)
    pub(package) variance_wip: Map<u64, bool>,
    pub(package) dflt_conf: Map<NodeId, TypeId>,
    pub(package) ph_str: loader::LookupHit,
    pub(package) ph_string: loader::LookupHit,
    pub(package) ph_unsafecell: loader::LookupHit,
    pub(package) ph_hash: loader::LookupHit,
    pub(package) ph_bhash: loader::LookupHit,
    pub(package) ph_ord: loader::LookupHit,
    pub(package) ph_send: loader::LookupHit,
    pub(package) ph_sync: loader::LookupHit,
    pub(package) ph_copy: loader::LookupHit,
    pub(package) ph_free: loader::LookupHit,
    pub(package) ph_fnptr: loader::LookupHit,
    pub(package) ph_zeroable: loader::LookupHit,
    pub(package) ph_allocator: loader::LookupHit,
    pub(package) ph_slice: loader::LookupHit,
    pub(package) ph_slicemut: loader::LookupHit,
    pub(package) ph_range: loader::LookupHit,
    pub(package) ph_box: loader::LookupHit,
    pub(package) ph_global: loader::LookupHit,
    pub(package) ph_option: loader::LookupHit,
    pub(package) ph_result: loader::LookupHit,
    pub(package) ph_annotated_item: loader::LookupHit,
    pub(package) ph_annotated_fn: loader::LookupHit,
    pub(package) ph_uint: loader::LookupHit,
    pub(package) ph_int: loader::LookupHit,
    pub(package) ph_tuple: [loader::LookupHit; TUPLE_MAX + 1],
    pub(package) fields_depth: u32,
    pub(module) guard_top: u32,
    pub(module) clos_ret: TypeId,
    pub(module) clos_ret_on: bool,
    pub(package) binding_depth: Map<u32, u32>,
    pub(package) proj_cbase: Map<u32, u32>,
    pub(package) in_loop_recheck: bool,
    pub(package) region_next: u32,
    pub(package) lt_call: LtCall,
    pub(package) lt_env: Vector<LtFrame>,
    pub(package) lt_conv: NodeId,
    pub(module) frame_gk: Vector<NodeId>,
    pub(module) frame_gf: Vector<LtFrame>,
    pub(package) lt_pend: Vector<LtPend>,
    pub(package) lt_pool: Vector<u64>,
    pub(package) lt_tnames: Vector<u64>,
    pub(package) lt_region: Map<u32, u32>,
    pub(package) outlives: Vector<u64>,
    pub(package) err_wm: usize,
    pub(package) tc_twophase_wm: u32, /// two-phase `&mut self` borrow watermark, or `0xFFFFFFFF` outside receiver check
    pub(package) reported: Set<u64>,
    pub(package) bind_miss: String,
    pub(module) ct_n: u32,
    pub(module) ct_dead: u32,
    pub(module) want_memo: Vector<u8>,
    pub(module) ct_item: NodeId,
    pub(module) ct_cd: u32,
    pub(module) ct_ctx: str<'static>,
    pub(module) lin_ovf: bool,
    pub(module) lin_err: bool,
    pub(module) lin_ty: BuiltinType,
    pub(module) lin_mis_bt: BuiltinType,
    pub(module) lin_mis: NodeId,
    pub(module) vm_want: TypeId,
    pub(module) lin_lits: Vector<LinLeaf>,
    pub(module) lin_shift: i64,
    pub(module) lin_steps: Vector<LinStep>,
    pub(module) st_pend: Vector<PendStep>,
    pub(module) st_capture: u32,
    pub(module) st_nocache: u32,
    pub(module) st_cap: Vector<ConstStep>,
    pub(module) alias_steps: Map<u64, u64>,
    pub(module) alias_pool: Vector<ConstStep>,
    pub(package) mark_log: *mut TcMarkLog, /// non-null routes package-global method marks into a per-worker log for deterministic replay
    pub(package) reach: gitems::Reach,
    pub(package) orphan_errs: Vector<diag::Errors>,
    pub(package) bc_unsafe_spans: Vector<u64>, /// per-function `unsafe` span ranges (`start << 32 | end`) read by Core IR move rules
    pub(package) bc_e0507_used: Vector<u64>, /// `(module << 32 | unsafe_start)` markers that exempted a borrowck E0507 move
    pub(package) derive_busy: Vector<u64>,
    pub(package) bin_spine: Vector<NodeId>,
    pub(package) derive_low: i64, /// lowest `derive_busy` index assumed false in a cycle (`FREE_BUSY_NONE`: none; `-1`: never memoize)
    pub(package) mut_used: Vector<NodeId>,
    pub(package) errors: diag::Errors,
    pub(package) post_paths: Vector<NodeId>,
    pub(package) dfr_let: NodeId, /// unannotated `let` under check whose open generic args become deferred holes
    pub(package) dfr_wild: NodeId,
    pub(package) dfr_again: bool, /// true during the second pass replaying a body with solved deferred-hole types
    pub(package) dfr_here: bool,
    pub(package) dfr_holes: Vector<DfrHole>,
    pub(package) dfr_ann: Map<u32, TypeId>,
    pub(package) dfr_cparams: Map<u32, TypeId>,
    pub(package) dfr_errs: Vector<DfrErr>,
    pub(module) dup_heads: Map<ConfKey, u32>,
    pub(module) dup_next: Vector<u32>,
    pub(module) dup_built: bool,
    pub(package) last_use: Vector<NodeId>,
    pub(package) last_use_built: bool,
    pub(package) last_use_shared: bool, /// read immutable `Ast.last_use` instead of local `last_use` (borrowck pass)
    pub(package) moved_bits: Vector<u64>,
    pub(module) has_gen_syntax: bool,
    pub(package) gen_cache: Map<TypeId, u32>,
    pub(package) gen_infos: Vector<GenStructInfo>,
    pub(package) gen_ext_cache: Map<TypeId, u32>,
    pub(package) gen_ext_infos: Vector<GenExtInfo>,
    pub(module) gen_method_hit_info: i32,
    pub(module) gen_method_hit_idx: i32,
    pub(module) gen_method_hit_node: NodeId,
    pub(module) gen_busy: Vector<TypeId>,
    pub(module) gen_cycle: bool,
    pub(package) gen_binders: Vector<GenBinder>,
    pub(package) gen_origin_mod: ModuleId, /// `0xFFFF` normally; template declaring module while checking synthesized generative methods
    pub(module) in_gen_extend: bool,
    pub(package) nmoved: u32,
    pub(package) nlate: u32,
    pub(package) nborrows: u32,
    pub(package) nloops: u32,
    pub(package) loop_floor: u32,
    pub(package) moved: [NodeId; 1024],
    pub(package) late: [NodeId; 256], /// split-initialized immutable `let` bindings assigned on some path so far
    pub(package) borrows: [Borrow; 256],
    pub(package) loop_stack: [LoopEntry; 32],
}

pub(module) fn ph_lookup(pkg: &loader::Package, name: str) loader::LookupHit {
    return pkg.prelude_lookup(name, true);
}

fn ph_tuples(pkg: &loader::Package) [loader::LookupHit; TUPLE_MAX + 1] {
    let mut hs = [loader::LookupHit { node: NODE_NONE, mid: 0 }; TUPLE_MAX + 1];
    for n in 2..TUPLE_MAX + 1 {
        let name = format("Tuple{}", n);
        hs[n as usize] = ph_lookup(pkg, &name);
    }
    return hs;
}

/// `fmt -s`: re-test checked bodies with candidate annotations stripped (`Ast.simp_cands`).
pub(package) static mut SIMPLIFY: bool = false;
/// `fmt -s`: record functions whose edited body fails re-checking (`Ast.simp_errs`).
pub(package) static mut SIMP_CONFIRM: bool = false;

pub(module) const fn is_ph(tr: DefId, h: loader::LookupHit) bool {
    return tr.node != NODE_NONE && tr.node == h.node && tr.module == h.mid;
}

/// Deferred lifetime-compatibility check recorded when a function value or call binds a signature.
pub(package) struct LtCall {
    pub(package) span: tok::Span,
    pub(package) m: ModuleId,
    pub(package) item: NodeId,
    pub(package) ptn: NodeId,
    pub(package) sig: TypeId,
    pub(package) slot: TypeId,
    pub(package) off: u32,
}

/// Lexically nested lifetime scope frame used to resolve outer vs local lifetime parameters.
pub(package) struct LtFrame {
    pub(package) expr: NodeId,
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
    pub(package) owner: NodeId,
    pub(package) inst: NodeId,
    pub(package) parent: i32,
}

/// Deferred inference hole (`_` in local annotation or turbofish) awaiting late-bound resolution.
pub(package) struct DfrHole {
    pub(package) ty: TypeId,
    pub(package) gen: NodeId,
    pub(package) owner: NodeId,
    pub(package) name: DefId,
    pub(package) bind: TypeId,
    pub(package) lit: u8,
    pub(package) at: tok::Span,
}

/// Diagnostic queued during deferred-hole solving; flushed only if the hole remains unresolved.
pub(package) struct DfrErr {
    pub(package) code: u16,
    pub(package) at: tok::Span,
    pub(package) msg: String,
    pub(package) first: tok::Span,
}

/// Declaration whose lifetime signature check is queued until enclosing type signatures settle.
pub(package) struct LtPend {
    pub(package) decl: NodeId,
    pub(package) owner: NodeId,
    pub(package) m: ModuleId,
}

pub(package) const fn span_is(src: str, s: tok::Span, lit: str) bool {
    let n = lit.len();
    if (s.end - s.start) as usize != n {
        return false;
    }
    return src.slice(s.start as usize, s.end as usize) == lit;
}

pub(package) const fn spans_eq2(sa: str, a: tok::Span, sb: str, b: tok::Span) bool {
    let la = a.end - a.start;
    if la != b.end - b.start {
        return false;
    }
    return sa.slice(a.start as usize, a.end as usize) == sb.slice(b.start as usize, b.end as usize);
}

pub(module) const fn ptr_qual(q: TypeQualifier) TypeQualifier {
    if q == TypeQualifier::TYPE_QUAL_NONE {
        return TYPE_QUAL_CONST;
    }
    return q;
}

pub(module) const fn bt_is_int(b: BuiltinType) bool {
    return b as u8 >= BuiltinType::BT_I8 as u8 && b as u8 <= BuiltinType::BT_USIZE as u8 || b == BuiltinType::BT_INT || b == BuiltinType::BT_NAT;
}
pub(module) const fn bt_is_uint(b: BuiltinType) bool {
    return b as u8 >= BuiltinType::BT_U8 as u8 && b as u8 <= BuiltinType::BT_USIZE as u8 || b == BuiltinType::BT_NAT;
}
pub(module) const fn tc_mt_content(src: str, s: tok::Span) tok::Span {
    let mut i = s.start + 1;
    while src[i as usize] != b'"' {
        i = i + 1;
    }
    return tok::Span { start: i + 2, end: s.end - 2 };
}
pub(module) const fn bt_is_float(b: BuiltinType) bool {
    return b == BuiltinType::BT_F32 || b == BuiltinType::BT_F64;
}
pub(package) const fn bt_is_complex(b: BuiltinType) bool {
    return b == BuiltinType::BT_C32 || b == BuiltinType::BT_C64;
}

pub(module) const fn bt_int_max(b: BuiltinType, ptr32: bool) u64 {
    if ptr32 {
        if b == BuiltinType::BT_USIZE {
            return 4294967295u64;
        }
        if b == BuiltinType::BT_ISIZE {
            return 2147483647u64;
        }
    }
    if b == BuiltinType::BT_I8 {
        return 127u64;
    }
    if b == BuiltinType::BT_I16 {
        return 32767u64;
    }
    if b == BuiltinType::BT_I32 {
        return 2147483647u64;
    }
    if b == BuiltinType::BT_I64 || b == BuiltinType::BT_ISIZE {
        return 9223372036854775807u64;
    }
    if b == BuiltinType::BT_U8 {
        return 255u64;
    }
    if b == BuiltinType::BT_U16 {
        return 65535u64;
    }
    if b == BuiltinType::BT_U32 {
        return 4294967295u64;
    }
    return 0u64;
}

pub(module) const fn tc_lit_in_range(b: BuiltinType, mag: u64, neg: bool, ptr32: bool) bool {
    let mx = bt_int_max(b, ptr32);
    if neg {
        let sgn = b == BuiltinType::BT_I8 || b == BuiltinType::BT_I16 || b == BuiltinType::BT_I32 || b == BuiltinType::BT_I64 || b == BuiltinType::BT_ISIZE || b == BuiltinType::BT_INT;
        return sgn && (mx == 0 || mag <= mx + 1);
    }
    return mx == 0 || mag <= mx;
}

pub(module) const fn bt_widens(from: BuiltinType, to: BuiltinType) bool {
    if from == BuiltinType::BT_F32 && to == BuiltinType::BT_F64 || from == BuiltinType::BT_NAT && to == BuiltinType::BT_INT {
        return true;
    }
    let fs = from as u8 >= BuiltinType::BT_I8 as u8 && from as u8 <= BuiltinType::BT_I64 as u8;
    let fu = from as u8 >= BuiltinType::BT_U8 as u8 && from as u8 <= BuiltinType::BT_U64 as u8;
    let ts = to as u8 >= BuiltinType::BT_I8 as u8 && to as u8 <= BuiltinType::BT_I64 as u8;
    let tu = to as u8 >= BuiltinType::BT_U8 as u8 && to as u8 <= BuiltinType::BT_U64 as u8;
    if !(fs || fu) || !(ts || tu) {
        return false;
    }
    let mut fw = from as i32 - BuiltinType::BT_U8 as i32;
    if fs {
        fw = from as i32 - BuiltinType::BT_I8 as i32;
    }
    let mut tw = to as i32 - BuiltinType::BT_U8 as i32;
    if ts {
        tw = to as i32 - BuiltinType::BT_I8 as i32;
    }
    if fu {
        return tw > fw;
    }
    return ts && tw > fw;
}

pub(module) const fn it_conv_join(a: *mut Ast, from: TypeId, to: TypeId) bool {
    if from == to {
        return true;
    }
    if from == TYPE_NONE || to == TYPE_NONE {
        return false;
    }
    let ar = unsafe &*a;
    let f = *ar.type_at(from);
    let t = *ar.type_at(to);
    if f.kind == TypeKind::TYPE_NEVER {
        return true;
    }
    if f.kind == TypeKind::TYPE_BUILTIN && t.kind == TypeKind::TYPE_BUILTIN {
        return bt_widens(f.builtin(), t.builtin());
    }
    if f.kind == TypeKind::TYPE_REFERENCE && t.kind == TypeKind::TYPE_REFERENCE {
        let fm = f.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
        let ts = t.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
        return fm && ts && f.as_data.elem == t.as_data.elem;
    }
    return false;
}

pub(module) const fn lit_base_prefix(s: str) (u64, usize) {
    if s.len() >= 2 && s[0] == b'0' {
        let c1 = s[1] | 0x20u8;
        if c1 == b'x' {
            return (16u64, 2);
        }
        if c1 == b'b' {
            return (2u64, 2);
        }
        if c1 == b'o' {
            return (8u64, 2);
        }
    }
    return (10u64, 0);
}

pub(module) const fn hex_digit(c: u8) u32 {
    if c <= b'9' {
        return c - b'0';
    }
    return (c | 0x20u8) - b'a' + 10u8;
}

pub(module) const fn lit_digits(s: str, base: u64, max: u64, out: &mut u64) bool {
    let mut acc: u64 = 0;
    for i in 0..s.len() {
        let ch = s[i];
        if ch == b'_' {
            continue;
        }
        let d = hex_digit(ch) as u64;
        if d >= base || acc > (max - d) / base {
            return false;
        }
        acc = acc * base + d;
    }
    *out = acc;
    return true;
}

pub(module) const fn lit_arith_op(op: TokenType) u8 {
    if op == TokenType::Plus || op == TokenType::Minus || op == TokenType::Star || op == TokenType::Slash || op == TokenType::Percent {
        return 1;
    }
    if op == TokenType::Ampersand || op == TokenType::Pipe || op == TokenType::Caret || op == TokenType::LeftShift || op == TokenType::RightShift {
        return 2;
    }
    return 0;
}

pub(module) const fn lit_width_suffix(src: str, lr: tok::Span) bool {
    let mut k = lr.end;
    while k > lr.start && src[(k - 1) as usize] >= b'0' && src[(k - 1) as usize] <= b'9' {
        k = k - 1;
    }
    return k > lr.start + 1 && k < lr.end && (src[(k - 1) as usize] == b'i' || src[(k - 1) as usize] == b'u');
}

const F32_LIMIT: f64 = 3.4028235677973366e38;

pub(module) const fn past_f32(v: f64) bool {
    return v.abs() >= F32_LIMIT || v != 0.0 && v.abs() <= 0x1p-150;
}

pub(module) const fn lit_int_op(op: TokenType, a: i64, b: i64, bt: BuiltinType, out: &mut i64) u8 {
    let x = a as u64;
    let y = b as u64;
    if (op == TokenType::Slash || op == TokenType::Percent) && b == 0 || (op == TokenType::LeftShift || op == TokenType::RightShift) && y >= 64 {
        return 2;
    }
    if bt == BuiltinType::BT_U64 {
        let mut r: u64 = 0;
        if op == TokenType::Plus {
            r = x.wrapping_add(y);
            if r < x {
                return 1;
            }
        } else if op == TokenType::Minus {
            if y > x {
                return 1;
            }
            r = x - y;
        } else if op == TokenType::Star {
            let (p, o) = x.overflowing_mul(y);
            if o {
                return 1;
            }
            r = p;
        } else if op == TokenType::Slash {
            r = x / y;
        } else if op == TokenType::Percent {
            r = x % y;
        } else if op == TokenType::Ampersand {
            r = x & y;
        } else if op == TokenType::Pipe {
            r = x | y;
        } else if op == TokenType::Caret {
            r = x ^ y;
        } else if op == TokenType::LeftShift {
            r = x << y;
        } else {
            r = x >> y;
        }
        *out = r as i64;
        return 0;
    }
    let bits: u64 = if bt == BuiltinType::BT_I32 {
        32
    } else {
        64
    };
    let mn = (1u64 << bits - 1).wrapping_neg() as i64;
    let mx = ((1u64 << bits - 1) - 1) as i64;
    let mut r: i64 = 0;
    if op == TokenType::Plus {
        r = x.wrapping_add(y) as i64;
        if ((a ^ r) & (b ^ r)) < 0 {
            return 1;
        }
    } else if op == TokenType::Minus {
        r = x.wrapping_sub(y) as i64;
        if ((a ^ b) & (a ^ r)) < 0 {
            return 1;
        }
    } else if op == TokenType::Star {
        let (p, o) = a.overflowing_mul(b);
        if o {
            return 1;
        }
        r = p;
    } else if op == TokenType::Slash || op == TokenType::Percent {
        if a == mn && b == -1 {
            return 1;
        }
        r = if op == TokenType::Slash {
            a / b
        } else {
            a % b
        };
    } else if op == TokenType::Ampersand {
        r = a & b;
    } else if op == TokenType::Pipe {
        r = a | b;
    } else if op == TokenType::Caret {
        r = a ^ b;
    } else if y >= bits {
        return 1;
    } else if op == TokenType::LeftShift {
        r = (x << y) as i64;
        if bits == 32 {
            r = (r as u64 << 32) as i64 >> 32;
        }
    } else {
        r = a >> b;
    }
    if r < mn || r > mx {
        return 1;
    }
    *out = r;
    return 0;
}

extend<'a> TypeChecker<'a> {
    /// Construct a checker for one module `ast` within `package`.
    /// Ownership: borrows `ast` (pinned in `Package.modules`) and `package` for the checker's lifetime.
    pub(package) fn new(ast: *mut Ast, source: str, package: *mut loader::Package) TypeChecker {
        assert(package != null, "a type checker reads through its package");
        // Safety: caller guarantees `package` and `ast` are non-null and outlive `TypeChecker`.
        let pkg = unsafe &*package;
        let a = unsafe &*ast;
        let mut t = TypeChecker {
            ast: ast,
            source: source,
            current_self: NODE_NONE,
            current_extend: NODE_NONE,
            icx: inf::InferenceContext::new(),
            package: package,
            stmt_call: NODE_NONE,
            stmt_unsafe_blk: NODE_NONE,
            unsafe_blk_id: NODE_NONE,
            unsafe_blk_total: 0,
            unsafe_blk_used: 0,
            old_sp: tok::Span { start: 0, end: 0 },
            clos_ret: TYPE_NONE,
            region_next: 1,
            lt_call: LtCall {
                span: tok::Span { start: 0, end: 0 },
                m: 0,
                item: NODE_NONE,
                ptn: NODE_NONE,
                sig: TYPE_NONE,
                slot: TYPE_NONE,
                off: 0,
            },
            lt_conv: NODE_NONE,
            tc_twophase_wm: 0xFFFFFFFF,
            ct_item: NODE_NONE,
            vm_want: TYPE_NONE,
            lin_ty: BT_COUNT,
            lin_mis: NODE_NONE,
            lin_mis_bt: BT_COUNT,
            cur_item: loader::ITEM_NONE,
            cur_top: NODE_NONE,
            reach: gitems::Reach::new(),
            derive_low: FREE_BUSY_NONE,
            errors: diag::Errors::new(),
            mark_recv: cell::Cell::<TypeId>::new(TYPE_NONE),
            dfr_let: NODE_NONE,
            dfr_wild: NODE_NONE,
            mark_n: cell::Cell::<u32>::new(0),
            ph_str: ph_lookup(pkg, "str"),
            ph_string: ph_lookup(pkg, "String"),
            ph_unsafecell: ph_lookup(pkg, "UnsafeCell"),
            ph_hash: ph_lookup(pkg, "Hash"),
            ph_bhash: ph_lookup(pkg, "BuildHasher"),
            ph_ord: ph_lookup(pkg, "Ord"),
            ph_send: ph_lookup(pkg, "Send"),
            ph_sync: ph_lookup(pkg, "Sync"),
            ph_copy: ph_lookup(pkg, "Copy"),
            ph_free: ph_lookup(pkg, "Free"),
            ph_fnptr: ph_lookup(pkg, "FnPtr"),
            ph_zeroable: ph_lookup(pkg, "Zeroable"),
            ph_allocator: ph_lookup(pkg, "Allocator"),
            ph_slice: ph_lookup(pkg, "Slice"),
            ph_slicemut: ph_lookup(pkg, "SliceMut"),
            ph_range: ph_lookup(pkg, "Range"),
            ph_box: ph_lookup(pkg, "Box"),
            ph_global: ph_lookup(pkg, "Global"),
            ph_tuple: ph_tuples(pkg),
            ph_option: ph_lookup(pkg, "Option"),
            ph_result: ph_lookup(pkg, "Result"),
            ph_annotated_item: ph_lookup(pkg, "AnnotatedItem"),
            ph_annotated_fn: ph_lookup(pkg, "AnnotatedFn"),
            ph_uint: ph_lookup(pkg, "UInt"),
            ph_int: ph_lookup(pkg, "Int"),
            has_gen_syntax: pkg.has_gen_syntax,
            gen_origin_mod: 0xFFFF,
            gen_method_hit_info: -1,
            gen_method_hit_idx: -1,
            gen_method_hit_node: NODE_NONE,
        };
        t.icx.sv.ast = ast;
        for i in 0..pkg.modules.len() {
            t.has_reg = t.has_reg || pkg.modules[i].ast.get_ref().has_c_value;
        }
        if a.last_use.len() != 0 {
            t.last_use_shared = true;
            t.last_use_built = true;
        }
        return t;
    }

    // Safety: `self.ast`, `self.package`, and `self.pkg().cir` are valid for the checker's lifetime.
    @always_inline
    pub(package) const fn ast_ref(self: &Self) &Ast {
        return unsafe &*self.ast;
    }
    @always_inline
    pub(package) const fn ast_mut(self: &mut Self) &mut Ast {
        return unsafe &mut *self.ast;
    }
    @always_inline
    pub(package) const fn pkg(self: &Self) &loader::Package {
        return unsafe &*self.package;
    }
    @always_inline
    pub(package) const fn pkg_mut(self: &mut Self) &mut loader::Package {
        return unsafe &mut *self.package;
    }
    @always_inline
    pub(package) const fn mod_ast_ref(self: &Self, m: ModuleId) &Ast {
        if m != self.cur_module() {
            return self.pkg().module_syntax(m);
        }
        return self.ast_ref();
    }
    @always_inline
    pub(package) fn reintern_from(self: &mut Self, m: ModuleId, ty: TypeId) TypeId {
        if m == self.cur_module() {
            return ty;
        }
        let src = self.mod_ast(m);
        return self.ast_mut().reintern(unsafe &*src, ty);
    }
    pub(package) const fn cur_module(self: &Self) ModuleId {
        return self.ast_ref().module;
    }

    pub(module) const fn tc_ptr32(self: &Self) bool {
        return lay::target_for(self.pkg().arch).ptr == 4;
    }

    @always_inline
    pub(package) const fn mod_ast(self: &Self, m: ModuleId) *mut Ast {
        if m != self.cur_module() {
            return self.pkg().modules[m as usize].ast.get();
        }
        return self.ast;
    }
    pub(package) fn mod_src(self: &Self, m: ModuleId) str<'a> {
        if m != self.cur_module() {
            let s = self.pkg().source_of(m as usize);
            return unsafe str::from_raw(s.ptr(), s.len());
        }
        return self.source;
    }
    pub(package) const fn pkg_count(self: &Self) usize {
        return self.pkg().modules.len();
    }
    pub(module) const fn cir(self: &Self) *mut iri::Interp {
        return self.pkg().cir as *mut iri::Interp;
    }
    pub(module) const fn cir_mut(self: &mut Self) &mut iri::Interp {
        return unsafe &mut *(self.pkg().cir as *mut iri::Interp);
    }

    pub(package) const fn name_span(self: &Self, name_node: NodeId) tok::Span {
        return self.ast_ref().at_const(name_node).as_data.name.text;
    }

    pub(package) const fn type_at<'t>(self: &Self, x: TypeId) &'t Ty {
        return unsafe (*self.ast).type_at(x);
    }

    pub(module) const fn is_bool(self: &Self, x: TypeId) bool {
        let y = self.type_at(x);
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_BOOL;
    }
    pub(module) const fn is_int(self: &Self, x: TypeId) bool {
        let y = self.type_at(x);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_is_int(y.builtin());
    }
    pub(module) const fn is_numeric(self: &Self, x: TypeId) bool {
        let y = self.type_at(x);
        return y.kind == TypeKind::TYPE_BUILTIN && (bt_is_int(y.builtin()) || bt_is_float(y.builtin()) || bt_is_complex(
            y.builtin(),
        ));
    }
    pub(module) const fn is_void_type(self: &Self, x: TypeId) bool {
        let y = self.type_at(x);
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID;
    }
    pub(module) const fn bt_of(self: &Self, x: TypeId) BuiltinType {
        let y = self.type_at(x);
        if y.kind == TypeKind::TYPE_BUILTIN {
            return y.builtin();
        }
        return BT_COUNT;
    }
    pub(module) fn is_plain_enum(self: &Self, x: TypeId) bool {
        let y = *self.type_at(x);
        if y.kind != TypeKind::TYPE_ENUM {
            return false;
        }
        return !self.mod_ast_ref(y.module).enum_has_payload(y.as_data.decl);
    }
    pub(package) fn strip(self: &Self, x0: TypeId) TypeId {
        let mut x = x0;
        let mut y = self.type_at(x);
        while y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            x = y.as_data.elem;
            y = self.type_at(x);
        }
        return x;
    }
    pub(module) fn tc_ref(self: &mut Self, elem: TypeId, mut2: bool) TypeId {
        let q = pick(mut2, TypeQualifier::TYPE_QUAL_MUT, TypeQualifier::TYPE_QUAL_NONE);
        return self.ast_mut().intern_type(Ty { kind: TYPE_REFERENCE, qualifier: q as u8, as_data: TyAs { elem: elem } });
    }

    fn tc_is_prelude_decl(self: &Self, t: TypeId, name: str) bool {
        let hit = self.pkg().prelude_lookup(name, true);
        if hit.node == NODE_NONE {
            return false;
        }
        let y = self.type_at(t);
        return y.kind == TypeKind::TYPE_STRUCT && y.module == hit.mid && y.as_data.decl == hit.node;
    }
    pub(module) fn tc_main_params_ok(self: &Self, params: NodeList) bool {
        if params.len == 0 {
            return true;
        }
        if params.len != 1 {
            return false;
        }
        let ids = self.ast_ref().list(params);
        let argv = self.type_at(self.ast_ref().type_of(ids[0]));
        if argv.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let hit = self.pkg().prelude_lookup("Vector", true);
        if hit.node == NODE_NONE {
            return false;
        }
        let it = self.ast_ref().instance(argv.as_data.inst);
        return it.module == hit.mid && it.decl == hit.node && it.n >= 1 && self.tc_is_prelude_decl(it.args[0], "str");
    }

    pub(package) const fn tc_loop_push(self: &mut Self, label: tok::Span, node: NodeId, value_loop: bool) i32 {
        if self.nloops >= 32 {
            return -1;
        }
        let n = self.nloops;
        self.loop_stack[n as usize] = LoopEntry {
            label: label,
            node: node,
            break_ty: TYPE_NONE,
            value_loop: value_loop,
            saw_value: false,
            saw_bare: false,
            depth: self.scope_depth,
        };
        self.nloops = n + 1;
        return n as i32;
    }
    pub(module) fn tc_loop_pop(self: &mut Self, le: i32, sp: tok::Span) {
        if le < 0 {
            return;
        }
        if self.loop_stack[le as usize].saw_value && self.loop_stack[le as usize].saw_bare {
            self.errors.emit_span(
                dc::EVERY_BREAK_VALUE_YIELDING_LOOP_MUST,
                sp,
                format("every 'break' in a value-yielding 'loop' must carry a value"),
            );
        }
        self.nloops = le as u32;
    }
    pub(module) const fn tc_find_loop(self: &Self, label: tok::Span) i32 {
        let mut i = self.nloops;
        while i > self.loop_floor {
            i = i - 1;
            if label.end == label.start {
                return i as i32;
            }
            if spans_eq2(self.source, self.loop_stack[i as usize].label, self.source, label) {
                return i as i32;
            }
        }
        return -1;
    }

    pub(module) const fn tc_is_test_fn(self: &Self, m: ModuleId, fnode: NodeId) bool {
        let a = self.mod_ast_ref(m);
        for i in 0..a.attrs.len() {
            let at = a.attrs.at(i);
            if at.owner == fnode && (at.kind == AttrKind::ATTR_TEST as u8 || at.kind == AttrKind::ATTR_TEST_INIT as u8 || at.kind == AttrKind::ATTR_TEST_FREE as u8) {
                return true;
            }
        }
        return false;
    }
    pub(module) fn tc_check_test_ref(self: &mut Self, d: DefId, sp: tok::Span) {
        if d.node == NODE_NONE || !self.tc_is_test_fn(d.module, d.node) {
            return;
        }
        if self.icx.current_fn != NODE_NONE && self.tc_is_test_fn(self.cur_module(), self.icx.current_fn) {
            return;
        }
        self.errors.emit_span(
            dc::TEST_FUNCTION_CAN_ONLY_CALLED_OTHER,
            sp,
            format("a '@test' function can only be called from other test functions"),
        );
        self.errors.note(
            format("test functions are not compiled outside 'super-c --test'; move shared logic into a plain function"),
        );
    }

    pub(module) fn tc_literal_pinned(self: &Self, id: NodeId) bool {
        let n = self.ast_ref().at_const(id);
        if n.kind != NodeKind::NODE_LITERAL {
            return false;
        }
        let tt = n.as_literal().token_type;
        if tt != TokenType::IntegerLiteral && tt != TokenType::FloatLiteral {
            return false;
        }
        let mut sfx: u32 = 0;
        return ast_numeric_suffix(self.source, n.as_data.literal.raw.start, n.as_data.literal.raw.end, &mut sfx) != BuiltinType::BT_COUNT;
    }
    pub(module) fn lit_mag(self: &Self, id: NodeId, out: &mut u64) bool {
        return self.lit_mag_in(self.cur_module(), id, out);
    }

    pub(module) fn lit_mag_in(self: &Self, m: ModuleId, id: NodeId, out: &mut u64) bool {
        let n = self.mod_ast_ref(m).at_const(id);
        let src = self.mod_src(m);
        let lr = n.as_data.literal.raw;
        let mut endd = lr.end;
        ast_numeric_suffix(src, lr.start, lr.end, &mut endd);
        let b = src.slice(lr.start as usize, endd as usize);
        let (base, skip) = lit_base_prefix(b);
        return lit_digits(b.slice(skip, b.len()), base, 0xFFFFFFFFFFFFFFFFu64, out);
    }

    pub(module) const fn tc_needs_unsafe(self: &mut Self) bool {
        self.icx.unsafe_used = self.icx.unsafe_used + 1;
        return self.icx.unsafe_depth == 0;
    }

    const fn tc_is_profile(self: &Self, id: NodeId) bool {
        let a = self.ast_ref();
        if a.at_const(id).kind != NodeKind::NODE_IDENTIFIER || a.resolution_def(id).module as i32 != self.pkg().build_module {
            return false;
        }
        let sp = self.name_span(id);
        return bc_index(self.source.slice(sp.start as usize, sp.end as usize)) == BC_PROFILE;
    }

    fn tc_profile_lit(self: &mut Self, lit: NodeId) {
        let pk = self.pkg();
        let n = *self.ast_ref().at_const(lit);
        if pk.profiles.len() == 0 || n.kind != NodeKind::NODE_LITERAL || n.as_literal().token_type != TokenType::StringLiteral {
            return;
        }
        let raw = n.as_data.literal.raw;
        let name = self.source.slice(raw.start as usize + 1, raw.end as usize - 1);
        let mut known = String::new();
        for i in 0..pk.profiles.len() {
            if pk.profiles.at(i).as_str() == name {
                return;
            }
            if i != 0 {
                known.push_str(", ");
            }
            known.push_str(pk.profiles.at(i).as_str());
        }
        self.errors.emit_span(
            dc::UNKNOWN_PROFILE_BUILD_KNOWS,
            raw,
            format("unknown profile '{}'; this build knows {}", name, known.as_str()),
        );
    }

    pub(module) fn tc_profile_check(self: &mut Self, c: NodeId, other: NodeId) {
        if !self.tc_is_profile(c) {
            return;
        }
        let n = *self.ast_ref().at_const(other);
        if n.kind == NodeKind::NODE_PATTERN_OR {
            for j in 0..n.as_data.pattern.children.len {
                let alt = self.ast_ref().list(n.as_data.pattern.children)[j as usize];
                self.tc_profile_check(c, alt);
            }
        } else if n.kind == NodeKind::NODE_PATTERN_LITERAL {
            self.tc_profile_lit(n.as_data.single.value);
        } else {
            self.tc_profile_lit(other);
        }
    }

    @cold
    pub(module) fn err_unsafe(self: &mut Self, sp: tok::Span, what: str) {
        self.errors.emit_span(dc::REQUIRES_UNSAFE_BLOCK, sp, format("{} requires an 'unsafe' block", what));
        self.errors.note(format("{}", "wrap the operation in 'unsafe { ... }' or prefix the expression with 'unsafe'"));
    }
    pub(module) fn tc_attr(self: &Self, m: ModuleId, owner: NodeId, kind: AttrKind) *const Attr {
        return self.mod_ast_ref(m).attr_of(owner, kind);
    }
    pub(module) fn tc_attr_ref(self: &Self, m: ModuleId, owner: NodeId, kind: AttrKind) Option<&Attr> {
        return self.mod_ast_ref(m).attr_ref(owner, kind);
    }
    pub(module) fn tc_unsafe_claim(self: &Self, m: ModuleId, owner: NodeId, claim: u32) bool {
        if let Some(at) = self.tc_attr_ref(m, owner, AttrKind::ATTR_UNSAFE) {
            return (at.arg & claim) != 0;
        }
        return false;
    }
    pub(module) fn tc_ty_walk(self: &Self, t: TypeId, depth: u32, mode: u8) bool {
        if t == TYPE_NONE || depth > 16 {
            return false;
        }
        let y = *self.type_at(t);
        if mode == 1 && y.kind == TypeKind::TYPE_POINTER {
            return true;
        }
        if (mode == 2 || mode == 3) && (y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE) {
            return true;
        }
        if mode == 4 && y.kind == TypeKind::TYPE_GENERIC {
            return self.tc_dfr_index(t) >= 0;
        }
        let rec_elem = if mode == 3 {
            y.kind == TypeKind::TYPE_POINTER || y.arr_like()
        } else {
            y.kind == TypeKind::TYPE_ARRAY || mode != 2 && (y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE)
        };
        if rec_elem {
            return self.tc_ty_walk(y.as_data.elem, depth + 1, mode);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            if mode == 0 {
                return self.tc_attr(y.module, y.as_data.decl, AttrKind::ATTR_NO_CONST) != null;
            }
            if mode == 2 {
                return self.mod_ast_ref(y.module).lifetimes_of(y.as_data.decl).len != 0;
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_INSTANCE && (mode != 3 || y.rec() != NO_REC) {
            let r = if mode == 3 {
                y.rec()
            } else {
                y.as_data.inst
            };
            let it = *self.ast_ref().instance(r);
            if mode == 0 && self.tc_attr(it.module, it.decl, AttrKind::ATTR_NO_CONST) != null {
                return true;
            }
            if mode == 2 && self.mod_ast_ref(it.module).lifetimes_of(it.decl).len != 0 {
                return true;
            }
            for i in 0..it.n {
                if self.tc_ty_walk(it.args[i as usize], depth + 1, mode) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn tc_ty_no_const(self: &Self, t: TypeId, depth: u32) bool {
        return self.tc_ty_walk(t, depth, 0);
    }

    pub(module) fn tc_ty_has_raw_ptr(self: &Self, t: TypeId, depth: u32) bool {
        return self.tc_ty_walk(t, depth, 1);
    }

    pub(module) fn tc_ty_borrows(self: &Self, t: TypeId, depth: u32) bool {
        return self.tc_ty_walk(t, depth, 2);
    }

    pub(module) fn through_raw_pointer(self: &Self, ty0: TypeId) bool {
        let mut ty = ty0;
        let mut y = self.type_at(ty);
        while y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            if y.kind == TypeKind::TYPE_POINTER {
                return true;
            }
            ty = y.as_data.elem;
            y = self.type_at(ty);
        }
        return false;
    }

    @cold
    pub(module) fn err_no_field(self: &mut Self, name: tok::Span, ty: TypeId) {
        if ty == TYPE_ERROR {
            return;
        }
        let tb = self.type_str(ty);
        self.errors.emit_span(
            dc::NO_FIELD,
            name,
            format("no field '{}' on '{}'", diag::span_str(self.source, name.start, name.end), tb.as_str()),
        );
        if self.tc_header_type(ty) {
            self.tc_note_header_fields();
        }
    }

    @cold
    pub(module) fn tc_note_header_fields(self: &mut Self) {
        self.errors.note(
            format(
                "a C header type has the fields its 'extern \"C\"' declaration lists; add the C member there to use it",
            ),
        );
    }

    @cold
    pub(module) fn type_str(self: &Self, tid: TypeId) String {
        return type_str_of(self.pkg(), self.ast_ref(), self.source, tid);
    }
}

pub(module) const fn plural(n: u64) str<'static> {
    if n == 1 {
        return "";
    }
    return "s";
}

pub(module) const fn untyped(t: TypeId) bool {
    return t == TYPE_NONE || t == TYPE_ERROR;
}

extend<'a> TypeChecker<'a> {
    pub(package) fn aggregate_of(
        self: &Self,
        ty: TypeId,
        mod_out: &mut ModuleId,
        decl_out: &mut NodeId,
        params: &mut Defs8,
        args: &mut Tys8,
        n_out: &mut i32,
    ) bool {
        *n_out = 0;
        self.mark(ty);
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *mod_out = y.module;
            *decl_out = y.as_data.decl;
            return true;
        }
        let mut it = TyInstance {};
        if self.ast_ref().targs_of(ty, &mut it) {
            *mod_out = it.module;
            *decl_out = it.decl;
            let da = self.mod_ast_ref(it.module);
            let gens = da.ext(it.decl).aggregate.generics;
            let mut nn: i32 = 0;
            let mut i: u32 = 0;
            while i < gens.len && i as u8 < it.n && nn as usize < params.len() {
                let gid = da.list(gens)[i as usize];
                params[nn as usize] = DefId { module: it.module, node: gid };
                args[nn as usize] = it.args[i as usize];
                nn = nn + 1;
                i = i + 1;
            }
            *n_out = nn;
            return true;
        }
        return false;
    }

    pub(module) const fn aggregate_decl(self: &Self, ty: TypeId, mod_out: &mut ModuleId, decl_out: &mut NodeId) bool {
        self.mark(ty);
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *mod_out = y.module;
            *decl_out = y.as_data.decl;
            return true;
        }
        let mut it = TyInstance {};
        if self.ast_ref().targs_of(ty, &mut it) {
            *mod_out = it.module;
            *decl_out = it.decl;
            return true;
        }
        return false;
    }

    pub(module) fn tc_in_std(self: &Self) bool {
        let pk = self.pkg();
        let m = &pk.modules[self.cur_module() as usize];
        if m.prelude || m.backend {
            return true;
        }
        if !m.path.as_str().starts_with("std::") || pk.std_root.len() == 0 {
            return false;
        }
        if m.file.as_str().starts_with(&pk.std_root) {
            return true;
        }
        let root = loader::real_path_of(loader::join2(&pk.std_root, "std").as_str());
        return root.len() != 0 && loader::real_path_of(&m.file).as_str().starts_with(&root);
    }

    pub(package) fn enclosing(self: &Self, m: ModuleId, method: NodeId, kind: NodeKind) NodeId {
        let a = self.mod_ast_ref(m);
        let res = a.container_of(method);
        if res != NODE_NONE && a.at_const(res).kind != kind {
            return NODE_NONE;
        }
        return res;
    }

    pub(module) const fn tc_mark_always_root(self: &Self, d: DefId) bool {
        let a = self.mod_ast_ref(d.module);
        let f = a.at_const(d.node);
        if f.kind != NodeKind::NODE_FUNCTION {
            return true;
        }
        let nm = a.at_const(a.ext_name(d.node)).as_data.name.text;
        let t = self.mod_src(d.module).slice(nm.start as usize, nm.end as usize);
        let fh: []str = FORMAT_HELPERS;
        let sy: []str = SYNTH_METHODS;
        for k in 0..fh.len() {
            if fh[k] == t {
                return true;
            }
        }
        for k in 0..sy.len() {
            if sy[k] == t {
                return true;
            }
        }
        return false;
    }
    pub(module) const fn mark(self: &Self, ty: TypeId) {
        self.mark_recv.set(ty);
        self.mark_n.set(self.mark_n.get() + 1);
    }

    pub(module) const fn tc_path_static_mut(self: &Self, id: NodeId) bool {
        let d = self.tc_path_def(id);
        return self.tc_path_const(id) && self.mod_ast_ref(d.module).at_const(d.node).as_const_def().is_static_mut;
    }
    const fn tc_path_const(self: &Self, id: NodeId) bool {
        let d = self.tc_path_def(id);
        return d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_CONST;
    }
    const fn tc_path_def(self: &Self, id: NodeId) DefId {
        let d = self.ast_ref().resolution_def(id);
        if d.node != NODE_NONE {
            return d;
        }
        return self.ast_ref().resolution_def(self.ast_ref().at_const(id).as_data.member.member);
    }

    pub(package) fn is_place(self: &Self, id: NodeId) bool {
        let node = self.ast_ref().peel(id, false);
        let n = self.ast_ref().at_const(node);
        if n.kind == NodeKind::NODE_IDENTIFIER || n.kind == NodeKind::NODE_INDEX {
            return true;
        }
        if n.kind == NodeKind::NODE_MEMBER {
            return !n.as_member().path || self.tc_path_static_mut(node) || self.tc_path_const(node);
        }
        if n.kind == NodeKind::NODE_UNARY {
            return n.as_unary().op == TokenType::Star;
        }
        return false;
    }

    pub(package) const fn tc_is_late(self: &Self, decl: NodeId) bool {
        for i in 0..self.nlate {
            if self.late[i as usize] == decl {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn tc_add_late(self: &mut Self, decl: NodeId) {
        if self.tc_is_late(decl) {
            return;
        }
        if self.nlate < 256 {
            let k = self.nlate;
            self.late[k as usize] = decl;
            self.nlate = k + 1;
        }
    }

    pub(package) fn tc_stmt_returns(self: &Self, id: NodeId) bool {
        if id == NODE_NONE {
            return false;
        }
        let n = self.ast_ref().at_const(id);
        if n.kind == NodeKind::NODE_RETURN {
            return true;
        }
        if n.kind == NodeKind::NODE_BLOCK {
            let ss = n.as_data.block.statements;
            return ss.len != 0 && self.tc_stmt_returns(self.ast_ref().list(ss)[(ss.len - 1) as usize]);
        }
        if n.kind == NodeKind::NODE_IF {
            return n.as_data.if_stmt.else_branch != NODE_NONE && self.tc_stmt_returns(n.as_data.if_stmt.then_branch) && self.tc_stmt_returns(
                n.as_data.if_stmt.else_branch,
            );
        }
        if n.kind == NodeKind::NODE_EXPRESSION_STATEMENT {
            let ty = self.ast_ref().type_of(n.as_data.single.value);
            return ty != TYPE_NONE && self.type_at(ty).kind == TypeKind::TYPE_NEVER;
        }
        return false;
    }

    fn place_index_const(self: &Self, idx: NodeId, out: &mut i64) bool {
        let n = self.ast_ref().at_const(idx);
        if n.kind != NodeKind::NODE_LITERAL || n.as_literal().token_type != TokenType::IntegerLiteral {
            return false;
        }
        let lr = n.as_data.literal.raw;
        let b = self.source.slice(lr.start as usize, lr.end as usize);
        let (base, skip) = lit_base_prefix(b);
        let mut acc: u64 = 0;
        if !lit_digits(b.slice(skip, b.len()), base, 0x7FFFFFFFFFFFFFFFu64, &mut acc) {
            return false;
        }
        *out = acc as i64;
        return true;
    }

    pub(module) const fn tc_type_is_union(self: &Self, ty: TypeId) bool {
        let mut m: ModuleId = 0;
        let mut d = NODE_NONE;
        if ty == TYPE_NONE || !self.aggregate_decl(ty, &mut m, &mut d) {
            return false;
        }
        let dn = self.mod_ast_ref(m).at_const(d);
        return dn.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(m).ext_agg(d).is_union;
    }

    pub(module) fn is_prelude_iface(self: &Self, iface: DefId, name: str) bool {
        let h = self.pkg().prelude_lookup(name, true);
        return h.node == iface.node && h.mid == iface.module;
    }

    pub(module) fn reflect_default_refused(self: &Self, iface: DefId, ty: TypeId) str<'static> {
        let mut m: ModuleId = 0;
        let mut d = NODE_NONE;
        if ty == TYPE_NONE || !self.aggregate_decl(ty, &mut m, &mut d) {
            return "";
        }
        let dn = self.mod_ast_ref(m).at_const(d);
        let is_union = dn.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(m).ext_agg(d).is_union;
        if dn.kind != NodeKind::NODE_ENUM && !is_union {
            return "";
        }
        if self.is_prelude_iface(iface, "Clone") {
            return "clone";
        }
        if self.is_prelude_iface(iface, "Default") {
            return "default";
        }
        if is_union && self.is_prelude_iface(iface, "Eq") {
            return "eq";
        }
        if is_union && self.is_prelude_iface(iface, "Ord") {
            return "cmp";
        }
        return "";
    }

    pub(package) fn place_decompose(self: &mut Self, place0: NodeId, steps: &mut Steps16, nsteps: &mut i32) NodeId {
        *nsteps = 0;
        let mut place = place0;
        for _ in 0..self.ast_ref().nnodes() {
            let pn = self.ast_ref().at_const(place);
            if pn.kind == NodeKind::NODE_UNARY && (pn.as_unary().op == TokenType::Move || pn.as_unary().op == TokenType::Unsafe) {
                place = pn.as_data.unary.operand;
                continue;
            }
            if pn.kind == NodeKind::NODE_UNARY && pn.as_unary().op == TokenType::Star {
                let op = pn.as_data.unary.operand;
                let ot = self.ast_ref().type_of(op);
                if ot == TYPE_NONE || self.type_at(ot).kind != TypeKind::TYPE_REFERENCE {
                    return NODE_NONE;
                }
                if *nsteps < PLACE_MAX_STEPS {
                    let k = *nsteps;
                    steps[k as usize] = PStep { kind: PS_DEREF };
                    *nsteps = k + 1;
                }
                place = op;
                continue;
            }
            let mut base = NODE_NONE;
            let mut step = PStep { kind: PS_FIELD };
            if pn.kind == NodeKind::NODE_MEMBER && !pn.as_member().path {
                base = pn.as_data.member.object;
                step.kind = PS_FIELD;
                step.name = self.name_span(pn.as_data.member.member);
            } else if pn.kind == NodeKind::NODE_INDEX {
                base = pn.as_data.index.object;
                step.kind = PS_INDEX;
                let mut v: i64 = 0;
                if self.place_index_const(pn.as_data.index.index, &mut v) {
                    step.index_const = true;
                    step.index_val = v;
                }
            } else {
                break;
            }
            let bt = self.ast_ref().type_of(base);
            if bt == TYPE_NONE {
                return NODE_NONE;
            }
            let btk = *self.type_at(bt);
            let mut union_ty = bt;
            if btk.kind == TypeKind::TYPE_REFERENCE {
                union_ty = btk.as_data.elem;
            }
            let base_union = pn.kind == NodeKind::NODE_MEMBER && self.tc_type_is_union(union_ty);
            if base_union {
                *nsteps = 0;
            }
            if btk.kind == TypeKind::TYPE_REFERENCE {
                if pn.kind == NodeKind::NODE_INDEX {
                    return NODE_NONE;
                }
                if !base_union && *nsteps < PLACE_MAX_STEPS {
                    let k = *nsteps;
                    steps[k as usize] = step;
                    *nsteps = k + 1;
                }
                if *nsteps < PLACE_MAX_STEPS {
                    let k = *nsteps;
                    steps[k as usize] = PStep { kind: PS_DEREF };
                    *nsteps = k + 1;
                }
                place = base;
                continue;
            }
            if btk.kind == TypeKind::TYPE_POINTER {
                return NODE_NONE;
            }
            if pn.kind == NodeKind::NODE_INDEX && btk.kind != TypeKind::TYPE_ARRAY {
                step.index_const = false;
            }
            if !base_union && *nsteps < PLACE_MAX_STEPS {
                let k = *nsteps;
                steps[k as usize] = step;
                *nsteps = k + 1;
            }
            place = base;
        }
        if self.ast_ref().at_const(place).kind != NodeKind::NODE_IDENTIFIER {
            return NODE_NONE;
        }
        let d = self.ast_ref().resolution_def(place);
        if d.node == NODE_NONE || d.module != self.cur_module() {
            return NODE_NONE;
        }
        let dk = self.ast_ref().at_const(d.node).kind;
        if dk == NodeKind::NODE_PARAMETER || dk == NodeKind::NODE_LET || dk == NodeKind::NODE_PATTERN_NAME || dk == NodeKind::NODE_IDENTIFIER || dk == NodeKind::NODE_FOR || dk == NodeKind::NODE_INLINE_FOR {
            return d.node;
        }
        return NODE_NONE;
    }
    /// Conservatively test whether two place expressions may alias.
    /// Requires the same root binding; differing field names or differing constant indices are disjoint.
    pub(package) fn places_overlap(self: &mut Self, a_n: NodeId, b_n: NodeId) bool {
        let mut sa = Steps16 {};
        let mut sb = Steps16 {};
        let mut na: i32 = 0;
        let mut nb: i32 = 0;
        let ra = self.place_decompose(a_n, &mut sa, &mut na);
        let rb = self.place_decompose(b_n, &mut sb, &mut nb);
        if ra == NODE_NONE || rb == NODE_NONE || ra != rb {
            return false;
        }
        let common = pick(nb < na, nb, na);
        for i in 0..common {
            let pa = sa[(na - 1 - i) as usize];
            let pb = sb[(nb - 1 - i) as usize];
            if pa.kind != pb.kind {
                return true;
            }
            if pa.kind == PS_FIELD {
                if self.source.slice(pa.name.start as usize, pa.name.end as usize) != self.source.slice(
                    pb.name.start as usize,
                    pb.name.end as usize,
                ) {
                    return false;
                }
            } else if pa.kind == PS_INDEX && pa.index_const && pb.index_const && pa.index_val != pb.index_val {
                return false;
            }
        }
        return true;
    }

    pub(package) fn place_through_binding(self: &Self, place0: NodeId) NodeId {
        let a = self.ast_ref();
        let mut place = place0;
        for _ in 0..a.nnodes() {
            let pn = a.at_const(place);
            let mut base = NODE_NONE;
            if pn.kind == NodeKind::NODE_UNARY && pn.as_unary().op == TokenType::Star {
                base = pn.as_data.unary.operand;
            } else if pn.kind == NodeKind::NODE_MEMBER && !pn.as_member().path {
                base = pn.as_data.member.object;
            } else if pn.kind == NodeKind::NODE_INDEX {
                base = pn.as_data.index.object;
            } else {
                return NODE_NONE;
            }
            let bt = a.type_of(base);
            let is_ref = bt != TYPE_NONE && self.type_at(bt).kind == TypeKind::TYPE_REFERENCE;
            if (pn.kind == NodeKind::NODE_UNARY || is_ref) && a.at_const(base).kind == NodeKind::NODE_IDENTIFIER {
                let d = a.resolution_def(base);
                if d.node != NODE_NONE && d.module == self.cur_module() {
                    return d.node;
                }
                return NODE_NONE;
            }
            place = base;
        }
        panic("a place walk ends within the node count");
    }

    pub(package) fn tc_build_last_use(self: &mut Self) {
        self.last_use_built = true;
        if self.last_use_shared {
            return;
        }
        let n = self.ast_ref().nnodes();
        self.last_use.clear();
        self.last_use.resize_default(n);
        let nb9 = self.ast_ref().nodes.len();
        for k in 0..n {
            let nid = Ast::nth_id_n(nb9, k);
            let rd = self.ast_ref().resolution_def(nid);
            if rd.node != NODE_NONE && rd.module == self.cur_module() && self.ast_ref().valid(rd.node) {
                self.last_use.set(self.ast_ref().dense(rd.node), nid);
            }
        }
    }
    pub(package) const fn last_use_at(self: &Self, dk: usize) NodeId {
        if self.last_use_shared {
            let lu = &self.ast_ref().last_use;
            if dk < lu.len() {
                return lu[dk];
            }
            return NODE_NONE;
        }
        if dk < self.last_use.len() {
            return self.last_use[dk];
        }
        return NODE_NONE;
    }

    /// Move the computed per-declaration last-use table into `Ast.last_use` for shared read-only
    /// reuse by the subsequent borrowck pass.
    pub(package) fn share_last_use(self: &mut Self) {
        if self.last_use_shared {
            return;
        }
        if !self.last_use_built {
            self.tc_build_last_use();
        }
        self.ast_mut().last_use = replace(&mut self.last_use, Vector::<NodeId>::new());
        self.last_use_built = false;
    }

    pub(module) const fn tc_note_resolution(self: &mut Self, ref_id: NodeId, decl: NodeId) {
        if !self.last_use_built || self.last_use_shared {
            return;
        }
        let dk = self.ast_ref().dense(decl);
        if dk < self.last_use.len() && ref_id > self.last_use[dk] {
            self.last_use.set(dk, ref_id);
        }
    }
}

extend TypeChecker {
    pub(module) fn tc_dfr_index(self: &Self, t: TypeId) i32 {
        if t == TYPE_NONE || self.type_at(t).kind != TypeKind::TYPE_GENERIC {
            return -1;
        }
        for i in 0..self.dfr_holes.len() {
            if self.dfr_holes[i].ty == t {
                return i as i32;
            }
        }
        return -1;
    }

    pub(module) fn tc_dfr_holds(self: &Self, t: TypeId, depth: u32) bool {
        return self.tc_ty_walk(t, depth, 4);
    }

    pub(module) fn tc_semi_void(self: &mut Self, b: NodeId) bool {
        let t = self.ast_ref().type_of(b);
        if untyped(t) || !self.is_void_type(t) {
            return false;
        }
        let end = self.tc_semi_tail(b);
        if end != 0 {
            self.err_semi_tail(end);
        }
        return end != 0;
    }

    @cold
    pub(module) fn err_semi_tail(self: &mut Self, end: u32) {
        self.errors.emit_span(
            dc::BLOCK_ENDS_IN_SEMICOLON,
            tok::Span { start: end - 1, end: end },
            format("this block ends in ';', so it has no value: remove the ';'"),
        );
    }

    pub(module) fn tc_semi_tail(self: &Self, id: NodeId) u32 {
        let a = self.ast_ref();
        let n = a.at_const(id);
        switch n.kind {
            NODE_BLOCK => {
                let ss = n.as_data.block.statements;
                if ss.len == 0 {
                    return 0;
                }
                let lid = a.list(ss)[(ss.len - 1) as usize];
                let ln = a.at_const(lid);
                if ln.kind == NodeKind::NODE_EXPRESSION_STATEMENT && ln.as_single().semi {
                    return ln.span.end;
                }
                let tv = tail_value(ln, lid);
                return pick(tv != NODE_NONE, self.tc_semi_tail(tv), 0);
            },
            NODE_IF => {
                let f = n.as_data.if_stmt;
                let t = self.tc_semi_tail(f.then_branch);
                return pick(t == 0 && f.else_branch != NODE_NONE, self.tc_semi_tail(f.else_branch), t);
            },
            NODE_UNARY => {
                return pick(n.as_unary().op == TokenType::Unsafe, self.tc_semi_tail(n.as_data.unary.operand), 0);
            },
            NODE_MATCH => {
                let arms = n.as_data.match_expr.arms;
                for i in 0..arms.len {
                    let t = self.tc_semi_tail(a.at_const(a.list(arms)[i as usize]).as_data.match_arm.body);
                    if t != 0 {
                        return t;
                    }
                }
                return 0;
            },
            _ => {
                return 0;
            },
        }
    }

    pub(module) fn tc_reg_type(self: &Self, t: TypeId) bool {
        let y = *self.type_at(t);
        return y.kind == TypeKind::TYPE_OPAQUE && self.tc_attr(y.module, y.as_data.decl, AttrKind::ATTR_C_VALUE) != null;
    }

    pub(module) fn tc_header_type(self: &Self, t: TypeId) bool {
        if t == TYPE_NONE || t == TYPE_ERROR {
            return false;
        }
        let y = *self.type_at(t);
        if y.kind != TypeKind::TYPE_STRUCT {
            return false;
        }
        let dn = self.mod_ast_ref(y.module).at_const(y.as_data.decl);
        return dn.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(y.module).ext_agg(y.as_data.decl).is_extern;
    }

    pub(module) fn tc_extern_type(self: &Self, t: TypeId) bool {
        if t == TYPE_NONE || t == TYPE_ERROR {
            return false;
        }
        let y = *self.type_at(t);
        if y.kind == TypeKind::TYPE_OPAQUE {
            return true;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM {
            return false;
        }
        return self.mod_ast_ref(y.module).ext_agg(y.as_data.decl).is_extern;
    }

    pub(module) fn tc_no_reg(self: &mut Self, id: NodeId, t: TypeId) {
        if !self.tc_reg_type(t) {
            return;
        }
        let tb = self.type_str(t);
        self.errors.emit_span(
            dc::REGISTER_TYPE_STORE_THROUGH_SIMD_T,
            self.ast_ref().at_const(id).span,
            format("`{}` is a register type; store it through `Simd<T, N>`", tb.as_str()),
        );
    }

    pub(module) fn tc_held_reg(self: &Self, t: TypeId, depth: u32) TypeId {
        if t == TYPE_NONE || t == TYPE_ERROR || depth > 16 {
            return TYPE_NONE;
        }
        let y = *self.type_at(t);
        let mut k: [TypeId; 8] = [TYPE_NONE; 8];
        let mut n: u32 = 0;
        if y.kind == TypeKind::TYPE_ARRAY {
            k[0] = y.as_data.arr.elem;
            n = 1;
        } else if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            k[0] = y.as_data.elem;
            n = 1;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(y.as_data.inst);
            n = pick(it.n < 8, it.n, 8u8);
            for i in 0..n {
                k[i as usize] = it.args[i as usize];
            }
        }
        for i in 0..n {
            let e = k[i as usize];
            let r = pick(self.tc_reg_type(e), e, self.tc_held_reg(e, depth + 1));
            if r != TYPE_NONE {
                return r;
            }
        }
        return TYPE_NONE;
    }

    pub(module) fn tc_no_held_reg(self: &mut Self, id: NodeId, t: TypeId) {
        if self.has_reg {
            let r = self.tc_held_reg(t, 0);
            if r != TYPE_NONE {
                self.tc_no_reg(id, r);
            }
        }
    }

    // Outside `check_one` (borrowck and obligation passes) nothing is owned, preventing writes to shared slots.
    pub(module) const fn decl_is_own(self: &Self, decl: NodeId) bool {
        if self.cur_top == NODE_NONE {
            return false;
        }
        return Ast::in_body(decl) || decl > self.cur_lo && decl <= self.cur_top || self.ast_ref().past_decls(decl) || decl >= self.ast_ref().hir_base;
    }

    pub(module) fn node_visible(self: &mut Self, m: ModuleId, n: NodeId) bool {
        if self.cur_item == loader::ITEM_NONE {
            return true;
        }
        let t = gitems::owner_of(self.pkg(), m, n);
        if t == loader::ITEM_NONE {
            return true;
        }
        let p = unsafe &*self.package;
        return gitems::visible(p, self.cur_item, t, &mut self.reach);
    }

    pub(package) const fn has_errors(self: &Self) bool {
        return self.errors.has_errors();
    }
    pub(package) fn log_errors(self: &Self) {
        self.errors.log();
    }
}
