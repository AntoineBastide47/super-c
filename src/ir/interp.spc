// The Core IR constant interpreter -- the ONLY compile-time evaluator: executes verified bodies
// over an abstract object store -- no host pointers, deterministic step/frame/memory budgets, and
// the established trap taxonomy (UB traps carry messages; a silent refusal stays retryable).
// Serves every type-check fold, the backend's const/static definitions, the fx `const fn`
// eligibility scan, and the always-panics probe. The arithmetic mirrors the language's pinned
// semantics: `+ - *` overflow at the type's width, negation of MIN, division by zero, out-of-range
// shifts, and MIN / -1 trap.
import atomic;
import sc_runtime;
import std::spec::seq as *;
import std::parallel::sync as psy;
import math;
import ast::ast as *;
import module::loader as loader;
import build_system::manifest as bman;
import graph::items as gitems;
import ir::core as ir;
import ir::cpu_features as cf;
import ir::ctfe_vm as vm;
import ir::contracts as ir_ct;
import ir::lower as irl;
import ir::layout as lay;
import borrowck::facts as bcf;
import lexer::token as tok;
import lexer::token_type as *;
import utils::persist as *;
import utils::errors as diag;
import typechecker::render as rnd;

// `flat_elem`'s outcomes.
const FE_OUT: u8 = 0;
const FE_OK: u8 = 1;
const FE_UNKNOWN: u8 = 2;

pub(package) const IV_NONE: u8 = 0; // not evaluable (unsupported construct, trap, or budget)
pub(package) const IV_INT: u8 = 1;
pub(package) const IV_BOOL: u8 = 2;
pub(package) const IV_FLOAT: u8 = 3;
pub(package) const IV_UNIT: u8 = 4;
pub(package) const IV_OBJ: u8 = 5; // aggregate: 1-based id into the object store in `i`
pub(package) const IV_STR: u8 = 6; // string literal: source span in `i` (start << 32 | end)
pub(package) const IV_PTR: u8 = 7; // abstract pointer: object id << 32 | slot offset in `i` (id 0 = null)
pub(package) const IV_FN: u8 = 8; // function value: module << 32 | fn node in `i`
// The instance arguments an object keeps: every argument of a generic aggregate (`TyInstance.args`).
const OBJ_ARGS: usize = 8;

// Fast-path opcodes for `std::core` primitive integer methods and runtime wrapping/bit externs
// (`Interp.fast_ops`: `op | (BuiltinType << 8)`, 0 = not a fast op).
const FO_NONE: u8 = 0;
const FO_WADD: u8 = 1;
const FO_WSUB: u8 = 2;
const FO_WMUL: u8 = 3;
const FO_WNEG: u8 = 4;
const FO_WSHL: u8 = 5;
const FO_WSHR: u8 = 6;
const FO_SADD: u8 = 7;
const FO_SSUB: u8 = 8;
const FO_SMUL: u8 = 9;
const FO_ROTL: u8 = 10;
const FO_ROTR: u8 = 11;
const FO_CTZ: u8 = 12;
const FO_CLZ: u8 = 13;
const FO_POPCNT: u8 = 14;
const FO_EX_WADD64: u8 = 15;
const FO_EX_WSUB64: u8 = 16;
const FO_EX_WMUL64: u8 = 17;
const FO_EX_WSHL64: u8 = 18;
const FO_EX_WSHR64: u8 = 19;
const FO_EX_WSAR64: u8 = 20;
const FO_EX_MULO_U64: u8 = 21;
const FO_EX_MULO_I64: u8 = 22;
const FO_EX_CTZ64: u8 = 23;
const FO_EX_CLZ64: u8 = 24;
const FO_EX_POPCNT64: u8 = 25;
// The operator of each vector comparison code, from `ir::SIMD_CMP_EQ` on.
const CMP_TOKS: [TokenType; 6] = [
    TokenType::EqualEqual,
    TokenType::BangEqual,
    TokenType::LessThan,
    TokenType::LessThanEqual,
    TokenType::GreaterThan,
    TokenType::GreaterThanEqual,
];

// Trap kinds (identical taxonomy and messages to the established evaluator).
pub(package) const IT_TRAP_NONE: u8 = 0;
pub(package) const IT_TRAP_BUDGET_STEPS: u8 = 1;
pub(package) const IT_TRAP_BUDGET_MEMORY: u8 = 2;
pub(package) const IT_TRAP_BUDGET_DEPTH: u8 = 3;
pub(package) const IT_TRAP_CYCLE: u8 = 4;
pub(package) const IT_TRAP_TOO_LARGE: u8 = 5;
pub(package) const IT_TRAP_UNSUPPORTED: u8 = 6;
pub(package) const IT_TRAP_PANIC: u8 = 7;
pub(package) const IT_TRAP_UB_DIV_ZERO: u8 = 8;
pub(package) const IT_TRAP_UB_OVERFLOW: u8 = 9;
pub(package) const IT_TRAP_UB_SHIFT: u8 = 10;
pub(package) const IT_TRAP_UB_NULL_DEREF: u8 = 11;
pub(package) const IT_TRAP_UB_USE_AFTER_FREE: u8 = 12;
pub(package) const IT_TRAP_UB_DOUBLE_FREE: u8 = 13;
pub(package) const IT_TRAP_UB_OOB: u8 = 14;

// `prove_run`'s outcomes: the body returned; an assertion failed (`pa_*`); a trap (`trap_kind`, at
// `trap_span`); an operation the evaluator does not model, or a refusal the trap names.
pub(package) const PR_OK: u8 = 0;
pub(package) const PR_ASSERT: u8 = 1;
pub(package) const PR_TRAP: u8 = 2;
pub(package) const PR_REFUSED: u8 = 3;
// `Interp.pa_kind` of an assertion that is no contract check.
pub(package) const PA_PLAIN: u32 = 0xFFFFFFFF;

pub(package) const I64_MIN: i64 = 0x8000000000000000u64 as i64;
pub(package) const I64_MAX: i64 = 0x7FFFFFFFFFFFFFFFu64 as i64;
pub(package) const F64_MAX: f64 = 1.7976931348623157e308;

pub(package) const EV_EVALUATING: u8 = 250; // ememo sentinel: fold in flight (re-entry = cycle)
pub(package) const EV_AGG_OK: u8 = 251; // ememo: known non-scalar success

pub(package) const fn it_trap_is_ub(k: u8) bool {
    return k >= IT_TRAP_UB_DIV_ZERO;
}

// Effect-summary verdicts (the fx scanner): NO must imply evaluation is certain to fail.
pub(package) const FX_UNKNOWN: u8 = 0;
pub(package) const FX_YES: u8 = 1;
pub(package) const FX_MAYBE: u8 = 2;
pub(package) const FX_NO: u8 = 3;
pub(package) const FX_ONSTACK: u8 = 4;

// body_slot tag: the slot names a kept body of the view, not a box of `bodies`.
// The fx table row of (module, node): the module arena's row, or the body arena's.
const fn fx_row(m: ModuleId, id: NodeId) usize {
    let mut row = m as usize * 2;
    if Ast::in_body(id) {
        row += 1;
    }
    return row;
}

const BODY_KEPT: u64 = 1u64 << 63;
const BODY_PARENT: u64 = 1u64 << 62; // the slot indexes `parent.bodies`
const BODY_MASK: u64 = BODY_PARENT - 1;
const PLAIN_NONE: u64 = 0xFFFFFFFFFFFFFFFFu64;

// The body_of key of a binding-free body (a bound one folds its bindings in after).
const fn plain_key(m: ModuleId, fnode: NodeId) u64 {
    let mut bkey: u64 = 0xcbf29ce484222325u64;
    bkey = (bkey ^ m as u64).wrapping_mul(1099511628211u64);
    bkey = (bkey ^ fnode as u64).wrapping_mul(1099511628211u64);
    return bkey;
}

pub(package) const fn fx_meet(a: u8, b: u8) u8 {
    if a == FX_NO || b == FX_NO {
        return FX_NO;
    }
    if a == FX_MAYBE || b == FX_MAYBE {
        return FX_MAYBE;
    }
    return FX_YES;
}

/// The recorded disqualifying site for a shallow FX_NO verdict.
pub(package) struct FxNo<'a> {
    pub(package) site: NodeId,
    pub(package) why: str<'a>,
}

pub(package) const IT_MAX_FRAMES: u32 = 48;
// Referenced constants evaluated inside each other: the evaluation that reaches IT_ITEM_NEST
// evaluates its remaining dependencies iteratively (`prefetch_items`). A constant it cannot find
// in a lowered initializer (reached through a function body or a lowering's fold), and a fold a
// lowering asks for, nest at most IT_DEFER_DEPTH native levels (constants, folds, instances and
// calls) above the outermost nested evaluation, which evaluates a deeper one first
// (`defer_retry`). Each has its own IT_MAX_FRAMES calls, and a generic constant's instances nest up
// to IT_ITEM_MAX_NEST inside one of them. A constant level takes 2 to 4 KiB of native stack in a
// release build, a call level less: far below a 1 MiB thread stack.
const IT_ITEM_NEST: usize = 16;
const IT_DEFER_DEPTH: u32 = 64;
const IT_ITEM_MAX_NEST: u32 = 64;
pub(package) const IT_DEFAULT_STEPS: u32 = 2097152; // 1 << 21
// The steps of one always-panics probe (`lint_body`): 1 << 16, below the 80k to 134k steps the
// object count limit the memory budget replaced gave the heaviest probes of a vector-math build.
const IT_PROBE_STEPS: u32 = 65536;
pub(package) const IT_DEFAULT_SLOTS: u64 = 4194304; // 1 << 22 IVal slots of abstract memory (96 MiB)
const IT_RETAIN_SLOTS: u64 = 262144; // 1 << 18 slots (6 MiB) of dead-object storage kept between evaluations
const CLONE_MAX_DEPTH: i32 = 32;
// On a read site (`read_site`): a constant item's value computes, whose hash counts in place of the
// functions it reads (`val_note`).
const RD_VAL: u32 = 0x10000;
// On a read site (`read_site`): the value computing is of a node inside a function body (`site_of`).
const RD_BODY: u32 = 0x20000;

/// A constant's failed speculative evaluation (`item_speculate`): its trap when it set the first
/// one (`own`), the steps it ran to it, and the frames it pushed (`item_fail_frames[fstart..]`).
pub(package) struct ItemFail {
    pub(package) trap: str<'static>,
    pub(package) kind: u8,
    pub(package) own: bool,
    pub(package) in_constfn: bool,
    pub(package) steps: u32,
    pub(package) fstart: u32,
    pub(package) flen: u32,
}

// The total-order key of float `f` of type `tb` (`f32`, held widened, or `f64`): its encoding's bits
// (in the top 32 bits for `f32`), every bit flipped for a negative value, the sign bit for another
// (`f32`'s and `f64`'s `Eq` and `Ord`).
const fn total_key(f: f64, tb: BuiltinType) u64 {
    let u = if tb == BuiltinType::BT_F32 {
        (f as f32).to_bits() as u64 << 32
    } else {
        f.to_bits()
    };
    return if u >> 63 != 0 {
        ~u
    } else {
        u ^ 0x8000_0000_0000_0000u64
    };
}

pub(package) struct IVal {
    pub(package) kind: u8,
    pub(package) tm: ModuleId, // the module whose type pool `ty` indexes
    pub(package) ty: TypeId,
    pub(package) i: i64,
    pub(package) f: f64,
}

/// One generic-parameter binding of the ACTIVE frame: `pnode` of `pmod` stands for `(am, at)`.
pub(package) struct ISub {
    pub(package) pmod: ModuleId,
    pub(package) pnode: NodeId,
    pub(package) am: ModuleId,
    pub(package) at: TypeId,
}

// ---- static data capture ------------------------------------------------------------------------
// Deep-clone-on-store guarantees each object is embedded by value in at most one parent; pointer
// members keep object identity, so shared and cyclic graphs survive serialization.

pub(package) const SS_STRUCT: u8 = 0;
pub(package) const SS_ENUM: u8 = 1;
pub(package) const SS_ARRAY: u8 = 2;
pub(package) const SS_HEAP: u8 = 3;
pub(package) const SS_CELL: u8 = 4;

pub(package) const SK_ZERO: u8 = 0;
pub(package) const SK_INT: u8 = 1;
pub(package) const SK_BOOL: u8 = 2;
pub(package) const SK_FLOAT: u8 = 3;
pub(package) const SK_NULL: u8 = 4;
pub(package) const SK_AGG: u8 = 5;
pub(package) const SK_REL: u8 = 6;

pub(package) const SREL_STATIC: u8 = 0;
pub(package) const SREL_INTERIOR: u8 = 1;
pub(package) const SREL_FN: u8 = 2;

pub(package) const S_NO_PARENT: u32 = 0xFFFFFFFF;
pub(package) const IT_STATIC_MAX_SLOTS: u64 = 1048576; // serialized slots per constant

pub(package) struct SRel {
    pub(package) slot: u32,
    pub(package) kind: u8,
    pub(package) target: u32, // statics index (SREL_STATIC/INTERIOR)
    pub(package) toff: u32,
    pub(package) fm: ModuleId, // SREL_FN: the function
    pub(package) fnode: NodeId,
}

/// One serialized slot of a static object. `i` is the payload of every kind that has one: the
/// value for SK_INT and SK_BOOL, the bits for SK_FLOAT (`f()`), the statics index of the embedded
/// object for SK_AGG (`child()`).
pub(package) struct SSlot {
    pub(package) kind: u8,
    pub(package) tm: ModuleId,
    pub(package) ty: TypeId,
    pub(package) i: i64,
}
static_assert(sizeof(SSlot) == 16, "SSlot is a kind byte, a module, a type and one 8-byte payload");

pub(package) struct StaticObj {
    pub(package) shape: u8,
    pub(package) nargs: u8,
    pub(package) uactive: i32, // union: the only member present; -1 otherwise
    pub(package) dm: ModuleId, // struct/enum decl identity
    pub(package) dn: NodeId,
    pub(package) am: [ModuleId; OBJ_ARGS],
    pub(package) at: [TypeId; OBJ_ARGS],
    pub(package) etm: ModuleId, // heap/array element type; cell value type; struct/enum type when known
    pub(package) ety: TypeId,
    pub(package) n: u32, // heap/array element count
    pub(package) vm: ModuleId, // a vector's type (TYPE_NONE otherwise): an array of its lanes inside its struct
    pub(package) vt: TypeId,
    pub(package) parent: u32, // embedding parent (S_NO_PARENT = standalone)
    pub(package) pslot: u32,
    pub(package) owner: u32, // nearest standalone ancestor (self when standalone)
    pub(package) ord: u32, // ordinal among the group's standalones; k > 0 -> "<name>__ct{k-1}"
    pub(package) im: ModuleId, // an item's cell (inode != NODE_NONE): the emitted item, never defined here
    pub(package) inode: NodeId,
    pub(package) groupn: u32, // root only: entries in this group
    pub(package) slots: Vector<SSlot>, // SS_ENUM: slot 0 is the active variant's declaration ordinal
    pub(package) rels: Vector<SRel>,
}

// Remap one (module, type) pair through the package's last publication.
const fn rm_ty(p: &loader::Package, m: ModuleId, t: TypeId) TypeId {
    return p.map_type(m, t);
}

extend Interp {
    /// Rewrite every type the engine retains (values, objects, statics, bindings, the lowered
    /// callee cache) through the package's last publication. Every memo whose keys or values
    /// name a type id is dropped: a module's provisional ids restart after the checkpoint, so a
    /// stale entry could match a different type, not only miss.
    pub(package) fn remap_types(self: &mut Self, p: &loader::Package) {
        // objects past objs_live are dead: obj_new rewrites their slots and types before reuse
        for i in 0..self.objs_live {
            let o = self.objs.get_mut().index_mut(i);
            for s in 0..o.slots.len() {
                let v = o.slots.index_mut(s);
                v.ty = rm_ty(p, v.tm, v.ty);
            }
            // Only the `nargs` live arguments: a reused object keeps stale ones past them.
            for k in 0..o.nargs as usize {
                o.at[k] = rm_ty(p, o.am[k], o.at[k]);
            }
            o.et = rm_ty(p, o.em, o.et);
        }
        for i in 0..self.inst_asserts.len() {
            let r = self.inst_asserts.index_mut(i);
            for k in 0..r.np {
                r.ats[k as usize] = rm_ty(p, r.ams[k as usize], r.ats[k as usize]);
            }
        }
        for i in 0..self.statics.len() {
            let so = self.statics.index_mut(i);
            for k in 0..so.nargs as usize {
                so.at[k] = rm_ty(p, so.am[k], so.at[k]);
            }
            so.ety = rm_ty(p, so.etm, so.ety);
            so.vt = rm_ty(p, so.vm, so.vt);
            for s in 0..so.slots.len() {
                let sl = so.slots.index_mut(s);
                sl.ty = rm_ty(p, sl.tm, sl.ty);
            }
        }
        for i in 0..self.subst.len() {
            let sb = self.subst.index_mut(i);
            sb.at = rm_ty(p, sb.am, sb.at);
        }
        for i in 0..self.rets.len() {
            let v = self.rets.index_mut(i);
            v.ty = rm_ty(p, v.tm, v.ty);
        }
        for i in 0..self.bodies.len() {
            let lw = self.bodies.index_mut(i).deref_mut();
            let m = lw.body.module as usize;
            if m < p.pub_map.len() && p.pub_map.at(m).len() != 0 {
                lw.body.remap_types(p.pub_map.at(m));
            }
        }
        self.call_memo.clear();
        self.bc_progs.clear();
        self.bc_idx.clear();
        self.pa_bc_body = null;
        self.pa_bc_prog = None;
        self.item_memo.clear();
        self.item_aggs.clear();
        self.item_frozen.clear();
        self.item_dead.clear();
        self.item_dead_frames.clear();
        self.ememo.clear();
        // an index list's key holds its substitution's type ids
        self.lane_memo.clear();
        self.lane_rows.truncate(0);
        self.lane_envs.truncate(0);
        self.lane_pool.truncate(0);
        self.lane_fail.clear();
        // A binding-free body's key names only its declaration: those slots stay reachable (their
        // syntax may be released before the next evaluation); a bound one hashes type ids and is
        // re-lowered on demand.
        self.body_ix.clear();
        for i in 0..self.body_plain.len() {
            let pk = self.body_plain[i];
            if pk != PLAIN_NONE {
                self.body_ix.insert(plain_key((pk >> 32) as ModuleId, pk as NodeId), i as u64);
            }
        }
        self.lsvc.reset();
    }
}

pub(package) struct StaticRes {
    pub(package) ok: bool,
    pub(package) root: u32,
}

/// A virtual object: aggregate slots plus the identity the static capture needs (decl, instance
/// args, heap-block element typing, union active member).
// Copy every member of object `src` but its slots onto `dst`.
const fn obj_meta(dst: &mut IObj, src: &IObj) {
    dst.dead = src.dead;
    dst.is_enum = src.is_enum;
    dst.clos = src.clos;
    dst.uactive = src.uactive; // a copied union still holds the member it was written through
    dst.heap = src.heap;
    dst.dm = src.dm;
    dst.dn = src.dn;
    dst.nargs = src.nargs;
    dst.bytes = src.bytes;
    dst.em = src.em;
    dst.et = src.et;
    dst.esz = src.esz;
    dst.am = src.am;
    dst.at = src.at;
}

// Members ordered by alignment: 96 bytes after the vector (90 of members, six tail bytes), and no padding
// but the vector's round-up to 8 (on a 32-bit target).
//
// Storage lifetime: a call's frame and every object allocated while it runs belong to its region
// (`lvl`, the call depth); level 0 is evaluation-wide storage (constant frames, heap blocks, literal
// bytes, item cells). An object stored into an object of a lower level, or returned, moves to that
// level; the rest is released when the call returns. A region object that a pointer outside the
// region names (`esc`) stays as a dead header: a later access through the pointer traps.
/// The extent of an engine's callee cache (`Interp::body_mark`): `release_pass` frees what was
/// cached past it.
pub(package) struct BodyMark {
    pub(package) slots: usize,
    pub(package) boxes: usize,
}

pub(package) struct IObj {
    pub(package) slots: Vector<IVal>,
    pub(package) bytes: u64, // heap blocks: the byte size malloc gave out
    pub(package) esz: u64,
    pub(package) uactive: i32, // union: the member written through; -1 otherwise
    pub(package) dn: NodeId, // struct/enum decl identity (0/NODE_NONE when shapeless)
    pub(package) et: TypeId, // heap blocks: element type once adopted; a vector's lanes: the vector type
    pub(package) at: [TypeId; OBJ_ARGS], // instance arguments, `nargs` of them
    pub(package) dm: ModuleId,
    pub(package) em: ModuleId,
    pub(package) am: [ModuleId; OBJ_ARGS],
    pub(package) dead: u8,
    pub(package) is_enum: u8,
    pub(package) heap: u8,
    pub(package) clos: u8, // closure environment: dm/dn name the closure node, slots hold the captures
    pub(package) item: u8, // item cell (`item_cell`): dm/dn name the item; 1: a constant, slot 0 holds its value; 2: a `static mut`
    pub(package) frame: u8, // a call frame: slots hold the locals
    pub(package) nargs: u8,
    pub(package) lvl: u8, // the region that releases it (0: the evaluation's end)
    pub(package) esc: u8, // a pointer to it was stored where it outlives its region
    pub(package) unchg: u8, // kept storage of a referenced constant, outside the budget (`iso_leave`)
}
// Its members take 90 bytes beside the slot vector: alignment order leaves padding at the end alone.
static_assert(sizeof(IObj) == (sizeof(Vector<IVal>) + 90 + 7) / 8 * 8, "IObj keeps its members in alignment order");

// The budget charge of one object's header, in IVal slots.
const OBJ_SLOTS: u64 = (sizeof(IObj) + sizeof(IVal) - 1) as u64 / sizeof(IVal) as u64;
const DEAD_FREED: u8 = 1; // freed heap block, or a slot of the free list
const DEAD_RETURNED: u8 = 2; // storage of a returned call that a pointer outside it names
const MAX_OBJ_ID: usize = 0xFFFFFFFE; // object ids are 32-bit (IV_PTR packs them)

const fn none() IVal {
    return IVal { kind: IV_NONE, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 };
}

const fn iv_unit() IVal {
    return IVal { kind: IV_UNIT, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 };
}

const fn iv_int(tm: ModuleId, ty: TypeId, v: i64) IVal {
    return IVal { kind: IV_INT, tm: tm, ty: ty, i: v, f: 0.0 };
}

const fn iv_bool(tm: ModuleId, ty: TypeId, v: bool) IVal {
    let mut i: i64 = 0;
    if v {
        i = 1;
    }
    return IVal { kind: IV_BOOL, tm: tm, ty: ty, i: i, f: 0.0 };
}

const fn iv_float(tm: ModuleId, ty: TypeId, v: f64) IVal {
    return IVal { kind: IV_FLOAT, tm: tm, ty: ty, i: 0, f: v };
}

const fn iv_ptr(tm: ModuleId, ty: TypeId, obj: u32, off: u32) IVal {
    return IVal { kind: IV_PTR, tm: tm, ty: ty, i: obj as i64 << 32 | off as i64, f: 0.0 };
}

pub(package) const fn pv_obj(v: IVal) u32 {
    return (v.i >> 32) as u32;
}

pub(package) const fn pv_off(v: IVal) u32 {
    return (v.i & 0xFFFFFFFF) as u32;
}

// One step of a value's hash (`Interp::val_hash`).
const fn vmix(h: u64, v: u64) u64 {
    let x = (h ^ v).wrapping_mul(0x9E3779B97F4A7C15u64);
    return x ^ x >> 31;
}

const fn it_isfinite(x: f64) bool {
    return math::fabs(x) <= F64_MAX;
}

struct OvfRes {
    pub(package) ovf: bool,
    pub(package) v: i64,
}

// non-trapping (wrapping) checked signed arithmetic; ovf = the result overflows i64
const fn add_ovf(a: i64, b: i64) OvfRes {
    let (v, o) = a.overflowing_add(b);
    return OvfRes { ovf: o, v: v };
}

const fn sub_ovf(a: i64, b: i64) OvfRes {
    let (v, o) = a.overflowing_sub(b);
    return OvfRes { ovf: o, v: v };
}

const fn mul_ovf(a: i64, b: i64) OvfRes {
    let (v, o) = a.overflowing_mul(b);
    return OvfRes { ovf: o, v: v };
}

const fn bt_signed(b: BuiltinType) bool {
    return b == BuiltinType::BT_I8 || b == BuiltinType::BT_I16 || b == BuiltinType::BT_I32 || b == BuiltinType::BT_I64 || b == BuiltinType::BT_ISIZE;
}

// The width of builtin `b` in bits; `pw` is the target's pointer width, the width of usize/isize.
const fn bt_bits(b: BuiltinType, pw: i32) i32 {
    if b == BuiltinType::BT_BOOL || b == BuiltinType::BT_CHAR || b == BuiltinType::BT_I8 || b == BuiltinType::BT_U8 {
        return 8;
    }
    if b == BuiltinType::BT_I16 || b == BuiltinType::BT_U16 {
        return 16;
    }
    if b == BuiltinType::BT_I32 || b == BuiltinType::BT_U32 {
        return 32;
    }
    if b == BuiltinType::BT_USIZE || b == BuiltinType::BT_ISIZE {
        return pw;
    }
    return 64;
}

// Wrap `v` to builtin `b`'s width with sign-extension for signed targets.
const fn wrap_to(b: BuiltinType, v: i64, pw: i32) i64 {
    let bits = bt_bits(b, pw);
    if bits == 64 {
        return v;
    }
    let mask = (1u64 << bits as u64) - 1u64;
    let mut u = v as u64 & mask;
    if bt_signed(b) && u >> (bits - 1) as u64 != 0 {
        u = u | ~mask;
    }
    return u as i64;
}

const fn fits(b: BuiltinType, v: i64, pw: i32) bool {
    return wrap_to(b, v, pw) == v;
}

/// The exact value of evaluated integer `v`: a u64 or usize value above i64::MAX is held as negative
/// bits.
pub(package) const fn iv_exact(v: &IVal) i128 {
    let big = v.i < 0 && (v.ty == Ast::builtin(BuiltinType::BT_U64) || v.ty == Ast::builtin(BuiltinType::BT_USIZE));
    return cval_exact(v.i, pick(big, BuiltinType::BT_U64, BuiltinType::BT_I64));
}

const fn bt_unsigned(b: BuiltinType) bool {
    return b == BuiltinType::BT_U8 || b == BuiltinType::BT_U16 || b == BuiltinType::BT_U32 || b == BuiltinType::BT_U64 || b == BuiltinType::BT_USIZE || b == BuiltinType::BT_CHAR;
}

pub(package) struct DblRes {
    pub(package) ok: bool,
    pub(package) v: f64,
}

// Whether C library function `name` gives its result exactly rounded (IEEE 754), so every target's
// gives the same.
const fn libm_exact(name: str) bool {
    return name == "sqrt" || name == "fabs" || name == "floor" || name == "ceil" || name == "trunc" || name == "round" || name == "fmod" || name == "copysign" || name == "fmin" || name == "fmax" || name == "fma";
}

const LIBM1_NAMES: [str<'static>; 26] = [
    "sqrt",
    "cbrt",
    "exp",
    "exp2",
    "expm1",
    "log",
    "log2",
    "log10",
    "log1p",
    "sin",
    "cos",
    "tan",
    "asin",
    "acos",
    "atan",
    "sinh",
    "cosh",
    "tanh",
    "asinh",
    "acosh",
    "atanh",
    "floor",
    "ceil",
    "round",
    "trunc",
    "fabs",
];

const LIBM2_NAMES: [str<'static>; 7] = ["pow", "hypot", "atan2", "fmod", "copysign", "fmin", "fmax"];

const fn libm_idx(names: []str<'static>, name: str) i32 {
    for i in 0..names.len() {
        if names[i] == name {
            return i as i32;
        }
    }
    return -1;
}

pub(package) const fn libm1(name: str, x: f64) DblRes {
    let k = libm_idx(LIBM1_NAMES[0..26], name);
    if k < 0 {
        return DblRes { ok: false, v: 0.0 };
    }
    let v = switch k {
        0 => math::sqrt(x),
        1 => math::cbrt(x),
        2 => math::exp(x),
        3 => math::exp2(x),
        4 => math::expm1(x),
        5 => math::log(x),
        6 => math::log2(x),
        7 => math::log10(x),
        8 => math::log1p(x),
        9 => math::sin(x),
        10 => math::cos(x),
        11 => math::tan(x),
        12 => math::asin(x),
        13 => math::acos(x),
        14 => math::atan(x),
        15 => math::sinh(x),
        16 => math::cosh(x),
        17 => math::tanh(x),
        18 => math::asinh(x),
        19 => math::acosh(x),
        20 => math::atanh(x),
        21 => math::floor(x),
        22 => math::ceil(x),
        23 => math::round(x),
        24 => math::trunc(x),
        _ => math::fabs(x),
    };
    return DblRes { ok: true, v: v };
}

const fn ieee_fminmax(x: f64, y: f64, is_min: bool) f64 {
    if x != x && y != y {
        return f64_from_bits(x.to_bits() | 1u64 << 51);
    }
    if x != x {
        return y;
    }
    if y != y {
        return x;
    }
    if x == 0.0 && y == 0.0 {
        let xn = x.to_bits() >> 63 != 0;
        return if is_min {
            pick(xn, x, y)
        } else {
            pick(xn, y, x)
        };
    }
    return if is_min {
        pick(x < y, x, y)
    } else {
        pick(x > y, x, y)
    };
}

const fn ieee_fminmaxf(x: f32, y: f32, is_min: bool) f32 {
    if x != x && y != y {
        return f32_from_bits(x.to_bits() | 1u32 << 22);
    }
    if x != x {
        return y;
    }
    if y != y {
        return x;
    }
    if x == 0.0f32 && y == 0.0f32 {
        let xn = x.to_bits() >> 31 != 0;
        return if is_min {
            pick(xn, x, y)
        } else {
            pick(xn, y, x)
        };
    }
    return if is_min {
        pick(x < y, x, y)
    } else {
        pick(x > y, x, y)
    };
}

pub(package) const fn libm2(name: str, x: f64, y: f64) DblRes {
    let k = libm_idx(LIBM2_NAMES[0..7], name);
    if k < 0 {
        return DblRes { ok: false, v: 0.0 };
    }
    let v = switch k {
        0 => math::pow(x, y),
        1 => math::hypot(x, y),
        2 => math::atan2(x, y),
        3 => math::fmod(x, y),
        4 => math::copysign(x, y),
        5 => ieee_fminmax(x, y, true),
        _ => ieee_fminmax(x, y, false),
    };
    return DblRes { ok: true, v: v };
}

// libm1 over the f32 function of the same name (`sqrtf` for "sqrt"): the f64 result narrowed to
// f32 can differ from the f32 function the program calls.
pub(package) const fn libm1f(name: str, x: f32) DblRes {
    let k = libm_idx(LIBM1_NAMES[0..26], name);
    if k < 0 {
        return DblRes { ok: false, v: 0.0 };
    }
    let v = switch k {
        0 => math::sqrtf(x),
        1 => math::cbrtf(x),
        2 => math::expf(x),
        3 => math::exp2f(x),
        4 => math::expm1f(x),
        5 => math::logf(x),
        6 => math::log2f(x),
        7 => math::log10f(x),
        8 => math::log1pf(x),
        9 => math::sinf(x),
        10 => math::cosf(x),
        11 => math::tanf(x),
        12 => math::asinf(x),
        13 => math::acosf(x),
        14 => math::atanf(x),
        15 => math::sinhf(x),
        16 => math::coshf(x),
        17 => math::tanhf(x),
        18 => math::asinhf(x),
        19 => math::acoshf(x),
        20 => math::atanhf(x),
        21 => math::floorf(x),
        22 => math::ceilf(x),
        23 => math::roundf(x),
        24 => math::truncf(x),
        _ => math::fabsf(x),
    };
    return DblRes { ok: true, v: v };
}

// libm2 over the f32 function of the same name.
pub(package) const fn libm2f(name: str, x: f32, y: f32) DblRes {
    let k = libm_idx(LIBM2_NAMES[0..7], name);
    if k < 0 {
        return DblRes { ok: false, v: 0.0 };
    }
    let v = switch k {
        0 => math::powf(x, y),
        1 => math::hypotf(x, y),
        2 => math::atan2f(x, y),
        3 => math::fmodf(x, y),
        4 => math::copysignf(x, y),
        5 => ieee_fminmaxf(x, y, true),
        _ => ieee_fminmaxf(x, y, false),
    };
    return DblRes { ok: true, v: v };
}

/// A concrete call's instance of generic function `f` whose body holds a static_assert: its own
/// parameters `prm[0..np]` bound to `(ams[k], ats[k])`. The driver evaluates the asserts once every
/// module is typed (`Interp::defer_inst_assert`).
pub(package) struct InstAssert {
    pub(package) f: DefId,
    pub(package) np: u8,
    pub(package) prm: [NodeId; 8],
    pub(package) ams: [ModuleId; 8],
    pub(package) ats: [TypeId; 8],
}

extend InstAssert as PlainPersist {}

/// A recorded failed fold (deduped per node); the driver renders these after emission.
pub(package) struct IFoldErr {
    pub(package) m: ModuleId,
    pub(package) id: NodeId,
    pub(package) span: tok::Span, // the call's span, recorded while its syntax is live
    pub(package) kind: u8,
    pub(package) detail: String,
}

/// A declaration's view shape (`view_of`: kind, `p`, `l`) and the ordinals of its fields named
/// `ptr` and `len` (`fp`, `fl`; -1 = absent).
// The decls and types every `type_info` object builder reads: str (strm, strn, sty), Slice (slm,
// sln), TypeTag (kty), and MetaInfo (its type, `kind` type, slice type and element size), all in
// TypeInfo's module `tim`.
struct TiCx {
    pub(package) tim: ModuleId,
    pub(package) strm: ModuleId,
    pub(package) strn: NodeId,
    pub(package) slm: ModuleId,
    pub(package) sln: NodeId,
    pub(package) sty: TypeId,
    pub(package) kty: TypeId,
    pub(package) mety: TypeId,
    pub(package) mkty: TypeId,
    pub(package) mty: TypeId,
    pub(package) mesz: u64,
    pub(package) aety: TypeId,
    pub(package) aty: TypeId,
    pub(package) aesz: u64,
}

/// A scalar of a folded value (`eval_leaves`): an integer, a `bool`, a float's f64 bits, or a
/// `str`'s bytes (start << 32 | length).
pub(package) struct Leaf {
    pub(package) kind: u8,
    pub(package) v: i64,
}

pub(package) const LF_INT: u8 = 0;
pub(package) const LF_BOOL: u8 = 1;
pub(package) const LF_FLOAT: u8 = 2;
pub(package) const LF_BYTES: u8 = 3;
/// The most leaves a folded call's value has: a larger one costs more code than the call.
pub(package) const FOLD_LEAVES: usize = 256;

pub(package) struct FoldRow {
    pub(package) leaves: Vector<Leaf>,
    pub(package) bytes: Vector<u8>,
}

pub(package) struct DeclView {
    pub(package) p: i32,
    pub(package) l: i32,
    pub(package) fp: i32,
    pub(package) fl: i32,
    pub(package) kind: u8,
}

// The most call memo rows whose table an evaluation's reset keeps; a larger table is dropped.
const MEMO_KEEP_ROWS: usize = 4096;

/// One memoized scalar call: the callee, its arguments (`n` values at `a0` of the memo's pool)
/// and its result.
pub(package) struct MemoRow {
    pub(package) a0: u32,
    pub(package) n: u32,
    pub(package) fm: ModuleId,
    pub(package) fnode: NodeId,
    pub(package) v: IVal,
}

/// Scalar call results keyed by callee and exact argument values. The hash only selects a row; a
/// hit compares every stored input, so a hash collision is a miss, never a wrong value. The memo
/// lives for one evaluation (`eval_reset`, `iso_enter`): a hit skips the steps and memory of the
/// call, so a memo shared with another constant's evaluation would make one constant's budget
/// depend on which constants ran before it.
pub(package) struct CallMemo {
    pub(package) ix: Map<u64, u32>,
    pub(package) rows: Vector<MemoRow>,
    pub(package) args: Vector<IVal>,
}

/// find_method memo key: the callee (module << 32 | fn) and the receiver with the calling scope
/// (scope << 48 | rdm << 32 | rdn for a nominal receiver; scope << 48 | builtin << 32 | NODE_NONE
/// for a builtin one).
pub(package) struct MKey {
    pub(package) callee: u64,
    pub(package) recv: u64,
}

extend MKey as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(
            le_u64((self.callee ^ self.recv.wrapping_mul(1099511628211u64)).wrapping_mul(1099511628211u64)),
        );
    }

    lemma hash_equiv(a: &Self, b: &Self) {}

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        let x = (self.callee ^ self.recv.wrapping_mul(1099511628211u64)).wrapping_mul(1099511628211u64);
        after_one(&*h, le_u64(x));
        h.write_u64(x);
    }
}

extend MKey as Eq {
    pub fn eq(self: &Self, other: &Self) bool {
        return self.callee == other.callee && self.recv == other.recv;
    }
}

// The kinds of a nested evaluation an attempt stops at (`DTask`): a referenced constant, a fold
// (`eval_g`), an index list (`eval_lanes`).
const DT_ITEM: u8 = 0;
const DT_FOLD: u8 = 1;
const DT_LANES: u8 = 2;

// A nested evaluation an attempt stopped at (`defer_deep`), identified by `id`: the kind in bits
// 62 and 63 over a constant's item key (module << 32 | node), a fold's `ememo` key (the same
// form), or an index list's row in `lane_rows`.
pub(package) struct DTask {
    pub(package) kind: u8,
    pub(package) id: u64,
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
}

// The exact identity of a `DTask` of `kind` keyed by `key`: a module id is 16 bits, so a key
// never reaches bit 62.
const fn dtask_id(kind: u8, key: u64) u64 {
    return kind as u64 << 62 | key;
}

// The whole key of a `body_of` slot: module << 32 | fn node, and its bindings
// (`body_binds[b0..b0 + bn]`).
pub(package) struct BodyKey {
    pub(package) def: u64,
    pub(package) b0: u32,
    pub(package) bn: u32,
}

/// An index list `eval_lanes` evaluated: its whole key (module, node, the substitution at
/// `lane_envs[e0..e0 + en]`) and, once it evaluated, its lanes (`lane_pool[v0..v0 + vn]`).
pub(package) struct LaneRow {
    pub(package) m: ModuleId,
    pub(package) id: NodeId,
    pub(package) e0: u32,
    pub(package) en: u32,
    pub(package) v0: u32,
    pub(package) vn: u32,
    pub(package) ok: bool,
}

// The outermost nested evaluation's state across its attempts (`defer_enter`): the trap before it,
// and the stopped evaluations already settled.
struct DSave {
    pub(package) trap: str<'static>,
    pub(package) kind: u8,
    pub(package) steps: u32,
    pub(package) nframes: u8,
    pub(package) span: tok::Span,
    pub(package) tcf: bool,
    pub(package) done: Set<u64>,
}

// The budgets and the call memo of the evaluation an isolated one (`iso_enter`) interrupts.
struct Iso {
    pub(package) steps: u32,
    pub(package) nframes: u32,
    pub(package) fstack: [DefId; 48],
    pub(package) lvl: u8,
    pub(package) live: u64,
    pub(package) a0: usize,
    pub(package) inst_n: u32,
    pub(package) untrapped: bool, // no trap was set: one the isolated evaluation sets is its own
    pub(package) tcf: bool,
    pub(package) memo: CallMemo,
}

struct BlanketExt {
    ext: DefId,
    iface: DefId,
    bp: i32,
}

pub(package) struct Interp {
    pub(package) pkg: *const loader::Package,
    pub(package) steps: u32,
    pub(package) max_steps: u32,
    pub(package) max_slots: u64,
    // The build's budgets (`interp_master`; 0: none), which `eval_reset` gives the program's
    // evaluations: a step count and a byte count.
    pub(package) build_steps: u32,
    pub(package) build_mem: u64,
    // The objects, in a cell: `obj_ptr` gives one to change through the shared interpreter.
    pub(package) objs: UnsafeCell<Vector<IObj>>,
    pub(package) objs_live: usize, // ids in use: live, dead, or on `free_ids`
    pub(package) live_slots: u64, // the budget's charge: slots and headers (`OBJ_SLOTS`) of every charged object
    pub(package) free_ids: Vector<u32>, // released ids `obj_new` reuses
    pub(package) alog: Vector<u32>, // every allocated id not on `free_ids`, in allocation order (regions and rollbacks scan its tail)
    pub(package) lvl: u8, // the region new objects belong to
    pub(package) ndepth: u32, // native nesting levels: constants, instances and calls being evaluated
    pub(package) inst_n: u32, // generic constant instances nested inside the current constant's evaluation
    pub(package) defer_base: i64, // `ndepth` at the outermost nested evaluation (`item_defer`); -1 = none
    pub(package) deferred: bool, // the current attempt stopped at `defer_task`, an evaluation nested too deep
    pub(package) defer_task: DTask,
    // Unchecked constants cached for the current `defer_enter` retry loop only; evicted at `defer_leave`.
    pub(package) defer_ephem: Vector<u64>,
    // High-water mark in `item_frozen` that must survive `defer_leave` (initial length and any clean
    // aggregate frozen during the retry loop); trailing ephemeral frozen objects past it are truncated.
    pub(package) defer_frozen_keep: usize,
    pub(package) fold_fail: Set<u64>, // this evaluation's nested folds that failed (`ememo` keys)
    pub(package) lane_fail: Map<u64, u8>, // this evaluation's nested index lists that failed (`lane_rows` rows): their status
    pub(package) esc_work: Vector<u32>, // `esc_to` scratch
    pub(package) esc_ptrs: Vector<u32>,
    pub(package) slot_cap: u64, // slot capacity the object store holds, live and retained
    pub(package) zcell: u32, // the one-slot object every zero-sized place behind a sentinel pointer resolves to; 0 = none yet
    pub(package) failed: bool,
    /// `probe_test`: the run stopped at an extern function the interpreter does not model.
    pub(package) ffi: bool,
    // `read_place`/`write_place` admit a scalar union member other than the active one (`pun_ok`);
    // `resolve_place` then reports the member asked for (`pun_slot`, -1 for none) and resolves to the
    // active one.
    pub(package) pun_ok: bool,
    pub(package) pun_slot: i64,
    // The object a place's last projection dereferences through its handle (`*self` of an aggregate):
    // `write_place` replaces that object's contents, which every alias of it names. 0 for none.
    pub(package) deref_obj: u32,
    pub(package) trap: str<'static>,
    pub(package) trap_kind: u8,
    pub(package) trap_steps: u32,
    pub(package) trap_depth: u32, // the constants being evaluated (`item_active`) when the trap was set
    pub(package) nframes: u32,
    pub(package) fstack: [DefId; 48],
    pub(package) trap_nframes: u8,
    pub(package) trap_stack: [DefId; 48],
    pub(package) lsvc: lay::Svc,
    pub(package) csteps: Vector<ConstStep>, // `steps_fail` scratch
    pub(package) bodies: Vector<Box<irl::Lowerer>>, // lowered callee cache (boxed: nested calls grow it)
    pub(package) body_keys: Vector<u64>, // the body_of key hash of each slot
    pub(package) body_plain: Vector<u64>, // module << 32 | fn node of a binding-free slot, else PLAIN_NONE
    pub(package) body_ix: Map<u64, u64>, // bkey -> body_ptr slot (the linear key scan was O(n^2) over a sweep)
    pub(package) body_def: Vector<BodyKey>, // the whole key of each slot: a hit of `body_ix` compares it
    pub(package) body_binds: Vector<ISub>, // the `BodyKey` bindings
    /// Per body_keys slot, where the lowering lives: `BODY_KEPT | k` = slot k of the keep view,
    /// otherwise an index into `bodies`.
    pub(package) body_slot: Vector<u64>,
    /// The borrow checker's kept lowerings, readable between borrow checking and emission (null
    /// otherwise): a non-generic body found there executes in place, with no lowering and no box.
    /// A per-task engine copies the pointer without counting as a viewer (the master counts).
    pub(package) keep_view: *mut irl::Keep,
    /// While set, a kept hit becomes an owned compact copy in `bodies` instead of a view slot: the
    /// view closes before emission and the released syntax cannot lower the body again.
    pub(package) copy_kept: bool,
    /// An engine whose binding-free lowerings this one reads on a miss (the emission's
    /// materialization engine over the driver's, whose cache the pre-release constant pass filled
    /// while the body syntax was live); null = none.
    pub(package) parent: *const Interp,
    // Body-lookup counters (SC_CEMIT_STATS reports them): every body_of miss of the slot index,
    // how many the keep view served, how many lowered fresh (and so retained a box), and of those
    // how many were generic instances (a substitution env) or bodies the keep never held.
    pub(package) st_lookups: u64,
    pub(package) st_kept_hits: u64,
    pub(package) st_fresh: u64,
    pub(package) st_fresh_generic: u64,
    pub(package) st_fresh_miss: u64,
    pub(package) cont_memo: Map<u64, u64>, // (m << 32 | fn) -> kind << 32 | container: called per interpreted call
    pub(package) method_memo: Map<MKey, u64>, // find_method results (module << 32 | node) once every module is typed
    pub(package) conf_memo: Map<MKey, u64>, // conf_ext_scan results per (interface, declaration) once every module is typed: start << 32 | count in `conf_pool`
    pub(package) conf_pool: Vector<DefId>,
    // Every extend with an interface and a target, per interface (module << 32 | node), in module and
    // item order: start << 32 | count in `ext_pool`. Built on demand (`ensure_ext_index`), keyed on
    // `(modules.len() << 32) | gen_synth_items.len()`.
    pub(package) ext_ix: Map<u64, u64>,
    pub(package) ext_pool: Vector<DefId>,
    ext_ver: u64,
    blanket_exts: Vector<BlanketExt>,
    // `std::rt::libm`'s exports (a target whose C library comes from std): the symbol's hash -> its
    // function. Built on first use (`libm_def`).
    pub(package) libm_ix: Map<u64, u32>,
    pub(package) libm_built: bool,
    pub(package) call_memo: CallMemo,
    pub(package) item_memo: Map<u64, IVal>, // referenced-const values (scalar only), keyed module << 32 | node
    pub(package) item_active: Vector<u64>, // consts being evaluated right now: a re-entry is a cycle
    pub(package) item_seen: Set<u64>, // consts `prefetch_items` queued during this evaluation
    pub(package) item_fail: Map<u64, ItemFail>, // consts `prefetch_items` saw fail during this evaluation
    pub(package) item_fail_frames: Vector<DefId>, // the ItemFail frame suffixes
    pub(package) item_objs: Map<u64, IVal>, // aggregate values `prefetch_items` built during this evaluation
    pub(package) item_aggs: Map<u64, IVal>, // referenced-const aggregates without pointers, frozen in `item_frozen`
    pub(package) item_frozen: Vector<IObj>, // the objects of `item_aggs`: an IV_OBJ there is a 0-based index
    pub(package) item_dead: Map<u64, ItemFail>, // referenced consts that failed with a trap no budget caused
    pub(package) item_dead_frames: Vector<DefId>, // the item_dead frame suffixes
    pub(package) item_cells: Map<u64, u32>, // this evaluation's item cells (`item_cell`), keyed module << 32 | node
    pub(package) rets: Vector<IVal>, // the last finished frame's return slots (multi-return call writes)
    pub(package) argpool: Vector<Vector<IVal>>, // argument vectors of finished calls, reused by `call`
    pub(package) ufree: Set<u64>, // (module << 32 | decl) of every type with a user free method (folding such values is refused)
    pub(package) ufree_built: bool,
    pub(package) subst: Vector<ISub>, // generic bindings, all frames; [sub_base, len) is the active window
    pub(package) sub_base: usize,
    pub(package) view_memo: Map<u64, DeclView>, // (m << 32 | decl) -> decl_view
    pub(package) lane_memo: Map<u64, u32>, // an index list's key hash -> its row in `lane_rows` (`lane_row`)
    pub(package) fold_memo: Map<u64, i64>, // a folded call's module << 32 | node -> its row in `fold_rows`, -1 for none
    pub(package) fold_rows: Vector<FoldRow>,
    pub(package) lane_rows: Vector<LaneRow>,
    pub(package) lane_envs: Vector<irl::LSub>, // the `LaneRow` substitutions
    pub(package) lane_pool: Vector<u64>, // the `LaneRow` lists
    pub(package) statics: Vector<StaticObj>, // captured static data groups, appended per constant
    pub(package) all_typed: bool, // silent const-fn failures promote to definite traps only once true
    pub(package) record_folds: bool, // failed folds with promotable traps record into fold_errs
    pub(package) record_pause: u32, // >0 suppresses recording (a `const fn` call's speculative fold)
    pub(package) trap_in_constfn: bool,
    pub(package) item_unseen: bool, // true if an evaluation read an unchecked constant (`visible_node` false)
    used_has_probe: bool, // true if an evaluation called sc_has_i128/f128/f16 (runtime fold differs)
    // Cached fast-path classification for `std::core` integer methods and runtime wrapping/bit externs,
    // keyed `module << 32 | fn_node`, value `FO_* | (BuiltinType << 8)`.
    fast_ops: Map<u64, u16>,
    // Compiled bytecode VM programs and parallel slot index (`>= 0`: index in `bc_progs`, `-1`: 0 hits,
    // `-2`: 1 hit, `-3`: ineligible). Cleared on `remap_types`, `keep_view_clear`, and `release_pass`.
    bc_progs: Vector<Box<vm::BcProg>>,
    bc_idx: Vector<i32>,
    bc_tab: vm::OpTab,
    // Single-entry compiled bytecode program for the active `@prove_exhaustive` body (`prove_run`).
    pa_bc_body: *const ir::CoreBody,
    pa_bc_owner: DefId,
    pa_bc_prog: Option<Box<vm::BcProg>>,
    // Per-reader dedup of `note_body_edge` so looped calls to one callee resolve `item_of` once.
    edge_item: loader::ItemId,
    edge_last: u64,
    edge_seen: Set<u64>,
    // Engine serialization for parallel stages: off = single-threaded. Task-aware (waiters PARK --
    // a raw mutex here deadlocks under safepoint preemption) and reentrant by task token -- the
    // interpreter re-enters its own facade while lowering callee bodies.
    pub(package) elock_on: bool,
    /// The reader: the item whose check requested the current evaluation (`set_reader`, under
    /// the engine lock) and the components it depends on (the checker's `gitems::Reach`). A body or a
    /// checked type of an item the reader cannot see (`gitems::visible`) is refused, whatever a
    /// worker has done with it. ITEM_NONE (every stage after the type check) sees everything.
    pub(package) cur_item: loader::ItemId,
    pub(package) cur_fn: DefId,
    pub(package) reach: *mut gitems::Reach,
    pub(package) elock_sem: psy::Semaphore,
    pub(package) elock_state: UnsafeCell<u64>,
    pub(package) elock_owner: usize,
    pub(package) elock_depth: u32,
    pub(package) wl_own: i64, // the module whose write lock the engine lock's holder released to wait (-1: none)
    pub(package) lint_on: bool, // lint_body tracking: record the executing top-frame statement span
    pub(package) top_span: tok::Span,
    pub(package) trap_span: tok::Span, // top-frame span snapshotted at first trap
    pub(package) in_run: u32, // frames currently executing (re-entrant lowering must not re-fold)
    pub(package) ev_depth: u32, // facade eval nesting
    pub(package) fold_errs: Vector<IFoldErr>,
    pub(package) fold_seen: Set<u64>, // (module << 32 | node) of every `fold_errs` record
    pub(package) ememo: Map<u64, IVal>, // expression fold memo keyed module << 32 | node
    pub(package) dbuf: String, // trap_detail's rendering buffer (the returned str views it)
    // The texts of traps that name their operands, kept for the engine's life: the failure memos
    // copy a trap's `str`, and a text is never freed or rewritten while the engine lives.
    pub(package) trap_texts: Vector<String>,
    pub(package) sref: Map<u64, i64>, // eval_static memo: -1 definite failure, >0 root+1 (retryable absent)
    // The roots (module << 32 | node) of top-level evaluations that completed while no keep view was
    // open: every plain callee they reach is a box of this engine's own, so the constant pass before
    // emission need not run them again. Node keys only: no publication changes them.
    pub(package) whole: Set<u64>,
    // The zero-argument functions (module << 32 | fn) a call of returned from: a run is deterministic,
    // so the always-panics probe of one finds no panic (`lint_body`).
    pub(package) ran0: Set<u64>,
    pub(package) fx: Vector<Vector<u8>>, // shallow effect verdicts per (module, fn node)
    pub(package) fxd: Vector<Vector<u8>>, // deep (all-paths) effect verdicts
    pub(package) fx_no: Map<u64, FxNo<'static>>, // (m << 32 | fn) -> first disqualifying site of its last shallow scan
    pub(package) fx_depth: u32,
    pub(package) pending: Vector<u64>, // deferred static_assert conditions (strict << 63 | module << 32 | node)
    pub(package) pending_consts: Vector<u64>, // deferred const decls
    pub(package) pending_strict: Vector<bool>, // per deferred const: a silent failure is an error too
    pub(package) inst_asserts: Vector<InstAssert>, // per-instance static_assert evaluations concrete calls ask for
    pub(package) inst_asserts_failed: bool, // the instance graph's check reported a failure (driver `graph_inst_asserts`)
    // The driver's per-instance checks (`cemit_inst_asserts`): per module, its static_asserts once
    // `sa_built` lists them; the instances whose asserts all decided, keyed by the evaluation's inputs.
    pub(package) sa_list: Vector<Vector<NodeId>>,
    pub(package) sa_built: Vector<bool>,
    pub(package) sa_done: Set<u64>,
    /// Body-syntax demand per module, for the LSP's release of closed documents' bodies: the
    /// modules whose bodies this engine needed but refused (released, or not typed yet in the
    /// running pass: `body_missing`), and the refusal count (`body_miss_n`) an analysis pass
    /// samples per module to find the demanders it must run again.
    pub(package) body_missing: Vector<bool>,
    pub(package) body_miss_n: u64,
    /// The master engine records dynamic item edges into the package index (`note_dyn_edge`);
    /// a per-task engine leaves it off.
    pub(package) dyn_rec: bool,
    /// The list each function with a body in the body arena or past the declarations whose body this
    /// engine runs goes to, once per site (`note_read`; `Package.ce_reads`, `read_site`): an engine whose
    /// results reach the code; null for the others (the always-panics probes, whose results are errors).
    pub(package) reads: *mut Vector<u64>,
    /// The list each constant item value this engine computes goes to with its hash (`Package.ce_vals`,
    /// `val_note`); set with `reads`.
    pub(package) vals: *mut Vector<u64>,
    /// The list the reads of evaluations of nodes inside a function's body go to, with the function
    /// (`Package.ce_breads`, `note_key`); set with `reads`.
    pub(package) breads: *mut Vector<u64>,
    breads_seen: Set<u64>,
    // The module of the evaluation running (`eval_reset`): the site of a read outside a memoized value;
    // with RD_VAL when the evaluation is a constant item's value (`eval_const_in`).
    entry_site: u32,
    // The module of each memoized value computing (`rd_enter`), innermost last, with RD_VAL for a
    // constant item's value.
    rd_sites: Vector<u32>,
    // Per `rd_sites` entry, the function (`module << 32 | node`) whose body holds the node evaluating, when
    // RD_BODY (`owner_fn`).
    rd_owner: Vector<u64>,
    // Per initializer of a constant item, as `module << 32 | node`, the item's (`init_of`), for the modules
    // in `cinit_mods`.
    cinit: Map<u64, u64>,
    cinit_mods: Set<u32>,
    reads_seen: Set<u64>,
    reads_last: u64, // the last key `note_read` saw: a loop's calls of one function look it up once
    reads_ba: Map<u64, bool>, // per function key, whether its body lives in the body arena
    // While a memoized value computes (`rd_enter`, `rd_leave`), the functions its run reads (`rd_log`
    // from the computation's mark on); `rdeps` keeps each memo key's, which a hit reads again
    // (`note_deps`): the value's functions count wherever the memo answers.
    rd_log: Vector<u64>,
    rd_cap: u32,
    rdeps: Map<u64, Vector<u64>>,
    /// Set when a lowering this engine needed stopped at a node the checker rejected: the
    /// failure is that error's, already reported. The checker clears it before an evaluation.
    pub(package) err_refused: bool,
    // Every statement and terminator run, never reset: one failure's frames all see the same count.
    pub(package) ticks: u64,
    // The innermost operation of the last silent failure, at `unsup_ticks`: the statement's rvalue
    // kind, or the terminator kind (`unsup_term`) and a call's target, and where it is written.
    pub(package) unsup_ticks: u64,
    pub(package) unsup_rv: u8,
    pub(package) unsup_term: u8,
    pub(package) unsup_callee: DefId,
    pub(package) unsup_m: ModuleId,
    pub(package) unsup_span: tok::Span,
    // Each module's line ends (`diag::line_starts_of`), built once: a const-fn failure names its
    // line, and the always-panics probes fail many times over.
    pub(package) line_tabs: Map<ModuleId, Vector<u32>>,
    // The first failed assertion of a `prove_run` (`pa_set`), outside a constant's evaluation: the
    // contract kind of its check (`CT_*`, or PA_PLAIN for another assertion) and clause, the
    // function whose body holds it, its frame depth (1: the body run), its span, and the top
    // frame's statement then.
    pub(package) pa_on: bool,
    pub(package) pa_set: bool,
    pub(package) pa_kind: u32,
    pub(package) pa_clause: u32,
    pub(package) pa_owner: DefId,
    pub(package) pa_depth: u32,
    pub(package) pa_span: tok::Span,
    pub(package) pa_top: tok::Span,
    // The objects a prove run made for its by-reference arguments (`prove_run`).
    pa_refs: Vector<u32>,
    pa_args: Vector<IVal>,
}

pub(package) fn interp_new(pkg: *const loader::Package) Interp {
    return Interp {
        pkg: pkg,
        max_steps: IT_DEFAULT_STEPS,
        max_slots: IT_DEFAULT_SLOTS,
        objs: UnsafeCell::<Vector<IObj>>::new(Vector::<IObj>::new()),
        defer_base: -1,
        defer_task: DTask { kind: DT_ITEM, id: 0, m: 0, node: NODE_NONE },
        pun_slot: -1,
        trap_kind: IT_TRAP_NONE,
        lsvc: lay::Svc::new(pkg),
        ext_ver: u64::MAX,
        call_memo: CallMemo::new(),
        bc_tab: vm_dispatch_tab(),
        pa_bc_owner: DefId { module: 0, node: NODE_NONE },
        pa_bc_prog: None,
        cur_item: loader::ITEM_NONE,
        cur_fn: DefId { module: 0, node: NODE_NONE },
        edge_item: loader::ITEM_NONE,
        edge_last: u64::MAX,
        elock_sem: psy::Semaphore::new(0),
        elock_state: UnsafeCell::<u64>::new(0),
        wl_own: -1,
        top_span: tok::Span { start: 0, end: 0 },
        trap_span: tok::Span { start: 0, end: 0 },
        reads_last: u64::MAX,
        entry_site: loader::CE_SITE_NONE,
        unsup_rv: 0xFF,
        unsup_term: 0xFF,
        unsup_callee: DefId { module: 0, node: NODE_NONE },
        unsup_span: tok::Span { start: 0, end: 0 },
        pa_kind: PA_PLAIN,
        pa_owner: DefId { module: 0, node: NODE_NONE },
        pa_span: tok::Span { start: 0, end: 0 },
        pa_top: tok::Span { start: 0, end: 0 },
    };
}

/// The master engine of a package build: it records the index's dynamic item edges, and a nonzero
/// `steps` or `mem` (bytes) replaces the default step or memory budget of the program's evaluations.
pub(package) fn interp_master(pkg: *const loader::Package, steps: u32, mem: u64) Interp {
    let mut e = interp_new(pkg);
    e.dyn_rec = true;
    e.reads = unsafe (*pkg).ce_reads.get();
    e.vals = unsafe (*pkg).ce_vals.get();
    e.breads = unsafe (*pkg).ce_breads.get();
    e.build_steps = steps;
    e.build_mem = mem;
    return e;
}

// The type node of field ordinal `ord` of aggregate `dn` (a tuple member is its own type node);
// NODE_NONE when out of range.
fn field_type_node(a: &Ast, dn: NodeId, ord: u32) NodeId {
    let agg = a.ext_agg(dn);
    let mut oi: u32 = 0;
    for i in 0..agg.members.len {
        let fid = a.list(agg.members)[i as usize];
        if !agg.is_tuple && a.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        if oi == ord {
            return a.member_type_node(fid, agg.is_tuple);
        }
        oi += 1;
    }
    return NODE_NONE;
}

// The ordinal of generic parameter `p` among the first `nargs` parameters of aggregate `dn`; -1
// when absent.
fn gen_index(a: &Ast, dn: NodeId, nargs: u8, p: NodeId) i32 {
    let gens = a.ext(dn).aggregate.generics;
    let mut gi: u32 = 0;
    while gi < gens.len && gi < nargs as u32 {
        if a.list(gens)[gi as usize] == p {
            return gi as i32;
        }
        gi += 1;
    }
    return -1;
}

// Whether `list` binds every generic parameter `gens` (listed through `xa`) of an extend of module `xm`
// whose target type is `pat`.
fn ext_all_bound(list: &Vector<ISub>, xa: &Ast, xm: ModuleId, ext: NodeId, pat: TypeId) bool {
    let gens = xa.ext(ext).extend_def.generics;
    // The parameters only the interface's arguments name: the conformance search solves them.
    let free = pick(pat == TYPE_NONE, 0u64, ext_free_params(xa, pat, xa, xm, ext));
    let gids = xa.list(gens);
    for j in 0..gens.len {
        let mut bound = j < 64 && (free >> j as u64 & 1u64) != 0;
        for k in 0..list.len() {
            if list.at(k).pmod == xm && list.at(k).pnode == gids[j as usize] {
                bound = true;
            }
        }
        if !bound {
            return false;
        }
    }
    return true;
}

// "_<k>" into `buf` (32 bytes): the field names a tuple's members answer to.
const fn ti_tuple_name<'a>(buf: *mut u8, k: u32) str<'a> {
    unsafe buf[0] = 95;
    let mut n: usize = 1;
    let mut digits: [u8; 16] = [0; 16];
    let mut v = k;
    let mut nd: usize = 0;
    do {
        digits[nd] = 48 + (v % 10) as u8;
        nd += 1;
        v = v / 10;
    } while v != 0;
    while nd > 0 {
        nd -= 1;
        unsafe buf[n] = unsafe digits[nd];
        n += 1;
    }
    return unsafe str::from_raw(buf, n);
}

// Whether node `n` of module `m` is a closure in a pinned body past the declarations (`Ast::past_decls`).
fn closure_past_decls(p: &loader::Package, m: ModuleId, n: NodeId) bool {
    if (n & NODE_BODY) != 0 || m as usize >= p.modules.len() || !p.modules.at(m as usize).has_ast {
        return false;
    }
    let a = p.module_ast_const(m);
    return a.past_decls(n) && a.valid(n) && a.at_const(n).kind != NodeKind::NODE_FUNCTION;
}

extend Interp {
    /// Evaluate `cnode` through a REUSED interpreter: the per-evaluation state resets while the
    /// lowered-callee cache and the referenced-constant memos persist -- one interpreter serves a
    /// whole emission pass.
    pub(package) fn eval_const_in(self: &mut Self, m: ModuleId, cnode: NodeId) IVal {
        self.eval_reset(m);
        self.entry_site = m as u32 | RD_VAL;
        self.subst.truncate(0);
        self.sub_base = 0;
        let mut lw = self.lowerer(m, cnode);
        let mut r = none();
        if lw.lower_const(cnode) {
            let args = Vector::<IVal>::new();
            r = self.run(&lw.body, &args);
        } else {
            self.failed = true;
        }
        self.val_note(m as u64 << 32 | cnode as u64, r, !self.failed && !self.deferred);
        return r;
    }

    /// Clear the per-evaluation state of an evaluation of module `m`: the step count, the trap, the
    /// frames, the call memo, and the object store. The dead objects keep their slot storage for reuse
    /// while it totals at most IT_RETAIN_SLOTS. A build's budget applies to the program's evaluations;
    /// std's have the default: the build's bound the program's constants, not std's.
    fn eval_reset(self: &mut Self, m: ModuleId) {
        // Each caller starts an evaluation of its own, outside any other (`ev_depth`, `in_run`).
        self.entry_site = m;
        self.reads_last = u64::MAX;
        if self.build_steps != 0 || self.build_mem != 0 {
            let in_std = self.p().in_std(m as usize);
            if self.build_steps != 0 {
                self.max_steps = pick(in_std, IT_DEFAULT_STEPS, self.build_steps);
            }
            if self.build_mem != 0 {
                self.max_slots = pick(in_std, IT_DEFAULT_SLOTS, self.build_mem / sizeof(IVal) as u64);
            }
        }
        if self.slot_cap > IT_RETAIN_SLOTS {
            self.objs.get_mut().clear();
            self.slot_cap = 0;
        }
        self.steps = 0;
        self.trap = "";
        self.trap_kind = IT_TRAP_NONE;
        self.trap_nframes = 0;
        self.trap_in_constfn = false;
        self.nframes = 0;
        self.objs_live = 0;
        self.live_slots = 0;
        self.free_ids.truncate(0);
        self.alog.truncate(0);
        self.lvl = 0;
        self.ndepth = 0;
        self.inst_n = 0;
        self.defer_leave();
        self.deferred = false;
        if self.fold_fail.len() != 0 {
            self.fold_fail = Set::<u64>::new();
        }
        if self.lane_fail.len() != 0 {
            self.lane_fail.clear();
        }
        self.zcell = 0;
        self.call_memo.reset();
        self.item_active.truncate(0);
        if self.item_cells.len() != 0 {
            self.item_cells.clear();
        }
        if self.item_objs.len() != 0 {
            self.item_objs.clear();
        }
        if self.item_seen.len() != 0 {
            self.item_seen = Set::<u64>::new();
            self.item_fail.clear();
            self.item_fail_frames.truncate(0);
        }
        self.failed = false;
        self.used_has_probe = false;
    }

    const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    // The target's pointer width in bits: the width of usize and isize.
    const fn pw(self: &Self) i32 {
        return (lay::target_for(self.p().arch).ptr * 8) as i32;
    }

    fn src_of<'a>(self: &Self, m: ModuleId) str<'a> {
        let s = self.p().source_of(m as usize);
        return unsafe str::from_raw(s.ptr(), s.len());
    }

    fn span_is(self: &Self, m: ModuleId, s: tok::Span, lit: str) bool {
        let n = lit.len();
        if (s.end - s.start) as usize != n {
            return false;
        }
        return self.src_of(m).slice(s.start as usize, s.end as usize) == lit;
    }

    @cold
    const fn it_trap(self: &mut Self, kind: u8, msg: str<'static>) {
        if self.trap.len() == 0 {
            self.trap = msg;
            self.trap_depth = self.item_active.len() as u32;
            self.trap_kind = kind;
            self.trap_steps = self.steps;
            let n = self.nframes.min(IT_MAX_FRAMES);
            self.trap_nframes = n as u8;
            self.trap_span = self.top_span;
            for i in 0..n {
                self.trap_stack[i as usize] = self.fstack[i as usize];
            }
        }
        self.failed = true;
    }

    @cold
    const fn trap_none(self: &mut Self, kind: u8, msg: str<'static>) IVal {
        self.it_trap(kind, msg);
        return none();
    }

    // A vector's lanes object (`vec_tag`) as static data: an array of its lanes inside its struct.
    const fn st_vec(self: &Self, g: &mut StaticObj, op: &IObj) {
        if op.heap != 0 || op.et == TYPE_NONE {
            return;
        }
        g.shape = SS_ARRAY;
        g.n = op.slots.len() as u32;
        g.vm = op.em;
        g.vt = op.et;
        g.etm = g.vm;
        g.ety = self.p().module_ast_const(g.vm).type_at(g.vt).as_data.arr.elem;
    }

    // Tag lanes object `id` with its vector type `(m, t)` (`IObj.et`), or untag it when `t` is no
    // vector: static data spells a vector's lanes inside its struct.
    fn vec_tag(self: &mut Self, id: u32, m: ModuleId, t: TypeId) {
        let mut g = TYPE_NONE;
        let vec = self.ground_i(m, t, m, &mut g, 0) && self.p().module_ast_const(m).type_at(g).kind == TypeKind::TYPE_SIMD;
        self.obj_mut(id).em = pick(vec, m, 0);
        self.obj_mut(id).et = pick(vec, g, TYPE_NONE);
    }

    // `it_trap` with a text built at the trap (`trap_texts`).
    @cold
    fn it_trap_text(self: &mut Self, kind: u8, text: String) {
        if self.trap.len() != 0 {
            self.failed = true;
            return;
        }
        let mut k = self.trap_texts.len();
        for i in 0..self.trap_texts.len() {
            if self.trap_texts[i].as_str() == text.as_str() {
                k = i;
                break;
            }
        }
        if k == self.trap_texts.len() {
            self.trap_texts.push(text);
        }
        // A pooled text is never removed and its bytes never move: the view outlives the trap.
        let t = self.trap_texts[k].as_str();
        self.it_trap(kind, unsafe str::from_raw(t.ptr(), t.len()));
    }

    // The trap of an access to dead storage `d` (`DEAD_FREED`, `DEAD_RETURNED`).
    @cold
    const fn dead_trap(self: &mut Self, d: u8) bool {
        if d == DEAD_RETURNED {
            self.it_trap(IT_TRAP_UB_USE_AFTER_FREE, "use after return");
        } else {
            self.it_trap(IT_TRAP_UB_USE_AFTER_FREE, "use after free");
        }
        return false;
    }

    const fn bail(self: &mut Self) IVal {
        self.failed = true;
        return none();
    }

    // Mark the evaluation failed; the bool form of bail.
    const fn fail(self: &mut Self) bool {
        self.failed = true;
        return false;
    }

    const fn tick(self: &mut Self) bool {
        self.steps += 1;
        self.ticks += 1;
        if self.steps > self.max_steps {
            self.it_trap(IT_TRAP_BUDGET_STEPS, "const-eval step budget exceeded");
            return false;
        }
        if (self.ticks & 0xFFFF) == 0 && loader::stop_now() {
            self.it_trap(IT_TRAP_BUDGET_STEPS, "the API request that runs the evaluation stopped it");
            return false;
        }
        return true;
    }

    // ---- object store -----------------------------------------------------------------------------

    @always_inline
    const fn obj_valid(self: &Self, id: u32) bool {
        return id != 0 && id as usize <= self.objs_live;
    }

    // Object ids are 1-based; 0 is the abstract null pointer, and ids past objs_live are stale.
    const fn obj_ptr(self: &Self, id: u32) *mut IObj {
        if id == 0 || id as usize > self.objs_live {
            return null;
        }
        return unsafe ((*self.objs.get()).as_mut_ptr() + (id - 1) as usize);
    }

    @always_inline
    const fn obj_ref(self: &Self, id: u32) &IObj {
        if id == 0 || id as usize > self.objs_live {
            panic("Interp::obj_ref: invalid object id");
        }
        return self.objs.get_ref().at((id - 1) as usize);
    }

    @always_inline
    const fn obj_mut(self: &mut Self, id: u32) &mut IObj {
        if id == 0 || id as usize > self.objs_live {
            panic("Interp::obj_mut: invalid object id");
        }
        return self.objs.get_mut().index_mut((id - 1) as usize);
    }

    // A new `n`-slot object of decl (dm, dn); 0 = failed.
    fn obj_decl(self: &mut Self, n: u32, dm: ModuleId, dn: NodeId) u32 {
        let o = self.obj_new(n);
        if o != 0 {
            self.obj_mut(o).dm = dm;
            self.obj_mut(o).dn = dn;
        }
        return o;
    }

    fn obj_new(self: &mut Self, len: u64) u32 {
        let reuse = self.free_ids.len() != 0;
        if !reuse && self.objs_live >= MAX_OBJ_ID || self.live_slots + OBJ_SLOTS > self.max_slots || len > self.max_slots - self.live_slots - OBJ_SLOTS {
            self.it_trap(IT_TRAP_BUDGET_MEMORY, "const-eval memory budget exceeded");
            return 0;
        }
        let mut id: u32 = 0;
        if reuse {
            id = self.free_ids[self.free_ids.len() - 1];
            self.free_ids.truncate(self.free_ids.len() - 1);
        } else {
            self.objs_live += 1;
            id = self.objs_live as u32;
        }
        if id as usize <= self.objs.get_ref().len() {
            // reuse a retained object: refit its slot vector, zero the metadata push{} would zero
            let mut cap_delta: u64 = 0;
            let o = self.objs.get_mut().index_mut((id - 1) as usize);
            o.slots.clear();
            if len != 0 {
                let c0 = o.slots.capacity();
                o.slots.reserve(len as usize);
                for _ in 0..len {
                    o.slots.push(none());
                }
                cap_delta = (o.slots.capacity() - c0) as u64;
            }
            o.dead = 0;
            o.is_enum = 0;
            o.heap = 0;
            o.clos = 0;
            o.item = 0;
            o.frame = 0;
            o.nargs = 0;
            o.uactive = -1;
            o.dm = 0;
            o.dn = NODE_NONE;
            o.bytes = 0;
            o.em = 0;
            o.et = TYPE_NONE;
            o.esz = 0;
            o.esc = 0;
            o.unchg = 0;
            self.slot_cap += cap_delta;
        } else {
            let mut slots = Vector::<IVal>::new();
            if len != 0 {
                slots.reserve(len as usize);
                for _ in 0..len {
                    slots.push(none());
                }
            }
            self.slot_cap += slots.capacity() as u64;
            self.objs.get_mut().push(IObj { slots: slots, uactive: -1, dn: NODE_NONE });
        }
        self.obj_mut(id).lvl = self.lvl;
        self.alog.push(id);
        self.live_slots += len + OBJ_SLOTS;
        return id;
    }

    // A new `len`-slot object of evaluation-wide storage (level 0); 0 = failed.
    fn obj_static(self: &mut Self, len: u64) u32 {
        let id = self.obj_new(len);
        if id != 0 {
            self.obj_mut(id).lvl = 0;
        }
        return id;
    }

    // Release object `id`: its slots leave the budget, and its id returns to the free list (`keep`:
    // stays a dead header, level 0, so an access through a pointer to it traps). The charge it held
    // comes back to the caller, which owns the budget's accounting.
    fn obj_release(self: &mut Self, id: u32, keep: bool) u64 {
        let mut charge: u64 = 0;
        let mut unchg: u8 = 0;
        {
            let o = self.obj_mut(id);
            charge = o.slots.len() as u64;
            o.slots.clear();
            o.esc = 0;
            if keep {
                o.dead = DEAD_RETURNED;
                o.lvl = 0;
            } else {
                o.dead = DEAD_FREED;
                o.item = 0;
                o.frame = 0;
                charge += OBJ_SLOTS;
            }
            unchg = o.unchg;
        }
        if !keep {
            self.free_ids.push(id);
        }
        if unchg != 0 {
            return 0;
        }
        return charge;
    }

    // Value `v` was stored into an object of level `l`: every object it embeds moves to that level,
    // and an object of a higher level a pointer in it names is marked escaped. An explicit work
    // stack walks the embedding tree.
    fn esc_to(self: &mut Self, v: IVal, l: u8) {
        if v.kind == IV_PTR {
            let tid = pv_obj(v);
            if self.obj_valid(tid) && self.obj_ref(tid).lvl > l {
                self.obj_mut(tid).esc = 1;
            }
            return;
        }
        if v.kind != IV_OBJ {
            return;
        }
        let r0 = v.i as u32;
        if !self.obj_valid(r0) || self.obj_ref(r0).lvl <= l {
            return;
        }
        self.esc_work.truncate(0);
        self.esc_ptrs.truncate(0);
        self.esc_work.push(r0);
        // each object is embedded in at most one parent, so it enters the stack at most once
        while self.esc_work.len() != 0 {
            let id = self.esc_work[self.esc_work.len() - 1];
            self.esc_work.truncate(self.esc_work.len() - 1);
            if self.obj_ref(id).lvl <= l {
                continue;
            }
            self.obj_mut(id).lvl = l;
            let nslots = self.obj_ref(id).slots.len();
            for k in 0..nslots {
                let sv = self.obj_ref(id).slots[k];
                if sv.kind == IV_OBJ {
                    let cid = sv.i as u32;
                    if self.obj_valid(cid) && self.obj_ref(cid).lvl > l {
                        self.esc_work.push(cid);
                    }
                } else if sv.kind == IV_PTR && pv_obj(sv) != 0 {
                    self.esc_ptrs.push(pv_obj(sv));
                }
            }
        }
        // after the moves: a pointer into the moved tree itself does not escape
        for k in 0..self.esc_ptrs.len() {
            let tid = self.esc_ptrs[k];
            if self.obj_valid(tid) && self.obj_ref(tid).lvl > l {
                self.obj_mut(tid).esc = 1;
            }
        }
    }

    // Store `v` into slot `slot` of object `id`, moving what it embeds to the object's level.
    fn store(self: &mut Self, id: u32, slot: usize, v: IVal) {
        let l = {
            let o = self.obj_mut(id);
            o.slots.set(slot, v);
            o.lvl
        };
        if l < self.lvl && (v.kind == IV_OBJ || v.kind == IV_PTR) {
            self.esc_to(v, l);
        }
    }

    // Close the region of the call that ran at level `depth` and returned to level `l0`, whose
    // allocations start at `alog[a0]`: the returned values move to `l0`, and every object still at
    // `depth` is released (kept as a dead header when a pointer to it escaped).
    fn region_close(self: &mut Self, a0: usize, depth: u8, l0: u8) {
        if !self.failed {
            for i in 0..self.rets.len() {
                let rv = self.rets[i];
                self.esc_to(rv, l0);
            }
        }
        let mut w = a0;
        for k in a0..self.alog.len() {
            let id = self.alog[k];
            let olvl = self.obj_ref(id).lvl;
            let oesc = self.obj_ref(id).esc;
            if olvl < depth {
                self.alog.set(w, id);
                w += 1;
            } else if oesc != 0 {
                self.live_slots -= self.obj_release(id, true);
                self.alog.set(w, id);
                w += 1;
            } else {
                self.live_slots -= self.obj_release(id, false);
            }
        }
        self.alog.truncate(w);
    }

    // Start an evaluation inside another (a referenced constant, or a fold a lowering asks for) with
    // its own step, call depth, instance nesting and memory budgets and its own call memo, so its
    // success and its cost do not depend on which evaluation runs it first. The native stack stays
    // bounded through `defer_deep`.
    fn iso_enter(self: &mut Self) Iso {
        let s = Iso {
            steps: self.steps,
            nframes: self.nframes,
            fstack: self.fstack,
            lvl: self.lvl,
            live: self.live_slots,
            a0: self.alog.len(),
            inst_n: self.inst_n,
            untrapped: self.trap.len() == 0,
            tcf: self.trap_in_constfn,
            memo: replace(&mut self.call_memo, CallMemo::new()),
        };
        self.steps = 0;
        self.nframes = 0;
        self.inst_n = 0;
        self.lvl = 0;
        self.live_slots = 0;
        return s;
    }

    // Resume the evaluation `s` saved. `keep`: the isolated evaluation's objects stay (a value
    // points into them), outside the budget; otherwise they are released. A trap a fold set is
    // dropped: the resumed evaluation reports its own. A trap a constant set fails the resumed
    // evaluation too: it keeps its own step count, and its call stack continues the resumed one.
    fn iso_leave(self: &mut Self, mut s: Iso, keep: bool, fold: bool) {
        if fold {
            if s.untrapped {
                self.trap = "";
                self.trap_kind = IT_TRAP_NONE;
                self.trap_nframes = 0;
            }
            self.trap_in_constfn = s.tcf;
        } else if s.untrapped && self.trap.len() != 0 && s.nframes != 0 {
            let inner = (self.trap_nframes as u32).min(IT_MAX_FRAMES - s.nframes);
            let mut i = inner;
            while i > 0 {
                i -= 1;
                self.trap_stack[(s.nframes + i) as usize] = self.trap_stack[i as usize];
            }
            for k in 0..s.nframes {
                self.trap_stack[k as usize] = s.fstack[k as usize];
            }
            self.trap_nframes = (s.nframes + inner) as u8;
        }
        if keep {
            for k in s.a0..self.alog.len() {
                self.obj_mut(self.alog[k]).unchg = 1;
            }
        } else {
            self.rollback(s.a0, 0);
        }
        self.steps = s.steps;
        self.nframes = s.nframes;
        self.fstack = s.fstack;
        self.inst_n = s.inst_n;
        self.lvl = s.lvl;
        self.live_slots = s.live;
        let _ = replace(&mut self.call_memo, replace(&mut s.memo, CallMemo::new()));
    }

    // Release every object allocated since `alog[a0]` and restore the budget's charge `live0`: the
    // undo of an evaluation whose objects nothing outside it reaches. A per-evaluation table that
    // names a released object drops the entry.
    fn rollback(self: &mut Self, a0: usize, live0: u64) {
        for k in a0..self.alog.len() {
            let _ = self.obj_release(self.alog[k], false);
        }
        self.alog.truncate(a0);
        self.live_slots = live0;
        if self.zcell != 0 && self.obj_ref(self.zcell).dead == DEAD_FREED {
            self.zcell = 0;
        }
        if self.item_objs.len() != 0 {
            let mut keys = Vector::<u64>::new();
            let mut ki = self.item_objs.keys();
            loop {
                switch ki.next() {
                    Some(k) => {
                        keys.push(*k);
                    },
                    _ => {
                        break;
                    },
                }
            }
            for i in 0..keys.len() {
                let v = *self.item_objs.get(&keys[i]).unwrap();
                let t = pick(v.kind == IV_OBJ, v.i as u32, pv_obj(v));
                if (v.kind == IV_OBJ || v.kind == IV_PTR) && t != 0 && self.obj_ref(t).dead == DEAD_FREED {
                    let _ = self.item_objs.remove(&keys[i]);
                }
            }
        }
    }

    fn obj_resize(self: &mut Self, id: u32, len: u64) bool {
        let cur = self.obj_ref(id).slots.len() as u64;
        // storage kept outside the budget joins it before it changes size
        let adopt = pick(self.obj_ref(id).unchg != 0, cur + OBJ_SLOTS, 0u64);
        let mut grow: u64 = 0;
        if len > cur {
            grow = len - cur;
        }
        if adopt + grow > self.max_slots - self.live_slots {
            self.it_trap(IT_TRAP_BUDGET_MEMORY, "const-eval memory budget exceeded");
            return false;
        }
        self.live_slots += adopt;
        let mut cap_delta: u64 = 0;
        {
            let o = self.obj_mut(id);
            o.unchg = 0;
            if len > cur {
                let c0 = o.slots.capacity();
                o.slots.reserve_exact((len - cur) as usize);
                let mut i = cur;
                while i < len {
                    o.slots.push(none());
                    i += 1;
                }
                cap_delta = (o.slots.capacity() - c0) as u64;
            } else if len < cur {
                o.slots.truncate(len as usize);
            }
        }
        if len > cur {
            self.slot_cap += cap_delta;
            self.live_slots += len - cur;
        } else if len < cur {
            self.live_slots -= cur - len;
        }
        return true;
    }

    // Deep copy: aggregates get fresh objects (pointer members stay shared); scalars copy by value.
    // Store a clone of `v` into slots [from, from + n) of object `id`; false when a clone of a
    // value fails.
    fn obj_fill(self: &mut Self, id: u32, from: u64, n: u64, v: IVal, depth: i32) bool {
        let mut ok = true;
        for i in 0..n {
            let c = self.obj_clone(v, depth);
            ok = ok && (v.kind == IV_NONE || c.kind != IV_NONE);
            self.store(id, (from + i) as usize, c);
        }
        return ok;
    }

    fn obj_clone(self: &mut Self, v: IVal, depth: i32) IVal {
        if v.kind != IV_OBJ || depth > CLONE_MAX_DEPTH {
            if v.kind == IV_OBJ && depth > CLONE_MAX_DEPTH {
                return none();
            }
            return v;
        }
        let sid = v.i as u32;
        if !self.obj_valid(sid) || self.obj_ref(sid).dead != 0 {
            return none();
        }
        let srclen = self.obj_ref(sid).slots.len() as u32;
        let id = self.obj_new(srclen);
        if id == 0 {
            return none();
        }
        obj_meta(unsafe &mut *self.obj_ptr(id), unsafe &*self.obj_ptr(sid));
        for i in 0..srclen {
            let sv = self.obj_ref(sid).slots[i as usize];
            let cloned = self.obj_clone(sv, depth + 1);
            if sv.kind != IV_NONE && cloned.kind == IV_NONE {
                return none();
            }
            self.obj_mut(id).slots.set(i as usize, cloned);
        }
        let mut out = v;
        out.i = id;
        return out;
    }

    // A copy of value `v` in the cross-evaluation store `item_frozen`, where an IV_OBJ is an index;
    // IV_NONE when `v` holds a pointer into an object (it dies with this evaluation). A failure
    // leaves the copied members behind for the caller to truncate.
    fn obj_freeze(self: &mut Self, v: IVal, depth: i32) IVal {
        if v.kind == IV_PTR && pv_obj(v) != 0 || v.kind == IV_OBJ && depth > CLONE_MAX_DEPTH {
            return none();
        }
        if v.kind != IV_OBJ {
            return v;
        }
        let sid = v.i as u32;
        if self.obj_ref(sid).dead != 0 {
            return none();
        }
        let n = self.obj_ref(sid).slots.len();
        let mut slots = Vector::<IVal>::new();
        slots.reserve(n);
        for i in 0..n {
            let sv = self.obj_ref(sid).slots[i];
            let f = self.obj_freeze(sv, depth + 1);
            if sv.kind != IV_NONE && f.kind == IV_NONE {
                return none();
            }
            slots.push(f);
        }
        let mut o = IObj { slots: slots, uactive: -1, dn: NODE_NONE };
        obj_meta(&mut o, self.obj_ref(sid));
        self.item_frozen.push(o);
        let mut out = v;
        out.i = (self.item_frozen.len() - 1) as i64;
        return out;
    }

    // A fresh live copy of frozen value `v` (`obj_freeze`).
    fn obj_thaw(self: &mut Self, v: IVal) IVal {
        if v.kind != IV_OBJ {
            return v;
        }
        let fi = v.i as usize;
        let n = self.item_frozen[fi].slots.len();
        let id = self.obj_new(n as u64);
        if id == 0 {
            return none();
        }
        obj_meta(unsafe &mut *self.obj_ptr(id), self.item_frozen.at(fi));
        for i in 0..n {
            let fv = self.item_frozen[fi].slots[i];
            let c = self.obj_thaw(fv);
            if fv.kind != IV_NONE && c.kind == IV_NONE {
                return none();
            }
            self.obj_mut(id).slots.set(i, c);
        }
        let mut out = v;
        out.i = id;
        return out;
    }

    // Validate pointer `pv` against null and dead traps and return its live object id (or 0).
    const fn deref_id(self: &mut Self, pv: IVal) u32 {
        if pv.kind != IV_PTR {
            return 0;
        }
        let id = pv_obj(pv);
        if id == 0 {
            if pv_off(pv) != 0 {
                let _ = self.fail();
                return 0;
            }
            self.it_trap(IT_TRAP_UB_NULL_DEREF, "null dereference");
            return 0;
        }
        if !self.obj_valid(id) {
            return 0;
        }
        let d = self.obj_ref(id).dead;
        if d != 0 {
            let _ = self.dead_trap(d);
            return 0;
        }
        return id;
    }

    // Write `v` through abstract pointer `pv` with `loadp`'s trap ladder; an aggregate the pointer
    // addresses takes `v`'s contents in place, as `*r = v` does (`write_place`).
    fn store_through(self: &mut Self, pv: IVal, v: IVal) bool {
        let id = self.deref_id(pv);
        if id == 0 {
            return false;
        }
        let off = pv_off(pv) as usize;
        if off >= self.obj_ref(id).slots.len() {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        let cv = self.obj_clone(v, 0);
        if v.kind != IV_NONE && cv.kind == IV_NONE {
            return false;
        }
        let cur = self.obj_ref(id).slots[off];
        if cur.kind == IV_OBJ && cv.kind == IV_OBJ {
            let did = cur.i as u32;
            let sid = cv.i as u32;
            if !self.obj_valid(did) || !self.obj_valid(sid) || self.obj_ref(did).slots.len() != self.obj_ref(sid).slots.len() {
                return false;
            }
            let nslots = self.obj_ref(sid).slots.len();
            for k in 0..nslots {
                let sv = self.obj_ref(sid).slots[k];
                self.store(did, k, sv);
            }
            return true;
        }
        self.store(id, off, cv);
        return true;
    }

    // Read through an abstract pointer with the null/dead/bounds trap ladder.
    const fn loadp(self: &mut Self, pv: IVal, out: &mut IVal) bool {
        let id = self.deref_id(pv);
        if id == 0 {
            return false;
        }
        if pv_off(pv) as usize >= self.obj_ref(id).slots.len() {
            let mut fo: u32 = 0;
            let mut fs: u32 = 0;
            let fe = self.flat_elem(id, pv_off(pv), &mut fo, &mut fs);
            if fe == FE_OK {
                *out = self.obj_ref(fo).slots[fs as usize];
                return out.kind != IV_NONE;
            }
            if fe == FE_UNKNOWN {
                return self.fail();
            }
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        *out = self.obj_ref(id).slots[pv_off(pv) as usize];
        return out.kind != IV_NONE;
    }

    // The user-free screen: a value of a type with a user-written `free` method never folds (its
    // destructor is runtime behavior the evaluator cannot honor).
    fn user_free(self: &mut Self, dm: ModuleId, dn: NodeId) bool {
        if !self.ufree_built {
            self.build_ufree();
        }
        return self.ufree.contains(&(dm as u64 << 32 | dn as u64));
    }

    // One scan of the user modules' extends: the target of every extend with a `free` method.
    fn build_ufree(self: &mut Self) {
        self.ufree_built = true;
        let nm = self.p().modules.len();
        for mm in 0..nm {
            let md = self.p().modules.at(mm);
            if md.prelude || md.ast.get_ref().nodes.len() == 0 {
                continue;
            }
            let a = self.p().module_ast_const(mm as ModuleId);
            let items = a.at_const(a.root).as_data.program.items;
            for ii in 0..items.len {
                let iid = a.list(items)[ii as usize];
                if a.at_const(iid).kind != NodeKind::NODE_EXTEND || a.ext(iid).extend_def.target_type == NODE_NONE {
                    continue;
                }
                let ms = a.ext(iid).extend_def.items;
                for k in 0..ms.len {
                    let mid = a.list(ms)[k as usize];
                    if a.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                        let mname = a.at_const(a.ext_name(mid)).as_data.name.text;
                        if self.span_is(mm as ModuleId, mname, "free") {
                            let tg = a.resolution_def(a.ext(iid).extend_def.target_type);
                            self.ufree.insert(tg.module as u64 << 32 | tg.node as u64);
                            break;
                        }
                    }
                }
            }
        }
    }

    // `(m, t)` with every parameter substituted through the ACTIVE frame, as a concrete type interned
    // into pool `dm`; an associated type (`T::Output`) grounds through its conformance
    // (`Package::assoc_norm`). False when a parameter stays unbound or a symbolic length remains.
    fn ground_i(self: &Self, m: ModuleId, t: TypeId, dm: ModuleId, out: &mut TypeId, depth: u32) bool {
        if depth > 16 || t == TYPE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(m);
        let da = unsafe &mut *self.p().module_ast_ptr(dm);
        if a.type_concrete(t) {
            *out = da.reintern(a, t);
            return true;
        }
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if !self.rty(m, t, &mut rm, &mut rt) || rm == m && rt == t {
                return false;
            }
            return self.ground_i(rm, rt, dm, out, depth + 1);
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            // A const-generic expression argument (`UInt<{1 + E + F}>`): its form over the frame's
            // bindings, folded to the value.
            let l = *a.const_lin_at(y.as_data.inst);
            let mut sum = l.k;
            let mut v = i128::zero();
            for i in 0..l.n {
                if !self.cparam_val(l.p[i as usize], 0, NODE_NONE, 0, null, null, &mut v) || !lin_acc(
                    &mut sum,
                    l.c[i as usize],
                    v,
                ) {
                    return false;
                }
            }
            if !l.finish(sum, lay::target_for(self.p().arch).ptr == 4, &mut v) {
                return false;
            }
            *out = da.const_value(cval_bits(v), l.to);
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            let mut e = TYPE_NONE;
            if !self.ground_i(m, y.as_data.elem, dm, &mut e, depth + 1) {
                return false;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            *out = da.intern_type(nt);
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            // `[T; N]`: the element and the length type both through the frame.
            let mut e = TYPE_NONE;
            let mut lt = TYPE_NONE;
            if !self.ground_i(m, y.as_data.arr.elem, dm, &mut e, depth + 1) || !self.ground_i(
                m,
                y.as_data.arr.len,
                dm,
                &mut lt,
                depth + 1,
            ) {
                return false;
            }
            *out = da.intern_array(TypeKind::TYPE_ARRAY, e, lt);
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.is_vec() || y.kind == TypeKind::TYPE_ASSOC || y.kind == TypeKind::TYPE_DYN && a.instance(
            y.as_data.inst,
        ).decl != NODE_NONE || y.fn_sig() || y.fn_inst() {
            let mut it = TyInstance {};
            if !a.targs_of(t, &mut it) {
                it = *a.instance(y.rec());
            }
            for i in 0..it.n {
                let mut g = TYPE_NONE;
                if !self.ground_i(m, it.args[i as usize], dm, &mut g, depth + 1) {
                    return false;
                }
                it.args[i as usize] = g;
            }
            if y.kind == TypeKind::TYPE_ASSOC {
                return self.p().assoc_norm(dm, &it, out, depth + 1);
            }
            *out = if y.fn_sig() {
                da.intern_sig_rec(&it, y.qualifier)
            } else if y.fn_inst() {
                da.intern_closure_inst(y.module, y.as_data.fnp.decl, it.decl, it.args[0..it.n as usize])
            } else if y.kind == TypeKind::TYPE_DYN {
                da.intern_dyn(it.module, it.decl, it.args[0..it.n as usize], y.qualifier)
            } else {
                let r0 = da.intern_instance(it.module, it.decl, it.args[0..it.n as usize]);
                if self.p().has_gen_syntax {
                    let gm0 = self.p().gen_ty_of(r0);
                    pick(gm0 != TYPE_NONE, gm0, r0)
                } else {
                    r0
                }
            };
            return true;
        }
        return false;
    }

    // Resolve `(m, t)` through the ACTIVE frame's substitution window while it names a generic
    // parameter (one hop per binding, 8 hops max); an associated type resolves to its conformance's
    // type (`ground_i`).
    fn rty(self: &Self, m0: ModuleId, t0: TypeId, om: &mut ModuleId, ot: &mut TypeId) bool {
        let mut m = m0;
        let mut t = t0;
        for _ in 0..8 {
            if t == TYPE_NONE {
                return false;
            }
            // builtin ids are positional (b + 1) by the seeding contract, so they resolve even
            // in a module whose pool was never seeded (an unchecked module's const initializer)
            if t >= 1 && t <= BuiltinType::BT_COUNT as u32 {
                *om = m;
                *ot = t;
                return true;
            }
            let a = self.p().module_ast_const(m);
            if !a.type_valid(t) {
                return false; // a foreign-pool id: unanswerable in this pool
            }
            let y = *a.type_at(t);
            if y.kind == TypeKind::TYPE_ASSOC {
                *om = m;
                return self.ground_i(m, t, m, ot, 0);
            }
            if y.kind != TypeKind::TYPE_GENERIC {
                *om = m;
                *ot = t;
                return true;
            }
            let mut found = false;
            let mut i = self.sub_base;
            while i < self.subst.len() {
                let sb = self.subst.at(i);
                if sb.pmod == y.module && sb.pnode == y.as_data.decl {
                    m = sb.am;
                    t = sb.at;
                    found = true;
                    break;
                }
                i += 1;
            }
            if !found {
                return false;
            }
        }
        return false;
    }

    // `rty` for a binding of a callee's frame: a type naming the caller's own parameters (`W<T, 2>`
    // in a generic body) grounds through the caller's frame, which is still the active one.
    fn rty_ground(self: &Self, m0: ModuleId, t0: TypeId, om: &mut ModuleId, ot: &mut TypeId) bool {
        if !self.rty(m0, t0, om, ot) {
            return false;
        }
        if self.p().module_ast_const(*om).type_concrete(*ot) {
            return true;
        }
        let mut g = TYPE_NONE;
        if !self.ground_i(*om, *ot, *om, &mut g, 0) {
            return false;
        }
        *ot = g;
        return true;
    }

    // `rty` for an object's instance argument: a const-expression argument (`{N + M}`) becomes its
    // value under the frame, so the object keeps a concrete instance past the frame.
    fn rty_arg(self: &Self, m0: ModuleId, t0: TypeId, om: &mut ModuleId, ot: &mut TypeId) bool {
        if !self.rty(m0, t0, om, ot) {
            return false;
        }
        let mut g = TYPE_NONE;
        if *ot > BuiltinType::BT_COUNT as u32 && self.p().module_ast_const(*om).type_at(*ot).kind == TypeKind::TYPE_CONST_EXPR && self.ground_i(
            *om,
            *ot,
            *om,
            &mut g,
            0,
        ) {
            *ot = g;
        }
        return true;
    }

    // Under the active frame's bindings, the first const-generic step of function `fnode` (module
    // `fm`) or of its extend (`Ast::steps_of`) that fails: 0 none, 1 a value outside its type,
    // 2 a division whose truncation the form's floor does not equal.
    fn steps_fail(self: &mut Self, fm: ModuleId, fnode: NodeId) u32 {
        let r = self.steps_fail_of(fm, fnode);
        let mut ext = NODE_NONE;
        if r != 0 || self.container_of(fm, fnode, &mut ext) != 1 {
            return r;
        }
        return self.steps_fail_of(fm, ext);
    }

    fn steps_fail_of(self: &mut Self, m: ModuleId, owner: NodeId) u32 {
        let mut ss = replace(&mut self.csteps, Vector::<ConstStep>::new());
        unsafe (*self.p().module_ast_ptr(m)).steps_of(owner, &mut ss);
        let ptr32 = lay::target_for(self.p().arch).ptr == 4;
        let mut r: u32 = 0;
        for i in 0..ss.len() {
            let s = ss.at(i);
            let mut sum = s.lin.k;
            let mut bound = true;
            for t in 0..s.lin.n {
                let c = s.lin.c[t as usize];
                if c.is_zero() {
                    continue;
                }
                let pd = s.lin.p[t as usize];
                let mut v = i128::zero();
                if !self.cparam_val(pd, 0, NODE_NONE, 0, null, null, &mut v) || !lin_acc(&mut sum, c, v) {
                    bound = false;
                    break;
                }
            }
            if bound && !s.holds(sum, ptr32) {
                r = if s.idx {
                    3u32
                } else {
                    pick(s.div.is_zero(), 1u32, 2u32)
                };
                break;
            }
        }
        self.csteps = ss;
        return r;
    }

    // The exact value of const parameter `pd`: its argument among the `nargs` instance args of
    // aggregate `dn` (module `dm`, NODE_NONE for none), else its binding in the active frame.
    fn cparam_val(
        self: &Self,
        pd: DefId,
        dm: ModuleId,
        dn: NodeId,
        nargs: u8,
        am: *const ModuleId,
        at: *const TypeId,
        out: &mut i128,
    ) bool {
        let mut m = pd.module;
        let mut t = TYPE_NONE;
        if dn != NODE_NONE && pd.module == dm {
            let gi = gen_index(self.p().module_ast_const(dm), dn, nargs, pd.node);
            if gi >= 0 {
                m = unsafe am[gi as usize];
                t = unsafe at[gi as usize];
            }
        }
        if t == TYPE_NONE {
            let mut i = self.sub_base;
            while i < self.subst.len() && t == TYPE_NONE {
                if self.subst.at(i).pmod == pd.module && self.subst.at(i).pnode == pd.node {
                    m = self.subst.at(i).am;
                    t = self.subst.at(i).at;
                }
                i += 1;
            }
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if t == TYPE_NONE || !self.rty(m, t, &mut rm, &mut rt) {
            return false;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_CONST {
            return false;
        }
        *out = y.cval();
        return true;
    }

    // The element count of array type `y` (pool `m`): its length, or a symbolic length folded
    // through `cparam_val`'s bindings; -1 when a parameter stays unbound.
    fn arr_count(
        self: &Self,
        m: ModuleId,
        y: &Ty,
        dm: ModuleId,
        dn: NodeId,
        nargs: u8,
        am: *const ModuleId,
        at: *const TypeId,
    ) i64 {
        if !y.arr_sym() {
            return y.as_data.arr.len;
        }
        let a = self.p().module_ast_const(m);
        let ly = *a.type_at(y.as_data.arr.len);
        let mut v = i128::zero();
        if ly.kind == TypeKind::TYPE_CONST {
            // A vector's or mask's known lane count.
            return len_count(ly.cval());
        }
        if ly.kind == TypeKind::TYPE_GENERIC {
            if !self.cparam_val(DefId { module: ly.module, node: ly.as_data.decl }, dm, dn, nargs, am, at, &mut v) {
                return -1;
            }
            return len_count(v);
        }
        if ly.kind != TypeKind::TYPE_CONST_EXPR {
            return -1;
        }
        let l = *a.const_lin_at(ly.as_data.inst);
        let mut sum = l.k;
        for i in 0..l.n {
            if !self.cparam_val(l.p[i as usize], dm, dn, nargs, am, at, &mut v) || !lin_acc(
                &mut sum,
                l.c[i as usize],
                v,
            ) {
                return -1; // no array has a length past i128
            }
        }
        // A value outside the form's types is no length: the instantiation is an error.
        if !l.finish(sum, lay::target_for(self.p().arch).ptr == 4, &mut v) {
            return -1;
        }
        return len_count(v);
    }

    // The builtin behind `(m, t)` (refusal encoded as bool).
    const fn bt_of(self: &Self, m: ModuleId, t: TypeId, out: &mut BuiltinType) bool {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(m, t, &mut rm, &mut rt) {
            return false;
        }
        if rt >= 1 && rt <= BuiltinType::BT_COUNT as u32 {
            *out = ((rt - 1) as u8) as BuiltinType;
            return true;
        }
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
        *out = y.builtin();
        return true;
    }

    /// Whether `t` mentions a '@no_const' declaration anywhere (through pointers, references,
    /// slices, arrays and instance arguments); such a value can never exist at compile time.
    fn ty_no_const(self: &Self, m: ModuleId, t: TypeId, depth: u32) bool {
        if t == TYPE_NONE || depth > 16 {
            return false;
        }
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_ARRAY {
            return self.ty_no_const(m, y.as_data.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return self.has_attr(y.module, y.as_data.decl, AttrKind::ATTR_NO_CONST);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            if self.has_attr(it.module, it.decl, AttrKind::ATTR_NO_CONST) {
                return true;
            }
            for i in 0..it.n {
                if self.ty_no_const(m, it.args[i as usize], depth + 1) {
                    return true;
                }
            }
        }
        return false;
    }

    const fn has_attr(self: &Self, m: ModuleId, owner: NodeId, kind: AttrKind) bool {
        return self.p().module_ast_const(m).attr_of(owner, kind) != null;
    }

    // Add one binding to `list` (dedup checks the SAME substitution; mixed param modules refuse,
    // matching the established evaluator's single-pmod frame).
    fn subst_add(self: &mut Self, list: &mut Vector<ISub>, pmod: ModuleId, pnode: NodeId, am: ModuleId, at: TypeId) bool {
        for i in 0..list.len() {
            let sb = *list.at(i);
            if sb.pmod == pmod && sb.pnode == pnode {
                return self.teq(sb.am, sb.at, am, at);
            }
        }
        if list.len() >= 8 || list.len() != 0 && list.at(0).pmod != pmod {
            return false;
        }
        list.push(ISub { pmod: pmod, pnode: pnode, am: am, at: at });
        return true;
    }

    // Bind the parameters `gens` (module `gm`) that pattern type `pt` (module `pm`) names so that it
    // equals type `at` (module `am`), into `list`: a parameter takes the type (or must equal its
    // binding); an instance, vector, mask, array, slice, reference or pointer matches part by part;
    // any other type must be the same. False when they cannot match.
    fn iunify(
        self: &mut Self,
        pm: ModuleId,
        pt: TypeId,
        am: ModuleId,
        at: TypeId,
        gm: ModuleId,
        gens: NodeList,
        list: &mut Vector<ISub>,
        depth: u32,
    ) bool {
        if depth > 8 || pt == TYPE_NONE || at == TYPE_NONE {
            return false;
        }
        let pa = self.p().module_ast_const(pm);
        let py = *pa.type_at(pt);
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(am, at, &mut rm, &mut rt) {
            return false;
        }
        if py.kind == TypeKind::TYPE_GENERIC && py.module == gm {
            let ga = self.p().module_ast_const(gm);
            for i in 0..gens.len {
                if ga.list(gens)[i as usize] == py.as_data.decl {
                    return self.subst_add(list, gm, py.as_data.decl, rm, rt);
                }
            }
        }
        if pa.type_concrete(pt) {
            return self.teq(pm, pt, rm, rt);
        }
        let ra = self.p().module_ast_const(rm);
        let ay = *ra.type_at(rt);
        if py.kind != ay.kind {
            return false;
        }
        if py.kind == TypeKind::TYPE_INSTANCE {
            let pi = *pa.instance(py.as_data.inst);
            let ai = *ra.instance(ay.as_data.inst);
            if pi.module != ai.module || pi.decl != ai.decl || pi.n != ai.n {
                return false;
            }
            for k in 0..pi.n {
                if !self.iunify(pm, pi.args[k as usize], rm, ai.args[k as usize], gm, gens, list, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if py.arr_like() {
            if py.kind != TypeKind::TYPE_MASK && !self.iunify(
                pm,
                py.as_data.arr.elem,
                rm,
                ay.as_data.arr.elem,
                gm,
                gens,
                list,
                depth + 1,
            ) {
                return false;
            }
            if py.is_vec() || py.arr_sym() && ay.arr_sym() {
                return self.iunify(pm, py.as_data.arr.len, rm, ay.as_data.arr.len, gm, gens, list, depth + 1);
            }
            if py.arr_sym() && !ay.arr_sym() {
                // A concrete array holds its length as a count: a length parameter takes it as a
                // constant of the parameter's type.
                let ly = *pa.type_at(py.as_data.arr.len);
                if ly.kind == TypeKind::TYPE_GENERIC && ly.module == gm {
                    let bt = self.p().const_param_bt(gm, ly.as_data.decl);
                    let ct = unsafe (*self.p().module_ast_ptr(rm)).const_value(ay.as_data.arr.len, bt);
                    return self.iunify(pm, py.as_data.arr.len, rm, ct, gm, gens, list, depth + 1);
                }
                return true;
            }
            return py.arr_sym() || py.as_data.arr.len == ay.as_data.arr.len;
        }
        if py.kind == TypeKind::TYPE_REFERENCE || py.kind == TypeKind::TYPE_POINTER || py.kind == TypeKind::TYPE_SLICE {
            return self.iunify(pm, py.as_data.elem, rm, ay.as_data.elem, gm, gens, list, depth + 1);
        }
        return false;
    }

    // Unify conformance `iid` (module `xm`, extend `ed`, `list` already bound for the target)
    // against resolved bound interface arguments `wm[0..dn]`/`wt[0..dn]`, verify bounds in pool
    // `bmod`, and append the bindings to `obinds`.
    fn match_conf_args(
        self: &mut Self,
        xm: ModuleId,
        iid: NodeId,
        gens: NodeList,
        dt: TypeId,
        dn: u8,
        wm: []ModuleId,
        wt: []TypeId,
        bmod: ModuleId,
        list: &mut Vector<ISub>,
        obinds: &mut Vector<ISub>,
    ) bool {
        let xa = self.p().module_syntax(xm);
        let ci = *xa.instance(xa.type_at(dt).as_data.inst);
        if ci.n != dn {
            return false;
        }
        for k in 0..ci.n {
            if !self.iunify(xm, ci.args[k as usize], wm[k as usize], wt[k as usize], xm, gens, list, 0) {
                return false;
            }
        }
        if !self.isub_bounds_hold(xm, iid, list, bmod) {
            return false;
        }
        for q in 0..list.len() {
            obinds.push(*list.at(q));
        }
        return true;
    }

    // Resolve the arguments of bound interface `iface` (a `dyn I<..>` in pool `bmod`) into `wm`/`wt`.
    fn resolve_iface_args(self: &mut Self, bmod: ModuleId, iface: TypeId, wm: []mut ModuleId, wt: []mut TypeId) (
        bool,
        DefId,
        u8
    ) {
        let ba = self.p().module_ast_const(bmod);
        let di = *ba.instance(ba.type_at(iface).as_data.inst);
        for k in 0..di.n {
            if !self.rty(bmod, di.args[k as usize], &mut wm[k as usize], &mut wt[k as usize]) {
                return (false, DefId { module: di.module, node: di.decl }, di.n);
            }
        }
        return (true, DefId { module: di.module, node: di.decl }, di.n);
    }

    // The generic conformance (`ext_blanket`) to the interface of member `fm`/`container` whose
    // target parameter takes receiver `(sm, st)` and whose arguments match bound interface `iface`
    // (a `dyn I<..>` type of `b`'s module; TYPE_NONE: any), its parameters bound into `obinds`; node
    // NODE_NONE when none does. Bounds are the checker's: a well-typed call has exactly one.
    fn keyed_conf(
        self: &mut Self,
        b: &ir::CoreBody,
        ifd: DefId,
        iface: TypeId,
        sm: ModuleId,
        st: TypeId,
        obinds: &mut Vector<ISub>,
    ) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let mut wm: [ModuleId; 8] = [[0] = 0];
        let mut wt: [TypeId; 8] = [[0] = TYPE_NONE];
        let mut dn: u8 = 0;
        if iface != TYPE_NONE {
            let (rok, _, n) = self.resolve_iface_args(b.module, iface, wm[0..8], wt[0..8]);
            if !rok {
                return none;
            }
            dn = n;
        }
        let mut cands = Vector::<DefId>::new();
        self.iface_exts(ifd, &mut cands);
        for ci0 in 0..cands.len() {
            let xm = cands.at(ci0).module;
            let iid = cands.at(ci0).node;
            let xa = self.p().module_syntax(xm);
            let ed = xa.ext_extend(iid);
            let bp = ext_blanket_syn(xa, xm, iid);
            if bp < 0 {
                continue;
            }
            if !self.ext_readable(xm, iid) {
                return none;
            }
            let mut list = Vector::<ISub>::new();
            if !self.subst_add(&mut list, xm, xa.list(ed.generics)[bp as usize], sm, st) {
                continue;
            }
            let dt = xa.type_of(ed.interface_type);
            if iface != TYPE_NONE && dt != TYPE_NONE {
                let saved = obinds.len();
                if self.match_conf_args(xm, iid, ed.generics, dt, dn, wm[0..8], wt[0..8], b.module, &mut list, obinds) {
                    if list.len() as u32 == ed.generics.len {
                        return DefId { module: xm, node: iid };
                    }
                    obinds.truncate(saved);
                }
            } else if list.len() as u32 == ed.generics.len && self.isub_bounds_hold(xm, iid, &list, b.module) {
                for q in 0..list.len() {
                    obinds.push(*list.at(q));
                }
                return DefId { module: xm, node: iid };
            }
        }
        return none;
    }

    // Whether the bounds of extend `ext`'s (module `em`) parameters hold for their bindings `list`
    // (`Package::ext_bounds_concrete`, grounded into pool `dm`): of conformances whose interface
    // arguments fit, the call takes the one whose bounds hold, as the checker does.
    fn isub_bounds_hold(self: &Self, em: ModuleId, ext: NodeId, list: &Vector<ISub>, dm: ModuleId) bool {
        let xa = self.p().module_ast_const(em);
        let gens = xa.ext(ext).extend_def.generics;
        if gens.len > 8 {
            return true;
        }
        let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
        let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
        for g in 0..gens.len {
            let gid = xa.list(gens)[g as usize];
            lp[g as usize] = DefId { module: em, node: gid };
            for q in 0..list.len() {
                if list.at(q).pmod == em && list.at(q).pnode == gid {
                    let mut gt = TYPE_NONE;
                    if self.ground_i(list.at(q).am, list.at(q).at, dm, &mut gt, 0) {
                        la[g as usize] = gt;
                    }
                }
            }
        }
        return self.p().ext_bounds_concrete(em, ext, &lp, &la, gens.len, dm, 0);
    }

    // The receiver decl behind Self's static type at a call site (refs/pointers peeled).
    fn recv_of(
        self: &Self,
        m0: ModuleId,
        t0: TypeId,
        dm: &mut ModuleId,
        dn: &mut NodeId,
        n: &mut u8,
        am: *mut ModuleId,
        at: *mut TypeId,
    ) bool {
        let mut m = m0;
        let mut t = t0;
        for _ in 0..3 {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if !self.rty(m, t, &mut rm, &mut rt) {
                return false;
            }
            m = rm;
            t = rt;
            let y = *self.p().module_ast_const(m).type_at(t);
            if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
                break;
            }
            t = y.as_data.elem;
        }
        let y = *self.p().module_ast_const(m).type_at(t);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *dm = y.module;
            *dn = y.as_data.decl;
            *n = 0;
            return true;
        }
        let mut it = TyInstance {};
        if self.p().module_ast_const(m).targs_of(t, &mut it) {
            *dm = it.module;
            *dn = it.decl;
            *n = it.n;
            for i in 0..it.n {
                // each argument resolves through the ACTIVE window: a generic frame's receiver
                // spells its instance with the frame's own parameters
                let mut gm: ModuleId = 0;
                let mut gt = TYPE_NONE;
                if !self.rty(m, it.args[i as usize], &mut gm, &mut gt) {
                    return false;
                }
                // An argument built from the frame's parameters (`UInt<{1 + E + F}>`) grounds through
                // them; one that does not ground stays symbolic.
                let mut g = TYPE_NONE;
                if !self.p().module_ast_const(gm).type_concrete(gt) && self.ground_i(gm, gt, gm, &mut g, 0) {
                    gt = g;
                }
                unsafe am[i as usize] = gm;
                unsafe at[i as usize] = gt;
            }
            return true;
        }
        return false;
    }

    // Match the extend head's target-type arguments against the receiver instance, binding the
    // extend's generic parameters; every parameter must end up bound.
    fn bind_extend(
        self: &mut Self,
        list: &mut Vector<ISub>,
        xm: ModuleId,
        extnode: NodeId,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
    ) bool {
        let xa = self.p().module_ast_const(xm);
        let gens = xa.ext(extnode).extend_def.generics;
        let target = xa.ext(extnode).extend_def.target_type;
        let pat = self.tof(xm, xa, target);
        if gens.len == 0 {
            // An extend of one instance (`extend M<3>`) applies to that instance only.
            let mut pi = TyInstance {};
            if rn == 0 || pat == TYPE_NONE || !xa.targs_of(pat, &mut pi) {
                return true;
            }
            if pi.n != rn {
                return false;
            }
            for j in 0..rn {
                if !self.teq(xm, unsafe pi.args[j as usize], unsafe ram[j as usize], unsafe rat[j as usize]) {
                    return false;
                }
            }
            return true;
        }
        if pat != TYPE_NONE && !ext_is_identity(xa, pat, xa, xm, extnode) {
            return self.bind_extend_solved(list, xm, extnode, pat, rn, ram, rat);
        }
        // The target's lifetime arguments (`OccupiedEntry<'a, K, V>`) are erased: the receiver's
        // arguments match the others in order.
        if xa.at_const(target).kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let targs = xa.at_const(target).as_data.type_path.args;
        let mut nt: u32 = 0;
        for k in 0..targs.len {
            nt += (xa.at_const(xa.list(targs)[k as usize]).kind != NodeKind::NODE_LIFETIME) as u32;
        }
        if nt != rn as u32 {
            return false;
        }
        let mut j: u32 = 0;
        for i in 0..rn {
            while xa.at_const(xa.list(targs)[j as usize]).kind == NodeKind::NODE_LIFETIME {
                j += 1;
            }
            let aid = xa.list(targs)[j as usize];
            j += 1;
            let ad = xa.resolution_def(aid);
            let ram_i = unsafe ram[i as usize];
            let rat_i = unsafe rat[i as usize];
            if ad.node != NODE_NONE && self.p().module_ast_const(ad.module).at_const(ad.node).kind == NodeKind::NODE_GENERIC_PARAM {
                if !self.subst_add(list, ad.module, ad.node, ram_i, rat_i) {
                    return false;
                }
            } else {
                let at2 = self.tof(xm, xa, aid);
                if at2 == TYPE_NONE {
                    return false;
                }
                let y2 = *xa.type_at(at2);
                if y2.kind == TypeKind::TYPE_GENERIC {
                    if !self.subst_add(list, y2.module, y2.as_data.decl, ram_i, rat_i) {
                        return false;
                    }
                } else if !self.teq(xm, at2, ram_i, rat_i) {
                    return false;
                }
            }
        }
        return ext_all_bound(list, xa, xm, extnode, pat);
    }

    // `bind_extend` for an extend whose target `pat` is not its parameters in order: each argument the
    // target constrains binds by its kind (`xarg_of`), a form's parameter to the constant that inverts
    // it against the receiver's argument (interned in that argument's pool).
    fn bind_extend_solved(
        self: &mut Self,
        list: &mut Vector<ISub>,
        xm: ModuleId,
        extnode: NodeId,
        pat: TypeId,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
    ) bool {
        let xa = self.p().module_ast_const(xm);
        let gens = xa.ext(extnode).extend_def.generics;
        let mut pi = TyInstance {};
        let _ = xa.targs_of(pat, &mut pi);
        let np = ext_arity(xa, extnode, pi.n);
        if np > rn {
            return false;
        }
        for j in 0..np {
            let x = xarg_of(xa, unsafe pi.args[j as usize], xa, xm, gens);
            let ram_j = unsafe ram[j as usize];
            let rat_j = unsafe rat[j as usize];
            if x.kind == XA_FIXED {
                if !self.teq(xm, pi.args[j as usize], ram_j, rat_j) {
                    return false;
                }
                continue;
            }
            let gid = xa.list(gens)[x.par as usize];
            if x.kind == XA_PARAM {
                if !self.subst_add(list, xm, gid, ram_j, rat_j) {
                    return false;
                }
                continue;
            }
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if x.kind != XA_FORM || !self.rty(ram_j, rat_j, &mut rm, &mut rt) {
                return false;
            }
            let y = *self.p().module_ast_const(rm).type_at(rt);
            let bt = self.p().const_param_bt(xm, gid);
            let mut q = i128::zero();
            if y.kind != TypeKind::TYPE_CONST || !xarg_solve(
                &x,
                y.cval(),
                bt,
                lay::target_for(self.p().arch).ptr == 4,
                &mut q,
            ) {
                return false;
            }
            let ct = unsafe (*self.p().module_ast_ptr(rm)).const_value(cval_bits(q), bt);
            if !self.subst_add(list, xm, gid, rm, ct) {
                return false;
            }
        }
        return ext_all_bound(list, xa, xm, extnode, pat);
    }

    // The zero value of `(m, t)`: builtins, pointers/references/functions (null), arrays and
    // plain structs/instances field-by-field through the instance substitution.
    fn zero_of(self: &mut Self, m: ModuleId, t: TypeId, depth: i32) IVal {
        if depth > CLONE_MAX_DEPTH || t == TYPE_NONE {
            return none();
        }
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let b = y.builtin();
            if b == BuiltinType::BT_BOOL {
                return iv_bool(m, t, false);
            }
            if b == BuiltinType::BT_F32 || b == BuiltinType::BT_F64 {
                return iv_float(m, t, 0.0);
            }
            if b == BuiltinType::BT_C32 || b == BuiltinType::BT_C64 || b == BuiltinType::BT_VALIST || b == BuiltinType::BT_VOID {
                return none();
            }
            return iv_int(m, t, 0);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_FUNCTION {
            return iv_ptr(m, t, 0, 0);
        }
        if y.kind == TypeKind::TYPE_MASK {
            return iv_int(m, t, 0);
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            // A C object (the checker admits only one with a layout): no member to read, zero bytes
            // to store (`SK_ZERO`).
            return IVal { kind: IV_UNIT, tm: m, ty: t, i: 0, f: 0.0 };
        }
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD {
            let n = self.arr_count(m, &y, 0, NODE_NONE, 0, null, null);
            if n <= 0 {
                return none();
            }
            let id = self.obj_new(n as u64);
            if id == 0 {
                return none();
            }
            let ez = self.zero_of(m, y.as_data.arr.elem, depth + 1);
            if ez.kind == IV_NONE {
                return none();
            }
            let _ = self.obj_fill(id, 0, n as u64, ez, depth + 1);
            self.vec_tag(id, m, t);
            return IVal { kind: IV_OBJ, tm: m, ty: t, i: id, f: 0.0 };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE {
            let mut dm = y.module;
            let mut dn = y.as_data.decl;
            let mut inst = TyInstance {};
            let mut has_inst = false;
            if y.kind == TypeKind::TYPE_INSTANCE {
                inst = *a.instance(y.as_data.inst);
                dm = inst.module;
                dn = inst.decl;
                has_inst = true;
            }
            let da = self.p().module_ast_const(dm);
            if da.at_const(dn).kind != NodeKind::NODE_STRUCT || has_inst && self.is_prelude_decl(dm, dn, "Box") {
                // A Box has no zero value: constant evaluation stops, and the run-time instance panics.
                return none();
            }
            // A union's zero is its first member's, as C's static initialization.
            let is_union = da.ext_agg(dn).is_union;
            if self.user_free(dm, dn) {
                return none();
            }
            let nf = self.field_count(dm, dn);
            let id = self.obj_decl(nf, dm, dn);
            if id == 0 {
                return none();
            }
            if has_inst {
                self.obj_mut(id).nargs = inst.n;
                for gi in 0..inst.n {
                    let mut gm2: ModuleId = m;
                    let mut gt2 = inst.args[gi as usize];
                    let _ = self.rty_arg(m, inst.args[gi as usize], &mut gm2, &mut gt2);
                    self.obj_mut(id).am[gi as usize] = gm2;
                    self.obj_mut(id).at[gi as usize] = gt2;
                }
            }
            // The fields take the arguments as the frame binds them: a generic body zeroes `W<T>`.
            let mut zam: [ModuleId; OBJ_ARGS] = [[0] = 0];
            let mut zat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
            let mut zn: u8 = 0;
            if has_inst {
                zn = inst.n;
                for gi in 0..zn {
                    zam[gi as usize] = self.obj_ref(id).am[gi as usize];
                    zat[gi as usize] = self.obj_ref(id).at[gi as usize];
                }
            }
            let mut si: usize = 0;
            for i in 0..pick(is_union && nf != 0, 1, nf) {
                let fv = self.zero_field(dm, dn, zn, &zam[0], &zat[0], i);
                self.failed = false;
                if fv.kind == IV_NONE {
                    return none();
                }
                self.obj_mut(id).slots.set(si, fv);
                si += 1;
            }
            if is_union && nf != 0 {
                self.obj_mut(id).uactive = 0;
            }
            return IVal { kind: IV_OBJ, tm: m, ty: t, i: id, f: 0.0 };
        }
        return none();
    }

    // ---- frames -----------------------------------------------------------------------------------

    /// Execute one body with `args` bound to its argument locals; the first return slot's value
    /// comes back (IV_UNIT for none) and every return slot lands in `self.rets` for multi-return
    /// call sites (read it before the next frame runs).
    pub(package) fn run(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>) IVal {
        if self.bc_can_run(b) && bc_has_back_edge(b) {
            let mut prog = self.bc_compile(b, false);
            return self.bc_run(b, &mut prog, args);
        }
        return self.run_interp(b, args);
    }

    fn run_interp(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>) IVal {
        let env = self.obj_new(b.locals_len() as u32);
        if env == 0 {
            return none();
        }
        self.obj_mut(env).frame = 1;
        self.in_run += 1;
        for i in 0..args.len() {
            let li = b.returns as usize + i;
            if li < b.locals_len() {
                // a reference-typed parameter binds the caller's value WITHOUT a copy: an
                // aggregate handle is the reference, so cloning would sever the aliasing
                let lty = b.local(li as u32).ty;
                let a0 = *args.at(i);
                let mut av = if a0.kind != IV_OBJ && a0.kind != IV_STR && a0.kind != IV_PTR {
                    a0
                } else if self.ref_like(b.module, lty) {
                    a0
                } else {
                    self.obj_clone(a0, 0)
                };
                if av.kind == IV_OBJ || av.kind == IV_PTR {
                    av = self.maybe_slice_wrap(b.module, lty, av);
                }
                self.obj_mut(env).slots.set(li, av);
            }
        }
        // Contract checks run under `-fcontract-checks` and in a proof's runs (`pa_on`) only.
        let all = !self.pa_on && !unsafe (&*self.pkg).contract_checks_run(b.module);
        let mut blk = b.entry;
        if b.contracts.len() != 0 {
            blk = self.past_contract_site(b, blk, all);
        }
        let mut r = none();
        loop {
            if blk as usize >= b.blocks_len() {
                let _ = self.bail();
                break;
            }
            let bb = b.block(blk);
            let mut si: u32 = 0;
            while si < bb.stmt_len && !self.failed {
                let s = b.stmt(bb.stmt_start + si);
                if self.lint_on && self.in_run == 1 {
                    self.top_span = s.span;
                }
                if s.kind == ir::ST_ASSIGN {
                    if !self.tick() {
                        break;
                    }
                    let v = self.rvalue(b, env, s.rvalue);
                    if self.failed {
                        self.note_unsup(
                            b.module,
                            s.span,
                            b.rvalue(s.rvalue).kind,
                            ir::IR_NONE as u8,
                            DefId { module: 0, node: NODE_NONE },
                        );
                        break;
                    }
                    self.write_place(b, env, s.place, v);
                }
                // storage markers and discriminant writes ride the assign/aggregate model
                si += 1;
            }
            if self.failed {
                break;
            }
            if !self.tick() {
                break;
            }
            let t = bb.term;
            if self.lint_on && self.in_run == 1 {
                self.top_span = t.span;
            }
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP {
                blk = t.t0;
                if b.contracts.len() != 0 {
                    blk = self.past_contract_site(b, blk, all);
                }
            } else if t.kind == ir::TM_SWITCH {
                let d = self.operand(b, env, t.a);
                if d.kind != IV_INT && d.kind != IV_BOOL {
                    let _ = self.bail();
                    self.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
                    break;
                }
                let mut target = t.t0;
                for k in 0..t.sw_len {
                    let pair = b.switch_pair((t.sw_start + k) as usize);
                    if (pair >> 32) as i64 == (d.i & 0xFFFFFFFF) {
                        target = (pair & 0xFFFFFFFFu64) as u32;
                        break;
                    }
                }
                blk = target;
            } else if t.kind == ir::TM_ASSERT {
                if t.proved == ir::CP_ASSUME {
                    blk = t.t0;
                    continue;
                }
                let c = self.operand(b, env, t.a);
                if c.kind != IV_BOOL || c.i == 0 {
                    if self.pa_on && !self.failed && c.kind == IV_BOOL {
                        self.assert_failed(b, blk, t.span);
                    }
                    let _ = self.bail();
                    break;
                }
                blk = t.t0;
            } else if t.kind == ir::TM_RETURN {
                self.rets.truncate(0);
                if b.returns != 0 {
                    for ri in 0..b.returns {
                        self.rets.push(self.obj_ref(env).slots[ri as usize]);
                    }
                    r = *self.rets.at(0);
                } else {
                    r = iv_unit();
                }
                break;
            } else if t.kind == ir::TM_CALL {
                if !self.call(b, env, &t) {
                    self.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
                    break;
                }
                blk = t.t0;
            } else {
                let _ = self.bail();
                self.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
                break;
            }
        }
        self.in_run -= 1;
        if self.failed {
            return none();
        }
        return r;
    }

    // The lowered body of `(m, fnode)` under `binds` (a generic instance lowers env-aware, so
    // reflection binders and sizeof folds expand for real), cached for the interpreter's lifetime;
    // -1 = does not lower.
    fn body_of(self: &mut Self, m: ModuleId, fnode: NodeId, binds: &Vector<ISub>, closure: bool) i64 {
        self.note_read(m, fnode);
        let mut bkey = plain_key(m, fnode);
        for i in 0..binds.len() {
            let sb = binds.at(i);
            bkey = (bkey ^ sb.pmod as u64).wrapping_mul(1099511628211u64);
            bkey = (bkey ^ sb.pnode as u64).wrapping_mul(1099511628211u64);
            bkey = (bkey ^ sb.am as u64).wrapping_mul(1099511628211u64);
            bkey = (bkey ^ sb.at as u64).wrapping_mul(1099511628211u64);
        }
        let hit = self.body_find(bkey, m, fnode, binds);
        if hit >= 0 {
            // The checked item needs the body's item whichever item lowered the body first: the
            // edge does not depend on the order the checks ran in.
            if !closure {
                self.note_body_edge(m, fnode);
            }
            let si = hit as usize;
            if self.copy_kept && (self.body_slot[si] & BODY_KEPT) != 0 {
                let owned = self.own_kept(self.body_slot[si] & BODY_MASK);
                self.body_slot.set(si, owned);
            }
            return hit;
        }
        self.st_lookups += 1;
        if binds.len() == 0 && self.keep_view != null {
            // A checked, borrow-checked body the backend will emit as is: execute it in place.
            // Closures are kept under their own node, lowered exactly as lower_closure_body would.
            let ki = (unsafe &*self.keep_view).view(m, fnode);
            if ki >= 0 {
                self.st_kept_hits += 1;
                let mut at = BODY_KEPT | ki as u64;
                if self.copy_kept {
                    at = self.own_kept(ki as u64);
                }
                return self.body_add(bkey, m, fnode, binds, at);
            }
        }
        if binds.len() == 0 && self.parent != null {
            let pi = unsafe (&*self.parent).body_find(bkey, m, fnode, binds);
            if pi >= 0 {
                let ps = unsafe (&*self.parent).body_slot[pi as usize];
                if (ps & (BODY_KEPT | BODY_PARENT)) == 0 {
                    return self.body_add(bkey, m, fnode, binds, BODY_PARENT | ps);
                }
            }
        }
        {
            // an UNCHECKED body must not run: lowering would degrade its widths to i64 and
            // compute wrong values (the AST evaluator's per-node gate refused these silently).
            // The checker records each COMPLETED top-level item; a function's item is itself or
            // its enclosing extend/interface. Closures live inside some checked body's item; the
            // engine only ever reaches one through a value its checked context built.
            if !closure {
                if !self.visible_node(m, fnode) {
                    self.note_missing(m);
                    self.note_body_edge(m, fnode);
                    return -1;
                }
                self.note_body_edge(m, fnode);
            }
        }
        {
            let bn = if closure {
                fnode
            } else {
                self.p().module_ast_const(m).ext(fnode).function.body
            };
            if !self.body_avail(m, bn) {
                return -1;
            }
        }
        if self.p().icost_on && self.cur_item != loader::ITEM_NONE {
            // Item-schedule measurement: a dynamic evaluation edge from the checking item.
            let ci = self.p().idx().items.at(self.cur_item as usize);
            let ce = unsafe &mut *self.p().ctfe_edges.get();
            ce.push(ci.module as u64 << 32 | ci.node as u64);
            ce.push(m as u64 << 32 | fnode as u64);
        }
        let mut lw = self.lowerer(m, fnode);
        for i in 0..binds.len() {
            let sb = *binds.at(i);
            lw.env.push(irl::LSub { pm: sb.pmod, pnode: sb.pnode, am: sb.am, at: sb.at });
        }
        let ok = if closure {
            lw.lower_closure_body(fnode)
        } else {
            lw.lower_fn(fnode)
        };
        if lw.user_err != NODE_NONE {
            // The instance's index list is the program's error: the evaluation traps with it.
            self.it_trap(IT_TRAP_PANIC, lw.user_msg);
            return -1;
        }
        if !ok {
            self.lower_refused(&lw);
            return -1;
        }
        if self.deferred {
            return -1; // a fold it ran was dropped (`defer_retry`): lower it again
        }
        self.st_fresh += 1;
        if binds.len() != 0 {
            self.st_fresh_generic += 1;
        } else if self.keep_view != null {
            self.st_fresh_miss += 1;
        }
        self.bodies.push(Box::new(lw));
        return self.body_add(bkey, m, fnode, binds, self.bodies.len() as u64 - 1);
    }

    /// The slot that caches the body of `(m, fnode)` under `binds`, whose key hashes to `h`
    /// (`body_of`); -1 when none does. The hash only selects a slot: a hit compares the whole key,
    /// so a hash two keys share is a miss, never another key's body.
    pub(package) fn body_find(self: &Self, h: u64, m: ModuleId, fnode: NodeId, binds: &Vector<ISub>) i64 {
        let mut si: usize = 0;
        switch self.body_ix.get(&h) {
            Some(v) => {
                si = (*v) as usize;
            },
            None => {
                return -1;
            },
        }
        let k = self.body_def[si];
        if k.def != (m as u64 << 32 | fnode as u64) || k.bn as usize != binds.len() {
            return -1;
        }
        for i in 0..binds.len() {
            let a = self.body_binds[k.b0 as usize + i];
            let b = *binds.at(i);
            if a.pmod != b.pmod || a.pnode != b.pnode || a.am != b.am || a.at != b.at {
                return -1;
            }
        }
        return si as i64;
    }

    /// Record a new slot for the body of `(m, fnode)` under `binds`, hashing to `h`, whose lowering
    /// is `at` (`body_slot`); a slot whose key shares `h` leaves the index. The new slot's index.
    pub(package) fn body_add(self: &mut Self, h: u64, m: ModuleId, fnode: NodeId, binds: &Vector<ISub>, at: u64) i64 {
        self.body_slot.push(at);
        self.body_keys.push(h);
        self.body_plain.push(pick(binds.len() == 0, m as u64 << 32 | fnode as u64, PLAIN_NONE));
        self.body_def.push(
            BodyKey { def: m as u64 << 32 | fnode as u64, b0: self.body_binds.len() as u32, bn: binds.len() as u32 },
        );
        for i in 0..binds.len() {
            self.body_binds.push(*binds.at(i));
        }
        self.body_ix.insert(h, self.body_keys.len() as u64 - 1);
        return self.body_keys.len() as i64 - 1;
    }

    // The dynamic item edge from the item the checker is on to the item of the body this engine
    // needs (`NeedsItem`): one record per pair, in the package's bounded set. Only the master
    // engine records (task engines share the package without a lock), and only while a check
    // names its item.
    fn note_dyn_edge(self: &mut Self, m: ModuleId, item9: NodeId) {
        self.note_item_edge(self.p().item_of(m, item9));
    }

    // `note_dyn_edge` to the item of function `fnode` of module `m`: itself or its extend or interface.
    // Function `(m, fnode)`'s body runs: into `reads` when it lives in the body arena or past the
    // declarations (another module reads it through a call alone, `driver::tuc::Shapes`); a closure there
    // counts as its whole module (NODE_NONE).
    fn note_read(self: &mut Self, m: ModuleId, fnode: NodeId) {
        if self.reads == null && self.rd_cap == 0 {
            return;
        }
        let key = m as u64 << 32 | if (fnode & NODE_BODY) != 0 || closure_past_decls(self.p(), m, fnode) {
            NODE_NONE
        } else {
            fnode
        };
        if key == self.reads_last {
            return;
        }
        self.reads_last = key;
        let ba = switch self.reads_ba.get(&key) {
            Some(b) => *b,
            None => {
                let mut b = true;
                if (fnode & NODE_BODY) == 0 {
                    let a = self.p().module_ast_const(m);
                    b = key as NodeId == NODE_NONE || a.valid(fnode) && a.at_const(fnode).kind == NodeKind::NODE_FUNCTION && a.ext(
                        fnode,
                    ).function.body != NODE_NONE && (Ast::in_body(a.ext(fnode).function.body) || a.past_decls(
                        a.ext(fnode).function.body,
                    ));
                }
                self.reads_ba.insert(key, b);
                b
            },
        };
        if ba {
            self.note_key(key);
        }
    }

    // Function `key` (`note_read`) into the capture of the values computing and into `reads` under the
    // site the value counts for (`read_site`), once per site; not while a constant item's value
    // computes: that value counts (`val_note`).
    fn note_key(self: &mut Self, key: u64) {
        let site = self.read_site();
        if (site & RD_VAL) != 0 {
            return;
        }
        if self.rd_cap != 0 {
            self.rd_log.push(key);
        }
        if (site & RD_BODY) != 0 {
            let o = self.read_owner();
            if o != u64::MAX {
                let pe = vmix(vmix(0x243F6A8885A308D3u64, o), key);
                if self.breads != null && !self.breads_seen.contains(&pe) {
                    self.breads_seen.insert(pe);
                    unsafe (*self.breads).push(o);
                    unsafe (*self.breads).push(key);
                }
                return;
            }
        }
        let e = (site & 0xFFFF) as u64 << 48 | key;
        if self.reads != null && !self.reads_seen.contains(&e) {
            self.reads_seen.insert(e);
            unsafe (*self.reads).push(e);
        }
    }

    // The module whose code or declarations the value being computed reaches: the innermost memoized
    // value's (a constant's, a folded expression's), else the running evaluation's (`eval_reset`), else
    // the item under check's; with RD_VAL when that value is a constant item's.
    const fn read_site(self: &Self) u32 {
        if self.rd_sites.len() != 0 {
            return self.rd_sites[self.rd_sites.len() - 1];
        }
        if self.entry_site != loader::CE_SITE_NONE {
            return self.entry_site;
        }
        if self.cur_item != loader::ITEM_NONE && self.cur_item as usize < self.p().idx().items.len() {
            return self.p().idx().items.at(self.cur_item as usize).module;
        }
        return loader::CE_SITE_NONE;
    }

    // The function whose body holds the node the innermost memoized value computing is of (`read_site`),
    // u64::MAX when none or not known.
    const fn read_owner(self: &Self) u64 {
        if self.rd_owner.len() != 0 {
            return self.rd_owner[self.rd_owner.len() - 1];
        }
        return u64::MAX;
    }

    // The functions memo `key`'s value read when it computed (`rdeps`), read again: a hit of the memo.
    // They count for the memo's module, the value's own site, whoever reads it (`read_site`). A constant
    // item's memo has none: its value counts (`val_note`).
    fn note_deps(self: &mut Self, key: u64) {
        if self.reads == null && self.rd_cap == 0 {
            return;
        }
        let ds = switch self.rdeps.get(&key) {
            Some(v) => v.clone(),
            None => {
                return;
            },
        };
        self.rd_sites.push(self.site_of(key, false));
        self.rd_owner.push(self.owner_fn(key));
        for i in 0..ds.len() {
            self.note_key(ds[i]);
        }
        let _ = self.rd_sites.pop();
        let _ = self.rd_owner.pop();
    }

    // Memoized value `key` (`module << 32 | node`) starts computing: the capture's mark (`rd_leave`); its
    // module is the site of its reads, `val` when the value is a constant item's.
    fn rd_enter(self: &mut Self, key: u64, val: bool) usize {
        self.rd_cap += 1;
        self.rd_sites.push(self.site_of(key, val));
        self.rd_owner.push(self.owner_fn(key));
        self.reads_last = u64::MAX;
        return self.rd_log.len();
    }

    // Memo `key`'s value computed from mark `mk` (`rd_enter`): its functions into `rdeps`. A constant item's
    // keeps none, and what its run captured leaves the enclosing captures too: a hit of it reads nothing
    // again (`note_deps`), so an enclosing value reads the same whichever computed the constant first.
    fn rd_leave(self: &mut Self, key: u64, mk: usize) {
        if (self.rd_sites[self.rd_sites.len() - 1] & RD_VAL) != 0 {
            self.rd_log.truncate(mk);
        } else {
            let mut ds = Vector::<u64>::new();
            for i in mk..self.rd_log.len() {
                ds.push(self.rd_log[i]);
            }
            // A key that computes again (a node's lists under other bindings) keeps the union.
            if let Some(old) = self.rdeps.get(&key) {
                ds.extend_copy(old);
            }
            ds.sort();
            ds.dedup();
            if ds.len() != 0 {
                self.rdeps.insert(key, ds);
            }
        }
        self.rd_cap -= 1;
        let _ = self.rd_sites.pop();
        let _ = self.rd_owner.pop();
        self.reads_last = u64::MAX;
        if self.rd_cap == 0 {
            self.rd_log.truncate(0);
        }
    }

    // The read site of an evaluation of node `key` (`module << 32 | node`): its module, with RD_VAL when it
    // computes a constant item's value (`val`) and RD_BODY when the node lies in a function body (the body
    // arena, or past the declarations: a pinned body).
    fn site_of(self: &Self, key: u64, val: bool) u32 {
        let m = (key >> 32) as usize;
        let n = key as NodeId;
        let p = self.p();
        let mut body = (n & NODE_BODY) != 0;
        if !body && m < p.modules.len() && p.modules.at(m).has_ast {
            body = p.module_ast_const(m as ModuleId).past_decls(n);
        }
        return m as u32 | pick(val, RD_VAL, 0) | pick(body, RD_BODY, 0);
    }

    // The function (`module << 32 | node`) whose body holds node `key` (`module << 32 | node`), u64::MAX when
    // the node lies in no function's body or the item holding it is no function (an interface owns its
    // members' default bodies): its evaluations count for the function's code alone (`note_key`).
    fn owner_fn(self: &Self, key: u64) u64 {
        let m = (key >> 32) as ModuleId;
        if (self.site_of(key, false) & RD_BODY) == 0 {
            return u64::MAX;
        }
        let it = gitems::owner_of(self.p(), m, key as NodeId);
        if it == loader::ITEM_NONE {
            return u64::MAX;
        }
        let item = self.p().idx().items.at(it as usize);
        if item.kind != loader::ItemKind::IK_FUNCTION as u8 && item.kind != loader::ItemKind::IK_METHOD as u8 {
            return u64::MAX;
        }
        return m as u64 << 32 | item.node as u64;
    }

    // The constant item (`module << 32 | node`) whose initializer is node `key` (`module << 32 | node`),
    // else u64::MAX: the module's constant items, which a `static mut` is not, indexed on first use. Its
    // value is the initializer's whole value: an evaluation of `key` counts by it (`val_note`).
    fn init_of(self: &mut Self, key: u64) u64 {
        let m = (key >> 32) as u32;
        if !self.cinit_mods.contains(&m) {
            self.cinit_mods.insert(m);
            let p = self.p();
            if p.sched.built && m as usize + 1 < p.idx().mod_items.len() && p.modules.at(m as usize).has_ast {
                let a = p.module_ast_const(m as ModuleId);
                for i in p.idx().mod_items[m as usize]..p.idx().mod_items[m as usize + 1] {
                    let it = p.idx().items.at(i as usize);
                    if it.kind != loader::ItemKind::IK_CONST as u8 && it.kind != loader::ItemKind::IK_ASSOC_CONST as u8 || !a.valid(
                        it.node,
                    ) || a.at_const(it.node).kind != NodeKind::NODE_CONST {
                        continue;
                    }
                    let cd = a.at_const(it.node).as_const_def();
                    if !cd.is_static_mut && !cd.is_extern && cd.value != NODE_NONE {
                        self.cinit.insert(m as u64 << 32 | cd.value as u64, m as u64 << 32 | it.node as u64);
                    }
                }
            }
        }
        return switch self.cinit.get(&key) {
            Some(k) => *k,
            None => u64::MAX,
        };
    }

    // Constant item value `key` (`module << 32 | node`, u64::MAX for none) computed (`ok`): `v` into `vals`
    // with its hash (`val_hash`). A failure records nothing: one that holds fails the build, and one the
    // schedule caused (a body not checked yet, a dropped attempt) is tried again.
    fn val_note(self: &mut Self, key: u64, v: IVal, ok: bool) {
        if self.vals == null || !ok || self.deferred || key == u64::MAX {
            return;
        }
        let h = self.val_hash(v);
        unsafe (*self.vals).push(key);
        unsafe (*self.vals).push(h);
    }

    // The hash of value `v` and of every object it holds or points to, each numbered in the order a walk
    // from `v` first meets it: kinds, payloads, string text, function identities, object shapes, and
    // types by structure (`gitems::type_hash`), so that equal values hash equal whatever their ids.
    fn val_hash(self: &Self, v: IVal) u64 {
        let mut ord = Map::<u32, u32>::new();
        let mut objs = Vector::<u32>::new();
        let mut h = self.val_mix(0x6A09E667F3BCC909u64, v, &mut ord, &mut objs);
        let mut k: usize = 0;
        while k < objs.len() {
            let o = self.obj_ptr(objs[k]);
            k += 1;
            if o == null {
                h = vmix(h, 0xDEAD);
                continue;
            }
            let ob = unsafe &*o;
            h = vmix(h, ob.slots.len() as u64);
            h = vmix(
                h,
                ob.is_enum as u64 | ob.heap as u64 << 8 | ob.clos as u64 << 16 | ob.item as u64 << 24 | ob.nargs as u64 << 32 | ob.dead as u64 << 40,
            );
            h = vmix(vmix(vmix(h, ob.uactive as u64), self.mod_decl_key(ob.dm, ob.dn)), ob.bytes ^ ob.esz << 40);
            if ob.clos != 0 {
                h = vmix(h, self.node_text(ob.dm, ob.dn));
            }
            h = gitems::type_hash(self.p(), ob.em, ob.et, h);
            for i in 0..ob.nargs as usize {
                h = gitems::type_hash(self.p(), ob.am[i], ob.at[i], h);
            }
            for i in 0..ob.slots.len() {
                h = self.val_mix(h, ob.slots[i], &mut ord, &mut objs);
            }
        }
        return h;
    }

    // `val_hash`'s step for value `v`: an object it holds or points to by its walk number.
    fn val_mix(self: &Self, h: u64, v: IVal, ord: &mut Map<u32, u32>, objs: &mut Vector<u32>) u64 {
        let mut x = gitems::type_hash(self.p(), v.tm, v.ty, vmix(h, v.kind));
        if v.kind == IV_FLOAT {
            return vmix(x, v.f.to_bits());
        }
        if v.kind == IV_STR {
            let src = self.src_of(v.tm);
            let s = (v.i >> 32) as usize;
            let e = (v.i & 0xFFFFFFFF) as usize;
            if s > e || e > src.len() {
                return vmix(x, 0xDEAD);
            }
            return vmix(vmix(x, v.f.to_bits()), fnv(src.slice(s, e)));
        }
        if v.kind == IV_FN {
            // A function of the body arena or past the declarations by its text too (`node_text`),
            // and by canonical module path rather than `ModuleId` so load order does not perturb `ce_vals`.
            let fm = (v.i >> 32) as ModuleId;
            let fn_node = v.i as NodeId;
            return vmix(vmix(x, self.mod_decl_key(fm, fn_node)), self.node_text(fm, fn_node));
        }
        let id = if v.kind == IV_OBJ {
            v.i as u32
        } else if v.kind == IV_PTR {
            pv_obj(v)
        } else {
            0
        };
        if id == 0 {
            return vmix(x, v.i as u64);
        }
        let n = switch ord.get(&id) {
            Some(k) => *k,
            None => {
                let k = objs.len() as u32;
                ord.insert(id, k);
                objs.push(id);
                k
            },
        };
        x = vmix(x, n);
        if v.kind == IV_PTR {
            x = vmix(x, pv_off(v));
        }
        return x;
    }

    // Load-order-independent identity of `(m, n)` (canonical module path hash + node id), or 0 when shapeless.
    const fn mod_decl_key(self: &Self, m: ModuleId, n: NodeId) u64 {
        if n == 0 || n == NODE_NONE {
            return 0;
        }
        let mh = if m as usize < self.p().modules.len() {
            fnv(&self.p().modules.at(m as usize).path)
        } else {
            m as u64
        };
        return vmix(mh, n);
    }

    // The hash of the text of node `n` of module `m` when it lives in the body arena or past the
    // declarations, whose numbering a body edit changes; else 0.
    const fn node_text(self: &Self, m: ModuleId, n: NodeId) u64 {
        if m as usize >= self.p().modules.len() || !self.p().modules.at(m as usize).has_ast {
            return 0;
        }
        let a = self.p().module_ast_const(m);
        if !a.valid(n) || (n & NODE_BODY) == 0 && !a.past_decls(n) {
            return 0;
        }
        let sp = a.at_const(n).span;
        let src = self.src_of(m);
        if sp.start > sp.end || sp.end as usize > src.len() {
            return 0;
        }
        return fnv(src.slice(sp.start as usize, sp.end as usize));
    }

    fn note_body_edge(self: &mut Self, m: ModuleId, fnode: NodeId) {
        if !self.dyn_rec || self.cur_item == loader::ITEM_NONE {
            return;
        }
        let key = m as u64 << 32 | fnode as u64;
        if self.cur_item == self.edge_item {
            if key == self.edge_last || self.edge_seen.contains(&key) {
                return;
            }
        } else {
            self.edge_item = self.cur_item;
            self.edge_seen.clear();
        }
        self.edge_last = key;
        self.edge_seen.insert(key);
        let mut cont = NODE_NONE;
        let item9 = pick(self.container_of(m, fnode, &mut cont) == 0, fnode, cont);
        self.note_dyn_edge(m, item9);
    }

    // `note_dyn_edge` to item `callee`.
    fn note_item_edge(self: &mut Self, callee: loader::ItemId) {
        if !self.dyn_rec || self.cur_item == loader::ITEM_NONE {
            return;
        }
        let caller = self.cur_item;
        if caller == loader::ITEM_NONE || callee == loader::ITEM_NONE || caller == callee {
            return;
        }
        unsafe (*self.p().sched.dyn_edges.get()).insert(caller as u64 << 32 | callee as u64);
    }

    /// Name the reader of the evaluations that follow (under the engine lock): the item under
    /// check and its dependency components. ITEM_NONE sees everything.
    pub(package) const fn set_reader(self: &mut Self, item: loader::ItemId, r: *mut gitems::Reach) {
        self.cur_item = item;
        // Another item: another site (`read_site`).
        self.reads_last = u64::MAX;
        self.reach = r;
        self.lsvc.ev = self;
    }

    // Record why lowering `lw` failed: an error type, or a node whose item the reader does not see
    // checked (`Lowerer::checked_here`): the module and the dynamic edge to that item, as a refused body.
    fn lower_refused(self: &mut Self, lw: &irl::Lowerer) {
        self.err_refused = self.err_refused || lw.failed_on_error_type();
        if lw.need_n != NODE_NONE {
            self.note_missing(lw.need_m);
            let it = gitems::owner_of(self.p(), lw.need_m, lw.need_n);
            if it != loader::ITEM_NONE {
                self.note_item_edge(it);
            }
        }
    }

    // A lowering for this engine: what it reads of other items follows the reader (`read_for`).
    fn lowerer(self: &Self, m: ModuleId, owner: NodeId) irl::Lowerer {
        let mut lw = irl::Lowerer::new(self.pkg, m, owner);
        lw.read_for(self);
        return lw;
    }

    /// Is the checked state of node `n` of module `m` visible to the reader (`gitems::visible`
    /// over the node's owning item)? A node past every item range (an appended desugar) is.
    pub(package) fn visible_node(self: &Self, m: ModuleId, n: NodeId) bool {
        if self.cur_item == loader::ITEM_NONE {
            return true;
        }
        let t = gitems::owner_of(self.p(), m, n);
        if t == loader::ITEM_NONE {
            return true;
        }
        return gitems::visible(self.p(), self.cur_item, t, unsafe &mut *self.reach);
    }

    // Whether the reader may read extend `ext` of module `m` as checked (then under the module's write
    // lock); else a refusal, as
    // `body_of`'s: the evaluation fails, and no answer stands on the extend's unchecked header.
    fn ext_readable(self: &mut Self, m: ModuleId, ext: NodeId) bool {
        if self.visible_node(m, ext) {
            let _ = self.p().module_ast_const(m); // the module's write lock in a parallel type check
            return true;
        }
        self.note_missing(m);
        self.note_dyn_edge(m, ext);
        return self.fail();
    }

    // Record that module `m`'s body syntax was refused.
    fn note_missing(self: &mut Self, m: ModuleId) {
        while self.body_missing.len() <= m as usize {
            self.body_missing.push(false);
        }
        self.body_missing.set(m as usize, true);
        self.body_miss_n += 1;
    }

    // True when node `id` of module `m` can be lowered or scanned: a module-arena node always, a
    // body-arena node while its arena is live with a type table covering it (a released arena,
    // or one parsed back and not checked yet, refuses: the LSP round runs the demander again).
    fn body_avail(self: &mut Self, m: ModuleId, id: NodeId) bool {
        if !Ast::in_body(id) {
            return true;
        }
        let a = self.p().module_ast_const(m);
        let ok = !a.b.released && a.b.types.len() >= a.b.nodes.len();
        if !ok && !self.lint_on {
            self.note_missing(m);
        }
        return ok;
    }

    // An owned compact copy of kept slot `ki` (see `copy_kept`): its index in `bodies`.
    fn own_kept(self: &mut Self, ki: u64) u64 {
        let kl: *const irl::KeptBody = (unsafe &*self.keep_view).kept.at(ki as usize);
        let mut kc = irl::KeptBody::copy(unsafe &(*kl).body, unsafe &(*kl).closures);
        let lw = irl::Lowerer::take_kept(self.pkg, &mut kc);
        self.bodies.push(Box::new(lw));
        return self.bodies.len() as u64 - 1;
    }

    // The body a body_of slot names.
    fn body_at(self: &Self, bidx: i64) *const ir::CoreBody {
        let sl = self.body_slot[bidx as usize];
        if (sl & BODY_KEPT) != 0 {
            assert(self.keep_view != null);
            return &(unsafe &*self.keep_view).kept.at((sl & BODY_MASK) as usize).body;
        }
        if (sl & BODY_PARENT) != 0 {
            return &(unsafe &*self.parent).bodies.at((sl & BODY_MASK) as usize).get().body;
        }
        return &self.bodies.at(sl as usize).get().body;
    }

    /// Open the read-only view of `keep` (see `keep_view`). The keep must not add, move, or take a
    /// body until `keep_view_clear`; `Keep.viewers` enforces it.
    pub(package) fn keep_view_set(self: &mut Self, keep: *mut irl::Keep) {
        assert(self.keep_view == null);
        self.eng_enter();
        unsafe (*keep).viewers += 1;
        self.keep_view = keep;
        self.eng_leave();
    }

    /// Fold a finished per-task engine's lookup counters into this (master) engine.
    pub(package) fn st_absorb(self: &mut Self, other: &Interp) {
        self.eng_enter();
        self.st_lookups += other.st_lookups;
        self.st_kept_hits += other.st_kept_hits;
        self.st_fresh += other.st_fresh;
        self.st_fresh_generic += other.st_fresh_generic;
        self.st_fresh_miss += other.st_fresh_miss;
        // A fold that failed on a private engine is reported like one that failed here: which
        // engine ran a job is scheduling, and diagnostics must not depend on it.
        for i in 0..other.fold_errs.len() {
            let r = other.fold_errs.at(i);
            let key = r.m as u64 << 32 | r.id as u64;
            if !self.fold_seen.contains(&key) {
                self.fold_seen.insert(key);
                let mut d = String::new();
                d.push_string(&r.detail);
                self.fold_errs.push(IFoldErr { m: r.m, id: r.id, span: r.span, kind: r.kind, detail: d });
            }
        }
        self.eng_leave();
    }

    /// Close the view: every slot that pointed into the keep leaves the index, so a later lookup
    /// lowers its own copy (the keep's bodies are about to move into the emitter). The driver's
    /// constant pass after this point re-lowers, while the syntax is live, every body an emission
    /// evaluation can reach.
    pub(package) fn keep_view_clear(self: &mut Self) {
        if self.keep_view == null {
            return;
        }
        self.eng_enter();
        for i in 0..self.body_slot.len() {
            if (self.body_slot[i] & BODY_KEPT) != 0 {
                // the index entry of its hash may name another key's slot: only its own leaves
                let h = self.body_keys[i];
                let own = switch self.body_ix.get(&h) {
                    Some(v) => *v == i as u64,
                    None => false,
                };
                if own {
                    let _ = self.body_ix.remove(&h);
                }
                self.body_slot.set(i, 0);
                self.body_plain.set(i, PLAIN_NONE);
            }
        }
        self.bc_progs.clear();
        self.bc_idx.clear();
        self.pa_bc_body = null;
        self.pa_bc_prog = None;
        let kp = self.keep_view;
        assert(unsafe (*kp).viewers > 0);
        unsafe (*kp).viewers -= 1;
        self.keep_view = null;
        self.eng_leave();
    }

    /// The extent of the callee cache now (see `release_pass`).
    pub(package) const fn body_mark(self: &Self) BodyMark {
        return BodyMark { slots: self.body_slot.len(), boxes: self.bodies.len() };
    }

    /// Between two evaluations, free what the evaluations since `mark` left behind: the dead-object
    /// storage the object store retains for reuse (`IT_RETAIN_SLOTS`), and every callee cached past
    /// `mark` that a later miss finds again: a view of the keep, or a box lowered from module-arena
    /// syntax. A box lowered from a body arena stays, since that arena may be released before the
    /// next reader. Lowering is a function of the syntax and the frozen facts, so a later miss gets
    /// the same body.
    pub(package) fn release_pass(self: &mut Self, mark: BodyMark) {
        assert(self.nframes == 0 && self.in_run == 0 && self.ndepth == 0, "release_pass runs between evaluations");
        assert(mark.slots <= self.body_slot.len() && mark.boxes <= self.bodies.len(), "a mark of this cache");
        self.objs = UnsafeCell::<Vector<IObj>>::new(Vector::<IObj>::new());
        self.slot_cap = 0;
        self.objs_live = 0;
        self.live_slots = 0;
        self.free_ids = Vector::<u32>::new();
        self.alog = Vector::<u32>::new();
        self.zcell = 0;
        self.bc_progs.clear();
        self.bc_idx.clear();
        self.pa_bc_body = null;
        self.pa_bc_prog = None;
        // Slots past the mark leave the index, then the kept ones move down (their boxes too),
        // and the index takes each back where no older slot holds its hash.
        for i in mark.slots..self.body_slot.len() {
            let h = self.body_keys[i];
            let own = switch self.body_ix.get(&h) {
                Some(v) => *v == i as u64,
                None => false,
            };
            if own {
                let _ = self.body_ix.remove(&h);
            }
        }
        let mut w = mark.slots;
        let mut nb = mark.boxes;
        let mut wb = if mark.slots < self.body_def.len() {
            self.body_def[mark.slots].b0 as usize
        } else {
            self.body_binds.len()
        };
        for i in mark.slots..self.body_slot.len() {
            let sl = self.body_slot[i];
            let k = self.body_def[i];
            if (sl & (BODY_KEPT | BODY_PARENT)) != 0 || !Ast::in_body((k.def & 0xFFFFFFFFu64) as NodeId) {
                continue;
            }
            assert(sl >= nb as u64, "boxes past the mark follow their slots in order");
            self.bodies.swap(nb, sl as usize);
            for j in 0..k.bn as usize {
                self.body_binds.set(wb + j, self.body_binds[k.b0 as usize + j]);
            }
            self.body_slot.set(w, nb as u64);
            self.body_keys.set(w, self.body_keys[i]);
            self.body_plain.set(w, self.body_plain[i]);
            self.body_def.set(w, BodyKey { def: k.def, b0: wb as u32, bn: k.bn });
            if !self.body_ix.contains_key(&self.body_keys[w]) {
                self.body_ix.insert(self.body_keys[w], w as u64);
            }
            w += 1;
            nb += 1;
            wb += k.bn as usize;
        }
        self.body_slot.truncate(w);
        self.body_keys.truncate(w);
        self.body_plain.truncate(w);
        self.body_def.truncate(w);
        self.body_binds.truncate(wb);
        self.bodies.truncate(nb);
    }

    // Every interpreted call takes its argument vector from a pool (one per live frame), so the
    // hot path allocates only while the call depth grows.
    fn call(self: &mut Self, b: &ir::CoreBody, env: u32, t: &ir::Terminator) bool {
        let mut args = Vector::<IVal>::new();
        switch self.argpool.pop() {
            Some(v) => {
                args = v;
            },
            None => {},
        }
        args.clear();
        let ok = self.call_in(b, env, t, &mut args);
        self.argpool.push(args);
        return ok;
    }

    // A failure at or below a `const fn`: it carries the const-fn guarantee, and once the package
    // is fully typed a silent failure becomes the definite trap.
    fn constfn_fail(self: &mut Self) {
        if self.trap.len() == 0 && self.all_typed {
            let mut text = String::from_str("a 'const fn' hit an operation the compile-time evaluator does not support");
            if self.unsup_ticks == self.ticks && (self.unsup_rv != ir::IR_NONE as u8 || self.unsup_term != ir::IR_NONE as u8) {
                text.push_str(": ");
                self.unsup_text(&mut text);
            }
            self.it_trap_text(IT_TRAP_UNSUPPORTED, text);
        }
        self.trap_in_constfn = true;
    }

    // Record the innermost operation of a silent failure: the first frame to see the failure at this
    // count (`ticks`) is the one that ran it; the frames it unwinds through see the same count.
    const fn note_unsup(self: &mut Self, m: ModuleId, sp: tok::Span, rv: u8, term: u8, callee: DefId) {
        if self.trap.len() != 0 || self.unsup_ticks == self.ticks && (self.unsup_rv != ir::IR_NONE as u8 || self.unsup_term != ir::IR_NONE as u8) {
            return;
        }
        self.unsup_ticks = self.ticks;
        self.unsup_rv = rv;
        self.unsup_term = term;
        self.unsup_callee = callee;
        self.unsup_m = m;
        self.unsup_span = sp;
    }

    // The operation `note_unsup` recorded, and where: `the call of 'get' (map.spc:640)`.
    @cold
    fn unsup_text(self: &mut Self, out: &mut String) {
        let rv = self.unsup_rv;
        if self.unsup_term == ir::TM_CALL && self.unsup_callee.node != NODE_NONE {
            let ca = self.p().module_ast_const(self.unsup_callee.module);
            let nd = ca.at_const(self.unsup_callee.node);
            out.push_str("the call of '");
            if nd.kind == NodeKind::NODE_FUNCTION {
                let nsp = ca.at_const(ca.ext_name(self.unsup_callee.node)).as_data.name.text;
                out.push_str(self.src_of(self.unsup_callee.module).slice(nsp.start as usize, nsp.end as usize));
            }
            out.push_str("'");
        } else if self.unsup_term == ir::TM_CALL {
            out.push_str("a call of a function value");
        } else if self.unsup_term == ir::TM_SWITCH {
            out.push_str("a switch on a value with no compile-time integer");
        } else if self.unsup_term != ir::IR_NONE as u8 {
            out.push_str("a control transfer");
        } else if rv == ir::RV_USE {
            out.push_str("a read of a value");
        } else if rv == ir::RV_UNARY || rv == ir::RV_BINARY {
            out.push_str("an operator");
        } else if rv == ir::RV_CAST {
            out.push_str("a conversion");
        } else if rv == ir::RV_REF || rv == ir::RV_ADDR {
            out.push_str("a borrow");
        } else if rv == ir::RV_AGGREGATE || rv == ir::RV_REPEAT {
            out.push_str("an aggregate");
        } else if rv == ir::RV_DYN {
            out.push_str("a dyn value");
        } else if rv == ir::RV_CLOSURE {
            out.push_str("a closure");
        } else if rv == ir::RV_INTRINSIC {
            out.push_str("an intrinsic");
        } else if rv == ir::RV_SIMD {
            out.push_str("a vector operation");
        } else {
            out.push_str("a length, discriminant or slice");
        }
        let m = self.unsup_m;
        if !self.line_tabs.contains_key(&m) {
            let starts = diag::line_starts_of(&self.p().modules.at(m as usize).source);
            self.line_tabs.insert(m, starts);
        }
        let line = diag::line_in(self.line_tabs.get(&m).unwrap(), self.unsup_span.start);
        let f = self.p().modules.at(m as usize).file.as_str();
        let mut base: usize = 0;
        for i in 0..f.len() {
            if f.byte_at(i) == 47 || f.byte_at(i) == 92 {
                base = i + 1;
            }
        }
        out.format_into(" ({}:{})", f.slice(base, f.len()), line);
    }

    // Bind extend `ext`'s generic parameters from receiver type `rty` of module `m`; false when
    // `rty` is not a receiver or the binding fails.
    fn bind_extend_from(self: &mut Self, binds: &mut Vector<ISub>, m: ModuleId, rty: TypeId, fm: ModuleId, ext: NodeId) bool {
        let mut rdm: ModuleId = 0;
        let mut rdn = NODE_NONE;
        let mut rn: u8 = 0;
        let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        if !self.recv_of(m, rty, &mut rdm, &mut rdn, &mut rn, &mut ram[0], &mut rat[0]) {
            return false;
        }
        // Only an instance of the extended declaration binds its parameters.
        let xa = self.p().module_ast_const(fm);
        let pat = self.tof(fm, xa, xa.ext(ext).extend_def.target_type);
        let mut pi = TyInstance {};
        if pat != TYPE_NONE && xa.targs_of(pat, &mut pi) && (pi.module != rdm || pi.decl != rdn) {
            return false;
        }
        return self.bind_extend(binds, fm, ext, rn, &ram[0], &rat[0]);
    }

    // Bind the `n` generic parameters `ids` of module `fm` to the call's type arguments from
    // `start` in `b.targ_pool`; false when one is not concrete or is '@no_const' (outside the
    // const contract).
    fn bind_targs(
        self: &mut Self,
        binds: &mut Vector<ISub>,
        b: &ir::CoreBody,
        start: u32,
        fm: ModuleId,
        ids: []NodeId,
        n: u32,
    ) bool {
        for i in 0..n {
            let mut am2: ModuleId = 0;
            let mut at2 = TYPE_NONE;
            if !self.rty_ground(b.module, b.targ_pool[(start + i) as usize], &mut am2, &mut at2) {
                return false;
            }
            if self.ty_no_const(am2, at2, 0) {
                return false;
            }
            if !self.subst_add(binds, fm, ids[i as usize], am2, at2) {
                return false;
            }
        }
        return true;
    }

    // The implicit borrow of a receiver passed by value to a reference parameter (`x.get()` for
    // `get(self: &Self)`, which the emitter spells `&x`): a pointer to the place it was read from, as
    // `&x` gives, or to a new cell for a temporary scalar. An aggregate's handle is no reference: a
    // callee that stores it (`Entry { map: self }`) and copies the aggregate holding it would copy
    // the referent.
    fn autoref_args(
        self: &mut Self,
        b: &ir::CoreBody,
        env: u32,
        t: &ir::Terminator,
        fm: ModuleId,
        fnode: NodeId,
        args: &mut Vector<IVal>,
    ) bool {
        let fa = self.p().module_ast_const(fm);
        let ps = fa.ext(fnode).function.params;
        let n = (t.args_len as usize).min(ps.len as usize);
        for i in 0..n {
            let v = *args.at(i);
            if i == 0 && v.kind == IV_PTR {
                // A by-value scalar receiver reached through a reference (`x.wrapping_sub(1)` with
                // `x: &u32`): the call reads the referent, as the emitted C does.
                let pn0 = fa.at_const(fa.list(ps)[0]);
                let pt0 = if pn0.kind == NodeKind::NODE_PARAMETER && pn0.as_data.parameter.ty != NODE_NONE {
                    self.tof(fm, fa, pn0.as_data.parameter.ty)
                } else {
                    TYPE_NONE
                };
                let ot = b.operand(b.oper_arg(t.args_start as usize)).ty;
                if pt0 != TYPE_NONE && fa.type_at(pt0).kind == TypeKind::TYPE_BUILTIN && ot != TYPE_NONE && self.p().module_ast_const(
                    b.module,
                ).type_at(ot).kind == TypeKind::TYPE_REFERENCE {
                    let mut lv = none();
                    if !self.loadp(v, &mut lv) {
                        return false;
                    }
                    args.set(0, lv);
                }
                continue;
            }
            if v.kind == IV_PTR {
                continue;
            }
            let pn = fa.at_const(fa.list(ps)[i]);
            if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
                continue;
            }
            let pty = self.tof(fm, fa, pn.as_data.parameter.ty);
            if pty == TYPE_NONE || fa.type_at(pty).kind != TypeKind::TYPE_REFERENCE {
                continue;
            }
            let op = b.operand(b.oper_arg(t.args_start as usize + i));
            if v.kind == IV_OBJ && op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                // A constant aggregate: nothing else names it, so its handle is its referent.
                continue;
            }
            let mut obj: u32 = 0;
            let mut slot: u32 = 0;
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                if !self.resolve_place(b, env, op.data, &mut obj, &mut slot) {
                    return false;
                }
            } else {
                obj = self.obj_new(1);
                if obj == 0 {
                    return false;
                }
                self.obj_mut(obj).slots.set(0, v);
            }
            args.set(i, iv_ptr(fm, pty, obj, slot));
        }
        return true;
    }

    fn call_in(self: &mut Self, b: &ir::CoreBody, env: u32, t: &ir::Terminator, args: &mut Vector<IVal>) bool {
        let mut fm = t.callee.module;
        let mut fnode = t.callee.node;
        if t.is_variadic {
            return self.fail();
        }
        for i in 0..t.args_len {
            let opid = b.oper_arg((t.args_start + i) as usize);
            let v = self.operand(b, env, opid);
            if self.failed {
                return false;
            }
            args.push(v);
        }
        let mut closure = false;
        let mut clos_tm: ModuleId = 0;
        let mut clos_ty = TYPE_NONE;
        if fnode == NODE_NONE {
            // indirect call: a function value or a closure environment
            let fv = self.operand(b, env, t.a);
            if self.failed {
                return false;
            }
            if fv.kind == IV_FN {
                fm = (fv.i >> 32) as ModuleId;
                fnode = (fv.i & 0xFFFFFFFF) as NodeId;
            } else if fv.kind == IV_OBJ {
                let op = self.obj_ptr(fv.i as u32);
                if op == null || unsafe (*op).clos == 0 {
                    return self.fail();
                }
                fm = unsafe (*op).dm;
                fnode = unsafe (*op).dn;
                closure = true;
                clos_tm = fv.tm;
                clos_ty = fv.ty;
                let ncap = unsafe (*op).slots.len();
                for ci in 0..ncap {
                    args.push(self.obj_ref(fv.i as u32).slots[ci]);
                }
            } else {
                return self.fail();
            }
        }
        let mut binds = Vector::<ISub>::new();
        if closure && clos_ty != TYPE_NONE {
            let mut ctm = clos_tm;
            let mut ctt = clos_ty;
            let _ = self.rty(clos_tm, clos_ty, &mut ctm, &mut ctt);
            let cy = *self.p().module_ast_const(ctm).type_at(ctt);
            if cy.fn_inst() {
                let it = *self.p().module_ast_const(ctm).instance(cy.as_data.fnp.sig);
                let mut pbuf: [NodeId; 8] = [[0] = NODE_NONE];
                let np = self.p().module_ast_const(it.module).fn_enclosing_generics(it.decl, &mut pbuf);
                let mut k: u32 = 0;
                while k < np && k < it.n as u32 {
                    binds.push(ISub { pmod: it.module, pnode: pbuf[k as usize], am: ctm, at: it.args[k as usize] });
                    k += 1;
                }
            }
        }
        let mut ext_bound = false; // a keyed conformance search bound the extend's parameters
        let mut is_extern = false;
        {
            if Ast::in_body(fnode) {
                // Only a closure is callable from the body arena, whose syntax may be released
                // by now (its kept body is looked up under its own node).
                closure = true;
            } else {
                let da = self.p().module_ast_const(fm);
                let k = da.at_const(fnode).kind;
                if closure || k == NodeKind::NODE_CLOSURE {
                    closure = true;
                    if k != NodeKind::NODE_CLOSURE {
                        return self.fail();
                    }
                } else {
                    if k != NodeKind::NODE_FUNCTION {
                        return self.fail();
                    }
                    if da.ext(fnode).function.needs_features() {
                        // A function that needs CPU features computes with C intrinsics.
                        let nm = da.at_const(da.ext_name(fnode)).as_data.name.text;
                        self.it_trap_text(
                            IT_TRAP_UNSUPPORTED,
                            format(
                                "`{}` has no compile-time value",
                                self.src_of(fm).slice(nm.start as usize, nm.end as usize),
                            ),
                        );
                        return false;
                    }
                    // An `@unsafe(const)` extern function runs its body, the compile-time model.
                    is_extern = da.ext(fnode).function.is_extern() && da.ext(fnode).function.body == NODE_NONE;
                }
            }
        }
        if !closure && t.targs_len == 0 && t.iface == TYPE_NONE && t.dests_len <= 1 && !Ast::in_body(fnode) && (is_extern || fm == self.p().core_module) {
            if self.try_fast_op(b, env, t, fm, fnode, is_extern, args) {
                return !self.failed;
            }
        }
        if is_extern {
            // On a target whose C library is std's (wasm), a libm call runs the function the program
            // links, so the constant equals the call's run-time value bit for bit.
            let ld = self.libm_def(fm, fnode);
            if ld == NODE_NONE {
                return self.intercept(b, env, t, fm, fnode, args);
            }
            fm = self.p().rt_libm as ModuleId;
            fnode = ld;
        }
        let probe = self.p().sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
        if !closure && fnode == probe.node && fm == probe.module {
            // No task exists at compile time: the cancellation probe reports none, as the combined
            // safepoint does.
            if t.dests_len >= 1 {
                let dp = b.dest_arg(t.dests_start as usize);
                self.write_place(b, env, dp, iv_int(b.module, b.place(dp).ty, 0));
            }
            return !self.failed;
        }
        if !closure {
            // An interface member: the receiver's own override wins; an inherited DEFAULT body
            // runs with Self bound to the receiver type (mirroring the established evaluator).
            let mut container = NODE_NONE;
            let ck2 = self.container_of(fm, fnode, &mut container);
            if ck2 == 2 {
                // The implementor: the type parameter an associated function is called through
                // (`Terminator.recv`), else the receiver, else the `Self` result.
                let mut st_t = t.recv;
                if st_t == TYPE_NONE && t.args_len != 0 {
                    st_t = b.operand(b.oper_arg(t.args_start as usize)).ty;
                } else if st_t == TYPE_NONE && t.dests_len >= 1 {
                    st_t = b.place(b.dest_arg(t.dests_start as usize)).ty;
                }
                let mut sm2: ModuleId = 0;
                let mut st2 = TYPE_NONE;
                if st_t != TYPE_NONE && !self.rty(b.module, st_t, &mut sm2, &mut st2) {
                    // `Float::pow(x, e)`: the interface names no implementor; a `Self` first
                    // argument does, else the `Self` result, as the emitter reads them.
                    if t.args_len != 0 && self.p().self_typed_param0(DefId { module: fm, node: fnode }) {
                        st_t = b.operand(b.oper_arg(t.args_start as usize)).ty;
                    } else if t.dests_len >= 1 {
                        st_t = b.place(b.dest_arg(t.dests_start as usize)).ty;
                    }
                }
                if st_t == TYPE_NONE || !self.rty(b.module, st_t, &mut sm2, &mut st2) {
                    return self.fail();
                }
                // peel references/pointers to the receiver value type, re-resolving each hop
                for _ in 0..3 {
                    let y2 = *self.p().module_ast_const(sm2).type_at(st2);
                    if y2.kind != TypeKind::TYPE_REFERENCE && y2.kind != TypeKind::TYPE_POINTER {
                        break;
                    }
                    let mut pm2: ModuleId = 0;
                    let mut pt2 = TYPE_NONE;
                    if !self.rty(sm2, y2.as_data.elem, &mut pm2, &mut pt2) {
                        return self.fail();
                    }
                    sm2 = pm2;
                    st2 = pt2;
                }
                let mut rdm: ModuleId = 0;
                let mut rdn = NODE_NONE;
                let mut rn: u8 = 0;
                let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
                let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
                let mut rb = BuiltinType::BT_COUNT;
                let yr = *self.p().module_ast_const(sm2).type_at(st2);
                if yr.kind == TypeKind::TYPE_BUILTIN {
                    rb = yr.builtin();
                } else if !self.recv_of(sm2, st2, &mut rdm, &mut rdn, &mut rn, &mut ram[0], &mut rat[0]) {
                    return self.fail();
                }
                let fa0 = self.p().module_ast_const(fm);
                let mnm = fa0.at_const(fa0.ext_name(fnode)).as_data.name.text;
                if rb != BuiltinType::BT_COUNT {
                    // A builtin receiver's conformances target its core declaration.
                    rdm = self.p().core_module;
                    rdn = self.p().builtin_decl(rb);
                }
                // The conformance's parameters the receiver does not solve (a generic extend's, or
                // ones only its interface arguments name), bound by the conformance search.
                let mut kbinds = Vector::<ISub>::new();
                let mut kext = DefId { module: 0, node: NODE_NONE };
                let md = if t.iface != TYPE_NONE {
                    // A bound call on a generic interface: the conformance with the bound's
                    // arguments supplies the method, or its default body runs under them.
                    let mut ext = DefId { module: 0, node: NODE_NONE };
                    if rdn == NODE_NONE || !self.conf_by_args(
                        b,
                        t.iface,
                        rdm,
                        rdn,
                        rn,
                        &ram[0],
                        &rat[0],
                        &mut ext,
                        &mut kbinds,
                    ) {
                        if self.failed {
                            return false;
                        }
                        kbinds.clear();
                        ext = self.keyed_conf(b, DefId { module: fm, node: container }, t.iface, sm2, st2, &mut kbinds);
                        if ext.node == NODE_NONE {
                            return self.fail();
                        }
                    }
                    kext = ext;
                    let own = self.ext_own_method(ext, fm, mnm);
                    if own.node == NODE_NONE {
                        let di = *self.p().module_ast_const(b.module).instance(
                            self.p().module_ast_const(b.module).type_at(t.iface).as_data.inst,
                        );
                        let igens = fa0.ext(container).interface_def.generics;
                        let mut gi: u32 = 0;
                        while gi < igens.len && gi < di.n as u32 {
                            let mut wm: ModuleId = 0;
                            let mut wt = TYPE_NONE;
                            if !self.rty_ground(b.module, di.args[gi as usize], &mut wm, &mut wt) || !self.subst_add(
                                &mut binds,
                                fm,
                                fa0.list(igens)[gi as usize],
                                wm,
                                wt,
                            ) {
                                return self.fail();
                            }
                            gi += 1;
                        }
                    }
                    own
                } else {
                    let m0 = self.iface_method(
                        rdm,
                        rdn,
                        rb,
                        rn,
                        &ram[0],
                        &rat[0],
                        DefId { module: fm, node: container },
                        b.module,
                        fnode,
                        mnm,
                    );
                    if m0.node == NODE_NONE && !self.failed {
                        // No conformance by target: a generic one's own method, or its default.
                        kext = self.keyed_conf(
                            b,
                            DefId { module: fm, node: container },
                            TYPE_NONE,
                            sm2,
                            st2,
                            &mut kbinds,
                        );
                    }
                    if self.failed {
                        return false;
                    }
                    let mk = if kext.node != NODE_NONE {
                        self.ext_own_method(kext, fm, mnm)
                    } else {
                        m0
                    };
                    mk
                };
                if md.node != NODE_NONE && kext.node != NODE_NONE && ext_keyed(
                    self.p().module_ast_const(kext.module),
                    kext.node,
                ) {
                    // A keyed conformance's method: every parameter of its extend is bound here.
                    for q in 0..kbinds.len() {
                        if !self.subst_add(
                            &mut binds,
                            kbinds.at(q).pmod,
                            kbinds.at(q).pnode,
                            kbinds.at(q).am,
                            kbinds.at(q).at,
                        ) {
                            return self.fail();
                        }
                    }
                    ext_bound = true;
                }
                if md.node != NODE_NONE {
                    fm = md.module;
                    fnode = md.node;
                    let fa1 = self.p().module_ast_const(fm);
                    if fa1.at_const(fnode).kind != NodeKind::NODE_FUNCTION || fa1.ext(fnode).function.body == NODE_NONE {
                        return self.fail();
                    }
                } else if fa0.ext(fnode).function.body != NODE_NONE {
                    // the interface's default body: Self binds to the receiver type, an instance too
                    let mut gm2: ModuleId = 0;
                    let mut gt2 = TYPE_NONE;
                    if !self.rty_ground(sm2, st2, &mut gm2, &mut gt2) || !self.subst_add(
                        &mut binds,
                        fm,
                        container,
                        gm2,
                        gt2,
                    ) {
                        return self.fail();
                    }
                } else {
                    return self.fail();
                }
            }
            {
                // a bodyless callee survives only long enough for the interface dispatch above
                // to redirect it; anything still without a body cannot fold
                let fa9 = self.p().module_ast_const(fm);
                if fa9.ext(fnode).function.body == NODE_NONE {
                    return self.fail();
                }
            }
            // generic bindings: the enclosing extend's parameters bind from the receiver's
            // instance, the function's own from the call's type arguments
            let mut ext = NODE_NONE;
            if !ext_bound && self.container_of(fm, fnode, &mut ext) == 1 {
                let xa = self.p().module_ast_const(fm);
                let xgens = xa.ext(ext).extend_def.generics;
                if xgens.len != 0 {
                    // the receiver's instance binds the extend parameters; a receiver-less
                    // associated call binds them from the leading type arguments, or (like the
                    // emitter's symbol resolution) from the DESTINATION type. A first argument is
                    // the receiver only for a `self` parameter: `H::<13>::conv(&v)` with `v: H<11>`
                    // is H<13>'s.
                    let mut bound = false;
                    if ext_keyed(xa, ext) && t.targs_len >= xgens.len {
                        // A keyed extend's call names every argument of the extend first
                        // (`tc_record_keyed`): the receiver does not bind them all.
                        if !self.bind_targs(&mut binds, b, t.targs_start, fm, xa.list(xgens), xgens.len) {
                            return self.fail();
                        }
                        bound = true;
                    } else if t.recv != TYPE_NONE {
                        bound = self.bind_extend_from(&mut binds, b.module, t.recv, fm, ext);
                    } else if t.args_len != 0 && self.p().self_first(DefId { module: fm, node: fnode }) {
                        // A method's receiver; an associated function's first argument is none.
                        let rty = b.operand(b.oper_arg(t.args_start as usize)).ty;
                        bound = self.bind_extend_from(&mut binds, b.module, rty, fm, ext);
                    }
                    if !bound && t.dests_len >= 1 {
                        let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
                        bound = dty != TYPE_NONE && self.bind_extend_from(&mut binds, b.module, dty, fm, ext);
                    }
                    if !bound {
                        // The leading type arguments are the extend's only ahead of the function's own.
                        let own = self.p().module_ast_const(fm).ext(fnode).function.generics.len;
                        if t.targs_len < xgens.len + own {
                            return self.fail();
                        }
                        if !self.bind_targs(&mut binds, b, t.targs_start, fm, xa.list(xgens), xgens.len) {
                            return self.fail();
                        }
                    }
                }
            }
            let fa = self.p().module_ast_const(fm);
            let fg = fa.ext(fnode).function.generics;
            if fg.len != 0 {
                if t.targs_len < fg.len {
                    return self.fail();
                }
                let skip = t.targs_len - fg.len;
                if !self.bind_targs(&mut binds, b, t.targs_start + skip, fm, fa.list(fg), fg.len) {
                    return self.fail();
                }
            }
        }
        if !closure && !self.autoref_args(b, env, t, fm, fnode, args) {
            return false;
        }
        // Objects, pointers, and generic instances never memo.
        let mut memoable = t.dests_len <= 1 && binds.len() == 0 && !closure;
        for i in 0..args.len() {
            let ak = args.at(i).kind;
            if ak == IV_OBJ || ak == IV_PTR {
                memoable = false;
            }
        }
        let mkey = memo_key(fm, fnode, args);
        if memoable {
            let mut hv = none();
            if self.call_memo.find(mkey, fm, fnode, args, &mut hv) {
                if t.dests_len >= 1 {
                    let dp = b.dest_arg(t.dests_start as usize);
                    self.write_place(b, env, dp, hv);
                }
                return !self.failed;
            }
        }
        // The const-fn guarantee: a failure at or below a `const fn` whose bindings resolved is
        // promotable (silent ones synthesize the definite trap once the package is fully typed).
        let mut is_constfn = false;
        if !closure {
            let fa2 = self.p().module_ast_const(fm);
            is_constfn = fa2.ext(fnode).function.is_const();
        }
        let bidx = self.body_of(fm, fnode, &binds, closure);
        if bidx < 0 {
            if is_constfn {
                self.constfn_fail();
            }
            return self.fail();
        }
        if self.nframes >= IT_MAX_FRAMES {
            self.it_trap(IT_TRAP_BUDGET_DEPTH, "const-eval call depth exceeded");
            return false;
        }
        let bb = self.body_at(bidx);
        // the callee frame's substitution window
        let sb0 = self.subst.len();
        for i in 0..binds.len() {
            self.subst.push(*binds.at(i));
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        if binds.len() != 0 && !closure {
            // The instantiation must compute every step of the callee's written const-generic
            // expressions, as its instance in the emitted program does.
            let bad = self.steps_fail(fm, fnode);
            if bad != 0 {
                self.sub_base = prev_base;
                self.subst.truncate(sb0);
                if bad == 1 {
                    self.it_trap(IT_TRAP_UNSUPPORTED, "arithmetic overflow in a const-generic expression");
                } else if bad == 3 {
                    self.it_trap(IT_TRAP_UNSUPPORTED, "an index past the end of a const-generic array");
                } else {
                    self.it_trap(IT_TRAP_UNSUPPORTED, "a const-generic division truncates a negative quotient");
                }
                if is_constfn {
                    self.constfn_fail();
                }
                return false;
            }
        }
        self.fstack[self.nframes as usize] = DefId { module: fm, node: fnode };
        self.nframes += 1;
        // the call's region: its frame and what it allocates, released at its return
        let l0 = self.lvl;
        let a0 = self.alog.len();
        self.lvl = self.nframes as u8;
        self.ndepth += 1;
        let mut r = self.run_bidx(bidx, unsafe &*bb, args);
        self.ndepth -= 1;
        self.lvl = l0;
        self.region_close(a0, self.nframes as u8, l0);
        self.nframes -= 1;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);

        if self.failed {
            if is_constfn {
                self.constfn_fail();
            } else if self.trap_kind != IT_TRAP_PANIC && !it_trap_is_ub(self.trap_kind) {
                // Only a chain of `const fn` frames carries the guarantee: a non-const function
                // runs here speculatively, and at run time it gets past what the evaluator cannot do.
                self.trap_in_constfn = false;
            }
            return false;
        }
        if args.len() == 0 && binds.len() == 0 && !closure && !self.deferred {
            self.ran0.insert(fm as u64 << 32 | fnode as u64);
        }
        if t.dests_len == 1 && self.rets.len() > 1 {
            // A multi-return call writes one destination whose members are the return values in order.
            let id = self.obj_decl(self.rets.len() as u32, 0, NODE_NONE);
            if id == 0 {
                return false;
            }
            for k in 0..self.rets.len() {
                let rv = *self.rets.at(k);
                self.obj_mut(id).slots.set(k, rv);
            }
            let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
            r = IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, dty), i: id, f: 0.0 };
        }
        if memoable && r.kind != IV_OBJ && r.kind != IV_PTR && !self.deferred {
            self.call_memo.put(mkey, fm, fnode, args, r);
        }
        // every return slot lands in its destination (self.rets dies with the next frame)
        for di in 0..t.dests_len {
            if di as usize >= self.rets.len() && di != 0 {
                break;
            }
            let dv = if di == 0 {
                r
            } else {
                *self.rets.at(di as usize)
            };
            let dp = b.dest_arg((t.dests_start + di) as usize);
            self.write_place(b, env, dp, dv);
        }
        return !self.failed;
    }

    // The C symbol of extern function `fnode` of module `fm`: its `@import` string, else its name.
    const fn c_sym(self: &Self, fm: ModuleId, fnode: NodeId) tok::Span {
        let da = self.p().module_ast_const(fm);
        let pin = da.attr_of(fnode, AttrKind::ATTR_IMPORT);
        if pin != null {
            return unsafe (*pin).str_span;
        }
        return da.at_const(da.ext_name(fnode)).as_data.name.text;
    }

    // The function `std::rt::libm` exports as the C symbol of extern `fnode` of module `fm`; NODE_NONE
    // when the package has no such module (its target's C library is the system's) or it exports none.
    fn libm_def(self: &mut Self, fm: ModuleId, fnode: NodeId) NodeId {
        let lm = self.p().rt_libm;
        if lm < 0 {
            return NODE_NONE;
        }
        let la = self.p().module_ast_const(lm as ModuleId);
        let ls = self.src_of(lm as ModuleId);
        if !self.libm_built {
            self.libm_built = true;
            for i in 0..la.attrs.len() {
                let at = la.attrs.at(i);
                if at.kind == AttrKind::ATTR_EXPORT as u8 && la.at_const(at.owner).kind == NodeKind::NODE_FUNCTION {
                    self.libm_ix.insert(fnv(ls.slice(at.str_span.start as usize, at.str_span.end as usize)), at.owner);
                }
            }
        }
        let cs = self.c_sym(fm, fnode);
        let sym = self.src_of(fm).slice(cs.start as usize, cs.end as usize);
        let d = switch self.libm_ix.get(&fnv(sym)) {
            Some(n) => *n,
            None => NODE_NONE,
        };
        if d == NODE_NONE {
            return NODE_NONE;
        }
        let es = unsafe (*la.attr_of(d, AttrKind::ATTR_EXPORT)).str_span;
        if ls.slice(es.start as usize, es.end as usize) != sym {
            return NODE_NONE; // another symbol of the same hash
        }
        return d;
    }

    // The libm name extern `nm` of module `fm` spells: a trailing `f` selects the f32 narrowing
    // (`f32suf`) and is stripped; "" when the name cannot be a libm name.
    const fn libm_name<'a>(self: &Self, fm: ModuleId, nm: tok::Span, f32suf: &mut bool) str<'a> {
        let ln = (nm.end - nm.start) as usize;
        if ln == 0 || ln >= 24 {
            return "";
        }
        let full = self.src_of(fm).slice(nm.start as usize, nm.end as usize);
        *f32suf = ln > 1 && full.byte_at(ln - 1) == 102;
        if *f32suf {
            return full.slice(0, ln - 1);
        }
        return full;
    }

    // A new C-heap block of `bytes` bytes; `*out` = a `(tm, ty)` pointer to it.
    fn heap_new(self: &mut Self, bytes: u64, tm: ModuleId, ty: TypeId, out: &mut IVal) bool {
        let o = self.obj_static(0);
        if o == 0 {
            return false;
        }
        self.obj_mut(o).heap = 1;
        self.obj_mut(o).bytes = bytes;
        *out = iv_ptr(tm, ty, o, 0);
        return true;
    }

    // Free heap block `id`: it and every object its elements embed become dead headers whose slots
    // leave the budget (a pointer into any of them still traps).
    fn heap_release(self: &mut Self, id: u32) {
        self.esc_work.truncate(0);
        self.esc_work.push(id);
        // each object is embedded in at most one parent, so it enters the stack at most once
        while self.esc_work.len() != 0 {
            let oid = self.esc_work[self.esc_work.len() - 1];
            self.esc_work.truncate(self.esc_work.len() - 1);
            let nslots = self.obj_ref(oid).slots.len();
            for k in 0..nslots {
                let sv = self.obj_ref(oid).slots[k];
                if sv.kind == IV_OBJ {
                    let cid = sv.i as u32;
                    if self.obj_valid(cid) && self.obj_ref(cid).dead == 0 {
                        self.esc_work.push(cid);
                    }
                }
            }
            if self.obj_ref(oid).unchg == 0 {
                self.live_slots -= nslots as u64;
            }
            let o = self.obj_mut(oid);
            o.slots.clear();
            o.dead = DEAD_FREED;
        }
    }

    // Classify `(fm, fnode)` for `try_fast_op` once and cache the packed `(op | bt << 8)` tag.
    fn fast_op_of(self: &mut Self, fm: ModuleId, fnode: NodeId, is_extern: bool) u16 {
        let key = fm as u64 << 32 | fnode as u64;
        switch self.fast_ops.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        let da = self.p().module_ast_const(fm);
        let nm = da.at_const(da.ext_name(fnode)).as_data.name.text;
        let mut tag: u16 = FO_NONE;
        if is_extern {
            let op = if self.span_is(fm, nm, "sc_wadd64") {
                FO_EX_WADD64
            } else if self.span_is(fm, nm, "sc_wsub64") {
                FO_EX_WSUB64
            } else if self.span_is(fm, nm, "sc_wmul64") {
                FO_EX_WMUL64
            } else if self.span_is(fm, nm, "sc_wshl64") {
                FO_EX_WSHL64
            } else if self.span_is(fm, nm, "sc_wshr64") {
                FO_EX_WSHR64
            } else if self.span_is(fm, nm, "sc_wsar64") {
                FO_EX_WSAR64
            } else if self.span_is(fm, nm, "sc_mulo_u64") {
                FO_EX_MULO_U64
            } else if self.span_is(fm, nm, "sc_mulo_i64") {
                FO_EX_MULO_I64
            } else if self.span_is(fm, nm, "sc_ctz64") {
                FO_EX_CTZ64
            } else if self.span_is(fm, nm, "sc_clz64") {
                FO_EX_CLZ64
            } else if self.span_is(fm, nm, "sc_popcount64") {
                FO_EX_POPCNT64
            } else {
                FO_NONE
            };
            tag = op;
        } else if fm == self.p().core_module {
            let fd = da.ext(fnode).function;
            let mut ext = NODE_NONE;
            if fd.is_const() && fd.body != NODE_NONE && fd.generics.len == 0 && self.container_of(fm, fnode, &mut ext) == 1 {
                let xd = da.ext_extend(ext);
                if xd.generics.len == 0 && xd.interface_type == NODE_NONE && xd.target_type != NODE_NONE {
                    let tty = self.tof(fm, da, xd.target_type);
                    if tty != TYPE_NONE {
                        let ty = *da.type_at(tty);
                        if ty.kind == TypeKind::TYPE_BUILTIN {
                            let bt = ty.builtin();
                            if bt_signed(bt) || bt_unsigned(bt) && bt != BuiltinType::BT_CHAR {
                                let op = if self.span_is(fm, nm, "wrapping_add") {
                                    FO_WADD
                                } else if self.span_is(fm, nm, "wrapping_sub") {
                                    FO_WSUB
                                } else if self.span_is(fm, nm, "wrapping_mul") {
                                    FO_WMUL
                                } else if self.span_is(fm, nm, "wrapping_neg") {
                                    FO_WNEG
                                } else if self.span_is(fm, nm, "wrapping_shl") {
                                    FO_WSHL
                                } else if self.span_is(fm, nm, "wrapping_shr") {
                                    FO_WSHR
                                } else if self.span_is(fm, nm, "saturating_add") {
                                    FO_SADD
                                } else if self.span_is(fm, nm, "saturating_sub") {
                                    FO_SSUB
                                } else if self.span_is(fm, nm, "saturating_mul") {
                                    FO_SMUL
                                } else if self.span_is(fm, nm, "rotate_left") {
                                    FO_ROTL
                                } else if self.span_is(fm, nm, "rotate_right") {
                                    FO_ROTR
                                } else if self.span_is(fm, nm, "trailing_zeros") {
                                    FO_CTZ
                                } else if self.span_is(fm, nm, "leading_zeros") {
                                    FO_CLZ
                                } else if self.span_is(fm, nm, "count_ones") {
                                    FO_POPCNT
                                } else {
                                    FO_NONE
                                };
                                if op != FO_NONE {
                                    tag = op as u16 | bt as u16 << 8;
                                }
                            }
                        }
                    }
                }
            }
        }
        self.fast_ops.insert(key, tag);
        return tag;
    }

    // Fast path for total `std::core` primitive integer methods and runtime wrapping/bit externs,
    // bypassing CallMemo, autoref, frame allocation, and string-matching in `intercept`.
    fn try_fast_op(
        self: &mut Self,
        b: &ir::CoreBody,
        env: u32,
        t: &ir::Terminator,
        fm: ModuleId,
        fnode: NodeId,
        is_extern: bool,
        args: &Vector<IVal>,
    ) bool {
        if !is_extern && (self.p().icost_on || self.cur_item != loader::ITEM_NONE && self.p().idx().items.at(
            self.cur_item as usize,
        ).module == fm) {
            return false;
        }
        let tag = self.fast_op_of(fm, fnode, is_extern);
        let op = (tag & 0xFF) as u8;
        if op == FO_NONE {
            return false;
        }
        let nargs = args.len();
        let unary = op == FO_WNEG || op == FO_CTZ || op == FO_CLZ || op == FO_POPCNT || op == FO_EX_CTZ64 || op == FO_EX_CLZ64 || op == FO_EX_POPCNT64;
        if unary && (nargs != 1 || args.at(0).kind != IV_INT) {
            return false;
        }
        if !unary && (nargs != 2 || args.at(0).kind != IV_INT || args.at(1).kind != IV_INT) {
            return false;
        }
        if !is_extern {
            self.note_read(fm, fnode);
            self.note_body_edge(fm, fnode);
        }
        let rt = if t.dests_len >= 1 {
            b.place(b.dest_arg(t.dests_start as usize)).ty
        } else {
            TYPE_NONE
        };
        let x = args.at(0).i;
        let y = if unary {
            0i64
        } else {
            args.at(1).i
        };
        let mut out = none();
        if op >= FO_EX_WADD64 {
            if op == FO_EX_MULO_U64 {
                let (_, o) = (x as u64).overflowing_mul(y as u64);
                out = iv_bool(b.module, rt, o);
            } else if op == FO_EX_MULO_I64 {
                let (_, o) = x.overflowing_mul(y);
                out = iv_bool(b.module, rt, o);
            } else {
                let r = if op == FO_EX_WADD64 {
                    x.wrapping_add(y)
                } else if op == FO_EX_WSUB64 {
                    x.wrapping_sub(y)
                } else if op == FO_EX_WMUL64 {
                    x.wrapping_mul(y)
                } else if op == FO_EX_WSHL64 {
                    x.wrapping_shl(y as u32)
                } else if op == FO_EX_WSHR64 {
                    (x as u64).wrapping_shr(y as u32) as i64
                } else if op == FO_EX_WSAR64 {
                    x.wrapping_shr(y as u32)
                } else if op == FO_EX_CTZ64 {
                    (x as u64).trailing_zeros() as i64
                } else if op == FO_EX_CLZ64 {
                    (x as u64).leading_zeros() as i64
                } else {
                    (x as u64).count_ones() as i64
                };
                out = iv_int(b.module, rt, r);
            }
        } else {
            let bt = (tag >> 8) as BuiltinType;
            let pw = self.pw();
            let bits = bt_bits(bt, pw);
            let mask: u64 = if bits == 64 {
                ~0u64
            } else {
                (1u64 << bits as u64) - 1u64
            };
            let signed = bt_signed(bt);
            let r = if op == FO_WADD {
                wrap_to(bt, x.wrapping_add(y), pw)
            } else if op == FO_WSUB {
                wrap_to(bt, x.wrapping_sub(y), pw)
            } else if op == FO_WMUL {
                wrap_to(bt, x.wrapping_mul(y), pw)
            } else if op == FO_WNEG {
                wrap_to(bt, 0i64.wrapping_sub(x), pw)
            } else if op == FO_WSHL {
                let sh = y as u32 & (bits - 1) as u32;
                wrap_to(bt, (x as u64).wrapping_shl(sh) as i64, pw)
            } else if op == FO_WSHR {
                let sh = y as u32 & (bits - 1) as u32;
                if signed {
                    wrap_to(bt, wrap_to(bt, x, pw).wrapping_shr(sh), pw)
                } else {
                    ((x as u64 & mask) >> sh as u64) as i64
                }
            } else if op == FO_ROTL {
                let sh = y as u32 & (bits - 1) as u32;
                let u = x as u64 & mask;
                let rot = if sh == 0 {
                    u
                } else {
                    (u << sh as u64 | u >> (bits as u32 - sh) as u64) & mask
                };
                wrap_to(bt, rot as i64, pw)
            } else if op == FO_ROTR {
                let sh = y as u32 & (bits - 1) as u32;
                let u = x as u64 & mask;
                let rot = if sh == 0 {
                    u
                } else {
                    (u >> sh as u64 | u << (bits as u32 - sh) as u64) & mask
                };
                wrap_to(bt, rot as i64, pw)
            } else if op == FO_CTZ {
                let u = x as u64 & mask;
                if u == 0 {
                    bits as i64
                } else {
                    u.trailing_zeros() as i64
                }
            } else if op == FO_CLZ {
                let u = x as u64 & mask;
                if u == 0 {
                    bits as i64
                } else {
                    (u.leading_zeros() as i32 - (64 - bits)) as i64
                }
            } else if op == FO_POPCNT {
                (x as u64 & mask).count_ones() as i64
            } else if signed {
                let min_v = if bits == 64 {
                    I64_MIN
                } else {
                    -(1i64 << (bits - 1) as i64)
                };
                let max_v = if bits == 64 {
                    I64_MAX
                } else {
                    (1i64 << (bits - 1) as i64) - 1
                };
                let sx = wrap_to(bt, x, pw);
                let sy = wrap_to(bt, y, pw);
                if op == FO_SADD {
                    let (s, o) = sx.overflowing_add(sy);
                    if o || s < min_v || s > max_v {
                        pick(sy < 0, min_v, max_v)
                    } else {
                        s
                    }
                } else if op == FO_SSUB {
                    let (d, o) = sx.overflowing_sub(sy);
                    if o || d < min_v || d > max_v {
                        pick(sy > 0, min_v, max_v)
                    } else {
                        d
                    }
                } else {
                    let (p, o) = sx.overflowing_mul(sy);
                    if o || p < min_v || p > max_v {
                        pick(sx < 0 != sy < 0, min_v, max_v)
                    } else {
                        p
                    }
                }
            } else {
                let ux = x as u64 & mask;
                let uy = y as u64 & mask;
                if op == FO_SADD {
                    let (s, o) = ux.overflowing_add(uy);
                    if o || s > mask {
                        mask as i64
                    } else {
                        s as i64
                    }
                } else if op == FO_SSUB {
                    if ux < uy {
                        0i64
                    } else {
                        (ux - uy) as i64
                    }
                } else {
                    let (p, o) = ux.overflowing_mul(uy);
                    if o || p > mask {
                        mask as i64
                    } else {
                        p as i64
                    }
                }
            };
            out = iv_int(b.module, rt, r);
        }
        if t.dests_len >= 1 {
            let dp = b.dest_arg(t.dests_start as usize);
            self.write_place(b, env, dp, out);
        }
        return true;
    }

    // Intercepted extern calls: the C heap, the trap runtime, std's Int<N> overflow and 128-bit probe, the
    // the runtime's bit counts, and libm.
    fn intercept(
        self: &mut Self,
        b: &ir::CoreBody,
        env: u32,
        t: &ir::Terminator,
        fm: ModuleId,
        fnode: NodeId,
        args: &Vector<IVal>,
    ) bool {
        let da = self.p().module_ast_const(fm);
        let nm = da.at_const(da.ext_name(fnode)).as_data.name.text;
        let nargs = args.len();
        // The memory routines dispatch on the lowering's verified tag; a call through a function
        // value carries none and names the routine.
        let mut ci = t.intr;
        if t.callee.node == NODE_NONE {
            ci = ir::ci_of_name(self.src_of(fm).slice(nm.start as usize, nm.end as usize));
        }
        let mut out = none();
        let rt = if t.dests_len >= 1 {
            b.place(b.dest_arg(t.dests_start as usize)).ty
        } else {
            TYPE_NONE
        };
        if self.span_is(fm, nm, "malloc") || self.span_is(fm, nm, "sc_lk_malloc_idx") {
            let want: usize = if self.span_is(fm, nm, "malloc") {
                1
            } else {
                2
            };
            if nargs != want || args.at(0).kind != IV_INT || args.at(0).i < 0 {
                return self.fail();
            }
            if !self.heap_new(args.at(0).i as u64, b.module, rt, &mut out) {
                return false;
            }
        } else if self.span_is(fm, nm, "realloc") {
            if nargs != 2 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_INT || args.at(1).i < 0 {
                return self.fail();
            }
            let nbytes = args.at(1).i as u64;
            let pid = pv_obj(*args.at(0));
            if pid == 0 {
                if !self.heap_new(nbytes, b.module, rt, &mut out) {
                    return false;
                }
            } else {
                let blk = self.obj_ptr(pid);
                if blk == null || unsafe (*blk).heap == 0 || pv_off(*args.at(0)) != 0 {
                    return self.fail();
                }
                if unsafe (*blk).dead != 0 {
                    self.it_trap(IT_TRAP_UB_USE_AFTER_FREE, "use after free");
                    return false;
                }
                if unsafe (*blk).et != TYPE_NONE {
                    let esz = unsafe (*blk).esz;
                    if esz == 0 || nbytes % esz != 0 {
                        return self.fail();
                    }
                    if !self.obj_resize(pid, nbytes / esz) {
                        return false;
                    }
                }
                self.obj_mut(pid).bytes = nbytes;
                out = iv_ptr(b.module, rt, pid, 0);
            }
        } else if self.span_is(fm, nm, "free") || self.span_is(fm, nm, "sc_lk_free_sized") {
            // std's `Global::dealloc` frees through the runtime's sized free (block, size).
            let want: usize = if self.span_is(fm, nm, "free") {
                1
            } else {
                2
            };
            if nargs != want || args.at(0).kind != IV_PTR {
                return self.fail();
            }
            let pid = pv_obj(*args.at(0));
            if pid != 0 {
                let blk = self.obj_ptr(pid);
                if blk == null || unsafe (*blk).heap == 0 || pv_off(*args.at(0)) != 0 {
                    return self.fail();
                }
                if unsafe (*blk).dead != 0 {
                    self.it_trap(IT_TRAP_UB_DOUBLE_FREE, "double free");
                    return false;
                }
                self.heap_release(pid);
            }
            out = iv_unit();
        } else if ci == ir::CI_MEMSET {
            if !self.mem_set(args, &mut out) {
                return false;
            }
        } else if ci == ir::CI_MEMCPY || ci == ir::CI_MEMMOVE {
            if !self.mem_cpy(args, ci == ir::CI_MEMMOVE, &mut out) {
                return false;
            }
        } else if self.span_is(fm, nm, "memcmp") {
            if !self.mem_cmp(b, args, rt, &mut out) {
                return false;
            }
        } else if self.span_is(fm, nm, "abort") {
            self.it_trap(IT_TRAP_PANIC, "abort reached at compile time");
            return false;
        } else if self.span_is(fm, nm, "__sc_panic_str") || self.span_is(fm, nm, "__sc_panic_str2") || self.span_is(
            fm,
            nm,
            "__sc_panic",
        ) {
            // `panic(msg)` and `panic_parts(head, tail)` trap with their message, as the run time prints it.
            let mut text = Vector::<u8>::new();
            if nargs == 2 && self.ptr_bytes(*args.at(0), *args.at(1), &mut text) || nargs == 4 && self.ptr_bytes(
                *args.at(0),
                *args.at(1),
                &mut text,
            ) && self.ptr_bytes(*args.at(2), *args.at(3), &mut text) {
                let mut msg = String::new();
                msg.push_bytes(text[0..text.len()]);
                self.it_trap_text(IT_TRAP_PANIC, msg);
            } else {
                self.it_trap(IT_TRAP_PANIC, "panic reached at compile time");
            }
            return false;
        } else if self.span_is(fm, nm, "sc_int_overflow") || self.span_is(fm, nm, "sc_int_div_overflow") {
            // std's Int<N> and UInt<N> overflow: the built-in operators' compile-time trap, in every profile.
            self.it_trap(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            return false;
        } else if self.span_is(fm, nm, "sc_int_div_zero") {
            self.it_trap(IT_TRAP_UB_DIV_ZERO, "division by zero");
            return false;
        } else if self.span_is(fm, nm, "sc_has_i128") || self.span_is(fm, nm, "sc_has_f128") || self.span_is(
            fm,
            nm,
            "sc_has_f16",
        ) {
            // The runtime's 128-bit primitives: the limb code gives the native path's results, so compile
            // time runs it. A run-time call's fold (`pause_folds`) stops here: the target answers there.
            if self.record_pause != 0 {
                return self.fail();
            }
            self.used_has_probe = true;
            out = iv_int(b.module, rt, 0);
        } else if self.wrap_name(fm, nm) {
            // The runtime's wrapping arithmetic: C's unsigned operators modulo 2^64.
            if nargs != 2 || args.at(0).kind != IV_INT || args.at(1).kind != IV_INT {
                return self.fail();
            }
            let x = args.at(0).i;
            let y = args.at(1).i;
            if self.span_is(fm, nm, "sc_mulo_u64") {
                let (_, o) = (x as u64).overflowing_mul(y as u64);
                out = iv_bool(b.module, rt, o);
            } else if self.span_is(fm, nm, "sc_mulo_i64") {
                let (_, o) = x.overflowing_mul(y);
                out = iv_bool(b.module, rt, o);
            } else {
                let r = if self.span_is(fm, nm, "sc_wadd64") {
                    x.wrapping_add(y)
                } else if self.span_is(fm, nm, "sc_wsub64") {
                    x.wrapping_sub(y)
                } else if self.span_is(fm, nm, "sc_wmul64") {
                    x.wrapping_mul(y)
                } else if self.span_is(fm, nm, "sc_wshl64") {
                    x.wrapping_shl(y as u32)
                } else if self.span_is(fm, nm, "sc_wshr64") {
                    (x as u64).wrapping_shr(y as u32) as i64
                } else {
                    x.wrapping_shr(y as u32)
                };
                out = iv_int(b.module, rt, r);
            }
        } else if self.bits_name(fm, nm) {
            // The runtime's bit counts: the host runs the same helpers, so the result matches the emitted C.
            if nargs != 1 || args.at(0).kind != IV_INT {
                return self.fail();
            }
            let x = args.at(0).i as u64;
            let r = if self.span_is(fm, nm, "sc_ctz64") {
                x.trailing_zeros()
            } else if self.span_is(fm, nm, "sc_clz64") {
                x.leading_zeros()
            } else {
                x.count_ones()
            };
            out = iv_int(b.module, rt, r as i64);
        } else {
            let mut f32suf = false;
            let name = self.libm_name(fm, self.c_sym(fm, fnode), &mut f32suf);
            if name.len() == 0 || nargs < 1 || nargs > 3 {
                self.ffi = true;
                return self.fail();
            }
            // A prove run computes with the compiler's C library, the program with its target's: only
            // the functions that IEEE 754 rounds exactly give one result on every target.
            if self.pa_on && !libm_exact(name) || self.fm_refused() {
                return self.fail();
            }
            let mut inv: [f64; 3] = [0.0f64, 0.0f64, 0.0f64];
            for i in 0..nargs {
                if args.at(i).kind != IV_FLOAT {
                    return self.fail();
                }
                inv[i] = args.at(i).f;
            }
            let mut v: f64 = 0.0;
            let mut okm = false;
            if nargs == 1 {
                let r = if f32suf {
                    libm1f(name, inv[0] as f32)
                } else {
                    libm1(name, inv[0])
                };
                okm = r.ok;
                v = r.v;
            } else if nargs == 2 {
                if self.pa_on && name == "copysign" && inv[1] != inv[1] {
                    return self.fail(); // a NaN's sign: `repun`
                }
                let r = if f32suf {
                    libm2f(name, inv[0] as f32, inv[1] as f32)
                } else {
                    libm2(name, inv[0], inv[1])
                };
                okm = r.ok;
                v = r.v;
            } else if name == "fma" {
                v = if f32suf {
                    math::fmaf(inv[0] as f32, inv[1] as f32, inv[2] as f32)
                } else {
                    math::fma(inv[0], inv[1], inv[2])
                };
                okm = true;
            }
            if !okm {
                return self.fail();
            }
            out = iv_float(b.module, rt, v);
        }
        if t.dests_len >= 1 && out.kind != IV_UNIT {
            let dp = b.dest_arg(t.dests_start as usize);
            self.write_place(b, env, dp, out);
        }
        return !self.failed;
    }

    fn mem_set(self: &mut Self, args: &Vector<IVal>, out: &mut IVal) bool {
        if args.len() != 3 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_INT || args.at(2).kind != IV_INT || args.at(
            2,
        ).i < 0 {
            return self.fail();
        }
        let n = args.at(2).i as u64;
        let pid = pv_obj(*args.at(0));
        if pid == 0 {
            if n != 0 {
                return self.fail();
            }
            *out = *args.at(0);
            return true;
        }
        if !self.obj_valid(pid) || self.obj_ref(pid).heap == 0 {
            return self.fail();
        }
        if self.obj_ref(pid).dead != 0 {
            let d = self.obj_ref(pid).dead;
            return self.dead_trap(d);
        }
        if self.obj_ref(pid).et == TYPE_NONE && pv_off(*args.at(0)) == 0 {
            let bytes = self.obj_ref(pid).bytes;
            if !self.obj_resize(pid, bytes) {
                return false;
            }
            let b2 = self.obj_mut(pid);
            b2.em = 0;
            b2.et = Ast::builtin(BuiltinType::BT_U8);
            b2.esz = 1;
        }
        let esz = self.obj_ref(pid).esz;
        if esz == 0 || n % esz != 0 {
            return self.fail();
        }
        let count = n / esz;
        let off = pv_off(*args.at(0)) as u64;
        if off + count > self.obj_ref(pid).slots.len() as u64 {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        let mut fill = none();
        if esz == 1 {
            fill = iv_int(0, Ast::builtin(BuiltinType::BT_U8), args.at(1).i & 0xff);
        } else {
            if args.at(1).i != 0 {
                return self.fail();
            }
            let bem = self.obj_ref(pid).em;
            let bet = self.obj_ref(pid).et;
            fill = self.zero_of(bem, bet, 0);
            if fill.kind == IV_NONE {
                return self.fail();
            }
        }
        let _ = self.obj_fill(pid, off, count, fill, 0);
        *out = *args.at(0);
        return true;
    }

    // A byte-typed (non-heap) pointer copies with element size 1; heap blocks use their own.
    const fn ptr_elem_is_byte(self: &Self, v: IVal) bool {
        if v.ty == TYPE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(v.tm);
        let y = *a.type_at(v.ty);
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        let e = *a.type_at(y.as_data.elem);
        return e.kind == TypeKind::TYPE_BUILTIN && (e.builtin() == BuiltinType::BT_U8 || e.builtin() == BuiltinType::BT_I8 || e.builtin() == BuiltinType::BT_CHAR);
    }

    // memcpy, or memmove when `mv`: an overlapping move copies from the end down when the
    // destination starts after the source, so every source slot is read before it is written.
    fn mem_cpy(self: &mut Self, args: &Vector<IVal>, mv: bool, out: &mut IVal) bool {
        if args.len() != 3 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_PTR || args.at(2).kind != IV_INT || args.at(
            2,
        ).i < 0 {
            return self.fail();
        }
        let n = args.at(2).i as u64;
        if n == 0 {
            *out = *args.at(0);
            return true;
        }
        let did = pv_obj(*args.at(0));
        let sid = pv_obj(*args.at(1));
        if did == 0 || sid == 0 {
            return self.fail();
        }
        if !self.obj_valid(did) || !self.obj_valid(sid) {
            return self.fail();
        }
        let ddead = self.obj_ref(did).dead;
        let sdead = self.obj_ref(sid).dead;
        if ddead != 0 || sdead != 0 {
            return self.dead_trap(pick(ddead != 0, ddead, sdead));
        }
        // A fresh HEAP block with no element type yet adopts the source's, exactly as memset does.
        // An inline array (String's small buffer) is not a heap block and must not be reshaped.
        if self.obj_ref(did).heap != 0 && self.obj_ref(did).et == TYPE_NONE && pv_off(*args.at(0)) == 0 && self.obj_ref(
            sid,
        ).esz != 0 {
            let bytes = self.obj_ref(did).bytes;
            let esz0 = self.obj_ref(sid).esz;
            let sem = self.obj_ref(sid).em;
            let set = self.obj_ref(sid).et;
            if bytes % esz0 == 0 && self.obj_resize(did, bytes / esz0) {
                let d2 = self.obj_mut(did);
                d2.em = sem;
                d2.et = set;
                d2.esz = esz0;
            }
        }
        let mut esz = self.obj_ref(did).esz;
        if self.obj_ref(did).heap == 0 {
            esz = 0;
            if self.ptr_elem_is_byte(*args.at(0)) {
                esz = 1;
            }
        }
        let mut ssz = self.obj_ref(sid).esz;
        if self.obj_ref(sid).heap == 0 {
            ssz = 0;
            if self.ptr_elem_is_byte(*args.at(1)) {
                ssz = 1;
            }
        }
        if esz == 0 || esz != ssz || n % esz != 0 {
            return self.fail();
        }
        let count = n / esz;
        let doff = pv_off(*args.at(0)) as u64;
        let soff = pv_off(*args.at(1)) as u64;
        if doff + count > self.obj_ref(did).slots.len() as u64 || soff + count > self.obj_ref(sid).slots.len() as u64 {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        let down = mv && did == sid && doff > soff;
        for k in 0..count {
            let i = if down {
                count - 1 - k
            } else {
                k
            };
            let sv = self.obj_ref(sid).slots[(soff + i) as usize];
            if sv.kind == IV_NONE {
                return self.fail();
            }
            let cloned = self.obj_clone(sv, 0);
            if cloned.kind == IV_NONE {
                return self.fail();
            }
            self.store(did, (doff + i) as usize, cloned);
        }
        *out = *args.at(0);
        return true;
    }

    // Whether `o`, reached through pointer `p`, holds 1-byte elements.
    const fn byte_block(self: &Self, o: &IObj, p: IVal) bool {
        if o.heap != 0 {
            return o.esz == 1;
        }
        return self.ptr_elem_is_byte(p);
    }

    fn mem_cmp(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>, rt: TypeId, out: &mut IVal) bool {
        if args.len() != 3 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_PTR || args.at(2).kind != IV_INT || args.at(
            2,
        ).i < 0 {
            return self.fail();
        }
        let n = args.at(2).i as u64;
        if n == 0 {
            *out = iv_int(b.module, rt, 0);
            return true;
        }
        let id1 = pv_obj(*args.at(0));
        let id2 = pv_obj(*args.at(1));
        // Byte-exact comparison is modeled for 1-byte elements: a heap block of bytes, or (as in
        // `mem_cpy`) an inline byte array such as String's small buffer, judged by the pointer's type.
        if !self.obj_valid(id1) || !self.obj_valid(id2) || !self.byte_block(self.obj_ref(id1), *args.at(0)) || !self.byte_block(
            self.obj_ref(id2),
            *args.at(1),
        ) {
            return self.fail();
        }
        let d1 = self.obj_ref(id1).dead;
        let d2 = self.obj_ref(id2).dead;
        if d1 != 0 || d2 != 0 {
            return self.dead_trap(pick(d1 != 0, d1, d2));
        }
        let o1 = pv_off(*args.at(0)) as u64;
        let o2 = pv_off(*args.at(1)) as u64;
        if o1 + n > self.obj_ref(id1).slots.len() as u64 || o2 + n > self.obj_ref(id2).slots.len() as u64 {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        let mut r: i64 = 0;
        for i in 0..n {
            let s1 = self.obj_ref(id1).slots[(o1 + i) as usize];
            let s2 = self.obj_ref(id2).slots[(o2 + i) as usize];
            if s1.kind != IV_INT || s2.kind != IV_INT {
                let _ = self.bail(); // uninitialized bytes: not comparable
                return false;
            }
            let va = s1.i & 0xff;
            let vb = s2.i & 0xff;
            if va != vb {
                r = 1;
                if va < vb {
                    r = 0 - 1;
                }
                break;
            }
        }
        *out = iv_int(b.module, rt, r);
        return true;
    }

    // ---- places -----------------------------------------------------------------------------------

    /// Field/tuple-member count of aggregate decl `(dm, dn)` -- `type_info::<T>().fields.len`.
    pub(package) fn field_count(self: &Self, dm: ModuleId, dn: NodeId) u32 {
        let a = self.p().module_ast_const(dm);
        let is_tuple = a.ext_agg(dn).is_tuple;
        let ms = a.ext(dn).aggregate.members;
        let mut n: u32 = 0;
        for i in 0..ms.len {
            let fid = a.list(ms)[i as usize];
            if !is_tuple && a.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            n += 1;
        }
        return n;
    }

    // Field ordinal of decl `sub` inside its aggregate (payload fields ride the variant slot walk).
    fn field_ordinal(self: &Self, dm: ModuleId, owner: NodeId, sub: NodeId) i64 {
        let a = self.p().module_ast_const(dm);
        let ms = a.ext(owner).aggregate.members;
        if a.at_const(owner).kind == NodeKind::NODE_ENUM {
            // a struct-payload member (after a downcast): its position in its variant's payload
            for i in 0..ms.len {
                let pl = a.at_const(a.list(ms)[i as usize]).as_data.variant.payload;
                for k in 0..pl.len {
                    if a.list(pl)[k as usize] == sub {
                        return k;
                    }
                }
            }
            return -1;
        }
        let is_tuple = a.ext_agg(owner).is_tuple;
        let mut ord: i64 = 0;
        for i in 0..ms.len {
            let fid = a.list(ms)[i as usize];
            // tuple members are bare type nodes; named members are NODE_FIELD
            if !is_tuple && a.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            if fid == sub {
                return ord;
            }
            ord += 1;
        }
        return -1;
    }

    // Classify decl (dm, dn) as an indexable view the way cemit routes subscripts: 1 = ptr/len view
    // (std's str, Slice, SliceMut, Vector), 2 = std's Array, 0 = not a view. A user type of one of
    // these names is not a view.
    const fn view_kind(self: &Self, dm: ModuleId, dn: NodeId) u8 {
        for name in ["str", "Slice", "SliceMut", "Vector"] {
            if self.is_prelude_decl(dm, dn, name) {
                return 1;
            }
        }
        return pick(self.is_prelude_decl(dm, dn, "Array"), 2u8, 0u8);
    }

    // Is decl (dm, dn) the prelude's type `name`?
    const fn is_prelude_decl(self: &Self, dm: ModuleId, dn: NodeId, name: str) bool {
        return self.p().is_prelude_item(DefId { module: dm, node: dn }, name);
    }

    // The view shape and the `ptr`/`len` field ordinals of decl (dm, dn), memoized: subscripts,
    // lengths, slices and view writes ask per operation.
    fn decl_view(self: &mut Self, dm: ModuleId, dn: NodeId) DeclView {
        let key = dm as u64 << 32 | dn as u64;
        switch self.view_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        let mut dv = DeclView { p: -1, l: -1, fp: -1, fl: -1, kind: 0 };
        let k = self.p().module_ast_const(dm).at_const(dn).kind;
        if k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM {
            // only an aggregate has fields (a closure object's decl is its closure node)
            dv.fp = self.ti_findf(dm, dn, "ptr");
            dv.fl = self.ti_findf(dm, dn, "len");
            // a view's `p` is its ptr field (an Array's `data`), `l` its len field
            let vk = self.view_kind(dm, dn);
            if vk == 1 && dv.fp >= 0 && dv.fl >= 0 {
                dv.kind = 1;
                dv.p = dv.fp;
                dv.l = dv.fl;
            } else if vk == 2 {
                dv.p = self.ti_findf(dm, dn, "data");
                if dv.p >= 0 {
                    dv.kind = 2;
                }
            }
        }
        self.view_memo.insert(key, dv);
        return dv;
    }

    /// The value of referenced item `(m, cnode)`, lowered and executed on demand. Memoized for
    /// scalars, and for aggregates without pointers as a frozen copy each reference thaws (live
    /// objects die with the evaluation that built them); a re-entry while active is a cyclic
    /// constant dependency. A function item is its value.
    fn item_value(self: &mut Self, m: ModuleId, cnode: NodeId) IVal {
        return self.item_value_in(m, cnode, false);
    }

    // `item_value`; `spec`: the evaluation only records the constant's value or failure for later
    // references (`item_speculate`), so no copy of an aggregate is made for the caller.
    fn item_value_in(self: &mut Self, m: ModuleId, cnode: NodeId, spec: bool) IVal {
        let key = m as u64 << 32 | cnode as u64;
        switch self.item_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        switch self.item_aggs.get(&key) {
            Some(v) => {
                let fz = *v;
                return self.obj_thaw(fz);
            },
            None => {},
        }
        let a = self.p().module_ast_const(m);
        if a.at_const(cnode).kind == NodeKind::NODE_FUNCTION {
            return IVal { kind: IV_FN, tm: m, ty: TYPE_NONE, i: m as i64 << 32 | cnode as i64, f: 0.0 };
        }
        if a.at_const(cnode).kind == NodeKind::NODE_GENERIC_PARAM {
            // a const-generic parameter referenced as a value: its binding in the ACTIVE window
            // carries the interned TYPE_CONST
            let mut i2 = self.sub_base;
            while i2 < self.subst.len() {
                let sb2 = *self.subst.at(i2);
                if sb2.pmod == m && sb2.pnode == cnode {
                    let ya = self.p().module_ast_const(sb2.am);
                    if ya.type_valid(sb2.at) {
                        let yv = *ya.type_at(sb2.at);
                        if yv.kind == TypeKind::TYPE_CONST {
                            // The value in the parameter's integer type: an enum parameter's
                            // discriminant is i32.
                            return iv_int(0, Ast::builtin(yv.cbt()), yv.as_data.value);
                        }
                    }
                    break;
                }
                i2 += 1;
            }
            return self.bail();
        }
        if a.at_const(cnode).kind == NodeKind::NODE_VARIANT {
            // a payload-less variant referenced as an item IS its discriminant (an untyped
            // module's `E::COUNT as usize` const family)
            if a.at_const(cnode).as_data.variant.payload.len > 0 {
                return self.bail();
            }
            let mut vpos: i32 = 0;
            let ed = self.variant_enum(m, cnode, &mut vpos);
            if ed == NODE_NONE || self.user_free(m, ed) {
                return self.bail();
            }
            let mut tagv: i64 = -1;
            if !self.variant_value(DefId { module: m, node: cnode }, &mut tagv) {
                return self.bail();
            }
            return iv_int(m, TYPE_NONE, tagv);
        }
        if self.item_seen.len() != 0 {
            switch self.item_fail.get(&key) {
                Some(f) => {
                    let f2 = *f;
                    return self.item_replay(f2, false);
                },
                None => {},
            }
        }
        if self.item_objs.len() != 0 {
            switch self.item_objs.get(&key) {
                Some(v) => {
                    // a fresh copy, as evaluating it again would build
                    let c = self.obj_clone(*v, 0);
                    if c.kind != IV_NONE || self.failed {
                        return c;
                    }
                },
                None => {},
            }
        }
        switch self.item_dead.get(&key) {
            Some(f) => {
                let f2 = *f;
                return self.item_replay(f2, true);
            },
            None => {},
        }
        for i in 0..self.item_active.len() {
            if self.item_active[i] == key {
                return self.trap_none(IT_TRAP_CYCLE, "cyclic constant dependency");
            }
        }
        if a.at_const(cnode).kind != NodeKind::NODE_CONST {
            return self.bail();
        }
        let cd = a.at_const(cnode).as_const_def();
        if cd.value == NODE_NONE || cd.is_extern || cd.is_static_mut {
            return self.bail();
        }
        // A fold of the initializer (`eval_g`) is an isolated evaluation too: its scalar is the value.
        switch self.ememo.get(&(m as u64 << 32 | cd.value as u64)) {
            Some(v) => {
                if v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT {
                    let fv = *v;
                    self.item_memo.insert(key, fv);
                    return fv;
                }
            },
            None => {},
        }
        if self.defer_base < 0 {
            return self.item_defer(m, cnode, key, spec);
        }
        // Past IT_DEFER_DEPTH native levels above the outermost evaluation, a constant is not
        // evaluated here: the outermost one evaluates it first and runs again (`item_defer`).
        if self.defer_deep(DT_ITEM, key, m, cnode) {
            return self.bail();
        }
        return self.item_eval(m, cnode, key, spec);
    }

    // Evaluate constant `(m, cnode)` as the outermost one. When a dependency is too deep to nest, the
    // attempt is dropped, the dependency chain evaluates from here (`item_speculate`, one constant at
    // a time, the deepest first), and the constant runs again. Each attempt is isolated and every
    // record an evaluation leaves is kept, so the last attempt computes what any evaluation order
    // computes: a constant's result never depends on the depth of the native stack.
    fn item_defer(self: &mut Self, m: ModuleId, cnode: NodeId, key: u64, spec: bool) IVal {
        let mut ds = self.defer_enter();
        let mut r = none();
        // each round evaluates at least one more of the finite set of evaluations this one needs
        loop {
            r = self.item_eval(m, cnode, key, spec);
            if !self.deferred {
                break;
            }
            if !self.defer_retry(&mut ds, dtask_id(DT_ITEM, key)) {
                self.it_trap(IT_TRAP_CYCLE, "cyclic constant dependency");
                r = none();
                break;
            }
        }
        self.defer_leave();
        return r;
    }

    // Leave the outermost deferred evaluation and evict every unchecked constant cached for its retries.
    fn defer_leave(self: &mut Self) {
        let was_in = self.defer_base >= 0;
        self.defer_base = -1;
        if self.defer_ephem.len() != 0 {
            for i in 0..self.defer_ephem.len() {
                let k = self.defer_ephem[i];
                let _ = self.item_memo.remove(&k);
                let _ = self.item_aggs.remove(&k);
                let _ = self.item_objs.remove(&k);
            }
            self.defer_ephem.truncate(0);
            if was_in && self.defer_frozen_keep < self.item_frozen.len() {
                self.item_frozen.truncate(self.defer_frozen_keep);
            }
        }
    }

    // Become the outermost evaluation (`item_defer`): nested ones deeper than IT_DEFER_DEPTH stop
    // and are evaluated from here first.
    fn defer_enter(self: &mut Self) DSave {
        self.defer_base = self.ndepth;
        self.defer_frozen_keep = self.item_frozen.len();
        return DSave {
            trap: self.trap,
            kind: self.trap_kind,
            steps: self.trap_steps,
            nframes: self.trap_nframes,
            span: self.trap_span,
            tcf: self.trap_in_constfn,
            done: Set::<u64>::new(),
        };
    }

    // The outermost evaluation's attempt stopped at `defer_task`: undo the attempt's trap, then
    // evaluate the stopped evaluation and, deepest first, every one it stops at in turn, so each
    // leaves its record (a memo or a failure) for the next attempt. False when an evaluation
    // stops at one already met: a cycle through `own`.
    fn defer_retry(self: &mut Self, ds: &mut DSave, own: u64) bool {
        self.deferred = false;
        self.failed = false;
        self.trap = ds.trap;
        self.trap_kind = ds.kind;
        self.trap_steps = ds.steps;
        self.trap_nframes = ds.nframes;
        self.trap_span = ds.span;
        self.trap_in_constfn = ds.tcf;
        let mut work = Vector::<DTask>::new();
        work.push(self.defer_task);
        // each task is pushed once (a repeat is a cycle) and popped once it is settled
        while work.len() != 0 {
            let t = work[work.len() - 1];
            if t.id == own || ds.done.contains(&t.id) {
                return false;
            }
            self.defer_settle(t);
            if self.deferred {
                self.deferred = false;
                let e = self.defer_task;
                for i in 0..work.len() {
                    if work[i].id == e.id {
                        return false;
                    }
                }
                work.push(e);
            } else {
                ds.done.insert(t.id);
                let _ = work.pop();
            }
        }
        return true;
    }

    // Evaluate stopped evaluation `t` from the outermost one: its value or its failure is recorded
    // (`item_memo` .. `item_fail`, `ememo` / `fold_fail`, `lane_memo` / `lane_fail`).
    fn defer_settle(self: &mut Self, t: DTask) {
        if t.kind == DT_ITEM {
            self.item_seen.insert(t.m as u64 << 32 | t.node as u64); // `item_fail` answers the next attempt
            self.item_speculate(t.m, t.node);
        } else if t.kind == DT_FOLD {
            let _ = self.eval_g(t.m, t.node);
        } else {
            let row = *self.lane_rows.at((t.id & 0xFFFFFFFF) as usize);
            let mut env = Vector::<irl::LSub>::new();
            for i in 0..row.en {
                env.push(self.lane_envs[(row.e0 + i) as usize]);
            }
            let mut out = Vector::<u64>::new();
            let _ = self.eval_lanes(t.m, t.node, &env, &mut out);
        }
    }

    // Whether a nested evaluation starting here is past IT_DEFER_DEPTH native levels above the
    // outermost one; if so, it is recorded as the attempt's stop (`defer_task`, `dtask_id`).
    const fn defer_deep(self: &mut Self, kind: u8, key: u64, m: ModuleId, node: NodeId) bool {
        if self.ndepth as i64 - self.defer_base < IT_DEFER_DEPTH as i64 {
            return false;
        }
        self.deferred = true;
        self.defer_task = DTask { kind: kind, id: dtask_id(kind, key), m: m, node: node };
        return true;
    }

    // The isolated evaluation of constant `(m, cnode)` (`item_value_in`), its functions captured.
    fn item_eval(self: &mut Self, m: ModuleId, cnode: NodeId, key: u64, spec: bool) IVal {
        let mk = self.rd_enter(key, true);
        let r = self.item_eval_run(m, cnode, key, spec);
        self.rd_leave(key, mk);
        return r;
    }

    fn item_eval_run(self: &mut Self, m: ModuleId, cnode: NodeId, key: u64, spec: bool) IVal {
        if self.item_active.len() == IT_ITEM_NEST {
            self.prefetch_items(m, cnode);
        }
        let own = self.trap.len() == 0;
        let tcf0 = self.trap_in_constfn;
        self.trap_in_constfn = false;
        // The constant evaluates as it does alone, whatever references it first: its own budgets
        // and call memo, and none of its objects charged to the referrer.
        // A constant the reader does not see checked (a forward reference, or another component's that a
        // parallel check has not reached) evaluates for this reader alone: its initializer may lower with
        // other widths than its check gives it, so its value is neither its memo nor its record, and any
        // caller that reads it also skips memoization.
        let seen = self.visible_node(m, cnode);
        let u0 = self.item_unseen;
        self.item_unseen = false;
        let iso = self.iso_enter();
        self.item_active.push(key);
        self.ndepth += 1;
        let mut lw = self.lowerer(m, cnode);
        let mut r = none();
        if lw.lower_const(cnode) {
            let args = Vector::<IVal>::new();
            r = self.run(&lw.body, &args);
        } else {
            self.lower_refused(&lw);
            let _ = self.bail();
        }
        self.ndepth -= 1;
        let _ = self.item_active.pop();
        // a dropped attempt (`item_defer`) records nothing
        let ok = !self.failed && !self.deferred;
        let clean = seen && !self.item_unseen;
        self.item_unseen = u0 || !clean;
        // A trap of its own that no budget caused fails the constant wherever it is evaluated; a cycle is
        // structural and does not depend on unchecked widths, so forward-reference cycles settle once too.
        if (clean || self.trap_kind == IT_TRAP_CYCLE) && self.failed && !self.deferred && own && self.trap.len() != 0 && self.trap_kind > IT_TRAP_BUDGET_DEPTH {
            let f = self.item_fail_of(true, true);
            self.item_dead.insert(key, f);
        }
        self.trap_in_constfn = self.trap_in_constfn || tcf0;
        self.val_note(key, r, ok && clean);
        // Inside `defer_enter`, an unchecked dependency caches for this evaluation's retry loop alone so
        // `defer_retry` makes progress, then `defer_leave` evicts it.
        let cache = clean || self.defer_base >= 0;
        let mut fz = none();
        if ok && cache && r.kind != IV_OBJ && r.kind != IV_PTR && r.kind != IV_NONE {
            self.item_memo.insert(key, r);
            if !clean {
                self.defer_ephem.push(key);
            }
        } else if ok && cache && r.kind == IV_OBJ {
            let n0 = self.item_frozen.len();
            fz = self.obj_freeze(r, 0);
            if fz.kind != IV_NONE {
                self.item_aggs.insert(key, fz);
                if !clean {
                    self.defer_ephem.push(key);
                } else if self.defer_base >= 0 {
                    self.defer_frozen_keep = self.item_frozen.len();
                }
            } else {
                self.item_frozen.truncate(n0);
            }
        }
        // A value with pointers keeps the objects it points into for the rest of the evaluation;
        // each reference copies it, as each reference of a frozen aggregate thaws one.
        let keep = ok && fz.kind == IV_NONE && (r.kind == IV_OBJ || r.kind == IV_PTR);
        self.iso_leave(iso, keep, false);
        if keep && cache {
            self.item_objs.insert(key, r);
            if !clean {
                self.defer_ephem.push(key);
            }
        }
        if self.deferred {
            return self.bail();
        }
        if spec || !ok {
            return r;
        }
        if fz.kind != IV_NONE {
            return self.obj_thaw(fz);
        }
        return self.obj_clone(r, 0);
    }

    // The value of generic constant `c.item` for the instance `c` names: a generic extend's constant
    // by its target's arguments, which bind the extend's parameters, a generic function's local
    // constant by its parameters' own arguments (`tc_local_const_env`); the initializer runs under
    // them.
    fn assoc_value(self: &mut Self, b: &ir::CoreBody, c: &ir::Constant) IVal {
        let n = c.targ_len() as usize;
        if n > OBJ_ARGS {
            return self.bail();
        }
        let mut rpm: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rpn: [NodeId; OBJ_ARGS] = [[0] = NODE_NONE];
        let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        for i in 0..n {
            let t0 = b.targ_pool[c.targ_start() as usize + i];
            let y0 = *self.p().module_ast_const(b.module).type_at(t0);
            if y0.kind == TypeKind::TYPE_GENERIC {
                rpm[i] = y0.module;
                rpn[i] = y0.as_data.decl;
            }
            let mut gm: ModuleId = 0;
            let mut gt = TYPE_NONE;
            if !self.rty(b.module, t0, &mut gm, &mut gt) {
                return self.bail();
            }
            if !self.p().module_ast_const(gm).type_concrete(gt) || self.ty_no_const(gm, gt, 0) {
                return self.bail();
            }
            ram[i] = gm;
            rat[i] = gt;
        }
        return self.inst_value(c.item.module, c.item.node, &rpm[0], &rpn[0], &ram[0], &rat[0], n);
    }

    // The value of generic constant `(m, cnode)` for the instance whose `n` concrete arguments are
    // `(am[i], at[i])`: a generic extend's constant takes its target's arguments, a local constant
    // its function's parameters `(pm[i], pn[i])` bound to them. Not memoized: the value depends on
    // the instance. The nesting bound stops a constant that names itself.
    fn inst_value(
        self: &mut Self,
        m: ModuleId,
        cnode: NodeId,
        pm: *const ModuleId,
        pn: *const NodeId,
        am: *const ModuleId,
        at: *const TypeId,
        n: usize,
    ) IVal {
        let mut ext = NODE_NONE;
        let ca = self.p().module_ast_const(m);
        if ca.at_const(cnode).kind != NodeKind::NODE_CONST {
            return self.bail();
        }
        let mut binds = Vector::<ISub>::new();
        if self.container_of(m, cnode, &mut ext) == 1 {
            if !self.bind_extend(&mut binds, m, ext, n as u8, am, at) {
                return self.bail();
            }
        } else if ca.at_const(cnode).as_const_def().is_local {
            for i in 0..n {
                if unsafe pn[i] == NODE_NONE || !self.subst_add(
                    &mut binds,
                    unsafe pm[i],
                    unsafe pn[i],
                    unsafe am[i],
                    unsafe at[i],
                ) {
                    return self.bail();
                }
            }
        } else {
            return self.bail();
        }
        // counted inside the current constant's evaluation, whose own depth it is
        if self.inst_n >= IT_ITEM_MAX_NEST {
            return self.trap_none(IT_TRAP_BUDGET_DEPTH, "constant evaluation nests too deeply");
        }
        let mut lw = self.lowerer(m, cnode);
        for i in 0..binds.len() {
            let sb = *binds.at(i);
            lw.env.push(irl::LSub { pm: sb.pmod, pnode: sb.pnode, am: sb.am, at: sb.at });
        }
        if !lw.lower_const(cnode) {
            self.lower_refused(&lw);
            return self.bail();
        }
        self.item_active.push(m as u64 << 32 | cnode as u64);
        let sb0 = self.subst.len();
        for i in 0..binds.len() {
            self.subst.push(*binds.at(i));
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        let args = Vector::<IVal>::new();
        // a constant's frame is static storage: its value may point into it
        let l0 = self.lvl;
        self.lvl = 0;
        self.inst_n += 1;
        self.ndepth += 1;
        let r = self.run(&lw.body, &args);
        self.ndepth -= 1;
        self.inst_n -= 1;
        self.lvl = l0;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);
        let _ = self.item_active.pop();
        return r;
    }

    /// Evaluate generic constant `(m, cnode)` for the instance whose `n` concrete arguments are
    /// `(am[i], at[i])`, binding parameters `(pm[i], pn[i])` for a local constant (`inst_value`),
    /// through a reused interpreter (see `eval_const_in`).
    pub(package) fn eval_const_inst(
        self: &mut Self,
        m: ModuleId,
        cnode: NodeId,
        pm: *const ModuleId,
        pn: *const NodeId,
        am: *const ModuleId,
        at: *const TypeId,
        n: usize,
    ) IVal {
        self.eval_reset(m);
        self.subst.truncate(0);
        self.sub_base = 0;
        return self.inst_value(m, cnode, pm, pn, am, at, n);
    }

    /// The cell holding the value of referenced item `it`. A constant or static has one per
    /// evaluation, so every frame's place of it and every address taken of it name the same
    /// storage, as the emitted item does (`capture` spells an address into its cell as its symbol);
    /// a `static mut` has no value at compile time, only its address. Any other item (a
    /// const-generic parameter's binding) has one cell per frame. 0 when the value fails.
    fn item_cell(self: &mut Self, it: DefId) u32 {
        let key = it.module as u64 << 32 | it.node as u64;
        let nd = self.p().module_ast_const(it.module).at_const(it.node);
        let is_const = nd.kind == NodeKind::NODE_CONST;
        let is_static = is_const && nd.as_const_def().is_static_mut;
        switch self.item_cells.get(&key) {
            Some(c) => {
                // a cell a rolled-back speculation created is gone, or its id names another object
                let op = self.obj_ptr(*c);
                if op != null && unsafe (*op).item != 0 && unsafe (*op).dm == it.module && unsafe (*op).dn == it.node {
                    return *c;
                }
            },
            None => {},
        }
        let mut v = none();
        if !is_static {
            v = self.item_value(it.module, it.node);
            if self.failed || self.deferred {
                return 0;
            }
        }
        let cell = self.obj_static(1);
        if cell == 0 {
            return 0;
        }
        self.store(cell, 0, v);
        if is_const {
            self.obj_mut(cell).item = pick(is_static, 2u8, 1u8);
            self.obj_mut(cell).dm = it.module;
            self.obj_mut(cell).dn = it.node;
            self.item_cells.insert(key, cell);
        }
        return cell;
    }

    // Evaluate the constant dependencies of `(m, cnode)` dependency-first from an explicit work
    // stack, so each finds its own dependencies already decided (memoized, or failed in
    // `item_fail`) and a chain of any length never nests on the native stack. A dependency the
    // requester never reaches is evaluated too, but only its memo, its failure record and its steps
    // remain. A constant enters the stack at most once per evaluation (`item_seen`).
    fn prefetch_items(self: &mut Self, m: ModuleId, cnode: NodeId) {
        let key = m as u64 << 32 | cnode as u64;
        self.item_seen.insert(key);
        self.item_active.push(key); // the requester: a dependency reaching it is a cycle
        let mut work = Vector::<u64>::new();
        let mut ready = Vector::<bool>::new();
        self.item_deps(m, cnode, &mut work, &mut ready);
        // each queued constant is popped twice at most: expanded, then evaluated; a dropped attempt
        // (`item_defer`) stops
        while work.len() != 0 && !self.deferred {
            let k = work[work.len() - 1];
            let dm = (k >> 32) as ModuleId;
            let dn = (k & 0xFFFFFFFF) as NodeId;
            if ready[ready.len() - 1] {
                let _ = work.pop();
                let _ = ready.pop();
                self.item_speculate(dm, dn);
            } else {
                ready.set(ready.len() - 1, true);
                self.item_deps(dm, dn, &mut work, &mut ready);
            }
        }
        let _ = self.item_active.pop();
    }

    // Queue every constant `(m, cnode)` references that is neither memoized nor queued already.
    fn item_deps(self: &mut Self, m: ModuleId, cnode: NodeId, work: &mut Vector<u64>, ready: &mut Vector<bool>) {
        let mut lw = self.lowerer(m, cnode);
        if !lw.lower_const(cnode) {
            return;
        }
        let b = &lw.body;
        for i in 0..b.locals_len() {
            let ld = b.local(i as u32);
            if ld.storage == ir::LS_STATIC_REF {
                self.item_queue(ld.item, work, ready);
            }
        }
        for i in 0..b.consts_len() {
            let c = b.constant(i as u32);
            if c.kind == ir::CK_ITEM && c.targ_len() == 0 {
                self.item_queue(c.item, work, ready);
            }
        }
    }

    fn item_queue(self: &mut Self, d: DefId, work: &mut Vector<u64>, ready: &mut Vector<bool>) {
        let nd = self.p().module_ast_const(d.module).at_const(d.node);
        if nd.kind != NodeKind::NODE_CONST || nd.as_data.const_def.value == NODE_NONE || nd.as_const_def().is_extern || nd.as_const_def().is_static_mut {
            return;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if self.item_memo.contains_key(&key) || self.item_aggs.contains_key(&key) || self.item_dead.contains_key(&key) || self.item_seen.contains(
            &key,
        ) {
            return;
        }
        self.item_seen.insert(key);
        work.push(key);
        ready.push(false);
    }

    // Evaluate `(m, cnode)` ahead of its reference: a scalar value lands in the memo, an aggregate
    // in `item_aggs` or `item_objs`, a failure in `item_fail` for `item_replay`; the evaluation is
    // isolated (`iso_enter`), so nothing else remains.
    fn item_speculate(self: &mut Self, m: ModuleId, cnode: NodeId) {
        let key = m as u64 << 32 | cnode as u64;
        let trap0 = self.trap;
        let kind0 = self.trap_kind;
        let tsteps0 = self.trap_steps;
        let tn0 = self.trap_nframes;
        let tspan0 = self.trap_span;
        let tcf0 = self.trap_in_constfn;
        self.trap_in_constfn = false;
        let _ = self.item_value_in(m, cnode, true);
        // the trap is this constant's own only when none was set before it ran
        let own = trap0.len() == 0 && self.trap.len() != 0;
        if self.failed && !self.deferred {
            let f = self.item_fail_of(own, false);
            self.item_fail.insert(key, f);
        }
        self.failed = false;
        self.trap = trap0;
        self.trap_kind = kind0;
        self.trap_steps = tsteps0;
        self.trap_nframes = tn0;
        self.trap_span = tspan0;
        self.trap_in_constfn = tcf0;
    }

    // The failure record of the constant evaluation that just failed, its frames (those past the
    // current ones) appended to `item_dead_frames` (`dead`) or `item_fail_frames`. The evaluation
    // was isolated (`iso_enter`), so the trap's step count is its own.
    fn item_fail_of(self: &mut Self, own: bool, dead: bool) ItemFail {
        let frames = if dead {
            &mut self.item_dead_frames
        } else {
            &mut self.item_fail_frames
        };
        let fstart = frames.len() as u32;
        let mut dsteps: u32 = 0;
        if own {
            dsteps = self.trap_steps;
            for i in self.nframes..self.trap_nframes as u32 {
                frames.push(self.trap_stack[i as usize]);
            }
        }
        return ItemFail {
            trap: self.trap,
            kind: self.trap_kind,
            own: own,
            in_constfn: self.trap_in_constfn,
            steps: dsteps,
            fstart: fstart,
            flen: frames.len() as u32 - fstart,
        };
    }

    // Fail as the evaluation `f` of a constant failed, from the current frames: what evaluating it
    // here again would do (that evaluation is isolated, so the trap keeps its own step count).
    // `dead`: `f` is a record of `item_dead`.
    const fn item_replay(self: &mut Self, f: ItemFail, dead: bool) IVal {
        if f.own && self.trap.len() == 0 {
            self.trap = f.trap;
            self.trap_kind = f.kind;
            self.trap_steps = f.steps;
            self.trap_span = self.top_span;
            let mut n = self.nframes;
            for i in 0..n {
                self.trap_stack[i as usize] = self.fstack[i as usize];
            }
            let frames = if dead {
                &self.item_dead_frames
            } else {
                &self.item_fail_frames
            };
            for i in 0..f.flen {
                if n < IT_MAX_FRAMES {
                    self.trap_stack[n as usize] = *frames.at((f.fstart + i) as usize);
                    n += 1;
                }
            }
            self.trap_nframes = n as u8;
            self.trap_depth = self.item_active.len() as u32 + 1; // raised inside the constant
        }
        if f.in_constfn {
            self.trap_in_constfn = true;
        }
        return self.bail();
    }

    // Turn a string-literal value into its object form (byte heap block + the str struct with
    // ptr/len located by field name) so projections and calls read through it.
    fn str_materialize(self: &mut Self, m: ModuleId, v: IVal) IVal {
        let sp = tok::Span { start: (v.i >> 32) as u32, end: (v.i & 0xFFFFFFFF) as u32 };
        let src = self.src_of(m);
        if sp.end < sp.start || sp.end as usize > src.len() {
            return self.bail();
        }
        let form = v.f as i64;
        let ttk = ((form & 0xFF) as u8) as TokenType;
        let seg = (form & 256) != 0;
        let raw = ttk == TokenType::RawStringLiteral || ttk == TokenType::MatchertextLiteral;
        let mut i = sp.start;
        let mut endpos = sp.end;
        if sp.end == sp.start {
            // nothing to scan: fall through with an empty range
        } else if !seg && ttk == TokenType::MatchertextLiteral {
            // past `Md"(` and before `)"`; the delimiter chain ends at the quote
            while i < sp.end && src.byte_at(i as usize) != 34 {
                i += 1;
            }
            if i + 2 >= sp.end {
                return self.bail();
            }
            i += 2;
            endpos = sp.end - 2;
        } else if !seg && ttk == TokenType::RawStringLiteral && sp.end > sp.start && src.byte_at(sp.start as usize) != 34 && src.byte_at(
            sp.start as usize,
        ) != 35 {
            // a verbatim content span (meta strings): no delimiters at all
        } else if !seg {
            let mut hashes: u32 = 0;
            while i < sp.end && src.byte_at(i as usize) != 34 {
                if src.byte_at(i as usize) == 35 {
                    hashes += 1;
                }
                i += 1;
            }
            if i >= sp.end {
                return self.bail();
            }
            i += 1;
            endpos = sp.end - 1;
            if raw {
                endpos -= hashes;
            }
        }
        if endpos - i > 4096 {
            return self.bail();
        }
        // The text, a doubled template brace as one, then its escapes decoded.
        let mut text = String::new();
        while i < endpos {
            let c = src.byte_at(i as usize);
            i += 1;
            if seg && ttk != TokenType::MatchertextLiteral && (c == 123 || c == 125) && i < endpos && src.byte_at(
                i as usize,
            ) == c {
                i += 1;
            }
            text.push_byte(c);
        }
        let mut dec = String::new();
        if raw {
            dec.push_string(&text);
        } else {
            tok::str_decode(&text, &mut dec);
        }
        let mut bytes = Vector::<u8>::with_capacity(dec.len());
        for k in 0..dec.len() {
            bytes.push(dec.as_str().byte_at(k));
        }
        return self.str_object(m, v.ty, &mut bytes);
    }

    // Allocate a NUL-terminated byte block and wrap it as a `str` struct (or raw pointer when `as_ptr`).
    fn make_str_val(
        self: &mut Self,
        dm: ModuleId,
        dn: NodeId,
        tm: ModuleId,
        ty: TypeId,
        ptr: *const u8,
        nb: u32,
        is_static: bool,
        as_ptr: bool,
    ) IVal {
        let block = if is_static {
            self.obj_static(nb + 1)
        } else {
            self.obj_new(nb + 1)
        };
        if block == 0 {
            return none();
        }
        self.obj_mut(block).heap = 1;
        self.obj_mut(block).bytes = nb + 1;
        self.obj_mut(block).em = 0;
        self.obj_mut(block).et = Ast::builtin(BuiltinType::BT_U8);
        self.obj_mut(block).esz = 1;
        for k in 0..nb {
            self.obj_mut(block).slots.set(
                k as usize,
                iv_int(0, Ast::builtin(BuiltinType::BT_U8), unsafe ptr[k as usize]),
            );
        }
        self.obj_mut(block).slots.set(nb as usize, iv_int(0, Ast::builtin(BuiltinType::BT_U8), 0));
        if as_ptr {
            return iv_ptr(0, ty, block, 0);
        }
        let dv = self.decl_view(dm, dn);
        if dv.fp < 0 || dv.fl < 0 {
            return if is_static {
                self.bail()
            } else {
                none()
            };
        }
        let so = self.obj_decl(self.field_count(dm, dn), dm, dn);
        if so == 0 {
            return none();
        }
        self.obj_mut(so).slots.set(dv.fp as usize, iv_ptr(0, TYPE_NONE, block, 0));
        self.obj_mut(so).slots.set(dv.fl as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), nb));
        return IVal { kind: IV_OBJ, tm: tm, ty: ty, i: so, f: 0.0 };
    }

    // A `str` value of type `ty` (of module `m`) over a static copy of `bytes`; for a pointer type, the
    // copy's address.
    fn str_object(self: &mut Self, m: ModuleId, ty: TypeId, bytes: &mut Vector<u8>) IVal {
        let a = self.p().module_ast_const(m);
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        let ptr = ty != TYPE_NONE && a.type_at(ty).kind == TypeKind::TYPE_POINTER;
        if ty != TYPE_NONE {
            let y = *a.type_at(ty);
            if y.kind == TypeKind::TYPE_STRUCT {
                dm = y.module;
                dn = y.as_data.decl;
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                let it2 = *a.instance(y.as_data.inst);
                dm = it2.module;
                dn = it2.decl;
            }
        }
        if dn == NODE_NONE && !ptr {
            return self.bail();
        }
        return self.make_str_val(dm, dn, m, ty, bytes.as_slice().ptr, bytes.len() as u32, true, ptr);
    }

    // A fixed array flowing into a slice-typed destination wraps into a view over its own
    // storage (mirroring the emitter's use-site wrap); anything else passes through.
    // A spelled-count designated literal is SHORTER than its destination array: C zero-fills the
    // tail at the destination, so the object grows zeroed slots to the destination extent here.
    fn arr_widen(self: &mut Self, rm: ModuleId, y: Ty, v: IVal) IVal {
        let want_len = self.arr_count(rm, &y, 0, NODE_NONE, 0, null, null);
        let vid = v.i as u32;
        if !self.obj_valid(vid) || want_len <= 0 {
            return v;
        }
        {
            let op = self.obj_ref(vid);
            if op.dn != NODE_NONE || op.heap != 0 || op.is_enum != 0 || op.clos != 0 {
                return v;
            }
        }
        let have = self.obj_ref(vid).slots.len() as i64;
        if have >= want_len {
            return v;
        }
        let mut em2 = rm;
        let mut et2 = y.as_data.arr.elem;
        let _ = self.rty(rm, y.as_data.arr.elem, &mut em2, &mut et2);
        let ez = self.zero_of(em2, et2, 0);
        self.failed = false;
        if ez.kind == IV_NONE {
            return v;
        }
        if self.live_slots + (want_len - have) as u64 > self.max_slots {
            return v;
        }
        self.live_slots += (want_len - have) as u64;
        for _ in have..want_len {
            let cloned = self.obj_clone(ez, 0);
            let c0 = self.obj_ref(v.i as u32).slots.capacity();
            self.obj_mut(v.i as u32).slots.push(none());
            self.slot_cap += (self.obj_ref(v.i as u32).slots.capacity() - c0) as u64;
            self.store(v.i as u32, self.obj_ref(v.i as u32).slots.len() - 1, cloned);
        }
        return v;
    }

    fn maybe_slice_wrap(self: &mut Self, m: ModuleId, want: TypeId, v: IVal) IVal {
        if v.kind != IV_OBJ || want == TYPE_NONE {
            return v;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(m, want, &mut rm, &mut rt) {
            return v;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.arr_widen(rm, y, v);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return v;
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let dv = self.decl_view(it.module, it.decl);
        if dv.fp < 0 || dv.fl < 0 {
            return v; // not a slice-family destination
        }
        let vid = v.i as u32;
        if !self.obj_valid(vid) {
            return v;
        }
        let n = {
            let op = self.obj_ref(vid);
            if op.dm == it.module && op.dn == it.decl {
                return v; // already the view
            }
            if op.dn != NODE_NONE || op.heap != 0 || op.is_enum != 0 || op.clos != 0 {
                return v; // only shapeless (array) objects wrap
            }
            op.slots.len() as i64
        };
        let w = self.slice_view(m, want, vid, 0, n);
        if w.kind == IV_OBJ {
            return w;
        }
        self.failed = false;
        return v;
    }

    // A Slice/SliceMut view struct over storage (obj, off) with `n` elements; the decl comes
    // from the resolved slice type. IV_NONE = untranslatable target.
    fn slice_view(self: &mut Self, m: ModuleId, sty: TypeId, obj: u32, off: u32, n: i64) IVal {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(m, sty, &mut rm, &mut rt) {
            return none();
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return none();
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let sm = it.module;
        let sn = it.decl;
        let dv = self.decl_view(sm, sn);
        let ptr_i = dv.fp;
        let len_i = dv.fl;
        if ptr_i < 0 || len_i < 0 || n < 0 {
            return none();
        }
        let so = self.obj_decl(self.field_count(sm, sn), sm, sn);
        if so == 0 {
            return none();
        }
        self.obj_mut(so).nargs = 1;
        self.obj_mut(so).am[0] = if it.n > 0 {
            rm
        } else {
            0
        };
        self.obj_mut(so).at[0] = if it.n > 0 {
            it.args[0]
        } else {
            TYPE_NONE
        };
        self.obj_mut(so).slots.set(ptr_i as usize, iv_ptr(0, TYPE_NONE, obj, off));
        self.obj_mut(so).slots.set(len_i as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), n));
        return IVal { kind: IV_OBJ, tm: m, ty: sty, i: so, f: 0.0 };
    }

    // The byte contents of a `str` value: a literal decodes its span, a view struct reads its
    // ptr block. False = not a str-shaped value (or an unreadable one).
    fn str_bytes(self: &mut Self, v: IVal, out: &mut Vector<u8>) bool {
        let mut sv = v;
        if sv.kind == IV_STR {
            sv = self.str_materialize(sv.tm, sv);
            if self.failed || sv.kind != IV_OBJ {
                self.failed = false;
                return false;
            }
        }
        if sv.kind != IV_OBJ {
            return false;
        }
        let sid = sv.i as u32;
        if !self.obj_valid(sid) || self.obj_ref(sid).dn == NODE_NONE {
            return false;
        }
        let dm = self.obj_ref(sid).dm;
        let dn = self.obj_ref(sid).dn;
        let dv = self.decl_view(dm, dn);
        let ptr_i = dv.fp;
        let len_i = dv.fl;
        if ptr_i < 0 || len_i < 0 {
            return false;
        }
        let pv = self.obj_ref(sid).slots[ptr_i as usize];
        let lv = self.obj_ref(sid).slots[len_i as usize];
        return self.ptr_bytes(pv, lv, out);
    }

    // The `lv` bytes pointer `pv` addresses, appended to `out`; false when they are not all known.
    fn ptr_bytes(self: &mut Self, pv: IVal, lv: IVal, out: &mut Vector<u8>) bool {
        if lv.kind != IV_INT || lv.i < 0 {
            return false;
        }
        if lv.i == 0 {
            return true;
        }
        if pv.kind != IV_PTR || pv_obj(pv) == 0 {
            return false;
        }
        let bid = pv_obj(pv);
        if !self.obj_valid(bid) || self.obj_ref(bid).dead != 0 {
            return false;
        }
        let off = pv_off(pv) as u64;
        if off + lv.i as u64 > self.obj_ref(bid).slots.len() as u64 {
            return false;
        }
        for i in 0..lv.i {
            let bv = self.obj_ref(bid).slots[(off + i as u64) as usize];
            if bv.kind != IV_INT {
                return false;
            }
            out.push((bv.i & 0xff) as u8);
        }
        return true;
    }

    // Resolve a place to (object id, slot). Frame locals live in the frame's env object, so every
    // resolved place is object-addressed; derefs walk through abstract pointers with the UB ladder.
    // Address element `idx` past pointer `p` (a `ty` element) into (obj, slot) and its value
    // into `out`, through the UB ladder: null, freed and out-of-bounds targets trap; a non-null
    // sentinel is a benign failure unless it names a zero-size cell.
    fn ptr_elem(
        self: &mut Self,
        b: &ir::CoreBody,
        p: IVal,
        idx: i64,
        ty: TypeId,
        obj: &mut u32,
        slot: &mut u32,
        out: &mut IVal,
    ) bool {
        // No pointer value (a parameter the probe has no value of): no trap is provable.
        if p.kind != IV_PTR {
            return self.fail();
        }
        let tid = pv_obj(p);
        if tid == 0 {
            if pv_off(p) != 0 {
                if self.zst_cell(b, ty, obj, slot) {
                    *out = self.obj_ref(*obj).slots[0];
                    return true;
                }
                return self.fail(); // sentinel pointer: benign, not provable UB
            }
            self.it_trap(IT_TRAP_UB_NULL_DEREF, "null dereference");
            return false;
        }
        if !self.obj_valid(tid) || self.obj_ref(tid).item == 2 {
            return self.fail(); // a `static mut` is read and written at run time only
        }
        let td = self.obj_ref(tid).dead;
        if td != 0 {
            return self.dead_trap(td);
        }
        let no = pv_off(p) as i64 + idx;
        if no < 0 || no as usize >= self.obj_ref(tid).slots.len() {
            // Past a member array: the enclosing object's scalars, as C lays them out.
            let fe = self.flat_elem(tid, no, obj, slot);
            if fe == FE_OK {
                *out = self.obj_ref(*obj).slots[(*slot) as usize];
                return true;
            }
            if fe == FE_UNKNOWN {
                return self.fail();
            }
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        *obj = tid;
        *slot = no as u32;
        *out = self.obj_ref(tid).slots[no as usize];
        return true;
    }

    // Slot `no` of object `tid` past its slots, where `tid` is held by value in a slot of another
    // object (a member array, the element of an array of structs): the scalar `no` places after slot
    // 0 in the outermost holder (not a frame, a closure environment or an item cell), counted in
    // member order. C lays out a run of one scalar type with no gap, so when every scalar from slot 0
    // to it has slot 0's type the pointer reaches that element in memory: FE_OK, `obj` and `slot` set.
    // FE_OUT when the element is outside the outermost holder; FE_UNKNOWN when a scalar's type does
    // not resolve here or differs (its bytes are not modeled).
    const fn flat_elem(self: &Self, tid: u32, no: i64, obj: &mut u32, slot: &mut u32) u8 {
        let mut root = tid;
        for _ in 0..16 {
            let h = self.holder_of(root);
            if h == 0 {
                break;
            }
            root = h;
        }
        if root == tid || self.obj_ref(tid).slots.len() == 0 {
            return FE_OUT;
        }
        let mut leaves = Vector::<u64>::new();
        self.leaves_of(root, &mut leaves, 0);
        let me = tid as u64 << 32;
        let mut start: i64 = -1;
        for k in 0..leaves.len() {
            if leaves[k] == me {
                start = k as i64;
                break;
            }
        }
        let at = start + no;
        if start < 0 || at < 0 || at as usize >= leaves.len() {
            return FE_OUT;
        }
        let v0 = self.obj_ref(tid).slots[0];
        let mut b0 = BuiltinType::BT_COUNT;
        if v0.kind != IV_INT && v0.kind != IV_FLOAT || !self.bt_of(v0.tm, v0.ty, &mut b0) {
            return FE_UNKNOWN;
        }
        let mut lo = start;
        let mut hi = at;
        if at < start {
            lo = at;
            hi = start;
        }
        for k in lo..hi + 1 {
            let o = (leaves[k as usize] >> 32) as u32;
            let v = self.obj_ref(o).slots[(leaves[k as usize] as u32) as usize];
            let mut b = BuiltinType::BT_COUNT;
            if v.kind != v0.kind || !self.bt_of(v.tm, v.ty, &mut b) || b != b0 {
                return FE_UNKNOWN;
            }
        }
        *obj = (leaves[at as usize] >> 32) as u32;
        *slot = leaves[at as usize] as u32;
        return FE_OK;
    }

    // The live object that holds object `id` by value in a slot, or 0: a frame, a closure environment
    // and an item cell hold variables, not members.
    const fn holder_of(self: &Self, id: u32) u32 {
        for o in 1..self.objs_live as u32 + 1 {
            let ob = self.obj_ref(o);
            if ob.dead != 0 || ob.frame != 0 || ob.clos != 0 || ob.item != 0 {
                continue;
            }
            for k in 0..ob.slots.len() {
                let v = ob.slots[k];
                if v.kind == IV_OBJ && v.i == id as i64 {
                    return o;
                }
            }
        }
        return 0;
    }

    // The scalar slots of object `o` and of the objects its slots hold, in member order, as
    // object << 32 | slot.
    const fn leaves_of(self: &Self, o: u32, out: &mut Vector<u64>, depth: u32) {
        if !self.obj_valid(o) || depth > 16 {
            return;
        }
        let n = self.obj_ref(o).slots.len();
        for k in 0..n {
            let v = self.obj_ref(o).slots[k];
            if v.kind == IV_OBJ {
                self.leaves_of(v.i as u32, out, depth + 1);
            } else {
                out.push(o as u64 << 32 | k as u64);
            }
        }
    }

    fn resolve_place(self: &mut Self, b: &ir::CoreBody, env: u32, pid: ir::PlaceId, obj: &mut u32, slot: &mut u32) bool {
        let pl = b.place(pid);
        *obj = env;
        *slot = pl.base;
        if b.local(pl.base).storage == ir::LS_STATIC_REF {
            // a referenced item: its place is its cell, which the local slot points at from the
            // first touch on, so projections read through it like any other local
            let mut cref = self.obj_ref(env).slots[pl.base as usize];
            if cref.kind == IV_NONE {
                let cell = self.item_cell(b.local(pl.base).item);
                if cell == 0 {
                    return false;
                }
                cref = iv_ptr(0, TYPE_NONE, cell, 0);
                self.obj_mut(env).slots.set(pl.base as usize, cref);
            }
            *obj = pv_obj(cref);
            *slot = 0;
            if self.obj_ref(*obj).item == 2 {
                return self.fail(); // a `static mut` is read and written at run time only
            }
        }
        let mut cur = self.obj_ref(*obj).slots[(*slot) as usize];
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            // a string literal materializes into its object form the moment a projection reads
            // through it (identity is preserved by writing the object back)
            if cur.kind == IV_STR {
                let sv = self.str_materialize(cur.tm, cur);
                if self.failed || sv.kind != IV_OBJ {
                    return self.fail();
                }
                self.store(*obj, (*slot) as usize, sv);
                cur = sv;
            }
            if pj.kind == ir::PJ_DEREF {
                if cur.kind == IV_OBJ {
                    // an aggregate handle IS its referent (object ids alias like refs)
                    if i + 1 == pl.proj_len {
                        self.deref_obj = cur.i as u32;
                    }
                    continue;
                }
                // the UB ladder, WITHOUT requiring the target initialized (a store through the
                // pointer addresses uninitialized storage legitimately)
                if cur.kind != IV_PTR {
                    return self.fail();
                }
                if !self.ptr_elem(b, cur, 0, pj.ty, obj, slot, &mut cur) {
                    return false;
                }
                continue;
            }
            let mut idx: i64 = -1;
            let mut is_union = false;
            if pj.kind == ir::PJ_FIELD {
                if pj.data == ir::PJ_UNION_FIELD {
                    is_union = true;
                }
                if pj.sub != NODE_NONE {
                    // owner decl comes from the CURRENT object's identity when it has one, else
                    // from the value's type
                    let mut dm: ModuleId = 0;
                    let mut dn = NODE_NONE;
                    if cur.kind == IV_OBJ {
                        let cid = cur.i as u32;
                        if self.obj_valid(cid) && self.obj_ref(cid).dn != NODE_NONE {
                            dm = self.obj_ref(cid).dm;
                            dn = self.obj_ref(cid).dn;
                        }
                    }
                    if dn == NODE_NONE {
                        let a = self.p().module_ast_const(cur.tm);
                        if cur.ty == TYPE_NONE {
                            return self.fail();
                        }
                        let y = *a.type_at(cur.ty);
                        if y.kind == TypeKind::TYPE_STRUCT {
                            dm = y.module;
                            dn = y.as_data.decl;
                        } else if y.kind == TypeKind::TYPE_INSTANCE {
                            let it2 = *a.instance(y.as_data.inst);
                            dm = it2.module;
                            dn = it2.decl;
                        } else {
                            return self.fail();
                        }
                    }
                    idx = self.field_ordinal(dm, dn, pj.sub);
                } else if pj.data != ir::IR_NONE && !is_union {
                    idx = pj.data;
                }
            } else if pj.kind == ir::PJ_INDEX_CONST {
                idx = pj.data;
            } else if pj.kind == ir::PJ_INDEX_OP {
                let iv = self.operand(b, env, pj.data);
                if iv.kind != IV_INT {
                    return self.fail();
                }
                idx = iv.i;
            } else if pj.kind == ir::PJ_DOWNCAST {
                // payload slots follow the tag: slot k of variant payload = 1 + k, resolved by the
                // following field projection; the downcast itself just checks the object
                if cur.kind != IV_OBJ {
                    return self.fail();
                }
                continue;
            } else {
                return self.fail();
            }
            if cur.kind == IV_OBJ && (pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP) {
                // subscripting a length-carrying view (str/Slice/SliceMut/Vector) or an Array
                // routes through its storage member, exactly as cemit subscripts `.ptr`/`.data`
                let vid = cur.i as u32;
                if self.obj_valid(vid) && self.obj_ref(vid).dn != NODE_NONE {
                    let vdm = self.obj_ref(vid).dm;
                    let vdn = self.obj_ref(vid).dn;
                    let dv = self.decl_view(vdm, vdn);
                    let vk = dv.kind;
                    let pord = dv.p;
                    let lord = dv.l;
                    if vk == 1 {
                        let lenv = self.obj_ref(vid).slots[lord as usize];
                        if lenv.kind == IV_INT && (idx < 0 || idx >= lenv.i) {
                            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
                            return false;
                        }
                        cur = self.obj_ref(vid).slots[pord as usize];
                        if cur.kind != IV_PTR {
                            return self.fail();
                        }
                    } else if vk == 2 {
                        cur = self.obj_ref(vid).slots[pord as usize];
                    }
                }
            }
            if idx >= 0 && cur.kind == IV_PTR && (pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP) {
                // p[i] through a pointer VALUE: address (p.obj, p.off + i) with the UB ladder
                if !self.ptr_elem(b, cur, idx, pj.ty, obj, slot, &mut cur) {
                    return false;
                }
                continue;
            }
            if idx >= 0 && cur.kind != IV_OBJ && cur.kind != IV_NONE && (pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP) {
                // pointer-style element addressing: the index moves the SLOT position within the
                // addressed object's storage (the abstract heap is slot-indexed); an UNINITIALIZED
                // base is unknown storage, a benign failure, never a provable OOB
                if !self.obj_valid(*obj) {
                    return self.fail();
                }
                let ns = (*slot) as i64 + idx;
                if ns < 0 || ns as usize >= self.obj_ref(*obj).slots.len() {
                    let fe = self.flat_elem(*obj, ns, obj, slot);
                    if fe == FE_OK {
                        cur = self.obj_ref(*obj).slots[(*slot) as usize];
                        continue;
                    }
                    if fe == FE_UNKNOWN {
                        return self.fail();
                    }
                }
                if ns < 0 || ns as usize >= self.obj_ref(*obj).slots.len() {
                    self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
                    return false;
                }
                *slot = ns as u32;
                cur = self.obj_ref(*obj).slots[ns as usize];
                continue;
            }
            if idx < 0 || cur.kind != IV_OBJ {
                return self.fail();
            }
            let id = cur.i as u32;
            if !self.obj_valid(id) {
                return self.fail();
            }
            // enum payload objects store the tag at slot 0
            let mut base_slot = idx;
            if self.obj_ref(id).is_enum != 0 {
                base_slot = idx + 1;
            }
            if base_slot < 0 || base_slot as usize >= self.obj_ref(id).slots.len() {
                if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                    self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
                } else {
                    self.failed = true;
                }
                return false;
            }
            // a union read through a member other than the one written is refused; the write
            // path re-marks the active member after resolution. A plain read or write of a scalar
            // member while another scalar is active (`f64_bits`) resolves to the active one, the
            // member asked for in `pun_slot`, and the caller retypes the bits.
            let uact0 = self.obj_ref(id).uactive;
            if is_union && uact0 >= 0 && uact0 != base_slot as i32 && self.obj_ref(id).slots[base_slot as usize].kind == IV_NONE && self.obj_ref(
                id,
            ).slots[uact0 as usize].kind == IV_INT && (!self.pun_ok || i + 1 != pl.proj_len) {
                // Storage that holds no value yet (`Uninit`: a scalar placeholder written, the member
                // asked for never): the member becomes the active one, zero-filled as C's storage, and
                // its parts are written through it. A Box has no zero: the evaluation stops.
                // `zero_field` makes objects, which may move every object: it takes copies of the
                // instance arguments, and the object is found again after it.
                let mut zam: [ModuleId; OBJ_ARGS] = [[0] = 0];
                let mut zat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
                let zn = self.obj_ref(id).nargs;
                for gi in 0..zn {
                    zam[gi as usize] = self.obj_ref(id).am[gi as usize];
                    zat[gi as usize] = self.obj_ref(id).at[gi as usize];
                }
                let (zdm, zdn) = (self.obj_ref(id).dm, self.obj_ref(id).dn);
                let z = self.zero_field(zdm, zdn, zn, &zam[0], &zat[0], base_slot as u32);
                self.failed = false;
                if z.kind == IV_NONE {
                    return self.fail();
                }
                let op = self.obj_mut(id);
                op.slots.set(base_slot as usize, z);
                let prev_u = op.uactive as usize;
                op.slots.set(prev_u, none());
                op.uactive = base_slot as i32;
            }
            let uact1 = self.obj_ref(id).uactive;
            if is_union && uact1 >= 0 && uact1 != base_slot as i32 {
                let av = self.obj_ref(id).slots[uact1 as usize];
                if !self.pun_ok || i + 1 != pl.proj_len || av.kind != IV_INT && av.kind != IV_FLOAT {
                    return self.fail();
                }
                self.pun_slot = base_slot;
                base_slot = uact1;
            }
            *obj = id;
            *slot = base_slot as u32;
            cur = self.obj_ref(id).slots[base_slot as usize];
        }
        return true;
    }

    // A zero-sized pointee behind a sentinel pointer (`alignof(T) as *mut T`) has no storage: every
    // such place resolves to one shared cell, so loads, stores and borrows of zero-sized values
    // through it evaluate. False for a pointee with a size (the caller's benign failure stands).
    fn zst_cell(self: &mut Self, b: &ir::CoreBody, ty: TypeId, obj: &mut u32, slot: &mut u32) bool {
        let mut m: ModuleId = 0;
        let mut t = TYPE_NONE;
        if !self.rty(b.module, ty, &mut m, &mut t) {
            return false;
        }
        let l = self.lsvc.layout(m, t);
        if !l.ok || l.size != 0 {
            return false;
        }
        if self.zcell == 0 {
            self.zcell = self.obj_static(1);
            if self.zcell == 0 {
                return false;
            }
        }
        *obj = self.zcell;
        *slot = 0;
        return true;
    }

    fn read_place(self: &mut Self, b: &ir::CoreBody, env: u32, pid: ir::PlaceId) IVal {
        let pl = b.place(pid);
        if pl.proj_len == 0 && b.local(pl.base).storage != ir::LS_STATIC_REF {
            return self.obj_ref(env).slots[pl.base as usize];
        }
        let mut obj: u32 = 0;
        let mut slot: u32 = 0;
        self.pun_ok = true;
        self.pun_slot = -1;
        let ok = self.resolve_place(b, env, pid, &mut obj, &mut slot);
        self.pun_ok = false;
        if !ok {
            return none();
        }
        let v = self.obj_ref(obj).slots[slot as usize];
        if self.pun_slot < 0 {
            return v;
        }
        return self.repun(v, b.module, pl.ty);
    }

    // Scalar `v` of the active union member read as `(m, t)`, another member of its width: its bits
    // retyped (an f64 as a u64, a u32 as an f32). A width that differs is no compile-time value.
    fn repun(self: &mut Self, v: IVal, m: ModuleId, t: TypeId) IVal {
        let mut sb = BuiltinType::BT_COUNT;
        let mut db = BuiltinType::BT_COUNT;
        if !self.bt_of(v.tm, v.ty, &mut sb) || !self.bt_of(m, t, &mut db) {
            return self.bail();
        }
        let pw = self.pw();
        // `bt_bits` measures the integers; an f32 is 32 bits, an f64 64.
        let ws = pick(sb == BuiltinType::BT_F32, 32, bt_bits(sb, pw));
        let wd = pick(db == BuiltinType::BT_F32, 32, bt_bits(db, pw));
        if ws != wd {
            return self.bail();
        }
        // A NaN that an operation made has no fixed sign or payload: the target picks them.
        if self.pa_on && v.kind == IV_FLOAT && v.f != v.f {
            return self.bail();
        }
        return Interp::bits_lane(Interp::lane_bits(v, sb, pw), db, m, t, pw);
    }

    // Scalar `v` read from or written to place `pid`, typed by the place: the PLACE's checked type
    // is authoritative, as a literal may carry its own (pre-adoption) type, and width-sensitive ops
    // and pointer views of the stored slot derive widths from it.
    fn place_typed(self: &Self, b: &ir::CoreBody, pid: ir::PlaceId, v: IVal) IVal {
        if v.kind != IV_INT && v.kind != IV_FLOAT {
            return v;
        }
        let pty = b.place(pid).ty;
        if v.ty == pty && v.tm == b.module {
            return v;
        }
        if pty == TYPE_NONE {
            return v;
        }
        if pty <= BuiltinType::BT_COUNT as u32 {
            return IVal { kind: v.kind, tm: b.module, ty: pty, i: v.i, f: v.f };
        }
        let mut pb = BuiltinType::BT_COUNT;
        if !self.bt_of(b.module, pty, &mut pb) || pb == BuiltinType::BT_COUNT {
            return v;
        }
        return IVal { kind: v.kind, tm: b.module, ty: pty, i: v.i, f: v.f };
    }

    fn write_place(self: &mut Self, b: &ir::CoreBody, env: u32, pid: ir::PlaceId, v0: IVal) {
        let pl = b.place(pid);
        if pl.proj_len == 0 && b.local(pl.base).storage != ir::LS_STATIC_REF && v0.kind != IV_OBJ && v0.kind != IV_STR && v0.kind != IV_PTR && v0.kind != IV_NONE {
            let v = self.place_typed(b, pid, v0);
            self.obj_mut(env).slots.set(pl.base as usize, v);
            return;
        }
        let v = self.place_typed(b, pid, self.maybe_slice_wrap(b.module, pl.ty, v0));
        let mut obj: u32 = 0;
        let mut slot: u32 = 0;
        self.pun_ok = true;
        self.pun_slot = -1;
        self.deref_obj = 0;
        let ok = self.resolve_place(b, env, pid, &mut obj, &mut slot);
        self.pun_ok = false;
        let target = self.deref_obj;
        self.deref_obj = 0;
        if !ok {
            return;
        }
        if self.pun_slot >= 0 {
            // A write through another scalar member makes that member the active one.
            slot = self.pun_slot as u32;
        }
        // A reference-typed local binds an aggregate handle without a copy, as a reference-typed
        // parameter does (`run`): the handle is the reference.
        if v.kind == IV_OBJ && obj == env && pl.proj_len == 0 && self.ref_like(b.module, pl.ty) {
            self.obj_mut(env).slots.set(slot as usize, v);
            return;
        }
        let cv = self.obj_clone(v, 0);
        if v.kind != IV_NONE && cv.kind == IV_NONE {
            self.failed = true;
            return;
        }
        if target != 0 && cv.kind == IV_OBJ && cv.i as u32 != target {
            // `*r = v` through an aggregate handle: the referent takes v's contents in place, so
            // the caller's binding the handle aliases sees them.
            let sid = cv.i as u32;
            if !self.obj_valid(target) || !self.obj_valid(sid) || self.obj_ref(target).slots.len() != self.obj_ref(sid).slots.len() {
                self.failed = true;
                return;
            }
            let nslots = self.obj_ref(sid).slots.len();
            for k in 0..nslots {
                let sv = self.obj_ref(sid).slots[k];
                self.store(target, k, sv);
            }
            let su = self.obj_ref(sid).uactive;
            self.obj_mut(target).uactive = su;
            return;
        }
        if !self.obj_valid(obj) {
            self.failed = true;
            return;
        }
        // a union member write marks the active member
        let ou = self.obj_ref(obj).uactive;
        let odn = self.obj_ref(obj).dn;
        let odm = self.obj_ref(obj).dm;
        if ou >= 0 || odn != NODE_NONE && obj != env && self.is_union_decl(odm, odn) {
            self.obj_mut(obj).uactive = slot as i32;
        }
        self.store(obj, slot as usize, cv);
    }

    // Whether type `ty` of module `m` is a reference or a pointer: an aggregate handle of that type
    // is the reference, aliasing its referent.
    fn ref_like(self: &Self, m: ModuleId, ty: TypeId) bool {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if ty == TYPE_NONE || !self.rty(m, ty, &mut rm, &mut rt) {
            return false;
        }
        let yk = self.p().module_ast_const(rm).type_at(rt).kind;
        return yk == TypeKind::TYPE_REFERENCE || yk == TypeKind::TYPE_POINTER;
    }

    const fn is_union_decl(self: &Self, dm: ModuleId, dn: NodeId) bool {
        let a = self.p().module_ast_const(dm);
        return a.at_const(dn).kind == NodeKind::NODE_STRUCT && a.ext_agg(dn).is_union;
    }

    // ---- operands and rvalues ---------------------------------------------------------------------

    fn operand(self: &mut Self, b: &ir::CoreBody, env: u32, opid: ir::OperandId) IVal {
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let v = self.read_place(b, env, op.data);
            return self.place_typed(b, op.data, v);
        }
        if op.kind != ir::OP_CONST {
            return self.bail();
        }
        let c = b.constant(op.data);
        if c.kind == ir::CK_INT {
            // Lowering parses every integer and char literal into `c.val` (0 for `null`, past-u64
            // overflow, or malformed char literals), so only `c.val == 0` with a non-empty span needs
            // source inspection.
            if c.val != 0 || c.raw.end <= c.raw.start {
                return iv_int(b.module, c.ty, c.val);
            }
            let s0n = self.src_of(b.module);
            if c.raw.end == c.raw.start + 1 && c.raw.start as usize < s0n.len() && s0n.byte_at(c.raw.start as usize) == 48 {
                return iv_int(b.module, c.ty, 0);
            }
            // `null` IS the abstract null pointer, whatever type the record coalesced to
            if c.raw.end as usize <= s0n.len() && s0n.slice(c.raw.start as usize, c.raw.end as usize) == "null" {
                return iv_ptr(b.module, c.ty, 0, 0);
            }
            let mut v: i64 = 0;
            if !c.int_value(s0n, &mut v) {
                return self.bail();
            }
            return iv_int(b.module, c.ty, v);
        }
        if c.kind == ir::CK_BOOL {
            return IVal { kind: IV_BOOL, tm: b.module, ty: c.ty, i: c.val, f: 0.0 };
        }
        if c.kind == ir::CK_UNIT {
            return IVal { kind: IV_UNIT, tm: b.module, ty: c.ty, i: 0, f: 0.0 };
        }
        if c.kind == ir::CK_ITEM {
            if c.targ_len() != 0 {
                return self.assoc_value(b, &c);
            }
            return self.item_value(c.item.module, c.item.node);
        }
        if c.kind == ir::CK_FLOAT {
            let sp = c.raw;
            let s0 = self.src_of(b.module);
            if sp.end <= sp.start || sp.end as usize > s0.len() {
                return self.bail();
            }
            // An f32 literal rounds once from its text, as the emitted `f`-suffixed C literal does.
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut tb);
            return switch float_literal_value(s0, sp, tb == BuiltinType::BT_F32) {
                Some(v) => iv_float(b.module, c.ty, v),
                None => self.bail(),
            };
        }
        if c.kind == ir::CK_FBITS {
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut tb);
            // `bits_lane`: an f32 NaN keeps its bits.
            return Interp::bits_lane(c.val as u64, tb, b.module, c.ty, self.pw());
        }
        if c.kind == ir::CK_BYTES {
            let mut bytes = Vector::<u8>::new();
            for k in 0..c.val & 0xFFFFFFFF {
                bytes.push(b.bytes[((c.val >> 32) + k) as usize]);
            }
            return self.str_object(b.module, c.ty, &mut bytes);
        }
        if c.kind == ir::CK_STR {
            let sp = c.raw;
            // `f` carries the literal form: token type | seg << 8 (the lowering encodes it)
            let v = IVal {
                kind: IV_STR,
                tm: b.module,
                ty: c.ty,
                i: sp.start as i64 << 32 | sp.end as i64,
                f: c.val as f64,
            };
            // A literal's pointer (`"text".ptr()`): the address of its bytes.
            let pa = self.p().module_ast_const(b.module);
            if c.ty != TYPE_NONE && pa.type_at(c.ty).kind == TypeKind::TYPE_POINTER {
                return self.str_materialize(b.module, v);
            }
            return v;
        }
        return self.bail();
    }

    fn rvalue(self: &mut Self, b: &ir::CoreBody, env: u32, rid: ir::RvalueId) IVal {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE {
            return self.operand(b, env, rv.a);
        }
        if rv.kind == ir::RV_BINARY {
            let l = self.operand(b, env, rv.a);
            let r = self.operand(b, env, rv.b);
            if self.failed {
                return none();
            }
            if l.kind == IV_OBJ && rv.c != TokenType::EqualEqual as u8 && rv.c != TokenType::BangEqual as u8 {
                return self.vec_rvalue(b, &rv, l, r, none());
            }
            // A comparison of a type parameter's values that are floats: their `Eq` and `Ord`, the total
            // order of the encodings.
            if l.kind == IV_FLOAT && r.kind == IV_FLOAT && ir::generic_cmp(&rv) {
                let mut tb = BuiltinType::BT_F64;
                let _ = self.bt_of(l.tm, l.ty, &mut tb);
                if tb == BuiltinType::BT_F32 || tb == BuiltinType::BT_F64 {
                    let (kl, kr) = (total_key(l.f, tb), total_key(r.f, tb));
                    let res = switch rv.c as TokenType {
                        EqualEqual => kl == kr,
                        BangEqual => kl != kr,
                        LessThan => kl < kr,
                        LessThanEqual => kl <= kr,
                        GreaterThan => kl > kr,
                        _ => kl >= kr,
                    };
                    return iv_bool(b.module, rv.target, res);
                }
            }
            return self.binary(l, r, rv.c, b.module, rv.target);
        }
        if rv.kind == ir::RV_UNARY {
            let v = self.operand(b, env, rv.a);
            if self.failed {
                return none();
            }
            if v.kind == IV_OBJ && (rv.b == TokenType::Minus as u32 || rv.b == TokenType::Tilde as u32) {
                return self.vec_rvalue(b, &rv, v, none(), none());
            }
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if v.kind == IV_INT && self.rty(b.module, rv.target, &mut rm, &mut rt) {
                // A mask's `!`: its N lane bits flipped, the bits above them kept 0.
                let ty = *self.p().module_ast_const(rm).type_at(rt);
                if ty.kind == TypeKind::TYPE_MASK {
                    let n = self.arr_count(rm, &ty, 0, NODE_NONE, 0, null, null) as u64;
                    return iv_int(b.module, rv.target, (~(v.i as u64) & ~0u64 >> 64 - n) as i64);
                }
            }
            return self.unary(v, rv.b as u8, b.module, rv.target);
        }
        if rv.kind == ir::RV_SIMD {
            let mut x: [IVal; 4] = [none(); 4];
            for k in 0..rv.b {
                x[k as usize] = self.operand(b, env, b.oper_arg((rv.a + k) as usize));
            }
            if self.failed {
                return none();
            }
            if rv.c >= ir::SIMD_APPROX_MIN && rv.c <= ir::SIMD_APPROX_SWIZZLE {
                self.it_trap(
                    IT_TRAP_UNSUPPORTED,
                    "std::simd::approx operations are not allowed in compile-time evaluation",
                );
                return self.bail();
            }
            if rv.c >= ir::SIMD_SWIZZLE {
                return self.vec_lanes(b, &rv, &x);
            }
            return self.vec_rvalue(b, &rv, x[0], x[1], x[2]);
        }
        if rv.kind == ir::RV_CAST {
            let v = self.operand(b, env, rv.a);
            if self.failed {
                return none();
            }
            if v.kind == IV_OBJ && rv.b == ir::CAST_NUMERIC {
                return self.vec_rvalue(b, &rv, v, none(), none());
            }
            if rv.b == ir::CAST_SIMD_ARRAY {
                // A vector is its array of lanes: a copy of the object, retyped.
                let cv = self.obj_clone(v, 0);
                if cv.kind != IV_OBJ {
                    return self.bail();
                }
                // The type grounded in the frame (`Simd<u64, 2>::to_array` gives a `[u64; 2]`, not the
                // template's `[T; N]`): a constant spells its C type from it.
                let tt = self.vty(b, rv.target);
                self.vec_tag(cv.i as u32, b.module, tt);
                return IVal { kind: cv.kind, tm: b.module, ty: tt, i: cv.i, f: 0.0 };
            }
            if rv.b == ir::CAST_MASK_BITS {
                // The mask's storage integer either way: `u64`, or the lane bits truncated to it.
                let mut rm: ModuleId = 0;
                let mut rt = TYPE_NONE;
                if v.kind != IV_INT || !self.rty(b.module, rv.target, &mut rm, &mut rt) {
                    return self.bail();
                }
                let ty = *self.p().module_ast_const(rm).type_at(rt);
                let n = pick(ty.kind == TypeKind::TYPE_MASK, self.arr_count(rm, &ty, 0, NODE_NONE, 0, null, null), 64);
                let mut bits = v.i as u64;
                if n <= 32 {
                    bits = bits & u64::MAX >> pick(n <= 8, 56u64, pick(n <= 16, 48u64, 32u64));
                }
                return iv_int(b.module, rv.target, bits as i64);
            }
            if rv.b == ir::CAST_UNCHECKED {
                // Undefined at run time for NaN or a truncation outside the target: an error here.
                let mut tb = BuiltinType::BT_I64;
                if v.kind != IV_FLOAT || !self.bt_of(b.module, rv.target, &mut tb) {
                    return self.bail();
                }
                let t = math::trunc(v.f);
                let half = (1u64 << (bt_bits(tb, self.pw()) - 1) as u64) as f64;
                let fits = if bt_unsigned(tb) {
                    t >= 0.0 && t < 2.0 * half
                } else {
                    t >= 0.0 - half && t < half
                };
                if !fits {
                    return self.trap_none(
                        IT_TRAP_UB_OVERFLOW,
                        "`to_int_unchecked` of NaN or of a value outside the integer type",
                    );
                }
                return self.cast(v, b.module, rv.target);
            }
            if rv.b != ir::CAST_NUMERIC {
                return self.bail(); // coerce-from conversions never fold here
            }
            if v.kind == IV_FN {
                // The address the linker gives it.
                self.it_trap_text(IT_TRAP_UNSUPPORTED, format("a function's address has no compile-time value"));
                return none();
            }
            return self.cast(v, b.module, rv.target);
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
            let pl = b.place(rv.a);
            let it = b.local(pl.base).item;
            if pl.proj_len == 0 && b.local(pl.base).storage == ir::LS_STATIC_REF && self.p().module_ast_const(it.module).at_const(
                it.node,
            ).kind == NodeKind::NODE_CONST {
                // a constant's or static's address is its cell, a `static mut`'s too
                let cell = self.item_cell(it);
                if cell == 0 {
                    return none();
                }
                return iv_ptr(b.module, rv.target, cell, 0);
            }
            let mut obj: u32 = 0;
            let mut slot: u32 = 0;
            if !self.resolve_place(b, env, rv.a, &mut obj, &mut slot) {
                return none();
            }
            return iv_ptr(b.module, rv.target, obj, slot);
        }
        if rv.kind == ir::RV_AGGREGATE {
            return self.aggregate(b, env, &rv);
        }
        if rv.kind == ir::RV_REPEAT {
            let mut ev = self.operand(b, env, rv.a);
            if self.failed {
                return none();
            }
            if ev.kind == IV_INT || ev.kind == IV_FLOAT {
                let mut em: ModuleId = b.module;
                let mut et = rv.target;
                if self.rty(b.module, rv.target, &mut em, &mut et) {
                    let ey = *self.p().module_ast_const(em).type_at(et);
                    let mut aem: ModuleId = 0;
                    let mut aet = TYPE_NONE;
                    if ey.kind == TypeKind::TYPE_ARRAY && self.rty(em, ey.as_data.arr.elem, &mut aem, &mut aet) {
                        let ay = *self.p().module_ast_const(aem).type_at(aet);
                        if ay.kind == TypeKind::TYPE_BUILTIN {
                            let ab = ay.builtin();
                            let is_fp = ab == BuiltinType::BT_F32 || ab == BuiltinType::BT_F64;
                            if ev.kind == IV_FLOAT && is_fp || ev.kind == IV_INT && !is_fp && ab != BuiltinType::BT_BOOL && ab != BuiltinType::BT_VOID {
                                ev.tm = aem;
                                ev.ty = aet;
                            }
                        }
                    }
                }
            }
            let cv = self.operand(b, env, rv.b);
            if self.failed {
                return none();
            }
            if cv.kind != IV_INT || cv.i < 0 {
                return self.bail();
            }
            let n = cv.i as u64;
            let id = self.obj_new(n);
            if id == 0 {
                return none();
            }
            if !self.obj_fill(id, 0, n, ev, 0) {
                return none();
            }
            return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: id, f: 0.0 };
        }
        if rv.kind == ir::RV_CLOSURE {
            let id = self.obj_new(rv.b);
            if id == 0 {
                return none();
            }
            self.obj_mut(id).clos = 1;
            self.obj_mut(id).dm = rv.item.module;
            self.obj_mut(id).dn = rv.item.node;
            for i in 0..rv.b {
                let opid = b.oper_arg((rv.a + i) as usize);
                if opid == ir::IR_NONE {
                    return self.bail();
                }
                let v = self.operand(b, env, opid);
                if self.failed {
                    return none();
                }
                let cv = self.obj_clone(v, 0);
                if v.kind != IV_NONE && cv.kind == IV_NONE {
                    return none();
                }
                self.obj_mut(id).slots.set(i as usize, cv);
            }
            return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: id, f: 0.0 };
        }
        if rv.kind == ir::RV_LEN {
            let mut v = self.read_place(b, env, rv.a);
            let mut peel = 0;
            while v.kind == IV_PTR && peel < 3 {
                let mut lv = none();
                if !self.loadp(v, &mut lv) {
                    return none();
                }
                v = lv;
                peel += 1;
            }
            if v.kind == IV_STR {
                v = self.str_materialize(v.tm, v);
                if self.failed || v.kind != IV_OBJ {
                    self.failed = true;
                    return none();
                }
            }
            if v.kind == IV_OBJ {
                let op = self.obj_ptr(v.i as u32);
                if op == null {
                    return self.bail();
                }
                // a length-carrying view struct answers its logical `len` field, not its slot count
                if unsafe (*op).dn != NODE_NONE {
                    let dv = self.decl_view(unsafe (*op).dm, unsafe (*op).dn);
                    let pi = dv.fp;
                    let li = dv.fl;
                    if pi >= 0 && li >= 0 {
                        let lv2 = unsafe (*op).slots[li as usize];
                        if lv2.kind != IV_INT {
                            return self.bail();
                        }
                        return iv_int(b.module, rv.target, lv2.i);
                    }
                }
                let mut n = (unsafe (*op).slots.len()) as i64;
                if unsafe (*op).is_enum != 0 {
                    n -= 1;
                }
                return iv_int(b.module, rv.target, n);
            }
            return self.bail();
        }
        if rv.kind == ir::RV_SLICE {
            // base[lo..hi]: a view over the container's storage. The container is an array
            // object or an existing view (str/slice struct with ptr+len).
            let mut cv2 = self.read_place(b, env, rv.a);
            if cv2.kind == IV_STR {
                cv2 = self.str_materialize(cv2.tm, cv2);
                if self.failed || cv2.kind != IV_OBJ {
                    self.failed = true;
                    return none();
                }
            }
            if cv2.kind != IV_OBJ {
                return self.bail();
            }
            let cid = cv2.i as u32;
            if !self.obj_valid(cid) {
                return self.bail();
            }
            // storage + total length: a view struct redirects to its ptr block
            let mut sobj = cid;
            let mut soff: u32 = 0;
            let mut total = self.obj_ref(cid).slots.len() as i64;
            let cp2_dm = self.obj_ref(cid).dm;
            let cp2_dn = self.obj_ref(cid).dn;
            if cp2_dn != NODE_NONE {
                let dv = self.decl_view(cp2_dm, cp2_dn);
                let pi2 = dv.fp;
                let li2 = dv.fl;
                if pi2 >= 0 && li2 >= 0 {
                    let pv2 = self.obj_ref(cid).slots[pi2 as usize];
                    let lv3 = self.obj_ref(cid).slots[li2 as usize];
                    if pv2.kind != IV_PTR || lv3.kind != IV_INT {
                        return self.bail();
                    }
                    sobj = pv_obj(pv2);
                    soff = pv_off(pv2);
                    total = lv3.i;
                }
            }
            let mut lo: i64 = 0;
            if rv.b != ir::IR_NONE {
                let lov = self.operand(b, env, rv.b);
                if lov.kind != IV_INT {
                    return self.bail();
                }
                lo = lov.i;
            }
            let mut hi = total;
            if rv.item.node != NODE_NONE {
                let hv2 = self.operand(b, env, rv.item.node);
                if hv2.kind != IV_INT {
                    return self.bail();
                }
                hi = hv2.i;
            }
            if (rv.c & 1) != 0 {
                hi += 1; // inclusive end
            }
            if lo < 0 || hi < lo || hi > total {
                return self.trap_none(IT_TRAP_UB_OOB, "out-of-bounds access");
            }
            let sv = self.slice_view(b.module, rv.target, sobj, soff + lo as u32, hi - lo);
            if sv.kind != IV_OBJ {
                return self.bail();
            }
            return sv;
        }
        if rv.kind == ir::RV_DISCRIMINANT {
            let mut v = self.read_place(b, env, rv.a);
            // the discriminant reads through references implicitly (the emitter derefs by type)
            let mut peel = 0;
            while v.kind == IV_PTR && peel < 3 {
                let mut lv = none();
                if !self.loadp(v, &mut lv) {
                    return none();
                }
                v = lv;
                peel += 1;
            }
            if v.kind == IV_INT {
                return iv_int(b.module, rv.target, v.i);
            }
            if v.kind != IV_OBJ {
                return self.bail();
            }
            let op = self.obj_ptr(v.i as u32);
            if op == null || unsafe (*op).is_enum == 0 {
                return self.bail();
            }
            let tag = unsafe (*op).slots[0];
            return iv_int(b.module, rv.target, tag.i);
        }
        if rv.kind == ir::RV_INTRINSIC {
            if rv.c == ir::IN_SAFEPOINT {
                // a runtime preemption marker: nothing to evaluate
                return IVal { kind: IV_UNIT, tm: b.module, ty: rv.target, i: 0, f: 0.0 };
            }
            if rv.c == ir::IN_SAFEPOINT_C {
                // no task exists at compile time: the combined safepoint never cancels
                return iv_int(b.module, rv.target, 0);
            }
            if rv.c == ir::IN_CHUNK {
                // no tick budget at compile time: one chunk runs to the loop's end
                return self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
            }
            if rv.c == ir::IN_LIKELY || rv.c == ir::IN_UNLIKELY || rv.c == ir::IN_DECLASSIFY {
                return self.operand(b, env, b.oper_arg(rv.a as usize));
            }
            if rv.c == ir::IN_GROUP_FITS {
                let iv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let lv = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                let wv = self.operand(b, env, b.oper_arg((rv.a + 2) as usize));
                if iv.kind != IV_INT || lv.kind != IV_INT || wv.kind != IV_INT {
                    return self.bail();
                }
                return iv_bool(
                    b.module,
                    rv.target,
                    iv.i as u64 <= lv.i as u64 && wv.i as u64 <= lv.i as u64 - iv.i as u64,
                );
            }
            if rv.c == ir::IN_RETURN_ADDRESS {
                return self.trap_none(IT_TRAP_UNSUPPORTED, "a return address has no compile-time value");
            }
            if rv.c == ir::IN_VOLATILE_LOAD || rv.c == ir::IN_NT_LOAD {
                // At compile time a volatile or non-temporal access is an ordinary one.
                let pv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let mut v = none();
                if self.failed || !self.loadp(pv, &mut v) {
                    return self.bail();
                }
                return v;
            }
            if rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE {
                let pv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let v = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                if self.failed || !self.store_through(pv, v) {
                    return self.bail();
                }
                return iv_unit();
            }
            if rv.c == ir::IN_PREFETCH_READ || rv.c == ir::IN_PREFETCH_WRITE || rv.c == ir::IN_SFENCE {
                return iv_unit();
            }
            if rv.c == ir::IN_SIMD_LOAD_NT || rv.c == ir::IN_SIMD_STORE_NT {
                let p = self.operand(b, env, b.oper_arg(rv.a as usize));
                let load = rv.c == ir::IN_SIMD_LOAD_NT;
                let v0 = if load {
                    none()
                } else {
                    self.operand(b, env, b.oper_arg((rv.a + 1) as usize))
                };
                if self.failed {
                    return none();
                }
                let vty = if load {
                    rv.target
                } else {
                    b.operand(b.oper_arg((rv.a + 1) as usize)).ty
                };
                let mut n: u64 = 0;
                let mut em: ModuleId = 0;
                let mut et = TYPE_NONE;
                let mut bt = BuiltinType::BT_VOID;
                if !self.vshape(b.module, vty, &mut n, &mut em, &mut et, &mut bt) {
                    return self.bail();
                }
                let mut id: u32 = 0;
                if load {
                    id = self.obj_new(n);
                    if id == 0 {
                        return none();
                    }
                }
                for i in 0..n {
                    let mut obj: u32 = 0;
                    let mut slot: u32 = 0;
                    let mut cur = none();
                    if !self.ptr_elem(b, p, i as i64, et, &mut obj, &mut slot, &mut cur) {
                        return none();
                    }
                    if load {
                        let mut l = cur;
                        l.tm = em;
                        l.ty = et;
                        self.obj_mut(id).slots.set(i as usize, l);
                    } else {
                        let vl = self.vlane(v0, i, em, et);
                        self.obj_mut(obj).slots.set(slot as usize, vl);
                    }
                }
                if !load {
                    return iv_unit();
                }
                self.vec_tag(id, b.module, rv.target);
                return IVal { kind: IV_OBJ, tm: b.module, ty: rv.target, i: id, f: 0.0 };
            }
            if rv.c == ir::IN_SIMD_LOAD_INTERLEAVED || rv.c == ir::IN_SIMD_STORE_INTERLEAVED {
                let p = self.operand(b, env, b.oper_arg(rv.a as usize));
                let load = rv.c == ir::IN_SIMD_LOAD_INTERLEAVED;
                let v0 = if load {
                    none()
                } else {
                    self.operand(b, env, b.oper_arg((rv.a + 1) as usize))
                };
                if self.failed {
                    return none();
                }
                let aty = if load {
                    rv.target
                } else {
                    b.operand(b.oper_arg((rv.a + 1) as usize)).ty
                };
                let mut am: ModuleId = 0;
                let mut art = TYPE_NONE;
                if aty == TYPE_NONE || !self.rty(b.module, aty, &mut am, &mut art) {
                    return self.bail();
                }
                let ay = *self.p().module_ast_const(am).type_at(art);
                if ay.kind != TypeKind::TYPE_ARRAY {
                    return self.bail();
                }
                let k = self.arr_count(am, &ay, 0, NODE_NONE, 0, null, null) as u64;
                let vty = ay.as_data.arr.elem;
                let mut n: u64 = 0;
                let mut em: ModuleId = 0;
                let mut et = TYPE_NONE;
                let mut bt = BuiltinType::BT_VOID;
                if k < 2 || k > 4 || !self.vshape(am, vty, &mut n, &mut em, &mut et, &mut bt) {
                    return self.bail();
                }
                if load {
                    let arr_id = self.obj_new(k);
                    if arr_id == 0 {
                        return none();
                    }
                    let mut vids: [u32; 4] = [0; 4];
                    for ch in 0..k {
                        let vid = self.obj_new(n);
                        if vid == 0 {
                            return none();
                        }
                        self.vec_tag(vid, am, vty);
                        vids[ch as usize] = vid;
                    }
                    for i in 0..n {
                        for ch in 0..k {
                            let mut obj: u32 = 0;
                            let mut slot: u32 = 0;
                            let mut cur = none();
                            if !self.ptr_elem(b, p, (i * k + ch) as i64, et, &mut obj, &mut slot, &mut cur) {
                                return none();
                            }
                            let mut l = cur;
                            l.tm = em;
                            l.ty = et;
                            self.obj_mut(vids[ch as usize]).slots.set(i as usize, l);
                        }
                    }
                    for ch in 0..k {
                        self.obj_mut(arr_id).slots.set(
                            ch as usize,
                            IVal { kind: IV_OBJ, tm: am, ty: vty, i: vids[ch as usize], f: 0.0 },
                        );
                    }
                    return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: arr_id, f: 0.0 };
                } else {
                    if v0.kind != IV_OBJ || v0.i == 0 || self.obj_mut(v0.i as u32).slots.len() < k as usize {
                        return self.bail();
                    }
                    let mut chv: [IVal; 4] = [none(); 4];
                    for ch in 0..k {
                        chv[ch as usize] = self.obj_mut(v0.i as u32).slots[ch as usize];
                    }
                    for i in 0..n {
                        for ch in 0..k {
                            let mut obj: u32 = 0;
                            let mut slot: u32 = 0;
                            let mut cur = none();
                            if !self.ptr_elem(b, p, (i * k + ch) as i64, et, &mut obj, &mut slot, &mut cur) {
                                return none();
                            }
                            let vl = self.vlane(chv[ch as usize], i, em, et);
                            self.obj_mut(obj).slots.set(slot as usize, vl);
                        }
                    }
                    return iv_unit();
                }
            }
            if rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN {
                // PROVEN keeps the identical check here: CTFE catches a false proof as a trap
                let iv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let lv = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                if iv.kind != IV_INT || lv.kind != IV_INT {
                    return self.bail();
                }
                if iv.i as u64 >= lv.i as u64 && rv.item.node == ir::CHECK_LANES {
                    self.it_trap_text(
                        IT_TRAP_UB_OOB,
                        format("index out of bounds: the index is {} but the length is {}", iv.i as u64, lv.i as u64),
                    );
                    return none();
                }
                if iv.i as u64 >= lv.i as u64 {
                    return self.trap_none(IT_TRAP_UB_OOB, "index out of bounds");
                }
                return iv_int(b.module, rv.target, iv.i);
            }
            if rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN {
                let iv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let lv = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                let wv = self.operand(b, env, b.oper_arg((rv.a + 2) as usize));
                if iv.kind != IV_INT || lv.kind != IV_INT || wv.kind != IV_INT {
                    return self.bail();
                }
                if iv.i as u64 > lv.i as u64 || wv.i as u64 > lv.i as u64 - iv.i as u64 {
                    if rv.item.node == ir::CHECK_VEC {
                        self.it_trap_text(
                            IT_TRAP_UB_OOB,
                            format(
                                "index out of bounds: {} lanes from {} but the length is {}",
                                wv.i as u64,
                                iv.i as u64,
                                lv.i as u64,
                            ),
                        );
                        return none();
                    }
                    return self.trap_none(IT_TRAP_UB_OOB, "index out of bounds");
                }
                return iv_int(b.module, rv.target, iv.i);
            }
            if rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS_PROVEN {
                let sv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let ev = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                let nv = self.operand(b, env, b.oper_arg((rv.a + 2) as usize));
                if sv.kind != IV_INT || ev.kind != IV_INT || nv.kind != IV_INT {
                    return self.bail();
                }
                if sv.i as u64 > ev.i as u64 || ev.i as u64 > nv.i as u64 {
                    return self.trap_none(IT_TRAP_UB_OOB, "range out of bounds");
                }
                return iv_int(b.module, rv.target, ev.i);
            }
            if rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF || rv.c == ir::IN_DANGLING {
                let mut lm: ModuleId = 0;
                let mut lt = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut lm, &mut lt) {
                    return self.bail();
                }
                let l = self.lsvc.layout(lm, lt);
                if !l.ok {
                    return self.bail();
                }
                let v = pick(rv.c != ir::IN_SIZEOF, l.align, l.size);
                if rv.c == ir::IN_DANGLING {
                    // `dangling::<T>()` is `alignof(T) as *mut T`: the storage-free sentinel cast_pointer folds
                    return iv_ptr(b.module, rv.target, 0, v as u32);
                }
                return iv_int(b.module, rv.target, v as i64);
            }
            if rv.c == ir::IN_ZEROED {
                // the zeroed type IS the result type
                let mut zm: ModuleId = 0;
                let mut zt = TYPE_NONE;
                if !self.rty(b.module, rv.target, &mut zm, &mut zt) {
                    return self.bail();
                }
                let z = self.zero_of(zm, zt, 0);
                if z.kind == IV_NONE {
                    return self.bail();
                }
                let mut out = z;
                out.tm = b.module;
                out.ty = rv.target;
                return out;
            }
            if rv.c == ir::IN_TYPE_NAME {
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) {
                    return self.bail();
                }
                let mut nm = String::new();
                rnd::render_qualified_name(self.p(), self.p().module_ast_const(tm2), tt2, &mut nm);
                let mut bytes = Vector::<u8>::with_capacity(nm.len() + 1);
                for k in 0..nm.len() {
                    bytes.push(nm.as_str().byte_at(k));
                }
                // a name is static data: evaluation-wide storage
                let l0 = self.lvl;
                self.lvl = 0;
                let v = self.str_object(b.module, rv.target, &mut bytes);
                self.lvl = l0;
                return v;
            }
            if rv.c == ir::IN_TYPE_ID {
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) {
                    return self.bail();
                }
                let h = rnd::canon_type_id(self.p(), tm2, tt2);
                return iv_int(0, Ast::builtin(BuiltinType::BT_U64), h as i64);
            }
            if rv.c == ir::IN_SIMD_NATIVE_LANES {
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                let mut bt = BuiltinType::BT_VOID;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) || !self.bt_of(tm2, tt2, &mut bt) {
                    return self.bail();
                }
                let mut fs = self.p().features;
                if b.owner.node != NODE_NONE && self.p().module_ast_const(b.owner.module).at_const(b.owner.node).kind == NodeKind::NODE_FUNCTION {
                    fs = cf::join(fs, self.p().fn_set(b.owner.module, b.owner.node));
                }
                if self.cur_fn.node != NODE_NONE && self.p().module_ast_const(self.cur_fn.module).at_const(
                    self.cur_fn.node,
                ).kind == NodeKind::NODE_FUNCTION {
                    fs = cf::join(fs, self.p().fn_set(self.cur_fn.module, self.cur_fn.node));
                }
                fs = cf::close(fs);
                let pb = lay::target_for(self.p().arch).ptr as u32;
                let n = cf::native_lanes(fs, self.p().simd_width, cf::simd_elem_bytes(bt, pb));
                return iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), n);
            }
            if rv.c == ir::IN_CUSTOM_ATTR || rv.c == ir::IN_CUSTOM_ATTRS || rv.c == ir::IN_ANNOTATED || rv.c == ir::IN_ANNOTATED_FNS {
                if rv.c == ir::IN_ANNOTATED || rv.c == ir::IN_ANNOTATED_FNS {
                    // Whole-package discovery waits until every module has finished typechecking.
                    if self.cur_item != loader::ITEM_NONE {
                        return self.bail();
                    }
                    let nm2 = self.p().modules.len();
                    for mi2 in 0..nm2 {
                        if !self.p().modules[mi2].has_ast {
                            continue;
                        }
                        let da2 = self.p().module_ast_const(mi2 as ModuleId);
                        for ci2 in 0..da2.custom_attrs.len() {
                            let ca2 = *da2.custom_attrs.at(ci2);
                            if da2.container_of(ca2.owner) == NODE_NONE && da2.type_of(ca2.expr) == TYPE_NONE {
                                return self.bail();
                            }
                        }
                    }
                }
                let mut am2: ModuleId = 0;
                let mut at2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut am2, &mut at2) {
                    return self.bail();
                }
                if rv.target == TYPE_NONE {
                    return self.bail();
                }
                let mode: u8 = if rv.c == ir::IN_CUSTOM_ATTR {
                    0
                } else if rv.c == ir::IN_CUSTOM_ATTRS {
                    1
                } else if rv.c == ir::IN_ANNOTATED {
                    2
                } else {
                    3
                };
                let l0 = self.lvl;
                self.lvl = 0;
                let v = self.custom_attr_val(b.module, rv.target, rv.item, am2, at2, mode);
                self.lvl = l0;
                if v.kind != IV_OBJ {
                    return self.bail();
                }
                return v;
            }
            if rv.c == ir::IN_TYPE_INFO {
                // rv.b = T; the result type names the TypeInfo decl
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) {
                    return self.bail();
                }
                if rv.target == TYPE_NONE {
                    return self.bail();
                }
                let yt = *self.p().module_ast_const(b.module).type_at(rv.target);
                if yt.kind != TypeKind::TYPE_STRUCT {
                    return self.bail();
                }
                // a descriptor is static data: evaluation-wide storage
                let l0 = self.lvl;
                self.lvl = 0;
                let v = self.type_info_decl(b.module, yt.module, yt.as_data.decl, rv.target, tm2, tt2);
                self.lvl = l0;
                if v.kind != IV_OBJ {
                    return self.bail();
                }
                return v;
            }
            return self.bail();
        }
        return self.bail();
    }

    fn aggregate(self: &mut Self, b: &ir::CoreBody, env: u32, rv: &ir::Rvalue) IVal {
        let mut is_enum = false;
        let mut tagv: i64 = -1;
        if rv.c == ir::AGG_VARIANT {
            if !self.variant_value(rv.item, &mut tagv) {
                return self.bail();
            }
            let mut vpos0: i32 = 0;
            let en0 = self.variant_enum(rv.item.module, rv.item.node, &mut vpos0);
            if !self.p().module_ast_const(rv.item.module).enum_has_payload(en0) {
                // a bare enum's variant IS its integer value (a C enum constant)
                return iv_int(b.module, rv.target, tagv);
            }
            is_enum = true;
        }
        // decl identity (and the user-free screen) ride the object for structs and enums
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        let mut nargs: u8 = 0;
        let mut am: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut at: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        if rv.c == ir::AGG_STRUCT || rv.c == ir::AGG_TUPLE || rv.c == ir::AGG_VARIANT {
            let mut am0: ModuleId = b.module;
            let mut at0 = rv.target;
            if rv.target != TYPE_NONE && !self.rty(b.module, rv.target, &mut am0, &mut at0) {
                am0 = b.module;
                at0 = rv.target;
            }
            let a = self.p().module_ast_const(am0);
            if at0 != TYPE_NONE {
                let y = *a.type_at(at0);
                if y.kind == TypeKind::TYPE_STRUCT {
                    dm = y.module;
                    dn = y.as_data.decl;
                } else if y.kind == TypeKind::TYPE_INSTANCE {
                    let it2 = *a.instance(y.as_data.inst);
                    dm = it2.module;
                    dn = it2.decl;
                    nargs = it2.n;
                    for gi in 0..nargs {
                        // instance args resolve through the window: a generic frame's literal
                        // spells its instance with the frame's own parameters
                        let mut gm2: ModuleId = 0;
                        let mut gt2 = TYPE_NONE;
                        if self.rty_arg(am0, it2.args[gi as usize], &mut gm2, &mut gt2) {
                            am[gi as usize] = gm2;
                            at[gi as usize] = gt2;
                        } else {
                            am[gi as usize] = am0;
                            at[gi as usize] = it2.args[gi as usize];
                        }
                    }
                }
            }
            if rv.c == ir::AGG_VARIANT {
                // the owning enum decl; its instance args when the target names that enum
                let mut vpos: i32 = 0;
                let en = self.variant_enum(rv.item.module, rv.item.node, &mut vpos);
                if dm != rv.item.module || dn != en {
                    nargs = 0;
                }
                dm = rv.item.module;
                dn = en;
            } else if dn == NODE_NONE && rv.item.node != NODE_NONE {
                dm = rv.item.module;
                dn = rv.item.node;
            }
        }
        if dn != NODE_NONE && (rv.c != ir::AGG_VARIANT || rv.b != 0) && self.user_free(dm, dn) {
            return self.bail(); // a user-free value never folds; a payload-less variant owns nothing
        }
        let mut nslots = rv.b;
        if is_enum {
            nslots += 1;
        }
        let id = self.obj_decl(nslots, dm, dn);
        if id == 0 {
            return none();
        }
        self.obj_mut(id).nargs = nargs;
        for gi in 0..nargs {
            self.obj_mut(id).am[gi as usize] = am[gi as usize];
            self.obj_mut(id).at[gi as usize] = at[gi as usize];
        }
        let is_union2 = dn != NODE_NONE && self.is_union_decl(dm, dn);
        let mut si: usize = 0;
        if is_enum {
            self.obj_mut(id).is_enum = 1;
            self.obj_mut(id).slots.set(0, iv_int(0, TYPE_NONE, tagv));
            si = 1;
        }
        let base2 = si;
        let mut aem: ModuleId = 0;
        let mut aet = TYPE_NONE;
        if rv.c == ir::AGG_ARRAY {
            let mut em: ModuleId = b.module;
            let mut et = rv.target;
            if self.rty(b.module, rv.target, &mut em, &mut et) {
                let ey = *self.p().module_ast_const(em).type_at(et);
                if ey.kind == TypeKind::TYPE_ARRAY {
                    let _ = self.rty(em, ey.as_data.arr.elem, &mut aem, &mut aet);
                }
            }
        }
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                // an omitted member zero-fills (C initializer semantics); a union's inactive
                // members stay empty, an unresolvable field type stays empty (reads bail)
                let mut z = none();
                if !is_union2 && dn != NODE_NONE && !is_enum {
                    z = self.zero_field(dm, dn, nargs, &am[0], &at[0], i);
                } else if rv.c == ir::AGG_ARRAY && aet != TYPE_NONE {
                    // a designated array literal's hole zero-fills the same way
                    z = self.zero_of(aem, aet, 0);
                }
                self.failed = false;
                if z.kind != IV_NONE {
                    self.obj_mut(id).slots.set(si, z);
                }
                si += 1;
                continue;
            }
            let v = self.operand(b, env, opid);
            if self.failed {
                return none();
            }
            let mut cv = self.obj_clone(v, 0);
            if v.kind != IV_NONE && cv.kind == IV_NONE {
                return none();
            }
            if aet != TYPE_NONE && (cv.kind == IV_INT || cv.kind == IV_FLOAT) {
                let ay = *self.p().module_ast_const(aem).type_at(aet);
                if ay.kind == TypeKind::TYPE_BUILTIN {
                    let ab = ay.builtin();
                    let is_fp = ab == BuiltinType::BT_F32 || ab == BuiltinType::BT_F64;
                    if cv.kind == IV_FLOAT && is_fp || cv.kind == IV_INT && !is_fp && ab != BuiltinType::BT_BOOL && ab != BuiltinType::BT_VOID {
                        cv.tm = aem;
                        cv.ty = aet;
                    }
                }
            }
            // a short designated array literal grows to the FIELD's extent (C zero-fills there)
            if cv.kind == IV_OBJ && !is_union2 && dn != NODE_NONE && !is_enum {
                let mut fm3: ModuleId = 0;
                let mut ft3 = TYPE_NONE;
                if self.agg_field_type(dm, dn, nargs, &am[0], &at[0], i, &mut fm3, &mut ft3) {
                    cv = self.maybe_slice_wrap(fm3, ft3, cv);
                }
                self.failed = false;
            }
            self.obj_mut(id).slots.set(si, cv);
            if is_union2 {
                self.obj_mut(id).uactive = (si - base2) as i32;
            }
            si += 1;
        }
        return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: id, f: 0.0 };
    }

    // The type a value built in the active frame carries: `t` (pool `b.module`) grounded when it names
    // the frame's parameters (`[T; 2]`, `[T::Output; 2]`), so a captured static spells a concrete type.
    fn vty(self: &Self, b: &ir::CoreBody, t: TypeId) TypeId {
        let mut g = t;
        if t != TYPE_NONE && !self.p().module_ast_const(b.module).type_concrete(t) && !self.ground_i(
            b.module,
            t,
            b.module,
            &mut g,
            0,
        ) {
            return t;
        }
        return g;
    }

    // The zero value of field `ord` of decl (dm, dn) under instance args: resolves the field
    // type through the args, a symbolic `[T; N]` length included.
    fn zero_field(
        self: &mut Self,
        dm: ModuleId,
        dn: NodeId,
        nargs: u8,
        am: *const ModuleId,
        at: *const TypeId,
        ord: u32,
    ) IVal {
        let mut fm: ModuleId = 0;
        let mut ft = TYPE_NONE;
        if !self.agg_field_type(dm, dn, nargs, am, at, ord, &mut fm, &mut ft) {
            return none();
        }
        let da = self.p().module_ast_const(fm);
        if da.type_valid(ft) {
            let y = *da.type_at(ft);
            if y.arr_sym() || y.kind == TypeKind::TYPE_ARRAY && da.type_at(y.as_data.arr.elem).kind == TypeKind::TYPE_GENERIC {
                // a symbolic length or a generic element folds through the decl's own parameter bindings
                let a0 = self.p().module_ast_const(dm);
                let nlen = self.arr_count(fm, &y, dm, dn, nargs, am, at);
                if nlen <= 0 {
                    return none();
                }
                let lv = iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), nlen);
                let mut em2: ModuleId = fm;
                let mut et2 = y.as_data.arr.elem;
                // the element resolves through the DECL's own parameter list (the frame window
                // binds the extend's params, not the struct's)
                let ey = *da.type_at(et2);
                if ey.kind == TypeKind::TYPE_GENERIC {
                    let gi2 = gen_index(a0, dn, nargs, ey.as_data.decl);
                    if gi2 >= 0 {
                        em2 = unsafe am[gi2 as usize];
                        et2 = unsafe at[gi2 as usize];
                    }
                } else {
                    let _ = self.rty(fm, et2, &mut em2, &mut et2);
                }
                let id = self.obj_new(lv.i as u64);
                if id == 0 {
                    return none();
                }
                let ez = self.zero_of(em2, et2, 0);
                if ez.kind == IV_NONE {
                    return none();
                }
                let _ = self.obj_fill(id, 0, lv.i as u64, ez, 0);
                return IVal { kind: IV_OBJ, tm: fm, ty: ft, i: id, f: 0.0 };
            }
        }
        return self.zero_of(fm, ft, 0);
    }

    // The declared type of field ordinal `ord` of (dm, dn), resolved through the instance args.
    fn agg_field_type(
        self: &Self,
        dm: ModuleId,
        dn: NodeId,
        nargs: u8,
        am: *const ModuleId,
        at: *const TypeId,
        ord: u32,
        fm: &mut ModuleId,
        ft: &mut TypeId,
    ) bool {
        let da = self.p().module_ast_const(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        let ftn = field_type_node(da, dn, ord);
        if ftn == NODE_NONE {
            return false;
        }
        let t0 = self.tof(dm, da, ftn);
        if t0 == TYPE_NONE {
            return false;
        }
        let y = *da.type_at(t0);
        if y.kind == TypeKind::TYPE_GENERIC && nargs != 0 {
            let gi = gen_index(da, dn, nargs, y.as_data.decl);
            if gi < 0 {
                return false;
            }
            *fm = unsafe am[gi as usize];
            *ft = unsafe at[gi as usize];
            return true;
        }
        *fm = dm;
        *ft = t0;
        return true;
    }

    // The integer value of enum variant `vd`: explicit discriminants set the counter, the rest
    // follow C rules (previous + 1).
    fn variant_value(self: &mut Self, vd: DefId, out: &mut i64) bool {
        if vd.node == NODE_NONE {
            return false;
        }
        let mut pos: i32 = 0;
        let nid = self.variant_enum(vd.module, vd.node, &mut pos);
        if nid == NODE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(vd.module);
        let ms = a.ext(nid).aggregate.members;
        // the C tag is the running discriminant; the ones after `vd` stay unevaluated,
        // so a discriminant may name an earlier variant of its own enum
        let mut cur: i64 = 0 - 1;
        for k in 0..ms.len {
            let mid = a.list(ms)[k as usize];
            if !self.discr(vd.module, mid, cur, &mut cur) {
                return false;
            }
            if mid == vd.node {
                *out = cur;
                return true;
            }
        }
        return false;
    }

    // The declaration ordinal of the variant of enum `dn` of module `m` whose discriminant is
    // `tag`; -1 when none has it.
    fn variant_ordinal(self: &mut Self, m: ModuleId, dn: NodeId, tag: i64) i64 {
        let a = self.p().module_ast_const(m);
        let ms = a.ext(dn).aggregate.members;
        let mut cur: i64 = 0 - 1;
        for k in 0..ms.len {
            if !self.discr(m, a.list(ms)[k as usize], cur, &mut cur) {
                return -1;
            }
            if cur == tag {
                return k;
            }
        }
        return -1;
    }

    /// The discriminant of enum variant `vid` of module `m` after one of value `prev`: its
    /// explicit value, folded, else `prev + 1`. False when the explicit value does not fold to an
    /// integer (the trap, if any, stays set).
    pub(package) fn discr(self: &mut Self, m: ModuleId, vid: NodeId, prev: i64, out: &mut i64) bool {
        let vv = self.p().module_ast_const(m).at_const(vid).as_data.variant.value;
        if vv == NODE_NONE {
            *out = prev + 1;
            return true;
        }
        let v = self.eval(m, vv);
        *out = v.i;
        return v.kind == IV_INT;
    }

    // ---- vector lanes (the scalar rules per lane) ---------------------------------------------------

    // Vector or mask type `(m, t)` resolved: its lane count, and for a vector its lane type `(em, et)`
    // and lane builtin. False for any other type.
    fn vshape(
        self: &Self,
        m: ModuleId,
        t: TypeId,
        n: &mut u64,
        em: &mut ModuleId,
        et: &mut TypeId,
        bt: &mut BuiltinType,
    ) bool {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if t == TYPE_NONE || !self.rty(m, t, &mut rm, &mut rt) {
            return false;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if !y.is_vec() {
            return false;
        }
        *n = self.arr_count(rm, &y, 0, NODE_NONE, 0, null, null) as u64;
        if y.kind == TypeKind::TYPE_SIMD && !(self.rty(rm, y.as_data.arr.elem, em, et) && self.bt_of(*em, *et, bt)) {
            return false;
        }
        return *n != 0;
    }

    // The type of operand `k` of vector rvalue `rv` in body `b`.
    const fn vop_ty(b: &ir::CoreBody, rv: &ir::Rvalue, k: u32) TypeId {
        let op = if rv.kind == ir::RV_SIMD {
            b.oper_arg((rv.a + k) as usize)
        } else {
            pick(k == 0, rv.a, rv.b)
        };
        return b.operand(op).ty;
    }

    // Lane `i` of vector value `v`, typed `(em, et)`; none when `v` holds no such lane.
    const fn vlane(self: &Self, v: IVal, i: u64, em: ModuleId, et: TypeId) IVal {
        let oid = v.i as u32;
        if v.kind != IV_OBJ || !self.obj_valid(oid) || i >= self.obj_ref(oid).slots.len() as u64 {
            return none();
        }
        let mut x = self.obj_ref(oid).slots[i as usize];
        x.tm = em;
        x.ty = et;
        return x;
    }

    // Trap at lane `i` of a vector operation: `lane <i>: <msg>` (`ir::lane_trap_msg`), the text of the
    // emitted C.
    fn lane_trap(self: &mut Self, kind: u8, i: u64, msg: str) IVal {
        self.it_trap_text(kind, format("lane {}: {}", i, msg));
        return none();
    }

    // The exact range check of an integer lane `v` of `vb` against integer type `rb`, as a value
    // cast between them keeps it: false when `rb` cannot hold the value.
    const fn lane_fits(self: &Self, v: i64, vb: BuiltinType, rb: BuiltinType) bool {
        let pw = self.pw();
        let u64r = bt_unsigned(rb) && bt_bits(rb, pw) == 64;
        if bt_unsigned(vb) && v < 0 {
            return u64r; // a u64 lane past i64::MAX
        }
        return pick(u64r, v >= 0 || bt_unsigned(vb), fits(rb, v, pw));
    }

    // Integer lane operator `op` (RV_BINARY token, or RV_UNARY `-`/`~` with `unary`) on lanes `a`, `c` of
    // `bt` at lane `i`: the scalar rule (operations.md), trapping as the emitted C does.
    fn lane_int(self: &mut Self, unary: bool, op: u8, a: i64, c: i64, bt: BuiltinType, i: u64) i64 {
        let pw = self.pw();
        let w = bt_bits(bt, pw) as i64;
        let sg = bt_signed(bt);
        let t = op as TokenType;
        let rk = pick(unary, ir::RV_UNARY, ir::RV_BINARY);
        if unary {
            if t == TokenType::Tilde {
                return wrap_to(bt, ~a, pw);
            }
            if sg && a == wrap_to(bt, (1u64 << (w - 1) as u64) as i64, pw) {
                let _ = self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(rk, op, false));
            }
            return wrap_to(bt, a.wrapping_neg(), pw);
        }
        if t == TokenType::Plus || t == TokenType::Minus || t == TokenType::Star {
            let mut o = false;
            let mut v: i64 = 0;
            if sg {
                let r = if t == TokenType::Plus {
                    add_ovf(a, c)
                } else if t == TokenType::Minus {
                    sub_ovf(a, c)
                } else {
                    mul_ovf(a, c)
                };
                o = r.ovf;
                v = r.v;
            } else {
                v = Interp::lane_uop(t, a, c, &mut o);
            }
            if o || !fits(bt, v, pw) {
                let _ = self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(rk, op, false));
            }
            return wrap_to(bt, v, pw);
        }
        if t == TokenType::Slash || t == TokenType::Percent {
            if c == 0 {
                let _ = self.lane_trap(IT_TRAP_UB_DIV_ZERO, i, ir::lane_trap_msg(rk, op, false));
                return 0;
            }
            if sg && c == -1 && a == wrap_to(bt, (1u64 << (w - 1) as u64) as i64, pw) {
                let _ = self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(rk, op, true));
                return 0;
            }
            if sg {
                return wrap_to(bt, pick(t == TokenType::Slash, a / c, a % c), pw);
            }
            return wrap_to(bt, pick(t == TokenType::Slash, a as u64 / c as u64, a as u64 % c as u64) as i64, pw);
        }
        if t == TokenType::LeftShift || t == TokenType::RightShift {
            if sg && c < 0 || c as u64 >= w as u64 {
                let _ = self.lane_trap(IT_TRAP_UB_SHIFT, i, ir::lane_trap_msg(rk, op, false));
                return 0;
            }
            if t == TokenType::LeftShift {
                return wrap_to(bt, (a as u64 << c as u64) as i64, pw);
            }
            return pick(sg, a >> c, (a as u64 >> c as u64) as i64);
        }
        return wrap_to(
            bt,
            if t == TokenType::Ampersand {
                a & c
            } else if t == TokenType::Pipe {
                a | c
            } else {
                a ^ c
            },
            pw,
        );
    }

    // Unsigned `a op c` (`+ - *`) on 64 bits, wrapped; `o` set when it wrapped.
    const fn lane_uop(op: TokenType, a: i64, c: i64, o: &mut bool) i64 {
        let ua = a as u64;
        let uc = c as u64;
        if op == TokenType::Plus {
            let (r, f) = ua.overflowing_add(uc);
            *o = f;
            return r as i64;
        }
        if op == TokenType::Minus {
            let (r, f) = ua.overflowing_sub(uc);
            *o = f;
            return r as i64;
        }
        let (r, f) = ua.overflowing_mul(uc);
        *o = f;
        return r as i64;
    }

    // `x` rounded to lanes of `bt` (an f32 lane rounds once from the exact f64 result).
    const fn fround(x: f64, bt: BuiltinType) f64 {
        return pick(bt == BuiltinType::BT_F32, x as f32, x);
    }

    // Whether float `x` has its sign bit set.
    const fn fsign(x: f64) bool {
        return f64_bits(x) >> 63 != 0;
    }

    // IEEE 754-2019 minimumNumber (`min`, else maximumNumber) of float lanes `a`, `c`, or with `nan`,
    // minimum (maximum): the C sequence `emit_vec_lanes` spells.
    const fn fminmax(a: f64, c: f64, min: bool, nan: bool) bool {
        // A NaN: `minimum`/`maximum` take it, `a` first; `min_num`/`max_num` take the other operand (two
        // NaNs: the caller quiets `a`).
        if a != a || c != c {
            return pick(nan, a != a, c != c);
        }
        if a != c {
            return a < c == min;
        }
        return Interp::fsign(a) == min;
    }

    // The bits of lane `x` of `bt` (an integer's two's complement, a float's encoding), zero-extended.
    // An f32 NaN lane made from bits keeps them in `i` (`bits_lane`): its f64 value cannot hold a
    // signaling NaN.
    const fn lane_bits(x: IVal, bt: BuiltinType, pw: i32) u64 {
        if bt == BuiltinType::BT_F32 {
            if x.f != x.f && x.i >> 32 == 1 {
                return x.i as u64 & 0xFFFFFFFF;
            }
            return f32_bits(x.f as f32);
        }
        if bt == BuiltinType::BT_F64 {
            return f64_bits(x.f);
        }
        let w = bt_bits(bt, pw);
        if w == 64 {
            return x.i as u64;
        }
        return x.i as u64 & (1u64 << w as u64) - 1;
    }

    // The lane of `bt` with bits `u`, typed `(m, t)`.
    const fn bits_lane(u: u64, bt: BuiltinType, m: ModuleId, t: TypeId, pw: i32) IVal {
        if bt == BuiltinType::BT_F32 {
            let mut v = iv_float(m, t, f32_from_bits(u as u32));
            if v.f != v.f {
                v.i = 1i64 << 32 | (u & 0xFFFFFFFF) as i64;
            }
            return v;
        }
        if bt == BuiltinType::BT_F64 {
            return iv_float(m, t, f64_from_bits(u));
        }
        return iv_int(m, t, wrap_to(bt, u as i64, pw));
    }

    // Float lane `a` of `bt` with its sign bit cleared (`op` 0, `abs`), flipped (1, `-`) or taken from
    // lane `s` (2, `copysign`), on the encoding: a NaN keeps its payload.
    const fn fsign_lane(op: u8, a: IVal, s: IVal, bt: BuiltinType, m: ModuleId, t: TypeId, pw: i32) IVal {
        let sb = pick(bt == BuiltinType::BT_F32, 1u64 << 31, 1u64 << 63);
        let x = Interp::lane_bits(a, bt, pw);
        let r = if op == 0 {
            x & ~sb
        } else if op == 1 {
            x ^ sb
        } else {
            x & ~sb | Interp::lane_bits(s, bt, pw) & sb
        };
        return Interp::bits_lane(r, bt, m, t, pw);
    }

    // Whether casting lane `a` of `bt` to the lane `d` of `rb` changed its value, or `a` is a NaN
    // (SIMD_CAST_CHANGED; the predicate `vec_changed_tpl` spells in C).
    fn lane_changed(self: &Self, a: IVal, bt: BuiltinType, d: IVal, rb: BuiltinType) bool {
        let ff = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        let tf = rb == BuiltinType::BT_F32 || rb == BuiltinType::BT_F64;
        if ff && tf {
            return a.f != a.f || d.f != a.f;
        }
        // The exact float range of the integer side: [lo, hi).
        let ib = pick(ff, rb, bt);
        let iw = bt_bits(ib, self.pw()) - pick(bt_signed(ib), 1i32, 0i32);
        let hi = math::ldexp(1.0, iw);
        let lo = pick(bt_signed(ib), 0.0 - hi, 0.0);
        if ff {
            return !(a.f >= lo && a.f < hi && math::trunc(a.f) == a.f);
        }
        if tf {
            return !(d.f >= lo && d.f < hi && pick(bt_unsigned(bt), (d.f as u64) as i64, d.f as i64) == a.i);
        }
        return !self.lane_fits(a.i, bt, rb);
    }

    // A vector rvalue over evaluated operands `x0`..`x2`: RV_SIMD, or a lane-wise RV_BINARY, RV_UNARY or
    // RV_CAST. A vector is its lanes object, a mask its lane bits. The first failing lane traps.
    fn vec_rvalue(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, x0: IVal, x1: IVal, x2: IVal) IVal {
        let pw = self.pw();
        let c = pick(rv.kind == ir::RV_SIMD, rv.c, 255u8);
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        // The result's shape, and operand 0's (a vector, or the result's for `iota`).
        let mut rn: u64 = 0;
        let mut rem: ModuleId = 0;
        let mut ret = TYPE_NONE;
        let mut rbt = BuiltinType::BT_VOID;
        let rvec = self.vshape(tm, rv.target, &mut rn, &mut rem, &mut ret, &mut rbt);
        let mut n: u64 = 0;
        let mut em: ModuleId = 0;
        let mut et = TYPE_NONE;
        let mut bt = BuiltinType::BT_VOID;
        // The vector operand: the stored one, the choice's first, else operand 0. Shapes come from the
        // body's operand types, which resolve under the active frames.
        let vk = pick(c == ir::SIMD_CHOOSE || c == ir::SIMD_STORE_RAW, 1u32, pick(c == ir::SIMD_STORE, 2u32, 0u32));
        let v0 = pick(vk == 1, x1, pick(vk == 2, x2, x0));
        let ok0 = c == ir::SIMD_IOTA || c == ir::SIMD_LOAD || c == ir::SIMD_LOAD_RAW || self.vshape(
            tm,
            Interp::vop_ty(b, rv, vk),
            &mut n,
            &mut em,
            &mut et,
            &mut bt,
        );
        if c == ir::SIMD_IOTA || c == ir::SIMD_LOAD || c == ir::SIMD_LOAD_RAW {
            n = rn;
            em = rem;
            et = ret;
            bt = rbt;
        }
        if !ok0 || !rvec && c != ir::SIMD_STORE && c != ir::SIMD_STORE_RAW {
            return self.bail();
        }
        if c == ir::SIMD_LOAD || c == ir::SIMD_STORE || c == ir::SIMD_LOAD_RAW || c == ir::SIMD_STORE_RAW {
            // The elements through the slice's pointer from the checked start, or through the pointer.
            let mut p = x0;
            let mut at: i64 = 0;
            if c == ir::SIMD_LOAD || c == ir::SIMD_STORE {
                let sid = x0.i as u32;
                if x0.kind != IV_OBJ || !self.obj_valid(sid) || x1.kind != IV_INT {
                    return self.bail();
                }
                let sdm = self.obj_ref(sid).dm;
                let sdn = self.obj_ref(sid).dn;
                let dv = self.decl_view(sdm, sdn);
                if dv.fp < 0 {
                    return self.bail();
                }
                p = self.obj_ref(sid).slots[dv.fp as usize];
                at = x1.i;
            }
            let mut id: u32 = 0;
            if c == ir::SIMD_LOAD || c == ir::SIMD_LOAD_RAW {
                id = self.obj_new(n);
                if id == 0 {
                    return none();
                }
            }
            for i in 0..n {
                let mut obj: u32 = 0;
                let mut slot: u32 = 0;
                let mut cur = none();
                if !self.ptr_elem(b, p, at + i as i64, et, &mut obj, &mut slot, &mut cur) {
                    return none();
                }
                if id == 0 {
                    let vl = self.vlane(v0, i, em, et);
                    self.obj_mut(obj).slots.set(slot as usize, vl);
                } else {
                    let mut l = cur;
                    l.tm = em;
                    l.ty = et;
                    self.obj_mut(id).slots.set(i as usize, l);
                }
            }
            if id == 0 {
                return iv_int(tm, tt, 0);
            }
            self.vec_tag(id, tm, rv.target);
            return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
        }
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        if fl && self.fm_refused() {
            return self.bail();
        }
        let mask = c != 255u8 && (ir::simd_op(c).rule == ir::SR_MASK || ir::simd_op(c).rule == ir::SR_CHANGED);
        let mut bits: u64 = 0;
        let mut id: u32 = 0;
        if !mask {
            id = self.obj_new(rn);
            if id == 0 {
                return none();
            }
        }
        if c == ir::SIMD_BITCAST {
            // The bytes in little-endian order (every target is little-endian), regrouped.
            let w = pick(bt == BuiltinType::BT_F32, 32u64, bt_bits(bt, pw) as u64);
            let rw = pick(rbt == BuiltinType::BT_F32, 32u64, bt_bits(rbt, pw) as u64);
            if n * w != rn * rw {
                return self.bail(); // sizes differ: `bitcast`'s static_assert reports it
            }
            let mut acc: u64 = 0;
            let mut have: u64 = 0;
            let mut j: u64 = 0;
            for i in 0..n {
                let ln = self.vlane(x0, i, em, et);
                if ln.kind == IV_NONE {
                    return self.bail();
                }
                if self.pa_on && fl && ln.f != ln.f {
                    return self.bail(); // a NaN's bits: `repun`
                }
                let lb = Interp::lane_bits(ln, bt, pw);
                for k in 0..w / 8 {
                    acc = acc | (lb >> k * 8 & 0xFF) << have;
                    have += 8;
                    if have == rw {
                        self.obj_mut(id).slots.set(j as usize, Interp::bits_lane(acc, rbt, rem, ret, pw));
                        j += 1;
                        acc = 0;
                        have = 0;
                    }
                }
            }
            self.vec_tag(id, tm, rv.target);
            return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
        }
        // The cast result's lane shape for the changed-lane mask.
        let mut on: u64 = 0;
        let mut om: ModuleId = 0;
        let mut ot = TYPE_NONE;
        let mut obt = BuiltinType::BT_VOID;
        if c == ir::SIMD_CAST_CHANGED && !self.vshape(tm, Interp::vop_ty(b, rv, 1), &mut on, &mut om, &mut ot, &mut obt) {
            return self.bail();
        }
        for i in 0..rn {
            // Lane `i` of operand 0 and of operand 1 (a scalar shift count is the same in every lane).
            let second = c == ir::SIMD_CONCAT && i >= n;
            let li = if c == ir::SIMD_HIGH_HALF {
                i + rn
            } else if second {
                i - n
            } else {
                i
            };
            let a = self.vlane(pick(second, x1, v0), li, em, et);
            let cv = pick(x1.kind == IV_OBJ, self.vlane(x1, i, em, et), x1);
            let need_cv = c != ir::SIMD_IOTA && c != ir::SIMD_CONCAT && c != ir::SIMD_LOW_HALF && c != ir::SIMD_HIGH_HALF && c != ir::SIMD_CAST_CHANGED && (c != 255u8 || rv.kind == ir::RV_BINARY);
            if c != ir::SIMD_IOTA && a.kind == IV_NONE || need_cv && x1.kind == IV_OBJ && cv.kind == IV_NONE {
                return self.bail();
            }
            if c == 255u8 && rv.kind == ir::RV_BINARY && cv.kind == IV_NONE {
                return self.bail();
            }
            let mut r = a;
            if c == 255u8 && rv.kind == ir::RV_CAST {
                r = self.cast(a, rem, ret);
            } else if c == 255u8 && fl {
                r = if rv.kind == ir::RV_UNARY {
                    Interp::fsign_lane(1, a, a, bt, rem, ret, pw)
                } else {
                    self.float_op(a.f, cv.f, rv.c, bt, rem, ret)
                };
            } else if c == 255u8 {
                r = iv_int(
                    rem,
                    ret,
                    self.lane_int(
                        rv.kind == ir::RV_UNARY,
                        pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c),
                        a.i,
                        cv.i,
                        bt,
                        i,
                    ),
                );
            } else if c == ir::SIMD_IOTA {
                r = pick(fl, iv_float(rem, ret, i as f64), iv_int(rem, ret, i as i64));
            } else if c >= ir::SIMD_CMP_EQ && c <= ir::SIMD_CMP_GE {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                r = self.binary(a, cv, CMP_TOKS[(c - ir::SIMD_CMP_EQ) as usize] as u8, tm, TYPE_NONE);
            } else if c == ir::SIMD_CHOOSE {
                let alt = self.vlane(x2, i, em, et);
                if x0.kind != IV_INT || alt.kind == IV_NONE {
                    return self.bail();
                }
                r = pick((x0.i as u64 >> i & 1) != 0, a, alt);
            } else if c == ir::SIMD_LOW_HALF || c == ir::SIMD_HIGH_HALF || c == ir::SIMD_CONCAT {
                // `a` is the lane already.
            } else if c == ir::SIMD_CAST_CHANGED {
                let ov = self.vlane(x1, i, om, ot);
                if ov.kind == IV_NONE {
                    return self.bail();
                }
                r = iv_bool(tm, TYPE_NONE, self.lane_changed(a, bt, ov, obt));
            } else if fl && c >= ir::SIMD_MIN && c <= ir::SIMD_MAX && a.f != a.f && cv.f != cv.f {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                // `min_num`, `max_num` of two NaNs: `a` with its quiet bit set (IEEE 754 minimumNumber).
                let q = pick(bt == BuiltinType::BT_F32, 1u64 << 22, 1u64 << 51);
                r = Interp::bits_lane(Interp::lane_bits(a, bt, pw) | q, bt, rem, ret, pw);
            } else if fl && (c == ir::SIMD_MINIMUM || c == ir::SIMD_MAXIMUM) {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                // IEEE 754-2019 minimum/maximum: propagate NaN and quiet signaling NaN.
                r = pick(Interp::fminmax(a.f, cv.f, c == ir::SIMD_MINIMUM, true), a, cv);
                if r.f != r.f {
                    let q = pick(bt == BuiltinType::BT_F32, 1u64 << 22, 1u64 << 51);
                    r = Interp::bits_lane(Interp::lane_bits(r, bt, pw) | q, bt, rem, ret, pw);
                }
            } else if fl && c >= ir::SIMD_MIN && c <= ir::SIMD_MAX {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                // The chosen operand itself, its NaN bits included, as the C picks it.
                r = pick(Interp::fminmax(a.f, cv.f, c == ir::SIMD_MIN, false), a, cv);
            } else if fl && (c == ir::SIMD_ABS || c == ir::SIMD_COPYSIGN) {
                if c == ir::SIMD_COPYSIGN && cv.kind == IV_NONE {
                    return self.bail();
                }
                if self.pa_on && c == ir::SIMD_COPYSIGN && cv.f != cv.f {
                    return self.bail(); // a NaN's sign: `repun`
                }
                r = Interp::fsign_lane(pick(c == ir::SIMD_ABS, 0u8, 2u8), a, cv, bt, rem, ret, pw);
            } else if fl {
                if self.pa_on && c == ir::SIMD_IS_SIGN_NEG && a.f != a.f {
                    return self.bail(); // a NaN's sign: `repun`
                }
                let mut bit = none();
                let x2l = self.vlane(x2, i, em, et);
                if x2.kind == IV_OBJ && x2l.kind == IV_NONE {
                    return self.bail();
                }
                let fv = self.lane_float(c, a.f, cv.f, x2l.f, bt, &mut bit);
                r = pick(mask, bit, iv_float(rem, ret, Interp::fround(fv, bt)));
            } else {
                r = self.lane_simd_int(c, a.i, cv.i, bt, rbt, i, rem, ret);
            }
            if self.failed {
                return none();
            }
            if mask {
                bits = bits | pick(r.i != 0, 1u64, 0u64) << i;
            } else {
                r.tm = rem;
                r.ty = ret;
                self.obj_mut(id).slots.set(i as usize, r);
            }
        }
        if mask {
            return iv_int(tm, tt, bits as i64);
        }
        self.vec_tag(id, tm, rv.target);
        return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
    }

    // RV_SIMD codes SIMD_SWIZZLE and up over evaluated operands `x`: rearrangement, reductions, and
    // the masked and gather memory forms (operand rules: `ir::SR_INDEX` and up). A memory form checks
    // every active lane before its first access and traps at the lowest failing one; an inactive lane
    // never touches its element.
    fn vec_lanes(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, x: &[IVal; 4]) IVal {
        let c = rv.c;
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        let op = ir::simd_op(c);
        let vk = if op.rule == ir::SR_MASKED || op.rule == ir::SR_MLOAD || op.rule == ir::SR_MSTORE {
            op.arity as u32 - 1
        } else if op.rule == ir::SR_DOT4 {
            1u32
        } else {
            0u32
        };
        let mut n: u64 = 0;
        let mut em: ModuleId = 0;
        let mut et = TYPE_NONE;
        let mut bt = BuiltinType::BT_VOID;
        if !self.vshape(tm, Interp::vop_ty(b, rv, vk), &mut n, &mut em, &mut et, &mut bt) {
            return self.bail();
        }
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        let mut rn: u64 = 0;
        let mut rem: ModuleId = 0;
        let mut ret = TYPE_NONE;
        let mut rbt = BuiltinType::BT_VOID;
        let rvec = self.vshape(tm, rv.target, &mut rn, &mut rem, &mut ret, &mut rbt);
        if op.rule == ir::SR_REDUCE || op.rule == ir::SR_DOT {
            return self.vec_reduce(b, rv, x, n, em, et, bt);
        }
        let mut bits: u64 = 0;
        let mut id: u32 = 0;
        let oob = c == ir::SIMD_SWIZZLE_OOB || c == ir::SIMD_SWIZZLE2_OOB;
        let swz2 = c == ir::SIMD_SWIZZLE2_ZERO || c == ir::SIMD_SWIZZLE2_OOB;
        if (op.rule == ir::SR_INDEX || op.rule == ir::SR_MASKED || op.rule == ir::SR_WIDEN_HALF || op.rule == ir::SR_DOT4 || c == ir::SIMD_SWIZZLE_ZERO || c == ir::SIMD_SWIZZLE2_ZERO || op.rule == ir::SR_MLOAD) && !rvec {
            return self.bail(); // a vector result that is not a valid vector
        }
        if rvec && !oob {
            id = self.obj_new(rn);
            if id == 0 {
                return none();
            }
        }
        if op.rule == ir::SR_INDEX && rv.item.node == ir::IR_NONE {
            return self.bail(); // a shared generic lowering's list, known per instance only
        }
        if op.rule == ir::SR_INDEX || op.rule == ir::SR_RT_INDEX {
            // Lane i from the index list or the index vector; past the lanes, zero (or a mask bit).
            let mut cnt = rn;
            let mut im: ModuleId = 0;
            let mut it = TYPE_NONE;
            let mut ib = BuiltinType::BT_VOID;
            let iop = pick(swz2, 2u32, 1u32);
            if op.rule == ir::SR_RT_INDEX && !self.vshape(
                tm,
                Interp::vop_ty(b, rv, iop),
                &mut cnt,
                &mut im,
                &mut it,
                &mut ib,
            ) {
                return self.bail();
            }
            let lim = pick(swz2, 2 * n, n);
            for i in 0..cnt {
                let k = if op.rule == ir::SR_INDEX {
                    ir::aux_lane(b, rv.item.node, i) as u64
                } else {
                    self.vlane(x[iop as usize], i, tm, TYPE_NONE).i as u64
                };
                if oob {
                    bits = bits | pick(k >= lim, 1u64, 0u64) << i;
                    continue;
                }
                let l = if k < n {
                    self.vlane(x[0], k, em, et)
                } else if c == ir::SIMD_SHUFFLE || c == ir::SIMD_SWIZZLE2_ZERO && k < 2 * n {
                    self.vlane(x[1], k - n, em, et)
                } else {
                    pick(fl, iv_float(em, et, 0.0), iv_int(em, et, 0))
                };
                self.obj_mut(id).slots.set(i as usize, l);
            }
            if oob {
                return iv_int(tm, tt, bits as i64);
            }
        } else if op.rule == ir::SR_MASKED {
            // compress: the active lanes of v from position 0; expand: active lane i takes the next
            // packed lane. The rest come from `fill`.
            let mut k: u64 = 0;
            for i in 0..n {
                let vl = self.vlane(x[2], i, em, et);
                self.obj_mut(id).slots.set(i as usize, vl);
            }
            for i in 0..n {
                if (x[0].i as u64 >> i & 1) != 0 {
                    let (to, from) = pick(c == ir::SIMD_COMPRESS, (k, i), (i, k));
                    let vl = self.vlane(x[1], from, em, et);
                    self.obj_mut(id).slots.set(to as usize, vl);
                    k += 1;
                }
            }
        } else if op.rule == ir::SR_WIDEN_HALF {
            let pw = self.pw();
            let off = pick(c == ir::SIMD_WIDEN_ADD_HI || c == ir::SIMD_WIDEN_MUL_HI, rn, 0u64);
            for i in 0..rn {
                let res = if c == ir::SIMD_WIDEN_ADD_LO || c == ir::SIMD_WIDEN_ADD_HI {
                    let a = self.vlane(x[0], off + i, em, et).i;
                    let bv = self.vlane(x[1], off + i, em, et).i;
                    wrap_to(rbt, a.wrapping_add(bv), pw)
                } else if c == ir::SIMD_WIDEN_MUL_LO || c == ir::SIMD_WIDEN_MUL_HI {
                    let a = self.vlane(x[0], off + i, em, et).i;
                    let bv = self.vlane(x[1], off + i, em, et).i;
                    wrap_to(rbt, a.wrapping_mul(bv), pw)
                } else if c == ir::SIMD_PAIRWISE_ADD_WIDEN {
                    let a0 = self.vlane(x[0], 2 * i, em, et).i;
                    let a1 = self.vlane(x[0], 2 * i + 1, em, et).i;
                    wrap_to(rbt, a0.wrapping_add(a1), pw)
                } else {
                    let a0 = self.vlane(x[0], 2 * i, em, et).i;
                    let b0 = self.vlane(x[1], 2 * i, em, et).i;
                    let a1 = self.vlane(x[0], 2 * i + 1, em, et).i;
                    let b1 = self.vlane(x[1], 2 * i + 1, em, et).i;
                    wrap_to(rbt, a0.wrapping_mul(b0).wrapping_add(a1.wrapping_mul(b1)), pw)
                };
                self.obj_mut(id).slots.set(i as usize, iv_int(rem, ret, res));
            }
        } else if op.rule == ir::SR_DOT4 {
            let pw = self.pw();
            let mut n2: u64 = 0;
            let mut em2: ModuleId = 0;
            let mut et2 = TYPE_NONE;
            let mut bt2 = BuiltinType::BT_VOID;
            if !self.vshape(tm, Interp::vop_ty(b, rv, 2), &mut n2, &mut em2, &mut et2, &mut bt2) {
                return self.bail();
            }
            for i in 0..rn {
                let mut acc = self.vlane(x[0], i, rem, ret).i;
                for k in 0..4u64 {
                    let av = self.vlane(x[1], 4 * i + k, em, et).i;
                    let bv = self.vlane(x[2], 4 * i + k, em2, et2).i;
                    acc = acc.wrapping_add(av.wrapping_mul(bv));
                }
                self.obj_mut(id).slots.set(i as usize, iv_int(rem, ret, wrap_to(rbt, acc, pw)));
            }
        } else {
            return self.vec_mem(b, rv, x, n, em, et, x[(op.arity - 2) as usize].i as u64, id);
        }
        self.vec_tag(id, tm, rv.target);
        return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
    }

    // The masked and gather memory forms of `vec_lanes`: `m` the mask (every lane for `load_or`),
    // `id` the result's lanes object for a load.
    fn vec_mem(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        x: &[IVal; 4],
        n: u64,
        em: ModuleId,
        et: TypeId,
        m: u64,
        id: u32,
    ) IVal {
        let c = rv.c;
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        let op = ir::simd_op(c);
        let store = op.rule == ir::SR_MSTORE;
        let v = x[(op.arity - 1) as usize];
        let ptrs = c == ir::SIMD_GATHER_PTR || c == ir::SIMD_SCATTER_PTR;
        // The unchecked gather keeps the index check here: an active index past the slice is the
        // caller's broken guarantee, and evaluation traps on it.
        let gat = c == ir::SIMD_GATHER || c == ir::SIMD_SCATTER || c == ir::SIMD_GATHER_UNCHECKED;
        // The base pointer and the length of a slice; a raw form has no length.
        let mut p = x[0];
        let mut len: u64 = 0;
        if c < ir::SIMD_GATHER_PTR {
            let sid = x[0].i as u32;
            if x[0].kind != IV_OBJ || !self.obj_valid(sid) {
                return self.bail();
            }
            let sdm = self.obj_ref(sid).dm;
            let sdn = self.obj_ref(sid).dn;
            let dv = self.decl_view(sdm, sdn);
            if dv.fp < 0 || dv.fl < 0 {
                return self.bail();
            }
            p = self.obj_ref(sid).slots[dv.fp as usize];
            len = self.obj_ref(sid).slots[dv.fl as usize].i as u64;
        }
        let start = x[1].i as u64;
        let mut act = m;
        if c == ir::SIMD_LOAD_OR {
            // The lanes inside the slice are the active ones; none traps.
            act = 0;
            for i in 0..n {
                if start <= len && i < len - start {
                    act = act | 1u64 << i;
                }
            }
        }
        let count = act.count_ones() as u64;
        if c == ir::SIMD_COMPRESS_STORE && (start > len || count > len - start) {
            self.it_trap_text(
                IT_TRAP_UB_OOB,
                format("index out of bounds: {} lanes from {} but the length is {}", count, start, len),
            );
            return none();
        }
        if c < ir::SIMD_GATHER_PTR && c != ir::SIMD_COMPRESS_STORE {
            for i in 0..n {
                let ix = pick(gat, self.vlane(x[1], i, tm, TYPE_NONE).i as u64, start);
                let bad = pick(gat, ix >= len, start > len || i >= len - start);
                if (act >> i & 1) != 0 && bad {
                    if gat {
                        self.it_trap_text(
                            IT_TRAP_UB_OOB,
                            format("lane {}: index out of bounds: the index is {} but the length is {}", i, ix, len),
                        );
                    } else {
                        self.it_trap_text(
                            IT_TRAP_UB_OOB,
                            format(
                                "lane {}: index out of bounds: the index is {} + {} but the length is {}",
                                i,
                                start,
                                i,
                                len,
                            ),
                        );
                    }
                    return none();
                }
            }
        }
        let mut k: u64 = 0;
        for i in 0..n {
            if (act >> i & 1) == 0 {
                if !store {
                    let vl = self.vlane(v, i, em, et);
                    self.obj_mut(id).slots.set(i as usize, vl);
                }
                continue;
            }
            // The element: lane i of the pointer array, the index vector's lane, the next compressed
            // position, or start + i.
            let mut base = p;
            let mut at: i64 = 0;
            if ptrs {
                base = self.vlane(x[0], i, tm, TYPE_NONE);
                at = 0;
            } else if gat {
                at = self.vlane(x[1], i, tm, TYPE_NONE).i;
            } else if c == ir::SIMD_COMPRESS_STORE {
                at = (start + k) as i64;
            } else if c >= ir::SIMD_GATHER_PTR {
                at = i as i64;
            } else {
                at = (start + i) as i64;
            }
            k += 1;
            let mut obj: u32 = 0;
            let mut slot: u32 = 0;
            let mut cur = none();
            if !self.ptr_elem(b, base, at, et, &mut obj, &mut slot, &mut cur) {
                return none();
            }
            if store {
                let vl = self.vlane(v, i, em, et);
                self.obj_mut(obj).slots.set(slot as usize, vl);
            } else {
                let mut l = cur;
                l.tm = em;
                l.ty = et;
                self.obj_mut(id).slots.set(i as usize, l);
            }
        }
        if c == ir::SIMD_COMPRESS_STORE {
            return iv_int(tm, tt, count as i64);
        }
        if store {
            return iv_int(tm, tt, 0);
        }
        self.vec_tag(id, tm, rv.target);
        return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
    }

    // The reductions and `dot` of `vec_lanes` over the `n` lanes of `bt` of `x[0]` (and `x[1]`): a
    // left-to-right fold, the halving tree, the lowest extreme lane, or the exact-result test.
    fn vec_reduce(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        x: &[IVal; 4],
        n: u64,
        em: ModuleId,
        et: TypeId,
        bt: BuiltinType,
    ) IVal {
        let c = rv.c;
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        if c == ir::SIMD_REDUCE_ADD_OVF || c == ir::SIMD_REDUCE_MUL_OVF {
            return iv_bool(tm, tt, !self.exact_fits(c == ir::SIMD_REDUCE_ADD_OVF, x[0], n, em, et, bt));
        }
        if c >= ir::SIMD_ARG_MIN && c <= ir::SIMD_ARG_MAX_NUM {
            // The lowest lane whose value beats every lane before it; a NaN lane never does, and -0.0
            // is below +0.0.
            let min = c == ir::SIMD_ARG_MIN || c == ir::SIMD_ARG_MIN_NUM;
            let mut best = n;
            for i in 0..n {
                let l = self.vlane(x[0], i, em, et);
                if fl && l.f != l.f {
                    continue;
                }
                if best == n {
                    best = i;
                    continue;
                }
                let o = self.vlane(x[0], best, em, et);
                let beats = if fl {
                    l.f != o.f && l.f < o.f == min || l.f == o.f && Interp::fsign(l.f) != Interp::fsign(o.f) && Interp::fsign(
                        l.f,
                    ) == min
                } else {
                    l.i != o.i && pick(bt_unsigned(bt), l.i as u64 < o.i as u64, l.i < o.i) == min
                };
                if beats {
                    best = i;
                }
            }
            return iv_int(tm, tt, best as i64);
        }
        let mut abt = bt;
        if c == ir::SIMD_DOT && !self.bt_of(tm, tt, &mut abt) {
            return self.bail();
        }
        // The lanes, as the accumulator's type for `dot` (each product rounded or wrapped there).
        let mut l = Vector::<IVal>::new();
        for i in 0..n {
            let mut a = self.vlane(x[0], i, em, et);
            if c == ir::SIMD_DOT {
                let p = self.cast(a, tm, tt);
                let q = self.cast(self.vlane(x[1], i, em, et), tm, tt);
                a = if fl {
                    self.float_op(p.f, q.f, TokenType::Star as u32, abt, tm, tt)
                } else {
                    self.lane_simd_int(ir::SIMD_WRAP_MUL, p.i, q.i, abt, abt, i, tm, tt)
                };
            }
            l.push(a);
        }
        let add = c == ir::SIMD_REDUCE_ADD || c == ir::SIMD_REDUCE_ADD_ORD || c == ir::SIMD_REDUCE_ADD_TREE || c == ir::SIMD_DOT;
        let mul = c == ir::SIMD_REDUCE_MUL || c == ir::SIMD_REDUCE_MUL_ORD || c == ir::SIMD_REDUCE_MUL_TREE;
        if c == ir::SIMD_REDUCE_ADD_TREE || c == ir::SIMD_REDUCE_MUL_TREE {
            // Halves: lane i of the lower half with lane i of the upper, until one lane.
            let mut h = n / 2;
            while h != 0 {
                for i in 0..h {
                    l.set(
                        i as usize,
                        self.float_op(
                            l[i as usize].f,
                            l[(i + h) as usize].f,
                            pick(add, TokenType::Plus, TokenType::Star) as u32,
                            abt,
                            tm,
                            tt,
                        ),
                    );
                }
                h = h / 2;
            }
            return l[0];
        }
        let mut acc = if fl && (add || mul) {
            iv_float(tm, tt, pick(add, -0.0, 1.0))
        } else if c == ir::SIMD_DOT {
            iv_int(tm, tt, 0)
        } else {
            l[0]
        };
        let from = pick(fl && (add || mul) || c == ir::SIMD_DOT, 0u64, 1u64);
        for i in from..n {
            let a = l[i as usize];
            if fl && (add || mul) {
                acc = self.float_op(acc.f, a.f, pick(add, TokenType::Plus, TokenType::Star) as u32, abt, tm, tt);
            } else if fl {
                // min_num, max_num, minimum, maximum: the lane rule, the kept operand itself.
                let lo = c == ir::SIMD_REDUCE_MIN_NUM || c == ir::SIMD_REDUCE_MINIMUM;
                acc = pick(Interp::fminmax(acc.f, a.f, lo, c >= ir::SIMD_REDUCE_MINIMUM), acc, a);
            } else if c == ir::SIMD_REDUCE_AND || c == ir::SIMD_REDUCE_OR || c == ir::SIMD_REDUCE_XOR {
                acc.i = if c == ir::SIMD_REDUCE_AND {
                    acc.i & a.i
                } else if c == ir::SIMD_REDUCE_OR {
                    acc.i | a.i
                } else {
                    acc.i ^ a.i
                };
            } else {
                let lc = if add {
                    ir::SIMD_WRAP_ADD
                } else if mul {
                    ir::SIMD_WRAP_MUL
                } else {
                    pick(c == ir::SIMD_REDUCE_MIN, ir::SIMD_MIN, ir::SIMD_MAX)
                };
                acc = self.lane_simd_int(lc, acc.i, a.i, abt, abt, i, tm, tt);
            }
        }
        acc.tm = tm;
        acc.ty = tt;
        return acc;
    }

    // Whether the exact sum (`add`) or product of the `n` integer lanes of `v` fits their type `bt`.
    // The sum runs in 128 bits (`hi`:`lo`); a product with no zero lane only grows in magnitude, so
    // one past 64 bits never fits.
    const fn exact_fits(self: &Self, add: bool, v: IVal, n: u64, em: ModuleId, et: TypeId, bt: BuiltinType) bool {
        let pw = self.pw();
        let w = bt_bits(bt, pw) as u64;
        let sg = bt_signed(bt);
        let mut lo: u64 = pick(add, 0u64, 1u64);
        let mut hi: i64 = 0;
        let mut neg = false;
        let mut over = false;
        for i in 0..n {
            let a = self.vlane(v, i, em, et).i;
            if add {
                let s = lo.wrapping_add(a as u64);
                hi = hi + pick(sg && a < 0, -1i64, 0i64) + pick(s < lo, 1i64, 0i64);
                lo = s;
                continue;
            }
            let mag = pick(sg && a < 0, (a as u64).wrapping_neg(), a as u64);
            if mag == 0 {
                return true;
            }
            neg = neg != (sg && a < 0);
            over = over || lo > 0xFFFFFFFFFFFFFFFFu64 / mag;
            lo = lo.wrapping_mul(mag);
        }
        if add {
            // The exact value hi * 2^64 + lo, in the type's range.
            return pick(sg, hi == lo as i64 >> 63 && fits(bt, lo as i64, pw), hi == 0 && (w == 64 || lo >> w == 0));
        }
        let mut lim = 1u64 << w - 1;
        if !sg {
            lim = lim - 1 + lim;
        }
        return !over && (!sg && lo <= lim || sg && (lo < lim || neg && lo == lim));
    }

    // RV_SIMD code `c` on float lanes `a`, `c2`, `c3` of `bt`: the value, or for a mask code the lane
    // bit in `bit.i`.
    fn lane_float(self: &Self, c: u8, a: f64, c2: f64, c3: f64, bt: BuiltinType, bit: &mut IVal) f64 {
        let f32l = bt == BuiltinType::BT_F32;
        let mut minn: f64 = 2.2250738585072014e-308;
        let mut maxf: f64 = F64_MAX;
        if f32l {
            minn = 1.1754943508222875e-38;
            maxf = 3.4028234663852886e38;
        }
        let ab = math::fabs(a);
        let set = switch c {
            ir::SIMD_IS_NAN => a != a,
            ir::SIMD_IS_INF => ab > maxf,
            ir::SIMD_IS_FINITE => ab <= maxf,
            ir::SIMD_IS_NORMAL => ab >= minn && ab <= maxf,
            ir::SIMD_IS_SUBNORMAL => ab != 0.0 && ab < minn,
            ir::SIMD_IS_SIGN_NEG => Interp::fsign(a),
            _ => false,
        };
        bit.i = pick(set, 1i64, 0i64);
        if c == ir::SIMD_FMA && f32l {
            // `fmaf`: the product of two f32 lanes is exact in f64, the sum's error exact (two-sum),
            // and the sum rounded to odd keeps the one f32 rounding.
            let p = a * c2;
            let s = p + c3;
            let bb = s - p;
            let e = p - (s - bb) + (c3 - bb);
            let sb = f64_bits(s);
            if e != 0.0 && it_isfinite(s) && (sb & 1) == 0 {
                return f64_from_bits(pick(e > 0.0 == s > 0.0, sb + 1, sb - 1));
            }
            return s;
        }
        return switch c {
            ir::SIMD_SQRT => math::sqrt(a),
            ir::SIMD_CEIL => math::ceil(a),
            ir::SIMD_FLOOR => math::floor(a),
            ir::SIMD_TRUNC => math::trunc(a),
            ir::SIMD_ROUND_EVEN => math::nearbyint(a),
            ir::SIMD_FMA => math::fma(a, c2, c3),
            _ => 0.0,
        };
    }

    // RV_SIMD code `c` on integer lanes `a`, `c2` of `bt` at lane `i` (result lanes `rb`, typed
    // `(m, t)`): a lane, or a mask code's bit in `i`. The predicates of `vec_simd_tpl`.
    fn lane_simd_int(
        self: &mut Self,
        c: u8,
        a: i64,
        c2: i64,
        bt: BuiltinType,
        rb: BuiltinType,
        i: u64,
        m: ModuleId,
        t: TypeId,
    ) IVal {
        let pw = self.pw();
        let w = bt_bits(bt, pw) as u64;
        let sg = bt_signed(bt);
        let min = pick(sg, wrap_to(bt, (1u64 << w - 1) as i64, pw), 0i64);
        let max = pick(sg, wrap_to(bt, ((1u64 << w - 1) - 1) as i64, pw), wrap_to(bt, -1, pw));
        let u = Interp::lane_bits(iv_int(m, t, a), bt, pw);
        let k = c2 as u64 & w - 1;
        let lt = pick(sg, a < c2, a as u64 < c2 as u64);
        if c >= ir::SIMD_WRAP_ADD && c <= ir::SIMD_WRAP_MUL || c >= ir::SIMD_OVF_ADD && c <= ir::SIMD_SAT_SUB {
            let op = if c == ir::SIMD_WRAP_ADD || c == ir::SIMD_OVF_ADD || c == ir::SIMD_SAT_ADD {
                TokenType::Plus
            } else if c == ir::SIMD_WRAP_SUB || c == ir::SIMD_OVF_SUB || c == ir::SIMD_SAT_SUB {
                TokenType::Minus
            } else {
                TokenType::Star
            };
            let mut o = false;
            let mut v: i64 = 0;
            if sg {
                let r = if op == TokenType::Plus {
                    add_ovf(a, c2)
                } else if op == TokenType::Minus {
                    sub_ovf(a, c2)
                } else {
                    mul_ovf(a, c2)
                };
                o = r.ovf || !fits(bt, r.v, pw);
                v = r.v;
            } else {
                v = Interp::lane_uop(op, a, c2, &mut o);
                o = o || !fits(bt, v, pw);
            }
            if c >= ir::SIMD_OVF_ADD && c <= ir::SIMD_OVF_MUL {
                return iv_bool(m, TYPE_NONE, o);
            }
            if c == ir::SIMD_SAT_ADD && o {
                return iv_int(m, t, pick(sg && c2 < 0, min, max));
            }
            if c == ir::SIMD_SAT_SUB && o {
                return iv_int(m, t, pick(sg && c2 < 0, max, min));
            }
            return iv_int(m, t, wrap_to(bt, v, pw));
        }
        let v = switch c {
            ir::SIMD_WRAP_NEG => wrap_to(bt, a.wrapping_neg(), pw),
            ir::SIMD_WRAP_SHL => wrap_to(bt, (a as u64 << k) as i64, pw),
            ir::SIMD_WRAP_SHR => pick(sg, a >> k as i64, (u >> k) as i64),
            ir::SIMD_MIN => pick(lt, a, c2),
            ir::SIMD_MAX => pick(lt, c2, a),
            ir::SIMD_WRAP_ABS => pick(a < 0, wrap_to(bt, a.wrapping_neg(), pw), a),
            ir::SIMD_ABS_DIFF => wrap_to(
                rb,
                pick(
                    pick(sg, a > c2, a as u64 > c2 as u64),
                    (a as u64).wrapping_sub(c2 as u64),
                    (c2 as u64).wrapping_sub(a as u64),
                ) as i64,
                pw,
            ),
            ir::SIMD_CLZ => (u.leading_zeros() as u64 - (64 - w)) as i64,
            ir::SIMD_CTZ => pick(u == 0, w, u.trailing_zeros() as u64) as i64,
            ir::SIMD_POPCNT => u.count_ones() as i64,
            ir::SIMD_ROTL => wrap_to(bt, (u << k | u >> (w - k & w - 1)) as i64, pw),
            ir::SIMD_ROTR => wrap_to(bt, (u >> k | u << (w - k & w - 1)) as i64, pw),
            ir::SIMD_NARROW_SAT => pick(a < 0 && sg && !bt_signed(rb), 0i64, a),
            _ => a,
        };
        if c == ir::SIMD_ABS && sg {
            if a == min {
                return self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(ir::RV_SIMD, c, false));
            }
            return iv_int(m, t, pick(a < 0, a.wrapping_neg(), a));
        }
        if c == ir::SIMD_BITREV || c == ir::SIMD_BSWAP {
            // Bit `j` (byte `j`) moves to `w - 1 - j`.
            let step = pick(c == ir::SIMD_BSWAP, 8u64, 1u64);
            let mut r: u64 = 0;
            let mut j: u64 = 0;
            while j < w {
                r = r | (u >> j & (1u64 << step) - 1) << w - step - j;
                j += step;
            }
            return iv_int(m, t, wrap_to(bt, r as i64, pw));
        }
        if c == ir::SIMD_NARROW_CHECKED {
            if !self.lane_fits(a, bt, rb) {
                return self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(ir::RV_SIMD, c, false));
            }
            return iv_int(m, t, wrap_to(rb, a, pw));
        }
        if c == ir::SIMD_NARROW_SAT {
            let rw = bt_bits(rb, pw) as u64;
            let rmax = pick(bt_signed(rb), (1u64 << rw - 1) - 1, (1u64 << rw) - 1) as i64;
            let rmin = pick(bt_signed(rb), 0 - (1u64 << rw - 1) as i64, 0i64);
            let big = pick(sg, v > rmax, v as u64 > rmax as u64);
            return iv_int(m, t, pick(big, rmax, pick(sg && v < rmin, rmin, v)));
        }
        return iv_int(m, t, v);
    }

    // ---- arithmetic (pinned semantics) ------------------------------------------------------------

    fn binary(self: &mut Self, l: IVal, r: IVal, tok2: u8, m: ModuleId, target: TypeId) IVal {
        if l.kind == IV_INT && r.kind == IV_INT {
            // unresolved operand/result types degrade exactly like the established evaluator:
            // BT_COUNT means 64-bit signed arithmetic with no narrowing check
            let mut ob = BuiltinType::BT_COUNT;
            let _ = self.bt_of(l.tm, l.ty, &mut ob);
            let mut rb = BuiltinType::BT_COUNT;
            let _ = self.bt_of(m, target, &mut rb);
            let mut cb = BuiltinType::BT_COUNT;
            let _ = self.bt_of(r.tm, r.ty, &mut cb);
            return self.int_op(l.i, r.i, tok2, ob, rb, cb, m, target);
        }
        if l.kind == IV_BOOL && r.kind == IV_BOOL {
            return self.bool_op(l.i != 0, r.i != 0, tok2, m, target);
        }
        if l.kind == IV_FLOAT && r.kind == IV_FLOAT {
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(l.tm, l.ty, &mut tb);
            return self.float_op(l.f, r.f, tok2, tb, m, target);
        }
        let teq0 = tok2 as TokenType;
        let eqop = teq0 == TokenType::EqualEqual || teq0 == TokenType::BangEqual;
        // pointer equality; a null literal is the int 0, and the abstract null is object id 0
        if l.kind == IV_PTR && r.kind == IV_PTR || eqop && (l.kind == IV_PTR && r.kind == IV_INT && r.i == 0 || l.kind == IV_INT && l.i == 0 && r.kind == IV_PTR) {
            if !eqop {
                return self.bail();
            }
            // Two by-reference arguments of a prove run are two objects; the program's may be one.
            if self.pa_on && l.kind == IV_PTR && r.kind == IV_PTR && pv_obj(l) != pv_obj(r) && self.pa_ref(pv_obj(l)) && self.pa_ref(
                pv_obj(r),
            ) {
                return self.bail();
            }
            return iv_bool(m, target, l.i == r.i == (teq0 == TokenType::EqualEqual));
        }
        if l.kind == IV_PTR && r.kind == IV_INT {
            // pointer arithmetic moves the slot offset
            let t = tok2 as TokenType;
            let mut d = r.i;
            if t == TokenType::Minus {
                d = 0 - d;
            } else if t != TokenType::Plus {
                return self.bail();
            }
            let no = pv_off(l) as i64 + d;
            if no < 0 || no > 0xFFFFFFFF {
                return self.bail();
            }
            return iv_ptr(m, target, pv_obj(l), no as u32);
        }
        // `str` equality is a native operator (the emitter compares bytes; so does the engine)
        if eqop && (l.kind == IV_STR || r.kind == IV_STR || l.kind == IV_OBJ && r.kind == IV_OBJ) {
            let mut lb = Vector::<u8>::new();
            let mut rb2 = Vector::<u8>::new();
            let okl = self.str_bytes(l, &mut lb);
            let okr = okl && self.str_bytes(r, &mut rb2);
            if okl && okr {
                let mut eq = lb.len() == rb2.len();
                if eq {
                    for i in 0..lb.len() {
                        if lb[i] != rb2[i] {
                            eq = false;
                            break;
                        }
                    }
                }
                if teq0 == TokenType::BangEqual {
                    eq = !eq;
                }
                return iv_bool(m, target, eq);
            }
        }
        return self.bail();
    }

    const fn float_op(self: &mut Self, a: f64, c: f64, tok2: u32, tb: BuiltinType, m: ModuleId, target: TypeId) IVal {
        if self.fm_refused() {
            return self.bail();
        }
        let t = (tok2 as u8) as TokenType;
        if t == TokenType::EqualEqual {
            return iv_bool(m, target, a == c);
        }
        if t == TokenType::BangEqual {
            return iv_bool(m, target, a != c);
        }
        if t == TokenType::LessThan {
            return iv_bool(m, target, a < c);
        }
        if t == TokenType::LessThanEqual {
            return iv_bool(m, target, a <= c);
        }
        if t == TokenType::GreaterThan {
            return iv_bool(m, target, a > c);
        }
        if t == TokenType::GreaterThanEqual {
            return iv_bool(m, target, a >= c);
        }
        let mut v: f64 = 0.0;
        if t == TokenType::Plus {
            v = a + c;
        } else if t == TokenType::Minus {
            v = a - c;
        } else if t == TokenType::Star {
            v = a * c;
        } else if t == TokenType::Slash {
            v = a / c;
        } else if t == TokenType::Percent {
            // the sign of the dividend, like C's fmod the emitted `%` calls
            v = math::fmod(a, c);
        } else {
            return self.bail();
        }
        if v != v {
            // The first NaN operand quieted, else the positive quiet NaN (`lir::eval::float_op`).
            v = if a != a {
                f64_from_bits(f64_bits(a) | 0x8000000000000)
            } else if c != c {
                f64_from_bits(f64_bits(c) | 0x8000000000000)
            } else {
                f64_from_bits(0x7FF8000000000000)
            };
        }
        if tb == BuiltinType::BT_F32 {
            v = v as f32;
        }
        return iv_float(m, target, v);
    }

    const fn bool_op(self: &mut Self, a: bool, c: bool, tok2: u32, m: ModuleId, target: TypeId) IVal {
        let t = (tok2 as u8) as TokenType;
        if t == TokenType::AmpersandAmpersand || t == TokenType::Ampersand {
            return iv_bool(m, target, a && c);
        }
        if t == TokenType::PipePipe || t == TokenType::Pipe {
            return iv_bool(m, target, a || c);
        }
        if t == TokenType::EqualEqual {
            return iv_bool(m, target, a == c);
        }
        if t == TokenType::BangEqual {
            return iv_bool(m, target, a != c);
        }
        return self.bail();
    }

    const fn int_op(
        self: &mut Self,
        a: i64,
        c: i64,
        tok2: u32,
        lb: BuiltinType,
        rb: BuiltinType,
        cb: BuiltinType,
        m: ModuleId,
        target: TypeId,
    ) IVal {
        let t = (tok2 as u8) as TokenType;
        // A shift and a comparison compute at the left operand's type; every other operator at the result's,
        // which the checker widened a narrower operand to (`u8 + u64`), as the emitted C does.
        let ob = if t != TokenType::LeftShift && t != TokenType::RightShift && (bt_signed(rb) || bt_unsigned(rb)) {
            rb
        } else {
            lb
        };
        let uns = ob != BuiltinType::BT_COUNT && bt_unsigned(ob);
        let mut bits = 64;
        if ob != BuiltinType::BT_COUNT {
            bits = bt_bits(ob, self.pw());
        }
        if t == TokenType::EqualEqual || t == TokenType::BangEqual || t == TokenType::LessThan || t == TokenType::LessThanEqual || t == TokenType::GreaterThan || t == TokenType::GreaterThanEqual {
            // Each operand's value at its own type (`lb`, `cb`; the other's when one is unknown): an
            // unsigned value past `i64::MAX` holds negative bits, and the checker widens an operand without
            // retyping it (`u32 < i64`).
            let xa = cval_exact(a, pick(lb != BuiltinType::BT_COUNT, lb, cb));
            let xc = cval_exact(c, pick(cb != BuiltinType::BT_COUNT, cb, lb));
            let eq = xa == xc;
            let lt = xa < xc;
            let res = switch t {
                TokenType::EqualEqual => eq,
                TokenType::BangEqual => !eq,
                TokenType::LessThan => lt,
                TokenType::LessThanEqual => lt || eq,
                TokenType::GreaterThan => !lt && !eq,
                _ => !lt,
            };
            return iv_bool(m, target, res);
        }
        if t == TokenType::Ampersand || t == TokenType::Pipe || t == TokenType::Caret {
            let v = switch t {
                TokenType::Ampersand => a & c,
                TokenType::Pipe => a | c,
                _ => a ^ c,
            };
            if uns {
                return iv_int(m, target, wrap_to(ob, v, self.pw()));
            }
            return self.int_op_finish(v, rb, m, target);
        }
        if t == TokenType::LeftShift || t == TokenType::RightShift {
            if c < 0 || c >= bits as i64 {
                return self.trap_none(IT_TRAP_UB_SHIFT, "shift out of range");
            }
            if uns {
                let u = if t == TokenType::LeftShift {
                    a as u64 << c as u64
                } else {
                    let mask = if bits == 64 {
                        0xFFFFFFFFFFFFFFFFu64
                    } else {
                        (1u64 << bits as u64) - 1u64
                    };
                    (a as u64 & mask) >> c as u64
                };
                return iv_int(m, target, wrap_to(ob, u as i64, self.pw()));
            }
            let v = if t == TokenType::LeftShift {
                let sv = (a as u64 << c as u64) as i64;
                if ob == BuiltinType::BT_COUNT {
                    sv
                } else {
                    wrap_to(ob, sv, self.pw())
                }
            } else {
                a >> c
            };
            return self.int_op_finish(v, rb, m, target);
        }
        if uns {
            let ul = a as u64;
            let ur = c as u64;
            let mut u: u64 = 0;
            if t == TokenType::Plus || t == TokenType::Minus || t == TokenType::Star {
                let mut o = false;
                if t == TokenType::Plus {
                    u = ul.wrapping_add(ur);
                    o = u < ul;
                } else if t == TokenType::Minus {
                    u = ul.wrapping_sub(ur);
                    o = ur > ul;
                } else {
                    let (p, po) = ul.overflowing_mul(ur);
                    u = p;
                    o = po;
                }
                if o || !fits(ob, u as i64, self.pw()) {
                    if bt_unbounded(ob) {
                        return self.bail();
                    }
                    return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
                }
            } else if t == TokenType::Slash || t == TokenType::Percent {
                if ur == 0 {
                    return self.trap_none(IT_TRAP_UB_DIV_ZERO, "division by zero");
                }
                u = pick(t == TokenType::Slash, ul / ur, ul % ur);
            } else {
                return self.bail();
            }
            return iv_int(m, target, wrap_to(ob, u as i64, self.pw()));
        }
        let type_min = pick(bits == 64, I64_MIN, (1u64 << (bits - 1) as u64).wrapping_neg() as i64);
        let mut v: i64 = 0;
        if t == TokenType::Plus || t == TokenType::Minus || t == TokenType::Star {
            let o = if t == TokenType::Plus {
                add_ovf(a, c)
            } else if t == TokenType::Minus {
                sub_ovf(a, c)
            } else {
                mul_ovf(a, c)
            };
            if o.ovf {
                if bt_unbounded(ob) {
                    return self.bail();
                }
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            v = o.v;
        } else if t == TokenType::Slash || t == TokenType::Percent {
            if c == 0 {
                return self.trap_none(IT_TRAP_UB_DIV_ZERO, "division by zero");
            }
            if c == -1 && a == type_min {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            v = pick(t == TokenType::Slash, a / c, a % c);
        } else {
            return self.bail();
        }
        return self.int_op_finish(v, rb, m, target);
    }

    const fn int_op_finish(self: &mut Self, v: i64, rb: BuiltinType, m: ModuleId, target: TypeId) IVal {
        if rb == BuiltinType::BT_NAT && v < 0 {
            return self.trap_none(IT_TRAP_UB_OVERFLOW, "a nat below 0");
        }
        if rb != BuiltinType::BT_COUNT && !fits(rb, v, self.pw()) {
            if bt_signed(rb) {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            return self.bail();
        }
        return iv_int(m, target, v);
    }

    const fn unary(self: &mut Self, v: IVal, tok2: u8, m: ModuleId, target: TypeId) IVal {
        let t = tok2 as TokenType;
        if v.kind == IV_BOOL && t == TokenType::Bang {
            return iv_bool(m, target, v.i == 0);
        }
        if v.kind == IV_FLOAT && t == TokenType::Minus {
            if self.fm_refused() {
                return self.bail();
            }
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(v.tm, v.ty, &mut tb);
            let mut r = -v.f;
            if tb == BuiltinType::BT_F32 {
                r = r as f32;
            }
            return iv_float(m, target, r);
        }
        if v.kind != IV_INT {
            return self.bail();
        }
        let mut tb = BuiltinType::BT_COUNT;
        let _ = self.bt_of(m, target, &mut tb);
        if t == TokenType::Minus {
            // signed negation of MIN overflows (the checker rejects unsigned negation)
            if v.i == I64_MIN || tb != BuiltinType::BT_COUNT && !fits(tb, -v.i, self.pw()) {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            return iv_int(m, target, -v.i);
        }
        if t == TokenType::Tilde {
            if tb == BuiltinType::BT_COUNT {
                let _ = self.bt_of(v.tm, v.ty, &mut tb);
            }
            if tb == BuiltinType::BT_COUNT {
                return self.bail();
            }
            return iv_int(m, target, wrap_to(tb, ~v.i, self.pw()));
        }
        return self.bail();
    }

    // Pointer-targeted casts keep the abstract pointer; a fresh untyped heap block adopts the
    // element type the cast names.
    fn cast_pointer(self: &mut Self, v: IVal, m: ModuleId, target: TypeId) IVal {
        if v.kind == IV_INT && v.i == 0 {
            return iv_ptr(m, target, 0, 0);
        }
        if v.kind == IV_INT && v.i > 0 && v.i <= 0xFFFFFFFF {
            // a positive address literal folds as a storage-free sentinel (object id 0, the
            // value in the offset): `alignof(T) as *mut T` dangling pointers compare non-null
            // and round-trip nowhere -- a dereference traps like null
            return iv_ptr(m, target, 0, v.i as u32);
        }
        if v.kind != IV_PTR {
            return self.bail();
        }
        let mut out = v;
        out.tm = m;
        out.ty = target;
        if target == TYPE_NONE {
            return out;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(m, target, &mut rm, &mut rt) {
            return self.bail();
        }
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
            return self.bail();
        }
        let mut em: ModuleId = 0;
        let mut et = TYPE_NONE;
        if !self.rty(rm, y.as_data.elem, &mut em, &mut et) {
            return self.bail();
        }
        let ey = *self.p().module_ast_const(em).type_at(et);
        if ey.kind == TypeKind::TYPE_BUILTIN && ey.builtin() == BuiltinType::BT_VOID {
            return out;
        }
        let bid = pv_obj(v);
        if !self.obj_valid(bid) {
            return out;
        }
        // A pointer to an array or a vector cast to a pointer to its element type addresses the
        // first element: the array object, not the slot that holds it. Any other view of an
        // aggregate (a byte pointer across nested arrays or a vector's lanes, a struct's first
        // field) the slot model cannot follow: no compile-time value, never a provable fault.
        let mut sm: ModuleId = 0;
        let mut st = TYPE_NONE;
        if v.ty != TYPE_NONE && self.rty(v.tm, v.ty, &mut sm, &mut st) {
            let sy = *self.p().module_ast_const(sm).type_at(st);
            let mut am: ModuleId = 0;
            let mut at = TYPE_NONE;
            if (sy.kind == TypeKind::TYPE_POINTER || sy.kind == TypeKind::TYPE_REFERENCE) && self.rty(
                sm,
                sy.as_data.elem,
                &mut am,
                &mut at,
            ) {
                if self.teq(am, at, em, et) {
                    return out;
                }
                let ay = *self.p().module_ast_const(am).type_at(at);
                let seq = ay.kind == TypeKind::TYPE_ARRAY || ay.kind == TypeKind::TYPE_SIMD;
                if seq && self.teq(am, ay.as_data.arr.elem, em, et) {
                    let off = pv_off(v) as usize;
                    if off >= self.obj_ref(bid).slots.len() {
                        return self.bail();
                    }
                    let av = self.obj_ref(bid).slots[off];
                    if av.kind != IV_OBJ {
                        return self.bail();
                    }
                    return iv_ptr(m, target, av.i as u32, 0);
                }
                let agg = seq || ay.kind == TypeKind::TYPE_STRUCT || ay.kind == TypeKind::TYPE_INSTANCE;
                if agg && !self.teq(am, at, em, et) {
                    return self.bail();
                }
            }
        }
        if self.obj_ref(bid).heap == 0 && !self.scalar_view(v, self.obj_ref(bid), em, et) {
            return self.bail();
        }
        if self.obj_ref(bid).heap != 0 && self.obj_ref(bid).et == TYPE_NONE && pv_off(v) == 0 {
            let l = self.lsvc.layout(em, et);
            if !l.ok || l.size == 0 {
                return self.bail();
            }
            let bytes = self.obj_ref(bid).bytes;
            if bytes % l.size != 0 {
                return self.bail();
            }
            if !self.obj_resize(bid, bytes / l.size) {
                return none();
            }
            let b2 = self.obj_mut(bid);
            b2.em = em;
            b2.et = et;
            b2.esz = l.size;
            return out;
        }
        let bet = self.obj_ref(bid).et;
        let bem = self.obj_ref(bid).em;
        if bet != TYPE_NONE && !self.teq(bem, bet, em, et) && !(self.is_ubyte(bem, bet) && self.is_ubyte(em, et)) {
            return self.bail();
        }
        return out;
    }

    // Whether the slot pointer `v` addresses in non-heap block `blk` can be read as type (em, et): a
    // slot holds one value of its own type, so a view as another scalar type (a `u64`'s bytes
    // through `*const u8`) has no compile-time value, and stepping such a pointer would walk into
    // the next slot. The slot's type is its value's, or for an unwritten slot the pointee type of
    // `v`; an aggregate or an unknown type decides nothing here.
    fn scalar_view(self: &Self, v: IVal, blk: &IObj, em: ModuleId, et: TypeId) bool {
        let off = pv_off(v) as usize;
        let mut sm: ModuleId = 0;
        let mut st = TYPE_NONE;
        if off < blk.slots.len() {
            let sv = blk.slots[off];
            if sv.kind == IV_INT || sv.kind == IV_FLOAT || sv.kind == IV_BOOL {
                sm = sv.tm;
                st = sv.ty;
            } else if sv.kind != IV_NONE {
                return true;
            }
        }
        if st == TYPE_NONE && v.ty != TYPE_NONE {
            let mut pm: ModuleId = 0;
            let mut pt = TYPE_NONE;
            if !self.rty(v.tm, v.ty, &mut pm, &mut pt) {
                return true;
            }
            let py = *self.p().module_ast_const(pm).type_at(pt);
            if py.kind != TypeKind::TYPE_POINTER && py.kind != TypeKind::TYPE_REFERENCE || !self.rty(
                pm,
                py.as_data.elem,
                &mut sm,
                &mut st,
            ) {
                return true;
            }
        }
        if st == TYPE_NONE {
            return true;
        }
        let sy = *self.p().module_ast_const(sm).type_at(st);
        if sy.kind != TypeKind::TYPE_BUILTIN || sy.builtin() == BuiltinType::BT_VOID {
            return true;
        }
        return self.teq(sm, st, em, et) || self.is_ubyte(sm, st) && self.is_ubyte(em, et);
    }

    // `u8` or `char`: the two unsigned byte types (C's `char` is unsigned here), which view each
    // other's storage with the same values.
    const fn is_ubyte(self: &Self, m: ModuleId, t: TypeId) bool {
        let y = *self.p().module_ast_const(m).type_at(t);
        return y.kind == TypeKind::TYPE_BUILTIN && (y.builtin() == BuiltinType::BT_U8 || y.builtin() == BuiltinType::BT_CHAR);
    }

    // Structural type equality across module pools.
    fn teq(self: &Self, ma: ModuleId, ta: TypeId, mb: ModuleId, tb: TypeId) bool {
        if ta == TYPE_NONE || tb == TYPE_NONE {
            return false;
        }
        let aa = self.p().module_ast_const(ma);
        let ab = self.p().module_ast_const(mb);
        let a = *aa.type_at(ta);
        let b = *ab.type_at(tb);
        if a.kind != b.kind {
            return false;
        }
        if a.kind == TypeKind::TYPE_BUILTIN {
            return a.builtin() == b.builtin();
        }
        if a.kind == TypeKind::TYPE_CONST {
            return a.as_data.value == b.as_data.value && a.qualifier == b.qualifier;
        }
        if a.kind == TypeKind::TYPE_POINTER || a.kind == TypeKind::TYPE_REFERENCE {
            return a.qualifier == b.qualifier && self.teq(ma, a.as_data.elem, mb, b.as_data.elem);
        }
        if a.arr_like() {
            let same_len = if a.arr_sym() {
                self.teq(ma, a.as_data.arr.len, mb, b.as_data.arr.len)
            } else {
                a.as_data.arr.len == b.as_data.arr.len
            };
            return a.qualifier == b.qualifier && same_len && self.teq(ma, a.as_data.arr.elem, mb, b.as_data.arr.elem);
        }
        if a.kind == TypeKind::TYPE_STRUCT || a.kind == TypeKind::TYPE_ENUM || a.kind == TypeKind::TYPE_GENERIC || a.kind == TypeKind::TYPE_OPAQUE {
            return a.module == b.module && a.as_data.decl == b.as_data.decl;
        }
        if a.kind == TypeKind::TYPE_INSTANCE {
            let ia = *aa.instance(a.as_data.inst);
            let ib = *ab.instance(b.as_data.inst);
            if ia.module != ib.module || ia.decl != ib.decl || ia.n != ib.n {
                return false;
            }
            for i in 0..ia.n {
                if !self.teq(ma, ia.args[i as usize], mb, ib.args[i as usize]) {
                    return false;
                }
            }
            return true;
        }
        return false;
    }

    fn cast(self: &mut Self, v: IVal, m: ModuleId, target: TypeId) IVal {
        // the target decides the shape: a pointer-typed cast keeps the abstract pointer
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if self.rty(m, target, &mut rm, &mut rt) {
            let yk = self.p().module_ast_const(rm).type_at(rt).kind;
            if yk == TypeKind::TYPE_POINTER || yk == TypeKind::TYPE_REFERENCE {
                return self.cast_pointer(v, m, target);
            }
        }
        let mut tb = BuiltinType::BT_I64;
        if !self.bt_of(m, target, &mut tb) {
            return self.bail();
        }
        if tb == BuiltinType::BT_C32 || tb == BuiltinType::BT_C64 || tb == BuiltinType::BT_BOOL || tb == BuiltinType::BT_VALIST || tb == BuiltinType::BT_VOID {
            return self.bail();
        }
        if tb == BuiltinType::BT_F32 || tb == BuiltinType::BT_F64 {
            let mut fv: f64 = 0.0;
            if v.kind == IV_FLOAT {
                fv = v.f;
            } else if v.kind == IV_INT {
                // Straight to the target width: an f32 through f64 would round twice.
                let mut ob = BuiltinType::BT_I64;
                let _ = self.bt_of(v.tm, v.ty, &mut ob);
                if tb == BuiltinType::BT_F32 {
                    fv = pick(bt_unsigned(ob), (v.i as u64) as f32, v.i as f32);
                } else if bt_unsigned(ob) {
                    fv = (v.i as u64) as f64;
                } else {
                    fv = v.i as f64;
                }
            } else {
                return self.bail();
            }
            if tb == BuiltinType::BT_F32 {
                fv = fv as f32;
            }
            return iv_float(m, target, fv);
        }
        if v.kind == IV_FLOAT && bt_unbounded(tb) {
            // `int` and `nat` hold every integer, so no end saturates; past 64 bits this engine holds none.
            let t = math::trunc(v.f);
            if v.f != v.f || t >= 9223372036854775808.0 || t < -9223372036854775808.0 || tb == BuiltinType::BT_NAT && t < 0.0 {
                return self.bail();
            }
            return iv_int(m, target, t as i64);
        }
        if v.kind == IV_FLOAT {
            // saturating: NaN is 0, a value past either end of the target is that end
            let bits = bt_bits(tb, self.pw());
            let t = math::trunc(v.f);
            if v.f != v.f || bt_unsigned(tb) && t <= 0.0 {
                return iv_int(m, target, 0);
            }
            let half = (1u64 << (bits - 1) as u64) as f64;
            if bt_unsigned(tb) {
                if t >= 2.0 * half {
                    return iv_int(m, target, wrap_to(tb, -1, self.pw()));
                }
                return iv_int(m, target, wrap_to(tb, (t as u64) as i64, self.pw()));
            }
            if t >= half {
                return iv_int(m, target, wrap_to(tb, ((1u64 << (bits - 1) as u64) - 1) as i64, self.pw()));
            }
            if t <= 0.0 - half {
                return iv_int(m, target, wrap_to(tb, (1u64 << (bits - 1) as u64).wrapping_neg() as i64, self.pw()));
            }
            return iv_int(m, target, t as i64);
        }
        if v.kind == IV_INT && bt_unbounded(tb) {
            // An unsigned value past `i64::MAX` holds negative bits: an `int` this engine cannot hold.
            let mut sb = BuiltinType::BT_I64;
            let _ = self.bt_of(v.tm, v.ty, &mut sb);
            if bt_unsigned(sb) && v.i < 0 {
                return self.bail();
            }
            if tb == BuiltinType::BT_NAT && v.i < 0 {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "a nat below 0");
            }
            return iv_int(m, target, v.i);
        }
        if v.kind == IV_BOOL || v.kind == IV_INT {
            return iv_int(m, target, wrap_to(tb, v.i, self.pw()));
        }
        return self.bail();
    }

    // The extend conforming receiver `(rdm, rdn)` (instance arguments `rn`/`ram`/`rat`) to the
    // interface of bound-call type `iface` (a `dyn I<args>` of pool `b.module`) with exactly those
    // arguments, resolved in the active frame, into `out`. False when none is found or an argument
    // cannot be decided here (the caller refuses to fold).
    fn conf_by_args(
        self: &mut Self,
        b: &ir::CoreBody,
        iface: TypeId,
        rdm: ModuleId,
        rdn: NodeId,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
        out: &mut DefId,
        obinds: &mut Vector<ISub>,
    ) bool {
        let mut wm: [ModuleId; 8] = [[0] = 0];
        let mut wt: [TypeId; 8] = [[0] = TYPE_NONE];
        let (rok, ifd, dn) = self.resolve_iface_args(b.module, iface, wm[0..8], wt[0..8]);
        if !rok {
            return false;
        }
        let mut cands = Vector::<DefId>::new();
        self.iface_exts(ifd, &mut cands);
        for ci0 in 0..cands.len() {
            let xm = cands.at(ci0).module;
            let iid = cands.at(ci0).node;
            let xa = self.p().module_syntax(xm);
            let ed = xa.ext_extend(iid);
            let tg = xa.resolution_def(ed.target_type);
            if tg.module != rdm || tg.node != rdn {
                continue;
            }
            if !self.ext_readable(xm, iid) {
                return false;
            }
            let mut list = Vector::<ISub>::new();
            if !self.bind_extend(&mut list, xm, iid, rn, ram, rat) {
                continue;
            }
            let dt = xa.type_of(ed.interface_type);
            if dt == TYPE_NONE {
                return false;
            }
            if self.match_conf_args(xm, iid, ed.generics, dt, dn, wm[0..8], wt[0..8], b.module, &mut list, obinds) {
                *out = DefId { module: xm, node: iid };
                return true;
            }
        }
        return false;
    }

    // The method named like `name` (a span of module `nm`) that extend `ext` itself defines; node
    // NODE_NONE when it defines none.
    // The method a call of interface `iface`'s member `callee` named `name` runs on the receiver: the
    // conformance's own method, never a same-named method of another extend (NODE_NONE: the
    // conformance runs the default); without a conformance extend, the receiver's method by name.
    fn iface_method(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
        iface: DefId,
        scope: ModuleId,
        callee: NodeId,
        name: tok::Span,
    ) DefId {
        let ce = self.conf_ext_of(rdm, rdn, rb, rn, ram, rat, iface);
        if ce.node != NODE_NONE {
            return self.ext_own_method(ce, iface.module, name);
        }
        return self.find_method(rdm, rdn, rb, scope, iface.module, callee, name);
    }

    // Whether interface `iface` is the prelude's interface named `name`.
    const fn rt_iface_is(self: &Self, iface: DefId, name: str) bool {
        return self.p().is_prelude_item(iface, name);
    }

    // The member types of concrete aggregate `(m, t)` (fields, or every variant's payload), each a
    // concrete type of pool `m` (an instance's member types ground through its arguments), into
    // `out`. False for another kind of type, or a member type that does not ground.
    fn rt_members(self: &Self, m: ModuleId, t: TypeId, out: &mut Vector<TypeId>) bool {
        out.clear();
        let y = *self.p().module_ast_const(m).type_at(t);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        } else {
            it = *self.p().module_ast_const(m).instance(y.as_data.inst);
        }
        let da = self.p().module_ast_const(it.module);
        let dn = da.at_const(it.decl);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return false;
        }
        let gens = da.ext(it.decl).aggregate.generics;
        let mut gp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
        let mut gn: u32 = 0;
        while gn < gens.len && gn < it.n as u32 && gn < 8 {
            gp[gn as usize] = DefId { module: it.module, node: da.list(gens)[gn as usize] };
            gn += 1;
        }
        let is_tuple = da.ext_agg(it.decl).is_tuple;
        let ms = da.ext(it.decl).aggregate.members;
        let mut tns = Vector::<NodeId>::new();
        for i in 0..ms.len {
            let mid = da.list(ms)[i as usize];
            let mn = da.at_const(mid);
            if dn.kind == NodeKind::NODE_STRUCT && (mn.kind == NodeKind::NODE_FIELD || is_tuple) {
                tns.push(da.member_type_node(mid, is_tuple));
            } else if mn.kind == NodeKind::NODE_VARIANT {
                for k in 0..mn.as_data.variant.payload.len {
                    let pid = da.list(mn.as_data.variant.payload)[k as usize];
                    tns.push(
                        pick(da.at_const(pid).kind == NodeKind::NODE_FIELD, da.at_const(pid).as_data.field.ty, pid),
                    );
                }
            }
        }
        for i in 0..tns.len() {
            let ft = self.tof(it.module, da, *tns.at(i));
            let mut g = TYPE_NONE;
            if ft == TYPE_NONE || !self.p().ground_local(it.module, ft, m, &gp, &it.args, gn, &mut g, 0) {
                return false;
            }
            out.push(g);
        }
        return true;
    }

    // Reflection's view of a generic conformance's bounds (`type_info` lists the methods of the
    // generic conformances that apply): whether concrete type `(m, t)` satisfies interface `iface` as
    // the checker decides it: `Copy`, `Send` and `Sync` from the type's shape, `Free` by the owner
    // rule (`Owner::owns`), any other interface through a conformance by target whose parameters'
    // bounds hold, else through a generic conformance whose bounds hold. A bound's interface
    // arguments do not take part: the checker reported a conformance with other arguments.
    fn rt_satisfies(self: &mut Self, own: &mut bcf::Owner, m: ModuleId, t: TypeId, iface: DefId, depth: u32) bool {
        if depth > 8 || t == TYPE_NONE {
            return false;
        }
        let ma = self.p().module_ast_const(m);
        let y = *ma.type_at(t);
        if self.rt_iface_is(iface, "Free") {
            return own.owns(DefId { module: 0, node: NODE_NONE }, m, t);
        }
        let copy = self.rt_iface_is(iface, "Copy");
        let send = self.rt_iface_is(iface, "Send");
        let sync = self.rt_iface_is(iface, "Sync");
        if copy || send || sync {
            if y.kind == TypeKind::TYPE_BUILTIN || y.is_vec() {
                return true;
            }
            if y.kind == TypeKind::TYPE_POINTER {
                return copy;
            }
            if y.kind == TypeKind::TYPE_REFERENCE {
                if copy {
                    return y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
                }
                let si = pick(sync, iface, self.rt_marker(iface, "Sync"));
                return si.node != NODE_NONE && self.rt_satisfies(own, m, y.as_data.elem, si, depth + 1);
            }
            if y.kind == TypeKind::TYPE_DYN {
                return copy && y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8;
            }
            if y.kind == TypeKind::TYPE_SLICE {
                return self.rt_satisfies(own, m, y.as_data.elem, iface, depth + 1);
            }
            if y.kind == TypeKind::TYPE_ARRAY {
                return self.rt_satisfies(own, m, y.as_data.arr.elem, iface, depth + 1);
            }
            if y.kind == TypeKind::TYPE_FUNCTION {
                // A function pointer captures nothing; a closure is never reflected as a value.
                return self.p().module_ast_const(y.module).at_const(y.as_data.decl).kind != NodeKind::NODE_CLOSURE;
            }
            if copy && own.owns(DefId { module: 0, node: NODE_NONE }, m, t) {
                return false;
            }
            if !copy {
                // An explicit `Send`/`Sync` conformance overrides the members; `UnsafeCell` is never
                // `Sync`.
                let mut rdm: ModuleId = 0;
                let mut rdn = NODE_NONE;
                if !self.rt_decl_of(m, t, &mut rdm, &mut rdn) {
                    return false;
                }
                if sync && self.span_is(
                    rdm,
                    self.p().module_ast_const(rdm).at_const(self.p().module_ast_const(rdm).ext_name(rdn)).as_data.name.text,
                    "UnsafeCell",
                ) && self.p().modules.at(rdm as usize).prelude {
                    return false;
                }
                if self.conf_ext_of(rdm, rdn, BuiltinType::BT_COUNT, 0, null, null, iface).node != NODE_NONE {
                    return true;
                }
            }
            let mut mt = Vector::<TypeId>::new();
            if !self.rt_members(m, t, &mut mt) {
                return false;
            }
            for i in 0..mt.len() {
                if !self.rt_satisfies(own, m, *mt.at(i), iface, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        // A conformance by target, its parameters' bounds holding for the instance.
        let mut rdm: ModuleId = 0;
        let mut rdn = NODE_NONE;
        let mut rb = BuiltinType::BT_COUNT;
        let mut rn: u8 = 0;
        let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        if y.kind == TypeKind::TYPE_BUILTIN {
            rb = y.builtin();
        } else if !self.recv_of(m, t, &mut rdm, &mut rdn, &mut rn, &mut ram[0], &mut rat[0]) {
            rdn = NODE_NONE;
        }
        if rb != BuiltinType::BT_COUNT || rdn != NODE_NONE {
            let ext = self.conf_ext_of(rdm, rdn, rb, rn, &ram[0], &rat[0], iface);
            if ext.node != NODE_NONE {
                let mut list = Vector::<ISub>::new();
                return self.bind_extend(&mut list, ext.module, ext.node, rn, &ram[0], &rat[0]) && self.rt_bounds_hold(
                    own,
                    ext,
                    &list,
                    depth,
                );
            }
        }
        // A generic conformance: its target parameter is the type itself.
        return self.rt_blanket_conf(own, m, t, iface, depth).node != NODE_NONE;
    }

    // The prelude marker interface `name` (`Sync`), found beside marker `peer`.
    fn rt_marker(self: &Self, peer: DefId, name: str) DefId {
        let ia = self.p().module_ast_const(peer.module);
        let items = ia.at_const(ia.root).as_data.program.items;
        for i in 0..items.len {
            let iid = ia.list(items)[i as usize];
            if ia.at_const(iid).kind == NodeKind::NODE_INTERFACE && self.span_is(
                peer.module,
                ia.at_const(ia.ext_name(iid)).as_data.name.text,
                name,
            ) {
                return DefId { module: peer.module, node: iid };
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    // The declaration behind concrete struct, enum or instance type `(m, t)`.
    const fn rt_decl_of(self: &Self, m: ModuleId, t: TypeId, dm: &mut ModuleId, dn: &mut NodeId) bool {
        let y = *self.p().module_ast_const(m).type_at(t);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *dm = y.module;
            *dn = y.as_data.decl;
            return true;
        }
        let mut it = TyInstance {};
        if self.p().module_ast_const(m).targs_of(t, &mut it) {
            *dm = it.module;
            *dn = it.decl;
            return true;
        }
        return false;
    }

    // Whether every bound of extend `ext`'s parameters holds for its bindings `list` (`rt_satisfies`);
    // a parameter `list` leaves unbound (one only the interface's arguments name) is not checked.
    fn rt_bounds_hold(self: &mut Self, own: &mut bcf::Owner, ext: DefId, list: &Vector<ISub>, depth: u32) bool {
        let xa = self.p().module_ast_const(ext.module);
        let gens = xa.ext(ext.node).extend_def.generics;
        for g in 0..gens.len {
            let gid = xa.list(gens)[g as usize];
            let mut bm: ModuleId = 0;
            let mut bt = TYPE_NONE;
            for q in 0..list.len() {
                if list.at(q).pmod == ext.module && list.at(q).pnode == gid {
                    bm = list.at(q).am;
                    bt = list.at(q).at;
                }
            }
            if bt == TYPE_NONE {
                continue;
            }
            let bs = xa.ext(gid).generic_param.bounds;
            for b in 0..bs.len {
                let bi = xa.resolution_def(xa.list(bs)[b as usize]);
                if bi.node != NODE_NONE && self.p().module_ast_const(bi.module).at_const(bi.node).kind == NodeKind::NODE_INTERFACE && !self.rt_satisfies(
                    own,
                    bm,
                    bt,
                    bi,
                    depth + 1,
                ) {
                    return false;
                }
            }
        }
        return true;
    }

    // The first generic conformance (`ext_blanket`) to `iface` (any interface when node NODE_NONE)
    // whose bounds hold for concrete type `(m, t)` (`rt_satisfies`); node NODE_NONE when none does.
    fn rt_blanket_conf(self: &mut Self, own: &mut bcf::Owner, m: ModuleId, t: TypeId, iface: DefId, depth: u32) DefId {
        let mut out = Vector::<DefId>::new();
        self.rt_blanket_confs(own, m, t, iface, depth, &mut out);
        if out.len() == 0 {
            return DefId { module: 0, node: NODE_NONE };
        }
        return *out.at(0);
    }

    // Every generic conformance to `iface` (any when node NODE_NONE) whose bounds hold for concrete
    // type `(m, t)`, in module and item order, into `out`.
    fn rt_blanket_confs(
        self: &mut Self,
        own: &mut bcf::Owner,
        m: ModuleId,
        t: TypeId,
        iface: DefId,
        depth: u32,
        out: &mut Vector<DefId>,
    ) {
        self.ensure_ext_index();
        let nb = self.blanket_exts.len();
        for bi in 0..nb {
            let b = *self.blanket_exts.at(bi);
            if iface.node != NODE_NONE && (b.iface.module != iface.module || b.iface.node != iface.node) {
                continue;
            }
            if !self.ext_readable(b.ext.module, b.ext.node) {
                out.clear();
                return;
            }
            let xa = self.p().module_syntax(b.ext.module);
            let ed = xa.ext_extend(b.ext.node);
            let mut list = Vector::<ISub>::new();
            list.push(ISub { pmod: b.ext.module, pnode: xa.list(ed.generics)[b.bp as usize], am: m, at: t });
            if self.rt_bounds_hold(own, b.ext, &list, depth) {
                out.push(b.ext);
            }
        }
    }

    // The extend conforming the receiver (aggregate `(rdm, rdn)` with instance arguments
    // `rn`/`ram`/`rat`, or builtin `rb` for node NODE_NONE) to interface `iface` with no interface
    // arguments; NODE_NONE when none does. Of the extends targeting the declaration, the first whose
    // target the arguments fit (`extend M<3>` against `extend M<2>`).
    fn conf_ext_of(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
        iface: DefId,
    ) DefId {
        let mid = if rdn == NODE_NONE {
            rb as u64
        } else {
            rdm as u64
        };
        let key = MKey { callee: iface.module as u64 << 32 | iface.node as u64, recv: mid << 32 | rdn as u64 };
        // The candidates sit in `conf_pool` from `start`, `n` of them: memoized once every module is
        // typed, else scanned into the pool's tail and dropped after the search.
        let mut start = self.conf_pool.len();
        let mut n: usize = 0;
        let memo = switch self.conf_memo.get(&key) {
            Some(v) => {
                start = (*v >> 32) as usize;
                n = (*v & 0xFFFFFFFFu64) as usize;
                true
            },
            None => false,
        };
        if !memo {
            let mut found = Vector::<DefId>::new();
            self.conf_ext_scan(rdm, rdn, rb, iface, &mut found);
            n = found.len();
            for i in 0..n {
                self.conf_pool.push(*found.at(i));
            }
        }
        // Of those, the first whose parameters' bounds hold (`W<T: Num>` is not `W<bool>`'s), else the
        // first that fits, as the checker chooses: declaration order does not decide.
        let mut hit = DefId { module: 0, node: NODE_NONE };
        for i in start..start + n {
            let c = *self.conf_pool.at(i);
            if !self.ext_readable(c.module, c.node) {
                hit = DefId { module: 0, node: NODE_NONE };
                break;
            }
            let mut list = Vector::<ISub>::new();
            if self.bind_extend(&mut list, c.module, c.node, rn, ram, rat) {
                if hit.node == NODE_NONE {
                    hit = c;
                }
                if self.isub_bounds_hold(c.module, c.node, &list, c.module) {
                    hit = c;
                    break;
                }
            }
        }
        if !memo {
            if self.all_typed {
                self.conf_memo.insert(key, start as u64 << 32 | n as u64);
            } else {
                self.conf_pool.truncate(start);
            }
        }
        return hit;
    }

    // Every extend conforming declaration `(rdm, rdn)` (builtin `rb` for node NODE_NONE) to `iface`,
    // in module and item order, into `out`.
    fn conf_ext_scan(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        iface: DefId,
        out: &mut Vector<DefId>,
    ) {
        let mut cands = Vector::<DefId>::new();
        self.iface_exts(iface, &mut cands);
        for i in 0..cands.len() {
            let c = *cands.at(i);
            let a = self.p().module_syntax(c.module);
            let ed = a.ext_extend(c.node);
            let mut hit = false;
            if rdn != NODE_NONE {
                let tg = a.resolution_def(ed.target_type);
                hit = tg.module == rdm && tg.node == rdn;
            } else {
                let tt = self.tof(c.module, a, ed.target_type);
                hit = tt != TYPE_NONE && a.type_at(tt).kind == TypeKind::TYPE_BUILTIN && a.type_at(tt).builtin() == rb;
            }
            if hit {
                out.push(c);
            }
        }
    }

    // Index every extend with an interface and a target (and separately every blanket conformance),
    // rebuilt only when new modules or generative-struct items are added.
    fn ensure_ext_index(self: &mut Self) {
        let p = self.p();
        let ver = p.modules.len() as u64 << 32 | p.gen_synth_items.len() as u64;
        if self.ext_ver == ver {
            return;
        }
        self.ext_ver = ver;
        self.ext_ix.clear();
        self.ext_pool.clear();
        self.blanket_exts.clear();
        let mut all = Vector::<DefId>::new();
        let mut keyed = Vector::<u128>::new();
        for mi in 0..p.modules.len() {
            let mm = mi as ModuleId;
            let a = p.module_syntax(mm);
            if a.nodes.len() == 0 {
                continue;
            }
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let iid = a.list(items)[i as usize];
                if a.at_const(iid).kind != NodeKind::NODE_EXTEND {
                    continue;
                }
                let ed = a.ext_extend(iid);
                if ed.interface_type == NODE_NONE || ed.target_type == NODE_NONE {
                    continue;
                }
                let ir = a.resolution_def(ed.interface_type);
                let def = DefId { module: mm, node: iid };
                let bp = ext_blanket_syn(a, mm, iid);
                if bp >= 0 {
                    self.blanket_exts.push(BlanketExt { ext: def, iface: ir, bp: bp });
                }
                if !p.is_gen_tmpl_ext(mm, iid) {
                    let idx = all.len() as u64;
                    all.push(def);
                    keyed.push((ir.module as u64 << 32 | ir.node as u64) as u128 << 32 | idx);
                }
            }
        }
        keyed.sort();
        self.ext_pool.reserve(keyed.len());
        for k in 0..keyed.len() {
            let ik = (keyed[k] >> 32) as u64;
            let c = *all.at((keyed[k] & 0xFFFFFFFF) as usize);
            let at = self.ext_pool.len() as u64;
            let v = switch self.ext_ix.get(&ik) {
                Some(x) => *x + 1,
                None => at << 32 | 1,
            };
            self.ext_ix.insert(ik, v);
            self.ext_pool.push(c);
        }
    }

    // Every extend with an interface and a target whose interface is `iface`, in module and item order,
    // into `out`.
    fn iface_exts(self: &mut Self, iface: DefId, out: &mut Vector<DefId>) {
        self.ensure_ext_index();
        let key = iface.module as u64 << 32 | iface.node as u64;
        if let Some(v) = self.ext_ix.get(&key) {
            let start = (*v >> 32) as usize;
            for i in start..start + (*v & 0xFFFFFFFFu64) as usize {
                out.push(*self.ext_pool.at(i));
            }
        }
    }

    fn extend_matches_recv(
        self: &Self,
        mm: ModuleId,
        a: &Ast,
        target: NodeId,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
    ) bool {
        if target == NODE_NONE {
            return false;
        }
        if rdn != NODE_NONE {
            let tg = a.resolution_def(target);
            return tg.module == rdm && tg.node == rdn;
        }
        let tt = self.tof(mm, a, target);
        if tt == TYPE_NONE {
            return false;
        }
        let ty = a.type_at(tt);
        return ty.kind == TypeKind::TYPE_BUILTIN && ty.builtin() == rb;
    }

    fn ext_own_method(self: &Self, ext: DefId, nm: ModuleId, name: tok::Span) DefId {
        let xa = self.p().module_ast_const(ext.module);
        let ms = xa.ext(ext.node).extend_def.items;
        for j in 0..ms.len {
            let mid = xa.list(ms)[j as usize];
            if xa.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let ms2 = xa.at_const(xa.ext_name(mid)).as_data.name.text;
            if self.src_of(ext.module).slice(ms2.start as usize, ms2.end as usize) == self.src_of(nm).slice(
                name.start as usize,
                name.end as usize,
            ) {
                return DefId { module: ext.module, node: mid };
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    // The container item of fn `fnode` in module `fm`: 1 = extend, 2 = interface, 0 = top-level.
    fn container_of(self: &mut Self, fm: ModuleId, fnode: NodeId, out: &mut NodeId) i32 {
        let ckey = fm as u64 << 32 | fnode as u64;
        switch self.cont_memo.get(&ckey) {
            Some(v) => {
                *out = (*v & 0xFFFFFFFFu64) as NodeId;
                return (*v >> 32) as i32;
            },
            None => {},
        }
        let a = self.p().module_ast_const(fm);
        let iid = a.container_of(fnode);
        let mut kd: u64 = 0;
        if iid != NODE_NONE {
            *out = iid;
            kd = pick(a.at_const(iid).kind == NodeKind::NODE_EXTEND, 1u64, 2u64);
        }
        self.cont_memo.insert(ckey, kd << 32 | iid as u64);
        return kd as i32;
    }

    // The receiver's OWN method named like (nm, name): the conformer's override wins over an
    // interface default. Search order mirrors the established evaluator: the receiver's module,
    // the calling scope, then (builtin receivers only) every module. `name` is the name of fn
    // `callee` in module `nm`. The scan walks every extend block of every module for a builtin
    // receiver, so the result is memoized once every module is typed (before that, an untyped
    // module's extend targets have no type yet and the answer can still change).
    fn find_method(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        scope: ModuleId,
        nm: ModuleId,
        callee: NodeId,
        name: tok::Span,
    ) DefId {
        let mid = if rdn == NODE_NONE {
            rb as u64
        } else {
            rdm as u64
        };
        let key = MKey { callee: nm as u64 << 32 | callee as u64, recv: scope as u64 << 48 | mid << 32 | rdn as u64 };
        if self.all_typed {
            switch self.method_memo.get(&key) {
                Some(v) => {
                    return DefId { module: (*v >> 32) as ModuleId, node: (*v & 0xFFFFFFFFu64) as NodeId };
                },
                None => {},
            }
        }
        let found = self.find_method_scan(rdm, rdn, rb, scope, nm, name);
        if self.all_typed {
            self.method_memo.insert(key, found.module as u64 << 32 | found.node as u64);
        }
        return found;
    }

    fn find_method_scan(
        self: &Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        scope: ModuleId,
        nm: ModuleId,
        name: tok::Span,
    ) DefId {
        let none2 = DefId { module: 0, node: NODE_NONE };
        let nmods = self.p().modules.len();
        let first = pick(rdn != NODE_NONE, rdm, scope);
        for s2 in 0..nmods + 2 {
            let mut mm: ModuleId = 0;
            if s2 == 0 {
                mm = first;
            } else if s2 == 1 {
                mm = scope;
            } else if rdn == NODE_NONE {
                mm = (s2 - 2) as ModuleId;
            } else {
                break;
            }
            if s2 == 1 && mm == first {
                continue;
            }
            let a = self.p().module_ast_const(mm);
            if a.nodes.len() == 0 {
                continue;
            }
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let iid = a.list(items)[i as usize];
                if a.at_const(iid).kind != NodeKind::NODE_EXTEND || self.p().is_gen_tmpl_ext(mm, iid) {
                    continue;
                }
                if !self.extend_matches_recv(mm, a, a.ext(iid).extend_def.target_type, rdm, rdn, rb) {
                    continue;
                }
                let ms = a.ext(iid).extend_def.items;
                for k in 0..ms.len {
                    let mid = a.list(ms)[k as usize];
                    if a.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let mname = a.at_const(a.ext_name(mid)).as_data.name.text;
                    let asrc = self.src_of(mm);
                    let bsrc = self.src_of(nm);
                    let atxt = asrc.slice(mname.start as usize, mname.end as usize);
                    let btxt = bsrc.slice(name.start as usize, name.end as usize);
                    if atxt == btxt {
                        return DefId { module: mm, node: mid };
                    }
                }
            }
        }
        return none2;
    }

    /// Index into the captured static groups.
    pub(package) const fn static_at(self: &Self, i: u32) &StaticObj {
        return self.statics.at(i as usize);
    }

    /// Whether `v` is the zero of a C object (an opaque type with a layout, `zero_of`).
    pub(package) const fn c_zero(self: &Self, v: IVal) bool {
        return v.kind == IV_UNIT && v.ty != TYPE_NONE && self.p().module_ast_const(v.tm).type_at(v.ty).kind == TypeKind::TYPE_OPAQUE;
    }

    @cold
    fn cap_fail(self: &mut Self, base: u32, kind: u8, msg: str<'static>) StaticRes {
        self.statics.truncate(base as usize);
        self.it_trap(kind, msg);
        return StaticRes { ok: false, root: 0 };
    }

    fn cap_unsup(self: &mut Self, base: u32) StaticRes {
        return self.cap_fail(base, IT_TRAP_UNSUPPORTED, "constant value cannot be materialized as static data");
    }

    /// A one-slot object holding `v`, typed `(tm, ty)`: the root `capture` takes for a pointer.
    pub(package) fn cell_of(self: &mut Self, v: IVal, tm: ModuleId, ty: TypeId) IVal {
        let c = self.obj_new(1);
        if c == 0 {
            return none();
        }
        self.obj_mut(c).slots.set(0, v);
        return IVal { kind: IV_OBJ, tm: tm, ty: ty, i: c, f: 0.0 };
    }

    // The object a pointer's target names, its slot in `off`. A frame has no storage past the
    // evaluation, so a temporary it holds gets its own: an aggregate is its object, any other value
    // moves into a one-slot object (`promo`, one per frame slot). 0 when the budget refuses one.
    fn cap_target(self: &mut Self, sv: IVal, off: &mut u32, promo: &mut Map<u64, u32>) u32 {
        let c = pv_obj(sv);
        *off = pv_off(sv);
        let op = self.obj_ptr(c);
        if op == null || unsafe (*op).frame == 0 || (*off) as usize >= unsafe (*op).slots.len() {
            return c;
        }
        let t = unsafe (*op).slots[(*off) as usize];
        let key = c as u64 << 32 | (*off) as u64;
        *off = 0;
        if t.kind == IV_OBJ {
            return t.i as u32;
        }
        switch promo.get(&key) {
            Some(p) => {
                return *p;
            },
            None => {},
        }
        let cell = self.obj_new(1);
        if cell != 0 {
            self.obj_mut(cell).slots.set(0, t);
            promo.insert(key, cell);
        }
        return cell;
    }

    /// Serialize the object graph behind `rootv` (an IV_OBJ) into `statics`: pass A discovers
    /// pre-order (children pushed in reverse so pop order equals slot order), pass B shapes each
    /// object, pass C serializes slots and relocations. Object identity is preserved, so shared
    /// and cyclic pointer graphs survive. With `items`, a pointer into a referenced item's cell
    /// addresses the emitted item: the cell and the objects its value embeds enter the group as
    /// path anchors only (`StaticObj.inode`), their contents unserialized.
    pub(package) fn capture(self: &mut Self, rootv: IVal, items: bool) StaticRes {
        let bad = StaticRes { ok: false, root: 0 };
        let base = self.statics.len() as u32;
        let nobj = self.objs_live;
        let rid = rootv.i as u32;
        if rootv.kind != IV_OBJ || rid == 0 || rid as usize > nobj {
            return bad;
        }
        let mut ents = Vector::<CapEntry>::with_capacity(nobj + 1);
        cap_grow(&mut ents, nobj);
        let mut promo = Map::<u64, u32>::new(); // frame slot -> the object its temporary moved into
        if items {
            // each object is embedded at most once, so every one enters `walk` at most once
            let mut walk = Vector::<u32>::new();
            for cell in 1..nobj + 1 {
                if self.obj_ref(cell as u32).item == 0 {
                    continue;
                }
                ents[cell].alias = cell as u32;
                walk.push(cell as u32);
                while walk.len() != 0 {
                    let o = walk[walk.len() - 1];
                    walk.truncate(walk.len() - 1);
                    for k in 0..self.obj_ref(o).slots.len() {
                        let sv = self.obj_ref(o).slots[k];
                        if sv.kind == IV_OBJ && sv.i > 0 && sv.i as usize <= nobj && ents[sv.i as usize].alias == 0 {
                            ents[sv.i as usize].alias = cell as u32;
                            walk.push(sv.i as u32);
                        }
                    }
                }
            }
        }
        ents[rid as usize].hintm = rootv.tm;
        ents[rid as usize].hintt = rootv.ty;
        let mut order = Vector::<u32>::new();
        let mut stack = Vector::<u32>::new();
        stack.push(rid);
        let mut total: u64 = 0;
        while stack.len() != 0 {
            let oid = stack[stack.len() - 1];
            stack.truncate(stack.len() - 1);
            if ents[oid as usize].map != 0 {
                continue;
            }
            if !self.obj_valid(oid) {
                return self.cap_unsup(base);
            }
            if self.obj_ref(oid).dead != 0 {
                return self.cap_fail(base, IT_TRAP_UB_USE_AFTER_FREE, "constant points at freed compile-time memory");
            }
            let sl = self.obj_ref(oid).slots.len() as u32;
            let anchor = ents[oid as usize].alias != 0;
            if !anchor {
                total += sl;
            }
            if total > IT_STATIC_MAX_SLOTS {
                return self.cap_fail(base, IT_TRAP_TOO_LARGE, "constant is too large to materialize as static data");
            }
            ents[oid as usize].map = base + order.len() as u32 + 1;
            order.push(oid);
            let mut k = sl;
            while k > 0 {
                k -= 1;
                let mut sv = self.obj_ref(oid).slots[k as usize];
                if anchor {
                    // an anchor's embedded aggregates name its paths; nothing else is emitted
                    if sv.kind == IV_OBJ {
                        ents[sv.i as usize].embp = oid;
                        ents[sv.i as usize].embs = k;
                        stack.push(sv.i as u32);
                    }
                    continue;
                }
                if sv.kind == IV_STR {
                    // a nested string literal materializes into its object form for serialization
                    sv = self.str_materialize(sv.tm, sv);
                    if self.failed || sv.kind != IV_OBJ {
                        return self.cap_unsup(base);
                    }
                    self.obj_mut(oid).slots.set(k as usize, sv);
                }
                cap_grow(&mut ents, self.objs_live);
                if sv.kind == IV_OBJ {
                    let c = sv.i as u32;
                    if c == 0 || c as usize > self.objs_live {
                        return self.cap_unsup(base);
                    }
                    ents[c as usize].embp = oid;
                    ents[c as usize].embs = k;
                    if sv.ty != TYPE_NONE {
                        ents[c as usize].hintm = sv.tm;
                        ents[c as usize].hintt = sv.ty;
                    }
                    stack.push(c);
                } else if sv.kind == IV_PTR && pv_obj(sv) != 0 {
                    let mut toff: u32 = 0;
                    let c = self.cap_target(sv, &mut toff, &mut promo);
                    if c == 0 || c as usize > self.objs_live || self.obj_ref(c).frame != 0 {
                        return self.cap_unsup(base);
                    }
                    cap_grow(&mut ents, self.objs_live);
                    if sv.ty != TYPE_NONE && ents[c as usize].hintt == TYPE_NONE {
                        let a = self.p().module_ast_const(sv.tm);
                        let y = *a.type_at(sv.ty);
                        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                            ents[c as usize].hintm = sv.tm;
                            ents[c as usize].hintt = y.as_data.elem;
                        }
                    } else if sv.ty == TYPE_NONE && ents[c as usize].hintt == TYPE_NONE {
                        // A view's untyped `ptr` points at elements of the view's type argument.
                        let vo_dn = self.obj_ref(oid).dn;
                        let vo_nargs = self.obj_ref(oid).nargs;
                        let vo_dm = self.obj_ref(oid).dm;
                        if vo_dn != NODE_NONE && vo_nargs != 0 && self.decl_view(vo_dm, vo_dn).p == k as i32 {
                            ents[c as usize].hintm = self.obj_ref(oid).am[0];
                            ents[c as usize].hintt = self.obj_ref(oid).at[0];
                        }
                    }
                    stack.push(pick(ents[c as usize].alias != 0, ents[c as usize].alias, c));
                }
            }
        }
        // pass B: shape every discovered object
        let count = order.len();
        for idx in 0..count {
            let oid = order[idx];
            let sl = self.obj_ref(oid).slots.len() as u32;
            let e = ents[oid as usize];
            let standalone = e.embp == 0;
            let mut g = StaticObj { uactive: -1, shape: SS_CELL, parent: S_NO_PARENT, dn: NODE_NONE };
            if !standalone {
                g.parent = ents[e.embp as usize].map - 1;
                g.pslot = e.embs;
            }
            let op = self.obj_ref(oid);
            if e.alias != 0 {
                if op.item != 0 {
                    g.im = op.dm;
                    g.inode = op.dn;
                } else if op.is_enum != 0 || op.dn != NODE_NONE && op.clos == 0 {
                    g.shape = pick(op.is_enum != 0, SS_ENUM, SS_STRUCT);
                    g.dm = op.dm;
                    g.dn = op.dn;
                    g.etm = e.hintm;
                    g.ety = e.hintt;
                } else {
                    g.shape = SS_ARRAY;
                    g.n = sl;
                    if e.hintt != TYPE_NONE {
                        let y = *self.p().module_ast_const(e.hintm).type_at(e.hintt);
                        if y.kind == TypeKind::TYPE_ARRAY {
                            g.etm = e.hintm;
                            g.ety = y.as_data.arr.elem;
                        }
                    }
                    self.st_vec(&mut g, op);
                }
            } else if op.heap != 0 {
                g.shape = SS_HEAP;
                g.etm = op.em;
                g.ety = op.et;
                g.n = sl;
                if g.ety == TYPE_NONE {
                    return self.cap_fail(
                        base,
                        IT_TRAP_UNSUPPORTED,
                        "constant points at an untyped compile-time heap block",
                    );
                }
            } else if op.dn != NODE_NONE && op.clos == 0 && op.item == 0 {
                g.shape = pick(op.is_enum != 0, SS_ENUM, SS_STRUCT);
                g.uactive = op.uactive; // a union serializes the one member it holds
                g.dm = op.dm;
                g.dn = op.dn;
                // the aggregate's own type when a reference names it: a zero-sized one has no C object
                g.etm = e.hintm;
                g.ety = e.hintt;
                g.nargs = op.nargs;
                g.am = op.am;
                g.at = op.at;
                let ga = self.p().module_ast_const(g.dm);
                let gens = ga.ext(g.dn).aggregate.generics.len;
                // A standalone object spells its instance's name: every argument must be known.
                if standalone && gens != 0 && g.nargs == 0 {
                    return self.cap_unsup(base);
                }
            } else if op.heap == 0 && op.et != TYPE_NONE {
                self.st_vec(&mut g, op);
            } else if op.clos == 0 {
                let mut isarr = false;
                if e.hintt != TYPE_NONE {
                    let ha = self.p().module_ast_const(e.hintm);
                    let y = *ha.type_at(e.hintt);
                    if y.kind == TypeKind::TYPE_ARRAY {
                        isarr = true;
                        g.shape = SS_ARRAY;
                        g.etm = e.hintm;
                        g.ety = y.as_data.arr.elem;
                        g.n = sl;
                    }
                }
                if !isarr {
                    if sl == 0 || e.hintt == TYPE_NONE {
                        return self.cap_unsup(base);
                    }
                    g.shape = SS_CELL;
                    g.etm = e.hintm;
                    g.ety = e.hintt;
                    if sl != 1 {
                        // A pointer's pointee type is the hint: the slots are the array a view
                        // (`Slice` data, `&arr[0]`) points into.
                        g.shape = SS_ARRAY;
                        g.n = sl;
                    }
                }
            } else {
                return self.cap_unsup(base);
            }
            self.statics.push(g);
        }
        // ordinals + owners
        let mut nstand: u32 = 0;
        for idx in 0..count {
            let gi = base as usize + idx;
            if self.statics[gi].parent == S_NO_PARENT && self.statics[gi].inode == NODE_NONE {
                self.statics[gi].ord = nstand;
                nstand += 1;
            }
        }
        for idx in 0..count {
            let gi = base as usize + idx;
            let mut cur = gi as u32;
            let mut guard: usize = 0;
            while self.statics[cur as usize].parent != S_NO_PARENT && guard <= count {
                cur = self.statics[cur as usize].parent;
                guard += 1;
            }
            self.statics[gi].owner = cur;
        }
        self.statics[base as usize].groupn = count as u32;
        // pass C: serialize slots + relocations
        for idx in 0..count {
            let oid = order[idx];
            let gi = base as usize + idx;
            let shape = self.statics[gi].shape;
            let sl = self.obj_ref(oid).slots.len() as u32;
            let mut sslots = Vector::<SSlot>::new();
            let mut srels = Vector::<SRel>::new();
            let uact = self.statics[gi].uactive;
            if ents[oid as usize].alias != 0 {
                // an anchor keeps only the tag st_path spells an enum payload's path by
                for _ in 0..sl {
                    sslots.push(SSlot { kind: SK_ZERO, tm: 0, ty: TYPE_NONE, i: 0 });
                }
                if shape == SS_ENUM {
                    let tag = self.obj_ref(oid).slots[0].i;
                    sslots[0].i = self.variant_ordinal(self.statics[gi].dm, self.statics[gi].dn, tag);
                }
                self.statics[gi].slots = sslots;
                continue;
            }
            for k in 0..sl {
                let sv = self.obj_ref(oid).slots[k as usize];
                let mut sk = SSlot { kind: SK_ZERO, tm: 0, ty: TYPE_NONE, i: 0 };
                if uact >= 0 && k as i32 != uact {
                    sslots.push(sk); // an inactive union member holds nothing; never emitted
                    continue;
                }
                if sv.kind == IV_INT || sv.kind == IV_BOOL {
                    sk.kind = pick(sv.kind == IV_BOOL, SK_BOOL, SK_INT);
                    sk.tm = sv.tm;
                    sk.ty = sv.ty;
                    sk.i = sv.i;
                    if shape == SS_ENUM && k == 0 {
                        // the emitter spells the tag by the variant's name
                        let gdm = self.statics[gi].dm;
                        let gdn = self.statics[gi].dn;
                        sk.i = self.variant_ordinal(gdm, gdn, sv.i);
                        if sk.i < 0 {
                            return self.cap_unsup(base);
                        }
                    }
                } else if sv.kind == IV_FLOAT {
                    if !it_isfinite(sv.f) {
                        return self.cap_fail(base, IT_TRAP_UNSUPPORTED, "constant contains a non-finite float");
                    }
                    sk.kind = SK_FLOAT;
                    sk.tm = sv.tm;
                    sk.ty = sv.ty;
                    sk.i = f64_bits(sv.f) as i64;
                } else if sv.kind == IV_NONE || sv.kind == IV_UNIT {
                    // A zero C object stays `SK_ZERO`.
                    if (shape == SS_STRUCT || shape == SS_CELL) && !self.c_zero(sv) {
                        return self.cap_unsup(base);
                    }
                } else if sv.kind == IV_PTR {
                    if pv_obj(sv) == 0 {
                        sk.kind = SK_NULL;
                    } else {
                        let mut toff: u32 = 0;
                        let tgt = ents[self.cap_target(sv, &mut toff, &mut promo) as usize].map;
                        if tgt == 0 {
                            return self.cap_unsup(base);
                        }
                        let ti = tgt - 1;
                        let tshape = self.statics[ti as usize].shape;
                        let tlen = self.obj_ref(order[(ti - base) as usize]).slots.len() as u32;
                        let past_end = toff == tlen && (tshape == SS_HEAP || tshape == SS_ARRAY);
                        if toff > tlen || toff == tlen && !past_end || toff != 0 && (tshape == SS_ENUM || tshape == SS_CELL) {
                            return self.cap_unsup(base);
                        }
                        sk.kind = SK_REL;
                        let rk = pick(toff == 0, SREL_STATIC, SREL_INTERIOR);
                        srels.push(SRel { slot: k, kind: rk, target: ti, toff: toff, fm: 0, fnode: NODE_NONE });
                    }
                } else if sv.kind == IV_FN {
                    let fm2 = (sv.i >> 32) as ModuleId;
                    let fnid = (sv.i & 0xFFFFFFFF) as NodeId;
                    let fa = self.p().module_ast_const(fm2);
                    let mut fn_ok = fa.at_const(fnid).kind == NodeKind::NODE_FUNCTION;
                    if fn_ok {
                        let fd = fa.ext(fnid).function;
                        fn_ok = fd.generics.len == 0 && (fd.body != NODE_NONE || fd.is_extern());
                    }
                    if !fn_ok {
                        return self.cap_fail(
                            base,
                            IT_TRAP_UNSUPPORTED,
                            "constant contains a function value with no C symbol",
                        );
                    }
                    sk.kind = SK_REL;
                    srels.push(SRel { slot: k, kind: SREL_FN, target: 0, toff: 0, fm: fm2, fnode: fnid });
                } else if sv.kind == IV_OBJ {
                    sk.kind = SK_AGG;
                    sk.i = ents[sv.i as usize].map - 1;
                } else {
                    return self.cap_unsup(base);
                }
                sslots.push(sk);
            }
            self.statics[gi].slots = sslots;
            self.statics[gi].rels = srels;
        }
        return StaticRes { ok: true, root: base };
    }

    // ---- the expression-fold facade ---------------------------------------------------------------

    /// Always-panics probe for one fn body: interpret it with NO inputs; the span of the top-frame
    /// statement whose execution trapped with UB (or a panic reached through a `const fn` frame),
    /// or an empty span. Statements touching a parameter fail benignly, ending the probe silently.
    /// Generic bodies are skipped: unbound widths would degrade to i64 and fabricate traps.
    pub(package) fn lint_body(self: &mut Self, m: ModuleId, fn_id: NodeId) tok::Span {
        let zero = tok::Span { start: 0, end: 0 };
        if self.in_run != 0 || self.ev_depth != 0 || self.nframes != 0 {
            return zero;
        }
        let a = self.p().module_ast_const(m);
        if a.nodes.len() == 0 || a.at_const(fn_id).kind != NodeKind::NODE_FUNCTION {
            return zero;
        }
        let fd = a.ext(fn_id).function;
        if fd.body == NODE_NONE || fd.is_extern() || fd.generics.len != 0 {
            return zero;
        }
        {
            let mut cont = NODE_NONE;
            if self.container_of(m, fn_id, &mut cont) != 0 && a.at_const(cont).kind == NodeKind::NODE_EXTEND && a.ext(
                cont,
            ).extend_def.generics.len != 0 {
                return zero;
            }
        }
        if fd.params.len == 0 && self.ran0.contains(&(m as u64 << 32 | fn_id as u64)) {
            return zero;
        }
        self.probe_reset(m);
        let binds = Vector::<ISub>::new();
        let bidx = self.body_of(m, fn_id, &binds, false);
        if bidx < 0 {
            self.failed = false;
            return zero;
        }
        self.lint_on = true;
        let bb = self.body_at(bidx);
        let args = Vector::<IVal>::new();
        // A probe is a lint: its cost has a fixed bound below the evaluation budget. A value it
        // computes is a constant's or a fold's own, which a smaller budget only fails to reach.
        let steps0 = self.max_steps;
        self.max_steps = steps0.min(IT_PROBE_STEPS);
        let _ = self.run(unsafe &*bb, &args);
        self.max_steps = steps0;
        self.lint_on = false;
        self.failed = false;
        if (it_trap_is_ub(self.trap_kind) || self.trap_kind == IT_TRAP_PANIC && self.trap_in_constfn) && self.trap_span.end > self.trap_span.start {
            return self.trap_span;
        }
        return zero;
    }

    fn probe_reset(self: &mut Self, m: ModuleId) {
        self.eval_reset(m);
        self.subst.truncate(0);
        self.sub_base = 0;
        let zero = tok::Span { start: 0, end: 0 };
        self.top_span = zero;
        self.trap_span = zero;
    }

    // Whether local `l` of `b` is a ghost local (`ghost let`) or has a ghost integer type (`int`/`nat`).
    const fn local_is_ghost(ast: &Ast, b: &ir::CoreBody, l: u32) bool {
        let ld = b.local(l);
        if ld.dkind == ir::LK_GHOST {
            return true;
        }
        let y = ast.type_at(ld.ty);
        return y.kind == TypeKind::TYPE_BUILTIN && (y.builtin() == BuiltinType::BT_INT || y.builtin() == BuiltinType::BT_NAT);
    }

    const fn op_is_ghost(ast: &Ast, b: &ir::CoreBody, oid: ir::OperandId) bool {
        if oid == ir::IR_NONE {
            return false;
        }
        let o = b.operand(oid);
        return (o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE) && Interp::local_is_ghost(ast, b, b.place(o.data).base);
    }

    // Whether contract site `s` in a callee body `b` reads a skipped ghost local, computes over
    // ghost integers (`int`/`nat`), or calls a `spec fn`/lemma (proved statically, not executable in CTFE).
    const fn site_has_ghost(self: &Self, b: &ir::CoreBody, s: ir::ContractSite) bool {
        if s.chain >= s.cont || s.cont as usize > b.blocks_len() {
            return false;
        }
        let ast = self.p().module_ast_const(b.module);
        for bi in s.chain..s.cont {
            let bb = b.block(bi);
            for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(si);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                if Interp::local_is_ghost(ast, b, b.place(st.place).base) {
                    return true;
                }
                let rv = b.rvalue(st.rvalue);
                if (rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST) && Interp::op_is_ghost(
                    ast,
                    b,
                    rv.a,
                ) {
                    return true;
                }
                if rv.kind == ir::RV_BINARY && (Interp::op_is_ghost(ast, b, rv.a) || Interp::op_is_ghost(ast, b, rv.b)) {
                    return true;
                }
                if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT) && Interp::local_is_ghost(
                    ast,
                    b,
                    b.place(rv.a).base,
                ) {
                    return true;
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_CALL {
                if t.callee.node != NODE_NONE {
                    let ca = self.p().module_ast_const(t.callee.module);
                    if ca.at_const(t.callee.node).kind == NodeKind::NODE_FUNCTION && ca.ext(t.callee.node).function.is_ghost() {
                        return true;
                    }
                }
                for ai in 0..t.args_len {
                    if Interp::op_is_ghost(ast, b, b.oper_arg((t.args_start + ai) as usize)) {
                        return true;
                    }
                }
            } else if (t.kind == ir::TM_ASSERT || t.kind == ir::TM_SWITCH) && Interp::op_is_ghost(ast, b, t.a) {
                return true;
            }
        }
        return false;
    }

    // Advance past a contract site starting at `blk` when the evaluator must skip it; in a callee of
    // `@prove_exhaustive` (`pa_on && in_run > 1`), also skip ghost-only clauses whose `ghost let`
    // bindings were skipped or whose spec/int expressions are proved statically.
    const fn past_contract_site(self: &Self, b: &ir::CoreBody, blk: ir::BlockId, all: bool) ir::BlockId {
        if all {
            return ir_ct::past_site(b, blk, true);
        }
        let callee_pa = self.pa_on && self.in_run > 1;
        for i in 0..b.contracts.len() {
            let s = b.contracts[i];
            if s.chain == blk && (ir::is_ghost_site(s.kind) || s.kind == CT_PANICS || s.kind == CT_DECREASES || callee_pa && self.site_has_ghost(
                b,
                s,
            )) {
                return s.cont;
            }
        }
        return blk;
    }

    // Record the assertion of block `blk` of `b` that failed, for `prove_run`: the first one, and not
    // one of a constant's evaluation, whose body does not outlive it.
    @cold
    const fn assert_failed(self: &mut Self, b: &ir::CoreBody, blk: u32, sp: tok::Span) {
        if self.pa_set || self.trap.len() != 0 || self.item_active.len() != 0 {
            return;
        }
        self.pa_set = true;
        self.pa_kind = PA_PLAIN;
        for i in 0..b.contracts.len() {
            if b.contracts[i].check == blk {
                self.pa_kind = b.contracts[i].kind;
                self.pa_clause = b.contracts[i].clause;
            }
        }
        self.pa_owner = b.owner;
        self.pa_depth = self.in_run;
        self.pa_span = sp;
        self.pa_top = self.top_span;
    }

    // Whether object `id` holds a by-reference argument of the prove run: the program may pass one
    // object for two of them, which the run never does.
    const fn pa_ref(self: &Self, id: u32) bool {
        for i in 0..self.pa_refs.len() {
            if self.pa_refs[i] == id {
                return true;
            }
        }
        return false;
    }

    // Whether a prove run meets a float operation that the build's fast-math flags let the optimizer
    // change (`bman::CG_FAST_MATH`): the run computes one IEEE value, the program may compute another.
    const fn fm_refused(self: &Self) bool {
        return self.pa_on && (self.p().cg & bman::CG_FAST_MATH) != 0;
    }

    /// `@prove_exhaustive`: run kept body `b` on `args` within `steps` steps; each argument `i` whose
    /// bit `refs` sets is passed as a shared reference to a new object that holds it. The outcome
    /// (`PR_*`); the `pa_*`, `trap*` or `unsup_*` fields describe a failure.
    pub(package) fn prove_run(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>, refs: u64, steps: u32) u8 {
        self.eng_enter();
        self.probe_reset(b.module);
        self.ffi = false;
        self.pa_set = false;
        self.pa_on = true;
        self.max_steps = steps;
        self.pa_refs.clear();
        let can_bc = b.locals_len() > 0 && b.locals_len() <= VM_MAX_LOCALS && b.blocks_len() != 0;
        let mut k = PR_TRAP;
        if can_bc {
            let bptr = b as *const ir::CoreBody;
            if self.pa_bc_body != bptr || self.pa_bc_owner.module != b.owner.module || self.pa_bc_owner.node != b.owner.node {
                self.pa_bc_body = bptr;
                self.pa_bc_owner = b.owner;
                self.pa_bc_prog = Some(Box::new(self.bc_compile(b, true)));
            }
            let pp: *mut vm::BcProg = switch &mut self.pa_bc_prog {
                Some(bx) => bx.deref_mut(),
                None => null,
            };
            let mut ran = false;
            if refs == 0 {
                let _ = self.bc_run(b, pp, args);
                ran = true;
            } else {
                let mut av = replace(&mut self.pa_args, Vector::<IVal>::new());
                av.clear();
                for i in 0..args.len() {
                    let v = *args.at(i);
                    if i < 64 && (refs >> i as u64 & 1) != 0 {
                        let id = self.obj_new(1);
                        if id == 0 {
                            break;
                        }
                        self.store(id, 0, v);
                        self.pa_refs.push(id);
                        av.push(iv_ptr(b.module, b.local((b.returns as usize + i) as u32).ty, id, 0));
                    } else {
                        av.push(v);
                    }
                }
                if av.len() == args.len() {
                    let _ = self.bc_run(b, pp, &av);
                    ran = true;
                }
                self.pa_args = av;
            }
            if !ran {
                self.pa_on = false;
                self.failed = false;
                self.eng_leave();
                return PR_TRAP;
            }
            if !self.failed {
                self.pa_on = false;
                self.eng_leave();
                return PR_OK;
            }
            if self.pa_set && self.pa_depth == 1 && self.pa_kind == CT_REQUIRES {
                self.pa_on = false;
                self.failed = false;
                self.eng_leave();
                return PR_ASSERT;
            }
            // Replay any actual failure (ensures/invariant/assert/trap/budget/refusal) on the
            // exact Core IR interpreter so spans, top_span, and diagnostics match bit-for-bit.
            self.probe_reset(b.module);
            self.ffi = false;
            self.pa_set = false;
            self.pa_on = true;
            self.max_steps = steps;
            self.pa_refs.clear();
        }
        let mut av = replace(&mut self.pa_args, Vector::<IVal>::new());
        av.clear();
        for i in 0..args.len() {
            let v = *args.at(i);
            if i < 64 && (refs >> i as u64 & 1) != 0 {
                let id = self.obj_new(1);
                if id == 0 {
                    break;
                }
                self.store(id, 0, v);
                self.pa_refs.push(id);
                av.push(iv_ptr(b.module, b.local((b.returns as usize + i) as u32).ty, id, 0));
            } else {
                av.push(v);
            }
        }
        if av.len() == args.len() {
            self.lint_on = true;
            let _ = self.run_interp(b, &av);
            self.lint_on = false;
            k = if !self.failed {
                PR_OK
            } else if self.pa_set {
                PR_ASSERT
            } else if self.trap_kind != IT_TRAP_NONE && self.trap_kind != IT_TRAP_UNSUPPORTED {
                PR_TRAP
            } else {
                PR_REFUSED
            };
        }
        self.pa_args = av;
        self.pa_on = false;
        self.failed = false;
        self.eng_leave();
        return k;
    }

    /// What a `prove_run` that ended PR_REFUSED could not evaluate, and where; nothing when no
    /// operation was recorded.
    pub(package) fn refused_text(self: &mut Self, out: &mut String) {
        if self.trap_kind == IT_TRAP_UNSUPPORTED && self.trap.len() != 0 {
            out.push_str(self.trap);
        } else if self.unsup_ticks == self.ticks && (self.unsup_rv != ir::IR_NONE as u8 || self.unsup_term != ir::IR_NONE as u8) {
            self.unsup_text(out);
        }
    }

    /// Run fn `fn_id` of module `m`, which takes no parameter and no generic argument, as a test: its
    /// trap kind (IT_TRAP_NONE when it returns) with `trap`, and in `trap_span` the top-frame statement
    /// that trapped. A call the interpreter cannot run ends it with no trap and `failed` set.
    pub(package) fn probe_test(self: &mut Self, m: ModuleId, fn_id: NodeId) u8 {
        self.eng_enter();
        self.probe_reset(m);
        self.ffi = false;
        let binds = Vector::<ISub>::new();
        let bidx = self.body_of(m, fn_id, &binds, false);
        let mut k = IT_TRAP_UNSUPPORTED;
        if bidx >= 0 {
            self.lint_on = true;
            let bb = self.body_at(bidx);
            let args = Vector::<IVal>::new();
            let _ = self.run(unsafe &*bb, &args);
            self.lint_on = false;
            k = self.trap_kind;
            if self.failed && k == IT_TRAP_NONE {
                k = IT_TRAP_UNSUPPORTED;
            }
        }
        self.failed = false;
        self.eng_leave();
        return k;
    }

    // ---- effect summary (fx) ----------------------------------------------------------------------
    // Lazy, memoized, per-function CTFE-eligibility verdicts. FX_NO implies the interpreter would fail. The
    // shallow scan covers the body's leading straight-line statements; deep mode recurses into
    // if/match/defer/loops so FX_YES means every path is provably evaluable.

    // The verdict tables hold two rows per module: the module arena's functions, then the body
    // arena's closures (a closure's tagged id indexes the second row by its arena index).
    const fn fx_slot(self: &Self, m: ModuleId, id: NodeId, deep: bool) u8 {
        let tbl = if deep {
            &self.fxd
        } else {
            &self.fx
        };
        let row = fx_row(m, id);
        if row >= tbl.len() {
            return FX_UNKNOWN;
        }
        let inner = tbl.at(row);
        let k = (id & NODE_BODY_MASK) as usize;
        if k >= inner.len() {
            return FX_UNKNOWN;
        }
        return inner[k];
    }

    fn fx_set(self: &mut Self, m: ModuleId, id: NodeId, v: u8, deep: bool) {
        let tbl = if deep {
            &mut self.fxd
        } else {
            &mut self.fx
        };
        let row = fx_row(m, id);
        while tbl.len() <= row {
            tbl.push(Vector::<u8>::new());
        }
        let inner = &mut tbl[row];
        let k = (id & NODE_BODY_MASK) as usize;
        while inner.len() <= k {
            inner.push(FX_UNKNOWN);
        }
        inner.set(k, v);
    }

    // Deep mode never records a reason: its NO is any-path (the site may be conditional), so it
    // must not surface as a def-site 'const fn' diagnostic.
    @cold
    fn fx_disq(self: &mut Self, m: ModuleId, owner: NodeId, site: NodeId, why: str<'static>, deep: bool) u8 {
        let key = m as u64 << 32 | owner as u64;
        if !deep && !self.fx_no.contains_key(&key) {
            self.fx_no.insert(key, FxNo { site: site, why: why });
        }
        return FX_NO;
    }

    fn fx_get_in(self: &mut Self, m: ModuleId, fn_id: NodeId, deep: bool) u8 {
        let cur = self.fx_slot(m, fn_id, deep);
        if cur != FX_UNKNOWN {
            return cur;
        }
        if self.fx_depth >= 128 {
            return FX_MAYBE; // not memoized: a cap-dependent verdict must not stick
        }
        self.fx_set(m, fn_id, FX_ONSTACK, deep);
        self.fx_depth += 1;
        let v = self.fx_scan_fn(m, fn_id, deep);
        self.fx_depth -= 1;
        self.fx_set(m, fn_id, v, deep);
        return v;
    }

    /// Re-scan instead of trusting the memo: the def-site `const fn` check runs AFTER the body has
    /// typechecked (type-based disqualifiers are invisible before), and overwrites any blind
    /// memoized verdict so later folds agree with it.
    pub(package) fn fn_recheck(self: &mut Self, m: ModuleId, fn_id: NodeId) u8 {
        self.eng_enter();
        let r = self.fn_recheck_g(m, fn_id);
        self.eng_leave();
        return r;
    }

    fn fn_recheck_g(self: &mut Self, m: ModuleId, fn_id: NodeId) u8 {
        self.fx_set(m, fn_id, FX_ONSTACK, false);
        self.fx_depth += 1;
        let v = self.fx_scan_fn(m, fn_id, false);
        self.fx_depth -= 1;
        self.fx_set(m, fn_id, v, false);
        return v;
    }

    /// The const-suggestion lint's surface: deep FX_YES = every path is provably CTFE-evaluable.
    pub(package) fn fn_const_suggest(self: &mut Self, m: ModuleId, fn_id: NodeId) bool {
        return self.fx_get_in(m, fn_id, true) == FX_YES;
    }

    /// The recorded disqualifying site for a shallow FX_NO, or null.
    pub(package) const fn fx_no_reason(self: &Self, m: ModuleId, fn_id: NodeId) *const FxNo {
        switch self.fx_no.get(&(m as u64 << 32 | fn_id as u64)) {
            Some(r) => {
                return r;
            },
            None => {},
        }
        return null;
    }

    fn fx_scan_fn(self: &mut Self, m: ModuleId, fn_id: NodeId, deep: bool) u8 {
        if !deep {
            // a re-scan's own first site replaces the one an earlier scan recorded
            let _ = self.fx_no.remove(&(m as u64 << 32 | fn_id as u64));
        }
        let a = self.p().module_ast_const(m);
        if a.nodes.len() == 0 || a.at_const(fn_id).kind != NodeKind::NODE_FUNCTION {
            return FX_MAYBE;
        }
        let fd = a.ext(fn_id).function;
        if fd.is_intrinsic() {
            switch a.attr_ref(fn_id, AttrKind::ATTR_INTRINSIC) {
                Some(at) => {
                    let src = self.p().source_of(m as usize);
                    let k = ir::simd_intrinsic(src.slice(at.str_span.start as usize, at.str_span.end as usize));
                    let c = (k & 255) as u8;
                    if k >> 8 == ir::SI_SIMD && c >= ir::SIMD_APPROX_MIN && c <= ir::SIMD_APPROX_SWIZZLE {
                        return self.fx_disq(m, fn_id, fn_id, "calls a std::simd::approx operation", deep);
                    }
                },
                None => {},
            }
        }
        if fd.body == NODE_NONE {
            return FX_MAYBE; // externs are classified at their call sites; bodyless may re-dispatch
        }
        if !self.body_avail(m, fd.body) {
            return FX_MAYBE;
        }
        if fd.is_variadic() {
            return self.fx_disq(m, fn_id, fn_id, "is variadic", deep);
        }
        return self.fx_scan_stmts(m, fn_id, fd.body, 0, deep);
    }

    fn fx_scan_stmts(self: &mut Self, m: ModuleId, owner: NodeId, block: NodeId, depth: u32, deep: bool) u8 {
        let a = self.p().module_ast_const(m);
        if depth > 64 || a.at_const(block).kind != NodeKind::NODE_BLOCK {
            return FX_MAYBE;
        }
        let stmts = a.at_const(block).as_data.block.statements;
        let mut acc = FX_YES;
        for i in 0..stmts.len {
            let sid = a.list(stmts)[i as usize];
            let k = a.at_const(sid).kind;
            let mut st = FX_YES;
            if k == NodeKind::NODE_EXPRESSION_STATEMENT {
                st = self.fx_scan_expr(m, owner, a.at_const(sid).as_data.single.value, depth + 1, deep);
            } else if k == NodeKind::NODE_LET {
                let v = a.at_const(sid).as_data.let_stmt.value;
                if v != NODE_NONE {
                    st = self.fx_scan_expr(m, owner, v, depth + 1, deep);
                }
            } else if k == NodeKind::NODE_RETURN {
                let values = a.at_const(sid).as_data.return_stmt.values;
                if deep && values.len > 8 {
                    return fx_meet(acc, FX_MAYBE); // multi-returns cap at 8
                }
                for j in 0..values.len {
                    st = fx_meet(st, self.fx_scan_expr(m, owner, a.list(values)[j as usize], depth + 1, deep));
                }
                return fx_meet(acc, st); // nothing executes after a spine return
            } else if k == NodeKind::NODE_BLOCK {
                st = self.fx_scan_stmts(m, owner, sid, depth + 1, deep);
            } else if k == NodeKind::NODE_STATIC_ASSERT {
                continue;
            } else if deep && (k == NodeKind::NODE_IF || k == NodeKind::NODE_MATCH) {
                st = self.fx_scan_expr(m, owner, sid, depth + 1, true);
            } else if k == NodeKind::NODE_ASM {
                return FX_NO; // inline assembly is never compile-time evaluable
            } else if deep && k == NodeKind::NODE_DEFER {
                st = self.fx_scan_body(m, owner, a.at_const(sid).as_data.single.value, depth + 1);
            } else if deep && (k == NodeKind::NODE_WHILE || k == NodeKind::NODE_FOR || k == NodeKind::NODE_INLINE_FOR) {
                st = self.fx_scan_loop(m, owner, sid, depth + 1);
            } else if deep && (k == NodeKind::NODE_BREAK || k == NodeKind::NODE_CONTINUE) {
                // nothing executes after a jump
                return fx_meet(acc, self.fx_scan_expr(m, owner, a.at_const(sid).as_data.flow.value, depth + 1, true));
            } else {
                return fx_meet(acc, FX_MAYBE); // control flow: the spine ends here
            }
            acc = fx_meet(acc, st);
            if acc == FX_NO {
                return FX_NO;
            }
        }
        return acc;
    }

    fn fx_scan_body(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32) u8 {
        if id == NODE_NONE {
            return FX_YES;
        }
        if self.p().module_ast_const(m).at_const(id).kind == NodeKind::NODE_BLOCK {
            return self.fx_scan_stmts(m, owner, id, depth, true);
        }
        return self.fx_scan_expr(m, owner, id, depth, true);
    }

    // Deep: the condition or iterable, the body, and the `next` call of a `for` over the iterator
    // protocol. A loop that never ends is no disqualifier: the step budget bounds it.
    fn fx_scan_loop(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32) u8 {
        let a = self.p().module_ast_const(m);
        let n = a.at_const(id);
        if n.kind == NodeKind::NODE_WHILE {
            let c = self.fx_scan_expr(m, owner, n.as_data.while_stmt.condition, depth + 1, true);
            if c == FX_NO {
                return FX_NO;
            }
            return fx_meet(c, self.fx_scan_body(m, owner, n.as_data.while_stmt.body, depth + 1));
        }
        let d = a.ext_for(id);
        let mut acc = self.fx_scan_expr(m, owner, d.iterable, depth + 1, true);
        if acc == FX_NO {
            return FX_NO;
        }
        // Mirrors Lowerer::lower_for: a range, the `next` the checker selected, else an index loop.
        if a.at_const(d.iterable).kind != NodeKind::NODE_RANGE {
            switch a.call_info_of(id) {
                Some(ci) => {
                    let nd = DefId { module: irl::ci_module(ci), node: irl::ci_decl(ci) };
                    acc = self.fx_scan_callee(m, owner, id, nd, acc, true);
                    if acc == FX_NO {
                        return FX_NO;
                    }
                },
                None => {
                    let t = self.tof(m, a, d.iterable);
                    if t == TYPE_NONE || a.type_at(t).kind != TypeKind::TYPE_ARRAY && a.type_at(t).kind != TypeKind::TYPE_SLICE {
                        return FX_MAYBE; // a Range value or another sequence: unmodeled
                    }
                },
            }
        }
        return fx_meet(acc, self.fx_scan_body(m, owner, d.body, depth + 1));
    }

    fn fx_scan_match(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32) u8 {
        let a = self.p().module_ast_const(m);
        let mut acc = self.fx_scan_expr(m, owner, a.at_const(id).as_data.match_expr.value, depth + 1, true);
        let arms = a.at_const(id).as_data.match_expr.arms;
        for i in 0..arms.len {
            if acc != FX_YES {
                return acc;
            }
            let arm = a.at_const(a.list(arms)[i as usize]).as_data.match_arm;
            acc = fx_meet(acc, self.fx_scan_pat(m, arm.pattern, depth + 1));
            if arm.guard != NODE_NONE {
                acc = fx_meet(acc, self.fx_scan_expr(m, owner, arm.guard, depth + 1, true));
            }
            acc = fx_meet(acc, self.fx_scan_body(m, owner, arm.body, depth + 1));
        }
        return acc;
    }

    // Would pat_match handle this pattern? Literals/range endpoints must be integer-classed.
    fn fx_pat_lit_ok(self: &Self, m: ModuleId, vn: NodeId) bool {
        let a = self.p().module_ast_const(m);
        let mut b = BuiltinType::BT_COUNT;
        let _ = self.bt_of(m, self.tof(m, a, vn), &mut b);
        return b != BuiltinType::BT_COUNT && (bt_signed(b) || bt_unsigned(b) || b == BuiltinType::BT_BOOL);
    }

    fn fx_scan_pat(self: &mut Self, m: ModuleId, pid: NodeId, depth: u32) u8 {
        if depth > 64 {
            return FX_MAYBE;
        }
        let a = self.p().module_ast_const(m);
        let n = a.at_const(pid);
        switch n.kind {
            NODE_PATTERN_WILDCARD => {
                return FX_YES;
            },
            NODE_PATTERN_LITERAL => {
                if self.fx_pat_lit_ok(m, n.as_data.single.value) {
                    return FX_YES;
                }
            },
            NODE_PATTERN_RANGE => {
                let sn = n.as_data.pattern_range.start;
                let en = n.as_data.pattern_range.end;
                let mut ok = true;
                if sn != NODE_NONE {
                    ok = self.fx_scan_pat(m, sn, depth + 1) == FX_YES;
                }
                if ok && en != NODE_NONE {
                    ok = self.fx_scan_pat(m, en, depth + 1) == FX_YES;
                }
                if ok {
                    return FX_YES;
                }
            },
            NODE_PATTERN_FIELD => {
                let children = n.as_data.pattern.children;
                if n.as_data.pattern.name == NODE_NONE || children.len != 1 {
                    return FX_MAYBE;
                }
                let child = a.list(children)[0];
                if a.at_const(child).kind == NodeKind::NODE_IDENTIFIER {
                    return FX_YES; // a bare binding, not a sub-pattern
                }
                return self.fx_scan_pat(m, child, depth + 1);
            },
            NODE_PATTERN_SLICE | NODE_PATTERN_REST => {
                return FX_MAYBE;
            },
            NODE_PATTERN_NAME | NODE_PATTERN_OR | NODE_PATTERN_TUPLE | NODE_PATTERN_STRUCT => {
                // tuple/struct patterns match through pat_match only as enum-variant payloads; a
                // paren-group tuple (no name, one child) passes through
                if n.kind == NodeKind::NODE_PATTERN_TUPLE || n.kind == NodeKind::NODE_PATTERN_STRUCT {
                    let pname = n.as_data.pattern.name;
                    if pname == NODE_NONE {
                        if n.kind == NodeKind::NODE_PATTERN_STRUCT || n.as_data.pattern.children.len != 1 {
                            return FX_MAYBE;
                        }
                    } else {
                        let d = a.resolution_def(pname);
                        if d.node == NODE_NONE || self.p().module_ast_const(d.module).at_const(d.node).kind != NodeKind::NODE_VARIANT {
                            return FX_MAYBE;
                        }
                        if n.kind == NodeKind::NODE_PATTERN_STRUCT && !unsafe self.p().module_ast_const(d.module).at_const(
                            d.node,
                        ).as_data.variant.struct_payload {
                            return FX_MAYBE;
                        }
                    }
                }
                let children = n.as_data.pattern.children;
                for i in 0..children.len {
                    if self.fx_scan_pat(m, a.list(children)[i as usize], depth + 1) != FX_YES {
                        return FX_MAYBE;
                    }
                }
                return FX_YES;
            },
            _ => {},
        }
        return FX_MAYBE;
    }

    fn fx_scan_expr(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32, deep: bool) u8 {
        if id == NODE_NONE {
            return FX_YES;
        }
        if depth > 64 {
            return FX_MAYBE;
        }
        let a = self.p().module_ast_const(m);
        if self.ty_no_const(m, self.tof(m, a, id), 0) {
            return self.fx_disq(m, owner, id, "uses a '@no_const' type", deep);
        }
        let n = a.at_const(id);
        switch n.kind {
            NODE_LITERAL | NODE_SIZEOF | NODE_ALIGNOF => {
                return FX_YES;
            },
            NODE_IDENTIFIER => {
                let d = a.resolution_def(id);
                if d.node != NODE_NONE && self.p().module_ast_const(d.module).at_const(d.node).kind == NodeKind::NODE_CONST && unsafe self.p().module_ast_const(
                    d.module,
                ).at_const(d.node).as_data.const_def.is_static_mut {
                    return self.fx_disq(m, owner, id, "accesses a 'static mut'", deep);
                }
                return FX_YES;
            },
            NODE_MEMBER => {
                if n.as_member().path {
                    let d = a.resolution_def(id);
                    if d.node != NODE_NONE && self.p().module_ast_const(d.module).at_const(d.node).kind == NodeKind::NODE_CONST && unsafe self.p().module_ast_const(
                        d.module,
                    ).at_const(d.node).as_data.const_def.is_static_mut {
                        return self.fx_disq(m, owner, id, "accesses a 'static mut'", deep);
                    }
                    return FX_YES;
                }
                return self.fx_scan_expr(m, owner, n.as_data.member.object, depth + 1, deep);
            },
            NODE_UNARY => {
                let operand = n.as_data.unary.operand;
                if a.at_const(operand).kind == NodeKind::NODE_BLOCK {
                    return self.fx_scan_stmts(m, owner, operand, depth + 1, deep);
                }
                return self.fx_scan_expr(m, owner, operand, depth + 1, deep);
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                let l = self.fx_scan_expr(m, owner, n.as_data.binary.left, depth + 1, deep);
                if l == FX_NO {
                    return FX_NO;
                }
                return fx_meet(l, self.fx_scan_expr(m, owner, n.as_data.binary.right, depth + 1, deep));
            },
            NODE_CAST => {
                return self.fx_scan_expr(m, owner, n.as_data.cast.expression, depth + 1, deep);
            },
            NODE_INDEX => {
                let o = self.fx_scan_expr(m, owner, n.as_data.index.object, depth + 1, deep);
                if o == FX_NO {
                    return FX_NO;
                }
                return fx_meet(o, self.fx_scan_expr(m, owner, n.as_data.index.index, depth + 1, deep));
            },
            NODE_STRUCT_INITIALIZER => {
                // Resolution-based (types may not exist yet at the def-site check): constructing a
                // '@no_const' type is certain failure on every path that reaches it.
                let tn = n.as_data.struct_initializer.ty;
                let mut vd = a.resolution_def(tn);
                if vd.node == NODE_NONE {
                    vd = DefId { module: m, node: a.resolution(tn) };
                }
                if vd.node != NODE_NONE && self.has_attr(vd.module, vd.node, AttrKind::ATTR_NO_CONST) {
                    return self.fx_disq(m, owner, id, "constructs a '@no_const' value", deep);
                }
                let fields = n.as_data.struct_initializer.fields;
                let mut acc = FX_YES;
                for i in 0..fields.len {
                    let fid = a.list(fields)[i as usize];
                    if a.at_const(fid).kind == NodeKind::NODE_FIELD_INITIALIZER {
                        acc = fx_meet(
                            acc,
                            self.fx_scan_expr(
                                m,
                                owner,
                                a.at_const(fid).as_data.field_initializer.value,
                                depth + 1,
                                deep,
                            ),
                        );
                    }
                    if acc == FX_NO {
                        return FX_NO;
                    }
                }
                if n.as_data.struct_initializer.base != NODE_NONE {
                    acc = fx_meet(acc, self.fx_scan_expr(m, owner, n.as_data.struct_initializer.base, depth + 1, deep));
                }
                return acc;
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                let elements = n.as_data.array_literal.elements;
                let mut acc = FX_YES;
                for i in 0..elements.len {
                    acc = fx_meet(acc, self.fx_scan_expr(m, owner, a.list(elements)[i as usize], depth + 1, deep));
                    if acc == FX_NO {
                        return FX_NO;
                    }
                }
                return acc;
            },
            NODE_RANGE => {
                let st = self.fx_scan_expr(m, owner, n.as_data.pattern_range.start, depth + 1, deep);
                if st == FX_NO {
                    return FX_NO;
                }
                return fx_meet(st, self.fx_scan_expr(m, owner, n.as_data.pattern_range.end, depth + 1, deep));
            },
            NODE_BLOCK => {
                return self.fx_scan_stmts(m, owner, id, depth + 1, deep);
            },
            NODE_CALL => {
                return self.fx_scan_call(m, owner, id, depth, deep);
            },
            NODE_IF => {
                if deep {
                    let c = self.fx_scan_expr(m, owner, n.as_data.if_stmt.condition, depth + 1, true);
                    if c == FX_NO {
                        return FX_NO;
                    }
                    let t = fx_meet(c, self.fx_scan_body(m, owner, n.as_data.if_stmt.then_branch, depth + 1));
                    if t == FX_NO {
                        return FX_NO;
                    }
                    return fx_meet(t, self.fx_scan_body(m, owner, n.as_data.if_stmt.else_branch, depth + 1));
                }
            },
            NODE_MATCH => {
                if deep {
                    return self.fx_scan_match(m, owner, id, depth);
                }
            },
            _ => {},
        }
        return FX_MAYBE; // if/match/closures and anything unmodeled: conditional or unknown
    }

    // One of the runtime's bit counts.
    const fn bits_name(self: &Self, fm: ModuleId, nm: tok::Span) bool {
        return self.span_is(fm, nm, "sc_ctz64") || self.span_is(fm, nm, "sc_clz64") || self.span_is(
            fm,
            nm,
            "sc_popcount64",
        );
    }

    // The runtime's wrapping-arithmetic names (`sc_w*64`, `sc_mulo_*64`).
    const fn wrap_name(self: &Self, fm: ModuleId, nm: tok::Span) bool {
        for n in [
            "sc_wadd64",
            "sc_wsub64",
            "sc_wmul64",
            "sc_wshl64",
            "sc_wshr64",
            "sc_wsar64",
            "sc_mulo_u64",
            "sc_mulo_i64",
        ] {
            if self.span_is(fm, nm, n) {
                return true;
            }
        }
        return false;
    }

    // Does the intercept model this extern name? Heap/trap/Int<N>/bit-count/wrapping names, then libm by
    // (suffix-stripped) name probe.
    const fn intercept_name(self: &Self, fm: ModuleId, nm: tok::Span) bool {
        if self.span_is(fm, nm, "malloc") || self.span_is(fm, nm, "sc_lk_malloc_idx") || self.span_is(fm, nm, "realloc") || self.span_is(
            fm,
            nm,
            "free",
        ) || self.span_is(fm, nm, "sc_lk_free_sized") || self.span_is(fm, nm, "memset") || self.span_is(
            fm,
            nm,
            "memcpy",
        ) || self.span_is(fm, nm, "memmove") || self.span_is(fm, nm, "memcmp") || self.span_is(fm, nm, "abort") || self.span_is(
            fm,
            nm,
            "__sc_panic_str",
        ) || self.span_is(fm, nm, "__sc_panic_str2") || self.span_is(fm, nm, "__sc_panic") || self.span_is(
            fm,
            nm,
            "sc_int_overflow",
        ) || self.span_is(fm, nm, "sc_int_div_zero") || self.span_is(fm, nm, "sc_int_div_overflow") || self.span_is(
            fm,
            nm,
            "sc_has_i128",
        ) || self.span_is(fm, nm, "sc_has_f16") || self.bits_name(fm, nm) || self.wrap_name(fm, nm) {
            return true;
        }
        let mut f32suf = false;
        let name = self.libm_name(fm, nm, &mut f32suf);
        if name.len() == 0 {
            return false;
        }
        if name == "fma" {
            return true;
        }
        return libm1(name, 0.0).ok || libm2(name, 0.0, 0.0).ok;
    }

    // The enum declaring member `vd` of module `vm` (NODE_NONE = none) and `vd`'s position in
    // it (mirrors the payload-enum tag; -1 = none).
    const fn variant_enum(self: &Self, vm: ModuleId, vd: NodeId, pos: &mut i32) NodeId {
        let mut p64: i64 = 0;
        let en = self.p().variant_enum(DefId { module: vm, node: vd }, &mut p64);
        *pos = p64 as i32;
        return en;
    }

    fn fx_scan_call(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32, deep: bool) u8 {
        let a = self.p().module_ast_const(m);
        let mut callee = a.at_const(id).as_data.call.callee;
        if a.at_const(callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            callee = a.at_const(callee).as_data.specialization.expression;
        }
        let ck = a.at_const(callee).kind;
        let call_args = a.at_const(id).as_data.call.args;
        let mut acc = FX_YES;
        for i in 0..call_args.len {
            acc = fx_meet(acc, self.fx_scan_expr(m, owner, a.list(call_args)[i as usize], depth + 1, deep));
            if acc == FX_NO {
                return FX_NO;
            }
        }
        if deep && call_args.len > 7 {
            acc = FX_MAYBE; // calls cap at 8 slots (receiver + args)
        }
        let mut is_path = ck == NodeKind::NODE_IDENTIFIER;
        if ck == NodeKind::NODE_MEMBER && a.at_const(callee).as_member().path {
            is_path = true;
        }
        if !is_path {
            if ck != NodeKind::NODE_MEMBER {
                return FX_MAYBE; // calling a call/index/closure expression: unresolvable statically
            }
            let o = self.fx_scan_expr(m, owner, a.at_const(callee).as_data.member.object, depth + 1, deep);
            if o == FX_NO {
                return FX_NO;
            }
            acc = fx_meet(acc, o);
            if !deep {
                return FX_MAYBE; // method dispatch: past the shallow spine
            }
        }
        let mut fd = a.resolution_def(callee);
        if fd.node == NODE_NONE && ck == NodeKind::NODE_MEMBER {
            fd = a.resolution_def(a.at_const(callee).as_data.member.member);
        }
        if fd.node == NODE_NONE && ck == NodeKind::NODE_IDENTIFIER {
            fd = DefId { module: m, node: a.resolution(callee) };
        }
        if fd.node == NODE_NONE {
            return FX_MAYBE;
        }
        return self.fx_scan_callee(m, owner, id, fd, acc, deep);
    }

    // The verdict of a call at `id` to `fd`, whose arguments and receiver scanned to `acc`.
    fn fx_scan_callee(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, fd: DefId, acc: u8, deep: bool) u8 {
        let fa = self.p().module_ast_const(fd.module);
        let dk = fa.at_const(fd.node).kind;
        if dk == NodeKind::NODE_VARIANT {
            if deep {
                // mirror the payload-constructor gates (untagged/user-Free enums bail)
                let mut vp: i32 = 0;
                let ed = self.variant_enum(fd.module, fd.node, &mut vp);
                if vp < 0 || !self.p().module_ast_const(fd.module).enum_has_payload(ed) || self.user_free(fd.module, ed) {
                    return fx_meet(acc, FX_MAYBE);
                }
            }
            return acc; // enum constructor: args already scanned
        }
        if dk != NodeKind::NODE_FUNCTION {
            return FX_MAYBE; // fn value bound to a const/local
        }
        let cfd = fa.ext(fd.node).function;
        if cfd.is_extern() && cfd.body == NODE_NONE {
            let nm = fa.at_const(cfd.name).as_data.name.text;
            if self.intercept_name(fd.module, nm) {
                return acc;
            }
            return self.fx_disq(m, owner, id, "calls an extern function", deep);
        }
        if cfd.is_variadic() {
            return self.fx_disq(m, owner, id, "calls a variadic function", deep);
        }
        if cfd.body == NODE_NONE {
            return FX_MAYBE; // interface requirement: dispatch may substitute a concrete method
        }
        if deep {
            let mut cont2 = NODE_NONE;
            if self.container_of(fd.module, fd.node, &mut cont2) == 2 {
                return fx_meet(acc, FX_MAYBE); // interface default body: dispatch may substitute
            }
            if fa.build_gated(fd.node) {
                return fx_meet(acc, FX_MAYBE); // another build calls another variant, or none
            }
        }
        let cv = self.fx_get_in(fd.module, fd.node, deep);
        if cv == FX_NO {
            return self.fx_disq(m, owner, id, "calls a function that cannot be evaluated at compile time", deep);
        }
        if cv == FX_ONSTACK {
            if deep {
                return fx_meet(acc, FX_MAYBE); // recursion: budgets make folds input-dependent
            }
            return acc; // gray edge: neutral (recursion is legal)
        }
        return fx_meet(acc, cv);
    }

    pub(package) const fn trap_get(self: &Self) str {
        return self.trap;
    }

    /// Whether the trap was set inside a referenced constant, not the evaluated root itself.
    pub(package) const fn trap_in_item(self: &Self) bool {
        return self.trap_depth != 0;
    }

    pub(package) const fn trap_kind_get(self: &Self) u8 {
        return self.trap_kind;
    }

    /// The current trap with its call stack and step count: "<msg> (call stack: outer -> ... ->
    /// inner; steps: N/limit)"; a frameless budget trap names the widening flags instead.
    pub(package) fn trap_detail(self: &mut Self) str {
        self.dbuf.clear();
        self.dbuf.push_str(self.trap);
        let nf = self.trap_nframes as u32;
        if nf != 0 {
            let mut st = String::new();
            self.trap_frames(0, &mut st);
            self.dbuf.push_str(" (call stack: ");
            self.dbuf.push_str(&st);
            self.dbuf.push_str("; steps: ");
            self.dbuf.push_u64(self.trap_steps);
            self.dbuf.push_str("/");
            self.dbuf.push_u64(self.max_steps);
            self.dbuf.push_str(")");
        } else if self.trap_kind == IT_TRAP_BUDGET_STEPS || self.trap_kind == IT_TRAP_BUDGET_MEMORY {
            self.dbuf.push_str(" (steps: ");
            self.dbuf.push_u64(self.trap_steps);
            self.dbuf.push_str("/");
            self.dbuf.push_u64(self.max_steps);
            self.dbuf.push_str("; see --const-eval-steps/--const-eval-memory)");
        }
        return self.dbuf.as_str();
    }

    /// The calls the last trap happened in, outermost first (the last 8), but the `inner` innermost:
    /// `f -> g`; nothing for a trap in the body the evaluation ran.
    pub(package) fn trap_frames(self: &Self, inner: u32, out: &mut String) {
        let nf = pick(self.trap_nframes as u32 > inner, self.trap_nframes as u32 - inner, 0);
        let mut show = nf;
        if show > 8 {
            show = 8;
            out.push_str("... -> ");
        }
        let mut i = nf - show;
        while i < nf {
            if i != nf - show {
                out.push_str(" -> ");
            }
            let fv = self.trap_stack[i as usize];
            let a = self.p().module_ast_const(fv.module);
            // A body-arena frame is a closure, whose syntax may already be released.
            if !Ast::in_body(fv.node) && a.at_const(fv.node).kind == NodeKind::NODE_FUNCTION {
                let nm = a.at_const(a.ext_name(fv.node)).as_data.name.text;
                out.push_str(self.src_of(fv.module).slice(nm.start as usize, nm.end as usize));
            } else {
                out.push_str("<closure>");
            }
            i += 1;
        }
    }

    fn record_fold_err(self: &mut Self, m: ModuleId, id: NodeId) {
        // dedupe: emission probes the same failing node more than once
        let key = m as u64 << 32 | id as u64;
        if self.fold_seen.contains(&key) {
            return;
        }
        self.fold_seen.insert(key);
        let detail = self.trap_detail();
        let mut d = String::new();
        d.push_str(detail);
        let sp = self.p().module_ast_const(m).at_const(id).span;
        self.fold_errs.push(IFoldErr { m: m, id: id, span: sp, kind: self.trap_kind, detail: d });
    }

    /// Fold expression `id` of module `m` to a scalar; IV_NONE = not compile-time evaluable
    /// (retryable unless a trap is set). Mirrors the established evaluator's memo protocol:
    /// scalar successes store, non-scalar successes store a positive fact, in-flight re-entry
    /// is a cyclic constant dependency.

    // A node's checked type under the reader's visibility: TYPE_NONE for an item the reader
    // cannot see, whatever a worker has done with it.
    fn tof(self: &Self, m: ModuleId, a: &Ast, n: NodeId) TypeId {
        if !self.visible_node(m, n) {
            return TYPE_NONE;
        }
        let _ = self.p().module_ast_const(m); // the module's write lock in a parallel type check
        return a.type_of(n);
    }

    fn etok() usize {
        let c = (unsafe sc_runtime::sc_rt_tls_get()) as usize;
        if c == 0 {
            return 1;
        }
        return c;
    }

    /// Public bracket for callers that must read trap state coherently with their own evaluation
    /// (the trap fields describe the LAST evaluation; another task's eval must not run between).
    /// Reentrant: nested facade entries under a held bracket are free.
    pub(package) fn eng_lock(self: &mut Self) {
        self.eng_enter();
    }

    pub(package) fn eng_unlock(self: &mut Self) {
        self.eng_leave();
    }

    @noinline
    fn elock_enter_slow(self: &mut Self) {
        let state = self.elock_state.get();
        loop {
            let s = unsafe atomic::load_u64(state, 0);
            if (s & 1) == 0 {
                if unsafe atomic::cas_u64(state, s, s | 1, true, 1, 0) {
                    return;
                }
                continue;
            }
            if unsafe atomic::cas_u64(state, s, s + 2, true, 0, 0) {
                self.elock_sem.acquire_masked();
            }
        }
    }

    @noinline
    fn elock_leave_slow(self: &mut Self) {
        let state = self.elock_state.get();
        loop {
            let s = unsafe atomic::load_u64(state, 0);
            if s == 1 {
                if unsafe atomic::cas_u64(state, 1, 0, true, 2, 0) {
                    return;
                }
                continue;
            }
            if unsafe atomic::cas_u64(state, s, s - 3, true, 2, 0) {
                self.elock_sem.release();
                return;
            }
        }
    }

    fn eng_enter(self: &mut Self) {
        if !self.elock_on {
            return;
        }
        let tok = Interp::etok();
        // the fast-path owner read is atomic: it can only equal `tok` when THIS task stored it
        if unsafe atomic::load_usize(&self.elock_owner, 0) == tok {
            self.elock_depth += 1;
            return;
        }
        let pm = unsafe &*self.pkg;
        let own = if pm.wl_on {
            pm.wl_eng_begin()
        } else {
            -1
        };
        if !unsafe atomic::cas_u64(self.elock_state.get(), 0, 1, false, 1, 0) {
            self.elock_enter_slow();
        }
        unsafe atomic::store_usize(&mut self.elock_owner, tok, 0);
        self.elock_depth = 1;
        self.wl_own = own;
        if pm.wl_on {
            pm.wl_eng_hold();
        }
    }

    fn eng_leave(self: &mut Self) {
        if !self.elock_on {
            return;
        }
        self.elock_depth -= 1;
        if self.elock_depth == 0 {
            let pm = unsafe &*self.pkg;
            let own = self.wl_own;
            if pm.wl_on {
                pm.wl_eng_end();
            }
            unsafe atomic::store_usize(&mut self.elock_owner, 0, 0);
            if !unsafe atomic::cas_u64(self.elock_state.get(), 1, 0, false, 2, 0) {
                self.elock_leave_slow();
            }
            if own >= 0 {
                unsafe (*pm.modules[own as usize].ast.get()).wl_enter();
            }
        }
    }

    pub(package) fn eval(self: &mut Self, m: ModuleId, id: NodeId) IVal {
        self.eng_enter();
        let r = self.eval_g(m, id);
        self.eng_leave();
        return r;
    }

    /// Is THIS task inside one of its own engine evaluations? A lowering the engine drives must not
    /// fold a call again (the live evaluation's state would be overwritten); another task's live
    /// evaluation is NOT a reason to skip (the facade serializes on entry), or folds would depend on
    /// scheduling.
    pub(package) fn folding_self(self: &Self) bool {
        if self.elock_on && unsafe atomic::load_usize(&self.elock_owner, 0) != Interp::etok() {
            return false;
        }
        return self.in_run != 0 || self.ev_depth != 0;
    }

    /// Suppress fold-error recording across a speculative evaluation (a `const fn` call's fold, which
    /// leaves the call to run when it fails): a method so the counter update serializes with the engine
    /// under parallel stages.
    pub(package) fn pause_folds(self: &mut Self) {
        self.eng_enter();
        self.record_pause += 1;
        self.eng_leave();
    }

    pub(package) fn resume_folds(self: &mut Self) {
        self.eng_enter();
        self.record_pause -= 1;
        self.eng_leave();
    }

    /// The value of expression `id` of module `m`, evaluated as a constant is, as its scalar leaves in
    /// depth-first member order (a `str` is one LF_BYTES leaf over `bytes`): false when it does not
    /// evaluate or holds anything else (a pointer, a function, a payload enum, a union, a heap block),
    /// or more than FOLD_LEAVES leaves. The caller is in none of its own evaluations (`folding_self`).
    /// A result is kept: every lowering pass of a body asks for it again.
    pub(package) fn eval_leaves(
        self: &mut Self,
        m: ModuleId,
        id: NodeId,
        out: &mut Vector<Leaf>,
        bytes: &mut Vector<u8>,
    ) bool {
        self.eng_enter();
        let key = m as u64 << 32 | id as u64;
        if self.fold_memo.contains_key(&key) {
            self.note_deps(key);
        }
        switch self.fold_memo.get(&key) {
            Some(i) => {
                let ok = *i >= 0;
                if ok {
                    let r = self.fold_rows.at((*i) as usize);
                    out.extend_copy(&r.leaves);
                    bytes.extend_copy(&r.bytes);
                }
                self.eng_leave();
                return ok;
            },
            None => {},
        }
        self.eval_reset(m);
        let ik = self.init_of(key);
        let mk = self.rd_enter(key, ik != u64::MAX);
        self.ev_depth += 1;
        self.ndepth += 1;
        let v = self.run_root(m, id);
        self.ndepth -= 1;
        self.ev_depth -= 1;
        self.val_note(ik, v, !self.failed && v.kind != IV_NONE);
        self.rd_leave(key, mk);
        let mut r = FoldRow { leaves: Vector::<Leaf>::new(), bytes: Vector::<u8>::new() };
        let ok = !self.failed && !self.deferred && self.flatten(v, 0, &mut r);
        self.failed = false;
        if ok {
            out.extend_copy(&r.leaves);
            bytes.extend_copy(&r.bytes);
            self.fold_memo.insert(key, self.fold_rows.len() as i64);
            self.fold_rows.push(r);
        } else if !self.deferred {
            self.fold_memo.insert(key, -1);
        }
        self.eng_leave();
        return ok;
    }

    // Record an already-evaluated `NODE_CALL` result into `fold_memo` when it flattens cleanly, so
    // `Lowerer::fold_call` (`eval_leaves`) reuses it instead of re-evaluating the call during
    // lowering or `InstGraph::collect`.
    fn cache_fold(self: &mut Self, m: ModuleId, id: NodeId, key: u64, v: IVal) {
        if self.item_unseen || self.used_has_probe || self.fold_memo.contains_key(&key) {
            return;
        }
        let a = self.p().module_ast_const(m);
        if !a.valid(id) || a.at_const(id).kind != NodeKind::NODE_CALL || !self.visible_node(m, id) {
            return;
        }
        let mut r = FoldRow { leaves: Vector::<Leaf>::new(), bytes: Vector::<u8>::new() };
        if self.flatten(v, 0, &mut r) {
            self.fold_memo.insert(key, self.fold_rows.len() as i64);
            self.fold_rows.push(r);
        }
    }

    /// The declaration ordinal of the variant of enum `dn` of module `m` whose discriminant is `tag`;
    /// -1 when none has it.
    pub(package) fn variant_of(self: &mut Self, m: ModuleId, dn: NodeId, tag: i64) i64 {
        self.eng_enter();
        let r = self.variant_ordinal(m, dn, tag);
        self.failed = false;
        self.eng_leave();
        return r;
    }

    // Append the leaves of value `v` (nested `depth` objects deep) to `r`.
    fn flatten(self: &mut Self, v: IVal, depth: u32, r: &mut FoldRow) bool {
        if r.leaves.len() >= FOLD_LEAVES || depth > 16 {
            return false;
        }
        if v.kind == IV_INT || v.kind == IV_BOOL {
            r.leaves.push(Leaf { kind: pick(v.kind == IV_INT, LF_INT, LF_BOOL), v: v.i });
            return true;
        }
        if v.kind == IV_FLOAT {
            // An f32 NaN made from bits (`lane_bits`) widens without quieting: its payload past the
            // f64 quiet bit's place.
            let b = if v.f != v.f && v.i >> 32 == 1 {
                let w = v.i as u64 & 0xFFFFFFFF;
                w >> 31 << 63 | 0x7FFu64 << 52 | (w & 0x7FFFFF) << 29
            } else {
                v.f.to_bits()
            };
            r.leaves.push(Leaf { kind: LF_FLOAT, v: b as i64 });
            return true;
        }
        if v.kind != IV_STR && v.kind != IV_OBJ {
            return false;
        }
        let op = self.obj_ptr(v.i as u32);
        if v.kind == IV_STR || op != null && unsafe (*op).dn != NODE_NONE && self.decl_view(
            unsafe (*op).dm,
            unsafe (*op).dn,
        ).kind == 1 {
            let at = r.bytes.len();
            if !self.str_bytes(v, &mut r.bytes) {
                return false;
            }
            r.leaves.push(Leaf { kind: LF_BYTES, v: at as i64 << 32 | (r.bytes.len() - at) as i64 });
            return true;
        }
        if op == null {
            return false;
        }
        let o = unsafe &*op;
        if o.dead != 0 || o.is_enum != 0 || o.heap != 0 || o.clos != 0 || o.item != 0 || o.frame != 0 || o.uactive >= 0 {
            return false;
        }
        for k in 0..o.slots.len() {
            if !self.flatten(*unsafe (*op).slots.at(k), depth + 1, r) {
                return false;
            }
        }
        return true;
    }

    // Lower and run root `id` of module `m`: a CONST DECL evaluates its initializer (the
    // established evaluator's `ev` did the same); anything else is a bare expression. IV_NONE
    // when lowering fails.
    fn run_root(self: &mut Self, m: ModuleId, id: NodeId) IVal {
        let mut lw = self.lowerer(m, id);
        lw.f.unchecked_view = !self.visible_node(m, id); // an item the reader cannot see is unchecked to it
        let ok = if self.p().module_ast_const(m).at_const(id).kind == NodeKind::NODE_CONST {
            lw.lower_const(id)
        } else {
            lw.lower_expr_root(id)
        };
        if !ok {
            self.lower_refused(&lw);
            return none();
        }
        let args = Vector::<IVal>::new();
        return self.run(&lw.body, &args);
    }

    fn eval_g(self: &mut Self, m: ModuleId, id: NodeId) IVal {
        if id == NODE_NONE {
            return none();
        }
        let key = m as u64 << 32 | id as u64;
        self.note_deps(key);
        let mut memo_kind: u8 = IV_NONE;
        let mut memo_hit = false;
        let mut memo_v = none();
        switch self.ememo.get(&key) {
            Some(v) => {
                memo_hit = true;
                memo_kind = v.kind;
                memo_v = *v;
            },
            None => {},
        }
        if memo_hit {
            if memo_kind == EV_EVALUATING {
                self.it_trap(IT_TRAP_CYCLE, "cyclic constant dependency");
                self.failed = false;
                return none();
            }
            if memo_kind == EV_AGG_OK {
                return none(); // known non-scalar success: nothing to fold, nothing to re-run
            }
            return memo_v;
        }
        let top = self.ev_depth == 0 && self.in_run == 0;
        if top {
            self.eval_reset(m);
            return self.eval_g_run(m, id, key, true);
        }
        // a fold a lowering asks for inside a run: once per evaluation, and within the native
        // depth the outermost nested evaluation allows (`defer_deep`)
        if self.fold_fail.contains(&key) || self.defer_base >= 0 && self.defer_deep(DT_FOLD, key, m, id) {
            return none();
        }
        if self.defer_base >= 0 {
            return self.eval_g_run(m, id, key, false);
        }
        let mut ds = self.defer_enter();
        let failed0 = self.failed;
        let mut v = none();
        // each round evaluates at least one more of the finite set of evaluations this one needs
        loop {
            v = self.eval_g_run(m, id, key, false);
            if !self.deferred {
                break;
            }
            if !self.defer_retry(&mut ds, dtask_id(DT_FOLD, key)) {
                // a cycle: the fold fails, and as a fold it leaves no trap
                self.trap = ds.trap;
                self.trap_kind = ds.kind;
                self.trap_nframes = ds.nframes;
                self.failed = failed0;
                v = none();
                break;
            }
        }
        self.defer_leave();
        return v;
    }

    // `eval_g` past its memo: the fold itself, isolated unless `top`, its functions captured.
    fn eval_g_run(self: &mut Self, m: ModuleId, id: NodeId, key: u64, top: bool) IVal {
        let mk = self.rd_enter(key, self.init_of(key) != u64::MAX);
        let v = self.eval_g_fold(m, id, key, top);
        self.rd_leave(key, mk);
        return v;
    }

    fn eval_g_fold(self: &mut Self, m: ModuleId, id: NodeId, key: u64, top: bool) IVal {
        let failed0 = self.failed;
        self.ememo.insert(key, IVal { kind: EV_EVALUATING, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        // a fold a lowering asks for inside a run evaluates as it does alone (`iso_enter`)
        let mut iso = Option::<Iso>::None;
        if !top {
            iso = Some(self.iso_enter());
        }
        self.ev_depth += 1;
        self.ndepth += 1;
        let v = self.run_root(m, id);
        self.ndepth -= 1;
        self.ev_depth -= 1;
        self.val_note(self.init_of(key), v, !self.failed && v.kind != IV_NONE);
        switch iso {
            Some(s) => {
                self.iso_leave(s, false, true);
            },
            None => {},
        }
        if top && self.record_folds && self.record_pause == 0 && v.kind == IV_NONE && (it_trap_is_ub(self.trap_kind) || self.trap_in_constfn) {
            self.record_fold_err(m, id);
        }
        // scalar success stores the value; non-scalar success stores the positive fact; failure
        // clears the sentinel and stays retryable in a later evaluation (a nested fold's failure
        // holds for this one: `fold_fail`); a dropped attempt (`item_defer`) records nothing
        let scalar = !self.deferred && (v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT);
        let agg = !scalar && !self.failed && !self.deferred && (v.kind == IV_OBJ || v.kind == IV_PTR || v.kind == IV_FN || v.kind == IV_STR || v.kind == IV_UNIT);
        if top && (scalar || agg) {
            if self.keep_view == null {
                self.whole.insert(key);
            }
            self.cache_fold(m, id, key, v);
        }
        if scalar {
            self.ememo.insert(key, v);
        } else if agg {
            self.ememo.insert(key, IVal { kind: EV_AGG_OK, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        } else {
            let _ = self.ememo.remove(&key);
            if !top && !self.deferred {
                self.fold_fail.insert(key);
            }
        }
        if !top {
            self.failed = failed0;
        } else {
            self.failed = false;
        }
        if scalar {
            return v;
        }
        return none();
    }

    /// The elements of `[usize; M]` constant expression `id` of module `m` under the lowering
    /// substitution `env` (a vector operation's index list), appended to `out`: 0 done, 1 not
    /// evaluable here (it names an unbound generic parameter or a run-time value), 2 a trap
    /// (`trap_detail`). It nests inside a run, as a constant item's evaluation does, and holds the
    /// engine lock: parallel lowerings share the evaluator. A list once evaluated under one
    /// substitution is kept: every lowering pass of a body asks for it again.
    pub(package) fn eval_lanes(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>) u8 {
        self.eng_enter();
        let mut key = plain_key(m, id);
        for i in 0..env.len() {
            let e = env.at(i);
            key = (key ^ (e.pm as u64 << 32 | e.pnode as u64)).wrapping_mul(1099511628211u64);
            key = (key ^ (e.am as u64 << 32 | e.at as u64)).wrapping_mul(1099511628211u64);
        }
        let row = self.lane_row(key, m, id, env);
        let lr = *self.lane_rows.at(row as usize);
        // The functions a node's lists ran, under any bindings, count wherever one of them answers.
        let rk = m as u64 << 32 | id as u64;
        if lr.ok {
            self.note_deps(rk);
            for k in 0..lr.vn {
                out.push(self.lane_pool[(lr.v0 + k) as usize]);
            }
            self.eng_leave();
            return 0;
        }
        let n0 = out.len();
        let mk = self.rd_enter(rk, false);
        let st = self.eval_lanes_at(m, id, env, out, row);
        self.rd_leave(rk, mk);
        if st == 0 && !self.deferred {
            let v0 = self.lane_pool.len() as u32;
            for k in n0..out.len() {
                self.lane_pool.push(out[k]);
            }
            let r = self.lane_rows.index_mut(row as usize);
            r.v0 = v0;
            r.vn = (out.len() - n0) as u32;
            r.ok = true;
        }
        self.eng_leave();
        return st;
    }

    /// The row of `lane_rows` that holds index list `id` of module `m` under substitution `env`,
    /// whose key hashes to `h` (`eval_lanes`), a new one when none does. The hash only selects a
    /// row: a hit compares the whole key, so a hash two keys share is a miss, and the new row takes
    /// the hash over.
    pub(package) fn lane_row(self: &mut Self, h: u64, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>) u32 {
        switch self.lane_memo.get(&h) {
            Some(v) => {
                let r = *self.lane_rows.at((*v) as usize);
                let mut same = r.m == m && r.id == id && r.en as usize == env.len();
                let mut i: usize = 0;
                while same && i < env.len() {
                    let a = self.lane_envs[r.e0 as usize + i];
                    let b = *env.at(i);
                    same = a.pm == b.pm && a.pnode == b.pnode && a.am == b.am && a.at == b.at;
                    i += 1;
                }
                if same {
                    return *v;
                }
            },
            None => {},
        }
        let row = self.lane_rows.len() as u32;
        self.lane_rows.push(
            LaneRow { m: m, id: id, e0: self.lane_envs.len() as u32, en: env.len() as u32, v0: 0, vn: 0, ok: false },
        );
        for i in 0..env.len() {
            self.lane_envs.push(*env.at(i));
        }
        self.lane_memo.insert(h, row);
        return row;
    }

    // `eval_lanes` past its memo (`row` of `lane_rows`): a list a lowering asks for inside a run is
    // evaluated once per evaluation, within the native depth the outermost nested evaluation
    // allows, as a fold is (`eval_g`).
    fn eval_lanes_at(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>, key: u64) u8 {
        if self.ev_depth == 0 && self.in_run == 0 {
            return self.eval_lanes_run(m, id, env, out);
        }
        switch self.lane_fail.get(&key) {
            Some(st) => {
                return *st;
            },
            None => {},
        }
        if self.defer_base >= 0 {
            if self.defer_deep(DT_LANES, key, m, id) {
                return 1;
            }
            return self.lane_run(m, id, env, out, key);
        }
        let mut ds = self.defer_enter();
        let failed0 = self.failed;
        let n0 = out.len();
        let mut st: u8 = 1;
        // each round evaluates at least one more of the finite set of evaluations this one needs
        loop {
            out.truncate(n0);
            st = self.lane_run(m, id, env, out, key);
            if !self.deferred {
                break;
            }
            if !self.defer_retry(&mut ds, dtask_id(DT_LANES, key)) {
                // a cycle: the list does not evaluate, and as a fold it leaves no trap
                self.trap = ds.trap;
                self.trap_kind = ds.kind;
                self.trap_nframes = ds.nframes;
                self.failed = failed0;
                out.truncate(n0);
                st = 1;
                break;
            }
        }
        self.defer_leave();
        return st;
    }

    // One nested evaluation of an index list (`eval_lanes_at`): a failure holds for this evaluation.
    fn lane_run(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>, key: u64) u8 {
        self.ndepth += 1;
        let st = self.eval_lanes_run(m, id, env, out);
        self.ndepth -= 1;
        if st != 0 && !self.deferred {
            self.lane_fail.insert(key, st);
        }
        return st;
    }

    fn eval_lanes_run(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>) u8 {
        let top = self.ev_depth == 0 && self.in_run == 0;
        if top {
            self.eval_reset(m);
        }
        let failed0 = self.failed;
        let sb0 = self.subst.len();
        let mut lw = self.lowerer(m, id);
        lw.f.unchecked_view = !self.visible_node(m, id);
        for i in 0..env.len() {
            // A binding to an outer instance's parameter resolves through the chain: the value read
            // of a const parameter takes one hop.
            let e = *env.at(i);
            let mut am = e.am;
            let mut at = e.at;
            let mut hops = 0;
            while hops < 16 && self.p().module_ast_const(am).type_at(at).kind == TypeKind::TYPE_GENERIC {
                let y = *self.p().module_ast_const(am).type_at(at);
                let mut j = env.len();
                while j > 0 && !(env.at(j - 1).pm == y.module && env.at(j - 1).pnode == y.as_data.decl) {
                    j -= 1;
                }
                if j == 0 {
                    break;
                }
                am = env.at(j - 1).am;
                at = env.at(j - 1).at;
                hops += 1;
            }
            self.subst.push(ISub { pmod: e.pm, pnode: e.pnode, am: am, at: at });
            lw.env.push(e);
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        self.ev_depth += 1;
        let mut st: u8 = 1;
        // a list a lowering asks for inside a run evaluates as it does alone (`iso_enter`)
        let mut iso = Option::<Iso>::None;
        if !top {
            iso = Some(self.iso_enter());
        }
        if lw.lower_expr_root(id) {
            let args = Vector::<IVal>::new();
            let v = self.run(&lw.body, &args);

            let oid = v.i as u32;
            if v.kind == IV_OBJ && self.obj_valid(oid) {
                st = 0;
                let olen = self.obj_ref(oid).slots.len();
                for k in 0..olen {
                    let x = self.obj_ref(oid).slots[k];
                    if x.kind != IV_INT {
                        st = 1;
                    }
                    out.push(x.i as u64);
                }
            } else if self.trap.len() != 0 {
                st = 2;
            }
        }
        switch iso {
            Some(s) => {
                self.iso_leave(s, false, true);
            },
            None => {},
        }
        self.ev_depth -= 1;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);
        self.failed = !top && failed0;
        return st;
    }

    /// `eval_lanes` with no substitution: the checker's view of an index list.
    pub(package) fn eval_list(self: &mut Self, m: ModuleId, id: NodeId, out: &mut Vector<u64>) u8 {
        let env = Vector::<irl::LSub>::new();
        return self.eval_lanes(m, id, &env, out);
    }

    /// Fold `id` under an explicit generic substitution (per-instantiation static_asserts);
    /// deliberately unmemoized.
    pub(package) fn eval_typed(
        self: &mut Self,
        m: ModuleId,
        id: NodeId,
        pmod: ModuleId,
        params: *const NodeId,
        am2: *const ModuleId,
        at2: *const TypeId,
        n: u8,
    ) IVal {
        if id == NODE_NONE || self.ev_depth != 0 || self.in_run != 0 {
            return none();
        }
        self.eval_reset(m);
        let sb0 = self.subst.len();
        for i in 0..n {
            self.subst.push(
                ISub {
                    pmod: pmod,
                    pnode: unsafe params[i as usize],
                    am: unsafe am2[i as usize],
                    at: unsafe at2[i as usize],
                },
            );
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        let mut lw = self.lowerer(m, id);
        lw.f.unchecked_view = !self.visible_node(m, id);
        for i in 0..n {
            let sb = *self.subst.at(sb0 + i as usize);
            lw.env.push(irl::LSub { pm: sb.pmod, pnode: sb.pnode, am: sb.am, at: sb.at });
        }
        let mut v = none();
        self.ev_depth += 1;
        if lw.lower_expr_root(id) {
            let args = Vector::<IVal>::new();
            v = self.run(&lw.body, &args);
        } else {
            self.lower_refused(&lw);
        }
        self.ev_depth -= 1;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);
        self.failed = false;
        if v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT {
            return v;
        }
        return none();
    }

    /// Variant count of enum decl `(dm, dn)` -- `type_info::<T>().variants.len`.
    pub(package) const fn variant_count_of(self: &Self, dm: ModuleId, dn: NodeId) u32 {
        let a = self.p().module_ast_const(dm);
        let ms = a.ext(dn).aggregate.members;
        let mut n: u32 = 0;
        for i in 0..ms.len {
            if a.at_const(a.list(ms)[i as usize]).kind == NodeKind::NODE_VARIANT {
                n += 1;
            }
        }
        return n;
    }

    /// The `TypeTag` variant index for a type (order pinned by std/core.spc); -1 = untaggable.
    pub(package) const fn ti_tag(
        self: &Self,
        tm: ModuleId,
        tt: TypeId,
        strm: ModuleId,
        strn: NodeId,
        slm: ModuleId,
        sln: NodeId,
    ) i64 {
        let a0 = self.p().module_ast_const(tm);
        let y = *a0.type_at(tt);
        if y.kind == TypeKind::TYPE_BUILTIN {
            switch y.builtin() {
                BT_VOID => {
                    return 0;
                },
                BT_BOOL => {
                    return 1;
                },
                BT_I8 | BT_I16 | BT_I32 | BT_I64 | BT_ISIZE => {
                    return 2;
                },
                BT_CHAR | BT_U8 | BT_U16 | BT_U32 | BT_U64 | BT_USIZE => {
                    return 3;
                },
                BT_F32 | BT_F64 => {
                    return 4;
                },
                BT_C32 | BT_C64 => {
                    return 5;
                },
                BT_VALIST => {
                    return 17;
                },
                _ => {
                    return 0 - 1;
                },
            }
        }
        if y.kind == TypeKind::TYPE_POINTER {
            return 6;
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            return 7;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            return 8;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return 9;
        }
        if y.kind == TypeKind::TYPE_DYN {
            return 16;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            return 17;
        }
        if y.is_vec() {
            return pick(y.kind == TypeKind::TYPE_SIMD, 18i64, 19i64);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            let mut dm = y.module;
            let mut dn = y.as_data.decl;
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *a0.instance(y.as_data.inst);
                dm = it.module;
                dn = it.decl;
                if dm == slm && dn == sln {
                    return 10;
                }
                let da = self.p().module_ast_const(dm);
                // SliceMut lives beside Slice; matching the decl's own name keeps the compare exact.
                let tnm = da.at_const(da.ext_name(dn)).as_data.name.text;
                if dm == slm && self.span_is(dm, tnm, "SliceMut") {
                    return 10;
                }
                // `(A, B)` lowered to the prelude `TupleN` before this ever ran: report it as the
                // tuple it was written as, not as the struct it lowered to.
                let tname = self.src_of(dm).slice(tnm.start as usize, tnm.end as usize);
                if self.p().modules[dm as usize].prelude && tname.starts_with("Tuple") && tname.len() > 5 && tname.byte_at(
                    5,
                ) >= b'1' && tname.byte_at(5) <= b'9' {
                    return 12;
                }
            }
            if dm == strm && dn == strn {
                return 11;
            }
            let d = self.p().module_ast_const(dm).at_const(dn);
            if d.kind == NodeKind::NODE_ENUM {
                return 15;
            }
            if d.kind != NodeKind::NODE_STRUCT {
                return 0 - 1;
            }
            if self.p().module_ast_const(dm).ext_agg(dn).is_union {
                return 14;
            }
            if self.p().module_ast_const(dm).ext_agg(dn).is_tuple {
                return 12;
            }
            return 13;
        }
        return 0 - 1;
    }

    /// Queue a static_assert condition for flush_asserts (re-checked once every module is typed);
    /// `strict`: a condition that still does not fold then is an error (the assert depends on no
    /// generic parameter).
    pub(package) fn defer_assert(self: &mut Self, m: ModuleId, cond: NodeId, strict: bool) {
        self.eng_enter();
        self.pending.push(strict as u64 << 63 | m as u64 << 32 | cond as u64);
        self.eng_leave();
    }

    /// Queue the per-instance static_asserts of instance `r` (see `InstAssert`).
    pub(package) fn defer_inst_assert(self: &mut Self, r: InstAssert) {
        self.eng_enter();
        self.inst_asserts.push(r);
        self.eng_leave();
    }

    /// Queue a const initializer undecidable in module order.
    /// Defer const `decl` of module `m` to `flush_consts`; `strict`: a silent failure then is an error.
    pub(package) fn defer_const(self: &mut Self, m: ModuleId, decl: NodeId, strict: bool) {
        self.eng_enter();
        self.pending_consts.push(m as u64 << 32 | decl as u64);
        self.pending_strict.push(strict);
        self.eng_leave();
    }

    /// The module of deferred static_assert `k` (`pending`).
    pub(package) const fn pending_module(self: &Self, k: usize) ModuleId {
        return (self.pending[k] >> 32 & 0xFFFFu64) as ModuleId;
    }

    /// Re-evaluate the deferred asserts: err() gets null detail for a proven-false condition, trap
    /// detail for a definite trap, and a reason for a strict assert that is still undecidable (an
    /// assert in a generic body may depend on unsubstituted parameters and stays silent: each
    /// instance checks it, `InstAssert`).
    pub(package) fn flush_asserts(
        self: &mut Self,
        err: fn(*mut void, ModuleId, NodeId, *const char) void,
        ctx: *mut void,
    ) {
        for i in 0..self.pending.len() {
            let pk = self.pending[i];
            let m = self.pending_module(i);
            let cond = (pk & 0xFFFFFFFFu64) as NodeId;
            let v = self.eval(m, cond);
            if v.kind == IV_BOOL && v.i == 0 {
                err(ctx, m, cond, null);
            } else if v.kind == IV_NONE && self.trap.len() != 0 {
                let _ = self.trap_detail();
                err(ctx, m, cond, self.dbuf.cstr());
            } else if v.kind == IV_NONE && pk >> 63 != 0 {
                err(ctx, m, cond, "the condition does not fold to a constant".ptr() as *const char);
            }
        }
        self.pending.clear();
    }

    /// Whether expression `id` of module `m` last evaluated to an aggregate (`eval` answers IV_NONE
    /// for one).
    pub(package) fn folded_agg(self: &Self, m: ModuleId, id: NodeId) bool {
        return switch self.ememo.get(&(m as u64 << 32 | id as u64)) {
            Some(v) => v.kind == EV_AGG_OK,
            None => false,
        };
    }

    /// Re-evaluate the deferred const initializers: err() fires with trap detail for a definite
    /// trap, and for a top-level const that still cannot be evaluated.
    pub(package) fn flush_consts(
        self: &mut Self,
        err: fn(*mut void, ModuleId, NodeId, *const char) void,
        ctx: *mut void,
    ) {
        for i in 0..self.pending_consts.len() {
            let pk = self.pending_consts[i];
            let m = (pk >> 32) as ModuleId;
            let decl = (pk & 0xFFFFFFFFu64) as NodeId;
            let value = self.p().module_ast_const(m).at_const(decl).as_data.const_def.value;
            let v = self.eval(m, value);
            if v.kind != IV_NONE {
                continue;
            }
            if self.trap.len() == 0 && self.eval_static(m, value).ok {
                continue;
            }
            if self.trap.len() != 0 {
                let _ = self.trap_detail();
                err(ctx, m, decl, self.dbuf.cstr());
            } else if self.pending_strict[i] {
                // every module is typed now: only a per-instance local constant waits for generics
                err(ctx, m, decl, "the initializer does not fold to a constant".ptr() as *const char);
            }
        }
        self.pending_consts.clear();
        self.pending_strict.clear();
    }

    /// Evaluate expression `id` and capture its aggregate as static data; scalars and failures
    /// report not-ok (a definite trap pins the failure in the memo, silence stays retryable).

    /// A `TypeInfo` descriptor for target type (am, at), captured as static data (the @reflect /
    /// type_info emission path). `rty` is the interned TypeInfo struct type in module `m`.
    pub(package) fn eval_type_info_export(self: &mut Self, m: ModuleId, rty: TypeId, am: ModuleId, at: TypeId) StaticRes {
        let bad = StaticRes { ok: false, root: 0 };
        if self.ev_depth != 0 || self.in_run != 0 || self.nframes != 0 {
            return bad;
        }
        let tih = self.p().prelude_lookup("TypeInfo", true);
        if tih.node == NODE_NONE {
            return bad;
        }
        self.eval_reset(m);
        self.ev_depth += 1;
        let v = self.type_info_decl(m, tih.mid, tih.node, rty, am, at);
        self.ev_depth -= 1;
        if self.failed || v.kind != IV_OBJ {
            self.failed = false;
            return bad;
        }
        let r = self.capture(v, false);
        self.failed = false;
        return r;
    }

    /// Evaluate a custom-attribute query (`mode`: 0 = `Option<A>`, 1 = `Slice<'static, A>`,
    /// 2 = `Slice<'static, AnnotatedItem<A>>`, 3 = `Slice<'static, AnnotatedFn<A, F>>`),
    /// captured as static data for C/LIR emission.
    pub(package) fn eval_custom_attr_export(
        self: &mut Self,
        m: ModuleId,
        rty: TypeId,
        target: DefId,
        am: ModuleId,
        at: TypeId,
        mode: u8,
    ) StaticRes {
        let bad = StaticRes { ok: false, root: 0 };
        if self.ev_depth != 0 || self.in_run != 0 || self.nframes != 0 {
            return bad;
        }
        self.eval_reset(m);
        self.ev_depth += 1;
        let v = self.custom_attr_val(m, rty, target, am, at, mode);
        self.ev_depth -= 1;
        if self.failed || v.kind != IV_OBJ {
            self.failed = false;
            return bad;
        }
        let r = self.capture(v, false);
        self.failed = false;
        return r;
    }

    // Collect every top-level item across loaded modules carrying `@A`, sorted deterministically by
    // `(module.path, source_offset, attr_index)`.
    fn collect_annotated_entries(self: &Self, am: ModuleId, at: TypeId, fns_only: bool) Vector<AnnEntry> {
        let mut out = Vector::<AnnEntry>::new();
        let nm = self.p().modules.len();
        for mi in 0..nm {
            if !self.p().modules[mi].has_ast {
                continue;
            }
            let dm = mi as ModuleId;
            let da = self.p().module_ast_const(dm);
            for ci in 0..da.custom_attrs.len() {
                let ca = *da.custom_attrs.at(ci);
                if da.container_of(ca.owner) != NODE_NONE || self.p().is_gen_synth(dm, ca.owner) {
                    continue;
                }
                let ok = da.at_const(ca.owner).kind;
                let mut ik: i64 = -1;
                if ok == NodeKind::NODE_STRUCT {
                    ik = pick(da.ext_agg(ca.owner).is_union, 2i64, 0i64);
                } else if ok == NodeKind::NODE_ENUM {
                    ik = 1;
                } else if ok == NodeKind::NODE_INTERFACE {
                    ik = 3;
                } else if ok == NodeKind::NODE_FUNCTION {
                    ik = 4;
                } else if ok == NodeKind::NODE_CONST {
                    ik = pick(ca.owner_kind == ATTR_OK_STATIC, 6i64, 5i64);
                } else {
                    continue;
                }
                if fns_only {
                    if ik != 4 {
                        continue;
                    }
                    let fd = da.ext(ca.owner).function;
                    if fd.generics.len != 0 || fd.body == NODE_NONE && !fd.is_extern() {
                        continue;
                    }
                }
                let ety = da.type_of(ca.expr);
                if ety == TYPE_NONE || !rnd::same_concrete_type(self.p(), dm, ety, am, at) {
                    continue;
                }
                out.push(
                    AnnEntry {
                        module: dm,
                        owner: ca.owner,
                        expr: ca.expr,
                        owner_ty: ca.owner_ty,
                        span_start: da.at_const(ca.owner).span.start,
                        ca_idx: ci as u32,
                        item_kind: ik,
                    },
                );
            }
        }
        sort_ann_entries(self.p(), &mut out);
        return out;
    }

    // Build `Option<A>` (`mode == 0`), `Slice<'static, A>` (`mode == 1`),
    // `Slice<'static, AnnotatedItem<A>>` (`mode == 2`), or `Slice<'static, AnnotatedFn<A, F>>` (`mode == 3`).
    fn custom_attr_val(self: &mut Self, m: ModuleId, rty: TypeId, target: DefId, am: ModuleId, at: TypeId, mode: u8) IVal {
        if mode == 2 || mode == 3 {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if !self.rty(m, rty, &mut rm, &mut rt) {
                return none();
            }
            let rma = self.p().module_ast_const(rm);
            let ry = *rma.type_at(rt);
            if ry.kind != TypeKind::TYPE_INSTANCE {
                return none();
            }
            let rit = *rma.instance(ry.as_data.inst);
            if rit.n < 1 {
                return none();
            }
            let elem_ty = rit.args[0];
            let ey = *rma.type_at(elem_ty);
            if ey.kind != TypeKind::TYPE_INSTANCE {
                return none();
            }
            let eit = *rma.instance(ey.as_data.inst);
            let dm_decl = eit.module;
            let dn_decl = eit.decl;
            let decl_a = self.p().module_ast_const(dm_decl);
            let mut str_ty = TYPE_NONE;
            let mut kind_ty = TYPE_NONE;
            let mut opt_ti_ty = TYPE_NONE;
            let dms = decl_a.ext(dn_decl).aggregate.members;
            for i in 0..dms.len {
                let fid = decl_a.list(dms)[i as usize];
                if decl_a.at_const(fid).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let fnm = decl_a.at_const(decl_a.at_const(fid).as_data.field.name).as_data.name.text;
                let fty = self.tof(dm_decl, decl_a, decl_a.at_const(fid).as_data.field.ty);
                if self.span_is(dm_decl, fnm, "module") {
                    str_ty = fty;
                } else if self.span_is(dm_decl, fnm, "kind") {
                    kind_ty = fty;
                } else if self.span_is(dm_decl, fnm, "type_info") {
                    opt_ti_ty = fty;
                }
            }
            if str_ty == TYPE_NONE {
                return none();
            }
            let ys = *decl_a.type_at(str_ty);
            if ys.kind != TypeKind::TYPE_STRUCT {
                return none();
            }
            let strm = ys.module;
            let strn = ys.as_data.decl;
            let i_attr = self.ti_findf(dm_decl, dn_decl, "attr");
            let i_mod = self.ti_findf(dm_decl, dn_decl, "module");
            let i_name = self.ti_findf(dm_decl, dn_decl, "name");
            if i_attr < 0 || i_mod < 0 || i_name < 0 {
                return none();
            }
            let mut i_kind: i32 = -1;
            let mut i_ti: i32 = -1;
            let mut i_func: i32 = -1;
            let mut opt_m: ModuleId = 0;
            let mut opt_n = NODE_NONE;
            let mut ti_ty = TYPE_NONE;
            let mut tim: ModuleId = 0;
            let mut tin = NODE_NONE;
            let mut fm_arg: ModuleId = 0;
            let mut ft_arg = TYPE_NONE;
            if mode == 2 {
                i_kind = self.ti_findf(dm_decl, dn_decl, "kind");
                i_ti = self.ti_findf(dm_decl, dn_decl, "type_info");
                if i_kind < 0 || i_ti < 0 || kind_ty == TYPE_NONE || opt_ti_ty == TYPE_NONE {
                    return none();
                }
                let yo = *decl_a.type_at(opt_ti_ty);
                if yo.kind != TypeKind::TYPE_INSTANCE {
                    return none();
                }
                let oit = *decl_a.instance(yo.as_data.inst);
                opt_m = oit.module;
                opt_n = oit.decl;
                ti_ty = oit.args[0];
                let yti = *decl_a.type_at(ti_ty);
                if yti.kind != TypeKind::TYPE_STRUCT {
                    return none();
                }
                tim = yti.module;
                tin = yti.as_data.decl;
            } else {
                i_func = self.ti_findf(dm_decl, dn_decl, "func");
                if i_func < 0 || eit.n < 2 {
                    return none();
                }
                if !self.rty(rm, eit.args[1], &mut fm_arg, &mut ft_arg) {
                    return none();
                }
            }
            let entries = self.collect_annotated_entries(am, at, mode == 3);
            let mut vals = Vector::<IVal>::new();
            let nf = self.field_count(dm_decl, dn_decl);
            for ei in 0..entries.len() {
                let e = *entries.at(ei);
                let aval = self.run_root(e.module, e.expr);
                if self.failed || aval.kind == IV_NONE {
                    return none();
                }
                let mod_v = self.ti_str(strm, strn, dm_decl, str_ty, &self.p().modules[e.module as usize].path);
                if mod_v.kind != IV_OBJ {
                    return none();
                }
                let inm = ann_item_name(self.p(), e.module, e.owner);
                let nm_v = self.ti_str(strm, strn, dm_decl, str_ty, inm);
                if nm_v.kind != IV_OBJ {
                    return none();
                }
                let o = self.obj_decl(nf, dm_decl, dn_decl);
                if o == 0 {
                    return none();
                }
                if mode == 2 {
                    self.obj_mut(o).nargs = 1;
                    self.obj_mut(o).am[0] = am;
                    self.obj_mut(o).at[0] = at;
                    let mut ti_opt = none();
                    if e.owner_ty != TYPE_NONE {
                        let tiv = self.type_info_decl(dm_decl, tim, tin, ti_ty, e.module, e.owner_ty);
                        if tiv.kind != IV_OBJ {
                            return none();
                        }
                        let oo = self.obj_decl(2, opt_m, opt_n);
                        if oo == 0 {
                            return none();
                        }
                        self.obj_mut(oo).is_enum = 1;
                        self.obj_mut(oo).nargs = 1;
                        self.obj_mut(oo).am[0] = dm_decl;
                        self.obj_mut(oo).at[0] = ti_ty;
                        self.obj_mut(oo).slots.set(0, iv_int(0, TYPE_NONE, 0));
                        self.obj_mut(oo).slots.set(1, tiv);
                        ti_opt = IVal { kind: IV_OBJ, tm: dm_decl, ty: opt_ti_ty, i: oo, f: 0.0 };
                    } else {
                        let oo = self.obj_decl(1, opt_m, opt_n);
                        if oo == 0 {
                            return none();
                        }
                        self.obj_mut(oo).is_enum = 1;
                        self.obj_mut(oo).nargs = 1;
                        self.obj_mut(oo).am[0] = dm_decl;
                        self.obj_mut(oo).at[0] = ti_ty;
                        self.obj_mut(oo).slots.set(0, iv_int(0, TYPE_NONE, 1));
                        ti_opt = IVal { kind: IV_OBJ, tm: dm_decl, ty: opt_ti_ty, i: oo, f: 0.0 };
                    }
                    self.obj_mut(o).slots.set(i_attr as usize, aval);
                    self.obj_mut(o).slots.set(i_mod as usize, mod_v);
                    self.obj_mut(o).slots.set(i_name as usize, nm_v);
                    self.obj_mut(o).slots.set(i_kind as usize, iv_int(dm_decl, kind_ty, e.item_kind));
                    self.obj_mut(o).slots.set(i_ti as usize, ti_opt);
                } else {
                    self.obj_mut(o).nargs = 2;
                    self.obj_mut(o).am[0] = am;
                    self.obj_mut(o).at[0] = at;
                    self.obj_mut(o).am[1] = fm_arg;
                    self.obj_mut(o).at[1] = ft_arg;
                    let fv = IVal {
                        kind: IV_FN,
                        tm: e.module,
                        ty: TYPE_NONE,
                        i: e.module as i64 << 32 | e.owner as i64,
                        f: 0.0,
                    };
                    self.obj_mut(o).slots.set(i_attr as usize, aval);
                    self.obj_mut(o).slots.set(i_mod as usize, mod_v);
                    self.obj_mut(o).slots.set(i_name as usize, nm_v);
                    self.obj_mut(o).slots.set(i_func as usize, fv);
                }
                vals.push(IVal { kind: IV_OBJ, tm: rm, ty: elem_ty, i: o, f: 0.0 });
            }
            let elay = self.lsvc.layout(rm, elem_ty);
            if !elay.ok {
                return none();
            }
            let n = vals.len() as u32;
            let blk = self.ti_block(rm, elem_ty, elay.size, &vals);
            if blk == 0 && n != 0 {
                return none();
            }
            return self.slice_view(m, rty, blk, 0, n);
        }
        let is_slice = mode != 0;
        let mut exprs = Vector::<NodeId>::new();
        if target.node != NODE_NONE && target.module as usize < self.p().modules.len() && self.p().modules[target.module as usize].has_ast {
            let da = self.p().module_ast_const(target.module);
            for i in 0..da.custom_attrs.len() {
                let ca = *da.custom_attrs.at(i);
                if ca.owner != target.node {
                    continue;
                }
                let ety = da.type_of(ca.expr);
                if ety != TYPE_NONE && rnd::same_concrete_type(self.p(), target.module, ety, am, at) {
                    exprs.push(ca.expr);
                    if !is_slice {
                        break;
                    }
                }
            }
        }
        if !is_slice {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if !self.rty(m, rty, &mut rm, &mut rt) {
                return none();
            }
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind != TypeKind::TYPE_INSTANCE {
                return none();
            }
            let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
            let om = it.module;
            let on = it.decl;
            if exprs.len() == 0 {
                let o = self.obj_decl(1, om, on);
                if o == 0 {
                    return none();
                }
                self.obj_mut(o).is_enum = 1;
                self.obj_mut(o).nargs = 1;
                self.obj_mut(o).am[0] = am;
                self.obj_mut(o).at[0] = at;
                self.obj_mut(o).slots.set(0, iv_int(0, TYPE_NONE, 1));
                return IVal { kind: IV_OBJ, tm: m, ty: rty, i: o, f: 0.0 };
            }
            let val = self.run_root(target.module, exprs[0]);
            if self.failed || val.kind == IV_NONE {
                return none();
            }
            let o = self.obj_decl(2, om, on);
            if o == 0 {
                return none();
            }
            self.obj_mut(o).is_enum = 1;
            self.obj_mut(o).nargs = 1;
            self.obj_mut(o).am[0] = am;
            self.obj_mut(o).at[0] = at;
            self.obj_mut(o).slots.set(0, iv_int(0, TYPE_NONE, 0));
            self.obj_mut(o).slots.set(1, val);
            return IVal { kind: IV_OBJ, tm: m, ty: rty, i: o, f: 0.0 };
        }
        let mut vals = Vector::<IVal>::new();
        for i in 0..exprs.len() {
            let val = self.run_root(target.module, exprs[i]);
            if self.failed || val.kind == IV_NONE {
                return none();
            }
            vals.push(val);
        }
        let alay = self.lsvc.layout(am, at);
        if !alay.ok {
            return none();
        }
        let n = vals.len() as u32;
        let blk = self.ti_block(am, at, alay.size, &vals);
        if blk == 0 && n != 0 {
            return none();
        }
        return self.slice_view(m, rty, blk, 0, n);
    }

    pub(package) fn eval_static(self: &mut Self, m: ModuleId, id: NodeId) StaticRes {
        self.eng_enter();
        let r = self.eval_static_g(m, id);
        self.eng_leave();
        return r;
    }

    fn eval_static_g(self: &mut Self, m: ModuleId, id: NodeId) StaticRes {
        let bad = StaticRes { ok: false, root: 0 };
        if id == NODE_NONE || self.ev_depth != 0 || self.in_run != 0 {
            return bad;
        }
        let key = m as u64 << 32 | id as u64;
        self.note_deps(key);
        switch self.sref.get(&key) {
            Some(v) => {
                if *v < 0 {
                    return bad;
                }
                return StaticRes { ok: true, root: (*v - 1) as u32 };
            },
            None => {},
        }
        switch self.ememo.get(&key) {
            Some(v) => {
                if v.kind != EV_AGG_OK {
                    return bad; // scalar memo hit (or in-flight): not an aggregate
                }
            },
            None => {},
        }
        self.eval_reset(m);
        self.ememo.insert(key, IVal { kind: EV_EVALUATING, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        self.ev_depth += 1;
        let mk = self.rd_enter(key, self.init_of(key) != u64::MAX);
        let mut v = self.run_root(m, id);
        self.rd_leave(key, mk);
        self.val_note(self.init_of(key), v, !self.failed && v.kind != IV_NONE);
        self.ev_depth -= 1;
        if !self.failed && v.kind != IV_NONE {
            if self.keep_view == null {
                self.whole.insert(key);
            }
            self.cache_fold(m, id, key, v);
        }
        let scalar = v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT;
        if scalar {
            self.ememo.insert(key, v);
        } else if !self.failed && v.kind != IV_NONE {
            self.ememo.insert(key, IVal { kind: EV_AGG_OK, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        } else {
            let _ = self.ememo.remove(&key);
        }
        if v.kind == IV_STR {
            // a str view IS static data: materialize its object form and capture that
            let sv2 = self.str_materialize(v.tm, v);
            if !self.failed && sv2.kind == IV_OBJ {
                v = sv2;
            } else {
                self.failed = false;
            }
        } else if v.kind == IV_PTR && pv_obj(v) != 0 && !self.failed || self.c_zero(v) {
            // a pointer is static data when its target is, a zero C object is: capture it as the slot
            // of a cell
            v = self.cell_of(v, v.tm, v.ty);
        }
        if v.kind != IV_OBJ {
            if self.record_folds && self.record_pause == 0 && v.kind == IV_NONE && (it_trap_is_ub(self.trap_kind) || self.trap_in_constfn) {
                self.record_fold_err(m, id);
            }
            if self.trap.len() != 0 {
                self.sref.insert(key, 0 - 1); // definite failure; undecidable stays retryable
            }
            self.failed = false;
            return bad;
        }
        let r = self.capture(v, false);
        self.failed = false;
        if !r.ok {
            self.sref.insert(key, 0 - 1);
            return bad;
        }
        self.sref.insert(key, r.root as i64 + 1);
        return r;
    }

    // ---- type_info descriptor graphs --------------------------------------------------------------

    // Field ordinal of the field NAMED `name` in aggregate decl (dm, dn); -1 = absent.
    const fn ti_findf(self: &Self, dm: ModuleId, dn: NodeId, name: str) i32 {
        let da = self.p().module_ast_const(dm);
        let ms = da.ext(dn).aggregate.members;
        let mut idx: i32 = 0;
        for i in 0..ms.len {
            let fid = da.list(ms)[i as usize];
            if da.at_const(fid).kind == NodeKind::NODE_FIELD {
                if self.span_is(dm, da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text, name) {
                    return idx;
                }
                idx += 1;
            }
        }
        return 0 - 1;
    }

    // A `str` value: a heap byte block plus the two-field view struct, exactly the shape
    // str_materialize builds. (sm, sn) is the `str` decl; (stym, sty) its type.
    fn ti_str(self: &mut Self, sm: ModuleId, sn: NodeId, stym: ModuleId, sty: TypeId, bytes: str) IVal {
        return self.make_str_val(sm, sn, stym, sty, bytes.ptr(), bytes.len() as u32, false, false);
    }

    // A heap block holding `objs` as elements of type (tim, ety); 0 = failed (or empty input).
    fn ti_block(self: &mut Self, tim: ModuleId, ety: TypeId, esz: u64, objs: &Vector<IVal>) u32 {
        let n = objs.len() as u32;
        if n == 0 {
            return 0;
        }
        let blk = self.obj_new(n);
        if blk == 0 {
            return 0;
        }
        let bo = self.obj_mut(blk);
        bo.heap = 1;
        bo.bytes = n as u64 * esz;
        bo.em = tim;
        bo.et = ety;
        bo.esz = esz;
        for k in 0..n {
            bo.slots.set(k as usize, *objs.at(k as usize));
        }
        return blk;
    }

    // Resolve (m0, t0) through a LayoutEnv chain while it names a generic param -- the env-frame
    // sibling of rty, for field types inside a generic instance's decl.
    const fn ti_env_ty(
        self: &Self,
        m0: ModuleId,
        t0: TypeId,
        env: *const lay::LayoutEnv,
        om: &mut ModuleId,
        ot: &mut TypeId,
    ) bool {
        let mut m = m0;
        let mut t = t0;
        for _ in 0..8 {
            if t == TYPE_NONE {
                return false;
            }
            let y = self.p().module_ast_const(m).type_at(t);
            if y.kind != TypeKind::TYPE_GENERIC {
                *om = m;
                *ot = t;
                return true;
            }
            let ymod = y.module;
            let ydecl = y.as_data.decl;
            let mut e = env;
            let mut found = false;
            while e != null && !found {
                let er = unsafe &*e;
                for i in 0..er.n {
                    if er.pmod == ymod && er.params[i as usize] == ydecl {
                        m = er.argm;
                        t = er.args[i as usize];
                        found = true;
                        break;
                    }
                }
                e = er.parent;
            }
            if !found {
                return false;
            }
        }
        return false;
    }

    // A FieldInfo (`ety` has no `tag` member: name/offset/size/kind, `aux` = the field type's
    // TypeTag index) or VariantInfo (name/tag/payload, `aux` = the payload value count) object.
    fn ti_member(self: &mut Self, cx: &TiCx, ety: TypeId, name: str, off: u64, size: u64, tag: i64, aux: u64) IVal {
        let ye = *self.p().module_ast_const(cx.tim).type_at(ety);
        if ye.kind != TypeKind::TYPE_STRUCT {
            return none();
        }
        let em = ye.module;
        let en = ye.as_data.decl;
        let nmv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, name);
        if nmv.kind != IV_OBJ {
            return none();
        }
        let o = self.obj_decl(self.field_count(em, en), em, en);
        if o == 0 {
            return none();
        }
        let i_name = self.ti_findf(em, en, "name");
        if i_name < 0 {
            return none();
        }
        self.obj_mut(o).slots.set(i_name as usize, nmv);
        let i_tag = self.ti_findf(em, en, "tag");
        if i_tag >= 0 {
            let i_pl = self.ti_findf(em, en, "payload");
            if i_pl < 0 {
                return none();
            }
            self.obj_mut(o).slots.set(i_tag as usize, iv_int(0, Ast::builtin(BuiltinType::BT_I32), tag));
            self.obj_mut(o).slots.set(i_pl as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), aux as i64));
        } else {
            let i_off = self.ti_findf(em, en, "offset");
            let i_size = self.ti_findf(em, en, "size");
            let i_kind = self.ti_findf(em, en, "kind");
            if i_off < 0 || i_size < 0 || i_kind < 0 {
                return none();
            }
            self.obj_mut(o).slots.set(i_off as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), off as i64));
            self.obj_mut(o).slots.set(i_size as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), size as i64));
            self.obj_mut(o).slots.set(i_kind as usize, iv_int(cx.tim, cx.kty, aux as i64));
        }
        return IVal { kind: IV_OBJ, tm: cx.tim, ty: ety, i: o, f: 0.0 };
    }

    // A MethodInfo object for the extend function (mm, mid): name/arity/is_pub/ret by field name.
    fn ti_method(self: &mut Self, cx: &TiCx, mm: ModuleId, mid: NodeId, hty: TypeId) IVal {
        let yh = *self.p().module_ast_const(cx.tim).type_at(hty);
        if yh.kind != TypeKind::TYPE_STRUCT {
            return none();
        }
        let em = yh.module;
        let en = yh.as_data.decl;
        let fa2 = self.p().module_ast_const(mm);
        let fd = fa2.ext(mid).function;
        let sp = fa2.at_const(fd.name).as_data.name.text;
        let src2 = self.src_of(mm);
        let nmv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, src2.slice(sp.start as usize, sp.end as usize));
        if nmv.kind != IV_OBJ {
            return none();
        }
        let mut ar = fd.params.len as i64;
        if fd.params.len > 0 {
            let p0 = fa2.at_const(fa2.list(fd.params)[0]).as_data.parameter.name;
            if self.span_is(mm, fa2.at_const(p0).as_data.name.text, "self") {
                ar -= 1;
            }
        }
        let mut rtag: i64 = 0;
        if fd.returns.len == 1 {
            let r0 = self.tof(mm, fa2, fa2.list(fd.returns)[0]);
            if r0 != TYPE_NONE {
                let t2 = self.ti_tag(mm, r0, cx.strm, cx.strn, cx.slm, cx.sln);
                if t2 > 0 {
                    rtag = t2;
                }
            }
        }
        let o = self.obj_decl(self.field_count(em, en), em, en);
        if o == 0 {
            return none();
        }
        let i_name = self.ti_findf(em, en, "name");
        let i_ar = self.ti_findf(em, en, "arity");
        let i_pub = self.ti_findf(em, en, "is_pub");
        let i_ret = self.ti_findf(em, en, "ret");
        if i_name < 0 || i_ar < 0 || i_pub < 0 || i_ret < 0 {
            return none();
        }
        self.obj_mut(o).slots.set(i_name as usize, nmv);
        self.obj_mut(o).slots.set(i_ar as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), ar));
        self.obj_mut(o).slots.set(i_pub as usize, iv_bool(0, Ast::builtin(BuiltinType::BT_BOOL), fd.vis == VIS_PUB));
        self.obj_mut(o).slots.set(i_ret as usize, iv_int(cx.tim, cx.kty, rtag));
        return IVal { kind: IV_OBJ, tm: cx.tim, ty: hty, i: o, f: 0.0 };
    }

    // The `@reflect` entries attached to decl `own` in module `dm`, as a MetaInfo slice value;
    // the empty slice when there are none.
    fn ti_meta_slice(self: &mut Self, cx: &TiCx, dm: ModuleId, own: NodeId) IVal {
        let ym = *self.p().module_ast_const(cx.tim).type_at(cx.mety);
        let mem = ym.module;
        let men = ym.as_data.decl;
        let i_name = self.ti_findf(mem, men, "name");
        let i_kind = self.ti_findf(mem, men, "kind");
        let i_b = self.ti_findf(mem, men, "b");
        let i_i = self.ti_findf(mem, men, "i");
        let i_s = self.ti_findf(mem, men, "s");
        if i_name < 0 || i_kind < 0 || i_b < 0 || i_i < 0 || i_s < 0 {
            return none();
        }
        let mut objs = Vector::<IVal>::new();
        let src = self.src_of(dm);
        let da = self.p().module_ast_const(dm);
        let nmetas = if own != NODE_NONE {
            da.metas.len()
        } else {
            0 as usize
        };
        for i in 0..nmetas {
            let ma = *da.metas.at(i);
            if ma.owner != own {
                continue;
            }
            let o = self.obj_decl(self.field_count(mem, men), mem, men);
            if o == 0 {
                return none();
            }
            let nmv = self.ti_str(
                cx.strm,
                cx.strn,
                cx.tim,
                cx.sty,
                src.slice(ma.key.start as usize, ma.key.end as usize),
            );
            let sbytes = if ma.vkind == 2 {
                src.slice(ma.vspan.start as usize, ma.vspan.end as usize)
            } else {
                ""
            };
            let sv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, sbytes);
            if nmv.kind != IV_OBJ || sv.kind != IV_OBJ {
                return none();
            }
            self.obj_mut(o).slots.set(i_name as usize, nmv);
            self.obj_mut(o).slots.set(i_kind as usize, iv_int(cx.tim, cx.mkty, ma.vkind));
            let mut bv: i64 = 0;
            if ma.vkind == 0 {
                bv = ma.ival;
            }
            let mut iv2: i64 = 0;
            if ma.vkind == 1 {
                iv2 = ma.ival;
            }
            self.obj_mut(o).slots.set(i_b as usize, iv_bool(0, Ast::builtin(BuiltinType::BT_BOOL), bv != 0));
            self.obj_mut(o).slots.set(i_i as usize, iv_int(0, Ast::builtin(BuiltinType::BT_I64), iv2));
            self.obj_mut(o).slots.set(i_s as usize, sv);
            objs.push(IVal { kind: IV_OBJ, tm: cx.tim, ty: cx.mety, i: o, f: 0.0 });
        }
        let n2 = objs.len() as u32;
        let blk = self.ti_block(cx.tim, cx.mety, cx.mesz, &objs);
        if blk == 0 && n2 != 0 {
            return none();
        }
        return self.slice_view(cx.tim, cx.mty, blk, 0, n2);
    }

    // Attach decl `own`'s meta slice to a just-built FieldInfo/VariantInfo object; false = failed.
    fn ti_attach_meta(self: &mut Self, cx: &TiCx, member: IVal, dm: ModuleId, own: NodeId) bool {
        let ms = self.ti_meta_slice(cx, dm, own);
        if ms.kind != IV_OBJ {
            return false;
        }
        let o = member.i as u32;
        let op = self.obj_ptr(o);
        if op == null {
            return false;
        }
        let i_m = self.ti_findf(unsafe (*op).dm, unsafe (*op).dn, "meta");
        if i_m < 0 {
            return false;
        }
        self.obj_mut(o).slots.set(i_m as usize, ms);
        return true;
    }

    // The custom attribute entries attached to decl `own` in module `dm`, as an AttrInfo slice value.
    fn ti_attr_slice(self: &mut Self, cx: &TiCx, dm: ModuleId, own: NodeId) IVal {
        let ya = *self.p().module_ast_const(cx.tim).type_at(cx.aety);
        let aem = ya.module;
        let aen = ya.as_data.decl;
        let i_tid = self.ti_findf(aem, aen, "type_id");
        let i_tnm = self.ti_findf(aem, aen, "type_name");
        let i_dat = self.ti_findf(aem, aen, "data");
        if i_tid < 0 || i_tnm < 0 || i_dat < 0 {
            return none();
        }
        let mut exprs = Vector::<NodeId>::new();
        let mut etys = Vector::<TypeId>::new();
        if own != NODE_NONE && dm as usize < self.p().modules.len() && self.p().modules[dm as usize].has_ast {
            let da = self.p().module_ast_const(dm);
            for i in 0..da.custom_attrs.len() {
                let ca = *da.custom_attrs.at(i);
                if ca.owner != own {
                    continue;
                }
                let ety = da.type_of(ca.expr);
                if ety == TYPE_NONE || ety == TYPE_ERROR {
                    continue;
                }
                exprs.push(ca.expr);
                etys.push(ety);
            }
        }
        let mut objs = Vector::<IVal>::new();
        for i in 0..exprs.len() {
            let ety = etys[i];
            let aval = self.run_root(dm, exprs[i]);
            if self.failed || aval.kind == IV_NONE {
                return none();
            }
            let alay = self.lsvc.layout(dm, ety);
            if !alay.ok {
                return none();
            }
            let mut dat_ptr = iv_ptr(0, TYPE_NONE, 0, 0);
            if alay.size > 0 {
                let mut single = Vector::<IVal>::new();
                single.push(aval);
                let ablk = self.ti_block(dm, ety, alay.size, &single);
                if ablk == 0 {
                    return none();
                }
                dat_ptr = iv_ptr(0, TYPE_NONE, ablk, 0);
            }
            let tid = rnd::canon_type_id(self.p(), dm, ety);
            let mut qn = String::new();
            rnd::render_qualified_name(self.p(), self.p().module_ast_const(dm), ety, &mut qn);
            let tnv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, &qn);
            if tnv.kind != IV_OBJ {
                return none();
            }
            let o = self.obj_decl(self.field_count(aem, aen), aem, aen);
            if o == 0 {
                return none();
            }
            self.obj_mut(o).slots.set(i_tid as usize, iv_int(0, Ast::builtin(BuiltinType::BT_U64), tid as i64));
            self.obj_mut(o).slots.set(i_tnm as usize, tnv);
            self.obj_mut(o).slots.set(i_dat as usize, dat_ptr);
            objs.push(IVal { kind: IV_OBJ, tm: cx.tim, ty: cx.aety, i: o, f: 0.0 });
        }
        let n2 = objs.len() as u32;
        let blk = self.ti_block(cx.tim, cx.aety, cx.aesz, &objs);
        if blk == 0 && n2 != 0 {
            return none();
        }
        return self.slice_view(cx.tim, cx.aty, blk, 0, n2);
    }

    // Attach decl `own`'s custom attrs slice to a FieldInfo/VariantInfo/MethodInfo object; false = failed.
    fn ti_attach_attrs(self: &mut Self, cx: &TiCx, member: IVal, dm: ModuleId, own: NodeId) bool {
        let o = member.i as u32;
        let op = self.obj_ptr(o);
        if op == null {
            return false;
        }
        let i_a = self.ti_findf(unsafe (*op).dm, unsafe (*op).dn, "attrs");
        if i_a < 0 {
            return true;
        }
        let sl = self.ti_attr_slice(cx, dm, own);
        if sl.kind != IV_OBJ {
            return false;
        }
        self.obj_mut(o).slots.set(i_a as usize, sl);
        return true;
    }

    // The declaration of struct, enum or instance type `t` of module `m`; NONE for any other type.
    const fn nominal(self: &Self, m: ModuleId, t: TypeId) DefId {
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        let mut it = TyInstance {};
        if a.targs_of(t, &mut it) {
            return DefId { module: it.module, node: it.decl };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return DefId { module: y.module, node: y.as_data.decl };
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    /// `type_info::<T>()`: build the TypeInfo object graph for the CONCRETE (tm, tt), against the
    /// TypeInfo decl (tim, tin) named by the intrinsic's result type; every other decl the graph
    /// uses (str, TypeTag, Slice, FieldInfo, VariantInfo, MetaInfo, MethodInfo) is derived from
    /// the TypeInfo declaration's own field types.
    fn type_info_decl(self: &mut Self, m: ModuleId, tim: ModuleId, tin: NodeId, rty: TypeId, tm: ModuleId, tt: TypeId) IVal {
        let da = self.p().module_ast_const(tim);
        let mut sty = TYPE_NONE; // str
        let mut kty = TYPE_NONE; // TypeTag
        let mut flty = TYPE_NONE; // Slice<FieldInfo>
        let mut vrty = TYPE_NONE; // Slice<VariantInfo>
        let mut mty = TYPE_NONE; // Slice<MetaInfo>
        let mut mmty = TYPE_NONE; // Slice<MethodInfo>
        let mut aty = TYPE_NONE; // Slice<AttrInfo>
        let tims = da.ext(tin).aggregate.members;
        for i in 0..tims.len {
            let fid = da.list(tims)[i as usize];
            if da.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fnm = da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text;
            let fty = self.tof(tim, da, da.at_const(fid).as_data.field.ty);
            if self.span_is(tim, fnm, "name") {
                sty = fty;
            } else if self.span_is(tim, fnm, "kind") {
                kty = fty;
            } else if self.span_is(tim, fnm, "fields") {
                flty = fty;
            } else if self.span_is(tim, fnm, "variants") {
                vrty = fty;
            } else if self.span_is(tim, fnm, "meta") {
                mty = fty;
            } else if self.span_is(tim, fnm, "methods") {
                mmty = fty;
            } else if self.span_is(tim, fnm, "attrs") {
                aty = fty;
            }
        }
        if sty == TYPE_NONE || kty == TYPE_NONE || flty == TYPE_NONE || vrty == TYPE_NONE {
            return none();
        }
        let ys = *da.type_at(sty);
        if ys.kind != TypeKind::TYPE_STRUCT {
            return none();
        }
        let strm = ys.module;
        let strn = ys.as_data.decl;
        let yf = *da.type_at(flty);
        let yv = *da.type_at(vrty);
        if yf.kind != TypeKind::TYPE_INSTANCE || yv.kind != TypeKind::TYPE_INSTANCE {
            return none();
        }
        let fit = *da.instance(yf.as_data.inst);
        let vit = *da.instance(yv.as_data.inst);
        let slm = fit.module;
        let sln = fit.decl;
        let fity = fit.args[0]; // FieldInfo, in tim's pool
        let vity = vit.args[0]; // VariantInfo, in tim's pool
        // MetaInfo's type, its `kind` enum's type, and its element size, all from the decls.
        let mut mety = TYPE_NONE;
        let mut mkty = TYPE_NONE;
        let mut mesz: u64 = 0;
        if mty != TYPE_NONE {
            let ym0 = *da.type_at(mty);
            if ym0.kind == TypeKind::TYPE_INSTANCE {
                let mit = *da.instance(ym0.as_data.inst);
                mety = mit.args[0];
                let ymm = *da.type_at(mety);
                if ymm.kind == TypeKind::TYPE_STRUCT {
                    let mem0 = ymm.module;
                    let men0 = ymm.as_data.decl;
                    let mma = self.p().module_ast_const(mem0);
                    let mms = mma.ext(men0).aggregate.members;
                    for q in 0..mms.len {
                        let mfid = mma.list(mms)[q as usize];
                        if mma.at_const(mfid).kind != NodeKind::NODE_FIELD {
                            continue;
                        }
                        if self.span_is(
                            mem0,
                            mma.at_const(mma.at_const(mfid).as_data.field.name).as_data.name.text,
                            "kind",
                        ) {
                            mkty = self.tof(mem0, mma, mma.at_const(mfid).as_data.field.ty);
                        }
                    }
                    let mlay = self.lsvc.layout_of(tim, mety, null, 0);
                    if mlay.ok {
                        mesz = mlay.size;
                    }
                }
            }
            if mety == TYPE_NONE || mkty == TYPE_NONE || mesz == 0 {
                mety = TYPE_NONE;
            }
        }
        // AttrInfo's type and element size, schema-driven like meta.
        let mut aety = TYPE_NONE;
        let mut aesz: u64 = 0;
        if aty != TYPE_NONE {
            let ya0 = *da.type_at(aty);
            if ya0.kind == TypeKind::TYPE_INSTANCE {
                let ait = *da.instance(ya0.as_data.inst);
                aety = ait.args[0];
                if da.type_at(aety).kind == TypeKind::TYPE_STRUCT {
                    let alay = self.lsvc.layout_of(tim, aety, null, 0);
                    if alay.ok {
                        aesz = alay.size;
                    }
                }
            }
            if aety == TYPE_NONE || aesz == 0 {
                aety = TYPE_NONE;
            }
        }
        let cx = TiCx {
            tim: tim,
            strm: strm,
            strn: strn,
            slm: slm,
            sln: sln,
            sty: sty,
            kty: kty,
            mety: mety,
            mkty: mkty,
            mty: mty,
            mesz: mesz,
            aety: aety,
            aty: aty,
            aesz: aesz,
        };
        // MethodInfo's type and element size, schema-driven like meta.
        let mut mhty = TYPE_NONE;
        let mut mhsz: u64 = 0;
        if mmty != TYPE_NONE {
            let yh0 = *da.type_at(mmty);
            if yh0.kind == TypeKind::TYPE_INSTANCE {
                let hit = *da.instance(yh0.as_data.inst);
                mhty = hit.args[0];
                if da.type_at(mhty).kind == TypeKind::TYPE_STRUCT {
                    let hlay = self.lsvc.layout_of(tim, mhty, null, 0);
                    if hlay.ok {
                        mhsz = hlay.size;
                    }
                }
            }
            if mhty == TYPE_NONE || mhsz == 0 {
                mhty = TYPE_NONE;
            }
        }
        let tag = self.ti_tag(tm, tt, strm, strn, slm, sln);
        if tag < 0 {
            return none();
        }
        // Size and align; void is the one kind with no C layout.
        let mut size: u64 = 0;
        let mut align: u64 = 1;
        if tag != 0 {
            let lay0 = self.lsvc.layout(tm, tt);
            if !lay0.ok {
                return none();
            }
            size = lay0.size;
            align = lay0.align;
        }
        // Name: builtin spelling, or the decl's declared name; anonymous kinds stay "".
        let y = *self.p().module_ast_const(tm).type_at(tt);
        let yd = self.nominal(tm, tt);
        let mut nm = "";
        if y.kind == TypeKind::TYPE_BUILTIN {
            nm = bt_name(y.builtin());
        } else if yd.node != NODE_NONE {
            let na = self.p().module_ast_const(yd.module);
            let sp = na.at_const(na.ext_name(yd.node)).as_data.name.text;
            nm = self.src_of(yd.module).slice(sp.start as usize, sp.end as usize);
        }
        // Fields (struct/tuple/union) and variants (enum).
        let mut nfields: u32 = 0;
        let mut fblock: u32 = 0;
        let mut nvars: u32 = 0;
        let mut vblock: u32 = 0;
        if tag == 12 || tag == 13 || tag == 14 {
            let dm2 = yd.module;
            let dn2 = yd.node;
            let mut envp: *const lay::LayoutEnv = null;
            let mut frame = lay::LayoutEnv { parent: null, pmod: 0, argm: tm, n: 0 };
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.p().module_ast_const(tm).instance(y.as_data.inst);
                frame = lay::inst_frame(self.p().module_ast_const(dm2), &it, tm, null);
                envp = &frame;
            }
            let fesz = self.lsvc.layout_of(tim, fity, null, 0);
            if !fesz.ok {
                return none();
            }
            let da2 = self.p().module_ast_const(dm2);
            let agg = da2.ext_agg(dn2);
            let is_tuple = agg.is_tuple;
            let fs = agg.members;
            let mut fobjs = Vector::<IVal>::new();
            // The fields list in declared order, each at its offset in layout order.
            let mut placed = Vector::<lay::MemberAt>::new();
            if !self.lsvc.decl_members(dm2, dn2, envp, &mut placed) {
                return none();
            }
            for i in 0..fs.len {
                let fid = da2.list(fs)[i as usize];
                if !is_tuple && da2.at_const(fid).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let ft = self.tof(dm2, da2, da2.member_type_node(fid, is_tuple));
                let fl = self.lsvc.layout_of(dm2, ft, envp, 1);
                if ft == TYPE_NONE || !fl.ok {
                    return none();
                }
                let mut off: u64 = 0;
                for k in 0..placed.len() {
                    if placed[k].pos == i {
                        off = placed[k].off;
                    }
                }
                let mut fname = "";
                let mut tbuf: [u8; 32] = [0; 32];
                if is_tuple {
                    fname = ti_tuple_name(&mut tbuf[0], fobjs.len() as u32);
                } else {
                    let sp = da2.at_const(da2.at_const(fid).as_data.field.name).as_data.name.text;
                    let src2 = self.src_of(dm2);
                    fname = src2.slice(sp.start as usize, sp.end as usize);
                }
                // The field type's own tag, through the instance's substitution; advisory, so an
                // untaggable field type degrades to Void rather than failing the whole descriptor.
                let mut frm: ModuleId = 0;
                let mut frt = TYPE_NONE;
                let mut ftag: i64 = 0;
                if self.ti_env_ty(dm2, ft, envp, &mut frm, &mut frt) {
                    ftag = self.ti_tag(frm, frt, strm, strn, slm, sln);
                    if ftag < 0 {
                        ftag = 0;
                    }
                }
                let fv = self.ti_member(&cx, fity, fname, off, fl.size, 0, ftag as u64);
                if !self.ti_push_entry(&cx, mety, fv, dm2, fid, &mut fobjs) {
                    return none();
                }
            }
            if !self.ti_finish_block(tim, fity, fesz.size, &fobjs, &mut nfields, &mut fblock) {
                return none();
            }
        }
        if tag == 15 {
            let dm2 = yd.module;
            let dn2 = yd.node;
            let vesz = self.lsvc.layout_of(tim, vity, null, 0);
            if !vesz.ok {
                return none();
            }
            let da2 = self.p().module_ast_const(dm2);
            let vs = da2.ext(dn2).aggregate.members;
            let mut vobjs = Vector::<IVal>::new();
            let mut vtag: i64 = 0 - 1;
            for i in 0..vs.len {
                let vid = da2.list(vs)[i as usize];
                if !self.discr(dm2, vid, vtag, &mut vtag) {
                    return none();
                }
                let sp = da2.at_const(da2.at_const(vid).as_data.variant.name).as_data.name.text;
                let src2 = self.src_of(dm2);
                let vv = self.ti_member(
                    &cx,
                    vity,
                    src2.slice(sp.start as usize, sp.end as usize),
                    0,
                    0,
                    vtag,
                    da2.at_const(vid).as_data.variant.payload.len,
                );
                if !self.ti_push_entry(&cx, mety, vv, dm2, vid, &mut vobjs) {
                    return none();
                }
            }
            if !self.ti_finish_block(tim, vity, vesz.size, &vobjs, &mut nvars, &mut vblock) {
                return none();
            }
        }
        // Methods: every `extend` function declared for a decl-backed or builtin T, across all
        // modules in load order, declaration order within a module.
        let mut nmeths: u32 = 0;
        let mut hblock: u32 = 0;
        if mhty != TYPE_NONE {
            let dm3 = yd.module;
            let dn3 = yd.node;
            let bb2 = if y.kind == TypeKind::TYPE_BUILTIN {
                y.builtin()
            } else {
                BuiltinType::BT_COUNT
            };
            if dn3 != NODE_NONE || bb2 != BuiltinType::BT_COUNT {
                let mut hobjs = Vector::<IVal>::new();
                let nmods = self.p().modules.len();
                for q in 0..nmods {
                    let qm = q as ModuleId;
                    let qa = self.p().module_ast_const(qm);
                    if qa.nodes.len() == 0 {
                        continue;
                    }
                    let items = qa.at_const(qa.root).as_data.program.items;
                    for i3 in 0..items.len {
                        let iid = qa.list(items)[i3 as usize];
                        if qa.at_const(iid).kind == NodeKind::NODE_EXTEND && self.extend_matches_recv(
                            qm,
                            qa,
                            qa.ext(iid).extend_def.target_type,
                            dm3,
                            dn3,
                            bb2,
                        ) && !self.ti_collect_methods(&cx, qm, iid, mety, mhty, &mut hobjs) {
                            return none();
                        }
                    }
                }
                // The methods of the generic conformances whose bounds the type satisfies.
                let mut own = bcf::Owner::new(self.pkg);
                let mut bl = Vector::<DefId>::new();
                self.rt_blanket_confs(&mut own, tm, tt, DefId { module: 0, node: NODE_NONE }, 0, &mut bl);
                for bi in 0..bl.len() {
                    if !self.ti_collect_methods(&cx, bl.at(bi).module, bl.at(bi).node, mety, mhty, &mut hobjs) {
                        return none();
                    }
                }
                if !self.ti_finish_block(tim, mhty, mhsz, &hobjs, &mut nmeths, &mut hblock) {
                    return none();
                }
            }
        }
        // Element tag and array length; advisory like a field's kind, so Void on the untaggable.
        let mut etag: i64 = 0;
        let mut alen: u64 = 0;
        let mut ety2 = TYPE_NONE;
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            ety2 = y.as_data.elem;
        } else if y.arr_like() {
            ety2 = y.as_data.arr.elem;
            alen = self.arr_count(tm, &y, 0, NODE_NONE, 0, null, null).max(0) as u64;
        } else if tag == 10 && y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(tm).instance(y.as_data.inst);
            if it.n > 0 {
                ety2 = it.args[0];
            }
        }
        if ety2 != TYPE_NONE {
            etag = self.ti_tag(tm, ety2, strm, strn, slm, sln);
            if etag < 0 {
                etag = 0;
            }
        }
        // Assemble: the two slices, then the TypeInfo struct itself.
        let fsl = self.slice_view(tim, flty, fblock, 0, nfields);
        let vsl = self.slice_view(tim, vrty, vblock, 0, nvars);
        let nmv = self.ti_str(strm, strn, tim, sty, nm);
        if fsl.kind != IV_OBJ || vsl.kind != IV_OBJ || nmv.kind != IV_OBJ {
            return none();
        }
        let to = self.obj_decl(self.field_count(tim, tin), tim, tin);
        if to == 0 {
            return none();
        }
        let i_name = self.ti_findf(tim, tin, "name");
        let i_kind = self.ti_findf(tim, tin, "kind");
        let i_size = self.ti_findf(tim, tin, "size");
        let i_align = self.ti_findf(tim, tin, "align");
        let i_elem = self.ti_findf(tim, tin, "elem");
        let i_len = self.ti_findf(tim, tin, "len");
        let i_fields = self.ti_findf(tim, tin, "fields");
        let i_vars = self.ti_findf(tim, tin, "variants");
        if i_name < 0 || i_kind < 0 || i_size < 0 || i_align < 0 || i_elem < 0 || i_len < 0 || i_fields < 0 || i_vars < 0 {
            return none();
        }
        self.obj_mut(to).slots.set(i_elem as usize, iv_int(tim, kty, etag));
        self.obj_mut(to).slots.set(i_len as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), alen as i64));
        self.obj_mut(to).slots.set(i_name as usize, nmv);
        let i_qual = self.ti_findf(tim, tin, "qualified_name");
        if i_qual >= 0 {
            let mut qn = String::new();
            rnd::render_qualified_name(self.p(), self.p().module_ast_const(tm), tt, &mut qn);
            let qv = self.ti_str(strm, strn, tim, sty, &qn);
            if qv.kind != IV_OBJ {
                return none();
            }
            self.obj_mut(to).slots.set(i_qual as usize, qv);
        }
        self.obj_mut(to).slots.set(i_kind as usize, iv_int(tim, kty, tag));
        self.obj_mut(to).slots.set(i_size as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), size as i64));
        self.obj_mut(to).slots.set(i_align as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), align as i64));
        self.obj_mut(to).slots.set(i_fields as usize, fsl);
        self.obj_mut(to).slots.set(i_vars as usize, vsl);
        if mety != TYPE_NONE {
            // the TYPE declaration's own `@reflect` entries (a non-decl kind matches nothing)
            let tms = self.ti_meta_slice(&cx, yd.module, yd.node);
            let i_meta = self.ti_findf(tim, tin, "meta");
            if tms.kind != IV_OBJ || i_meta < 0 {
                return none();
            }
            self.obj_mut(to).slots.set(i_meta as usize, tms);
        }
        if mhty != TYPE_NONE {
            let hsl = self.slice_view(tim, mmty, hblock, 0, nmeths);
            let i_meth = self.ti_findf(tim, tin, "methods");
            if hsl.kind != IV_OBJ || i_meth < 0 {
                return none();
            }
            self.obj_mut(to).slots.set(i_meth as usize, hsl);
        }
        if aety != TYPE_NONE {
            let tas = self.ti_attr_slice(&cx, yd.module, yd.node);
            let i_attrs = self.ti_findf(tim, tin, "attrs");
            if tas.kind != IV_OBJ || i_attrs < 0 {
                return none();
            }
            self.obj_mut(to).slots.set(i_attrs as usize, tas);
        }
        return IVal { kind: IV_OBJ, tm: m, ty: rty, i: to, f: 0.0 };
    }

    fn ti_push_entry(self: &mut Self, cx: &TiCx, mety: TypeId, v: IVal, m: ModuleId, id: NodeId, out: &mut Vector<IVal>) bool {
        if v.kind != IV_OBJ || mety != TYPE_NONE && !self.ti_attach_meta(cx, v, m, id) {
            return false;
        }
        if cx.aety != TYPE_NONE && !self.ti_attach_attrs(cx, v, m, id) {
            return false;
        }
        out.push(v);
        return true;
    }

    fn ti_finish_block(
        self: &mut Self,
        tim: ModuleId,
        ety: TypeId,
        esz: u64,
        objs: &Vector<IVal>,
        n: &mut u32,
        blk: &mut u32,
    ) bool {
        *n = objs.len() as u32;
        *blk = self.ti_block(tim, ety, esz, objs);
        return *blk != 0 || *n == 0;
    }

    fn ti_collect_methods(
        self: &mut Self,
        cx: &TiCx,
        qm: ModuleId,
        ext: NodeId,
        mety: TypeId,
        mhty: TypeId,
        out: &mut Vector<IVal>,
    ) bool {
        let qa = self.p().module_ast_const(qm);
        let ms = qa.ext(ext).extend_def.items;
        for k in 0..ms.len {
            let mid = qa.list(ms)[k as usize];
            if qa.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let hv = self.ti_method(cx, qm, mid, mhty);
            if !self.ti_push_entry(cx, mety, hv, qm, mid, out) {
                return false;
            }
        }
        return true;
    }
}

struct CapEntry {
    map: u32,
    embp: u32,
    embs: u32,
    hintm: ModuleId,
    hintt: TypeId,
    alias: u32,
}

fn cap_grow(ents: &mut Vector<CapEntry>, n: usize) {
    while ents.len() <= n {
        ents.push(CapEntry { map: 0, embp: 0, embs: 0, hintm: 0, hintt: TYPE_NONE, alias: 0 });
    }
}

// The call memo's hash over every semantic input: the callee and each argument's kind, type
// module, type, and bits.
const fn memo_key(fm: ModuleId, fnode: NodeId, args: &Vector<IVal>) u64 {
    let mut k: u64 = 0xcbf29ce484222325u64;
    k = (k ^ fm as u64).wrapping_mul(1099511628211u64);
    k = (k ^ fnode as u64).wrapping_mul(1099511628211u64);
    for i in 0..args.len() {
        let av = *args.at(i);
        k = (k ^ av.kind as u64).wrapping_mul(1099511628211u64);
        k = (k ^ av.tm as u64).wrapping_mul(1099511628211u64);
        k = (k ^ av.ty as u64).wrapping_mul(1099511628211u64);
        k = (k ^ av.i as u64).wrapping_mul(1099511628211u64);
        k = (k ^ f64_bits(av.f)).wrapping_mul(1099511628211u64);
    }
    return k;
}

// Bit-exact value identity: a float compares by encoding, so -0.0 and each NaN stay distinct.
const fn same_ival(a: IVal, b: IVal) bool {
    return a.kind == b.kind && a.tm == b.tm && a.ty == b.ty && a.i == b.i && f64_bits(a.f) == f64_bits(b.f);
}

extend SSlot {
    /// The SK_FLOAT value.
    pub(package) const fn f(self: &Self) f64 {
        return f64_from_bits(self.i as u64);
    }

    /// The SK_AGG statics index of the embedded object.
    pub(package) const fn child(self: &Self) u32 {
        return self.i as u32;
    }
}

// ---- register bytecode VM integration -----------------------------------------------------------

const VM_MAX_LOCALS: usize = 250;
const VM_SCRATCH2: u8 = 252;
const VM_SCRATCH0: u8 = 253;
const VM_SCRATCH1: u8 = 254;

const fn bt_fixed_int(b: BuiltinType) bool {
    return bt_signed(b) || bt_unsigned(b);
}

const fn vm_val_to_u64(kind: u8, v: IVal, out: &mut u64) bool {
    if kind == vm::RK_INT {
        if v.kind != IV_INT {
            return false;
        }
        *out = v.i as u64;
        return true;
    }
    if kind == vm::RK_BOOL {
        if v.kind != IV_BOOL {
            return false;
        }
        *out = (v.i != 0) as u64;
        return true;
    }
    if kind == vm::RK_F64 {
        if v.kind != IV_FLOAT {
            return false;
        }
        *out = v.f.to_bits();
        return true;
    }
    if kind == vm::RK_F32 {
        if v.kind != IV_FLOAT {
            return false;
        }
        if v.f != v.f && v.i >> 32 == 1 {
            *out = v.i as u64 & 0xFFFFFFFF;
        } else {
            *out = f32_bits(v.f as f32);
        }
        return true;
    }
    return false;
}

const fn vm_u64_to_val(m: ModuleId, kind: u8, ty: TypeId, raw: u64) IVal {
    if kind == vm::RK_INT {
        return iv_int(m, ty, raw as i64);
    }
    if kind == vm::RK_BOOL {
        return iv_bool(m, ty, raw != 0);
    }
    if kind == vm::RK_F64 {
        return iv_float(m, ty, f64::from_bits(raw));
    }
    if kind == vm::RK_F32 {
        let mut v = iv_float(m, ty, f32_from_bits(raw as u32));
        if v.f != v.f {
            v.i = 1i64 << 32 | (raw & 0xFFFFFFFF) as i64;
        }
        return v;
    }
    return none();
}

const fn vm_refresh_env(vm: *mut vm::VmState, interp: &Interp) {
    let env = unsafe (*vm).env;
    if env != 0 {
        unsafe {
            (*vm).env_slots = (*interp.obj_ptr(env)).slots.as_mut_ptr();
        }
    }
}

const fn vm_sync_reg_out(vm: *mut vm::VmState, regs: *mut u64, r: usize) {
    let prog = unsafe &*(*vm).prog;
    if r >= prog.n_locals as usize {
        return;
    }
    let rm = *prog.meta.at(r);
    if rm.kind == vm::RK_BOXED {
        return;
    }
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    unsafe {
        slots[r] = vm_u64_to_val(b.module, rm.kind, rm.ty, regs[r]);
    }
}

const fn vm_sync_reg_in(vm: *mut vm::VmState, regs: *mut u64, r: usize) bool {
    let prog = unsafe &*(*vm).prog;
    if r >= prog.n_locals as usize {
        return true;
    }
    let rm = *prog.meta.at(r);
    if rm.kind == vm::RK_BOXED {
        return true;
    }
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let mut u: u64 = 0;
    if !vm_val_to_u64(rm.kind, unsafe slots[r], &mut u) {
        let interp = unsafe &mut *((*vm).ctx as *mut Interp);
        let _ = interp.bail();
        return false;
    }
    unsafe {
        regs[r] = u;
    }
    return true;
}

@cold
fn vm_exec_fb_stmt(vm: *mut vm::VmState, stmt_idx: u32) bool {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let s = b.stmt(stmt_idx);
    let v = interp.rvalue(b, env, s.rvalue);
    if interp.failed {
        interp.note_unsup(
            b.module,
            s.span,
            b.rvalue(s.rvalue).kind,
            ir::IR_NONE as u8,
            DefId { module: 0, node: NODE_NONE },
        );
        vm_refresh_env(vm, interp);
        return false;
    }
    interp.write_place(b, env, s.place, v);
    vm_refresh_env(vm, interp);
    return !interp.failed;
}

@cold
fn vm_idx_get_slow(vm: *mut vm::VmState, regs: *mut u64, dst: usize, dst_kind: u8, idx_r: usize, opid: u32) bool {
    vm_sync_reg_out(vm, regs, idx_r);
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let v = interp.operand(b, env, opid);
    vm_refresh_env(vm, interp);
    if interp.failed {
        return false;
    }
    let mut u: u64 = 0;
    if !vm_val_to_u64(dst_kind, v, &mut u) {
        let _ = interp.bail();
        return false;
    }
    unsafe {
        regs[dst] = u;
    }
    return true;
}

@cold
fn vm_idx_set_slow(vm: *mut vm::VmState, regs: *mut u64, idx_r: usize, val_r: usize, val_kind: u8, pid: u32) bool {
    vm_sync_reg_out(vm, regs, idx_r);
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let v = vm_u64_to_val(b.module, val_kind, b.place(pid).ty, unsafe regs[val_r]);
    interp.write_place(b, env, pid, v);
    vm_refresh_env(vm, interp);
    return !interp.failed;
}

@cold
fn vm_field_get_slow(vm: *mut vm::VmState, regs: *mut u64, dst: usize, dst_kind: u8, opid: u32) bool {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let v = interp.operand(b, env, opid);
    vm_refresh_env(vm, interp);
    if interp.failed {
        return false;
    }
    let mut u: u64 = 0;
    if !vm_val_to_u64(dst_kind, v, &mut u) {
        let _ = interp.bail();
        return false;
    }
    unsafe {
        regs[dst] = u;
    }
    return true;
}

@cold
fn vm_field_set_slow(vm: *mut vm::VmState, regs: *mut u64, val_r: usize, val_kind: u8, pid: u32) bool {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let v = vm_u64_to_val(b.module, val_kind, b.place(pid).ty, unsafe regs[val_r]);
    interp.write_place(b, env, pid, v);
    vm_refresh_env(vm, interp);
    return !interp.failed;
}

@cold
fn vm_exec_fb_term(vm: *mut vm::VmState, blk: u32, next_blk: &mut u32) u32 {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let t = b.block(blk).term;
    if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP {
        *next_blk = t.t0;
        if (*next_blk) as usize >= b.blocks_len() {
            let _ = interp.bail();
            return 2;
        }
        return 0;
    }
    if t.kind == ir::TM_SWITCH {
        let d = interp.operand(b, env, t.a);
        vm_refresh_env(vm, interp);
        if interp.failed || d.kind != IV_INT && d.kind != IV_BOOL {
            let _ = interp.bail();
            interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
            return 2;
        }
        let mut target = t.t0;
        for k in 0..t.sw_len {
            let pair = b.switch_pair((t.sw_start + k) as usize);
            if (pair >> 32) as i64 == (d.i & 0xFFFFFFFF) {
                target = (pair & 0xFFFFFFFFu64) as u32;
                break;
            }
        }
        if target as usize >= b.blocks_len() {
            let _ = interp.bail();
            return 2;
        }
        *next_blk = target;
        return 0;
    }
    if t.kind == ir::TM_ASSERT {
        if t.proved == ir::CP_ASSUME {
            *next_blk = t.t0;
            return 0;
        }
        let c = interp.operand(b, env, t.a);
        vm_refresh_env(vm, interp);
        if c.kind != IV_BOOL || c.i == 0 {
            if interp.pa_on && !interp.failed && c.kind == IV_BOOL {
                interp.assert_failed(b, blk, t.span);
            }
            let _ = interp.bail();
            return 2;
        }
        *next_blk = t.t0;
        return 0;
    }
    if t.kind == ir::TM_CALL {
        if !interp.call(b, env, &t) {
            interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
            vm_refresh_env(vm, interp);
            return 2;
        }
        vm_refresh_env(vm, interp);
        *next_blk = t.t0;
        return 0;
    }
    if t.kind == ir::TM_RETURN {
        let prog = unsafe &*(*vm).prog;
        interp.rets.truncate(0);
        let slots = (unsafe (*vm).env_slots) as *mut IVal;
        for ri in 0..prog.n_returns {
            interp.rets.push(unsafe slots[ri as usize]);
        }
        return 1;
    }
    let _ = interp.bail();
    interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
    return 2;
}

@cold
fn vm_call_direct_fallback(vm: *mut vm::VmState, regs: *mut u64, ci: usize) u32 {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let prog = unsafe &*(*vm).prog;
    let site = *prog.calls.at(ci);
    let mut args = Vector::<IVal>::new();
    switch interp.argpool.pop() {
        Some(v) => {
            args = v;
        },
        None => {},
    }
    args.clear();
    for k in 0..site.argc as usize {
        let raw = unsafe regs[site.args[k] as usize];
        args.push(vm_u64_to_val(b.module, site.arg_kinds[k], site.arg_tys[k], raw));
    }
    let mkey = memo_key(site.fm, site.fnode, &args);
    let mut hv = none();
    if interp.call_memo.find(mkey, site.fm, site.fnode, &args, &mut hv) {
        if interp.reads != null || interp.rd_cap != 0 {
            interp.note_read(site.fm, site.fnode);
        }
        if interp.dyn_rec && interp.cur_item != loader::ITEM_NONE {
            interp.note_body_edge(site.fm, site.fnode);
        }
        interp.argpool.push(args);
        if site.has_dst {
            let mut u: u64 = 0;
            if !vm_val_to_u64(site.dst_kind, hv, &mut u) {
                let _ = interp.bail();
                return 2;
            }
            unsafe {
                regs[site.dst_reg as usize] = u;
            }
        }
        return 0;
    }
    let empty = Vector::<ISub>::new();
    let bidx = interp.body_of(site.fm, site.fnode, &empty, false);
    if bidx < 0 {
        interp.argpool.push(args);
        if site.is_constfn {
            interp.constfn_fail();
        }
        let _ = interp.fail();
        let t = b.block(site.blk).term;
        interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
        return 2;
    }
    if interp.nframes >= IT_MAX_FRAMES {
        interp.argpool.push(args);
        interp.it_trap(IT_TRAP_BUDGET_DEPTH, "const-eval call depth exceeded");
        return 2;
    }
    let bb = interp.body_at(bidx);
    let sb0 = interp.subst.len();
    let prev_base = interp.sub_base;
    interp.sub_base = sb0;
    interp.fstack[interp.nframes as usize] = DefId { module: site.fm, node: site.fnode };
    interp.nframes += 1;
    let l0 = interp.lvl;
    let a0 = interp.alog.len();
    interp.lvl = interp.nframes as u8;
    interp.ndepth += 1;
    let r = interp.run_bidx(bidx, unsafe &*bb, &args);
    interp.ndepth -= 1;
    interp.lvl = l0;
    interp.region_close(a0, interp.nframes as u8, l0);
    interp.nframes -= 1;
    interp.sub_base = prev_base;
    interp.subst.truncate(sb0);
    vm_refresh_env(vm, interp);
    if interp.failed {
        interp.argpool.push(args);
        if site.is_constfn {
            interp.constfn_fail();
        } else if interp.trap_kind != IT_TRAP_PANIC && !it_trap_is_ub(interp.trap_kind) {
            interp.trap_in_constfn = false;
        }
        let t = b.block(site.blk).term;
        interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
        return 2;
    }
    if args.len() == 0 && !interp.deferred {
        interp.ran0.insert(site.fm as u64 << 32 | site.fnode as u64);
    }
    if r.kind != IV_OBJ && r.kind != IV_PTR && !interp.deferred {
        interp.call_memo.put(mkey, site.fm, site.fnode, &args, r);
    }
    interp.argpool.push(args);
    if site.has_dst {
        let mut u: u64 = 0;
        if !vm_val_to_u64(site.dst_kind, r, &mut u) {
            let _ = interp.bail();
            return 2;
        }
        unsafe {
            regs[site.dst_reg as usize] = u;
        }
    }
    if interp.max_steps <= interp.steps || interp.max_steps - interp.steps < (unsafe (*vm).steps_left) as u32 {
        return 1;
    }
    return 0;
}

fn vm_exec_call_direct(vm: *mut vm::VmState, regs: *mut u64, tab: *const vm::OpTab, ci: u32) u32 {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let prog = unsafe &mut *(*vm).prog;
    let mut site = *prog.calls.at(ci as usize);
    if site.bidx == -1 {
        let empty = Vector::<ISub>::new();
        let bidx = interp.body_of(site.fm, site.fnode, &empty, false);
        if bidx < 0 {
            return vm_call_direct_fallback(vm, regs, ci as usize);
        }
        let bb = interp.body_at(bidx);
        let cp = interp.bc_ensure_bidx(bidx, unsafe &*bb);
        let mut ok_direct = cp != null && unsafe (*cp).pure_scalar && unsafe (*cp).n_args == site.argc as u32;
        if ok_direct {
            let cpr = unsafe &*cp;
            for k in 0..site.argc as usize {
                if cpr.meta[cpr.n_returns as usize + k].kind != site.arg_kinds[k] {
                    ok_direct = false;
                }
            }
            if site.has_dst {
                if cpr.n_returns != 1 || cpr.meta[0].kind != site.dst_kind {
                    ok_direct = false;
                }
            } else if cpr.n_returns > 1 {
                ok_direct = false;
            }
        }
        if ok_direct {
            site.bidx = bidx;
            prog.calls.index_mut(ci as usize).bidx = bidx;
        } else {
            site.bidx = -2;
            prog.calls.index_mut(ci as usize).bidx = -2;
            return vm_call_direct_fallback(vm, regs, ci as usize);
        }
    } else if site.bidx < 0 {
        return vm_call_direct_fallback(vm, regs, ci as usize);
    }
    let bidx = site.bidx;
    if interp.reads != null || interp.rd_cap != 0 {
        interp.note_read(site.fm, site.fnode);
    }
    if interp.dyn_rec && interp.cur_item != loader::ITEM_NONE {
        interp.note_body_edge(site.fm, site.fnode);
    }
    let si = bidx as usize;
    if interp.copy_kept && (interp.body_slot[si] & BODY_KEPT) != 0 {
        let owned = interp.own_kept(interp.body_slot[si] & BODY_MASK);
        interp.body_slot.set(si, owned);
    }
    let cp = interp.bc_get_bidx(bidx);
    if cp == null {
        return vm_call_direct_fallback(vm, regs, ci as usize);
    }
    let cpr = unsafe &*cp;
    // Non-leaf or looped pure-scalar callees use CallMemo (preserves O(n) for recursive const fns).
    if !cpr.is_leaf || cpr.has_loop {
        return vm_call_direct_fallback(vm, regs, ci as usize);
    }
    if interp.nframes >= IT_MAX_FRAMES {
        interp.it_trap(IT_TRAP_BUDGET_DEPTH, "const-eval call depth exceeded");
        return 2;
    }
    let cb = interp.body_at(bidx);
    let mut cregs: [u64; 64] = [0u64; 64];
    let nret = cpr.n_returns as usize;
    for k in 0..site.argc as usize {
        cregs[nret + k] = unsafe regs[site.args[k] as usize];
    }
    let nl = cpr.n_regs as usize;
    for k in 0..cpr.init_consts.len() {
        cregs[nl + k] = *cpr.init_consts.at(k);
    }
    let sb0 = interp.subst.len();
    let prev_base = interp.sub_base;
    interp.sub_base = sb0;
    interp.fstack[interp.nframes as usize] = DefId { module: site.fm, node: site.fnode };
    interp.nframes += 1;
    interp.ndepth += 1;
    interp.in_run += 1;
    let rem0 = unsafe (*vm).steps_left;
    let base_ip = cpr.code.as_ptr();
    let entry_pc = cpr.blk_pc[(unsafe (*cb).entry) as usize] as usize;
    let mut cvm = vm::VmState {
        ctx: unsafe (*vm).ctx,
        body: cb,
        env: 0,
        env_slots: null,
        consts: cpr.consts.as_ptr(),
        ip_base: base_ip,
        ip_out: base_ip,
        steps_left: rem0,
        aux_u32: 0,
        ref_mask: 0,
        prog: cp,
        fm_refused: unsafe (*vm).fm_refused,
        flat_arrs: [vm::FlatArr { ptr: null, len: 0 }; 4],
        flat_base: [null as *mut u64; 4],
    };
    let mut st = vm::enter(
        &mut cvm,
        unsafe {
            base_ip + entry_pc
        },
        &mut cregs[0],
        tab,
    );
    let mut yielded = false;
    while st == vm::VM_YIELD {
        let used = if !yielded {
            rem0 - cvm.steps_left
        } else {
            vm::VM_SLICE - cvm.steps_left
        } as u32;
        yielded = true;
        interp.steps += used;
        interp.ticks += used;
        if interp.steps > interp.max_steps {
            interp.it_trap(IT_TRAP_BUDGET_STEPS, "const-eval step budget exceeded");
            st = vm::VM_FAIL;
            break;
        }
        if loader::stop_now() {
            interp.it_trap(IT_TRAP_BUDGET_STEPS, "the API request that runs the evaluation stopped it");
            st = vm::VM_FAIL;
            break;
        }
        let rem_budget = interp.max_steps - interp.steps;
        let next_slice = if rem_budget < vm::VM_SLICE as u32 {
            if rem_budget == 0 {
                1
            } else {
                rem_budget as i32
            }
        } else {
            vm::VM_SLICE
        };
        cvm.steps_left = next_slice;
        st = vm::enter(&mut cvm, cvm.ip_out, &mut cregs[0], tab);
        if st != vm::VM_YIELD {
            let tail = (next_slice - cvm.steps_left) as u32;
            interp.steps += tail;
            interp.ticks += tail;
            break;
        }
    }
    if !yielded {
        if st == vm::VM_RET {
            unsafe (*vm).steps_left = cvm.steps_left;
        } else {
            let used = (rem0 - cvm.steps_left) as u32;
            interp.steps += used;
            interp.ticks += used;
        }
    }
    interp.bc_flush_inline_refs(cpr, cvm.ref_mask);
    if st != vm::VM_RET {
        interp.bc_finish_trap(unsafe &*cb, &cvm, st);
    }
    interp.in_run -= 1;
    interp.ndepth -= 1;
    interp.nframes -= 1;
    interp.sub_base = prev_base;
    interp.subst.truncate(sb0);
    if interp.failed {
        if site.is_constfn {
            interp.constfn_fail();
        } else if interp.trap_kind != IT_TRAP_PANIC && !it_trap_is_ub(interp.trap_kind) {
            interp.trap_in_constfn = false;
        }
        let pb = unsafe &*((*vm).body as *const ir::CoreBody);
        let t = pb.block(site.blk).term;
        interp.note_unsup(pb.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
        return 2;
    }
    if site.argc == 0 && !interp.deferred {
        interp.ran0.insert(site.fm as u64 << 32 | site.fnode as u64);
    }
    if site.has_dst {
        unsafe {
            regs[site.dst_reg as usize] = cregs[0];
        }
    }
    if yielded && (interp.max_steps <= interp.steps || interp.max_steps - interp.steps < (unsafe (*vm).steps_left) as u32) {
        return 1;
    }
    return 0;
}

// ---- Interp-aware threaded dispatch handlers ----------------------------------------------------

fn vm_ret_full(vm: *mut vm::VmState, _ip: *const u64, regs: *mut u64, _tab: *const vm::OpTab, _ins: u64) u32 {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let prog = unsafe &*(*vm).prog;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    interp.rets.truncate(0);
    for ri in 0..prog.n_returns as usize {
        let rm = *prog.meta.at(ri);
        if rm.kind != vm::RK_BOXED {
            interp.rets.push(vm_u64_to_val(b.module, rm.kind, rm.ty, unsafe regs[ri]));
        } else {
            interp.rets.push(unsafe slots[ri]);
        }
    }
    return vm::VM_RET;
}

fn vm_sync_out(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let sub = (ins >> 6 & 3) as u8;
    let r = (ins >> 8 & 0xFF) as usize;
    if sub == 0 {
        let prog = unsafe &*(*vm).prog;
        let rm = *prog.meta.at(r);
        let b = unsafe &*((*vm).body as *const ir::CoreBody);
        let slots = (unsafe (*vm).env_slots) as *mut IVal;
        unsafe {
            slots[r] = vm_u64_to_val(b.module, rm.kind, rm.ty, regs[r]);
        }
    } else if sub == 1 {
        let val_r = (ins >> 16 & 0xFF) as usize;
        let cnt_r = (ins >> 24 & 0xFF) as usize;
        let n = ins >> 32;
        if unsafe regs[cnt_r] != n {
            return vm::VM_FAIL;
        }
        let ptr = unsafe (*vm).flat_base[r];
        let v = unsafe regs[val_r];
        for i in 0..n as usize {
            unsafe {
                ptr[i] = v;
            }
        }
        unsafe {
            (*vm).flat_arrs[r] = vm::FlatArr { ptr: ptr, len: n };
        }
    } else {
        let n = ins >> 32;
        let ptr = unsafe (*vm).flat_base[r];
        for i in 0..n as usize {
            unsafe {
                ptr[i] = 0;
            }
        }
        unsafe {
            (*vm).flat_arrs[r] = vm::FlatArr { ptr: ptr, len: n };
        }
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_sync_in(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let r = (ins >> 8 & 0xFF) as usize;
    if !vm_sync_reg_in(vm, regs, r) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_idx_get(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let dst_kind = (ins >> 6 & 3) as u8 + 1;
    let dst = (ins >> 8 & 0xFF) as usize;
    let base = (ins >> 16 & 0xFF) as usize;
    let idx_r = (ins >> 24 & 0xFF) as usize;
    let opid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let av = unsafe slots[base];
    let mut done = false;
    if av.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(av.i as u32);
        let idx = unsafe regs[idx_r];
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).dn == NODE_NONE && unsafe (*op).uactive < 0 && idx < (unsafe (*op).slots.len()) as u64 {
            let ev = unsafe (*op).slots[idx as usize];
            if dst_kind == vm::RK_INT && ev.kind == IV_INT {
                unsafe {
                    regs[dst] = ev.i as u64;
                }
                done = true;
            } else {
                let mut u: u64 = 0;
                if vm_val_to_u64(dst_kind, ev, &mut u) {
                    unsafe {
                        regs[dst] = u;
                    }
                    done = true;
                }
            }
        }
    }
    if !done && !vm_idx_get_slow(vm, regs, dst, dst_kind, idx_r, opid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_idx_set(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let val_kind = (ins >> 6 & 3) as u8 + 1;
    let base = (ins >> 8 & 0xFF) as usize;
    let idx_r = (ins >> 16 & 0xFF) as usize;
    let val_r = (ins >> 24 & 0xFF) as usize;
    let pid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let av = unsafe slots[base];
    let mut done = false;
    if av.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(av.i as u32);
        let idx = unsafe regs[idx_r];
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).dn == NODE_NONE && unsafe (*op).uactive < 0 && idx < (unsafe (*op).slots.len()) as u64 {
            let b = unsafe &*((*vm).body as *const ir::CoreBody);
            let pty = b.place(pid).ty;
            let iv = if val_kind == vm::RK_INT {
                iv_int(b.module, pty, (unsafe regs[val_r]) as i64)
            } else {
                vm_u64_to_val(b.module, val_kind, pty, unsafe regs[val_r])
            };
            unsafe (*op).slots.set(idx as usize, iv);
            done = true;
        }
    }
    if !done && !vm_idx_set_slow(vm, regs, idx_r, val_r, val_kind, pid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_field_get(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let dst_kind = (ins >> 6 & 3) as u8 + 1;
    let dst = (ins >> 8 & 0xFF) as usize;
    let base = (ins >> 16 & 0xFF) as usize;
    let fld = (ins >> 24 & 0xFF) as usize;
    let opid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let sv = unsafe slots[base];
    let mut done = false;
    if sv.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(sv.i as u32);
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).uactive < 0 && unsafe (*op).is_enum == 0 && fld < unsafe (*op).slots.len() {
            let ev = unsafe (*op).slots[fld];
            if dst_kind == vm::RK_INT && ev.kind == IV_INT {
                unsafe {
                    regs[dst] = ev.i as u64;
                }
                done = true;
            } else {
                let mut u: u64 = 0;
                if vm_val_to_u64(dst_kind, ev, &mut u) {
                    unsafe {
                        regs[dst] = u;
                    }
                    done = true;
                }
            }
        }
    }
    if !done && !vm_field_get_slow(vm, regs, dst, dst_kind, opid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_field_set(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let val_kind = (ins >> 6 & 3) as u8 + 1;
    let base = (ins >> 8 & 0xFF) as usize;
    let fld = (ins >> 16 & 0xFF) as usize;
    let val_r = (ins >> 24 & 0xFF) as usize;
    let pid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let sv = unsafe slots[base];
    let mut done = false;
    if sv.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(sv.i as u32);
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).uactive < 0 && unsafe (*op).is_enum == 0 && fld < unsafe (*op).slots.len() {
            let b = unsafe &*((*vm).body as *const ir::CoreBody);
            let pty = b.place(pid).ty;
            let iv = if val_kind == vm::RK_INT {
                iv_int(b.module, pty, (unsafe regs[val_r]) as i64)
            } else {
                vm_u64_to_val(b.module, val_kind, pty, unsafe regs[val_r])
            };
            unsafe (*op).slots.set(fld, iv);
            done = true;
        }
    }
    if !done && !vm_field_set_slow(vm, regs, val_r, val_kind, pid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_fb_stmt(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    if !vm_exec_fb_stmt(vm, (ins >> 32) as u32) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_fb_term(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let sub = (ins >> 6 & 3) as u8;
    let blk = (ins >> 32) as u32;
    let mut next_blk: u32 = 0;
    let rc = vm_exec_fb_term(vm, blk, &mut next_blk);
    if rc == 1 {
        return vm::VM_RET;
    }
    if rc == 2 {
        return vm::VM_FAIL;
    }
    let nip = if sub == 1 {
        unsafe {
            ip + 1
        }
    } else {
        let prog = unsafe &*(*vm).prog;
        unsafe {
            (*vm).ip_base + prog.blk_pc[next_blk as usize] as usize
        }
    };
    let interp = unsafe &*((*vm).ctx as *const Interp);
    if interp.max_steps <= interp.steps || interp.max_steps - interp.steps < (unsafe (*vm).steps_left) as u32 {
        unsafe (*vm).ip_out = nip;
        return vm::VM_YIELD;
    }
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_call_direct(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let rc = vm_exec_call_direct(vm, regs, tab, (ins >> 32) as u32);
    if rc == 2 {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    if rc == 1 {
        unsafe (*vm).ip_out = nip;
        return vm::VM_YIELD;
    }
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

const fn vm_dispatch_tab() vm::OpTab {
    return vm::make_tab(
        vm_ret_full,
        vm_sync_out,
        vm_sync_in,
        vm_idx_get,
        vm_idx_set,
        vm_field_get,
        vm_field_set,
        vm_fb_stmt,
        vm_fb_term,
        vm_call_direct,
    );
}

fn bc_has_back_edge(b: &ir::CoreBody) bool {
    let nb = b.blocks_len() as u32;
    if nb == 0 || b.entry >= nb {
        return false;
    }
    // Fast pre-check: without any edge to a lower-or-equal block id there can be no cycle.
    let mut maybe = false;
    for bi in 0..nb {
        let t = b.block(bi).term;
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
            if t.t0 < nb && t.t0 <= bi {
                maybe = true;
                break;
            }
        } else if t.kind == ir::TM_SWITCH {
            if t.t0 < nb && t.t0 <= bi {
                maybe = true;
                break;
            }
            for k in 0..t.sw_len {
                let target = (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32;
                if target < nb && target <= bi {
                    maybe = true;
                    break;
                }
            }
            if maybe {
                break;
            }
        }
    }
    if !maybe {
        return false;
    }
    // Exact 3-color iterative DFS from `b.entry` (0 = unvisited, 1 = on stack, 2 = finished).
    let mut color = Vector::<u8>::new();
    color.resize_default(nb as usize);
    let mut stack_b = Vector::<u32>::new();
    let mut stack_i = Vector::<u32>::new();
    color.set(b.entry as usize, 1);
    stack_b.push(b.entry);
    stack_i.push(0);
    while stack_b.len() != 0 {
        let top = stack_b.len() - 1;
        let u = stack_b[top];
        let ei = stack_i[top];
        let t = b.block(u).term;
        let mut next: u32 = ir::IR_NONE;
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
            if ei == 0 {
                stack_i.set(top, 1);
                if t.t0 < nb {
                    next = t.t0;
                }
            }
        } else if t.kind == ir::TM_SWITCH {
            if ei == 0 {
                stack_i.set(top, 1);
                if t.t0 < nb {
                    next = t.t0;
                }
            } else if ei - 1 < t.sw_len {
                stack_i.set(top, ei + 1);
                let target = (b.switch_pair((t.sw_start + ei - 1) as usize) & 0xFFFFFFFFu64) as u32;
                if target < nb {
                    next = target;
                }
            }
        }
        if next == ir::IR_NONE {
            color.set(u as usize, 2);
            let _ = stack_b.pop();
            let _ = stack_i.pop();
            continue;
        }
        let c = color[next as usize];
        if c == 1 {
            return true;
        }
        if c == 0 {
            color.set(next as usize, 1);
            stack_b.push(next);
            stack_i.push(0);
        }
    }
    return false;
}

// Compile-time unboxing plan for non-escaping local scalar structs (SROA into extra registers)
// and non-escaping local fixed-size scalar arrays (flat `u64` slab in `VmState.flat_arrs`).
struct BcUnbox {
    sroa_base: [u8; 256], // 0 = not SROA; otherwise first field register (`>= n_locals`)
    sroa_nf: [u8; 256], // number of scalar fields (1..=8)
    flat_slot: [i8; 256], // -1 = not flat; 0..3 = slot index in `VmState.flat_arrs`
    flat_kind: [u8; 4], // RK_* of flat array elements
    flat_bt: [BuiltinType; 4], // BuiltinType of flat array elements
    flat_len: [u32; 4], // fixed element count N
}

// ---- Bytecode compiler and runner on Interp -----------------------------------------------------

extend Interp {
    const fn bc_can_run(self: &Self, b: &ir::CoreBody) bool {
        if self.lint_on && self.in_run == 0 {
            return false;
        }
        if b.contracts.len() != 0 {
            return false;
        }
        let nl = b.locals_len();
        if nl == 0 || nl > VM_MAX_LOCALS || b.blocks_len() == 0 {
            return false;
        }
        if self.max_steps <= self.steps || self.max_steps - self.steps < 1024 {
            return false;
        }
        return true;
    }

    const fn bc_get_bidx(self: &mut Self, bidx: i64) *mut vm::BcProg {
        let bi = bidx as usize;
        if bi >= self.bc_idx.len() {
            return null;
        }
        let pi = self.bc_idx[bi];
        if pi < 0 {
            return null;
        }
        return self.bc_progs.index_mut(pi as usize).deref_mut();
    }

    fn bc_ensure_bidx(self: &mut Self, bidx: i64, b: &ir::CoreBody) *mut vm::BcProg {
        let bi = bidx as usize;
        while self.bc_idx.len() <= bi {
            self.bc_idx.push(-1);
        }
        let cur = self.bc_idx[bi];
        if cur >= 0 {
            return self.bc_progs.index_mut(cur as usize).deref_mut();
        }
        if cur == -3 {
            return null;
        }
        if b.contracts.len() != 0 || b.locals_len() == 0 || b.locals_len() > VM_MAX_LOCALS || b.blocks_len() == 0 {
            self.bc_idx.set(bi, -3);
            return null;
        }
        let pi = self.bc_progs.len() as i32;
        self.bc_progs.push(Box::new(self.bc_compile(b, false)));
        self.bc_idx.set(bi, pi);
        return self.bc_progs.index_mut(pi as usize).deref_mut();
    }

    fn run_bidx(self: &mut Self, bidx: i64, b: &ir::CoreBody, args: &Vector<IVal>) IVal {
        if !self.bc_can_run(b) {
            return self.run_interp(b, args);
        }
        let bi = bidx as usize;
        while self.bc_idx.len() <= bi {
            self.bc_idx.push(-1);
        }
        let cur = self.bc_idx[bi];
        if cur >= 0 {
            let pp = self.bc_progs.index_mut(cur as usize).deref_mut() as *mut vm::BcProg;
            return self.bc_run(b, pp, args);
        }
        if cur == -2 || cur == -3 {
            return self.run_interp(b, args);
        }
        if !bc_has_back_edge(b) {
            self.bc_idx.set(bi, -2);
            return self.run_interp(b, args);
        }
        let pi = self.bc_progs.len() as i32;
        self.bc_progs.push(Box::new(self.bc_compile(b, false)));
        self.bc_idx.set(bi, pi);
        let pp = self.bc_progs.index_mut(pi as usize).deref_mut() as *mut vm::BcProg;
        return self.bc_run(b, pp, args);
    }

    // Add scalar constant `bits` to `prog.init_consts` (reusing an existing register when present)
    // or fall back to `prog.consts` + emitting a load into `scratch`.
    fn bc_const_reg(prog: &mut vm::BcProg, bits: u64, scratch: u8) u8 {
        let nr = prog.n_regs as usize;
        for i in 0..prog.init_consts.len() {
            if *prog.init_consts.at(i) == bits {
                return (nr + i) as u8;
            }
        }
        if nr + prog.init_consts.len() < VM_SCRATCH2 as usize {
            let reg = (nr + prog.init_consts.len()) as u8;
            prog.init_consts.push(bits);
            return reg;
        }
        let ci = prog.consts.len() as u32;
        prog.consts.push(bits);
        prog.code.push(vm::enc(vm::OP_CONST_POOL, 0, scratch, 0, 0, ci));
        return scratch;
    }

    // Try to decode operand `opid` as an unboxed scalar register (local, SROA struct field,
    // preloaded scalar constant, or, when `allow_proj` is true, a single array-index / struct-field
    // load into `scratch`).
    fn bc_scalar_op(
        self: &Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        opid: ir::OperandId,
        scratch: u8,
        allow_proj: bool,
        out_reg: &mut u8,
        out_kind: &mut u8,
        out_bt: &mut BuiltinType,
        out_ty: &mut TypeId,
    ) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let pl = b.place(op.data);
            if pl.proj_len == 0 {
                let rm = *prog.meta.at(pl.base as usize);
                if rm.kind == vm::RK_BOXED {
                    return false;
                }
                *out_reg = pl.base as u8;
                *out_kind = rm.kind;
                *out_bt = rm.bt;
                *out_ty = rm.ty;
                return true;
            }
            if pl.proj_len != 1 || b.local(pl.base).storage == ir::LS_STATIC_REF {
                return false;
            }
            let pj = b.proj(pl.proj_start);
            // SROA struct field lives directly in a scalar register (zero instructions, zero scratch).
            if pj.kind == ir::PJ_FIELD && unbox.sroa_base[pl.base as usize] != 0 {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 && ord < unbox.sroa_nf[pl.base as usize] as i32 {
                    let freg = unbox.sroa_base[pl.base as usize] + ord as u8;
                    let rm = *prog.meta.at(freg as usize);
                    *out_reg = freg;
                    *out_kind = rm.kind;
                    *out_bt = rm.bt;
                    *out_ty = rm.ty;
                    return true;
                }
                return false;
            }
            if !allow_proj {
                return false;
            }
            let mut bt = BuiltinType::BT_COUNT;
            let mut kind: u8 = vm::RK_BOXED;
            if pl.ty != TYPE_NONE && !self.ref_like(b.module, pl.ty) && self.bt_of(b.module, pl.ty, &mut bt) {
                if bt_fixed_int(bt) {
                    kind = vm::RK_INT;
                } else if bt == BuiltinType::BT_BOOL {
                    kind = vm::RK_BOOL;
                } else if bt == BuiltinType::BT_F32 {
                    kind = vm::RK_F32;
                } else if bt == BuiltinType::BT_F64 {
                    kind = vm::RK_F64;
                }
            }
            if kind == vm::RK_BOXED {
                return false;
            }
            if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                let idx_r = if pj.kind == ir::PJ_INDEX_CONST {
                    Interp::bc_const_reg(prog, pj.data, VM_SCRATCH2)
                } else {
                    let mut ir0: u8 = 0;
                    let mut ik0: u8 = 0;
                    let mut ibt0 = BuiltinType::BT_COUNT;
                    let mut ity0 = TYPE_NONE;
                    if !self.bc_scalar_op(
                        b,
                        prog,
                        unbox,
                        pj.data,
                        VM_SCRATCH2,
                        false,
                        &mut ir0,
                        &mut ik0,
                        &mut ibt0,
                        &mut ity0,
                    ) || ik0 != vm::RK_INT {
                        return false;
                    }
                    ir0
                };
                let fslot = unbox.flat_slot[pl.base as usize];
                if fslot >= 0 && unbox.flat_kind[fslot as usize] == kind {
                    prog.code.push(vm::enc(vm::OP_FLAT_GET, fslot as u8, scratch, idx_r, 0, 0));
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_IDX_GET, kind - 1, scratch, pl.base as u8, idx_r, opid));
                }
                *out_reg = scratch;
                *out_kind = kind;
                *out_bt = bt;
                *out_ty = pl.ty;
                return true;
            }
            if pj.kind == ir::PJ_FIELD {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_FIELD_GET, kind - 1, scratch, pl.base as u8, ord as u8, opid));
                    *out_reg = scratch;
                    *out_kind = kind;
                    *out_bt = bt;
                    *out_ty = pl.ty;
                    return true;
                }
            }
            return false;
        }
        if op.kind != ir::OP_CONST {
            return false;
        }
        let c = b.constant(op.data);
        if c.kind == ir::CK_INT {
            let mut bt = BuiltinType::BT_COUNT;
            if !self.bt_of(b.module, c.ty, &mut bt) || !bt_fixed_int(bt) {
                return false;
            }
            let mut iv: i64 = c.val;
            if c.val == 0 && c.raw.end > c.raw.start {
                let s0n = self.src_of(b.module);
                if c.raw.end == c.raw.start + 1 && c.raw.start as usize < s0n.len() && s0n.byte_at(c.raw.start as usize) == 48 {
                    iv = 0;
                } else if c.raw.end as usize <= s0n.len() && s0n.slice(c.raw.start as usize, c.raw.end as usize) == "null" {
                    return false;
                } else if !c.int_value(s0n, &mut iv) {
                    return false;
                }
            }
            *out_reg = Interp::bc_const_reg(prog, iv as u64, scratch);
            *out_kind = vm::RK_INT;
            *out_bt = bt;
            *out_ty = c.ty;
            return true;
        }
        if c.kind == ir::CK_BOOL {
            *out_reg = Interp::bc_const_reg(prog, (c.val != 0) as u64, scratch);
            *out_kind = vm::RK_BOOL;
            *out_bt = BT_BOOL;
            *out_ty = c.ty;
            return true;
        }
        if c.kind == ir::CK_FLOAT {
            let sp = c.raw;
            let s0 = self.src_of(b.module);
            if sp.end <= sp.start || sp.end as usize > s0.len() {
                return false;
            }
            let mut bt = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut bt);
            if bt != BuiltinType::BT_F32 && bt != BuiltinType::BT_F64 {
                return false;
            }
            let fv = switch float_literal_value(s0, sp, bt == BuiltinType::BT_F32) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            let bits: u64 = if bt == BuiltinType::BT_F32 {
                f32_bits(fv as f32)
            } else {
                fv.to_bits()
            };
            *out_reg = Interp::bc_const_reg(prog, bits, scratch);
            *out_kind = pick(bt == BuiltinType::BT_F32, vm::RK_F32, vm::RK_F64);
            *out_bt = bt;
            *out_ty = c.ty;
            return true;
        }
        if c.kind == ir::CK_FBITS {
            let mut bt = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut bt);
            if bt != BuiltinType::BT_F32 && bt != BuiltinType::BT_F64 {
                return false;
            }
            let bits = if bt == BuiltinType::BT_F32 {
                c.val as u64 & 0xFFFFFFFF
            } else {
                c.val as u64
            };
            *out_reg = Interp::bc_const_reg(prog, bits, scratch);
            *out_kind = pick(bt == BuiltinType::BT_F32, vm::RK_F32, vm::RK_F64);
            *out_bt = bt;
            *out_ty = c.ty;
            return true;
        }
        return false;
    }

    // Resolve the concrete non-union struct field ordinal for single-projection place `pl`; -1 if not eligible.
    fn bc_struct_field(self: &Self, b: &ir::CoreBody, pl: &ir::Place, pj: &ir::Projection) i32 {
        if pj.kind != ir::PJ_FIELD || pj.data == ir::PJ_UNION_FIELD {
            return -1;
        }
        let lty = b.local(pl.base).ty;
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if lty == TYPE_NONE || !self.rty(b.module, lty, &mut rm, &mut rt) {
            return -1;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it2 = *self.p().module_ast_const(rm).instance(y.as_data.inst);
            dm = it2.module;
            dn = it2.decl;
        } else {
            return -1;
        }
        let da = self.p().module_ast_const(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT || da.ext_agg(dn).is_union {
            return -1;
        }
        let ord = if pj.sub != NODE_NONE {
            self.field_ordinal(dm, dn, pj.sub)
        } else if pj.data != ir::IR_NONE {
            pj.data as i64
        } else {
            -1i64
        };
        if ord < 0 || ord > 255 {
            return -1;
        }
        return ord as i32;
    }

    // Collect every unboxed local read by place `pid`'s index projections (and base if `incl_base`).
    fn bc_place_reads(b: &ir::CoreBody, prog: &vm::BcProg, pid: ir::PlaceId, incl_base: bool, out: &mut Vector<u8>) {
        let pl = b.place(pid);
        if incl_base && pl.base as usize < prog.meta.len() && prog.meta[pl.base as usize].kind != vm::RK_BOXED {
            let r = pl.base as u8;
            let mut seen = false;
            for i in 0..out.len() {
                if out[i] == r {
                    seen = true;
                    break;
                }
            }
            if !seen {
                out.push(r);
            }
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                Interp::bc_op_reads(b, prog, pj.data, out);
            }
        }
    }

    fn bc_op_reads(b: &ir::CoreBody, prog: &vm::BcProg, opid: ir::OperandId, out: &mut Vector<u8>) {
        if opid == ir::IR_NONE {
            return;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            Interp::bc_place_reads(b, prog, op.data, true, out);
        }
    }

    fn bc_rv_reads(b: &ir::CoreBody, prog: &vm::BcProg, rid: ir::RvalueId, out: &mut Vector<u8>) {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            Interp::bc_op_reads(b, prog, rv.a, out);
        } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            Interp::bc_op_reads(b, prog, rv.a, out);
            Interp::bc_op_reads(b, prog, rv.b, out);
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            Interp::bc_place_reads(b, prog, rv.a, false, out);
        } else if rv.kind == ir::RV_SLICE {
            Interp::bc_place_reads(b, prog, rv.a, false, out);
            Interp::bc_op_reads(b, prog, rv.b, out);
            if rv.item.node != ir::IR_NONE {
                Interp::bc_op_reads(b, prog, rv.item.node, out);
            }
        } else if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                Interp::bc_op_reads(b, prog, b.oper_arg((rv.a + k) as usize), out);
            }
        }
    }

    fn bc_emit_sync_out(prog: &mut vm::BcProg, reads: &Vector<u8>) {
        for i in 0..reads.len() {
            prog.code.push(vm::enc(vm::OP_SYNC_OUT, 0, reads[i], 0, 0, 0));
        }
    }

    fn bc_emit_jmp(prog: &mut vm::BcProg, fixups: &mut Vector<u64>, target: u32, fallthrough: u32) {
        if target == fallthrough {
            return;
        }
        let pc = prog.code.len() as u32;
        prog.code.push(vm::enc(vm::OP_JMP, 0, 0, 0, 0, 0));
        fixups.push(pc as u64 << 32 | target as u64);
    }

    fn bc_try_fast_op(
        self: &mut Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        t: &ir::Terminator,
        read_cnt: &[u32; 256],
        chunk_first_pc: usize,
        fixups: &mut Vector<u64>,
        fallthrough: u32,
    ) bool {
        if t.callee.node == NODE_NONE || t.is_variadic || t.targs_len != 0 || t.iface != TYPE_NONE || t.dests_len > 1 || Ast::in_body(
            t.callee.node,
        ) {
            return false;
        }
        let fm = t.callee.module;
        let fnode = t.callee.node;
        let da = self.p().module_ast_const(fm);
        if da.at_const(fnode).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let fd = da.ext(fnode).function;
        if fd.needs_features() {
            return false;
        }
        let is_extern = fd.is_extern() && fd.body == NODE_NONE;
        if !is_extern && fm != self.p().core_module {
            return false;
        }
        if !is_extern && (self.p().icost_on || b.module == self.p().core_module) {
            return false;
        }
        let tag = self.fast_op_of(fm, fnode, is_extern);
        let op = (tag & 0xFF) as u8;
        if op == FO_NONE || op == FO_EX_MULO_U64 || op == FO_EX_MULO_I64 {
            return false;
        }
        let unary = op == FO_WNEG || op == FO_CTZ || op == FO_CLZ || op == FO_POPCNT || op == FO_EX_CTZ64 || op == FO_EX_CLZ64 || op == FO_EX_POPCNT64;
        if unary && t.args_len != 1 || !unary && t.args_len != 2 {
            return false;
        }
        let mut dst: u8 = 0;
        let mut dp_id: ir::PlaceId = 0;
        let mut dp_proj_kind: u8 = 0; // 0: direct reg, 1: OP_IDX_SET, 2: OP_FIELD_SET
        let mut dp_base: u8 = 0;
        let mut dp_fld: u8 = 0;
        let has_dst = t.dests_len == 1;
        if !is_extern && !has_dst {
            return false;
        }
        if has_dst {
            dp_id = b.dest_arg(t.dests_start as usize);
            let dp = b.place(dp_id);
            if dp.proj_len == 0 {
                if prog.meta[dp.base as usize].kind != vm::RK_INT {
                    return false;
                }
                dst = dp.base as u8;
            } else if dp.proj_len == 1 && b.local(dp.base).storage != ir::LS_STATIC_REF {
                let mut dbt = BuiltinType::BT_COUNT;
                if dp.ty == TYPE_NONE || self.ref_like(b.module, dp.ty) || !self.bt_of(b.module, dp.ty, &mut dbt) || !bt_fixed_int(
                    dbt,
                ) {
                    return false;
                }
                let pj = b.proj(dp.proj_start);
                if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                    let fslot = unbox.flat_slot[dp.base as usize];
                    if fslot >= 0 && unbox.flat_kind[fslot as usize] == vm::RK_INT {
                        dp_proj_kind = 3;
                        dp_base = fslot as u8;
                    } else {
                        dp_proj_kind = 1;
                        dp_base = dp.base as u8;
                    }
                    dst = VM_SCRATCH0;
                } else if pj.kind == ir::PJ_FIELD {
                    let ord = self.bc_struct_field(b, &dp, &pj);
                    if ord < 0 {
                        return false;
                    }
                    if unbox.sroa_base[dp.base as usize] != 0 && ord < unbox.sroa_nf[dp.base as usize] as i32 {
                        let freg = unbox.sroa_base[dp.base as usize] + ord as u8;
                        if prog.meta[freg as usize].kind != vm::RK_INT {
                            return false;
                        }
                        dp_proj_kind = 0;
                        dst = freg;
                    } else {
                        dp_proj_kind = 2;
                        dp_base = dp.base as u8;
                        dp_fld = ord as u8;
                        dst = VM_SCRATCH0;
                    }
                } else {
                    return false;
                }
            } else {
                return false;
            }
        }
        let saved_code = prog.code.len();
        let saved_consts = prog.consts.len();
        let saved_ic = prog.init_consts.len();
        let mut r1: u8 = 0;
        let mut k1: u8 = 0;
        let mut bt1 = BuiltinType::BT_COUNT;
        let mut ty1 = TYPE_NONE;
        if !self.bc_scalar_op(
            b,
            prog,
            unbox,
            b.oper_arg(t.args_start as usize),
            VM_SCRATCH0,
            true,
            &mut r1,
            &mut k1,
            &mut bt1,
            &mut ty1,
        ) || k1 != vm::RK_INT {
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        let mut r2: u8 = 0;
        if !unary {
            let mut k2: u8 = 0;
            let mut bt2 = BuiltinType::BT_COUNT;
            let mut ty2 = TYPE_NONE;
            if !self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg((t.args_start + 1) as usize),
                VM_SCRATCH1,
                true,
                &mut r2,
                &mut k2,
                &mut bt2,
                &mut ty2,
            ) || k2 != vm::RK_INT {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
        }
        let mut dp_idx_r: u8 = 0;
        if dp_proj_kind == 1 || dp_proj_kind == 3 {
            let dp = b.place(dp_id);
            let pj = b.proj(dp.proj_start);
            if pj.kind == ir::PJ_INDEX_CONST {
                dp_idx_r = Interp::bc_const_reg(prog, pj.data, VM_SCRATCH2);
            } else {
                let mut ik0: u8 = 0;
                let mut ibt0 = BuiltinType::BT_COUNT;
                let mut ity0 = TYPE_NONE;
                if !self.bc_scalar_op(
                    b,
                    prog,
                    unbox,
                    pj.data,
                    VM_SCRATCH2,
                    false,
                    &mut dp_idx_r,
                    &mut ik0,
                    &mut ibt0,
                    &mut ity0,
                ) || ik0 != vm::RK_INT {
                    prog.code.truncate(saved_code);
                    prog.consts.truncate(saved_consts);
                    prog.init_consts.truncate(saved_ic);
                    return false;
                }
            }
        }
        let mut ref_slot: u32 = 0;
        if !is_extern {
            let mut found: i32 = -1;
            for i in 0..prog.inline_refs.len() {
                let d = *prog.inline_refs.at(i);
                if d.module == fm && d.node == fnode {
                    found = i as i32;
                    break;
                }
            }
            if found >= 0 {
                ref_slot = (found + 1) as u32;
            } else {
                if prog.inline_refs.len() >= 63 {
                    prog.code.truncate(saved_code);
                    prog.consts.truncate(saved_consts);
                    prog.init_consts.truncate(saved_ic);
                    return false;
                }
                prog.inline_refs.push(DefId { module: fm, node: fnode });
                ref_slot = prog.inline_refs.len() as u32;
            }
        }
        let ref_hi = ref_slot << 24;
        let mut dp_flat_imm: u32 = 0;
        if has_dst && dp_proj_kind == 3 && prog.code.len() == saved_code && saved_code > chunk_first_pc && dp_idx_r as u32 >= b.returns + b.args && dp_idx_r as usize < prog.n_locals as usize && b.local(
            dp_idx_r,
        ).dkind == ir::LK_NONE && (*read_cnt)[dp_idx_r as usize] == 1 {
            let prev = prog.code[saved_code - 1];
            if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 3 && (prev >> 8 & 0xFF) as u8 == dp_idx_r && (prev >> 24 & 3) as u8 == dp_base {
                dp_idx_r = (prev >> 16 & 0xFF) as u8;
                dp_flat_imm = 1;
                prog.code.truncate(saved_code - 1);
            }
        }
        if has_dst {
            if op == FO_EX_WADD64 {
                prog.code.push(vm::enc(vm::OP_WADD_64, 0, dst, r1, r2, ref_hi));
            } else if op == FO_EX_WSUB64 {
                prog.code.push(vm::enc(vm::OP_WSUB_64, 0, dst, r1, r2, ref_hi));
            } else if op == FO_EX_WMUL64 {
                prog.code.push(vm::enc(vm::OP_WMUL_64, 0, dst, r1, r2, ref_hi));
            } else if op >= FO_EX_WADD64 {
                let (bo, sgn) = if op == FO_EX_WSHL64 {
                    (vm::BO_WSHL, 0u32)
                } else if op == FO_EX_WSHR64 {
                    (vm::BO_WSHR, 0u32)
                } else if op == FO_EX_WSAR64 {
                    (vm::BO_WSHR, 1u32)
                } else if op == FO_EX_CTZ64 {
                    (vm::BO_CTZ, 0u32)
                } else if op == FO_EX_CLZ64 {
                    (vm::BO_CLZ, 0u32)
                } else {
                    (vm::BO_POPCNT, 0u32)
                };
                prog.code.push(vm::enc(vm::OP_BITOP, 0, dst, r1, r2, bo as u32 | 64u32 << 8 | sgn << 16 | ref_hi));
            } else {
                let bt = (tag >> 8) as BuiltinType;
                let bits = bt_bits(bt, self.pw()) as u32;
                let sgn = bt_signed(bt) as u8;
                if op == FO_WADD && bits == 64 {
                    prog.code.push(vm::enc(vm::OP_WADD_64, 0, dst, r1, r2, ref_hi));
                } else if op == FO_WSUB && bits == 64 {
                    prog.code.push(vm::enc(vm::OP_WSUB_64, 0, dst, r1, r2, ref_hi));
                } else if op == FO_WMUL && bits == 64 {
                    prog.code.push(vm::enc(vm::OP_WMUL_64, 0, dst, r1, r2, ref_hi));
                } else if op == FO_WADD && bits == 32 {
                    prog.code.push(vm::enc(vm::OP_WADD_32, sgn, dst, r1, r2, ref_hi));
                } else if op == FO_WSUB && bits == 32 {
                    prog.code.push(vm::enc(vm::OP_WSUB_32, sgn, dst, r1, r2, ref_hi));
                } else if op == FO_WMUL && bits == 32 {
                    prog.code.push(vm::enc(vm::OP_WMUL_32, sgn, dst, r1, r2, ref_hi));
                } else if op == FO_ROTL {
                    prog.code.push(vm::enc(vm::OP_ROTL, sgn, dst, r1, r2, bits | ref_hi));
                } else if op == FO_ROTR {
                    prog.code.push(vm::enc(vm::OP_ROTR, sgn, dst, r1, r2, bits | ref_hi));
                } else {
                    let bo = if op == FO_WADD {
                        vm::BO_WADD
                    } else if op == FO_WSUB {
                        vm::BO_WSUB
                    } else if op == FO_WMUL {
                        vm::BO_WMUL
                    } else if op == FO_WNEG {
                        vm::BO_WNEG
                    } else if op == FO_WSHL {
                        vm::BO_WSHL
                    } else if op == FO_WSHR {
                        vm::BO_WSHR
                    } else if op == FO_SADD {
                        vm::BO_SADD
                    } else if op == FO_SSUB {
                        vm::BO_SSUB
                    } else if op == FO_SMUL {
                        vm::BO_SMUL
                    } else if op == FO_CTZ {
                        vm::BO_CTZ
                    } else if op == FO_CLZ {
                        vm::BO_CLZ
                    } else {
                        vm::BO_POPCNT
                    };
                    prog.code.push(
                        vm::enc(vm::OP_BITOP, 0, dst, r1, r2, bo as u32 | bits << 8 | sgn as u32 << 16 | ref_hi),
                    );
                }
            }
            if dp_proj_kind == 1 {
                prog.needs_env = true;
                prog.code.push(vm::enc(vm::OP_IDX_SET, vm::RK_INT - 1, dp_base, dp_idx_r, VM_SCRATCH0, dp_id));
            } else if dp_proj_kind == 2 {
                prog.needs_env = true;
                prog.code.push(vm::enc(vm::OP_FIELD_SET, vm::RK_INT - 1, dp_base, dp_fld, VM_SCRATCH0, dp_id));
            } else if dp_proj_kind == 3 {
                prog.code.push(vm::enc(vm::OP_FLAT_SET, dp_base, 0, dp_idx_r, VM_SCRATCH0, dp_flat_imm));
            }
        }
        Interp::bc_emit_jmp(prog, fixups, t.t0, fallthrough);
        return true;
    }

    fn bc_try_direct_call(
        self: &mut Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        bi: u32,
        t: &ir::Terminator,
        fixups: &mut Vector<u64>,
        fallthrough: u32,
    ) bool {
        if t.callee.node == NODE_NONE || t.is_variadic || t.targs_len != 0 || t.iface != TYPE_NONE || t.recv != TYPE_NONE || t.args_len > 4 || t.dests_len > 1 || Ast::in_body(
            t.callee.node,
        ) {
            return false;
        }
        let fm = t.callee.module;
        let fnode = t.callee.node;
        let probe = self.p().sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
        if fnode == probe.node && fm == probe.module {
            return false;
        }
        let da = self.p().module_ast_const(fm);
        if da.at_const(fnode).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let fd = da.ext(fnode).function;
        if fd.is_extern() || fd.body == NODE_NONE || fd.needs_features() || fd.generics.len != 0 {
            return false;
        }
        if fd.params.len != t.args_len {
            return false;
        }
        let mut cont = NODE_NONE;
        let ck = self.container_of(fm, fnode, &mut cont);
        if ck == 2 {
            return false;
        }
        if ck == 1 && da.ext(cont).extend_def.generics.len != 0 {
            return false;
        }
        // Reject if any callee parameter expects a reference/pointer (autoref_args).
        for i in 0..t.args_len as usize {
            let pn = da.at_const(da.list(fd.params)[i]);
            if pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE {
                let pty = self.tof(fm, da, pn.as_data.parameter.ty);
                if pty != TYPE_NONE && self.ref_like(fm, pty) {
                    return false;
                }
            }
        }
        let mut dst_reg: u8 = 0;
        let mut dst_kind: u8 = vm::RK_BOXED;
        let mut dst_ty = TYPE_NONE;
        let has_dst = t.dests_len == 1;
        if has_dst {
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            if dp.proj_len == 0 {
                if prog.meta[dp.base as usize].kind == vm::RK_BOXED {
                    return false;
                }
                dst_reg = dp.base as u8;
                dst_kind = prog.meta[dp.base as usize].kind;
                dst_ty = dp.ty;
            } else if dp.proj_len == 1 && unbox.sroa_base[dp.base as usize] != 0 {
                let pj = b.proj(dp.proj_start);
                let ord = self.bc_struct_field(b, &dp, &pj);
                if ord < 0 || ord >= unbox.sroa_nf[dp.base as usize] as i32 {
                    return false;
                }
                let freg = unbox.sroa_base[dp.base as usize] + ord as u8;
                dst_reg = freg;
                dst_kind = prog.meta[freg as usize].kind;
                dst_ty = prog.meta[freg as usize].ty;
            } else {
                return false;
            }
        }
        let saved_code = prog.code.len();
        let saved_consts = prog.consts.len();
        let saved_ic = prog.init_consts.len();
        let mut site = vm::BcCallSite {
            blk: bi,
            fm: fm,
            fnode: fnode,
            dst_reg: dst_reg,
            dst_kind: dst_kind,
            argc: t.args_len as u8,
            has_dst: has_dst,
            is_constfn: fd.is_const(),
            args: [0u8; 4],
            arg_kinds: [0u8; 4],
            arg_tys: [TYPE_NONE; 4],
            dst_ty: dst_ty,
            bidx: -1,
        };
        for i in 0..t.args_len as usize {
            let mut ar: u8 = 0;
            let mut ak: u8 = 0;
            let mut abt = BuiltinType::BT_COUNT;
            let mut aty = TYPE_NONE;
            // Require every argument in a persistent register (no scratch reuse across args).
            let pre_consts = prog.consts.len();
            if !self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg(t.args_start as usize + i),
                VM_SCRATCH0,
                false,
                &mut ar,
                &mut ak,
                &mut abt,
                &mut aty,
            ) || prog.consts.len() != pre_consts {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            site.args[i] = ar;
            site.arg_kinds[i] = ak;
            site.arg_tys[i] = aty;
        }
        let ci = prog.calls.len() as u32;
        prog.calls.push(site);
        prog.is_leaf = false;
        prog.code.push(vm::enc(vm::OP_CALL_DIRECT, 0, 0, 0, 0, ci));
        Interp::bc_emit_jmp(prog, fixups, t.t0, fallthrough);
        return true;
    }

    // Whether opcode `op` writes a scalar result to register `dst` (bits 8..15) with no other write.
    const fn bc_op_writes_dst(op: u8) bool {
        return op == vm::OP_MOV || op == vm::OP_CONST_32 || op == vm::OP_CONST_POOL || op >= vm::OP_BOOL_NOT && op <= vm::OP_FCMP && op != vm::OP_JGE_U && op != vm::OP_FLAT_SET || op == vm::OP_IDX_GET || op == vm::OP_FIELD_GET;
    }

    // Try to compile `ST_ASSIGN` statement `stmt_idx` to register bytecode; false emits fallback.
    fn bc_try_stmt(
        self: &Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        stmt_idx: u32,
        read_cnt: &[u32; 256],
        chunk_first_pc: usize,
    ) bool {
        let s = b.stmt(stmt_idx);
        let pl = b.place(s.place);
        let rv = b.rvalue(s.rvalue);
        let pw = self.pw();
        // Whole-aggregate initialization of an unboxed flat array or SROA struct.
        if pl.proj_len == 0 && unbox.flat_slot[pl.base as usize] >= 0 {
            let slot = unbox.flat_slot[pl.base as usize] as u8;
            let fk = unbox.flat_kind[slot as usize];
            let fbt = unbox.flat_bt[slot as usize];
            let flen = unbox.flat_len[slot as usize];
            let saved_code = prog.code.len();
            let saved_consts = prog.consts.len();
            let saved_ic = prog.init_consts.len();
            if rv.kind == ir::RV_REPEAT {
                let mut vr: u8 = 0;
                let mut vk: u8 = 0;
                let mut vbt = BuiltinType::BT_COUNT;
                let mut vty = TYPE_NONE;
                let mut cr: u8 = 0;
                let mut ck: u8 = 0;
                let mut cbt = BuiltinType::BT_COUNT;
                let mut cty = TYPE_NONE;
                if self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut vr, &mut vk, &mut vbt, &mut vty) && vk == fk && self.bc_scalar_op(
                    b,
                    prog,
                    unbox,
                    rv.b,
                    VM_SCRATCH1,
                    true,
                    &mut cr,
                    &mut ck,
                    &mut cbt,
                    &mut cty,
                ) && ck == vm::RK_INT {
                    if fk == vm::RK_INT && vbt != fbt {
                        let bits = bt_bits(fbt, pw) as u32;
                        let sgn = bt_signed(fbt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, VM_SCRATCH0, vr, 0, bits | sgn << 8));
                        vr = VM_SCRATCH0;
                    }
                    prog.code.push(vm::enc(vm::OP_SYNC_OUT, 1, slot, vr, cr, flen));
                    return true;
                }
            } else if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY && rv.b == flen {
                prog.code.push(vm::enc(vm::OP_SYNC_OUT, 2, slot, 0, 0, flen));
                let mut ok = true;
                for k in 0..rv.b {
                    let opid = b.oper_arg((rv.a + k) as usize);
                    if opid == ir::IR_NONE {
                        continue;
                    }
                    let mut vr: u8 = 0;
                    let mut vk: u8 = 0;
                    let mut vbt = BuiltinType::BT_COUNT;
                    let mut vty = TYPE_NONE;
                    if !self.bc_scalar_op(b, prog, unbox, opid, VM_SCRATCH1, true, &mut vr, &mut vk, &mut vbt, &mut vty) || vk != fk {
                        ok = false;
                        break;
                    }
                    if fk == vm::RK_INT && vbt != fbt {
                        let bits = bt_bits(fbt, pw) as u32;
                        let sgn = bt_signed(fbt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, VM_SCRATCH1, vr, 0, bits | sgn << 8));
                        vr = VM_SCRATCH1;
                    }
                    let idx_r = Interp::bc_const_reg(prog, k, VM_SCRATCH0);
                    prog.code.push(vm::enc(vm::OP_FLAT_SET, slot, 0, idx_r, vr, 0));
                }
                if ok {
                    return true;
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        if pl.proj_len == 0 && unbox.sroa_base[pl.base as usize] != 0 {
            let base_reg = unbox.sroa_base[pl.base as usize];
            let nf = unbox.sroa_nf[pl.base as usize] as u32;
            let saved_code = prog.code.len();
            let saved_consts = prog.consts.len();
            let saved_ic = prog.init_consts.len();
            if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT && rv.b == nf {
                let mut ok = true;
                for k in 0..nf {
                    let freg = base_reg + k as u8;
                    let fmeta = *prog.meta.at(freg as usize);
                    let opid = b.oper_arg((rv.a + k) as usize);
                    if opid == ir::IR_NONE {
                        prog.code.push(vm::enc(vm::OP_CONST_32, 0, freg, 0, 0, 0));
                        continue;
                    }
                    let mut sr: u8 = 0;
                    let mut sk: u8 = 0;
                    let mut sbt = BuiltinType::BT_COUNT;
                    let mut sty = TYPE_NONE;
                    if !self.bc_scalar_op(b, prog, unbox, opid, freg, true, &mut sr, &mut sk, &mut sbt, &mut sty) || sk != fmeta.kind {
                        ok = false;
                        break;
                    }
                    if fmeta.kind == vm::RK_INT && sbt != fmeta.bt {
                        let bits = bt_bits(fmeta.bt, pw) as u32;
                        let sgn = bt_signed(fmeta.bt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, freg, sr, 0, bits | sgn << 8));
                    } else if sr != freg {
                        prog.code.push(vm::enc(vm::OP_MOV, 0, freg, sr, 0, 0));
                    }
                }
                if ok {
                    return true;
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        // Resolve SROA struct field destination straight into its scalar register so every scalar
        // rvalue (RV_USE/RV_UNARY/RV_BINARY/RV_CAST + copy-coalescing) writes directly to it.
        let mut sroa_dst: i32 = -1;
        if pl.proj_len == 1 && unbox.sroa_base[pl.base as usize] != 0 {
            let pj = b.proj(pl.proj_start);
            if pj.kind == ir::PJ_FIELD {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 && ord < unbox.sroa_nf[pl.base as usize] as i32 {
                    sroa_dst = unbox.sroa_base[pl.base as usize] + ord as u8;
                }
            }
        }
        // Store to array element or boxed struct field: `arr[i] = scalar` or `st.f = scalar`.
        if sroa_dst < 0 && pl.proj_len == 1 && b.local(pl.base).storage != ir::LS_STATIC_REF && rv.kind == ir::RV_USE {
            let pj = b.proj(pl.proj_start);
            let mut dst_bt = BuiltinType::BT_COUNT;
            let dst_kind = if self.bt_of(b.module, pl.ty, &mut dst_bt) {
                if bt_fixed_int(dst_bt) {
                    vm::RK_INT
                } else if dst_bt == BuiltinType::BT_BOOL {
                    vm::RK_BOOL
                } else if dst_bt == BuiltinType::BT_F32 {
                    vm::RK_F32
                } else if dst_bt == BuiltinType::BT_F64 {
                    vm::RK_F64
                } else {
                    vm::RK_BOXED
                }
            } else {
                vm::RK_BOXED
            };
            if dst_kind == vm::RK_BOXED {
                return false;
            }
            let saved_code = prog.code.len();
            let saved_consts = prog.consts.len();
            let saved_ic = prog.init_consts.len();
            let mut vr: u8 = 0;
            let mut vk: u8 = 0;
            let mut vbt = BuiltinType::BT_COUNT;
            let mut vty = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH1, true, &mut vr, &mut vk, &mut vbt, &mut vty) || vk != dst_kind {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                let idx_r = if pj.kind == ir::PJ_INDEX_CONST {
                    Interp::bc_const_reg(prog, pj.data, VM_SCRATCH0)
                } else {
                    let mut ir0: u8 = 0;
                    let mut ik0: u8 = 0;
                    let mut ibt0 = BuiltinType::BT_COUNT;
                    let mut ity0 = TYPE_NONE;
                    if !self.bc_scalar_op(
                        b,
                        prog,
                        unbox,
                        pj.data,
                        VM_SCRATCH0,
                        false,
                        &mut ir0,
                        &mut ik0,
                        &mut ibt0,
                        &mut ity0,
                    ) || ik0 != vm::RK_INT {
                        prog.code.truncate(saved_code);
                        prog.consts.truncate(saved_consts);
                        prog.init_consts.truncate(saved_ic);
                        return false;
                    }
                    ir0
                };
                let fslot = unbox.flat_slot[pl.base as usize];
                if fslot >= 0 && unbox.flat_kind[fslot as usize] == dst_kind {
                    if dst_kind == vm::RK_INT && vbt != unbox.flat_bt[fslot as usize] {
                        let fbt = unbox.flat_bt[fslot as usize];
                        let bits = bt_bits(fbt, pw) as u32;
                        let sgn = bt_signed(fbt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, VM_SCRATCH1, vr, 0, bits | sgn << 8));
                        vr = VM_SCRATCH1;
                    }
                    let mut fused = false;
                    if prog.code.len() == saved_code && saved_code > chunk_first_pc && idx_r as u32 >= b.returns + b.args && idx_r as usize < prog.n_locals as usize && b.local(
                        idx_r,
                    ).dkind == ir::LK_NONE && (*read_cnt)[idx_r as usize] == 1 {
                        let prev = prog.code[saved_code - 1];
                        if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 3 && (prev >> 8 & 0xFF) as u8 == idx_r && (prev >> 24 & 3) as u8 == fslot as u8 {
                            let orig_idx = (prev >> 16 & 0xFF) as u8;
                            prog.code.set(saved_code - 1, vm::enc(vm::OP_FLAT_SET, fslot as u8, 0, orig_idx, vr, 1));
                            fused = true;
                        }
                    }
                    if !fused {
                        prog.code.push(vm::enc(vm::OP_FLAT_SET, fslot as u8, 0, idx_r, vr, 0));
                    }
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_IDX_SET, dst_kind - 1, pl.base as u8, idx_r, vr, s.place));
                }
                return true;
            }
            if pj.kind == ir::PJ_FIELD {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_FIELD_SET, dst_kind - 1, pl.base as u8, ord as u8, vr, s.place));
                    return true;
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        if sroa_dst < 0 && pl.proj_len != 0 {
            return false;
        }
        let dst = if sroa_dst >= 0 {
            sroa_dst as u8
        } else {
            pl.base as u8
        };
        let dmeta = *prog.meta.at(dst as usize);
        if dmeta.kind == vm::RK_BOXED {
            return false;
        }
        let saved_code = prog.code.len();
        let saved_consts = prog.consts.len();
        let saved_ic = prog.init_consts.len();

        if rv.kind == ir::RV_USE {
            let op = b.operand(rv.a);
            // Scalar constant direct load into `dst` (avoids burning an init_consts slot for inline 32-bit ints).
            if op.kind == ir::OP_CONST {
                let c = b.constant(op.data);
                if c.kind == ir::CK_BOOL && dmeta.kind == vm::RK_BOOL {
                    prog.code.push(vm::enc(vm::OP_CONST_32, 0, dst, 0, 0, (c.val != 0) as u32));
                    return true;
                }
                if c.kind == ir::CK_INT && dmeta.kind == vm::RK_INT {
                    let mut iv: i64 = c.val;
                    if c.val == 0 && c.raw.end > c.raw.start {
                        let s0n = self.src_of(b.module);
                        if c.raw.end == c.raw.start + 1 && c.raw.start as usize < s0n.len() && s0n.byte_at(
                            c.raw.start as usize,
                        ) == 48 {
                            iv = 0;
                        } else if c.raw.end as usize <= s0n.len() && s0n.slice(c.raw.start as usize, c.raw.end as usize) == "null" {
                            return false;
                        } else if !c.int_value(s0n, &mut iv) {
                            return false;
                        }
                    }
                    if iv >= -2147483648i64 && iv <= 2147483647i64 {
                        prog.code.push(vm::enc(vm::OP_CONST_32, 1, dst, 0, 0, (iv as i32) as u32));
                    } else if iv >= 0 && iv as u64 <= 0xFFFFFFFFu64 {
                        prog.code.push(vm::enc(vm::OP_CONST_32, 0, dst, 0, 0, iv as u32));
                    } else {
                        let sr = Interp::bc_const_reg(prog, iv as u64, dst);
                        if sr != dst {
                            prog.code.push(vm::enc(vm::OP_MOV, 0, dst, sr, 0, 0));
                        }
                    }
                    return true;
                }
            }
            let mut sr: u8 = 0;
            let mut sk: u8 = 0;
            let mut sbt = BuiltinType::BT_COUNT;
            let mut sty = TYPE_NONE;
            if self.bc_scalar_op(b, prog, unbox, rv.a, dst, true, &mut sr, &mut sk, &mut sbt, &mut sty) && sk == dmeta.kind {
                if sr == dst && prog.code.len() == saved_code + 1 && saved_code > chunk_first_pc {
                    let cur = prog.code[saved_code];
                    if (cur & 63) as u8 == vm::OP_FLAT_GET {
                        let slot = (cur >> 6 & 3) as u8;
                        let idx_r = (cur >> 16 & 0xFF) as u8;
                        if idx_r as u32 >= b.returns + b.args && idx_r as usize < prog.n_locals as usize && b.local(
                            idx_r,
                        ).dkind == ir::LK_NONE && (*read_cnt)[idx_r as usize] == 1 {
                            let prev = prog.code[saved_code - 1];
                            if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 3 && (prev >> 8 & 0xFF) as u8 == idx_r && (prev >> 24 & 3) as u8 == slot {
                                let orig_idx = (prev >> 16 & 0xFF) as u8;
                                prog.code.set(saved_code - 1, vm::enc(vm::OP_FLAT_GET, slot, dst, orig_idx, 0, 1));
                                prog.code.truncate(saved_code);
                            }
                        }
                    }
                }
                if sr != dst {
                    // Copy-coalescing: if `sr` is a single-use compiler temp just produced by the
                    // immediately preceding instruction in this chunk, retarget that instruction to `dst`.
                    let mut coalesced = false;
                    if prog.code.len() == saved_code && saved_code > chunk_first_pc && sr as u32 >= b.returns + b.args && sr as usize < prog.n_locals as usize && b.local(
                        sr,
                    ).dkind == ir::LK_NONE && (*read_cnt)[sr as usize] == 1 {
                        let prev = prog.code[saved_code - 1];
                        let pop = (prev & 63) as u8;
                        let pdst = (prev >> 8 & 0xFF) as u8;
                        if pdst == sr && Interp::bc_op_writes_dst(pop) {
                            prog.code.set(saved_code - 1, prev & ~0xFF00u64 | dst as u64 << 8);
                            coalesced = true;
                        }
                    }
                    if !coalesced {
                        prog.code.push(vm::enc(vm::OP_MOV, 0, dst, sr, 0, 0));
                    }
                }
                return true;
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        if rv.kind == ir::RV_UNARY {
            let mut sr: u8 = 0;
            let mut sk: u8 = 0;
            let mut sbt = BuiltinType::BT_COUNT;
            let mut sty = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut sr, &mut sk, &mut sbt, &mut sty) {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            let tok2 = (rv.b as u8) as TokenType;
            if sk == vm::RK_BOOL && dmeta.kind == vm::RK_BOOL && tok2 == TokenType::Bang {
                prog.code.push(vm::enc(vm::OP_BOOL_NOT, 0, dst, sr, 0, 0));
                return true;
            }
            if (sk == vm::RK_F64 || sk == vm::RK_F32) && dmeta.kind == sk && tok2 == TokenType::Minus {
                prog.has_float = true;
                prog.code.push(vm::enc(vm::OP_FNEG, (sk == vm::RK_F32) as u8, dst, sr, 0, 0));
                return true;
            }
            if sk == vm::RK_INT && dmeta.kind == vm::RK_INT {
                let mut tb = BuiltinType::BT_COUNT;
                if self.bt_of(b.module, rv.target, &mut tb) && bt_fixed_int(tb) && tb == dmeta.bt {
                    let bits = bt_bits(tb, pw) as u32;
                    if tok2 == TokenType::Minus && bt_signed(tb) {
                        prog.code.push(vm::enc(vm::OP_NEG_S, 0, dst, sr, 0, bits));
                        return true;
                    }
                    if tok2 == TokenType::Tilde {
                        prog.code.push(vm::enc(vm::OP_BITNOT, bt_signed(tb) as u8, dst, sr, 0, bits));
                        return true;
                    }
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC {
            let mut sr: u8 = 0;
            let mut sk: u8 = 0;
            let mut sbt = BuiltinType::BT_COUNT;
            let mut sty = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut sr, &mut sk, &mut sbt, &mut sty) {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            let mut tb = BuiltinType::BT_COUNT;
            if self.bt_of(b.module, rv.target, &mut tb) {
                if dmeta.kind == vm::RK_INT && bt_fixed_int(tb) && (sk == vm::RK_INT || sk == vm::RK_BOOL) {
                    let bits = bt_bits(tb, pw) as u32;
                    let sgn = bt_signed(tb) as u32;
                    prog.code.push(vm::enc(vm::OP_CAST_INT, 0, dst, sr, 0, bits | sgn << 8));
                    return true;
                }
                if (dmeta.kind == vm::RK_F64 || dmeta.kind == vm::RK_F32) && (tb == BuiltinType::BT_F32 || tb == BuiltinType::BT_F64) {
                    let dst_f32 = (tb == BuiltinType::BT_F32) as u8;
                    if sk == vm::RK_INT && bt_fixed_int(sbt) {
                        let sub = bt_unsigned(sbt) as u8 | dst_f32 << 1;
                        prog.code.push(vm::enc(vm::OP_TO_FLOAT, sub, dst, sr, 0, 0));
                        return true;
                    }
                    if sk == vm::RK_F64 || sk == vm::RK_F32 {
                        let src_f32 = (sk == vm::RK_F32) as u8;
                        prog.code.push(vm::enc(vm::OP_TO_FLOAT, src_f32 | dst_f32 << 1, dst, sr, 0, 1));
                        return true;
                    }
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        if rv.kind == ir::RV_BINARY {
            let mut r1: u8 = 0;
            let mut k1: u8 = 0;
            let mut bt1 = BuiltinType::BT_COUNT;
            let mut ty1 = TYPE_NONE;
            let mut r2: u8 = 0;
            let mut k2: u8 = 0;
            let mut bt2 = BuiltinType::BT_COUNT;
            let mut ty2 = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut r1, &mut k1, &mut bt1, &mut ty1) || !self.bc_scalar_op(
                b,
                prog,
                unbox,
                rv.b,
                VM_SCRATCH1,
                true,
                &mut r2,
                &mut k2,
                &mut bt2,
                &mut ty2,
            ) || k1 != k2 {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            let tok2 = rv.c as TokenType;
            if k1 == vm::RK_BOOL && dmeta.kind == vm::RK_BOOL {
                if tok2 == TokenType::AmpersandAmpersand || tok2 == TokenType::Ampersand {
                    prog.code.push(vm::enc(vm::OP_AND, 0, dst, r1, r2, 0));
                    return true;
                }
                if tok2 == TokenType::PipePipe || tok2 == TokenType::Pipe {
                    prog.code.push(vm::enc(vm::OP_OR, 0, dst, r1, r2, 0));
                    return true;
                }
                if tok2 == TokenType::EqualEqual {
                    prog.code.push(vm::enc(vm::OP_EQ, 0, dst, r1, r2, 0));
                    return true;
                }
                if tok2 == TokenType::BangEqual {
                    prog.code.push(vm::enc(vm::OP_NE, 0, dst, r1, r2, 0));
                    return true;
                }
            }
            if (k1 == vm::RK_F64 || k1 == vm::RK_F32) && !ir::generic_cmp(&rv) {
                prog.has_float = true;
                let is_f32 = (k1 == vm::RK_F32) as u8;
                if dmeta.kind == vm::RK_BOOL {
                    let cmp: i32 = if tok2 == TokenType::EqualEqual {
                        0
                    } else if tok2 == TokenType::BangEqual {
                        1
                    } else if tok2 == TokenType::LessThan {
                        2
                    } else if tok2 == TokenType::LessThanEqual {
                        3
                    } else if tok2 == TokenType::GreaterThan {
                        4
                    } else if tok2 == TokenType::GreaterThanEqual {
                        5
                    } else {
                        -1
                    };
                    if cmp >= 0 {
                        prog.code.push(vm::enc(vm::OP_FCMP, is_f32, dst, r1, r2, cmp as u32));
                        return true;
                    }
                } else if dmeta.kind == k1 {
                    if tok2 == TokenType::Plus {
                        prog.code.push(vm::enc(vm::OP_FADD, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Minus {
                        prog.code.push(vm::enc(vm::OP_FSUB, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Star {
                        prog.code.push(vm::enc(vm::OP_FMUL, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Slash {
                        prog.code.push(vm::enc(vm::OP_FDIV, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Percent {
                        prog.code.push(vm::enc(vm::OP_FREM, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                }
            }
            if k1 == vm::RK_INT {
                if dmeta.kind == vm::RK_BOOL && bt_signed(bt1) == bt_signed(bt2) {
                    let sgn = bt_signed(bt1);
                    if tok2 == TokenType::EqualEqual {
                        prog.code.push(vm::enc(vm::OP_EQ, 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::BangEqual {
                        prog.code.push(vm::enc(vm::OP_NE, 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::LessThan {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LT_S, vm::OP_LT_U), 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::LessThanEqual {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LE_S, vm::OP_LE_U), 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::GreaterThan {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LT_S, vm::OP_LT_U), 0, dst, r2, r1, 0));
                        return true;
                    }
                    if tok2 == TokenType::GreaterThanEqual {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LE_S, vm::OP_LE_U), 0, dst, r2, r1, 0));
                        return true;
                    }
                }
                if dmeta.kind == vm::RK_INT {
                    let mut rb = BuiltinType::BT_COUNT;
                    if self.bt_of(b.module, rv.target, &mut rb) && bt_fixed_int(rb) && rb == dmeta.bt {
                        if tok2 == TokenType::LeftShift || tok2 == TokenType::RightShift {
                            if bt1 == rb {
                                let bits = bt_bits(bt1, pw) as u32;
                                let sgn = bt_signed(bt1) as u8;
                                let op = pick(tok2 == TokenType::LeftShift, vm::OP_SHL, vm::OP_SHR);
                                prog.code.push(vm::enc(op, sgn, dst, r1, r2, bits));
                                return true;
                            }
                        } else if bt_signed(bt1) == bt_signed(rb) && bt_signed(bt2) == bt_signed(rb) && bt_bits(bt1, pw) <= bt_bits(
                            rb,
                            pw,
                        ) && bt_bits(bt2, pw) <= bt_bits(rb, pw) {
                            let sgn = bt_signed(rb);
                            let bits = bt_bits(rb, pw) as u32;
                            if tok2 == TokenType::Ampersand {
                                if bt1 == rb && bt2 == rb {
                                    prog.code.push(vm::enc(vm::OP_AND, 0, dst, r1, r2, 0));
                                    return true;
                                }
                            } else if tok2 == TokenType::Pipe {
                                if bt1 == rb && bt2 == rb {
                                    prog.code.push(vm::enc(vm::OP_OR, 0, dst, r1, r2, 0));
                                    return true;
                                }
                            } else if tok2 == TokenType::Caret {
                                if bt1 == rb && bt2 == rb {
                                    prog.code.push(vm::enc(vm::OP_XOR, 0, dst, r1, r2, 0));
                                    return true;
                                }
                            } else if tok2 == TokenType::Plus || tok2 == TokenType::Minus || tok2 == TokenType::Star {
                                if bits == 64 {
                                    let op = if sgn {
                                        if tok2 == TokenType::Plus {
                                            vm::OP_ADD_I64
                                        } else if tok2 == TokenType::Minus {
                                            vm::OP_SUB_I64
                                        } else {
                                            vm::OP_MUL_I64
                                        }
                                    } else if tok2 == TokenType::Plus {
                                        vm::OP_ADD_U64
                                    } else if tok2 == TokenType::Minus {
                                        vm::OP_SUB_U64
                                    } else {
                                        vm::OP_MUL_U64
                                    };
                                    prog.code.push(vm::enc(op, 0, dst, r1, r2, 0));
                                    return true;
                                }
                                let sub: u8 = if tok2 == TokenType::Plus {
                                    0
                                } else if tok2 == TokenType::Minus {
                                    1
                                } else {
                                    2
                                };
                                prog.code.push(vm::enc(vm::OP_ARITH_NARROW, sub, dst, r1, r2, bits | sgn as u32 << 8));
                                return true;
                            } else if tok2 == TokenType::Slash {
                                prog.code.push(vm::enc(vm::OP_DIV, sgn as u8, dst, r1, r2, bits));
                                return true;
                            } else if tok2 == TokenType::Percent {
                                prog.code.push(vm::enc(vm::OP_REM, sgn as u8, dst, r1, r2, bits));
                                return true;
                            }
                        }
                    }
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        if rv.kind == ir::RV_LEN && dmeta.kind == vm::RK_INT {
            let lpl = b.place(rv.a);
            if lpl.proj_len == 0 && lpl.base as usize < 256 && unbox.flat_slot[lpl.base as usize] >= 0 {
                let slot = unbox.flat_slot[lpl.base as usize] as u8;
                prog.code.push(vm::enc(vm::OP_ASSERT, 2, dst, slot, 0, 0));
                return true;
            }
            return false;
        }

        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN) && rv.item.node != ir::CHECK_LANES && rv.b == 2 && dmeta.kind == vm::RK_INT {
            let mut r1: u8 = 0;
            let mut k1: u8 = 0;
            let mut bt1 = BuiltinType::BT_COUNT;
            let mut ty1 = TYPE_NONE;
            let mut r2: u8 = 0;
            let mut k2: u8 = 0;
            let mut bt2 = BuiltinType::BT_COUNT;
            let mut ty2 = TYPE_NONE;
            if self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg(rv.a as usize),
                VM_SCRATCH0,
                true,
                &mut r1,
                &mut k1,
                &mut bt1,
                &mut ty1,
            ) && self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg((rv.a + 1) as usize),
                VM_SCRATCH1,
                true,
                &mut r2,
                &mut k2,
                &mut bt2,
                &mut ty2,
            ) && k1 == vm::RK_INT && k2 == vm::RK_INT {
                if prog.code.len() == saved_code && saved_code > chunk_first_pc && r2 as u32 >= b.returns + b.args && r2 as usize < prog.n_locals as usize && b.local(
                    r2,
                ).dkind == ir::LK_NONE && (*read_cnt)[r2 as usize] == 1 {
                    let prev = prog.code[saved_code - 1];
                    if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 2 && (prev >> 8 & 0xFF) as u8 == r2 {
                        let slot = (prev >> 16 & 3) as u8;
                        prog.code.set(saved_code - 1, vm::enc(vm::OP_ASSERT, 3, dst, r1, slot, 0));
                        return true;
                    }
                }
                prog.code.push(vm::enc(vm::OP_ASSERT, 1, dst, r1, r2, 0));
                return true;
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        prog.code.truncate(saved_code);
        prog.consts.truncate(saved_consts);
        prog.init_consts.truncate(saved_ic);
        return false;
    }

    fn bc_count_place(b: &ir::CoreBody, pid: ir::PlaceId, incl_base: bool, cnt: &mut [u32; 256]) {
        let pl = b.place(pid);
        if (incl_base || pl.proj_len != 0) && pl.base as usize < 256 {
            (*cnt)[pl.base as usize] += 1;
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                Interp::bc_count_op(b, pj.data, cnt);
            }
        }
    }

    fn bc_count_op(b: &ir::CoreBody, opid: ir::OperandId, cnt: &mut [u32; 256]) {
        if opid == ir::IR_NONE {
            return;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            Interp::bc_count_place(b, op.data, true, cnt);
        }
    }

    fn bc_count_rv(b: &ir::CoreBody, rid: ir::RvalueId, cnt: &mut [u32; 256]) {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            Interp::bc_count_op(b, rv.a, cnt);
        } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            Interp::bc_count_op(b, rv.a, cnt);
            Interp::bc_count_op(b, rv.b, cnt);
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            Interp::bc_count_place(b, rv.a, true, cnt);
        } else if rv.kind == ir::RV_SLICE {
            Interp::bc_count_place(b, rv.a, true, cnt);
            Interp::bc_count_op(b, rv.b, cnt);
            if rv.item.node != ir::IR_NONE {
                Interp::bc_count_op(b, rv.item.node, cnt);
            }
        } else if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                Interp::bc_count_op(b, b.oper_arg((rv.a + k) as usize), cnt);
            }
        }
    }

    fn bc_place_uses_local(b: &ir::CoreBody, pid: ir::PlaceId, target: u32) bool {
        let pl = b.place(pid);
        if pl.base == target {
            return true;
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP && Interp::bc_op_uses_local(b, pj.data, target) {
                return true;
            }
        }
        return false;
    }

    fn bc_op_uses_local(b: &ir::CoreBody, opid: ir::OperandId, target: u32) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            return Interp::bc_place_uses_local(b, op.data, target);
        }
        return false;
    }

    fn bc_rv_uses_local(b: &ir::CoreBody, rid: ir::RvalueId, target: u32) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            return Interp::bc_op_uses_local(b, rv.a, target);
        }
        if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            return Interp::bc_op_uses_local(b, rv.a, target) || Interp::bc_op_uses_local(b, rv.b, target);
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            return Interp::bc_place_uses_local(b, rv.a, target);
        }
        if rv.kind == ir::RV_SLICE {
            if Interp::bc_place_uses_local(b, rv.a, target) || Interp::bc_op_uses_local(b, rv.b, target) {
                return true;
            }
            return rv.item.node != ir::IR_NONE && Interp::bc_op_uses_local(b, rv.item.node, target);
        }
        if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                if Interp::bc_op_uses_local(b, b.oper_arg((rv.a + k) as usize), target) {
                    return true;
                }
            }
        }
        return false;
    }

    fn bc_block_uses_local(b: &ir::CoreBody, bi: u32, max_si: u32, check_term: bool, target: u32) bool {
        let bb = b.block(bi);
        let lim = pick(max_si < bb.stmt_len, max_si, bb.stmt_len);
        for si in 0..lim {
            let s = b.stmt(bb.stmt_start + si);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            if Interp::bc_place_uses_local(b, s.place, target) || Interp::bc_rv_uses_local(b, s.rvalue, target) {
                return true;
            }
        }
        if !check_term {
            return false;
        }
        let t = bb.term;
        if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
            return Interp::bc_op_uses_local(b, t.a, target);
        }
        if t.kind == ir::TM_CALL {
            if t.callee.node == NODE_NONE && Interp::bc_op_uses_local(b, t.a, target) {
                return true;
            }
            for ai in 0..t.args_len as usize {
                if Interp::bc_op_uses_local(b, b.oper_arg(t.args_start as usize + ai), target) {
                    return true;
                }
            }
            for di in 0..t.dests_len as usize {
                if Interp::bc_place_uses_local(b, b.dest_arg(t.dests_start as usize + di), target) {
                    return true;
                }
            }
        }
        return false;
    }

    // Verify that `init_blk` (at statement `init_si`) strictly dominates every read/write of `li`.
    fn bc_sroa_init_dominates(b: &ir::CoreBody, skip_bits: &Vector<u64>, li: u32, init_blk: u32, init_si: u32) bool {
        if Interp::bc_block_uses_local(b, init_blk, init_si, false, li) {
            return false;
        }
        if b.entry == init_blk {
            return true;
        }
        let nb = b.blocks_len() as u32;
        let mut vis = Vector::<u8>::new();
        vis.resize_default(nb as usize);
        let mut stk = Vector::<u32>::new();
        vis.set(b.entry as usize, 1);
        stk.push(b.entry);
        while stk.len() != 0 {
            let u = stk.pop().unwrap();
            if u == init_blk {
                continue;
            }
            if skip_bits.len() != 0 && ir::in_blocks(skip_bits, u) {
                continue;
            }
            let bb = b.block(u);
            if Interp::bc_block_uses_local(b, u, bb.stmt_len, true, li) {
                return false;
            }
            let t = bb.term;
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
                if t.t0 < nb && vis[t.t0 as usize] == 0 {
                    vis.set(t.t0 as usize, 1);
                    stk.push(t.t0);
                }
            } else if t.kind == ir::TM_SWITCH {
                if t.t0 < nb && vis[t.t0 as usize] == 0 {
                    vis.set(t.t0 as usize, 1);
                    stk.push(t.t0);
                }
                for k in 0..t.sw_len {
                    let tgt = (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32;
                    if tgt < nb && vis[tgt as usize] == 0 {
                        vis.set(tgt as usize, 1);
                        stk.push(tgt);
                    }
                }
            }
        }
        return true;
    }

    fn bc_check_unbox_place(self: &Self, b: &ir::CoreBody, pid: ir::PlaceId, cand_kind: &mut [u8; 256]) {
        let pl = b.place(pid);
        if pl.base as usize < 256 {
            let ck = (*cand_kind)[pl.base as usize];
            if ck == 1 {
                if pl.proj_len != 1 {
                    (*cand_kind)[pl.base as usize] = 0;
                } else {
                    let pj = b.proj(pl.proj_start);
                    if pj.kind != ir::PJ_INDEX_CONST && pj.kind != ir::PJ_INDEX_OP {
                        (*cand_kind)[pl.base as usize] = 0;
                    }
                }
            } else if ck == 2 {
                if pl.proj_len != 1 {
                    (*cand_kind)[pl.base as usize] = 0;
                } else {
                    let pj = b.proj(pl.proj_start);
                    if pj.kind != ir::PJ_FIELD || self.bc_struct_field(b, &pl, &pj) < 0 {
                        (*cand_kind)[pl.base as usize] = 0;
                    }
                }
            }
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                self.bc_check_unbox_op(b, pj.data, cand_kind);
            }
        }
    }

    fn bc_check_unbox_op(self: &Self, b: &ir::CoreBody, opid: ir::OperandId, cand_kind: &mut [u8; 256]) {
        if opid == ir::IR_NONE {
            return;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            self.bc_check_unbox_place(b, op.data, cand_kind);
        }
    }

    fn bc_check_unbox_rv(self: &Self, b: &ir::CoreBody, rid: ir::RvalueId, cand_kind: &mut [u8; 256]) {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            self.bc_check_unbox_op(b, rv.a, cand_kind);
        } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            self.bc_check_unbox_op(b, rv.a, cand_kind);
            self.bc_check_unbox_op(b, rv.b, cand_kind);
        } else if rv.kind == ir::RV_LEN {
            let pl = b.place(rv.a);
            if pl.base as usize < 256 && !(pl.proj_len == 0 && (*cand_kind)[pl.base as usize] == 1) {
                (*cand_kind)[pl.base as usize] = 0;
            }
            for i in 0..pl.proj_len {
                let pj = b.proj(pl.proj_start + i);
                if pj.kind == ir::PJ_INDEX_OP {
                    self.bc_check_unbox_op(b, pj.data, cand_kind);
                }
            }
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_DISCRIMINANT {
            let pl = b.place(rv.a);
            if pl.base as usize < 256 {
                (*cand_kind)[pl.base as usize] = 0;
            }
            for i in 0..pl.proj_len {
                let pj = b.proj(pl.proj_start + i);
                if pj.kind == ir::PJ_INDEX_OP {
                    self.bc_check_unbox_op(b, pj.data, cand_kind);
                }
            }
        } else if rv.kind == ir::RV_SLICE {
            let pl = b.place(rv.a);
            if pl.base as usize < 256 {
                (*cand_kind)[pl.base as usize] = 0;
            }
            self.bc_check_unbox_op(b, rv.b, cand_kind);
            if rv.item.node != ir::IR_NONE {
                self.bc_check_unbox_op(b, rv.item.node, cand_kind);
            }
        } else if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                self.bc_check_unbox_op(b, b.oper_arg((rv.a + k) as usize), cand_kind);
            }
        }
    }

    fn bc_place_touches_unbox(b: &ir::CoreBody, unbox: &BcUnbox, pid: ir::PlaceId) bool {
        let pl = b.place(pid);
        if pl.base as usize < 256 && (unbox.flat_slot[pl.base as usize] >= 0 || unbox.sroa_base[pl.base as usize] != 0) {
            return true;
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP && Interp::bc_op_touches_unbox(b, unbox, pj.data) {
                return true;
            }
        }
        return false;
    }

    fn bc_op_touches_unbox(b: &ir::CoreBody, unbox: &BcUnbox, opid: ir::OperandId) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            return Interp::bc_place_touches_unbox(b, unbox, op.data);
        }
        return false;
    }

    fn bc_rv_touches_unbox(b: &ir::CoreBody, unbox: &BcUnbox, rid: ir::RvalueId) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            return Interp::bc_op_touches_unbox(b, unbox, rv.a);
        }
        if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            return Interp::bc_op_touches_unbox(b, unbox, rv.a) || Interp::bc_op_touches_unbox(b, unbox, rv.b);
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            return Interp::bc_place_touches_unbox(b, unbox, rv.a);
        }
        if rv.kind == ir::RV_SLICE {
            if Interp::bc_place_touches_unbox(b, unbox, rv.a) || Interp::bc_op_touches_unbox(b, unbox, rv.b) {
                return true;
            }
            return rv.item.node != ir::IR_NONE && Interp::bc_op_touches_unbox(b, unbox, rv.item.node);
        }
        if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                if Interp::bc_op_touches_unbox(b, unbox, b.oper_arg((rv.a + k) as usize)) {
                    return true;
                }
            }
        }
        return false;
    }

    // Compile `CoreBody` `b` into a register bytecode program `vm::BcProg`. When `prove_mode` is
    // true (`@prove_exhaustive`), ghost, `panics if`, and `decreases` contract chains are bypassed
    // at compile time while active `requires`/`ensures`/`invariant`/`assert` checks execute.
    fn bc_compile(self: &mut Self, b: &ir::CoreBody, prove_mode: bool) vm::BcProg {
        let mut escaped = false;
        let prog = self.bc_compile_inner(b, prove_mode, true, &mut escaped);
        if escaped {
            let mut escaped2 = false;
            return self.bc_compile_inner(b, prove_mode, false, &mut escaped2);
        }
        return prog;
    }

    fn bc_compile_inner(self: &mut Self, b: &ir::CoreBody, prove_mode: bool, allow_unbox: bool, escaped: &mut bool) vm::BcProg {
        let mut prog = vm::BcProg::new();
        let nl = b.locals_len();
        let nb = b.blocks_len();
        prog.n_locals = nl as u32;
        prog.n_regs = nl as u32;
        prog.n_returns = b.returns;
        prog.n_args = b.args;
        prog.has_loop = bc_has_back_edge(b);

        let mut skip_bits = Vector::<u64>::new();
        if prove_mode && b.contracts.len() != 0 {
            skip_bits = ir_ct::ghost_blocks(b, true, false);
        }

        // Pass 1: find address-taken locals and count reads per local (for single-use temp coalescing
        // and fused compare-and-branch lowering).
        let mut addr_taken: [bool; 256] = [false; 256];
        let mut read_cnt: [u32; 256] = [0u32; 256];
        for ri in 0..b.returns as usize {
            if ri < 256 {
                read_cnt[ri] += 1;
            }
        }
        for bi in 0..nb as u32 {
            if skip_bits.len() != 0 && ir::in_blocks(&skip_bits, bi) {
                continue;
            }
            let bb = b.block(bi);
            for si in 0..bb.stmt_len {
                let s = b.stmt(bb.stmt_start + si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                Interp::bc_count_place(b, s.place, false, &mut read_cnt);
                Interp::bc_count_rv(b, s.rvalue, &mut read_cnt);
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
                    let base = b.place(rv.a).base as usize;
                    if base < 256 {
                        addr_taken[base] = true;
                    }
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                Interp::bc_count_op(b, t.a, &mut read_cnt);
            } else if t.kind == ir::TM_DROP && t.a != ir::IR_NONE {
                Interp::bc_count_place(b, t.a, true, &mut read_cnt);
            } else if t.kind == ir::TM_CALL {
                if t.callee.node == NODE_NONE {
                    Interp::bc_count_op(b, t.a, &mut read_cnt);
                }
                for ai in 0..t.args_len as usize {
                    Interp::bc_count_op(b, b.oper_arg(t.args_start as usize + ai), &mut read_cnt);
                }
                for di in 0..t.dests_len as usize {
                    Interp::bc_count_place(b, b.dest_arg(t.dests_start as usize + di), false, &mut read_cnt);
                }
                let direct_fn = t.callee.node != NODE_NONE && !Ast::in_body(t.callee.node) && t.iface == TYPE_NONE;
                for ai in 0..t.args_len as usize {
                    let op = b.operand(b.oper_arg(t.args_start as usize + ai));
                    if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                        continue;
                    }
                    let pl = b.place(op.data);
                    if pl.proj_len != 0 || pl.base as usize >= 256 {
                        continue;
                    }
                    let mut maybe_ref = !direct_fn;
                    if direct_fn {
                        let da = self.p().module_ast_const(t.callee.module);
                        if da.at_const(t.callee.node).kind == NodeKind::NODE_FUNCTION {
                            let ps = da.ext(t.callee.node).function.params;
                            if ai < ps.len as usize {
                                let pn = da.at_const(da.list(ps)[ai]);
                                if pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE {
                                    let pty = self.tof(t.callee.module, da, pn.as_data.parameter.ty);
                                    if pty != TYPE_NONE && self.ref_like(t.callee.module, pty) {
                                        maybe_ref = true;
                                    }
                                }
                            }
                        } else {
                            maybe_ref = true;
                        }
                    }
                    if maybe_ref {
                        addr_taken[pl.base as usize] = true;
                    }
                }
            }
        }

        // Pass 1b: detect non-escaping local fixed-size scalar arrays (flat u64 backing) and
        // non-escaping local scalar structs (SROA into dedicated scalar registers).
        let mut unbox = BcUnbox {
            sroa_base: [0u8; 256],
            sroa_nf: [0u8; 256],
            flat_slot: [-1i8; 256],
            flat_kind: [0u8; 4],
            flat_bt: [BuiltinType::BT_COUNT; 4],
            flat_len: [0u32; 4],
        };
        let mut cand_kind: [u8; 256] = [0u8; 256]; // 1: flat array, 2: SROA struct
        let mut cand_arr_len: [u32; 256] = [0u32; 256];
        let mut cand_arr_rk: [u8; 256] = [0u8; 256];
        let mut cand_arr_bt: [BuiltinType; 256] = [BuiltinType::BT_COUNT; 256];
        let mut cand_nf: [u8; 256] = [0u8; 256];
        let mut cand_dm: [ModuleId; 256] = [0u16; 256];
        let mut cand_dn: [NodeId; 256] = [NODE_NONE; 256];
        let mut any_cand = false;
        if allow_unbox && nl < VM_SCRATCH2 as usize {
            let first_local = (b.returns + b.args) as usize;
            for li in first_local..nl {
                let lc = b.local(li as u32);
                if addr_taken[li] || lc.storage == ir::LS_STATIC_REF || lc.ty == TYPE_NONE || self.ref_like(
                    b.module,
                    lc.ty,
                ) {
                    continue;
                }
                let mut rm: ModuleId = 0;
                let mut rt = TYPE_NONE;
                if !self.rty(b.module, lc.ty, &mut rm, &mut rt) {
                    continue;
                }
                let y = *self.p().module_ast_const(rm).type_at(rt);
                if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
                    let alen = y.as_data.arr.len;
                    if alen >= 1 && alen <= 65536 && !self.ref_like(rm, y.as_data.arr.elem) {
                        let mut ebt = BuiltinType::BT_COUNT;
                        if self.bt_of(rm, y.as_data.arr.elem, &mut ebt) {
                            let erk = if bt_fixed_int(ebt) {
                                vm::RK_INT
                            } else if ebt == BuiltinType::BT_BOOL {
                                vm::RK_BOOL
                            } else if ebt == BuiltinType::BT_F32 {
                                vm::RK_F32
                            } else if ebt == BuiltinType::BT_F64 {
                                vm::RK_F64
                            } else {
                                vm::RK_BOXED
                            };
                            if erk != vm::RK_BOXED {
                                cand_kind[li] = 1;
                                cand_arr_len[li] = alen;
                                cand_arr_rk[li] = erk;
                                cand_arr_bt[li] = ebt;
                                any_cand = true;
                            }
                        }
                    }
                } else if y.kind == TypeKind::TYPE_STRUCT {
                    let dm = y.module;
                    let dn = y.as_data.decl;
                    let da = self.p().module_ast_const(dm);
                    if da.at_const(dn).kind == NodeKind::NODE_STRUCT && !da.ext_agg(dn).is_union && !self.user_free(
                        dm,
                        dn,
                    ) {
                        let agg = da.ext_agg(dn);
                        let mut nf: u32 = 0;
                        let mut all_scalar = true;
                        for mi in 0..agg.members.len {
                            let fid = da.list(agg.members)[mi as usize];
                            if !agg.is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                                continue;
                            }
                            nf += 1;
                            if nf > 8 {
                                all_scalar = false;
                                break;
                            }
                            let ftn = da.member_type_node(fid, agg.is_tuple);
                            let fty = self.tof(dm, da, ftn);
                            let mut fbt = BuiltinType::BT_COUNT;
                            if fty == TYPE_NONE || self.ref_like(dm, fty) || !self.bt_of(dm, fty, &mut fbt) || !(bt_fixed_int(
                                fbt,
                            ) || fbt == BuiltinType::BT_BOOL || fbt == BuiltinType::BT_F32 || fbt == BuiltinType::BT_F64) {
                                all_scalar = false;
                                break;
                            }
                        }
                        if all_scalar && nf >= 1 && nf <= 8 {
                            cand_kind[li] = 2;
                            cand_nf[li] = nf as u8;
                            cand_dm[li] = dm;
                            cand_dn[li] = dn;
                            any_cand = true;
                        }
                    }
                }
            }
        }
        let mut sroa_init_cnt: [u32; 256] = [0u32; 256];
        let mut sroa_init_blk: [u32; 256] = [0u32; 256];
        let mut sroa_init_si: [u32; 256] = [0u32; 256];
        if any_cand {
            for bi in 0..nb as u32 {
                if skip_bits.len() != 0 && ir::in_blocks(&skip_bits, bi) {
                    continue;
                }
                let bb = b.block(bi);
                for si in 0..bb.stmt_len {
                    let s = b.stmt(bb.stmt_start + si);
                    if s.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let pl = b.place(s.place);
                    let rv = b.rvalue(s.rvalue);
                    let base = pl.base as usize;
                    if base < 256 && cand_kind[base] != 0 {
                        if cand_kind[base] == 1 {
                            if pl.proj_len == 0 {
                                let ok_init = rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY && rv.b == cand_arr_len[base];
                                if !ok_init {
                                    cand_kind[base] = 0;
                                }
                            } else if pl.proj_len == 1 {
                                let pj = b.proj(pl.proj_start);
                                if pj.kind != ir::PJ_INDEX_CONST && pj.kind != ir::PJ_INDEX_OP || rv.kind != ir::RV_USE {
                                    cand_kind[base] = 0;
                                }
                            } else {
                                cand_kind[base] = 0;
                            }
                        } else if cand_kind[base] == 2 {
                            if pl.proj_len == 0 {
                                if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT && rv.b == cand_nf[base] as u32 && !Interp::bc_rv_uses_local(
                                    b,
                                    s.rvalue,
                                    pl.base,
                                ) {
                                    sroa_init_cnt[base] += 1;
                                    sroa_init_blk[base] = bi;
                                    sroa_init_si[base] = si;
                                } else {
                                    cand_kind[base] = 0;
                                }
                            } else if pl.proj_len == 1 {
                                let pj = b.proj(pl.proj_start);
                                let ok_rv = rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_BINARY || rv.kind == ir::RV_CAST;
                                if pj.kind != ir::PJ_FIELD || !ok_rv || self.bc_struct_field(b, &pl, &pj) < 0 {
                                    cand_kind[base] = 0;
                                }
                            } else {
                                cand_kind[base] = 0;
                            }
                        }
                    }
                    for pi in 0..pl.proj_len {
                        let pj = b.proj(pl.proj_start + pi);
                        if pj.kind == ir::PJ_INDEX_OP {
                            self.bc_check_unbox_op(b, pj.data, &mut cand_kind);
                        }
                    }
                    self.bc_check_unbox_rv(b, s.rvalue, &mut cand_kind);
                }
                let t = bb.term;
                if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                    self.bc_check_unbox_op(b, t.a, &mut cand_kind);
                } else if t.kind == ir::TM_CALL {
                    if t.callee.node == NODE_NONE {
                        self.bc_check_unbox_op(b, t.a, &mut cand_kind);
                    }
                    for ai in 0..t.args_len as usize {
                        self.bc_check_unbox_op(b, b.oper_arg(t.args_start as usize + ai), &mut cand_kind);
                    }
                    for di in 0..t.dests_len as usize {
                        self.bc_check_unbox_place(b, b.dest_arg(t.dests_start as usize + di), &mut cand_kind);
                    }
                }
            }
            let first_local = (b.returns + b.args) as usize;
            for li in first_local..nl {
                if cand_kind[li] == 1 {
                    if prog.flat_lens.len() < vm::VM_MAX_FLAT {
                        let slot = prog.flat_lens.len();
                        unbox.flat_slot[li] = slot as i8;
                        unbox.flat_kind[slot] = cand_arr_rk[li];
                        unbox.flat_bt[slot] = cand_arr_bt[li];
                        unbox.flat_len[slot] = cand_arr_len[li];
                        prog.flat_lens.push(cand_arr_len[li]);
                        prog.flat_total += cand_arr_len[li];
                    }
                } else if cand_kind[li] == 2 {
                    if sroa_init_cnt[li] == 1 && Interp::bc_sroa_init_dominates(
                        b,
                        &skip_bits,
                        li as u32,
                        sroa_init_blk[li],
                        sroa_init_si[li],
                    ) {
                        let nf = cand_nf[li] as usize;
                        if prog.n_regs as usize + nf <= VM_SCRATCH2 as usize {
                            unbox.sroa_base[li] = prog.n_regs as u8;
                            unbox.sroa_nf[li] = nf as u8;
                            prog.n_regs += nf as u32;
                        }
                    }
                }
            }
        }

        // Pass 2: classify every local into RK_INT / RK_BOOL / RK_F64 / RK_F32 / RK_BOXED, then
        // append `RegMeta` entries for allocated SROA field registers (`n_locals..n_regs`).
        for li in 0..nl {
            let lc = b.local(li as u32);
            let mut kind = vm::RK_BOXED;
            let mut bt = BuiltinType::BT_COUNT;
            if !addr_taken[li] && lc.storage != ir::LS_STATIC_REF && !self.ref_like(b.module, lc.ty) {
                if self.bt_of(b.module, lc.ty, &mut bt) {
                    if bt_fixed_int(bt) {
                        kind = vm::RK_INT;
                    } else if bt == BuiltinType::BT_BOOL {
                        kind = vm::RK_BOOL;
                    } else if bt == BuiltinType::BT_F32 {
                        kind = vm::RK_F32;
                    } else if bt == BuiltinType::BT_F64 {
                        kind = vm::RK_F64;
                    }
                }
            }
            if kind == vm::RK_BOXED && unbox.flat_slot[li] < 0 && unbox.sroa_base[li] == 0 && !(prove_mode && lc.dkind == ir::LK_GHOST) {
                prog.needs_env = true;
            }
            prog.meta.push(vm::RegMeta { kind: kind, bt: bt, ty: lc.ty });
        }
        if prog.n_regs > prog.n_locals {
            let first_local = (b.returns + b.args) as usize;
            for li in first_local..nl {
                if unbox.sroa_base[li] == 0 {
                    continue;
                }
                let dm = cand_dm[li];
                let dn = cand_dn[li];
                let da = self.p().module_ast_const(dm);
                let agg = da.ext_agg(dn);
                for mi in 0..agg.members.len {
                    let fid = da.list(agg.members)[mi as usize];
                    if !agg.is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                        continue;
                    }
                    let ftn = da.member_type_node(fid, agg.is_tuple);
                    let fty = self.tof(dm, da, ftn);
                    let mut fbt = BuiltinType::BT_COUNT;
                    let _ = self.bt_of(dm, fty, &mut fbt);
                    let fk = if bt_fixed_int(fbt) {
                        vm::RK_INT
                    } else if fbt == BuiltinType::BT_BOOL {
                        vm::RK_BOOL
                    } else if fbt == BuiltinType::BT_F32 {
                        vm::RK_F32
                    } else {
                        vm::RK_F64
                    };
                    prog.meta.push(vm::RegMeta { kind: fk, bt: fbt, ty: fty });
                }
            }
        }

        // Pass 3: lower each basic block, emitting OP_TICK chunks and recording jump fixups.
        let mut fixups = Vector::<u64>::new();
        let mut reads = Vector::<u8>::new();
        for bi in 0..nb as u32 {
            prog.blk_pc.push(prog.code.len() as u32);
            if skip_bits.len() != 0 {
                let past = ir_ct::past_site(b, bi, false);
                if past != bi {
                    if past as usize < nb {
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, past, nb as u32);
                    } else {
                        prog.needs_env = true;
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                    continue;
                }
                if ir::in_blocks(&skip_bits, bi) {
                    continue;
                }
            }
            let bb = b.block(bi);
            let fallthrough = bi + 1;
            let mut si: u32 = 0;
            let mut chunk_first_pc = prog.code.len();
            while si < bb.stmt_len {
                let mut chunk_end = si + vm::VM_BLOCK_CHUNK;
                if chunk_end > bb.stmt_len {
                    chunk_end = bb.stmt_len;
                }
                let mut cost: u32 = 0;
                for k in si..chunk_end {
                    if b.stmt(bb.stmt_start + k).kind == ir::ST_ASSIGN {
                        cost += 1;
                    }
                }
                if chunk_end == bb.stmt_len {
                    cost += 1; // terminator tick
                }
                if cost != 0 {
                    prog.code.push(vm::enc(vm::OP_TICK, 0, 0, 0, 0, cost));
                }
                chunk_first_pc = prog.code.len();
                for k in si..chunk_end {
                    let stmt_idx = bb.stmt_start + k;
                    let s = b.stmt(stmt_idx);
                    if s.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    if !self.bc_try_stmt(b, &mut prog, &unbox, stmt_idx, &read_cnt, chunk_first_pc) {
                        if allow_unbox && (Interp::bc_place_touches_unbox(b, &unbox, s.place) || Interp::bc_rv_touches_unbox(
                            b,
                            &unbox,
                            s.rvalue,
                        )) {
                            *escaped = true;
                            return prog;
                        }
                        prog.needs_env = true;
                        reads.clear();
                        Interp::bc_place_reads(b, &prog, s.place, false, &mut reads);
                        Interp::bc_rv_reads(b, &prog, s.rvalue, &mut reads);
                        Interp::bc_emit_sync_out(&mut prog, &reads);
                        prog.code.push(vm::enc(vm::OP_FALLBACK_STMT, 0, 0, 0, 0, stmt_idx));
                        let dpl = b.place(s.place);
                        if dpl.proj_len == 0 && prog.meta[dpl.base as usize].kind != vm::RK_BOXED {
                            prog.code.push(vm::enc(vm::OP_SYNC_IN, 0, dpl.base as u8, 0, 0, 0));
                        }
                        chunk_first_pc = prog.code.len();
                    }
                }
                si = chunk_end;
            }
            if bb.stmt_len == 0 {
                prog.code.push(vm::enc(vm::OP_TICK, 0, 0, 0, 0, 1));
                chunk_first_pc = prog.code.len();
            }

            let t = bb.term;
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP {
                let tgt = if skip_bits.len() != 0 {
                    ir_ct::past_site(b, t.t0, false)
                } else {
                    t.t0
                };
                if tgt as usize < nb {
                    Interp::bc_emit_jmp(&mut prog, &mut fixups, tgt, fallthrough);
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                }
            } else if t.kind == ir::TM_RETURN {
                if b.returns == 0 || b.returns == 1 && prog.meta[0].kind != vm::RK_BOXED {
                    prog.code.push(vm::enc(vm::OP_RET_SCALAR, 0, 0, 0, 0, 0));
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_RET_FULL, 0, 0, 0, 0, 0));
                }
            } else if t.kind == ir::TM_ASSERT {
                if t.proved == ir::CP_ASSUME {
                    if t.t0 as usize < nb {
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, t.t0, fallthrough);
                    } else {
                        prog.needs_env = true;
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                } else {
                    let saved_code = prog.code.len();
                    let saved_consts = prog.consts.len();
                    let saved_ic = prog.init_consts.len();
                    let mut cr: u8 = 0;
                    let mut ck: u8 = 0;
                    let mut cbt = BuiltinType::BT_COUNT;
                    let mut cty = TYPE_NONE;
                    if t.t0 as usize < nb && self.bc_scalar_op(
                        b,
                        &mut prog,
                        &unbox,
                        t.a,
                        VM_SCRATCH0,
                        true,
                        &mut cr,
                        &mut ck,
                        &mut cbt,
                        &mut cty,
                    ) && ck == vm::RK_BOOL {
                        prog.code.push(vm::enc(vm::OP_ASSERT, 0, cr, 0, 0, bi));
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, t.t0, fallthrough);
                    } else {
                        if allow_unbox && Interp::bc_op_touches_unbox(b, &unbox, t.a) {
                            *escaped = true;
                            return prog;
                        }
                        prog.code.truncate(saved_code);
                        prog.consts.truncate(saved_consts);
                        prog.init_consts.truncate(saved_ic);
                        prog.needs_env = true;
                        reads.clear();
                        Interp::bc_op_reads(b, &prog, t.a, &mut reads);
                        Interp::bc_emit_sync_out(&mut prog, &reads);
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                }
            } else if t.kind == ir::TM_SWITCH {
                let mut lowered = false;
                if t.sw_len == 1 && t.t0 as usize < nb {
                    let pair = b.switch_pair(t.sw_start as usize);
                    let pval = (pair >> 32) as u32;
                    let ptgt = (pair & 0xFFFFFFFFu64) as u32;
                    if ptgt as usize < nb {
                        let saved_code = prog.code.len();
                        let saved_consts = prog.consts.len();
                        let saved_ic = prog.init_consts.len();
                        let mut dr: u8 = 0;
                        let mut dk: u8 = 0;
                        let mut dbt = BuiltinType::BT_COUNT;
                        let mut dty = TYPE_NONE;
                        if self.bc_scalar_op(
                            b,
                            &mut prog,
                            &unbox,
                            t.a,
                            VM_SCRATCH0,
                            true,
                            &mut dr,
                            &mut dk,
                            &mut dbt,
                            &mut dty,
                        ) {
                            let is_bool = dk == vm::RK_BOOL;
                            let is_narrow_int = dk == vm::RK_INT && bt_bits(dbt, self.pw()) <= 32;
                            let mut j_is_nz = false;
                            let mut j_tgt: u32 = 0;
                            let mut else_tgt: u32 = fallthrough;
                            if (is_bool || is_narrow_int) && pval == 0 {
                                // 0 -> ptgt, nonzero -> t.t0
                                if t.t0 == fallthrough {
                                    j_is_nz = false;
                                    j_tgt = ptgt;
                                } else if ptgt == fallthrough {
                                    j_is_nz = true;
                                    j_tgt = t.t0;
                                } else {
                                    j_is_nz = false;
                                    j_tgt = ptgt;
                                    else_tgt = t.t0;
                                }
                                lowered = true;
                            } else if is_bool && pval == 1 {
                                // 1 (nonzero) -> ptgt, 0 -> t.t0
                                if t.t0 == fallthrough {
                                    j_is_nz = true;
                                    j_tgt = ptgt;
                                } else if ptgt == fallthrough {
                                    j_is_nz = false;
                                    j_tgt = t.t0;
                                } else {
                                    j_is_nz = true;
                                    j_tgt = ptgt;
                                    else_tgt = t.t0;
                                }
                                lowered = true;
                            }
                            if lowered {
                                // Fuse single-use comparison temp + conditional jump into OP_JLE_S / OP_JGE_U.
                                let mut fused = false;
                                if is_bool && prog.code.len() == saved_code && saved_code > chunk_first_pc && dr as u32 >= b.returns + b.args && dr as usize < nl && b.local(
                                    dr,
                                ).dkind == ir::LK_NONE && read_cnt[dr as usize] == 1 {
                                    let prev_pc = saved_code - 1;
                                    let prev = prog.code[prev_pc];
                                    let pop = (prev & 63) as u8;
                                    let pdst = (prev >> 8 & 0xFF) as u8;
                                    let ps1 = (prev >> 16 & 0xFF) as u8;
                                    let ps2 = (prev >> 24 & 0xFF) as u8;
                                    if pdst == dr {
                                        if !j_is_nz && pop == vm::OP_LT_S {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JLE_S, 0, 0, ps2, ps1, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        } else if !j_is_nz && pop == vm::OP_LT_U {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JGE_U, 0, 0, ps1, ps2, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        } else if j_is_nz && pop == vm::OP_LE_S {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JLE_S, 0, 0, ps1, ps2, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        } else if j_is_nz && pop == vm::OP_LE_U {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JGE_U, 0, 0, ps2, ps1, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        }
                                    }
                                }
                                if !fused {
                                    let pc = prog.code.len() as u32;
                                    prog.code.push(vm::enc(pick(j_is_nz, vm::OP_JNZ, vm::OP_JZ), 0, dr, 0, 0, 0));
                                    fixups.push(pc as u64 << 32 | j_tgt as u64);
                                }
                                if else_tgt != fallthrough {
                                    Interp::bc_emit_jmp(&mut prog, &mut fixups, else_tgt, fallthrough);
                                }
                            }
                        }
                        if !lowered {
                            prog.code.truncate(saved_code);
                            prog.consts.truncate(saved_consts);
                            prog.init_consts.truncate(saved_ic);
                        }
                    }
                }
                if !lowered {
                    if allow_unbox && Interp::bc_op_touches_unbox(b, &unbox, t.a) {
                        *escaped = true;
                        return prog;
                    }
                    prog.needs_env = true;
                    reads.clear();
                    Interp::bc_op_reads(b, &prog, t.a, &mut reads);
                    Interp::bc_emit_sync_out(&mut prog, &reads);
                    prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                }
            } else if t.kind == ir::TM_CALL {
                let can_fast = t.t0 as usize < nb && self.bc_try_fast_op(
                    b,
                    &mut prog,
                    &unbox,
                    &t,
                    &read_cnt,
                    chunk_first_pc,
                    &mut fixups,
                    fallthrough,
                );
                let can_direct = !can_fast && t.t0 as usize < nb && self.bc_try_direct_call(
                    b,
                    &mut prog,
                    &unbox,
                    bi,
                    &t,
                    &mut fixups,
                    fallthrough,
                );
                if !can_fast && !can_direct {
                    if allow_unbox {
                        if t.callee.node == NODE_NONE && Interp::bc_op_touches_unbox(b, &unbox, t.a) {
                            *escaped = true;
                            return prog;
                        }
                        for ai in 0..t.args_len {
                            if Interp::bc_op_touches_unbox(b, &unbox, b.oper_arg((t.args_start + ai) as usize)) {
                                *escaped = true;
                                return prog;
                            }
                        }
                        for di in 0..t.dests_len {
                            if Interp::bc_place_touches_unbox(b, &unbox, b.dest_arg((t.dests_start + di) as usize)) {
                                *escaped = true;
                                return prog;
                            }
                        }
                    }
                    prog.needs_env = true;
                    prog.is_leaf = false;
                    reads.clear();
                    if t.callee.node == NODE_NONE {
                        Interp::bc_op_reads(b, &prog, t.a, &mut reads);
                    }
                    for ai in 0..t.args_len {
                        Interp::bc_op_reads(b, &prog, b.oper_arg((t.args_start + ai) as usize), &mut reads);
                    }
                    for di in 0..t.dests_len {
                        Interp::bc_place_reads(b, &prog, b.dest_arg((t.dests_start + di) as usize), false, &mut reads);
                    }
                    Interp::bc_emit_sync_out(&mut prog, &reads);
                    if t.t0 as usize < nb {
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 1, 0, 0, 0, bi));
                        for di in 0..t.dests_len {
                            let dp = b.place(b.dest_arg((t.dests_start + di) as usize));
                            if dp.proj_len == 0 && prog.meta[dp.base as usize].kind != vm::RK_BOXED {
                                prog.code.push(vm::enc(vm::OP_SYNC_IN, 0, dp.base as u8, 0, 0, 0));
                            }
                        }
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, t.t0, fallthrough);
                    } else {
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                }
            } else {
                prog.needs_env = true;
                prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
            }
        }

        // Patch jump offsets.
        for fi in 0..fixups.len() {
            let fx = fixups[fi];
            let jpc = (fx >> 32) as usize;
            let tblk = (fx & 0xFFFFFFFFu64) as usize;
            let tpc = prog.blk_pc[tblk];
            let off = (tpc as i32 - jpc as i32) as u32;
            prog.code.set(jpc, prog.code[jpc] & 0xFFFFFFFFu64 | off as u64 << 32);
        }

        // Pure-scalar direct-call eligibility: no env, no flat arrays, <= 1 return, fits 64-reg stack frame without overflow consts.
        let mut pure = !prog.needs_env && prog.flat_lens.len() == 0 && prog.n_returns <= 1 && prog.consts.len() == 0 && prog.n_regs as usize + prog.init_consts.len() <= 64;
        if pure && prog.n_returns == 1 && prog.meta[0].kind == vm::RK_BOXED {
            pure = false;
        }
        if pure {
            for ai in 0..prog.n_args as usize {
                let li = prog.n_returns as usize + ai;
                if li >= nl || prog.meta[li].kind == vm::RK_BOXED {
                    pure = false;
                    break;
                }
            }
        }
        prog.pure_scalar = pure;
        return prog;
    }

    @cold
    const fn bc_finish_trap(self: &mut Self, b: &ir::CoreBody, st_vm: &vm::VmState, st: u32) {
        if st == vm::VM_TRAP_OVF {
            self.it_trap(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
        } else if st == vm::VM_TRAP_DIV0 {
            self.it_trap(IT_TRAP_UB_DIV_ZERO, "division by zero");
        } else if st == vm::VM_TRAP_SHIFT {
            self.it_trap(IT_TRAP_UB_SHIFT, "shift out of range");
        } else if st == vm::VM_TRAP_ASSERT {
            if self.pa_on && !self.failed {
                let blk = st_vm.aux_u32;
                self.assert_failed(b, blk, b.block(blk).term.span);
            }
            let _ = self.bail();
        } else if st == vm::VM_TRAP_OOB {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
        } else if st == vm::VM_TRAP_IDX_OOB {
            self.it_trap(IT_TRAP_UB_OOB, "index out of bounds");
        } else if st == vm::VM_FAIL && !self.failed {
            let _ = self.bail();
        }
    }

    fn bc_flush_inline_refs(self: &mut Self, prog: &vm::BcProg, ref_mask: u64) {
        let mut rm = ref_mask >> 1;
        if rm == 0 || self.reads == null && self.rd_cap == 0 && !(self.dyn_rec && self.cur_item != loader::ITEM_NONE) {
            return;
        }
        let mut idx: usize = 0;
        while rm != 0 {
            if (rm & 1) != 0 {
                let d = *prog.inline_refs.at(idx);
                self.note_read(d.module, d.node);
                self.note_body_edge(d.module, d.node);
            }
            rm >>= 1;
            idx += 1;
        }
    }

    fn bc_run(self: &mut Self, b: &ir::CoreBody, prog_ptr: *mut vm::BcProg, args: &Vector<IVal>) IVal {
        let prog = unsafe &*prog_ptr;
        let mut env: u32 = 0;
        let mut env_slots: *mut void = null;
        if prog.needs_env {
            env = self.obj_new(b.locals_len() as u32);
            if env == 0 {
                return none();
            }
            self.obj_mut(env).frame = 1;
            env_slots = self.obj_mut(env).slots.as_mut_ptr();
        }
        self.in_run += 1;
        let mut regs: [u64; 256] = [0u64; 256];
        for i in 0..args.len() {
            let li = b.returns as usize + i;
            if li >= b.locals_len() {
                continue;
            }
            let rm = *prog.meta.at(li);
            let a0 = *args.at(i);
            if rm.kind != vm::RK_BOXED {
                let mut u: u64 = 0;
                if !vm_val_to_u64(rm.kind, a0, &mut u) {
                    // Argument kind mismatch (e.g. generic/untyped edge case): run exact fallback.
                    self.in_run -= 1;
                    return self.run_interp(b, args);
                }
                regs[li] = u;
            } else {
                let lty = b.local(li as u32).ty;
                let mut av = if a0.kind != IV_OBJ && a0.kind != IV_STR && a0.kind != IV_PTR {
                    a0
                } else if self.ref_like(b.module, lty) {
                    a0
                } else {
                    self.obj_clone(a0, 0)
                };
                if av.kind == IV_OBJ || av.kind == IV_PTR {
                    av = self.maybe_slice_wrap(b.module, lty, av);
                }
                self.obj_mut(env).slots.set(li, av);
                env_slots = self.obj_mut(env).slots.as_mut_ptr();
            }
        }
        if self.failed {
            self.in_run -= 1;
            return none();
        }
        let nr = prog.n_regs as usize;
        for i in 0..prog.init_consts.len() {
            regs[nr + i] = *prog.init_consts.at(i);
        }
        let mut flat_slab = Vector::<u64>::new();
        let mut flat_base: [*mut u64; 4] = [null as *mut u64; 4];
        if prog.flat_total != 0 {
            flat_slab.resize_default(prog.flat_total as usize);
            let sp = flat_slab.as_mut_ptr();
            let mut off: usize = 0;
            for fi in 0..prog.flat_lens.len() {
                flat_base[fi] = unsafe {
                    sp + off
                };
                off += prog.flat_lens[fi] as usize;
            }
        }
        let base_ip = prog.code.as_ptr();
        let entry_pc = prog.blk_pc[b.entry as usize] as usize;
        let rem_init = if self.steps >= self.max_steps {
            0u32
        } else {
            self.max_steps - self.steps
        };
        let mut slice = if rem_init < vm::VM_SLICE as u32 {
            rem_init as i32
        } else {
            vm::VM_SLICE
        };
        let mut vm_st = vm::VmState {
            ctx: self,
            body: b,
            env: env,
            env_slots: env_slots,
            consts: prog.consts.as_ptr(),
            ip_base: base_ip,
            ip_out: base_ip,
            steps_left: slice,
            aux_u32: 0,
            ref_mask: 0,
            prog: prog_ptr,
            fm_refused: self.fm_refused(),
            flat_arrs: [vm::FlatArr { ptr: null, len: 0 }; 4],
            flat_base: flat_base,
        };
        let tab = (&self.bc_tab) as *const vm::OpTab;
        let mut cur_ip = unsafe {
            base_ip + entry_pc
        };
        let mut st = vm::VM_RET;
        loop {
            vm_st.steps_left = slice;
            st = vm::enter(&mut vm_st, cur_ip, &mut regs[0], tab);
            let used = (slice - vm_st.steps_left) as u32;
            self.steps += used;
            self.ticks += used;
            if st != vm::VM_YIELD {
                break;
            }
            if self.steps > self.max_steps {
                self.steps = self.max_steps + 1;
                self.it_trap(IT_TRAP_BUDGET_STEPS, "const-eval step budget exceeded");
                st = vm::VM_FAIL;
                break;
            }
            if loader::stop_now() {
                self.it_trap(IT_TRAP_BUDGET_STEPS, "the API request that runs the evaluation stopped it");
                st = vm::VM_FAIL;
                break;
            }
            let rem_b = self.max_steps - self.steps;
            slice = if rem_b < vm::VM_SLICE as u32 {
                if rem_b == 0 {
                    1
                } else {
                    rem_b as i32
                }
            } else {
                vm::VM_SLICE
            };
            cur_ip = vm_st.ip_out;
        }
        self.bc_flush_inline_refs(prog, vm_st.ref_mask);
        if st != vm::VM_RET {
            self.bc_finish_trap(b, &vm_st, st);
            self.in_run -= 1;
            return none();
        }
        let mut r = iv_unit();
        if b.returns == 0 {
            self.rets.truncate(0);
        } else if b.returns == 1 && prog.meta[0].kind != vm::RK_BOXED {
            let rm0 = *prog.meta.at(0);
            r = vm_u64_to_val(b.module, rm0.kind, rm0.ty, regs[0]);
            self.rets.truncate(0);
            self.rets.push(r);
        } else if self.rets.len() != 0 {
            r = *self.rets.at(0);
        }
        self.in_run -= 1;
        if self.failed {
            return none();
        }
        return r;
    }
}

extend CallMemo {
    /// The memoized result of `(fm, fnode)` over exactly `args`, into `out`.
    fn find(self: &Self, key: u64, fm: ModuleId, fnode: NodeId, args: &Vector<IVal>, out: &mut IVal) bool {
        let mut ri: u32 = 0;
        switch self.ix.get(&key) {
            Some(v) => {
                ri = *v;
            },
            None => {
                return false;
            },
        }
        let row = *self.rows.at(ri as usize);
        if row.fm != fm || row.fnode != fnode || row.n as usize != args.len() {
            return false;
        }
        for i in 0..args.len() {
            if !same_ival(*self.args.at(row.a0 as usize + i), *args.at(i)) {
                return false;
            }
        }
        *out = row.v;
        return true;
    }

    /// Record `v` for `(fm, fnode)` over `args`; a colliding key now names this row.
    fn put(self: &mut Self, key: u64, fm: ModuleId, fnode: NodeId, args: &Vector<IVal>, v: IVal) {
        let a0 = self.args.len() as u32;
        for i in 0..args.len() {
            self.args.push(*args.at(i));
        }
        self.ix.insert(key, self.rows.len() as u32);
        self.rows.push(MemoRow { a0: a0, n: args.len() as u32, fm: fm, fnode: fnode, v: v });
    }

    pub(package) fn clear(self: &mut Self) {
        self.ix.clear();
        self.rows.clear();
        self.args.clear();
    }

    fn new() CallMemo {
        return CallMemo { ix: Map::<u64, u32>::new(), rows: Vector::<MemoRow>::new(), args: Vector::<IVal>::new() };
    }

    // Empty the memo for the next evaluation: a large table is dropped, since clearing costs its
    // capacity and most evaluations use a few rows.
    fn reset(self: &mut Self) {
        if self.rows.len() > MEMO_KEEP_ROWS {
            let _ = replace(self, CallMemo::new());
        } else if self.rows.len() != 0 {
            self.clear();
        }
    }
}

@derive(Copy)
struct AnnEntry {
    module: ModuleId,
    owner: NodeId,
    expr: NodeId,
    owner_ty: TypeId,
    span_start: u32,
    ca_idx: u32,
    item_kind: i64,
}

fn ann_item_name(p: &loader::Package, dm: ModuleId, owner: NodeId) str {
    let da = p.module_ast_const(dm);
    let n = da.at_const(owner);
    let nid = switch n.kind {
        NodeKind::NODE_STRUCT | NodeKind::NODE_ENUM | NodeKind::NODE_INTERFACE | NodeKind::NODE_FUNCTION => da.ext_name(
            owner,
        ),
        NodeKind::NODE_CONST => n.as_data.const_def.name,
        _ => NODE_NONE,
    };
    if nid == NODE_NONE {
        return "";
    }
    let sp = da.at_const(nid).as_data.name.text;
    return p.source_of(dm as usize).slice(sp.start as usize, sp.end as usize);
}

const fn ann_entry_lt(p: &loader::Package, a: &AnnEntry, b: &AnnEntry) bool {
    let pa = p.modules[a.module as usize].path.as_str();
    let pb = p.modules[b.module as usize].path.as_str();
    if pa != pb {
        return pa < pb;
    }
    if a.module != b.module {
        let fa = p.modules[a.module as usize].file.as_str();
        let fb = p.modules[b.module as usize].file.as_str();
        if fa != fb {
            return fa < fb;
        }
        return a.module < b.module;
    }
    if a.span_start != b.span_start {
        return a.span_start < b.span_start;
    }
    return a.ca_idx < b.ca_idx;
}

const fn sort_ann_entries(p: &loader::Package, v: &mut Vector<AnnEntry>) {
    let n = v.len();
    let mut gap = n / 2;
    while gap > 0 {
        for i in gap..n {
            let tmp = *v.at(i);
            let mut j = i;
            while j >= gap && ann_entry_lt(p, &tmp, v.at(j - gap)) {
                let prev = *v.at(j - gap);
                v.set(j, prev);
                j -= gap;
            }
            v.set(j, tmp);
        }
        gap /= 2;
    }
}
